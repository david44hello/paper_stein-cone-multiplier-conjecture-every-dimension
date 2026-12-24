/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Defs

/-!
# Carrier frequencies

`w_i = L^(ord i + 1) ((a_i / 2) e_1, 1)` for one large number `L`.
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal SchwartzMap FourierTransform RealInnerProductSpace

private noncomputable def spatialPart {n : ℕ} (w : Spacetime n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n => w i.castSucc

private theorem spatialNorm_eq {n : ℕ} (w : Spacetime n) : spatialNorm w = ‖spatialPart w‖ := by
  rw [EuclideanSpace.norm_eq, spatialNorm]
  simp [spatialPart]

theorem spatialNorm_le {n : ℕ} (w : Spacetime n) : spatialNorm w ≤ ‖w‖ := by
  rw [EuclideanSpace.norm_eq, spatialNorm]
  refine Real.sqrt_le_sqrt ?_
  rw [Fin.sum_univ_castSucc]
  simp only [Real.norm_eq_abs, sq_abs]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem abs_temporal_le {n : ℕ} (w : Spacetime n) : |temporal w| ≤ ‖w‖ :=
  PiLp.norm_apply_le w (Fin.last n)

private theorem spatialNorm_smul_add {n : ℕ} (s : ℝ) (u e : Spacetime n) :
    |spatialNorm (s • u + e) - |s| * spatialNorm u| ≤ ‖e‖ := by
  have h1 : spatialPart (s • u + e) = s • spatialPart u + spatialPart e := by
    ext i
    simp [spatialPart]
  rw [spatialNorm_eq, spatialNorm_eq u, h1, ← Real.norm_eq_abs s, ← norm_smul]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [add_sub_cancel_left, ← spatialNorm_eq]
  exact spatialNorm_le e

private theorem ratio_near {x y s b t δ : ℝ} (hs : 0 < s) (hb : 0 < b) (ht0 : 0 ≤ t)
    (ht : t ≤ 1 / 2) (hx : |x - s * b| ≤ t * s) (hy : |y - s| ≤ t * s)
    (hδ : 2 * t * (1 + b) ≤ δ) : 0 < y ∧ |x / y - b| ≤ δ := by
  have h1 := abs_le.1 hy
  have hy0 : s / 2 ≤ y := by nlinarith
  have hypos : 0 < y := by linarith
  refine ⟨hypos, ?_⟩
  have h2 : x / y - b = (x - b * y) / y := by field_simp
  rw [h2, abs_div, abs_of_pos hypos, div_le_iff₀ hypos]
  have h3 : |x - b * y| ≤ t * s + b * (t * s) := by
    have h4 : x - b * y = (x - s * b) - b * (y - s) := by ring
    rw [h4]
    refine (abs_sub _ _).trans (add_le_add hx ?_)
    rw [abs_mul, abs_of_pos hb]
    exact mul_le_mul_of_nonneg_left hy hb.le
  have h5 : 0 ≤ t * (1 + b) := by positivity
  have h6 : t * s + b * (t * s) = 2 * t * (1 + b) * (s / 2) := by ring
  rw [h6] at h3
  have hδ0 : 0 ≤ δ := by linarith
  calc |x - b * y| ≤ 2 * t * (1 + b) * (s / 2) := h3
    _ ≤ δ * y := mul_le_mul hδ hy0 (by positivity) hδ0

theorem exists_carriers {n N : ℕ} (hn : 1 ≤ n) (ord : Fin N ≃ Fin N)
    (K : Fin N → Finset (Fin N → ℤ))
    (hK : ∀ j, ∀ k ∈ K j, k j ≠ 0 ∧ ∀ i, k i ≠ 0 → ord i ≤ ord j) (a : Fin N → ℝ)
    (ha : ∀ j, 0 < a j) (ρ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : Fin N → Spacetime n, ∀ j, ∀ k ∈ K j, ∀ ζ : Spacetime n, ‖ζ‖ ≤ ρ →
      temporal (∑ i, (k i : ℝ) • w i + ζ) ≠ 0 ∧
      |spatialNorm (∑ i, (k i : ℝ) • w i + ζ) / |temporal (∑ i, (k i : ℝ) • w i + ζ)| - a j / 2|
        ≤ δ := by
  classical
  -- the directions
  let i₀ : Fin n := ⟨0, hn⟩
  let u : Fin N → Spacetime n := fun j =>
    WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i : Fin n => if i = i₀ then a j / 2 else 0) 1)
  have hut : ∀ j, temporal (u j) = 1 := fun j => by simp [temporal, u]
  have hus : ∀ j, spatialNorm (u j) = a j / 2 := fun j => by
    have h1 : ∑ i : Fin n, (u j) i.castSucc ^ 2 = (a j / 2) ^ 2 := by
      rw [Finset.sum_eq_single i₀]
      · simp [u]
      · intro i _ hi
        simp [u, hi]
      · simp
    rw [spatialNorm, h1, Real.sqrt_sq (by linarith [ha j])]
  -- the bounds
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ j, ∀ k ∈ K j, ∀ i, |(k i : ℝ)| ≤ M := by
    refine ⟨∑ j, ∑ k ∈ K j, ∑ i, |(k i : ℝ)|, fun j k hk i => ?_⟩
    calc |(k i : ℝ)| ≤ ∑ i, |(k i : ℝ)| :=
          Finset.single_le_sum (f := fun i => |(k i : ℝ)|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ i)
      _ ≤ ∑ k ∈ K j, ∑ i, |(k i : ℝ)| :=
          Finset.single_le_sum (f := fun k : Fin N → ℤ => ∑ i, |(k i : ℝ)|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hk
      _ ≤ _ := Finset.single_le_sum (f := fun j => ∑ k ∈ K j, ∑ i, |(k i : ℝ)|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (Finset.mem_univ j)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ j, ‖u j‖ ≤ c :=
    ⟨∑ j, ‖u j‖, fun j => Finset.single_le_sum (f := fun j => ‖u j‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ j)⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, ∀ j, a j / 2 ≤ b :=
    ⟨∑ j, a j / 2, fun j => Finset.single_le_sum (f := fun j => a j / 2)
      (fun j _ => by linarith [ha j]) (Finset.mem_univ j)⟩
  set A : ℝ := N * (|M| * |c|) + |ρ| with hA
  have hA0 : 0 ≤ A := by positivity
  set L : ℝ := 1 + 2 * A + 2 * A * (1 + |b|) / δ with hL
  have hL1 : 1 ≤ L := by
    have : 0 ≤ 2 * A * (1 + |b|) / δ := by positivity
    linarith
  have hL0 : 0 < L := by linarith
  refine ⟨fun i => L ^ ((ord i : ℕ) + 1) • u i, fun j k hk ζ hζ => ?_⟩
  obtain ⟨hkj, hkord⟩ := hK j k hk
  have hL' : ∀ i, 0 < L ^ ((ord i : ℕ) + 1) := fun i => pow_pos hL0 _
  set e : Spacetime n := ∑ i ∈ Finset.univ.erase j, (k i : ℝ) • L ^ ((ord i : ℕ) + 1) • u i + ζ
    with he
  have hv : ∑ i, (k i : ℝ) • L ^ ((ord i : ℕ) + 1) • u i + ζ =
      ((k j : ℝ) * L ^ ((ord j : ℕ) + 1)) • u j + e := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), he, smul_smul, add_assoc]
  have hLj : 1 ≤ L ^ (ord j : ℕ) := one_le_pow₀ hL1
  have hen : ‖e‖ ≤ A * L ^ (ord j : ℕ) := by
    have h1 : ∀ i ∈ Finset.univ.erase j, ‖(k i : ℝ) • L ^ ((ord i : ℕ) + 1) • u i‖ ≤
        |M| * |c| * L ^ (ord j : ℕ) := by
      intro i hi
      by_cases h0 : k i = 0
      · rw [h0]
        simp only [Int.cast_zero, zero_smul, norm_zero]
        positivity
      · have h2 : ord i < ord j := lt_of_le_of_ne (hkord i h0)
          fun h => Finset.ne_of_mem_erase hi (ord.injective h)
        have h3 : L ^ ((ord i : ℕ) + 1) ≤ L ^ (ord j : ℕ) :=
          pow_le_pow_right₀ hL1 (Fin.lt_def.1 h2)
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (hL' i).le]
        calc |(k i : ℝ)| * (L ^ ((ord i : ℕ) + 1) * ‖u i‖)
            ≤ |M| * (L ^ (ord j : ℕ) * |c|) :=
              mul_le_mul ((hM j k hk i).trans (le_abs_self _))
                (mul_le_mul h3 ((hc i).trans (le_abs_self _)) (norm_nonneg _) (by positivity))
                (mul_nonneg (hL' i).le (norm_nonneg _)) (abs_nonneg _)
          _ = _ := by ring
    calc ‖e‖ ≤ ‖∑ i ∈ Finset.univ.erase j, (k i : ℝ) • L ^ ((ord i : ℕ) + 1) • u i‖ + ‖ζ‖ :=
          norm_add_le _ _
      _ ≤ (Finset.univ.erase j).card • (|M| * |c| * L ^ (ord j : ℕ)) + |ρ| * L ^ (ord j : ℕ) := by
          refine add_le_add (norm_sum_le_of_le _ h1 |>.trans_eq (by rw [Finset.sum_const])) ?_
          exact (hζ.trans (le_abs_self ρ)).trans (le_mul_of_one_le_right (abs_nonneg _) hLj)
      _ ≤ N * (|M| * |c| * L ^ (ord j : ℕ)) + |ρ| * L ^ (ord j : ℕ) := by
          rw [nsmul_eq_mul]
          gcongr
          exact_mod_cast (Finset.card_erase_le).trans_eq (by simp)
      _ = A * L ^ (ord j : ℕ) := by rw [hA]; ring
  set s : ℝ := |(k j : ℝ) * L ^ ((ord j : ℕ) + 1)| with hs
  have hs1 : L ^ ((ord j : ℕ) + 1) ≤ s := by
    rw [hs, abs_mul, abs_of_pos (hL' j)]
    refine le_mul_of_one_le_left (hL' j).le ?_
    exact_mod_cast Int.one_le_abs hkj
  have hs0 : 0 < s := (hL' j).trans_le hs1
  have hes : ‖e‖ ≤ A / L * s := by
    refine hen.trans ?_
    calc A * L ^ (ord j : ℕ) = A / L * L ^ ((ord j : ℕ) + 1) := by
          rw [pow_succ]
          field_simp
      _ ≤ A / L * s := mul_le_mul_of_nonneg_left hs1 (by positivity)
  rw [hv]
  have hx := spatialNorm_smul_add ((k j : ℝ) * L ^ ((ord j : ℕ) + 1)) (u j) e
  rw [hus, ← hs] at hx
  have hy : abs (|temporal (((k j : ℝ) * L ^ ((ord j : ℕ) + 1)) • u j + e)| - s) ≤ ‖e‖ := by
    have h1 : temporal (((k j : ℝ) * L ^ ((ord j : ℕ) + 1)) • u j + e) =
        (k j : ℝ) * L ^ ((ord j : ℕ) + 1) + temporal e := by
      have h2 := hut j
      simp only [temporal] at h2 ⊢
      simp [h2]
    rw [h1, hs]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [add_sub_cancel_left]
    exact abs_temporal_le e
  have ht : A / L ≤ 1 / 2 := by
    rw [div_le_iff₀ hL0]
    have : 0 ≤ 2 * A * (1 + |b|) / δ := by positivity
    linarith
  have hδ' : 2 * (A / L) * (1 + a j / 2) ≤ δ := by
    have h1 : 2 * A * (1 + a j / 2) ≤ δ * L := by
      have h2 : a j / 2 ≤ |b| := (hb j).trans (le_abs_self b)
      have h3 : δ * (2 * A * (1 + |b|) / δ) = 2 * A * (1 + |b|) := by field_simp
      have h4 : 2 * A * (1 + a j / 2) ≤ 2 * A * (1 + |b|) := by gcongr
      have h5 : 0 ≤ δ * (1 + 2 * A) := by positivity
      have h6 : δ * L = δ * (1 + 2 * A) + δ * (2 * A * (1 + |b|) / δ) := by rw [hL]; ring
      rw [h6, h3]
      linarith
    calc 2 * (A / L) * (1 + a j / 2) = 2 * A * (1 + a j / 2) / L := by ring
      _ ≤ δ := by rwa [div_le_iff₀ hL0]
  obtain ⟨h1, h2⟩ := ratio_near hs0 (show 0 < a j / 2 by linarith [ha j]) (by positivity) ht
    (hx.trans hes) (hy.trans hes) hδ'
  exact ⟨abs_pos.1 h1, h2⟩

end ConeMultiplier
