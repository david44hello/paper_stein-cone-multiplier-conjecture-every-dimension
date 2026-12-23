/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Upper.DyadicTree
public import ConeMultiplier.Upper.Limits

/-!
# A maximum of `N` functions against their dyadic square functions (Chang, Wilson and Wolff)
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

/-- The average of `g` over the dyadic interval of length `2^{-m}` that contains `t`. -/
noncomputable def dyadicMean (m : ℤ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 ^ m * ∫ s in Ico (⌊(2 : ℝ) ^ m * t⌋ / (2 : ℝ) ^ m) ((⌊(2 : ℝ) ^ m * t⌋ + 1) / (2 : ℝ) ^ m), g s

/-- The dyadic square function. -/
noncomputable def dyadicSquare (g : ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  (∑' m : ℤ, ‖dyadicMean (m + 1) g t - dyadicMean m g t‖ₑ ^ 2) ^ (1 / 2 : ℝ)

/-! ### The path of a point through the dyadic intervals -/

/-- The mean of `g` over the dyadic interval number `q` of length `2^{-m}`. -/
private noncomputable def avg (g : ℝ → ℝ) (m q : ℤ) : ℝ :=
  2 ^ m * ∫ s in Ico ((q : ℝ) / (2 : ℝ) ^ m) (((q : ℝ) + 1) / (2 : ℝ) ^ m), g s

private lemma dyadicMean_eq (g : ℝ → ℝ) (m : ℤ) (t : ℝ) :
    dyadicMean m g t = avg g m ⌊(2 : ℝ) ^ m * t⌋ := rfl

private lemma avg_split {g : ℝ → ℝ} (hg : Continuous g) (m q : ℤ) :
    avg g m q = (avg g (m + 1) (2 * q) + avg g (m + 1) (2 * q + 1)) / 2 := by
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have hi : ∀ a b : ℝ, IntegrableOn g (Ico a b) := fun a b =>
    (hg.integrableOn_Icc).mono_set Ico_subset_Icc_self
  have e1 : ((2 * q : ℤ) : ℝ) / (2 : ℝ) ^ (m + 1) = (q : ℝ) / 2 ^ m := by
    rw [zpow_add_one₀ (by norm_num)]; push_cast; field_simp
  have e2 : (((2 * q + 1 : ℤ) : ℝ) + 1) / (2 : ℝ) ^ (m + 1) = ((q : ℝ) + 1) / 2 ^ m := by
    rw [zpow_add_one₀ (by norm_num)]; push_cast; field_simp; ring
  have e3 : (((2 * q : ℤ) : ℝ) + 1) / (2 : ℝ) ^ (m + 1) = ((2 * q + 1 : ℤ) : ℝ) / 2 ^ (m + 1) := by
    push_cast; rfl
  have hle1 : (q : ℝ) / 2 ^ m ≤ ((2 * q + 1 : ℤ) : ℝ) / (2 : ℝ) ^ (m + 1) := by
    rw [← e1]
    exact div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)
  have hle2 : ((2 * q + 1 : ℤ) : ℝ) / (2 : ℝ) ^ (m + 1) ≤ ((q : ℝ) + 1) / 2 ^ m := by
    rw [← e2]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  unfold avg
  rw [e1, e2, e3, ← Ico_union_Ico_eq_Ico hle1 hle2,
    setIntegral_union (Ico_disjoint_Ico_same) measurableSet_Ico (hi _ _) (hi _ _),
    zpow_add_one₀ (by norm_num)]
  ring

private lemma floor_half (x : ℝ) : ⌊x / 2⌋ = ⌊x⌋ / 2 := by
  rw [Int.floor_eq_iff]
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  have h3 : 2 * (⌊x⌋ / 2) ≤ ⌊x⌋ := by omega
  have h4 : ⌊x⌋ + 1 ≤ 2 * (⌊x⌋ / 2) + 2 := by omega
  have h3' : (2 : ℝ) * ((⌊x⌋ / 2 : ℤ) : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast h3
  have h4' : (⌊x⌋ : ℝ) + 1 ≤ 2 * ((⌊x⌋ / 2 : ℤ) : ℝ) + 2 := by exact_mod_cast h4
  constructor <;> linarith

private lemma floor_level (m : ℤ) (t : ℝ) : ⌊(2 : ℝ) ^ m * t⌋ = ⌊(2 : ℝ) ^ (m + 1) * t⌋ / 2 := by
  rw [← floor_half, zpow_add_one₀ (by norm_num)]
  congr 1
  ring

/-- The halves in which `t` lies, below the level `a`. -/
private noncomputable def digits (a : ℤ) (n : ℕ) (t : ℝ) : Fin n → Bool :=
  fun k => decide (⌊(2 : ℝ) ^ (a + k + 1) * t⌋ % 2 = 1)

/-- The number of the interval that is reached from the interval `q` along a path. -/
private def node (q : ℤ) : (n : ℕ) → (Fin n → Bool) → ℤ
  | 0, _ => q
  | n + 1, b => 2 * node q n (fun i => b i.castSucc) + if b (Fin.last n) then 1 else 0

private lemma node_digits (a : ℤ) (t : ℝ) :
    ∀ n : ℕ, node ⌊(2 : ℝ) ^ a * t⌋ n (digits a n t) = ⌊(2 : ℝ) ^ (a + n) * t⌋
  | 0 => by simp [node]
  | n + 1 => by
    have ih := node_digits a t n
    have h1 : (fun i : Fin n => digits a (n + 1) t i.castSucc) = digits a n t := rfl
    have h2 := floor_level (a + n) t
    rw [node, h1, ih, h2, digits]
    simp only [Fin.val_last, decide_eq_true_eq]
    rw [show a + ((n + 1 : ℕ) : ℤ) = a + n + 1 by push_cast; ring]
    split_ifs <;> omega

private lemma node_inj {n : ℕ} : ∀ {q q' : ℤ} {b b' : Fin n → Bool}, node q n b = node q' n b' →
    q = q' ∧ b = b' := by
  induction n with
  | zero => exact fun h => ⟨h, Subsingleton.elim _ _⟩
  | succ n ih =>
    intro q q' b b' h
    rw [node, node] at h
    have h1 : b (Fin.last n) = b' (Fin.last n) := by
      cases h2 : b (Fin.last n) <;> cases h3 : b' (Fin.last n) <;> simp [h2, h3] at h ⊢ <;> omega
    rw [h1] at h
    obtain ⟨h4, h5⟩ := ih (q := q) (q' := q') (b := fun i => b i.castSucc)
      (b' := fun i => b' i.castSucc) (by omega)
    refine ⟨h4, funext fun i => ?_⟩
    refine Fin.lastCases h1 (fun i => congrFun h5 i) i

/-- The increments of the means on the tree under the interval `q`. -/
private noncomputable def steps (g : ℝ → ℝ) (a q : ℤ) {n : ℕ} (k : Fin n) (b : Fin k → Bool) : ℝ :=
  (avg g (a + k + 1) (2 * node q k b + 1) - avg g (a + k + 1) (2 * node q k b)) / 2

private lemma signed_step {g : ℝ → ℝ} (hg : Continuous g) (a : ℤ) (t : ℝ) {n : ℕ} (k : Fin n) :
    boolSignR (digits a n t k) *
      steps g a ⌊(2 : ℝ) ^ a * t⌋ k (prefixFin k (digits a n t)) =
        dyadicMean (a + k + 1) g t - dyadicMean (a + k) g t := by
  have h1 : prefixFin k (digits a n t) = digits a k t := rfl
  have h2 := floor_level (a + k) t
  rw [h1, steps, node_digits, dyadicMean_eq, dyadicMean_eq, avg_split hg (a + k)]
  unfold digits boolSignR
  simp only [decide_eq_true_eq]
  split_ifs with h
  · rw [show ⌊(2 : ℝ) ^ (a + k + 1) * t⌋ = 2 * ⌊(2 : ℝ) ^ (a + (k : ℕ)) * t⌋ + 1 by omega]
    ring
  · rw [show ⌊(2 : ℝ) ^ (a + k + 1) * t⌋ = 2 * ⌊(2 : ℝ) ^ (a + (k : ℕ)) * t⌋ by omega]
    ring

private lemma martM_digits {g : ℝ → ℝ} (hg : Continuous g) (a : ℤ) (t : ℝ) (n : ℕ) :
    martM (steps g a ⌊(2 : ℝ) ^ a * t⌋) (digits a n t) n =
      dyadicMean (a + n) g t - dyadicMean a g t := by
  unfold martM
  have h1 : ∀ k : Fin n, (if (k : ℕ) < n then boolSignR (digits a n t k) *
      steps g a ⌊(2 : ℝ) ^ a * t⌋ k (prefixFin k (digits a n t)) else 0) =
        dyadicMean (a + (k : ℕ) + 1) g t - dyadicMean (a + (k : ℕ)) g t := fun k => by
    rw [ite_eq_left k.2, signed_step hg]
  simp_rw [h1]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => dyadicMean (a + k + 1) g t - dyadicMean (a + k) g t) n]
  have h2 := Finset.sum_range_sub (fun k : ℕ => dyadicMean (a + k) g t) n
  simp only [Nat.cast_zero, add_zero] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show a + ((k + 1 : ℕ) : ℤ) = a + k + 1 by push_cast; ring]

private lemma quadV_digits {g : ℝ → ℝ} (hg : Continuous g) (a : ℤ) (t : ℝ) (n : ℕ) :
    ENNReal.ofReal √(quadV (steps g a ⌊(2 : ℝ) ^ a * t⌋) (digits a n t) n) ≤ dyadicSquare g t := by
  have hsign : ∀ b : Bool, boolSignR b ^ 2 = 1 := fun b => by cases b <;> simp [boolSignR]
  have h1 : quadV (steps g a ⌊(2 : ℝ) ^ a * t⌋) (digits a n t) n =
      ∑ k ∈ Finset.range n, (dyadicMean (a + k + 1) g t - dyadicMean (a + k) g t) ^ 2 := by
    unfold quadV
    rw [← Fin.sum_univ_eq_sum_range
      (fun k : ℕ => (dyadicMean (a + k + 1) g t - dyadicMean (a + k) g t) ^ 2) n]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ite_eq_left k.2, ← signed_step hg, mul_pow, hsign, one_mul]
  rw [h1, dyadicSquare, Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  have h2 : ∀ k : ℕ, ENNReal.ofReal ((dyadicMean (a + k + 1) g t - dyadicMean (a + k) g t) ^ 2) =
      (fun m : ℤ => ‖dyadicMean (m + 1) g t - dyadicMean m g t‖ₑ ^ 2) (a + k) := fun k => by
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _)]
    simp only [Real.enorm_eq_ofReal_abs]
  simp_rw [h2]
  have hinj : Function.Injective fun k : ℕ => a + (k : ℤ) := fun x y h => by simpa using h
  have h3 := Finset.sum_map (Finset.range n) ⟨fun k : ℕ => a + (k : ℤ), hinj⟩
    (fun m : ℤ => ‖dyadicMean (m + 1) g t - dyadicMean m g t‖ₑ ^ 2)
  exact (le_of_eq h3.symm).trans (ENNReal.sum_le_tsum _)

/-! ### Integrals over the line as sums over the paths -/

private lemma measurable_path (a : ℤ) (n : ℕ) :
    Measurable fun t : ℝ => (⌊(2 : ℝ) ^ a * t⌋, digits a n t) := by
  have h : ∀ m : ℤ, Measurable fun t : ℝ => ⌊(2 : ℝ) ^ m * t⌋ := fun m =>
    Int.measurable_floor.comp (measurable_const.mul measurable_id)
  refine (h a).prodMk (measurable_pi_iff.mpr fun k => ?_)
  exact (measurable_of_countable fun z : ℤ => decide (z % 2 = 1)).comp (h (a + k + 1))

private lemma volume_path (a : ℤ) (n : ℕ) (x : ℤ × (Fin n → Bool)) :
    volume ((fun t : ℝ => (⌊(2 : ℝ) ^ a * t⌋, digits a n t)) ⁻¹' {x}) =
      ENNReal.ofReal (1 / 2 ^ (a + n)) := by
  have h2 : (0 : ℝ) < 2 ^ (a + n) := by positivity
  have h : (fun t : ℝ => (⌊(2 : ℝ) ^ a * t⌋, digits a n t)) ⁻¹' {x} =
      Ico ((node x.1 n x.2 : ℝ) / 2 ^ (a + n)) (((node x.1 n x.2 : ℝ) + 1) / 2 ^ (a + n)) := by
    ext t
    rw [mem_preimage, mem_singleton_iff, mem_Ico, div_le_iff₀ h2, lt_div_iff₀ h2, mul_comm t,
      ← Int.floor_eq_iff, ← node_digits]
    constructor
    · intro h
      rw [← h]
    · intro h
      obtain ⟨h3, h4⟩ := node_inj h
      exact Prod.ext h3 h4
  rw [h, Real.volume_Ico]
  congr 1
  ring

private lemma lintegral_path (a : ℤ) (n : ℕ) (Φ : ℤ → (Fin n → Bool) → ℝ≥0∞) :
    ∫⁻ t : ℝ, Φ ⌊(2 : ℝ) ^ a * t⌋ (digits a n t) =
      ∑' q : ℤ, (∑ ω, Φ q ω) * ENNReal.ofReal (1 / 2 ^ (a + n)) := by
  have hm := measurable_path a n
  have h := lintegral_map (μ := volume) (f := fun x : ℤ × (Fin n → Bool) => Φ x.1 x.2)
    (measurable_of_countable _) hm
  rw [← h, lintegral_countable', ENNReal.tsum_prod']
  refine tsum_congr fun q => ?_
  rw [tsum_fintype, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Measure.map_apply hm (measurableSet_singleton _), volume_path]

/-! ### The two limits -/

private lemma volume_dyadic (m : ℤ) (q : ℝ) :
    volume (Ico (q / (2 : ℝ) ^ m) ((q + 1) / (2 : ℝ) ^ m)) = ENNReal.ofReal (1 / 2 ^ m) := by
  rw [Real.volume_Ico]
  congr 1
  ring

private lemma mem_dyadic (m : ℤ) (t : ℝ) :
    t ∈ Ico ((⌊(2 : ℝ) ^ m * t⌋ : ℝ) / (2 : ℝ) ^ m) (((⌊(2 : ℝ) ^ m * t⌋ : ℝ) + 1) / (2 : ℝ) ^ m) := by
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  rw [mem_Ico, div_le_iff₀ h2, lt_div_iff₀ h2, mul_comm t]
  exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

private lemma tendsto_dyadicMean {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    Tendsto (fun M : ℕ => dyadicMean (M : ℤ) g t) atTop (𝓝 (g t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hg.continuousAt (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N, fun M hM => ?_⟩
  set I := Ico ((⌊(2 : ℝ) ^ (M : ℤ) * t⌋ : ℝ) / (2 : ℝ) ^ (M : ℤ))
    (((⌊(2 : ℝ) ^ (M : ℤ) * t⌋ : ℝ) + 1) / (2 : ℝ) ^ (M : ℤ)) with hI
  have h2 : (0 : ℝ) < 2 ^ (M : ℤ) := by positivity
  have hvol : volume.real I = 1 / 2 ^ (M : ℤ) := by
    rw [measureReal_def, hI, volume_dyadic, ENNReal.toReal_ofReal (by positivity)]
  have hfin : volume I < ∞ := by rw [hI, volume_dyadic]; exact ENNReal.ofReal_lt_top
  have hsmall : 1 / (2 : ℝ) ^ (M : ℤ) < δ := by
    rw [zpow_natCast, ← one_div_pow]
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hM).trans_lt hN
  have hi : IntegrableOn g I := (hg.integrableOn_Icc).mono_set Ico_subset_Icc_self
  have hdiff : dyadicMean (M : ℤ) g t - g t = 2 ^ (M : ℤ) * ∫ s in I, (g s - g t) := by
    rw [integral_sub hi (integrableOn_const hfin.ne), setIntegral_const, hvol, smul_eq_mul, mul_sub]
    unfold dyadicMean
    rw [← hI]
    field_simp
  have hb : ‖∫ s in I, (g s - g t)‖ ≤ ε / 2 * volume.real I := by
    refine norm_setIntegral_le_of_norm_le_const hfin fun s hs => ?_
    have hst : dist s t < δ := by
      have ht := mem_dyadic (M : ℤ) t
      rw [← hI] at ht
      rw [Real.dist_eq, abs_lt]
      have e : ((⌊(2 : ℝ) ^ (M : ℤ) * t⌋ : ℝ) + 1) / (2 : ℝ) ^ (M : ℤ) =
        (⌊(2 : ℝ) ^ (M : ℤ) * t⌋ : ℝ) / (2 : ℝ) ^ (M : ℤ) + 1 / (2 : ℝ) ^ (M : ℤ) := by ring
      rw [hI, mem_Ico, e] at hs ht
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    exact (h hst).le
  rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos h2]
  rw [hvol, Real.norm_eq_abs] at hb
  calc (2 : ℝ) ^ (M : ℤ) * |∫ s in I, (g s - g t)|
      ≤ 2 ^ (M : ℤ) * (ε / 2 * (1 / 2 ^ (M : ℤ))) := mul_le_mul_of_nonneg_left hb h2.le
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

private lemma tendsto_dyadicMean_neg {p : ℝ} (hp : 1 < p) {g : ℝ → ℝ} (hg : Continuous g)
    (hgp : MemLp g (ENNReal.ofReal p)) (t : ℝ) :
    Tendsto (fun M : ℕ => dyadicMean (-(M : ℤ)) g t) atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  set B : ℝ := (eLpNorm g (ENNReal.ofReal p) volume).toReal with hB
  have hbound : ∀ M : ℕ, ‖dyadicMean (-(M : ℤ)) g t‖ ≤ B * ((2 : ℝ) ^ (-(1 / p))) ^ M := by
    intro M
    set I := Ico ((⌊(2 : ℝ) ^ (-(M : ℤ)) * t⌋ : ℝ) / (2 : ℝ) ^ (-(M : ℤ)))
      (((⌊(2 : ℝ) ^ (-(M : ℤ)) * t⌋ : ℝ) + 1) / (2 : ℝ) ^ (-(M : ℤ))) with hI
    have h2 : (0 : ℝ) < 2 ^ M := by positivity
    have hvol : volume I = ENNReal.ofReal (2 ^ M) := by
      rw [hI, volume_dyadic]
      simp
    have h1 : ‖∫ s in I, g s‖ₑ ≤ eLpNorm g (ENNReal.ofReal p) volume *
        ENNReal.ofReal (2 ^ M) ^ (1 - 1 / p) := by
      calc ‖∫ s in I, g s‖ₑ ≤ ∫⁻ s in I, ‖g s‖ₑ := enorm_integral_le_lintegral_enorm _
        _ = eLpNorm g 1 (volume.restrict I) :=
            (eLpNorm_one_eq_lintegral_enorm hg.aestronglyMeasurable.restrict).symm
        _ ≤ eLpNorm g (ENNReal.ofReal p) (volume.restrict I) *
            volume.restrict I univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal p).toReal) :=
            eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by simpa using hp.le)
              hg.aestronglyMeasurable.restrict
        _ ≤ _ := by
            rw [Measure.restrict_apply_univ, hvol, ENNReal.toReal_ofReal hp0.le]
            simp only [ENNReal.toReal_one, div_one]
            gcongr
            exact Measure.restrict_le_self
    have h3 : ‖∫ s in I, g s‖ ≤ B * (2 ^ M : ℝ) ^ (1 - 1 / p) := by
      have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top hgp.ne
        (ENNReal.rpow_ne_top_of_nonneg (by rw [sub_nonneg, div_le_one hp0]; exact hp.le)
          ENNReal.ofReal_ne_top)) h1
      rwa [toReal_enorm, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
        ENNReal.toReal_ofReal h2.le] at h4
    have h5 : dyadicMean (-(M : ℤ)) g t = (2 ^ M : ℝ)⁻¹ * ∫ s in I, g s := by
      unfold dyadicMean
      rw [← hI, zpow_neg, zpow_natCast]
    rw [h5, norm_mul, norm_inv, Real.norm_of_nonneg h2.le]
    calc (2 ^ M : ℝ)⁻¹ * ‖∫ s in I, g s‖ ≤ (2 ^ M : ℝ)⁻¹ * (B * (2 ^ M : ℝ) ^ (1 - 1 / p)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = B * ((2 : ℝ) ^ (-(1 / p))) ^ M := by
          rw [sub_eq_add_neg, Real.rpow_add h2, Real.rpow_one, ← Real.rpow_natCast 2 M,
            ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / p))) M,
            ← Real.rpow_mul (by norm_num), mul_comm (M : ℝ) (-(1 / p))]
          have : ((2 : ℝ) ^ (M : ℝ)) ≠ 0 := by positivity
          field_simp
  refine squeeze_zero_norm hbound ?_
  have h6 : (2 : ℝ) ^ (-(1 / p)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by rw [neg_lt_zero]; positivity)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h6).const_mul B

private lemma measurable_dyadicMean (m : ℤ) (g : ℝ → ℝ) : Measurable (dyadicMean m g) := by
  have h : dyadicMean m g = (avg g m) ∘ fun t : ℝ => ⌊(2 : ℝ) ^ m * t⌋ := rfl
  rw [h]
  exact (measurable_of_countable _).comp
    (Int.measurable_floor.comp (measurable_const.mul measurable_id))

/-- The maximum of `N` functions costs only `√(log(2 + N))` over their dyadic square functions. -/
theorem max_le_dyadicSquare {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ (ι : Type) [Fintype ι] (g : ι → ℝ → ℝ), (∀ i, Continuous (g i)) →
      (∀ i, MemLp (g i) (ENNReal.ofReal p)) →
      ∫⁻ t, (⨆ i, ‖g i t‖ₑ) ^ p ≤
        ENNReal.ofReal (C * √(Real.log (2 + Fintype.card ι))) ^ p *
          ∫⁻ t, (⨆ i, dyadicSquare (g i) t) ^ p := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC⟩ := treeMax_le hp
  refine ⟨C, fun ι _ g hg hgp => ?_⟩
  cases isEmpty_or_nonempty ι with
  | inl _ => simp [ENNReal.zero_rpow_of_pos hp0]
  | inr _ =>
  set K : ℝ≥0∞ := ENNReal.ofReal (C * √(Real.log (2 + Fintype.card ι))) ^ p *
    ∫⁻ t, (⨆ i, dyadicSquare (g i) t) ^ p with hK
  -- the inequality between the levels `-M` and `M`
  have hfin : ∀ M : ℕ, ∫⁻ t, (⨆ i ∈ (Finset.univ : Finset ι),
      ‖((dyadicMean (M : ℤ) (g i) t - dyadicMean (-(M : ℤ)) (g i) t : ℝ) : ℂ)‖ₑ) ^ p ≤ K := by
    intro M
    set a : ℤ := -(M : ℤ) with ha
    have haM : a + ((2 * M : ℕ) : ℤ) = M := by rw [ha]; push_cast; ring
    set u : ℤ → ι → (k : Fin (2 * M)) → (Fin k → Bool) → ℝ := fun q i => steps (g i) a q with hu
    calc ∫⁻ t, (⨆ i ∈ (Finset.univ : Finset ι),
          ‖((dyadicMean (M : ℤ) (g i) t - dyadicMean a (g i) t : ℝ) : ℂ)‖ₑ) ^ p
        ≤ ∫⁻ t, ENNReal.ofReal (treeMax (u ⌊(2 : ℝ) ^ a * t⌋) (digits a (2 * M) t)) ^ p := by
          refine lintegral_mono fun t => ENNReal.rpow_le_rpow (iSup₂_le fun i _ => ?_) hp0.le
          have h1 := abs_martM_le_treeMax (u ⌊(2 : ℝ) ^ a * t⌋) (digits a (2 * M) t) i
          rw [hu, martM_digits (hg i), haM] at h1
          rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
          exact ENNReal.ofReal_le_ofReal h1
      _ = ∑' q : ℤ, (∑ ω, ENNReal.ofReal (treeMax (u q) ω) ^ p) *
            ENNReal.ofReal (1 / 2 ^ (a + (2 * M : ℕ))) :=
          lintegral_path a (2 * M) fun q ω => ENNReal.ofReal (treeMax (u q) ω) ^ p
      _ ≤ ∑' q : ℤ, ENNReal.ofReal (C * √(Real.log (2 + Fintype.card ι))) ^ p *
            ((∑ ω, ENNReal.ofReal (treeSquare (u q) ω) ^ p) *
              ENNReal.ofReal (1 / 2 ^ (a + (2 * M : ℕ)))) := by
          refine ENNReal.tsum_le_tsum fun q => ?_
          rw [← mul_assoc]
          exact mul_le_mul_left (hC ι (2 * M) (u q)) _
      _ = ENNReal.ofReal (C * √(Real.log (2 + Fintype.card ι))) ^ p *
            ∫⁻ t, ENNReal.ofReal (treeSquare (u ⌊(2 : ℝ) ^ a * t⌋) (digits a (2 * M) t)) ^ p := by
          rw [ENNReal.tsum_mul_left,
            lintegral_path a (2 * M) fun q ω => ENNReal.ofReal (treeSquare (u q) ω) ^ p]
      _ ≤ K := by
          refine mul_le_mul_right (lintegral_mono fun t => ENNReal.rpow_le_rpow ?_ hp0.le) _
          obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i =>
            √(quadV (u ⌊(2 : ℝ) ^ a * t⌋ i) (digits a (2 * M) t) (2 * M)))
          rw [treeSquare, ← hi]
          exact (quadV_digits (hg i) a t (2 * M)).trans
            (le_iSup (fun i => dyadicSquare (g i) t) i)
  have hlim := lpNorm_iSup_le_of_tendsto (μ := (volume : Measure ℝ)) (p := p) hp0
    (F := fun M i t => ((dyadicMean (M : ℤ) (g i) t - dyadicMean (-(M : ℤ)) (g i) t : ℝ) : ℂ))
    (F₀ := fun i t => ((g i t : ℝ) : ℂ)) (Finset.univ : Finset ι)
    (fun M i _ => Complex.measurable_ofReal.comp
      ((measurable_dyadicMean _ _).sub (measurable_dyadicMean _ _)))
    (fun i _ t => by
      have h := (tendsto_dyadicMean (hg i) t).sub (tendsto_dyadicMean_neg hp (hg i) (hgp i) t)
      rw [sub_zero] at h
      exact (Complex.continuous_ofReal.tendsto _).comp h)
    (K := K ^ (1 / p)) (fun M => ENNReal.rpow_le_rpow (hfin M) (by positivity))
  unfold lpNorm at hlim
  rw [ENNReal.rpow_le_rpow_iff (by positivity)] at hlim
  refine le_trans (le_of_eq ?_) hlim
  refine lintegral_congr fun t => ?_
  congr 1
  simp only [Finset.mem_univ, iSup_pos]
  refine iSup_congr fun i => ?_
  rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]

end ConeMultiplier
