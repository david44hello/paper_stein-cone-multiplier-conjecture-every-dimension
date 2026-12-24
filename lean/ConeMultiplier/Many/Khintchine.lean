/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Core
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The inequality of Khintchine for one and for two families of signs
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

section Moments

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- The change of one sign. -/
private def flip (j : ι) : Equiv.Perm (ι → Bool) :=
  Function.Involutive.toPerm (fun ε => Function.update ε j (!ε j)) fun ε => by
    funext i
    by_cases h : i = j
    · subst h
      simp
    · simp [h]

omit [Fintype ι] in
private lemma flip_self (j : ι) (ε : ι → Bool) : flip j ε j = !ε j := by
  simp [flip, Function.Involutive.toPerm]

omit [Fintype ι] in
private lemma flip_ne {j i : ι} (h : i ≠ j) (ε : ι → Bool) : flip j ε i = ε i := by
  simp [flip, Function.Involutive.toPerm, h]

private lemma sum_flip (j : ι) (F : (ι → Bool) → ℝ) :
    ∑ ε, F ε = ∑ ε, (F ε + F (flip j ε)) / 2 := by
  rw [← Finset.sum_div, Finset.sum_add_distrib, Equiv.sum_comp (flip j) F]
  ring

/-- The sum with the signs `ε` over a set of indices. -/
private noncomputable def signSum (s : Finset ι) (v : ι → E) (ε : ι → Bool) : E :=
  ∑ i ∈ s, boolSignR (ε i) • v i

omit [Fintype ι] in
private lemma signSum_flip {s : Finset ι} {j : ι} (hj : j ∉ s) (v : ι → E) (ε : ι → Bool) :
    signSum s v (flip j ε) = signSum s v ε :=
  Finset.sum_congr rfl fun i hi => by
    rw [flip_ne (show i ≠ j from fun h => hj (by rwa [h] at hi)) ε]

omit [Fintype ι] in
/-- The mean of a function of the norm over the new sign. -/
private lemma pair_insert {s : Finset ι} {j : ι} (hj : j ∉ s) (v : ι → E) (ε : ι → Bool)
    (F : ℝ → ℝ) :
    F ‖signSum (insert j s) v ε‖ + F ‖signSum (insert j s) v (flip j ε)‖ =
      F ‖signSum s v ε + v j‖ + F ‖signSum s v ε - v j‖ := by
  have h : ∀ ε, signSum (insert j s) v ε = boolSignR (ε j) • v j + signSum s v ε := fun ε => by
    rw [signSum, Finset.sum_insert hj, signSum]
  rw [h, h, signSum_flip hj, flip_self]
  cases ε j
  · simp only [boolSignR, Bool.not_false, ite_true, one_smul, Bool.false_eq_true, ite_false, neg_smul]
    rw [neg_add_eq_sub, add_comm (v j)]
    ring
  · simp only [boolSignR, Bool.not_true, ite_true, one_smul, Bool.false_eq_true, ite_false, neg_smul]
    rw [neg_add_eq_sub, add_comm (v j)]

private lemma second_moment (s : Finset ι) (v : ι → E) :
    ∑ ε : ι → Bool, ‖signSum s v ε‖ ^ 2 =
      Fintype.card (ι → Bool) * ∑ i ∈ s, ‖v i‖ ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp [signSum]
  | insert j s hj ih =>
    rw [sum_flip j]
    simp_rw [pair_insert hj v _ (fun x => x ^ 2)]
    have h : ∀ ε, (‖signSum s v ε + v j‖ ^ 2 + ‖signSum s v ε - v j‖ ^ 2) / 2 =
        ‖signSum s v ε‖ ^ 2 + ‖v j‖ ^ 2 := fun ε => by
      rw [norm_add_sq_real, norm_sub_sq_real]
      ring
    simp_rw [h]
    rw [Finset.sum_add_distrib, ih, Finset.sum_insert hj, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    ring

private lemma fourth_moment (s : Finset ι) (v : ι → E) :
    ∑ ε : ι → Bool, ‖signSum s v ε‖ ^ 4 ≤
      Fintype.card (ι → Bool) * (3 * (∑ i ∈ s, ‖v i‖ ^ 2) ^ 2) := by
  induction s using Finset.induction_on with
  | empty => simp [signSum]
  | insert j s hj ih =>
    rw [sum_flip j]
    simp_rw [pair_insert hj v _ (fun x => x ^ 4)]
    have h : ∀ ε, (‖signSum s v ε + v j‖ ^ 4 + ‖signSum s v ε - v j‖ ^ 4) / 2 ≤
        ‖signSum s v ε‖ ^ 4 + 6 * ‖v j‖ ^ 2 * ‖signSum s v ε‖ ^ 2 + ‖v j‖ ^ 4 := fun ε => by
      have h1 := norm_add_sq_real (signSum s v ε) (v j)
      have h2 := norm_sub_sq_real (signSum s v ε) (v j)
      have h3 := abs_real_inner_le_norm (signSum s v ε) (v j)
      have h4 : inner ℝ (signSum s v ε) (v j) ^ 2 ≤ ‖signSum s v ε‖ ^ 2 * ‖v j‖ ^ 2 := by
        rw [← mul_pow, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h3 2
      have h5 : ∀ x : ℝ, x ^ 4 = (x ^ 2) ^ 2 := fun x => by ring
      rw [h5 ‖signSum s v ε + v j‖, h5 ‖signSum s v ε - v j‖, h1, h2]
      nlinarith
    calc ∑ ε, (‖signSum s v ε + v j‖ ^ 4 + ‖signSum s v ε - v j‖ ^ 4) / 2
        ≤ ∑ ε, (‖signSum s v ε‖ ^ 4 + 6 * ‖v j‖ ^ 2 * ‖signSum s v ε‖ ^ 2 + ‖v j‖ ^ 4) :=
          Finset.sum_le_sum fun ε _ => h ε
      _ = (∑ ε, ‖signSum s v ε‖ ^ 4) + 6 * ‖v j‖ ^ 2 * (∑ ε, ‖signSum s v ε‖ ^ 2) +
            Fintype.card (ι → Bool) * ‖v j‖ ^ 4 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := by
          rw [second_moment, Finset.sum_insert hj]
          have : (0 : ℝ) ≤ Fintype.card (ι → Bool) * ‖v j‖ ^ 4 := by positivity
          nlinarith

end Moments

/-- The lower bound for the moment of order `p` from the second and the fourth moment, for a finite
mean. -/
private lemma moment_lower {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Type) [Fintype Ω] (w : ℝ) (x : Ω → ℝ) (V : ℝ), 0 ≤ w → (∀ ω, 0 ≤ x ω) →
      0 ≤ V → w * Fintype.card Ω = 1 → w * ∑ ω, x ω ^ 2 = V → w * ∑ ω, x ω ^ 4 ≤ 9 * V ^ 2 →
      V ^ (p / 2) ≤ C * (w * ∑ ω, x ω ^ p) := by
  rcases le_or_gt 2 p with h2 | h2
  · refine ⟨2 ^ (p / 2), by positivity, fun Ω _ w x V hw hx hV hw1 hV2 _ => ?_⟩
    have hS : 0 ≤ w * ∑ ω, x ω ^ p :=
      mul_nonneg hw (Finset.sum_nonneg fun ω _ => Real.rpow_nonneg (hx ω) _)
    rcases hV.eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow (by positivity)]
      positivity
    set t := √(V / 2) with ht
    have ht0 : 0 < t := Real.sqrt_pos.2 (by positivity)
    have ht2 : t ^ 2 = V / 2 := Real.sq_sqrt (by positivity)
    have hpt : ∀ ω, x ω ^ 2 ≤ t ^ 2 + t ^ (2 - p) * x ω ^ p := fun ω => by
      rcases le_or_gt (x ω) t with h | h
      · have h3 := pow_le_pow_left₀ (hx ω) h 2
        have h4 : 0 ≤ t ^ (2 - p) * x ω ^ p := mul_nonneg (by positivity) (Real.rpow_nonneg (hx ω) _)
        linarith
      · have hx0 : 0 < x ω := ht0.trans h
        have h3 : x ω ^ (2 - p) ≤ t ^ (2 - p) :=
          Real.rpow_le_rpow_of_nonpos ht0 h.le (by linarith)
        have h4 : x ω ^ 2 = x ω ^ (2 - p) * x ω ^ p := by
          rw [← Real.rpow_add hx0, sub_add_cancel, Real.rpow_two]
        have h5 := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hx0.le p)
        nlinarith [sq_nonneg t]
    have h3 : V ≤ t ^ 2 + t ^ (2 - p) * (w * ∑ ω, x ω ^ p) := by
      calc V = w * ∑ ω, x ω ^ 2 := hV2.symm
        _ ≤ w * ∑ ω, (t ^ 2 + t ^ (2 - p) * x ω ^ p) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => hpt ω) hw
        _ = (w * Fintype.card Ω) * t ^ 2 + t ^ (2 - p) * (w * ∑ ω, x ω ^ p) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          ring
        _ = _ := by rw [hw1, one_mul]
    have h4 : t ^ 2 ≤ t ^ (2 - p) * (w * ∑ ω, x ω ^ p) := by linarith
    have h5 : t ^ p ≤ w * ∑ ω, x ω ^ p := by
      have h6 : t ^ 2 = t ^ (2 - p) * t ^ p := by
        rw [← Real.rpow_add ht0, sub_add_cancel, Real.rpow_two]
      rw [h6] at h4
      exact le_of_mul_le_mul_left h4 (by positivity)
    have h7 : V ^ (p / 2) = 2 ^ (p / 2) * t ^ p := by
      have h8 : t ^ p = (V / 2) ^ (p / 2) := by
        rw [← ht2, ← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le]
        congr 1
        push_cast
        ring
      rw [h8, ← Real.mul_rpow (by norm_num) (by positivity), mul_div_cancel₀ V two_ne_zero]
    rw [h7]
    exact mul_le_mul_of_nonneg_left h5 (by positivity)
  · refine ⟨2 * 18 ^ ((2 - p) / 2), by positivity, fun Ω _ w x V hw hx hV hw1 hV2 hV4 => ?_⟩
    have hS : 0 ≤ w * ∑ ω, x ω ^ p :=
      mul_nonneg hw (Finset.sum_nonneg fun ω _ => Real.rpow_nonneg (hx ω) _)
    rcases hV.eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow (by positivity)]
      positivity
    set t := √(18 * V) with ht
    have ht0 : 0 < t := Real.sqrt_pos.2 (by positivity)
    have ht2 : t ^ 2 = 18 * V := Real.sq_sqrt (by positivity)
    have hpt : ∀ ω, x ω ^ 2 ≤ t ^ (2 - p) * x ω ^ p + (t ^ 2)⁻¹ * x ω ^ 4 := fun ω => by
      rcases le_or_gt (x ω) t with h | h
      · have h3 : x ω ^ 2 ≤ t ^ (2 - p) * x ω ^ p := by
          rcases (hx ω).eq_or_lt with hx0 | hx0
          · rw [← hx0, Real.zero_rpow hp.ne']
            simp
          · have h3 : x ω ^ (2 - p) ≤ t ^ (2 - p) :=
              Real.rpow_le_rpow hx0.le h (by linarith)
            have h4 : x ω ^ 2 = x ω ^ (2 - p) * x ω ^ p := by
              rw [← Real.rpow_add hx0, sub_add_cancel, Real.rpow_two]
            rw [h4]
            exact mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hx0.le p)
        have h4 : 0 ≤ (t ^ 2)⁻¹ * x ω ^ 4 := by positivity
        linarith
      · have h3 : x ω ^ 2 ≤ (t ^ 2)⁻¹ * x ω ^ 4 := by
          rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
          have := pow_le_pow_left₀ ht0.le h.le 2
          nlinarith [sq_nonneg (x ω)]
        have h4 : 0 ≤ t ^ (2 - p) * x ω ^ p := mul_nonneg (by positivity) (Real.rpow_nonneg (hx ω) _)
        linarith
    have h3 : V ≤ t ^ (2 - p) * (w * ∑ ω, x ω ^ p) + V / 2 := by
      calc V = w * ∑ ω, x ω ^ 2 := hV2.symm
        _ ≤ w * ∑ ω, (t ^ (2 - p) * x ω ^ p + (t ^ 2)⁻¹ * x ω ^ 4) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => hpt ω) hw
        _ = t ^ (2 - p) * (w * ∑ ω, x ω ^ p) + (t ^ 2)⁻¹ * (w * ∑ ω, x ω ^ 4) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          ring
        _ ≤ t ^ (2 - p) * (w * ∑ ω, x ω ^ p) + (t ^ 2)⁻¹ * (9 * V ^ 2) := by gcongr
        _ = _ := by
          rw [ht2]
          field_simp
          ring
    have h4 : V ≤ 2 * (t ^ (2 - p) * (w * ∑ ω, x ω ^ p)) := by linarith
    have h5 : t ^ (2 - p) = 18 ^ ((2 - p) / 2) * V ^ ((2 - p) / 2) := by
      have h8 : t ^ (2 - p) = (18 * V) ^ ((2 - p) / 2) := by
        rw [← ht2, ← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le]
        congr 1
        push_cast
        ring
      rw [h8, Real.mul_rpow (by norm_num) hV]
    have h6 : V = V ^ ((2 - p) / 2) * V ^ (p / 2) := by
      rw [← Real.rpow_add h0]
      conv_lhs => rw [← Real.rpow_one V]
      congr 1
      ring
    have h7 : V ^ ((2 - p) / 2) * V ^ (p / 2) ≤
        V ^ ((2 - p) / 2) * (2 * 18 ^ ((2 - p) / 2) * (w * ∑ ω, x ω ^ p)) := by
      rw [← h6]
      refine h4.trans (le_of_eq ?_)
      rw [h5]
      ring
    exact le_of_mul_le_mul_left h7 (by positivity)

/-- The square function of a double array is dominated by its signed sums, in the mean over all
signs. -/
theorem khintchine_double {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s t : Finset ℤ) (c : ℤ → ℤ → ℂ),
      (∑ l ∈ s, ∑ k ∈ t, ‖c l k‖ ^ 2) ^ (p / 2) ≤
        C * (((2 : ℝ) ^ (s.card + t.card))⁻¹ * ∑ ε : s → Bool, ∑ δ : t → Bool,
          ‖∑ l : s, ∑ k : t, ((boolSignR (ε l) * boolSignR (δ k) : ℝ) : ℂ) * c l k‖ ^ p) := by
  classical
  obtain ⟨C, hC, h⟩ := moment_lower hp
  refine ⟨C, hC, fun s t c => ?_⟩
  -- the columns as vectors, and the signed sums of the rows
  set v : t → EuclideanSpace ℂ s := fun k => WithLp.toLp 2 fun l : s => c l k with hv
  set Y : (t → Bool) → s → ℂ := fun δ l => ∑ k : t, ((boolSignR (δ k) : ℝ) : ℂ) * c l k with hY
  set x : (s → Bool) × (t → Bool) → ℝ := fun ω =>
    ‖∑ l : s, ∑ k : t, ((boolSignR (ω.1 l) * boolSignR (ω.2 k) : ℝ) : ℂ) * c l k‖ with hx
  have hxY : ∀ ω, x ω = ‖signSum Finset.univ (Y ω.2) ω.1‖ := fun ω => by
    rw [signSum]
    refine congrArg norm ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hY, Complex.real_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  have hYv : ∀ δ, ∑ l, ‖Y δ l‖ ^ 2 = ‖signSum Finset.univ v δ‖ ^ 2 := fun δ => by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 2
    rw [hY, signSum, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [hv]
  have hvn : ∑ k, ‖v k‖ ^ 2 = ∑ l ∈ s, ∑ k ∈ t, ‖c l k‖ ^ 2 := by
    simp_rw [EuclideanSpace.norm_sq_eq, hv]
    rw [Finset.sum_comm, ← Finset.sum_coe_sort s]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_coe_sort t fun k => ‖c l k‖ ^ 2
  have hcs : (Fintype.card (s → Bool) : ℝ) = 2 ^ s.card := by simp
  have hct : (Fintype.card (t → Bool) : ℝ) = 2 ^ t.card := by simp
  have hw : ((2 : ℝ) ^ (s.card + t.card))⁻¹ * (2 ^ s.card * 2 ^ t.card) = 1 := by
    rw [← pow_add]
    exact inv_mul_cancel₀ (by positivity)
  have hmain := h ((s → Bool) × (t → Bool)) ((2 : ℝ) ^ (s.card + t.card))⁻¹ x
    (∑ l ∈ s, ∑ k ∈ t, ‖c l k‖ ^ 2) (by positivity) (fun ω => norm_nonneg _)
    (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun k _ => sq_nonneg _) ?_ ?_ ?_
  · rwa [Fintype.sum_prod_type] at hmain
  · rw [Fintype.card_prod, Nat.cast_mul, hcs, hct]
    exact hw
  · rw [Fintype.sum_prod_type_right]
    simp_rw [hxY, second_moment, hYv]
    rw [← Finset.mul_sum, second_moment, hvn, hcs, hct, ← mul_assoc (2 ^ s.card : ℝ), ← mul_assoc,
      hw, one_mul]
  · rw [Fintype.sum_prod_type_right]
    calc ((2 : ℝ) ^ (s.card + t.card))⁻¹ * ∑ δ : t → Bool, ∑ ε : s → Bool, x (ε, δ) ^ 4
        ≤ ((2 : ℝ) ^ (s.card + t.card))⁻¹ * ∑ δ : t → Bool,
            2 ^ s.card * (3 * ‖signSum Finset.univ v δ‖ ^ 4) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun δ _ => ?_) (by positivity)
          simp_rw [hxY]
          refine (fourth_moment Finset.univ (Y δ)).trans (le_of_eq ?_)
          rw [hYv, hcs]
          ring
      _ = ((2 : ℝ) ^ (s.card + t.card))⁻¹ * (2 ^ s.card * (3 *
            ∑ δ : t → Bool, ‖signSum Finset.univ v δ‖ ^ 4)) := by
          rw [Finset.mul_sum Finset.univ _ (3 : ℝ), Finset.mul_sum Finset.univ _ ((2 : ℝ) ^ s.card)]
      _ ≤ ((2 : ℝ) ^ (s.card + t.card))⁻¹ * (2 ^ s.card * (3 *
            (2 ^ t.card * (3 * (∑ l ∈ s, ∑ k ∈ t, ‖c l k‖ ^ 2) ^ 2)))) := by
          have h4 := fourth_moment Finset.univ v
          rw [hvn, hct] at h4
          gcongr
      _ = (((2 : ℝ) ^ (s.card + t.card))⁻¹ * (2 ^ s.card * 2 ^ t.card)) *
            (9 * (∑ l ∈ s, ∑ k ∈ t, ‖c l k‖ ^ 2) ^ 2) := by ring
      _ = _ := by rw [hw, one_mul]

end ConeMultiplier
