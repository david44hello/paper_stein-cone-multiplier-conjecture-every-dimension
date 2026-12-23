/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Fefferman.Radius

/-!
# From the ball to many half spaces, for functions with disjoint supports
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.Wave
open scoped ENNReal NNReal SchwartzMap FourierTransform RealInnerProductSpace

/-! ### Signs -/

/-- The sign that belongs to a truth value. -/
private noncomputable def sgn (b : Bool) : ℂ := if b then 1 else -1

private lemma sgn_not (b : Bool) : sgn (!b) = -sgn b := by
  cases b <;> simp [sgn]

private lemma norm_sgn (b : Bool) : ‖sgn b‖ = 1 := by
  cases b <;> simp [sgn]

private lemma sgn_pair (b : Bool) (a z : ℂ) :
    ‖sgn b * a + z‖ ^ 2 + ‖sgn (!b) * a + z‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖z‖ ^ 2) := by
  have h := parallelogram_law_with_norm ℝ z (sgn b * a)
  have h1 : ‖sgn b * a‖ = ‖a‖ := by rw [norm_mul, norm_sgn, one_mul]
  have h2 : sgn (!b) * a + z = z - sgn b * a := by rw [sgn_not]; ring
  rw [h2, add_comm (sgn b * a) z]
  rw [h1] at h
  linarith

/-- The change of one sign. -/
private def flipSign {K : Type*} [DecidableEq K] (j : K) : Equiv.Perm (K → Bool) :=
  Function.Involutive.toPerm (fun ε => Function.update ε j (!ε j)) fun ε => by
    funext i
    by_cases h : i = j
    · subst h
      simp
    · simp [h]

private lemma flipSign_self {K : Type*} [DecidableEq K] (j : K) (ε : K → Bool) :
    flipSign j ε j = !ε j := by
  simp [flipSign, Function.Involutive.toPerm]

private lemma flipSign_ne {K : Type*} [DecidableEq K] {j i : K} (h : i ≠ j) (ε : K → Bool) :
    flipSign j ε i = ε i := by
  simp [flipSign, Function.Involutive.toPerm, h]

private lemma sum_sgn_sq {K : Type*} [Fintype K] [DecidableEq K] (s : Finset K) (a : K → ℂ) :
    ∑ ε : K → Bool, ‖∑ k ∈ s, sgn (ε k) * a k‖ ^ 2 =
      Fintype.card (K → Bool) * ∑ k ∈ s, ‖a k‖ ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have h2 : 2 * ∑ ε : K → Bool, ‖∑ k ∈ insert j s, sgn (ε k) * a k‖ ^ 2 =
        ∑ ε : K → Bool, 2 * (‖a j‖ ^ 2 + ‖∑ k ∈ s, sgn (ε k) * a k‖ ^ 2) := by
      rw [two_mul]
      nth_rewrite 2 [← Equiv.sum_comp (flipSign j)]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ε _ => ?_
      have h3 : ∑ k ∈ s, sgn (flipSign j ε k) * a k = ∑ k ∈ s, sgn (ε k) * a k :=
        Finset.sum_congr rfl fun i hi => by
          rw [flipSign_ne (fun h => hj (by rwa [h] at hi)) ε]
      rw [Finset.sum_insert hj, Finset.sum_insert hj, h3, flipSign_self]
      exact sgn_pair _ _ _
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ih, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at h2
    rw [Finset.sum_insert hj]
    linarith

private lemma enorm_sq_eq (z : ℂ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg z), ofReal_norm]

/-- The mean over all signs, for the norms with values in `[0, ∞]`. -/
private lemma sum_sgn_enorm_sq {K : Type*} [Fintype K] [DecidableEq K] (a : K → ℂ) :
    ∑ ε : K → Bool, ‖∑ k, sgn (ε k) * a k‖ₑ ^ 2 =
      Fintype.card (K → Bool) * ∑ k, ‖a k‖ₑ ^ 2 := by
  simp_rw [enorm_sq_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity,
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, sum_sgn_sq,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

/-! ### Hölder -/

private lemma eLpNorm_rpow_eq_lintegral {d : ℕ} {μ : Measure (Space d)} {p : ℝ} (hp : 0 < p) {F : Space d → ℂ}
    (hF : Continuous F) : eLpNorm F (ENNReal.ofReal p) μ ^ p = ∫⁻ x, ‖F x‖ₑ ^ p ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top
    hF.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp.ne', ENNReal.rpow_one]

/-- The integral of a square over `E`, with the norm in `L^p`. -/
private lemma setLIntegral_sq_le {d : ℕ} {p : ℝ} (hp : 2 < p) {F : Space d → ℂ} (hF : Continuous F)
    (E : Set (Space d)) :
    ∫⁻ x in E, ‖F x‖ₑ ^ 2 ≤
      volume E ^ (1 - 2 / p) * eLpNorm F (ENNReal.ofReal p) volume ^ 2 := by
  have h1 : ∫⁻ x in E, ‖F x‖ₑ ^ 2 = eLpNorm F (ENNReal.ofReal 2) (volume.restrict E) ^ 2 := by
    have h := eLpNorm_rpow_eq_lintegral (p := 2) (μ := volume.restrict E) (by norm_num) hF
    simp only [ENNReal.rpow_two] at h
    exact h.symm
  have h2 : eLpNorm F (ENNReal.ofReal 2) (volume.restrict E) ≤
      eLpNorm F (ENNReal.ofReal p) volume * volume E ^ (1 / 2 - 1 / p) := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict E) (f := F)
      (ENNReal.ofReal_le_ofReal hp.le) hF.aestronglyMeasurable
    rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by linarith),
      Measure.restrict_apply_univ] at h
    exact h.trans (mul_le_mul' (eLpNorm_mono_measure F Measure.restrict_le_self) le_rfl)
  have h3 : (volume E ^ (1 / 2 - 1 / p)) ^ 2 = volume E ^ (1 - 2 / p) := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    congr 1
    ring
  rw [h1]
  calc _ ≤ (eLpNorm F (ENNReal.ofReal p) volume * volume E ^ (1 / 2 - 1 / p)) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, h3, mul_comm]

private lemma eLpNorm_sq_eq {d : ℕ} {p : ℝ} (hp : 0 < p) {F : Space d → ℂ} (hF : Continuous F) :
    eLpNorm F (ENNReal.ofReal p) volume ^ 2 = (∫⁻ x, ‖F x‖ₑ ^ p) ^ (2 / p) := by
  rw [← eLpNorm_rpow_eq_lintegral hp hF, ← ENNReal.rpow_mul,
    mul_div_cancel₀ _ hp.ne', ENNReal.rpow_two]

/-! ### Disjoint supports -/

private lemma enorm_sum_rpow_le {K : Type*} [Fintype K] {p : ℝ} (hp : 0 < p) (c a : K → ℂ)
    (hc : ∀ k, ‖c k‖ = 1) (ha : ∀ k l, k ≠ l → a k = 0 ∨ a l = 0) :
    ‖∑ k, c k * a k‖ₑ ^ p ≤ ∑ k, ‖a k‖ₑ ^ p := by
  by_cases h : ∃ k, a k ≠ 0
  · obtain ⟨k, hk⟩ := h
    have h1 : ∑ l, c l * a l = c k * a k := by
      refine Finset.sum_eq_single k (fun l _ hl => ?_) (fun h => absurd (Finset.mem_univ k) h)
      rw [(ha l k hl).resolve_right hk, mul_zero]
    have h2 : ‖c k‖ₑ = 1 := by rw [← ofReal_norm, hc, ENNReal.ofReal_one]
    rw [h1, enorm_mul, h2, one_mul]
    exact Finset.single_le_sum (f := fun l => ‖a l‖ₑ ^ p) (fun _ _ => zero_le) (Finset.mem_univ k)
  · push Not at h
    simp [h, hp]

/-! ### Balls of a fixed radius -/

/-- The bound for one choice of the signs. -/
private lemma lintegral_signed_le {d : ℕ} {p : ℝ} (hp : 2 < p) {C : ℝ≥0}
    (hC : ∀ g : 𝓢(Space d, ℂ), eLpNorm (ballOp 0 g) (ENNReal.ofReal p) ≤ C * eLpNorm g (ENNReal.ofReal p))
    {K : Type*} [Fintype K] {R : ℝ} (hR : 0 < R) (g : K → 𝓢(Space d, ℂ))
    (hg : ∀ x k l, k ≠ l → g k x = 0 ∨ g l x = 0) (E : Set (Space d)) (ε : K → Bool) :
    ∫⁻ x in E, ‖∑ k, sgn (ε k) * shiftedBallOp R 0 (g k) x‖ₑ ^ 2 ≤
      C ^ 2 * volume E ^ (1 - 2 / p) * (∑ k, ∫⁻ x, ‖g k x‖ₑ ^ p) ^ (2 / p) := by
  have hp0 : 0 < p := by linarith
  set G : 𝓢(Space d, ℂ) := ∑ k, sgn (ε k) • g k with hG
  have hGx : ∀ x, G x = ∑ k, sgn (ε k) * g k x := fun x => by
    simp [hG]
  have h1 : ∫⁻ x, ‖G x‖ₑ ^ p ≤ ∑ k, ∫⁻ x, ‖g k x‖ₑ ^ p := by
    rw [← lintegral_finsetSum _ fun k _ => (g k).continuous.measurable.enorm.pow_const p]
    refine lintegral_mono fun x => ?_
    rw [hGx]
    exact enorm_sum_rpow_le hp0 _ _ (fun k => norm_sgn _) (hg x)
  simp_rw [← shiftedBallOp_sum R 0 (fun k => sgn (ε k)) g]
  calc _ ≤ volume E ^ (1 - 2 / p) * eLpNorm (shiftedBallOp R 0 G) (ENNReal.ofReal p) volume ^ 2 :=
        setLIntegral_sq_le hp (continuous_shiftedBallOp R 0 G) E
    _ ≤ volume E ^ (1 - 2 / p) * (C * eLpNorm G (ENNReal.ofReal p) volume) ^ 2 := by
        gcongr
        exact shiftedBallOp_zero_bound hC hR G
    _ = C ^ 2 * volume E ^ (1 - 2 / p) * (∫⁻ x, ‖G x‖ₑ ^ p) ^ (2 / p) := by
        rw [mul_pow, eLpNorm_sq_eq hp0 G.continuous]
        ring
    _ ≤ _ := by gcongr

/-- The joint bound for balls with the centre `0`. -/
private lemma sum_centred_le {d : ℕ} {p : ℝ} (hp : 2 < p) {C : ℝ≥0}
    (hC : ∀ g : 𝓢(Space d, ℂ), eLpNorm (ballOp 0 g) (ENNReal.ofReal p) ≤ C * eLpNorm g (ENNReal.ofReal p))
    {K : Type*} [Fintype K] {R : ℝ} (hR : 0 < R) (g : K → 𝓢(Space d, ℂ))
    (hg : ∀ x k l, k ≠ l → g k x = 0 ∨ g l x = 0) (E : Set (Space d)) :
    ∫⁻ x in E, ∑ k, ‖shiftedBallOp R 0 (g k) x‖ₑ ^ 2 ≤
      C ^ 2 * volume E ^ (1 - 2 / p) * (∑ k, ∫⁻ x, ‖g k x‖ₑ ^ p) ^ (2 / p) := by
  classical
  set B := (C : ℝ≥0∞) ^ 2 * volume E ^ (1 - 2 / p) * (∑ k, ∫⁻ x, ‖g k x‖ₑ ^ p) ^ (2 / p)
  have hA : ∀ k, Continuous (shiftedBallOp R 0 (g k)) := fun k => continuous_shiftedBallOp R 0 (g k)
  have hm : Measurable fun x => ∑ k, ‖shiftedBallOp R 0 (g k) x‖ₑ ^ 2 :=
    Finset.measurable_fun_sum _ fun k _ => (hA k).measurable.enorm.pow_const 2
  have h : (Fintype.card (K → Bool) : ℝ≥0∞) *
      ∫⁻ x in E, ∑ k, ‖shiftedBallOp R 0 (g k) x‖ₑ ^ 2 ≤ Fintype.card (K → Bool) * B := by
    rw [← lintegral_const_mul _ hm,
      lintegral_congr fun x => (sum_sgn_enorm_sq fun k => shiftedBallOp R 0 (g k) x).symm,
      lintegral_finsetSum _ fun ε _ => (Continuous.measurable (by fun_prop)).enorm.pow_const 2]
    refine (Finset.sum_le_sum fun ε _ => lintegral_signed_le hp hC hR g hg E ε).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (ENNReal.mul_le_mul_iff_right (by simp) (ENNReal.natCast_ne_top _)).mp h

/-- The joint bound for balls with the centres `R v k`. -/
private lemma sum_shifted_le {d : ℕ} {p : ℝ} (hp : 2 < p) {C : ℝ≥0}
    (hC : ∀ g : 𝓢(Space d, ℂ), eLpNorm (ballOp 0 g) (ENNReal.ofReal p) ≤ C * eLpNorm g (ENNReal.ofReal p))
    {K : Type*} [Fintype K] {R : ℝ} (hR : 0 < R) (v : K → Space d) (f : K → 𝓢(Space d, ℂ))
    (hf : ∀ x k l, k ≠ l → f k x = 0 ∨ f l x = 0) (E : Set (Space d)) :
    ∫⁻ x in E, ∑ k, ‖shiftedBallOp R (v k) (f k) x‖ₑ ^ 2 ≤
      C ^ 2 * volume E ^ (1 - 2 / p) * (∑ k, ∫⁻ x, ‖f k x‖ₑ ^ p) ^ (2 / p) := by
  choose g hg1 hg2 using fun k => exists_modulated R (v k) (f k)
  have e1 : ∀ k x, ‖g k x‖ₑ = ‖f k x‖ₑ := fun k x => by
    rw [← ofReal_norm, hg1, ofReal_norm]
  have e2 : ∀ k x, ‖shiftedBallOp R 0 (g k) x‖ₑ = ‖shiftedBallOp R (v k) (f k) x‖ₑ := fun k x => by
    rw [← ofReal_norm, hg2, ofReal_norm]
  have e0 : ∀ k x, f k x = 0 → g k x = 0 := fun k x h => by
    rw [← norm_eq_zero, hg1, h, norm_zero]
  have h := sum_centred_le hp hC hR g (fun x k l hkl => (hf x k l hkl).imp (e0 k x) (e0 l x)) E
  simpa only [e1, e2] using h

/-! ### The limit -/

/-- If the multiplier of the unit ball is bounded on `L^p`, `p > 2`, then many half spaces satisfy a joint
bound on every set `E`, with a power of the measure of `E`. The functions `f k` have disjoint supports. -/
theorem sum_halfSpaceOp_le {d : ℕ} {p : ℝ} (hp : 2 < p) {C : ℝ≥0}
    (hC : ∀ g : 𝓢(Space d, ℂ), eLpNorm (ballOp 0 g) (ENNReal.ofReal p) ≤ C * eLpNorm g (ENNReal.ofReal p))
    {K : Type*} [Fintype K] (v : K → Space d) (hv : ∀ k, ‖v k‖ = 1) (f : K → 𝓢(Space d, ℂ))
    (hf : ∀ x k l, k ≠ l → f k x = 0 ∨ f l x = 0) {E : Set (Space d)} (_hE : MeasurableSet E) :
    ∑ k, ∫⁻ x in E, ‖halfSpaceOp (v k) (f k) x‖ₑ ^ 2 ≤
      C ^ 2 * volume E ^ (1 - 2 / p) * (∑ k, ∫⁻ x, ‖f k x‖ₑ ^ p) ^ (2 / p) := by
  have hm : ∀ R : ℝ, Measurable fun x => ∑ k, ‖shiftedBallOp R (v k) (f k) x‖ₑ ^ 2 := fun R =>
    Finset.measurable_fun_sum _ fun k _ =>
      (continuous_shiftedBallOp R (v k) (f k)).measurable.enorm.pow_const 2
  have hlim : ∀ x, Tendsto (fun j : ℕ => ∑ k, ‖shiftedBallOp ((j : ℝ) + 1) (v k) (f k) x‖ₑ ^ 2) atTop
      (𝓝 (∑ k, ‖halfSpaceOp (v k) (f k) x‖ₑ ^ 2)) := fun x =>
    tendsto_finsetSum _ fun k _ =>
      ENNReal.Tendsto.pow (tendsto_shiftedBallOp (hv k) (f k) x).enorm
  have hmk : ∀ k, Measurable (halfSpaceOp (v k) (f k)) := fun k =>
    measurable_of_tendsto_metrizable
      (fun j : ℕ => (continuous_shiftedBallOp ((j : ℝ) + 1) (v k) (f k)).measurable)
      (tendsto_pi_nhds.mpr fun x => tendsto_shiftedBallOp (hv k) (f k) x)
  rw [← lintegral_finsetSum _ fun k _ => (hmk k).enorm.pow_const 2]
  calc _ = ∫⁻ x in E, liminf (fun j : ℕ => ∑ k, ‖shiftedBallOp ((j : ℝ) + 1) (v k) (f k) x‖ₑ ^ 2) atTop :=
        lintegral_congr fun x => (hlim x).liminf_eq.symm
    _ ≤ liminf (fun j : ℕ => ∫⁻ x in E, ∑ k, ‖shiftedBallOp ((j : ℝ) + 1) (v k) (f k) x‖ₑ ^ 2) atTop :=
        lintegral_liminf_le fun j => hm _
    _ ≤ _ := by
        refine (liminf_le_liminf (Eventually.of_forall fun j : ℕ =>
          sum_shifted_le hp hC (by positivity : (0 : ℝ) < (j : ℝ) + 1) v f hf E)).trans ?_
        rw [liminf_const]

end ConeMultiplier
