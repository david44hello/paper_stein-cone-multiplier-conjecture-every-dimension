/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Many.InteriorSymbol

/-!
# The interior over many octaves: the derivative in the aperture

`∂_b Φ(1 - |ξ|²/(2^j b τ)²) = (2/b) Ψ(1 - |ξ|²/(2^j b τ)²)` with `Ψ(y) = Φ'(y) (1 - y)`. So the
operator at the aperture `2^j a` is the operator at `2^j` plus an integral over `b ∈ [1, a]`.
-/

@[expose] public section

namespace ConeMultiplier.Interior

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

variable {n : ℕ}

/-! ### The profile of the derivative -/

/-- The profile `Φ'(y) (1 - y)`. -/
noncomputable def derivProfile (Φ : ℝ → ℝ) (y : ℝ) : ℝ := deriv Φ y * (1 - y)

theorem contDiff_derivProfile {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) : ContDiff ℝ ∞ (derivProfile Φ) := by
  have h : ContDiff ℝ ∞ (deriv Φ) := (contDiff_infty_iff_deriv.1 hΦ).2
  exact h.mul (contDiff_const.sub contDiff_id)

theorem hasCompactSupport_derivProfile {Φ : ℝ → ℝ} (hc : HasCompactSupport Φ) :
    HasCompactSupport (derivProfile Φ) := hc.deriv.mul_right

theorem derivProfile_of_nonpos {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hs : ∀ y, y ≤ 0 → Φ y = 0) :
    ∀ y, y ≤ 0 → derivProfile Φ y = 0 := by
  intro y hy
  have hd : DifferentiableAt ℝ Φ y := (hΦ.differentiable (by simp)).differentiableAt
  have h1 : derivWithin Φ (Iic y) y = deriv Φ y :=
    hd.derivWithin (uniqueDiffWithinAt_Iic y)
  have h2 : derivWithin Φ (Iic y) y = derivWithin (fun _ => (0 : ℝ)) (Iic y) y :=
    derivWithin_congr (fun x hx => hs x (le_trans hx hy)) (hs y hy)
  rw [derivProfile, ← h1, h2, derivWithin_fun_const, Pi.zero_apply, zero_mul]

/-! ### The derivative of the symbol in the aperture -/

theorem coneHeight_mul (c b : ℝ) (w : Spacetime n) :
    coneHeight (c * b) w = 1 - spatialNorm w ^ 2 / (c * temporal w) ^ 2 * (b ^ 2)⁻¹ := by
  rw [coneHeight, show (c * b * temporal w) ^ 2 = (c * temporal w) ^ 2 * b ^ 2 by ring,
    ← div_div, div_eq_mul_inv _ (b ^ 2)]

theorem hasDerivAt_height {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (c : ℝ) {b : ℝ} (hb : 0 < b)
    (w : Spacetime n) : HasDerivAt (fun b => Φ (coneHeight (c * b) w))
      (2 / b * derivProfile Φ (coneHeight (c * b) w)) b := by
  have h1 : HasDerivAt (fun b : ℝ => coneHeight (c * b) w)
      (2 / b * (1 - coneHeight (c * b) w)) b := by
    simp only [coneHeight_mul]
    have h2 := (((hasDerivAt_pow 2 b).inv (pow_ne_zero 2 hb.ne')).const_mul
      (spatialNorm w ^ 2 / (c * temporal w) ^ 2)).const_sub 1
    refine h2.congr_deriv ?_
    have hb0 := hb.ne'
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp
    ring
  have h3 : HasDerivAt Φ (deriv Φ (coneHeight (c * b) w)) (coneHeight (c * b) w) :=
    (hΦ.differentiable (by simp)).differentiableAt.hasDerivAt
  refine (h3.comp b h1).congr_deriv ?_
  rw [derivProfile]
  ring

theorem continuousOn_coneHeight (c : ℝ) (w : Spacetime n) :
    ContinuousOn (fun b : ℝ => coneHeight (c * b) w) (Ioi 0) := by
  simp only [coneHeight_mul]
  refine continuousOn_const.sub (continuousOn_const.mul ?_)
  exact (continuousOn_pow 2).inv₀ fun b hb => pow_ne_zero 2 (ne_of_gt hb)

/-- The symbol at the aperture `c a` from the symbol at the aperture `c`. -/
theorem height_eq_integral {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (c : ℝ) {a : ℝ} (ha : 1 ≤ a)
    (w : Spacetime n) : Φ (coneHeight (c * a) w) = Φ (coneHeight (c * 1) w) +
      ∫ b in (1 : ℝ)..a, 2 / b * derivProfile Φ (coneHeight (c * b) w) := by
  have hsub : uIcc 1 a ⊆ Ioi (0 : ℝ) := fun b hb => by
    rw [uIcc_of_le ha] at hb
    exact lt_of_lt_of_le one_pos hb.1
  have hcont : ContinuousOn (fun b : ℝ => 2 / b * derivProfile Φ (coneHeight (c * b) w))
      (uIcc 1 a) := by
    refine (continuousOn_const.div continuousOn_id fun b hb => ne_of_gt (hsub hb)).mul ?_
    exact (contDiff_derivProfile hΦ).continuous.comp_continuousOn
      ((continuousOn_coneHeight c w).mono hsub)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun b hb => hasDerivAt_height hΦ c (hsub hb) w) hcont.intervalIntegrable]
  ring

/-! ### Measurability in the aperture -/

theorem measurable_coneHeight_joint (c : ℝ) :
    Measurable fun q : ℝ × Spacetime n => coneHeight (c * q.1) q.2 := by
  have htm : Measurable (temporal : Spacetime n → ℝ) := by unfold temporal; fun_prop
  have hsm : Measurable (spatialNorm : Spacetime n → ℝ) := by unfold spatialNorm; fun_prop
  unfold coneHeight
  exact measurable_const.sub (((hsm.comp measurable_snd).pow_const 2).div
    (((measurable_const.mul measurable_fst).mul (htm.comp measurable_snd)).pow_const 2))

theorem measurable_heightSymbol_joint {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ) (c : ℝ) :
    Measurable fun q : ℝ × Spacetime n => heightSymbol Ψ (c * q.1) q.2 :=
  Complex.measurable_ofReal.comp (hΨ.comp (measurable_coneHeight_joint c))

theorem continuous_fourier_schwartz (f : 𝓢(Spacetime n, ℂ)) :
    Continuous (𝓕 (f : Spacetime n → ℂ)) := by
  rw [← SchwartzMap.fourier_coe]
  exact (𝓕 f).continuous

/-- The operators are measurable in the aperture and in the point together. -/
theorem measurable_symbolOp_joint {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ) (c : ℝ)
    (f : 𝓢(Spacetime n, ℂ)) : Measurable fun q : ℝ × Spacetime n =>
      symbolOp (heightSymbol Ψ (c * q.1)) f q.2 := by
  have h1 : Measurable fun u : (ℝ × Spacetime n) × Spacetime n =>
      WaveRep.phase (inner ℝ u.2 u.1.2) :=
    (WaveRep.continuous_phase.comp (by fun_prop)).measurable
  have h2 : Measurable fun u : (ℝ × Spacetime n) × Spacetime n =>
      heightSymbol Ψ (c * u.1.1) u.2 := by
    have h3 : Measurable fun u : (ℝ × Spacetime n) × Spacetime n => (u.1.1, u.2) := by fun_prop
    have h8 := (measurable_heightSymbol_joint (n := n) hΨ c).comp h3
    exact h8
  have h4 : Measurable fun u : (ℝ × Spacetime n) × Spacetime n =>
      𝓕 (f : Spacetime n → ℂ) u.2 :=
    Measurable.comp (g := 𝓕 (f : Spacetime n → ℂ)) (continuous_fourier_schwartz f).measurable
      measurable_snd
  have h5 : StronglyMeasurable fun u : (ℝ × Spacetime n) × Spacetime n =>
      WaveRep.phase (inner ℝ u.2 u.1.2) * (heightSymbol Ψ (c * u.1.1) u.2 *
        𝓕 (f : Spacetime n → ℂ) u.2) := (h1.mul (h2.mul h4)).stronglyMeasurable
  have h6 := (StronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Spacetime n)))
    h5).measurable
  have h7 : (fun q : ℝ × Spacetime n => symbolOp (heightSymbol Ψ (c * q.1)) f q.2) =
      fun q => ∫ w, WaveRep.phase (inner ℝ w q.2) * (heightSymbol Ψ (c * q.1) w *
        𝓕 (f : Spacetime n → ℂ) w) := by
    funext q
    rw [symbolOp, WaveRep.fourierInv_eq_phase]
  rw [h7]
  exact h6

/-! ### The operators -/

/-- The operator at the aperture `c a` from the operator at the aperture `c`. -/
theorem symbolOp_eq_integral {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ) (c : ℝ)
    {a : ℝ} (ha : 1 ≤ a) (f : 𝓢(Spacetime n, ℂ)) (z : Spacetime n) :
    symbolOp (heightSymbol Φ (c * a)) f z = symbolOp (heightSymbol Φ (c * 1)) f z +
      ∫ b in Ioc 1 a, ((2 / b : ℝ) : ℂ) * symbolOp (heightSymbol (derivProfile Φ) (c * b)) f z := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hΦ.continuous
  have hΨ := contDiff_derivProfile hΦ
  obtain ⟨M', hM'⟩ := (hasCompactSupport_derivProfile hc).exists_bound_of_continuous hΨ.continuous
  have hf := Octave.integrable_fourier f
  have hM0 : 0 ≤ M' := (norm_nonneg _).trans (hM' 0)
  set g : ℝ → Spacetime n → ℂ := fun b w => WaveRep.phase (inner ℝ w z) *
    (((2 / b : ℝ) : ℂ) * (heightSymbol (derivProfile Φ) (c * b) w *
      𝓕 (f : Spacetime n → ℂ) w)) with hg
  have hgm : Measurable (Function.uncurry g) := by
    have h1 : Continuous fun q : ℝ × Spacetime n => WaveRep.phase (inner ℝ q.2 z) :=
      WaveRep.continuous_phase.comp (by fun_prop)
    have h2 : Measurable fun q : ℝ × Spacetime n => ((2 / q.1 : ℝ) : ℂ) :=
      Complex.measurable_ofReal.comp (measurable_const.div measurable_fst)
    exact h1.measurable.mul (h2.mul ((measurable_heightSymbol_joint hΨ.continuous.measurable c).mul
      ((continuous_fourier_schwartz f).measurable.comp measurable_snd)))
  have hgb : ∀ b ∈ Ioc 1 a, ∀ w, ‖g b w‖ ≤ 2 * M' * ‖𝓕 (f : Spacetime n → ℂ) w‖ := by
    intro b hb w
    have h1 : ‖((2 / b : ℝ) : ℂ)‖ ≤ 2 := by
      have hb0 : 0 < b := one_pos.trans hb.1
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_iff₀ hb0]
      linarith [hb.1]
    have h2 : ‖heightSymbol (derivProfile Φ) (c * b) w‖ ≤ M' := by
      rw [heightSymbol, Complex.norm_real]; exact hM' _
    simp only [hg]
    rw [norm_mul, WaveRep.norm_phase, one_mul, norm_mul, norm_mul, ← mul_assoc]
    gcongr
  have hint : Integrable (Function.uncurry g) ((volume.restrict (Ioc 1 a)).prod volume) := by
    refine Integrable.mono' (((integrable_const (2 * M')).mul_prod hf.norm))
      hgm.aestronglyMeasurable ?_
    rw [← Measure.restrict_univ (μ := (volume : Measure (Spacetime n))), Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with q hq
    exact hgb q.1 hq.1 q.2
  have hswap := integral_integral_swap hint
  have hA : ∀ b, ∫ w, g b w = ((2 / b : ℝ) : ℂ) *
      symbolOp (heightSymbol (derivProfile Φ) (c * b)) f z := fun b => by
    rw [symbolOp, WaveRep.fourierInv_eq_phase, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [hg]
    ring
  have hB : ∀ w, ∫ b in Ioc 1 a, g b w = WaveRep.phase (inner ℝ w z) *
      ((heightSymbol Φ (c * a) w - heightSymbol Φ (c * 1) w) * 𝓕 (f : Spacetime n → ℂ) w) := by
    intro w
    have h1 := height_eq_integral hΦ c ha w
    rw [intervalIntegral.integral_of_le ha] at h1
    have h2 : heightSymbol Φ (c * a) w - heightSymbol Φ (c * 1) w =
        ∫ b in Ioc 1 a, ((2 / b * derivProfile Φ (coneHeight (c * b) w) : ℝ) : ℂ) := by
      rw [integral_complex_ofReal, heightSymbol, heightSymbol, h1]
      push_cast
      ring
    rw [h2, ← integral_mul_const, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun b => ?_)
    simp only [hg, heightSymbol]
    push_cast
    ring
  have hi : ∀ b, Integrable fun w => heightSymbol Φ (c * b) w * 𝓕 (f : Spacetime n → ℂ) w :=
    fun b => Octave.integrable_symbol (m := heightSymbol Φ (c * b)) (M := M) (Complex.measurable_ofReal.comp
      (hΦ.continuous.measurable.comp (Octave.measurable_coneHeight _)))
      (fun w => by rw [heightSymbol, Complex.norm_real]; exact hM _) f
  have hph : ∀ {u : Spacetime n → ℂ}, Integrable u →
      Integrable fun w => WaveRep.phase (inner ℝ w z) * u w := fun {u} hu => by
    have h1 : Continuous fun w : Spacetime n => WaveRep.phase (inner ℝ w z) :=
      WaveRep.continuous_phase.comp (by fun_prop)
    exact hu.bdd_mul h1.aestronglyMeasurable
      (Eventually.of_forall fun w => (WaveRep.norm_phase _).le)
  simp only [hA, hB] at hswap
  rw [hswap, symbolOp, symbolOp, WaveRep.fourierInv_eq_phase, WaveRep.fourierInv_eq_phase,
    ← integral_add (hph (hi 1)) ((hph ((hi a).sub (hi 1))).congr
      (Eventually.of_forall fun w => by simp only [Pi.sub_apply]; ring))]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only
  ring

/-- The operators at all apertures of an octave are bounded by the first one and by the mean of the
operators with the profile of the derivative. -/
theorem enorm_symbolOp_le {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ) (c : ℝ)
    {a : ℝ} (ha : a ∈ Icc (1 : ℝ) 2) (f : 𝓢(Spacetime n, ℂ)) (z : Spacetime n) :
    ‖symbolOp (heightSymbol Φ (c * a)) f z‖ₑ ≤ ‖symbolOp (heightSymbol Φ (c * 1)) f z‖ₑ +
      2 * ∫⁻ b in Icc (1 : ℝ) 2, ‖symbolOp (heightSymbol (derivProfile Φ) (c * b)) f z‖ₑ := by
  rw [symbolOp_eq_integral hΦ hc c ha.1 f z]
  refine (enorm_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  have hsub : Ioc 1 a ⊆ Icc (1 : ℝ) 2 := fun b hb => ⟨hb.1.le, hb.2.trans ha.2⟩
  refine (setLIntegral_mono' measurableSet_Ioc fun b hb => ?_).trans (lintegral_mono_set hsub)
  rw [enorm_mul]
  refine mul_le_mul_left ?_ _
  have hb0 : 0 < b := one_pos.trans hb.1
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ hb0]
  linarith [hb.1]

/-! ### The norm of a mean -/

/-- On a probability space the `p`-th power of the mean is at most the mean of the `p`-th powers. -/
theorem mean_rpow_le {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : ℝ}
    (hp : 1 < p) {G : X → ℝ≥0∞} (hG : AEMeasurable G ν) :
    (∫⁻ x, G x ∂ν) ^ p ≤ ∫⁻ x, G x ^ p ∂ν := by
  have hp0 : 0 < p := by linarith
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν (Real.HolderConjugate.conjExponent hp) hG
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at h
  refine (ENNReal.rpow_le_rpow h hp0.le).trans_eq ?_
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]

/-- The norm of a mean over the apertures. -/
theorem lpNorm_mean_le {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {p : ℝ}
    (hp : 1 < p) {G : ℝ → X → ℝ≥0∞} (hG : Measurable fun q : ℝ × X => G q.1 q.2) {K : ℝ≥0∞}
    (hK : ∀ b ∈ Icc (1 : ℝ) 2, lpNorm p (G b) μ ≤ K) :
    lpNorm p (fun x => ∫⁻ b in Icc (1 : ℝ) 2, G b x) μ ≤ K := by
  have hp0 : 0 < p := by linarith
  have : IsProbabilityMeasure (volume.restrict (Icc (1 : ℝ) 2)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  refine lpNorm_le_of_rpow hp0 ?_
  calc ∫⁻ x, (∫⁻ b in Icc (1 : ℝ) 2, G b x) ^ p ∂μ
      ≤ ∫⁻ x, (∫⁻ b in Icc (1 : ℝ) 2, G b x ^ p) ∂μ := lintegral_mono fun x =>
        mean_rpow_le hp (hG.comp (measurable_id.prodMk measurable_const)).aemeasurable
    _ = ∫⁻ b in Icc (1 : ℝ) 2, ∫⁻ x, G b x ^ p ∂μ := by
        refine lintegral_lintegral_swap ?_
        exact ((hG.comp measurable_swap).pow_const p).aemeasurable
    _ ≤ ∫⁻ _ in Icc (1 : ℝ) 2, K ^ p := by
        refine setLIntegral_mono' measurableSet_Icc fun b hb => ?_
        rw [← lpNorm_rpow hp0]
        exact ENNReal.rpow_le_rpow (hK b hb) hp0.le
    _ = K ^ p := by rw [lintegral_const, measure_univ, mul_one]

end ConeMultiplier.Interior
