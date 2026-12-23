/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Fefferman.Defs
public import ConeMultiplier.Upper.JoinTime
public import ConeMultiplier.Upper.Theorem11Scale

/-!
# Balls of all radii and with shifted centres
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.Wave
open scoped ENNReal NNReal SchwartzMap FourierTransform RealInnerProductSpace

/-! ### The operators as integrals -/

private theorem shiftedBallOp_apply {d : ℕ} (R : ℝ) (v : Space d) (f : 𝓢(Space d, ℂ))
    (x : Space d) : shiftedBallOp R v f x =
      ∫ ξ, Real.fourierChar ⟪ξ, x⟫ • (if ‖ξ - R • v‖ < R then 𝓕 f ξ else 0) := by
  rw [shiftedBallOp, Real.fourierInv_eq]

private theorem halfSpaceOp_apply {d : ℕ} (v : Space d) (f : 𝓢(Space d, ℂ)) (x : Space d) :
    halfSpaceOp v f x =
      ∫ ξ, Real.fourierChar ⟪ξ, x⟫ • (if 0 < ⟪v, ξ⟫ then 𝓕 f ξ else 0) := by
  rw [halfSpaceOp, Real.fourierInv_eq]

private theorem ballOp_zero_apply {d : ℕ} (f : 𝓢(Space d, ℂ)) (x : Space d) :
    ballOp 0 f x = ∫ ξ, Real.fourierChar ⟪ξ, x⟫ • (if ‖ξ‖ < 1 then 𝓕 f ξ else 0) := by
  rw [ballOp, Real.fourierInv_eq]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [ballSymbol, Real.rpow_zero]
  split_ifs <;> simp

private theorem radius_schwartz_apply {d : ℕ} (f : 𝓢(Space d, ℂ)) (z : Space d) :
    f z = ∫ w, Real.fourierChar ⟪w, z⟫ • 𝓕 f w := by
  have h : 𝓕⁻ (𝓕 f) = f := FourierTransform.fourierInv_fourier_eq f
  conv_lhs => rw [← h]
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]

/-! ### Integrability -/

private theorem aestronglyMeasurable_ballIntegrand {d : ℕ} (R : ℝ) (v : Space d)
    (f : 𝓢(Space d, ℂ)) (x : Space d) : AEStronglyMeasurable (fun ξ : Space d =>
      Real.fourierChar ⟪ξ, x⟫ • (if ‖ξ - R • v‖ < R then 𝓕 f ξ else 0)) volume := by
  have hc : Continuous fun w : Space d => (Real.fourierChar ⟪w, x⟫ : ℂ) := by
    have := Real.continuous_fourierChar
    fun_prop
  have hs : MeasurableSet {ξ : Space d | ‖ξ - R • v‖ < R} :=
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hm : Measurable fun ξ : Space d => if ‖ξ - R • v‖ < R then 𝓕 f ξ else 0 :=
    Measurable.ite hs (𝓕 f).continuous.measurable measurable_const
  exact hc.aestronglyMeasurable.smul hm.aestronglyMeasurable

private theorem norm_ballIntegrand_le {d : ℕ} (R : ℝ) (v : Space d) (f : 𝓢(Space d, ℂ))
    (x ξ : Space d) :
    ‖Real.fourierChar ⟪ξ, x⟫ • (if ‖ξ - R • v‖ < R then 𝓕 f ξ else 0)‖ ≤ ‖𝓕 f ξ‖ := by
  rw [Circle.norm_smul]
  split_ifs
  · exact le_rfl
  · simp

private theorem integrable_ballIntegrand {d : ℕ} (R : ℝ) (v : Space d) (f : 𝓢(Space d, ℂ))
    (x : Space d) : Integrable fun ξ : Space d =>
      Real.fourierChar ⟪ξ, x⟫ • (if ‖ξ - R • v‖ < R then 𝓕 f ξ else 0) :=
  (𝓕 f).integrable.norm.mono' (aestronglyMeasurable_ballIntegrand R v f x)
    (Eventually.of_forall (norm_ballIntegrand_le R v f x))

/-! ### Dilations -/

private theorem radius_exists_map_volume {d : ℕ} (D : Space d ≃L[ℝ] Space d) :
    ∃ κ : ℝ≥0∞, κ ≠ 0 ∧ κ ≠ ⊤ ∧ Measure.map D (volume : Measure (Space d)) = κ • volume := by
  have hd : LinearMap.det (D.toLinearEquiv : Space d →ₗ[ℝ] Space d) ≠ 0 :=
    (LinearEquiv.isUnit_det' D.toLinearEquiv).ne_zero
  refine ⟨_, ?_, ENNReal.ofReal_ne_top, Measure.map_linearMap_addHaar_eq_smul_addHaar volume hd⟩
  exact (ENNReal.ofReal_pos.2 (abs_pos.2 (inv_ne_zero hd))).ne'

private theorem radius_integral_comp {d : ℕ} (D : Space d ≃L[ℝ] Space d) {κ : ℝ≥0∞}
    (hκ : Measure.map D (volume : Measure (Space d)) = κ • volume) (g : Space d → ℂ) :
    ∫ x, g (D x) = κ.toReal • ∫ x, g x := by
  rw [← integral_smul_measure, ← hκ]
  exact (D.toHomeomorph.measurableEmbedding.integral_map g).symm

private theorem radius_eLpNorm_comp {d : ℕ} (D : Space d ≃L[ℝ] Space d) {κ : ℝ≥0∞} (hκ0 : κ ≠ 0)
    (hκ : Measure.map D (volume : Measure (Space d)) = κ • volume) {g : Space d → ℂ}
    (hg : Continuous g) (p : ℝ≥0∞) :
    eLpNorm (fun x => g (D x)) p volume = κ ^ (1 / p).toReal * eLpNorm g p volume := by
  have h := eLpNorm_map_measure (p := p) (μ := (volume : Measure (Space d))) (g := g) (f := D)
    hg.aestronglyMeasurable D.continuous.aemeasurable
  rw [hκ, eLpNorm_smul_measure_of_ne_zero hκ0, smul_eq_mul] at h
  exact h.symm

/-- The dilation `x ↦ R x`. -/
private noncomputable def radiusDil (d : ℕ) {R : ℝ} (hR : 0 < R) : Space d ≃L[ℝ] Space d :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 R hR.ne')

private theorem radiusDil_apply {d : ℕ} {R : ℝ} (hR : 0 < R) (x : Space d) :
    radiusDil d hR x = R • x := rfl

/-- The Fourier transform of `h(R x)` at the point `R w`. -/
private theorem radius_fourier_comp {d : ℕ} {R : ℝ} (hR : 0 < R) {κ : ℝ≥0∞}
    (hκ : Measure.map (radiusDil d hR) (volume : Measure (Space d)) = κ • volume)
    (g h : 𝓢(Space d, ℂ)) (hgh : ∀ x, g x = h (radiusDil d hR x)) (w : Space d) :
    𝓕 g (R • w) = κ.toReal • 𝓕 h w := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq,
    ← radius_integral_comp _ hκ fun v => Real.fourierChar (-⟪v, w⟫) • h v]
  simp only [hgh, radiusDil_apply, real_inner_smul_left, real_inner_smul_right]

/-- The ball of radius `R` for `h(R x)` is the unit ball for `h`. -/
private theorem shiftedBallOp_dilate {d : ℕ} {R : ℝ} (hR : 0 < R) (g h : 𝓢(Space d, ℂ))
    (hgh : ∀ x, g x = h (radiusDil d hR x)) (x : Space d) :
    shiftedBallOp R 0 g x = ballOp 0 h (radiusDil d hR x) := by
  obtain ⟨κ, h0, ht, hκ⟩ := radius_exists_map_volume (radiusDil d hR)
  have hr : κ.toReal ≠ 0 := (ENNReal.toReal_pos h0 ht).ne'
  refine smul_right_injective ℂ hr ?_
  change κ.toReal • shiftedBallOp R 0 g x = κ.toReal • ballOp 0 h (radiusDil d hR x)
  rw [shiftedBallOp_apply, ballOp_zero_apply, ← radius_integral_comp _ hκ, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  have hn : ‖R • w - R • (0 : Space d)‖ < R ↔ ‖w‖ < 1 := by
    rw [smul_zero, sub_zero, norm_smul, Real.norm_of_nonneg hR.le]
    exact mul_lt_iff_lt_one_right hR
  simp only [radiusDil_apply, hn, radius_fourier_comp hR hκ g h hgh, real_inner_smul_left,
    real_inner_smul_right]
  split_ifs
  · exact smul_comm _ _ _
  · simp

/-- A bound for the unit ball is a bound for all balls with centre `0`. -/
theorem shiftedBallOp_zero_bound {d : ℕ} {p : ℝ≥0∞} {C : ℝ≥0}
    (hC : ∀ g : 𝓢(Space d, ℂ), eLpNorm (ballOp 0 g) p ≤ C * eLpNorm g p) {R : ℝ} (hR : 0 < R)
    (g : 𝓢(Space d, ℂ)) : eLpNorm (shiftedBallOp R 0 g) p ≤ C * eLpNorm g p := by
  obtain ⟨κ, h0, -, hκ⟩ := radius_exists_map_volume (radiusDil d hR)
  let h : 𝓢(Space d, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (radiusDil d hR).symm g
  have hgh : ∀ x, g x = h (radiusDil d hR x) := fun x =>
    congrArg g ((radiusDil d hR).symm_apply_apply x).symm
  have e1 : shiftedBallOp R 0 g = fun x => ballOp 0 h (radiusDil d hR x) :=
    funext (shiftedBallOp_dilate hR g h hgh)
  have e2 : (g : Space d → ℂ) = fun x => h (radiusDil d hR x) := funext hgh
  have hb : Continuous (ballOp 0 h) := continuous_fourierInv_any _
  rw [e1, e2, radius_eLpNorm_comp _ h0 hκ hb, radius_eLpNorm_comp _ h0 hκ h.continuous,
    mul_left_comm]
  gcongr
  exact hC h

/-! ### Modulations -/

/-- The function `e^{-2πi u·z} f(z)`, with its Fourier transform. -/
private theorem radius_exists_modulate {d : ℕ} (u : Space d) (f : 𝓢(Space d, ℂ)) :
    ∃ g : 𝓢(Space d, ℂ), (∀ w, 𝓕 g w = 𝓕 f (w + u)) ∧ ∀ x, ‖g x‖ = ‖f x‖ := by
  have hF : ∀ w, 𝓕 (𝓕⁻ (SchwartzMap.compSubConstCLM ℂ (-u) (𝓕 f)) : 𝓢(Space d, ℂ)) w =
      𝓕 f (w + u) := by
    intro w
    rw [FourierTransform.fourier_fourierInv_eq, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add]
  refine ⟨_, hF, fun x => ?_⟩
  have h : f x = Real.fourierChar ⟪u, x⟫ •
      (𝓕⁻ (SchwartzMap.compSubConstCLM ℂ (-u) (𝓕 f)) : 𝓢(Space d, ℂ)) x := by
    rw [radius_schwartz_apply f x, radius_schwartz_apply (𝓕⁻ _) x]
    simp only [Circle.smul_def]
    rw [← integral_smul, ← integral_add_right_eq_self _ u]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [hF, inner_add_left, AddChar.map_add_eq_mul, Circle.coe_mul, mul_smul]
    exact smul_comm _ _ _
  rw [h, Circle.norm_smul]

/-- A modulation moves the centre of the ball to `0`. -/
theorem exists_modulated {d : ℕ} (R : ℝ) (v : Space d) (f : 𝓢(Space d, ℂ)) :
    ∃ g : 𝓢(Space d, ℂ), (∀ x, ‖g x‖ = ‖f x‖) ∧
      ∀ x, ‖shiftedBallOp R 0 g x‖ = ‖shiftedBallOp R v f x‖ := by
  obtain ⟨g, hF, hn⟩ := radius_exists_modulate (R • v) f
  refine ⟨g, hn, fun x => ?_⟩
  have h : shiftedBallOp R v f x = Real.fourierChar ⟪R • v, x⟫ • shiftedBallOp R 0 g x := by
    rw [shiftedBallOp_apply, shiftedBallOp_apply]
    simp only [Circle.smul_def]
    rw [← integral_smul, ← integral_add_right_eq_self _ (R • v)]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [hF, inner_add_left, AddChar.map_add_eq_mul, Circle.coe_mul, mul_smul,
      add_sub_cancel_right, smul_zero, sub_zero]
    exact smul_comm _ _ _
  rw [h, Circle.norm_smul]

/-! ### The limit -/

private theorem norm_sub_smul_lt_iff {d : ℕ} {v : Space d} (hv : ‖v‖ = 1) {R : ℝ} (hR : 0 < R)
    (ξ : Space d) : ‖ξ - R • v‖ < R ↔ ‖ξ‖ ^ 2 < 2 * R * ⟪v, ξ⟫ := by
  have h : ‖ξ - R • v‖ ^ 2 = ‖ξ‖ ^ 2 - 2 * R * ⟪v, ξ⟫ + R ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_comm]
    ring
  rw [← sq_lt_sq₀ (norm_nonneg _) hR.le, h]
  constructor <;> intro h1 <;> linarith

/-- For large `j` the ball of radius `j + 1` and the half space agree at `ξ`. -/
private theorem eventually_ball_iff_halfSpace {d : ℕ} {v : Space d} (hv : ‖v‖ = 1) (ξ : Space d) :
    ∀ᶠ j : ℕ in atTop, (‖ξ - ((j : ℝ) + 1) • v‖ < (j : ℝ) + 1 ↔ 0 < ⟪v, ξ⟫) := by
  by_cases h : 0 < ⟪v, ξ⟫
  · filter_upwards [eventually_ge_atTop ⌈‖ξ‖ ^ 2 / ⟪v, ξ⟫⌉₊] with j hj
    have hj1 : ‖ξ‖ ^ 2 ≤ j * ⟪v, ξ⟫ := (div_le_iff₀ h).1 (Nat.ceil_le.1 hj)
    have hj0 : (0 : ℝ) ≤ j * ⟪v, ξ⟫ := by positivity
    rw [norm_sub_smul_lt_iff hv (by positivity)]
    exact iff_of_true (by nlinarith) h
  · refine Eventually.of_forall fun j => ?_
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    rw [norm_sub_smul_lt_iff hv hj]
    refine iff_of_false (not_lt.2 ?_) h
    have h1 : 2 * ((j : ℝ) + 1) * ⟪v, ξ⟫ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 h)
    exact h1.trans (sq_nonneg _)

theorem tendsto_shiftedBallOp {d : ℕ} {v : Space d} (hv : ‖v‖ = 1) (f : 𝓢(Space d, ℂ)) (x : Space d) :
    Tendsto (fun j : ℕ => shiftedBallOp ((j : ℝ) + 1) v f x) atTop (𝓝 (halfSpaceOp v f x)) := by
  simp only [shiftedBallOp_apply, halfSpaceOp_apply]
  refine tendsto_integral_of_dominated_convergence (fun ξ => ‖𝓕 f ξ‖)
    (fun j => aestronglyMeasurable_ballIntegrand _ v f x) (𝓕 f).integrable.norm
    (fun j => Eventually.of_forall (norm_ballIntegrand_le _ v f x))
    (Eventually.of_forall fun ξ => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ball_iff_halfSpace hv ξ] with j hj
  simp only [hj]

theorem continuous_shiftedBallOp {d : ℕ} (R : ℝ) (v : Space d) (f : 𝓢(Space d, ℂ)) :
    Continuous (shiftedBallOp R v f) :=
  continuous_fourierInv_any _

/-! ### Linearity -/

private theorem radius_fourier_sum {d : ℕ} {K : Type*} [Fintype K] (ε : K → ℂ)
    (g : K → 𝓢(Space d, ℂ)) (w : Space d) :
    𝓕 (∑ k, ε k • g k) w = ∑ k, ε k * 𝓕 (g k) w := by
  have h1 : (𝓕 (∑ k, ε k • g k) : 𝓢(Space d, ℂ)) = ∑ k, ε k • 𝓕 (g k) := by
    have := map_sum (SchwartzMap.fourierTransformCLM ℂ : 𝓢(Space d, ℂ) →L[ℂ] _)
      (fun k => ε k • g k) Finset.univ
    simpa only [SchwartzMap.fourierTransformCLM_apply, map_smul] using this
  rw [h1, sum_apply]
  simp

/-- The operator is linear, for finite sums with coefficients. -/
theorem shiftedBallOp_sum {d : ℕ} {K : Type*} [Fintype K] (R : ℝ) (v : Space d) (ε : K → ℂ)
    (g : K → 𝓢(Space d, ℂ)) (x : Space d) :
    shiftedBallOp R v (∑ k, ε k • g k) x = ∑ k, ε k * shiftedBallOp R v (g k) x := by
  simp only [shiftedBallOp_apply, ← integral_const_mul]
  rw [← integral_finsetSum _ fun k _ => (integrable_ballIntegrand R v (g k) x).const_mul (ε k)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [radius_fourier_sum]
  split_ifs
  · simp only [Circle.smul_def, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  · simp

end ConeMultiplier
