/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Upper.Family

/-!
# Space and time in `ℝ^{n+1}`: splitting an integral, reflection of the time
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform

variable {n : ℕ}

@[simp] theorem joinTime_castSucc (x : Space n) (t : ℝ) (i : Fin n) :
    joinTime x t i.castSucc = x i := by
  simp [joinTime]

@[simp] theorem joinTime_last (x : Space n) (t : ℝ) : joinTime x t (Fin.last n) = t := by
  simp [joinTime]

theorem measurePreserving_joinTime :
    MeasurePreserving (fun z : Space n × ℝ => joinTime z.1 z.2) (volume.prod volume) volume := by
  have h1 : MeasurePreserving (fun z : Space n × ℝ => (z.2, WithLp.ofLp z.1))
      (volume.prod volume) (volume.prod (volume : Measure (Fin n → ℝ))) :=
    ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_ofLp (Fin n))).comp
      Measure.measurePreserving_swap
  have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm
  have h3 := (PiLp.volume_preserving_toLp (Fin (n + 1))).comp (h2.comp h1)
  have he : (fun z : Space n × ℝ => joinTime z.1 z.2) = (fun v => WithLp.toLp 2 v) ∘
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm ∘
        fun z : Space n × ℝ => (z.2, WithLp.ofLp z.1)) := by
    funext z
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
    · simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
  rw [he]
  exact h3

theorem lintegral_joinTime {F : Spacetime n → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, F w = ∫⁻ x : Space n, ∫⁻ t : ℝ, F (joinTime x t) := by
  rw [← measurePreserving_joinTime.lintegral_comp hF, lintegral_prod]
  exact (hF.comp measurePreserving_joinTime.measurable).aemeasurable

/-- The reflection `(x, t) ↦ (x, -t)`. -/
noncomputable def timeRefl (n : ℕ) : Spacetime n ≃ₗᵢ[ℝ] Spacetime n :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    if i = Fin.last n then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

theorem timeRefl_castSucc (w : Spacetime n) (i : Fin n) :
    timeRefl n w i.castSucc = w i.castSucc := by
  simp [timeRefl, LinearIsometryEquiv.piLpCongrRight_apply, (Fin.castSucc_lt_last i).ne]

theorem temporal_timeRefl (w : Spacetime n) : temporal (timeRefl n w) = -temporal w := by
  simp [temporal, timeRefl, LinearIsometryEquiv.piLpCongrRight_apply]

theorem spatialNorm_timeRefl (w : Spacetime n) : spatialNorm (timeRefl n w) = spatialNorm w := by
  simp only [spatialNorm, timeRefl_castSucc]

theorem timeRefl_timeRefl (w : Spacetime n) : timeRefl n (timeRefl n w) = w := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact (temporal_timeRefl (timeRefl n w)).trans (by rw [temporal_timeRefl, neg_neg]; rfl)
  · rw [timeRefl_castSucc, timeRefl_castSucc]

theorem coneFamily_eq_add (Φ : ℝ → ℝ) (a : ℝ) (w : Spacetime n) :
    coneFamily Φ a w = halfFamily Φ a w + halfFamily Φ a (timeRefl n w) := by
  rw [coneFamily, halfFamily, halfFamily, coneHeight, coneHeight, temporal_timeRefl,
    spatialNorm_timeRefl, mul_neg, neg_sq]
  push_cast
  ring

/-- `f(x, -t)` as a Schwartz function. -/
noncomputable def reflect (f : 𝓢(Spacetime n, ℂ)) : 𝓢(Spacetime n, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (timeRefl n).toContinuousLinearEquiv f

theorem reflect_apply (f : 𝓢(Spacetime n, ℂ)) (z : Spacetime n) :
    reflect f z = f (timeRefl n z) := rfl

theorem symbolOp_timeRefl (m : Spacetime n → ℂ) (f : 𝓢(Spacetime n, ℂ)) (z : Spacetime n) :
    symbolOp (fun w => m (timeRefl n w)) f z = symbolOp m (reflect f) (timeRefl n z) := by
  have h1 : ∀ w, 𝓕 (reflect f : Spacetime n → ℂ) (timeRefl n w) = 𝓕 (f : Spacetime n → ℂ) w := by
    intro w
    have h := Real.fourier_comp_linearIsometry (timeRefl n) (f : Spacetime n → ℂ) (timeRefl n w)
    rw [timeRefl_timeRefl] at h
    exact h
  rw [symbolOp, symbolOp, ← Real.fourierInv_comp_linearIsometry (timeRefl n)]
  refine congrFun (congrArg _ (funext fun w => ?_)) z
  simp only [Function.comp_apply, h1]

theorem eLpNorm_reflect (f : 𝓢(Spacetime n, ℂ)) (p : ℝ≥0∞) :
    eLpNorm (reflect f) p volume = eLpNorm f p volume :=
  eLpNorm_comp_measurePreserving f.continuous.aestronglyMeasurable (timeRefl n).measurePreserving

/-- The inverse Fourier integral of any function is continuous (it is `0` if the function is not
integrable). -/
theorem continuous_fourierInv_any {d : ℕ} (g : Space d → ℂ) : Continuous (𝓕⁻ g) := by
  by_cases hg : Integrable g
  · have h : 𝓕⁻ g = fun x => 𝓕 g (-x) := funext fun x => Real.fourierInv_eq_fourier_neg g x
    rw [h]
    exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (L := innerₗ (Space d)) continuous_inner hg).comp continuous_neg
  · have h : 𝓕⁻ g = fun _ => 0 := by
      funext x
      rw [Real.fourierInv_eq_fourier_neg]
      refine integral_undef fun h => hg ?_
      exact (VectorFourier.fourierIntegral_convergent_iff Real.continuous_fourierChar
        (L := innerₗ (Space d)) continuous_inner (-x)).1 h
    rw [h]
    exact continuous_const

theorem continuous_symbolOp {d : ℕ} (m f : Space d → ℂ) : Continuous (symbolOp m f) :=
  continuous_fourierInv_any _

theorem measurable_finsetSup {X : Type*} [MeasurableSpace X] (A : Finset ℝ) {g : ℝ → X → ℝ≥0∞}
    (hg : ∀ a, Measurable (g a)) : Measurable fun x => ⨆ a ∈ A, g a x :=
  Measurable.biSup (A : Set ℝ) A.countable_toSet fun a _ => hg a

/-- The inverse Fourier integral is additive on integrable functions. -/
theorem fourierInv_add_of_integrable {d : ℕ} {g h : Space d → ℂ} (hg : Integrable g)
    (hh : Integrable h) (x : Space d) :
    𝓕⁻ (fun w => g w + h w) x = 𝓕⁻ g x + 𝓕⁻ h x := by
  have hi : ∀ {g : Space d → ℂ}, Integrable g →
      Integrable fun v : Space d => Real.fourierChar (inner ℝ v x) • g v := by
    intro g hg
    have h1 := (VectorFourier.fourierIntegral_convergent_iff Real.continuous_fourierChar
      (L := innerₗ (Space d)) continuous_inner (-x)).2 hg
    refine h1.congr (Eventually.of_forall fun v => ?_)
    simp [inner_neg_right]
  rw [Real.fourierInv_eq, Real.fourierInv_eq, Real.fourierInv_eq, ← integral_add (hi hg) (hi hh)]
  simp only [smul_add]

/-- The `L^p` norm as a power. -/
theorem eLpNorm_ofReal_rpow {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ} (hp : 0 < p)
    {g : X → ℂ} (hg : AEStronglyMeasurable g μ) :
    eLpNorm g (ENNReal.ofReal p) μ ^ p = ∫⁻ x, ‖g x‖ₑ ^ p ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top hg,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

theorem lpNorm_le_of_rpow {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ} (hp : 0 < p)
    {g : X → ℝ≥0∞} {B : ℝ≥0∞} (h : ∫⁻ x, g x ^ p ∂μ ≤ B ^ p) : lpNorm p g μ ≤ B := by
  rw [lpNorm]
  refine (ENNReal.rpow_le_rpow h (by positivity)).trans_eq ?_
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

end ConeMultiplier
