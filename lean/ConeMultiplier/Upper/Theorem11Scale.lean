/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Div.Modulate

/-!
# Theorem 1.1: the dilation in time, and the change of the aperture
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal SchwartzMap FourierTransform RealInnerProductSpace

variable {n : ℕ}

/-- The dilation `(x, t) ↦ (x, c t)` as a linear map. -/
noncomputable def timeDilLin (n : ℕ) (c : ℝ) : Spacetime n →ₗ[ℝ] Spacetime n where
  toFun w := WithLp.toLp 2 fun i => (if i = Fin.last n then c else 1) * w i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' r x := by ext i; simp; ring

theorem timeDilLin_apply (c : ℝ) (w : Spacetime n) (i : Fin (n + 1)) :
    timeDilLin n c w i = (if i = Fin.last n then c else 1) * w i := rfl

theorem timeDilLin_timeDilLin {c d : ℝ} (h : c * d = 1) (w : Spacetime n) :
    timeDilLin n c (timeDilLin n d w) = w := by
  ext i
  rw [timeDilLin_apply, timeDilLin_apply, ← mul_assoc]
  split_ifs <;> simp [h]

/-- The dilation `(x, t) ↦ (x, c t)`, `c ≠ 0`. -/
noncomputable def timeDil (n : ℕ) (c : ℝ) (hc : c ≠ 0) : Spacetime n ≃L[ℝ] Spacetime n :=
  LinearEquiv.toContinuousLinearEquiv
    { timeDilLin n c with
      invFun := timeDilLin n c⁻¹
      left_inv := timeDilLin_timeDilLin (inv_mul_cancel₀ hc)
      right_inv := timeDilLin_timeDilLin (mul_inv_cancel₀ hc) }

theorem timeDil_apply {c : ℝ} (hc : c ≠ 0) (w : Spacetime n) (i : Fin (n + 1)) :
    timeDil n c hc w i = (if i = Fin.last n then c else 1) * w i := rfl

theorem temporal_timeDil {c : ℝ} (hc : c ≠ 0) (w : Spacetime n) :
    temporal (timeDil n c hc w) = c * temporal w := by
  simp [temporal, timeDil_apply]

theorem spatialNorm_timeDil {c : ℝ} (hc : c ≠ 0) (w : Spacetime n) :
    spatialNorm (timeDil n c hc w) = spatialNorm w := by
  simp [spatialNorm, timeDil_apply, (Fin.castSucc_lt_last _).ne]

theorem inner_timeDil {c : ℝ} (hc : c ≠ 0) (v w : Spacetime n) :
    ⟪timeDil n c hc v, w⟫ = ⟪v, timeDil n c hc w⟫ := by
  simp only [PiLp.inner_apply, timeDil_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem coneSymbol_timeDil (lam a : ℝ) {c : ℝ} (hc : 0 < c) (w : Spacetime n) :
    coneSymbol lam a (timeDil n c hc.ne' w) = coneSymbol lam (a * c) w := by
  simp only [coneSymbol, spatialNorm_timeDil, temporal_timeDil, abs_mul, abs_of_pos hc, mul_assoc]

/-- An invertible linear map changes the volume by a factor. -/
theorem exists_map_volume_eq (D : Spacetime n ≃L[ℝ] Spacetime n) :
    ∃ κ : ℝ≥0∞, κ ≠ 0 ∧ κ ≠ ⊤ ∧ Measure.map D (volume : Measure (Spacetime n)) = κ • volume := by
  have hd : LinearMap.det (D.toLinearEquiv : Spacetime n →ₗ[ℝ] Spacetime n) ≠ 0 :=
    (LinearEquiv.isUnit_det' D.toLinearEquiv).ne_zero
  refine ⟨_, ?_, ENNReal.ofReal_ne_top, Measure.map_linearMap_addHaar_eq_smul_addHaar volume hd⟩
  exact (ENNReal.ofReal_pos.2 (abs_pos.2 (inv_ne_zero hd))).ne'

theorem integral_comp_equiv (D : Spacetime n ≃L[ℝ] Spacetime n) {κ : ℝ≥0∞}
    (hκ : Measure.map D (volume : Measure (Spacetime n)) = κ • volume) (g : Spacetime n → ℂ) :
    ∫ x, g (D x) = κ.toReal • ∫ x, g x := by
  rw [← integral_smul_measure, ← hκ]
  exact (D.toHomeomorph.measurableEmbedding.integral_map g).symm

theorem eLpNorm_comp_equiv (D : Spacetime n ≃L[ℝ] Spacetime n) {κ : ℝ≥0∞} (hκ0 : κ ≠ 0)
    (hκ : Measure.map D (volume : Measure (Spacetime n)) = κ • volume) {g : Spacetime n → ℂ}
    (hg : Continuous g) (p : ℝ≥0∞) :
    eLpNorm (fun x => g (D x)) p volume = κ ^ (1 / p).toReal * eLpNorm g p volume := by
  have h := eLpNorm_map_measure (p := p) (μ := (volume : Measure (Spacetime n))) (g := g) (f := D)
    hg.aestronglyMeasurable D.continuous.aemeasurable
  rw [hκ, eLpNorm_smul_measure_of_ne_zero hκ0, smul_eq_mul] at h
  exact h.symm

/-- The Fourier transform of `f ∘ D` for a symmetric linear map `D`. -/
theorem fourier_comp_equiv (D : Spacetime n ≃L[ℝ] Spacetime n) (hD : ∀ v w, ⟪D v, w⟫ = ⟪v, D w⟫)
    {κ : ℝ≥0∞} (hκ : Measure.map D (volume : Measure (Spacetime n)) = κ • volume)
    (g : Spacetime n → ℂ) (w : Spacetime n) :
    𝓕 (fun z => g (D z)) (D w) = κ.toReal • 𝓕 g w := by
  rw [Real.fourier_eq, Real.fourier_eq,
    ← integral_comp_equiv D hκ fun v => Real.fourierChar (-⟪v, w⟫) • g v]
  simp only [hD]

/-- `f(x, c t)` as a Schwartz function. -/
noncomputable def dilateTime (c : ℝ) (hc : c ≠ 0) (f : 𝓢(Spacetime n, ℂ)) : 𝓢(Spacetime n, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (timeDil n c hc) f

theorem dilateTime_apply {c : ℝ} (hc : c ≠ 0) (f : 𝓢(Spacetime n, ℂ)) (z : Spacetime n) :
    dilateTime c hc f z = f (timeDil n c hc z) := rfl

/-- The cone multipliers of two apertures are conjugate by a dilation in time. -/
theorem coneOp_timeDil (lam a : ℝ) {c : ℝ} (hc : 0 < c) (f : 𝓢(Spacetime n, ℂ))
    (z : Spacetime n) :
    coneOp lam (a * c) f (timeDil n c hc.ne' z) = coneOp lam a (dilateTime c hc.ne' f) z := by
  obtain ⟨κ, h0, ht, hκ⟩ := exists_map_volume_eq (timeDil n c hc.ne')
  have hr : κ.toReal ≠ 0 := (ENNReal.toReal_pos h0 ht).ne'
  have hF : ∀ w, 𝓕 (dilateTime c hc.ne' f) (timeDil n c hc.ne' w) = κ.toReal • 𝓕 f w := by
    intro w
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
    exact fourier_comp_equiv _ (inner_timeDil hc.ne') hκ f w
  refine smul_right_injective ℂ hr ?_
  change κ.toReal • coneOp lam (a * c) f (timeDil n c hc.ne' z) =
    κ.toReal • coneOp lam a (dilateTime c hc.ne' f) z
  have h1 := integral_comp_equiv _ hκ fun v => Real.fourierChar ⟪v, z⟫ •
    ((coneSymbol lam a v : ℂ) * 𝓕 (dilateTime c hc.ne' f) v)
  rw [coneOp_apply, coneOp_apply, ← h1, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [hF, coneSymbol_timeDil lam a hc, inner_timeDil, Circle.smul_def, smul_eq_mul,
    Complex.real_smul]
  ring

end ConeMultiplier
