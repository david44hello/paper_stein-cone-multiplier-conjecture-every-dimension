/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Div.Profile

/-!
# The cone multiplier on Schwartz functions, and modulated Schwartz functions

`coneOp_near`: if the symbol is within `δ` of a constant `c` on the Fourier support of `f`, then
`T_a^λ f` is uniformly within `δ ‖𝓕 f‖₁` of `c f`.
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal SchwartzMap FourierTransform RealInnerProductSpace

variable {n : ℕ}

theorem integrable_symbol_mul {lam : ℝ} (hlam : 0 ≤ lam) (a : ℝ) {g : Spacetime n → ℂ}
    (hg : Integrable g) : Integrable fun w => (coneSymbol lam a w : ℂ) * g w := by
  refine hg.norm.mono' ((Complex.measurable_ofReal.comp
    (measurable_coneSymbol lam a)).aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun w => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (coneSymbol_nonneg lam a w)]
  exact mul_le_of_le_one_left (norm_nonneg _) (coneSymbol_le_one hlam a w)

theorem coneOp_apply (lam a : ℝ) (f : 𝓢(Spacetime n, ℂ)) (z : Spacetime n) :
    coneOp lam a f z = ∫ w, Real.fourierChar ⟪w, z⟫ • ((coneSymbol lam a w : ℂ) * 𝓕 f w) := by
  rw [coneOp, Real.fourierInv_eq]

theorem schwartz_apply_eq (f : 𝓢(Spacetime n, ℂ)) (z : Spacetime n) :
    f z = ∫ w, Real.fourierChar ⟪w, z⟫ • 𝓕 f w := by
  have h : 𝓕⁻ (𝓕 f) = f := FourierTransform.fourierInv_fourier_eq f
  conv_lhs => rw [← h]
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]

theorem integrable_char_smul {g : Spacetime n → ℂ} (hg : Integrable g) (z : Spacetime n) :
    Integrable fun w => Real.fourierChar ⟪w, z⟫ • g w := by
  have hc : Continuous fun w : Spacetime n => (Real.fourierChar ⟪w, z⟫ : ℂ) := by
    have := Real.continuous_fourierChar
    fun_prop
  refine hg.norm.mono' (hc.aestronglyMeasurable.smul hg.aestronglyMeasurable)
    (Eventually.of_forall fun w => ?_)
  rw [Circle.norm_smul]

theorem coneOp_near {lam : ℝ} (hlam : 0 ≤ lam) (a : ℝ) (f : 𝓢(Spacetime n, ℂ)) (c : ℂ) {δ : ℝ}
    (h : ∀ w, 𝓕 f w ≠ 0 → ‖(coneSymbol lam a w : ℂ) - c‖ ≤ δ) (z : Spacetime n) :
    ‖coneOp lam a f z - c * f z‖ ≤ δ * ∫ w, ‖𝓕 f w‖ := by
  have hi : Integrable (𝓕 f : 𝓢(Spacetime n, ℂ)) := (𝓕 f).integrable
  rw [coneOp_apply, schwartz_apply_eq f z, ← integral_const_mul,
    ← integral_sub (integrable_char_smul (integrable_symbol_mul hlam a hi) z)
      ((integrable_char_smul hi z).const_mul c), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.norm.const_mul δ) (Eventually.of_forall fun w => ?_)
  have he : Real.fourierChar ⟪w, z⟫ • ((coneSymbol lam a w : ℂ) * 𝓕 f w)
      - c * Real.fourierChar ⟪w, z⟫ • 𝓕 f w
      = Real.fourierChar ⟪w, z⟫ • (((coneSymbol lam a w : ℂ) - c) * 𝓕 f w) := by
    simp only [Circle.smul_def, smul_eq_mul]
    ring
  rw [he, Circle.norm_smul, norm_mul]
  by_cases h0 : 𝓕 f w = 0
  · simp [h0]
  · exact mul_le_mul_of_nonneg_right (h w h0) (norm_nonneg _)

theorem coneOp_sum {lam : ℝ} (hlam : 0 ≤ lam) (a : ℝ) {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (f : ι → 𝓢(Spacetime n, ℂ)) (z : Spacetime n) :
    coneOp lam a (∑ i ∈ s, c i • f i) z = ∑ i ∈ s, c i * coneOp lam a (f i) z := by
  simp only [coneOp_apply]
  have hF : ∀ w, (𝓕 (∑ i ∈ s, c i • f i) : 𝓢(Spacetime n, ℂ)) w = ∑ i ∈ s, c i * 𝓕 (f i) w := by
    intro w
    have h1 : (𝓕 (∑ i ∈ s, c i • f i) : 𝓢(Spacetime n, ℂ)) = ∑ i ∈ s, c i • 𝓕 (f i) := by
      have := map_sum (SchwartzMap.fourierTransformCLM ℂ : 𝓢(Spacetime n, ℂ) →L[ℂ] _)
        (fun i => c i • f i) s
      simpa only [SchwartzMap.fourierTransformCLM_apply, map_smul] using this
    rw [h1, sum_apply]
    simp
  simp only [← integral_const_mul]
  rw [← integral_finsetSum]
  · refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [hF, Circle.smul_def, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro i _
    exact (integrable_char_smul (integrable_symbol_mul hlam a (𝓕 (f i)).integrable) z).const_mul _

/-- The modulated function `e^{2πi v·z} η(z)`. -/
noncomputable def modulate (v : Spacetime n) (η : 𝓢(Spacetime n, ℂ)) : 𝓢(Spacetime n, ℂ) :=
  𝓕⁻ (SchwartzMap.compSubConstCLM ℂ v (𝓕 η))

theorem fourier_modulate (v : Spacetime n) (η : 𝓢(Spacetime n, ℂ)) (w : Spacetime n) :
    𝓕 (modulate v η) w = 𝓕 η (w - v) := by
  rw [modulate, FourierTransform.fourier_fourierInv_eq, SchwartzMap.compSubConstCLM_apply]

theorem modulate_apply (v : Spacetime n) (η : 𝓢(Spacetime n, ℂ)) (z : Spacetime n) :
    modulate v η z = (Real.fourierChar ⟪v, z⟫ : ℂ) * η z := by
  rw [schwartz_apply_eq (modulate v η) z, schwartz_apply_eq η z, ← integral_const_mul]
  simp only [fourier_modulate]
  rw [← integral_add_right_eq_self _ v]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [add_sub_cancel_right, inner_add_left, AddChar.map_add_eq_mul, Circle.smul_def,
    Circle.coe_mul, smul_eq_mul]
  ring

theorem integral_norm_fourier_modulate (v : Spacetime n) (η : 𝓢(Spacetime n, ℂ)) :
    ∫ w, ‖𝓕 (modulate v η) w‖ = ∫ w, ‖𝓕 η w‖ := by
  simp only [fourier_modulate]
  exact integral_sub_right_eq_self (fun w => ‖𝓕 η w‖) v

end ConeMultiplier
