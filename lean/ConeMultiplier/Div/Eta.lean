/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Defs

/-!
# A positive Schwartz function with compactly supported Fourier transform

`η = |𝓕⁻ ψ|² * (Gaussian)` for a smooth bump function `ψ`.
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal SchwartzMap FourierTransform RealInnerProductSpace ContDiff Convolution

theorem exists_eta (n : ℕ) : ∃ (η : 𝓢(Spacetime n, ℂ)) (e : Spacetime n → ℝ),
    (∀ z, η z = (e z : ℂ)) ∧ (∀ z, 0 < e z) ∧ HasCompactSupport (𝓕 η : 𝓢(Spacetime n, ℂ)) := by
  -- the bump function and its Fourier transform `g`, which is real
  let ψ : ContDiffBump (0 : Spacetime n) := ⟨1, 2, one_pos, one_lt_two⟩
  have hψc : HasCompactSupport fun x => (ψ x : ℂ) := ψ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hψs : ContDiff ℝ ∞ fun x => (ψ x : ℂ) := Complex.ofRealCLM.contDiff.comp ψ.contDiff
  let Ψ : 𝓢(Spacetime n, ℂ) := hψc.toSchwartzMap hψs
  have hΨ : ∀ x, Ψ x = (ψ x : ℂ) := fun _ => rfl
  set g : 𝓢(Spacetime n, ℂ) := 𝓕 Ψ with hg
  have hgre : ∀ w, g w = ((g w).re : ℂ) := fun w => by
    refine (Complex.conj_eq_iff_re.1 ?_).symm
    rw [hg, SchwartzMap.fourier_coe, Real.fourier_eq, ← integral_conj, ← integral_neg_eq_self]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [Circle.smul_def, smul_eq_mul, map_mul, hΨ, Complex.conj_ofReal, inner_neg_left,
      neg_neg, ψ.neg]
    rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]
  have hg0 : g 0 ≠ 0 := by
    have h1 : g 0 = ((∫ x, ψ x : ℝ) : ℂ) := by
      rw [hg, SchwartzMap.fourier_coe, Real.fourier_eq, ← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      simp [hΨ]
    rw [h1]
    exact Complex.ofReal_ne_zero.2 ψ.integral_pos.ne'
  -- `g²` is the Fourier transform of a function with compact support
  let V : 𝓢(Spacetime n, ℂ) := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) Ψ Ψ
  have hVc : HasCompactSupport V := by
    have h1 : (V : Spacetime n → ℂ) = (Ψ : Spacetime n → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ] Ψ :=
      funext fun x => SchwartzMap.convolution_apply _ Ψ Ψ x
    rw [h1]
    exact HasCompactSupport.convolution _ hψc hψc
  set U : 𝓢(Spacetime n, ℂ) := 𝓕 V with hU
  have hUg : ∀ y, U y = (((g y).re ^ 2 : ℝ) : ℂ) := fun y => by
    have h1 : U y = g y * g y := by
      rw [hU, SchwartzMap.fourier_convolution]
      rfl
    rw [h1]
    conv_lhs => rw [hgre y]
    push_cast
    ring
  have hFU : HasCompactSupport (𝓕 U : 𝓢(Spacetime n, ℂ)) := by
    have h1 : ((𝓕 U : 𝓢(Spacetime n, ℂ)) : Spacetime n → ℂ) = fun w => V (-w) := by
      ext w
      have h2 : (𝓕⁻ U : 𝓢(Spacetime n, ℂ)) (-w) = V (-w) := by
        rw [hU, FourierTransform.fourierInv_fourier_eq]
      rw [← h2, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, neg_neg,
        SchwartzMap.fourier_coe]
    rw [h1]
    exact hVc.comp_homeomorph (Homeomorph.neg _)
  -- the Gaussian
  let ρ : Spacetime n → ℝ := fun y => Real.exp (-Real.pi * ‖y‖ ^ 2)
  have hρc : Continuous ρ := by fun_prop
  have hρ1 : ∀ y, ρ y ≤ 1 := fun y => by
    refine Real.exp_le_one_iff.2 ?_
    have := Real.pi_pos
    nlinarith [sq_nonneg ‖y‖]
  have hρC : ∀ y, (ρ y : ℂ) = Complex.exp (-(Real.pi : ℂ) * ‖y‖ ^ 2) := fun y => by
    simp only [ρ]
    push_cast
    rfl
  have hρi : Integrable fun y => (ρ y : ℂ) := by
    simp only [hρC]
    have h1 := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Spacetime n)
      (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos) 0 0
    simpa using h1
  have hFρ : ContDiff ℝ ∞ (𝓕 fun y : Spacetime n => (ρ y : ℂ)) := by
    have h1 : (𝓕 fun y : Spacetime n => (ρ y : ℂ)) = fun w => ((Real.pi : ℂ) / Real.pi) ^
        (Module.finrank ℝ (Spacetime n) / 2 : ℂ) *
          Complex.exp ((-Real.pi ^ 2 * ‖w‖ ^ 2 / Real.pi : ℝ) : ℂ) := by
      ext w
      simp only [hρC]
      rw [fourier_gaussian_innerProductSpace (by simpa using Real.pi_pos)]
      push_cast
      rfl
    rw [h1]
    refine contDiff_const.mul (Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.comp ?_))
    exact ((contDiff_const.mul (contDiff_norm_sq ℝ)).div_const _)
  -- the convolution
  let W : Spacetime n → ℂ := (U : Spacetime n → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ] fun y => (ρ y : ℂ)
  have hWr : ∀ z, W z = ((∫ y, (g y).re ^ 2 * ρ (z - y) : ℝ) : ℂ) := fun z => by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [ContinuousLinearMap.mul_apply', hUg]
    push_cast
    rfl
  have hint : ∀ z, Integrable fun y => (g y).re ^ 2 * ρ (z - y) := fun z => by
    have h1 : Integrable fun y => ‖U y‖ := U.integrable.norm
    refine h1.mono' ?_ (Eventually.of_forall fun y => ?_)
    · have := g.continuous
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · have h2 : 0 ≤ ρ (z - y) := (Real.exp_pos _).le
      rw [hUg, Complex.norm_real, norm_mul, Real.norm_of_nonneg h2]
      exact mul_le_of_le_one_right (norm_nonneg _) (hρ1 _)
  have hWi : Integrable W := U.integrable.integrable_convolution _ hρi
  have hWc : Continuous W := by
    have h1 : W = fun z => ((∫ y, (g y).re ^ 2 * ρ (z - y) : ℝ) : ℂ) := funext hWr
    rw [h1]
    refine Complex.continuous_ofReal.comp ?_
    refine continuous_of_dominated (bound := fun y => ‖U y‖)
      (fun z => (hint z).aestronglyMeasurable) (fun z => Eventually.of_forall fun y => ?_)
      U.integrable.norm (Eventually.of_forall fun y => by fun_prop)
    have h2 : 0 ≤ ρ (z - y) := (Real.exp_pos _).le
    rw [hUg, Complex.norm_real, norm_mul, Real.norm_of_nonneg h2]
    exact mul_le_of_le_one_right (norm_nonneg _) (hρ1 _)
  have hFW : 𝓕 W = fun w => 𝓕 U w * 𝓕 (fun y : Spacetime n => (ρ y : ℂ)) w := by
    ext w
    have h1 := Real.fourier_bilin_convolution_eq (ContinuousLinearMap.mul ℂ ℂ) U.integrable hρi w
    simpa only [ContinuousLinearMap.mul_apply', SchwartzMap.fourier_coe] using h1
  have hHc : HasCompactSupport (𝓕 W) := by
    rw [hFW]
    exact hFU.mul_right
  have hHs : ContDiff ℝ ∞ (𝓕 W) := by
    rw [hFW]
    exact (𝓕 U).smooth'.mul hFρ
  let H : 𝓢(Spacetime n, ℂ) := hHc.toSchwartzMap hHs
  have hHW : (H : Spacetime n → ℂ) = 𝓕 W := rfl
  refine ⟨𝓕⁻ H, fun z => ∫ y, (g y).re ^ 2 * ρ (z - y), fun z => ?_, fun z => ?_, ?_⟩
  · rw [← hWr, SchwartzMap.fourierInv_coe, hHW]
    exact congrFun (hWc.fourierInv_fourier_eq hWi (hHW ▸ H.integrable)) z
  · rw [integral_pos_iff_support_of_nonneg
      (fun y => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (hint z)]
    have hcont : Continuous fun y => (g y).re ^ 2 * ρ (z - y) := by
      have h1 : Continuous fun y => (g y).re := Complex.continuous_re.comp g.continuous
      exact (h1.pow 2).mul (hρc.comp (continuous_const.sub continuous_id))
    refine IsOpen.measure_pos volume hcont.isOpen_support ⟨0, ?_⟩
    · refine mul_ne_zero (pow_ne_zero 2 fun h => hg0 ?_) (Real.exp_pos _).ne'
      rw [hgre 0, h, Complex.ofReal_zero]
  · rw [FourierTransform.fourier_fourierInv_eq]
    exact hHc

end ConeMultiplier
