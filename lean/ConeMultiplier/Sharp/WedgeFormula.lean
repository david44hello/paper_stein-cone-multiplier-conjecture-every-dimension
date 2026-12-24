/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Sharp.Defs
public import ConeMultiplier.Upper.WavePointwiseCoords
public import ConeMultiplier.Div.Modulate

/-!
# The cone operator on a tensor product, as an integral over the kernels of balls
-/

@[expose] public section

namespace ConeMultiplier.WedgeAux

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.Wave
open scoped ENNReal NNReal SchwartzMap FourierTransform

variable {n : ℕ}

/-- The kernel of the Bochner-Riesz multiplier of the unit ball. -/
noncomputable def ballKernel (n : ℕ) (lam : ℝ) : Space n → ℂ :=
  𝓕⁻ fun ξ => (ballSymbol lam ξ : ℂ)

theorem coneSymbol_joinTime (lam : ℝ) {a τ : ℝ} (h : 0 < a * τ) (hτ : 0 < τ) (ξ : Space n) :
    coneSymbol lam a (joinTime ξ τ) = ballSymbol lam ((a * τ)⁻¹ • ξ) := by
  have h1 : ‖(a * τ)⁻¹ • ξ‖ = ‖ξ‖ / (a * τ) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
  simp only [coneSymbol, ballSymbol, WaveRep.spatialNorm_joinTime, WaveRep.temporal_joinTime,
    abs_of_pos hτ, h1, div_lt_one h, div_pow]

/-- The integral over `ξ` for a fixed `τ`. -/
theorem integral_slice (lam : ℝ) {b : ℝ} (hb : 0 < b) (x : Space n) :
    ∫ ξ : Space n, WaveRep.phase (inner ℝ ξ x) * (ballSymbol lam (b⁻¹ • ξ) : ℂ) =
      ((b ^ n : ℝ) : ℂ) * ballKernel n lam (b • x) := by
  rw [ballKernel, WaveRep.fourierInv_eq_phase]
  have h1 := Measure.integral_comp_smul (volume : Measure (Space n))
    (fun η : Space n => WaveRep.phase (inner ℝ η (b • x)) * (ballSymbol lam η : ℂ)) b⁻¹
  rw [finrank_euclideanSpace, Fintype.card_fin, inv_pow, inv_inv, abs_of_pos (by positivity),
    Complex.real_smul] at h1
  rw [← h1]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only [real_inner_smul_left, real_inner_smul_right]
  rw [← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]

/-- If `𝓕 f (ξ, τ) = ψ(τ) χ(ξ)` and `χ = 1` on the slices of the cone, then `T_a f` is an integral over
the dilates of the kernel of the ball. -/
theorem coneOp_joinTime {lam a : ℝ} (hlam : 0 ≤ lam) (ha : 0 < a) {ψ : ℝ → ℝ} {χ : Space n → ℝ}
    (f : 𝓢(Spacetime n, ℂ))
    (hf : ∀ (ξ : Space n) (τ : ℝ), 𝓕 (f : Spacetime n → ℂ) (joinTime ξ τ) = ((ψ τ * χ ξ : ℝ) : ℂ))
    (hψ : ∀ τ, ψ τ ≠ 0 → 0 < τ ∧ ∀ ξ : Space n, ‖ξ‖ < a * τ → χ ξ = 1) (x : Space n) (t : ℝ) :
    coneOp lam a f (joinTime x t) = ∫ τ : ℝ, WaveRep.phase (τ * t) *
      ((ψ τ : ℂ) * ((((a * τ) ^ n : ℝ) : ℂ) * ballKernel n lam ((a * τ) • x))) := by
  have hi : Integrable fun w : Spacetime n => WaveRep.phase (inner ℝ w (joinTime x t)) *
      ((coneSymbol lam a w : ℂ) * 𝓕 (f : Spacetime n → ℂ) w) := by
    have h1 := integrable_symbol_mul hlam a (𝓕 f).integrable
    rw [SchwartzMap.fourier_coe] at h1
    refine h1.mono ((WaveRep.continuous_phase.comp (by fun_prop)).aestronglyMeasurable.mul
      h1.aestronglyMeasurable) (.of_forall fun w => ?_)
    rw [norm_mul, WaveRep.norm_phase, one_mul]
  rw [coneOp, SchwartzMap.fourier_coe, WaveRep.fourierInv_eq_phase, WaveRep.integral_joinTime, Measure.volume_eq_prod,
    integral_prod_symm _ (WaveRep.integrable_joinTime hi)]
  refine integral_congr_ae (.of_forall fun τ => ?_)
  simp only [WaveRep.inner_joinTime, hf]
  by_cases h0 : ψ τ = 0
  · simp [h0]
  obtain ⟨hτ, hχ⟩ := hψ τ h0
  have hb : 0 < a * τ := mul_pos ha hτ
  rw [← integral_slice lam hb x, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only [coneSymbol_joinTime lam hb hτ, WaveRep.phase_add]
  by_cases h1 : ballSymbol lam ((a * τ)⁻¹ • ξ) = 0
  · simp only [h1, Complex.ofReal_zero, zero_mul, mul_zero]
  have h2 : ‖ξ‖ < a * τ := by
    by_contra h
    refine h1 (ite_eq_right ?_)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, div_lt_one hb]
    exact h
  rw [hχ ξ h2, mul_one]
  ring

end ConeMultiplier.WedgeAux
