/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Many.ShellsLtTwoRect

/-!
# The input for the interval of apertures: `𝓕 f (ξ, τ) = ψ(τ) χ(ξ)`
-/

@[expose] public section

namespace ConeMultiplier.WedgeAux

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.Wave
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

variable {n : ℕ}

theorem exists_schwartz {ψ : ℝ → ℝ} {χ : Space n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hχ : ContDiff ℝ ∞ χ)
    {M N : ℝ} (hM : ∀ τ, ψ τ ≠ 0 → |τ| ≤ M) (hN : ∀ ξ, χ ξ ≠ 0 → ‖ξ‖ ≤ N) :
    ∃ f : 𝓢(Spacetime n, ℂ), ∀ w,
      𝓕 (f : Spacetime n → ℂ) w = ((ψ (temporal w) * χ (spatial w) : ℝ) : ℂ) := by
  have h1 : ContDiff ℝ ∞ fun w : Spacetime n => ((ψ (temporal w) * χ (spatial w) : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp
      ((hψ.comp ShellsLt.contDiff_temporal).mul (hχ.comp ShellsLt.contDiff_spatial))
  have h2 : HasCompactSupport fun w : Spacetime n =>
      ((ψ (temporal w) * χ (spatial w) : ℝ) : ℂ) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Spacetime n) (|N| + |M|))
      fun w hw => ?_
    by_contra h
    refine hw (mem_closedBall_zero_iff.2 ?_)
    have h0 : ψ (temporal w) * χ (spatial w) ≠ 0 := by exact_mod_cast h
    have h3 := (hM _ (left_ne_zero_of_mul h0)).trans (le_abs_self M)
    have h4 := (hN _ (right_ne_zero_of_mul h0)).trans (le_abs_self N)
    have h5 : ‖w‖ ^ 2 = ‖spatial w‖ ^ 2 + temporal w ^ 2 := by
      rw [← WaveRep.norm_sq_joinTime, ShellsLt.joinTime_spatial]
    have h6 : temporal w ^ 2 ≤ |M| ^ 2 := by
      rw [← sq_abs (temporal w)]
      exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    have h7 := pow_le_pow_left₀ (norm_nonneg _) h4 2
    refine WaveRep.le_of_sq_le_sq' ?_ (by positivity)
    nlinarith [mul_nonneg (abs_nonneg N) (abs_nonneg M)]
  refine ⟨𝓕⁻ (h2.toSchwartzMap h1), fun w => ?_⟩
  rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
  rfl

/-- The factors `ψ` and `χ`, and the Schwartz function. -/
theorem exists_input (n : ℕ) {c₁ c₂ N : ℝ} (hc : c₁ < c₂) (hN : 0 < N) :
    ∃ (ψ : ℝ → ℝ) (χ : Space n → ℝ) (f : 𝓢(Spacetime n, ℂ)), Continuous ψ ∧ (∀ τ, 0 ≤ ψ τ) ∧
      (∀ τ, ψ τ ≠ 0 → τ ∈ Icc c₁ c₂) ∧ (∃ τ, ψ τ ≠ 0) ∧ (∀ ξ, ‖ξ‖ ≤ N → χ ξ = 1) ∧
      ∀ w, 𝓕 (f : Spacetime n → ℂ) w = ((ψ (temporal w) * χ (spatial w) : ℝ) : ℂ) := by
  let b₁ : ContDiffBump ((c₁ + c₂) / 2 : ℝ) :=
    ⟨(c₂ - c₁) / 8, (c₂ - c₁) / 4, by linarith, by linarith⟩
  let b₂ : ContDiffBump (0 : Space n) := ⟨N, N + 1, hN, by linarith⟩
  have h1 : ∀ τ, b₁ τ ≠ 0 → τ ∈ Icc c₁ c₂ := by
    intro τ h
    by_contra h2
    refine h (b₁.zero_of_le_dist ?_)
    change (c₂ - c₁) / 4 ≤ dist τ ((c₁ + c₂) / 2)
    rw [Real.dist_eq]
    by_contra h3
    rw [not_le, abs_lt] at h3
    exact h2 ⟨by linarith, by linarith⟩
  obtain ⟨f, hf⟩ := exists_schwartz (n := n) (ψ := b₁) (χ := b₂) b₁.contDiff b₂.contDiff
    (M := max |c₁| |c₂|) (N := N + 1) (fun τ h => abs_le_max_abs_abs (h1 τ h).1 (h1 τ h).2)
    (fun ξ h => by
      by_contra h2
      refine h (b₂.zero_of_le_dist ?_)
      rw [dist_zero_right]
      exact (not_le.1 h2).le)
  refine ⟨b₁, b₂, f, b₁.continuous, fun τ => b₁.nonneg, h1, ⟨(c₁ + c₂) / 2, ?_⟩, fun ξ hξ => ?_, hf⟩
  · rw [b₁.one_of_mem_closedBall (Metric.mem_closedBall_self b₁.rIn_pos.le)]
    exact one_ne_zero
  · exact b₂.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hξ)

end ConeMultiplier.WedgeAux
