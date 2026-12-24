/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Many.Theorem12

/-!
# The limit `a → ∞` for a Schwartz function, and the temporal cutoff
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

variable {n : ℕ}

/-- For `τ ≠ 0` the symbol tends to `1` as the aperture grows. -/
private theorem tendsto_coneSymbol_atTop {lam : ℝ} (hlam : 0 < lam) {w : Spacetime n}
    (hw : temporal w ≠ 0) : Tendsto (fun a => coneSymbol lam a w) atTop (𝓝 1) := by
  have h1 : Tendsto (fun a : ℝ => (a * temporal w) ^ 2) atTop atTop := by
    have h2 : Tendsto (fun a : ℝ => a ^ 2 * temporal w ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).atTop_mul_const (by positivity)
    simpa only [mul_pow] using h2
  have h3 : Tendsto (fun a : ℝ => coneHeight a w) atTop (𝓝 1) := by
    have h4 := (tendsto_const_nhds (x := (1 : ℝ))).sub (h1.const_div_atTop (spatialNorm w ^ 2))
    rw [sub_zero] at h4
    exact h4
  have h5 : Tendsto (fun a : ℝ => (max (coneHeight a w) 0) ^ lam) atTop (𝓝 1) := by
    have h6 := (h3.max (tendsto_const_nhds (x := (0 : ℝ)))).rpow_const (p := lam) (Or.inr hlam.le)
    simpa only [max_eq_left (zero_le_one' ℝ), Real.one_rpow] using h6
  refine h5.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  exact (Octave.coneSymbol_eq hlam ha hw).symm

/-- For a Schwartz function `T_a^λ g → g` at every point as `a → ∞`. -/
theorem tendsto_coneOp_atTop {lam : ℝ} (hlam : 0 < lam) (g : 𝓢(Spacetime n, ℂ)) (z : Spacetime n) :
    Tendsto (fun a => coneOp lam a g z) atTop (𝓝 (g z)) := by
  have h1 : Tendsto (fun a : ℝ => symbolOp (fun w => (coneSymbol lam a w : ℂ)) g z) atTop
      (𝓝 (symbolOp (fun _ => (1 : ℂ)) g z)) := by
    refine Octave.tendsto_symbolOp (M := 1)
      (fun a => Complex.measurable_ofReal.comp (measurable_coneSymbol lam a)) (fun a w => ?_) ?_ g z
    · change ‖((coneSymbol lam a w : ℝ) : ℂ)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_of_nonneg (coneSymbol_nonneg lam a w)]
      exact coneSymbol_le_one hlam.le a w
    · filter_upwards [Octave.ae_temporal_ne_zero n] with w hw
      have h2 := (Complex.continuous_ofReal.tendsto _).comp (tendsto_coneSymbol_atTop hlam hw)
      rwa [Complex.ofReal_one] at h2
  have h3 : symbolOp (fun _ => (1 : ℂ)) g z = g z := by
    have h4 : 𝓕⁻ (𝓕 g) = g := FourierTransform.fourierInv_fourier_eq g
    have h5 : (𝓕⁻ (𝓕 (g : Spacetime n → ℂ)) : Spacetime n → ℂ) z = g z := by
      rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe, h4]
    simpa only [symbolOp, one_mul] using h5
  rw [h3] at h1
  exact h1

/-- A bump about `0`, equal to `1` for `|τ| ≤ r` and `0` for `|τ| ≥ R`. -/
private noncomputable def bump {r R : ℝ} (hr : 0 < r) (hR : r < R) : ContDiffBump (0 : ℝ) :=
  ⟨r, R, hr, hR⟩

private theorem bump_one {r R : ℝ} (hr : 0 < r) (hR : r < R) {τ : ℝ} (h : |τ| ≤ r) :
    bump hr hR τ = 1 :=
  (bump hr hR).one_of_mem_closedBall (by simpa [bump] using h)

private theorem bump_zero {r R : ℝ} (hr : 0 < r) (hR : r < R) {τ : ℝ} (h : R ≤ |τ|) :
    bump hr hR τ = 0 :=
  (bump hr hR).zero_of_le_dist (by simpa [bump] using h)

/-- A smooth cutoff in `τ`, equal to `1` near `c₁ ≤ |τ| ≤ c₂`, with support in `c₁/2 ≤ |τ| ≤ 2 c₂`. -/
theorem exists_temporalCutoff {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ < c₂) :
    ∃ ψ : 𝓢(ℝ, ℂ), (∀ τ, |τ| ∈ Ioo (3 * c₁ / 4) (5 * c₂ / 4) → ψ τ = 1) ∧
      ∀ τ, ψ τ ≠ 0 → |τ| ∈ Icc (c₁ / 2) (2 * c₂) := by
  have h1 : 0 < 5 * c₂ / 4 := by linarith
  have h2 : 5 * c₂ / 4 < 2 * c₂ := by linarith
  have h3 : 0 < c₁ / 2 := by linarith
  have h4 : c₁ / 2 < 3 * c₁ / 4 := by linarith
  have hs : ContDiff ℝ ∞ fun τ : ℝ => ((bump h1 h2 τ * (1 - bump h3 h4 τ) : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp
      ((bump h1 h2).contDiff.mul (contDiff_const.sub (bump h3 h4).contDiff))
  have hk : HasCompactSupport fun τ : ℝ => ((bump h1 h2 τ * (1 - bump h3 h4 τ) : ℝ) : ℂ) :=
    ((bump h1 h2).hasCompactSupport.mul_right (f' := fun τ => 1 - bump h3 h4 τ)).comp_left
      (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero
  refine ⟨hk.toSchwartzMap hs, fun τ hτ => ?_, fun τ hτ => ?_⟩
  · change ((bump h1 h2 τ * (1 - bump h3 h4 τ) : ℝ) : ℂ) = 1
    rw [bump_one h1 h2 hτ.2.le, bump_zero h3 h4 hτ.1.le]
    simp
  · change ((bump h1 h2 τ * (1 - bump h3 h4 τ) : ℝ) : ℂ) ≠ 0 at hτ
    refine ⟨?_, ?_⟩
    · by_contra h
      exact hτ (by rw [bump_one h3 h4 (not_le.1 h).le]; simp)
    · by_contra h
      exact hτ (by rw [bump_zero h1 h2 (not_le.1 h).le]; simp)

end ConeMultiplier
