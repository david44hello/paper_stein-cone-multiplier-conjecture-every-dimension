/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Div.ConeImage
public import OAI.Analysis.Fourier.BochnerRiesz.DualBound

/-!
# Theorem 1.1: the bound for `p = 2`, and duality
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

variable {n : ℕ}

/-- The cone multiplier is a contraction in the norm of `L²`. -/
theorem eLpNorm_coneOp_two_le {lam : ℝ} (hlam : 0 ≤ lam) (a : ℝ) (f : 𝓢(Spacetime n, ℂ)) :
    eLpNorm (coneOp lam a f) 2 volume ≤ eLpNorm f 2 volume := by
  obtain ⟨hf, hu, h⟩ := isConeImage_coneOp hlam a f
  have h1 : ‖hu.toLp (coneOp lam a f)‖ ≤ ‖hf.toLp f‖ := by
    rw [← Lp.norm_fourier_eq (hu.toLp _), ← Lp.norm_fourier_eq (hf.toLp _)]
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [h] with w hw
    rw [hw, norm_mul, Complex.norm_real, Real.norm_of_nonneg (coneSymbol_nonneg lam a w)]
    exact mul_le_of_le_one_left (norm_nonneg _) (coneSymbol_le_one hlam a w)
  have h2 := ENNReal.ofReal_le_ofReal h1
  rwa [ofReal_norm, ofReal_norm, Lp.enorm_def, Lp.enorm_def, eLpNorm_congr_ae hu.coeFn_toLp,
    eLpNorm_congr_ae hf.coeFn_toLp] at h2

/-- Integrals against Schwartz functions control the `L^p` norm of a continuous function. The
function need not be in `L^p` at the start. -/
theorem eLpNorm_le_of_continuous_of_pairing {d : ℕ} {p : ℝ} (hp : 1 < p)
    {F : EuclideanSpace ℝ (Fin d) → ℂ} (hF : Continuous F) {A : ℝ≥0∞}
    (hb : ∀ g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      ‖∫ x, g x * F x‖ₑ ≤ A * eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume) :
    eLpNorm F (ENNReal.ofReal p) volume ≤ A := by
  let χ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := fun N =>
    ⟨N + 1, N + 2, by positivity, by linarith⟩
  have hc : ∀ N, Continuous fun x => (χ N x : ℂ) := fun N =>
    Complex.continuous_ofReal.comp (χ N).continuous
  have hcs : ∀ N, HasCompactSupport fun x => (χ N x : ℂ) := fun N =>
    (χ N).hasCompactSupport.comp_left Complex.ofReal_zero
  refine eLpNorm_le_of_tendsto_pointwise volume (f := fun N x => (χ N x : ℂ) * F x)
    (fun N => ((hc N).mul hF).aestronglyMeasurable) hF.aestronglyMeasurable (fun x => ?_)
    (by linarith) fun N => ?_
  · obtain ⟨M, hM⟩ := exists_nat_ge ‖x‖
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop M] with N hN
    have h1 : χ N x = 1 := by
      refine (χ N).one_of_mem_closedBall ?_
      have h2 : (M : ℝ) ≤ N := Nat.cast_le.2 hN
      rw [mem_closedBall_zero_iff]
      change ‖x‖ ≤ (N : ℝ) + 1
      linarith
    rw [h1, Complex.ofReal_one, one_mul]
  · refine eLpNorm_le_of_schwartz_pairing hp
      (((hc N).mul hF).memLp_of_hasCompactSupport (hcs N).mul_right) fun g => ?_
    have hs : ContDiff ℝ ∞ fun x => (χ N x : ℂ) * g x :=
      (Complex.ofRealCLM.contDiff.comp (χ N).contDiff).mul (g.smooth ⊤)
    have hsc : HasCompactSupport fun x => (χ N x : ℂ) * g x := (hcs N).mul_right
    have h1 := hb (hsc.toSchwartzMap hs)
    have e1 : ∫ x, g x * ((χ N x : ℂ) * F x) = ∫ x, hsc.toSchwartzMap hs x * F x := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change g x * ((χ N x : ℂ) * F x) = (χ N x : ℂ) * g x * F x
      ring
    change ‖∫ x, g x * ((χ N x : ℂ) * F x)‖ₑ ≤ _
    rw [e1]
    refine h1.trans (mul_le_mul' le_rfl ?_)
    refine eLpNorm_mono (hsc.toSchwartzMap hs).continuous.aestronglyMeasurable fun x => ?_
    change ‖(χ N x : ℂ) * g x‖ ≤ ‖g x‖
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (χ N).nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ N).le_one

/-- The cone multiplier is symmetric. -/
theorem integral_coneOp_pairing {lam : ℝ} (hlam : 0 ≤ lam) (a : ℝ) (f g : 𝓢(Spacetime n, ℂ)) :
    ∫ z, g z * coneOp lam a f z = ∫ z, f z * coneOp lam a g z :=
  even_multiplier_integral_pairing (m := fun w => (coneSymbol lam a w : ℂ))
    (fun w => by rw [coneSymbol_neg]) f g (integrable_symbol_mul hlam a (𝓕 f).integrable)
    (integrable_symbol_mul hlam a (𝓕 g).integrable)

/-- A bound for the dual exponent gives the same bound for `p`. -/
theorem coneOp_dual_bound {lam : ℝ} (hlam : 0 ≤ lam) (a : ℝ) {p : ℝ} (hp : 1 < p) {K : ℝ≥0∞}
    (h : ∀ g : 𝓢(Spacetime n, ℂ), eLpNorm (coneOp lam a g) (ENNReal.ofReal (p / (p - 1))) volume ≤
      K * eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume) (f : 𝓢(Spacetime n, ℂ)) :
    eLpNorm (coneOp lam a f) (ENNReal.ofReal p) volume ≤
      K * eLpNorm f (ENNReal.ofReal p) volume := by
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  refine eLpNorm_le_of_continuous_of_pairing hp (continuous_coneOp hlam a f) fun g => ?_
  rw [integral_coneOp_pairing hlam a f g]
  calc ‖∫ z, f z * coneOp lam a g z‖ₑ
      ≤ eLpNorm f (ENNReal.ofReal p) volume *
          eLpNorm (coneOp lam a g) (ENNReal.ofReal (p / (p - 1))) volume :=
        enorm_integral_mul_le_eLpNorm volume f.continuous.aestronglyMeasurable
          (continuous_coneOp hlam a g).aestronglyMeasurable hpq
    _ ≤ eLpNorm f (ENNReal.ofReal p) volume *
          (K * eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume) := mul_le_mul' le_rfl (h g)
    _ = _ := by ring

end ConeMultiplier
