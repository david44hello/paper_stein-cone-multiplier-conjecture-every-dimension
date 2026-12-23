/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Fefferman.Defs
public import ConeMultiplier.Upper.Theorem11Dual
public import ConeMultiplier.Upper.JoinTime

/-!
# The multiplier of the ball is symmetric
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform RealInnerProductSpace

/-- The product of the symbol with an integrable function is integrable. -/
theorem integrable_ballSymbol_mul {d : ℕ} {h : Space d → ℂ} (hh : Integrable h) :
    Integrable fun ξ => (ballSymbol 0 ξ : ℂ) * h ξ := by
  have h1 : (fun ξ => (ballSymbol 0 ξ : ℂ) * h ξ) = (Metric.ball (0 : Space d) 1).indicator h := by
    funext ξ
    rw [ballSymbol, Set.indicator]
    simp only [mem_ball_zero_iff, Real.rpow_zero]
    split_ifs <;> simp
  rw [h1]
  exact hh.indicator measurableSet_ball

theorem continuous_ballOp_zero {d : ℕ} (f : 𝓢(Space d, ℂ)) : Continuous (ballOp 0 f) :=
  continuous_fourierInv_any _

theorem integral_ballOp_zero_pairing {d : ℕ} (f g : 𝓢(Space d, ℂ)) :
    ∫ z, g z * ballOp 0 f z = ∫ z, f z * ballOp 0 g z :=
  even_multiplier_integral_pairing (m := fun w => (ballSymbol 0 w : ℂ))
    (fun w => by simp only [ballSymbol, norm_neg]) f g (integrable_ballSymbol_mul (𝓕 f).integrable)
    (integrable_ballSymbol_mul (𝓕 g).integrable)

/-- A bound for the dual exponent gives the same bound for `p`. -/
theorem ballOp_dual_bound {d : ℕ} {p : ℝ} (hp : 1 < p) {K : ℝ≥0}
    (h : ∀ g : 𝓢(Space d, ℂ), eLpNorm (ballOp 0 g) (ENNReal.ofReal (p / (p - 1))) ≤
      K * eLpNorm g (ENNReal.ofReal (p / (p - 1)))) (f : 𝓢(Space d, ℂ)) :
    eLpNorm (ballOp 0 f) (ENNReal.ofReal p) ≤ K * eLpNorm f (ENNReal.ofReal p) := by
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  refine eLpNorm_le_of_continuous_of_pairing hp (continuous_ballOp_zero f) fun g => ?_
  rw [integral_ballOp_zero_pairing f g]
  calc ‖∫ z, f z * ballOp 0 g z‖ₑ
      ≤ eLpNorm f (ENNReal.ofReal p) volume * eLpNorm (ballOp 0 g) (ENNReal.ofReal (p / (p - 1))) volume :=
        enorm_integral_mul_le_eLpNorm volume f.continuous.aestronglyMeasurable
          (continuous_ballOp_zero g).aestronglyMeasurable hpq
    _ ≤ eLpNorm f (ENNReal.ofReal p) volume * (K * eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume) :=
        mul_le_mul' le_rfl (h g)
    _ = _ := by ring

end ConeMultiplier
