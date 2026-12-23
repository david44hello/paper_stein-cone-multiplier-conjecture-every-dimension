/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Defs

/-!
# The Bochner-Riesz multiplier of the unit ball
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory
open scoped ENNReal NNReal SchwartzMap FourierTransform

/-- The symbol `(1 - |ξ|²)_+^λ` on `ℝ^n`; for `λ = 0` the indicator function of the open ball. -/
noncomputable def ballSymbol {n : ℕ} (lam : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if ‖ξ‖ < 1 then (1 - ‖ξ‖ ^ 2) ^ lam else 0

/-- The Bochner-Riesz operator of order `λ` at radius one, on Schwartz functions. -/
noncomputable def ballOp {n : ℕ} (lam : ℝ) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    EuclideanSpace ℝ (Fin n) → ℂ :=
  𝓕⁻ fun ξ => (ballSymbol lam ξ : ℂ) * 𝓕 g ξ

/-- C. Fefferman, *The multiplier problem for the ball*, Ann. of Math. 94 (1971), 330-336: for `n ≥ 2` and
`p ≠ 2` the indicator function of the unit ball is not a multiplier of `L^p(ℝ^n)`. -/
def BallMultiplierTheorem : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ p : ℝ, 1 < p → p ≠ 2 → ¬ ∃ C : ℝ≥0, ∀ g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
    eLpNorm (ballOp 0 g) (ENNReal.ofReal p) ≤ C * eLpNorm g (ENNReal.ofReal p)

end ConeMultiplier
