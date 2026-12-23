/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Many.Defs

/-!
# The square function of the shells in all rectangles
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

/-- The kernel of the operator with the symbol of one shell at the aperture `a`. -/
noncomputable def shellKernel (n : ℕ) (φ : ℝ → ℝ) (R a : ℝ) : Spacetime n → ℂ :=
  𝓕⁻ (coneFamily (n := n) (shellProfile φ R) a)

/-- The square function over a finite set of rectangles of the maximal functions over the
apertures in `A`. -/
noncomputable def rectSquare {n : ℕ} (φ : ℝ → ℝ) (R : ℝ) (A : Finset ℝ) (S : Finset (ℤ × ℤ))
    (g : ℤ × ℤ → Spacetime n → ℂ) (z : Spacetime n) : ℝ≥0∞ :=
  (∑ q ∈ S, (⨆ a ∈ A, ‖convolveKernel (rectKernel (shellKernel n φ R a) q.1 q.2) (g q) z‖ₑ) ^
    (2 : ℝ)) ^ (1 / 2 : ℝ)

end ConeMultiplier
