/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Upper.Family

/-!
# Many octaves of apertures: the definitions

The aperture `2^j b`, `b ∈ [1, 2]`, and the temporal frequency `|τ| ~ 2^k` belong to the rectangle
`|ξ| ≲ 2^{j+k}`, `|τ| ~ 2^k` of frequencies.
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

/-- `ξ` for `w = (ξ, τ)`, and `x` for `z = (x, t)`. -/
noncomputable def spatial {n : ℕ} (w : Spacetime n) : Space n := WithLp.toLp 2 fun i => w i.castSucc

/-- The point `(2^{-(j+k)} ξ, 2^{-k} τ)`. -/
noncomputable def rectPoint {n : ℕ} (j k : ℤ) (w : Spacetime n) : Spacetime n :=
  joinTime ((2 : ℝ) ^ (-(j + k)) • spatial w) ((2 : ℝ) ^ (-k) * temporal w)

/-- The symbol `m(2^{-(j+k)} ξ, 2^{-k} τ)`. -/
noncomputable def rectSymbol {n : ℕ} (m : Spacetime n → ℂ) (j k : ℤ) (w : Spacetime n) : ℂ :=
  m (rectPoint j k w)

/-- The kernel `2^{n(j+k)} 2^k K(2^{j+k} x, 2^k t)`. If `K` belongs to the symbol `m`, this is the
kernel of `rectSymbol m j k`. -/
noncomputable def rectKernel {n : ℕ} (K : Spacetime n → ℂ) (j k : ℤ) (z : Spacetime n) : ℂ :=
  (((2 : ℝ) ^ (j + k)) ^ n * (2 : ℝ) ^ k : ℝ) *
    K (joinTime ((2 : ℝ) ^ (j + k) • spatial z) ((2 : ℝ) ^ k * temporal z))

/-- The maximal function in the variable `x`. -/
noncomputable def maxSpace {n : ℕ} (F : Spacetime n → ℝ≥0∞) (z : Spacetime n) : ℝ≥0∞ :=
  ballMaximal volume (fun x : Space n => F (joinTime x (temporal z))) (spatial z)

/-- The maximal function in the variable `t`. -/
noncomputable def maxTime {n : ℕ} (F : Spacetime n → ℝ≥0∞) (z : Spacetime n) : ℝ≥0∞ :=
  ballMaximal volume (fun t : ℝ => F (joinTime (spatial z) t)) (temporal z)

/-- The product symbol `χ₁(ξ) χ₂(τ)`. -/
noncomputable def bandSymbol {n : ℕ} (χ₁ : Space n → ℂ) (χ₂ : ℝ → ℂ) (w : Spacetime n) : ℂ :=
  χ₁ (spatial w) * χ₂ (temporal w)

/-- A smooth even function with support in the annulus `2^{-N} ≤ |v| ≤ 2^N`. -/
structure IsAnnular {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (N : ℕ) (χ : V → ℂ) :
    Prop where
  smooth : ContDiff ℝ ∞ χ
  even : ∀ v, χ (-v) = χ v
  annulus : ∀ v, χ v ≠ 0 → (2 : ℝ) ^ (-(N : ℤ)) ≤ ‖v‖ ∧ ‖v‖ ≤ (2 : ℝ) ^ (N : ℤ)

/-- The symbol `Φ(1 - |ξ|²/(bτ)²)`, homogeneous of degree `0`. -/
noncomputable def heightSymbol {n : ℕ} (Φ : ℝ → ℝ) (b : ℝ) (w : Spacetime n) : ℂ :=
  ((Φ (coneHeight b w) : ℝ) : ℂ)

/-- The growth `√(log(2 + N))`. -/
noncomputable def rootLog (N : ℕ) : ℝ := √(Real.log (2 + N))

end ConeMultiplier
