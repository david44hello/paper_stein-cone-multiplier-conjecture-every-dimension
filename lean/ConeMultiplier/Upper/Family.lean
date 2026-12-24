/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Defs
public import ConeMultiplier.Upper.Planar
public import ConeMultiplier.Upper.SumSharp
public import OAI.Analysis.Fourier.BochnerRiesz.RadialPartition
public import OAI.Analysis.Fourier.BochnerRiesz.ScaledTime
public import OAI.Analysis.Fourier.BochnerRiesz.LittlewoodPaleyEndpoint

/-!
# One octave of apertures, `p > 2`: the definitions

The symbol `(1 - |ξ|²/(aτ)²)_+^λ` is a sum of an interior part and of shells
`R^{-λ} φ(R (1 - |ξ|²/(aτ)²))`, `R = 4, 8, 16, …`. Each part is homogeneous of degree `0`, so with a
partition of unity in `|τ|` it is a sum over `k ∈ ℤ` of the dilates `m_a(2^{-k} w)` of one symbol
`m_a` with support in a fixed annulus. Both kinds of parts have the form `coneFamily Φ`.
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open OAI.Analysis.Fourier.LocalSmoothing
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

/-- The norm `(∫ g^p)^{1/p}` of a function with values in `[0, ∞]`. -/
noncomputable def lpNorm {X : Type*} [MeasurableSpace X] (p : ℝ) (g : X → ℝ≥0∞) (μ : Measure X) :
    ℝ≥0∞ := (∫⁻ x, g x ^ p ∂μ) ^ (1 / p)

/-- The operator with the symbol `m`. -/
noncomputable def symbolOp {d : ℕ} (m : Space d → ℂ) (f : Space d → ℂ) : Space d → ℂ :=
  𝓕⁻ fun w => m w * 𝓕 f w

/-- The symbol `m(2^{-k} w)`. -/
noncomputable def dilateSymbol {d : ℕ} (m : Space d → ℂ) (k : ℤ) (w : Space d) : ℂ :=
  m ((2 : ℝ) ^ (-k) • w)

/-- A family of symbols `m_b`, `b ∈ ℝ`, smooth in `(b, w)`, with support in the annulus
`2^{-N} ≤ |w| ≤ 2^N`. -/
structure SymbolFamily {d : ℕ} (N : ℕ) (m : ℝ → Space d → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ fun q : ℝ × Space d => m q.1 q.2
  annulus : ∀ b w, m b w ≠ 0 → (2 : ℝ) ^ (-(N : ℤ)) ≤ ‖w‖ ∧ ‖w‖ ≤ (2 : ℝ) ^ (N : ℤ)

/-- The kernels of the operators with the symbols `m_a(2^{-k} w)`, `a ∈ A`, as one kernel with
values in `ℓ^∞(A)`. -/
noncomputable def familyKernel {d : ℕ} (m : ℝ → Space d → ℂ) (A : Finset ℝ) (k : ℤ) (z : Space d) :
    A → ℂ :=
  fun a => 𝓕⁻ (dilateSymbol (m a) k) z

/-- A smooth cutoff in the aperture, equal to `1` on `[1, 2]` and `0` outside of `(3/4, 9/4)`. -/
noncomputable def apertureCut : ContDiffBump (3 / 2 : ℝ) where
  rIn := 1 / 2
  rOut := 3 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- `θ(τ)` for `τ > 0`, and `0` for `τ ≤ 0`; the support is in `[1/2, 2]`, and
`∑_k θ(2^{-k} τ) = 1` for `τ > 0`. -/
noncomputable def timeCut (tau : ℝ) : ℝ := positiveDyadicPower 0 tau

/-- `1 - |ξ|² / (bτ)²`. -/
noncomputable def coneHeight {n : ℕ} (b : ℝ) (w : Spacetime n) : ℝ :=
  1 - spatialNorm w ^ 2 / (b * temporal w) ^ 2

/-- The symbol `θ(τ) Φ(1 - |ξ|²/(bτ)²)` on the half space `τ > 0`, cut off smoothly in `b`. -/
noncomputable def halfFamily {n : ℕ} (Φ : ℝ → ℝ) (b : ℝ) (w : Spacetime n) : ℂ :=
  ((apertureCut b * timeCut (temporal w) * Φ (coneHeight b w) : ℝ) : ℂ)

/-- The symbol `θ(|τ|) Φ(1 - |ξ|²/(bτ)²)`, cut off smoothly in `b`. -/
noncomputable def coneFamily {n : ℕ} (Φ : ℝ → ℝ) (b : ℝ) (w : Spacetime n) : ℂ :=
  ((apertureCut b * (timeCut (temporal w) + timeCut (-temporal w)) * Φ (coneHeight b w) : ℝ) : ℂ)

/-- The profile of a shell, `y ↦ φ(R y)`. -/
def shellProfile (φ : ℝ → ℝ) (R y : ℝ) : ℝ := φ (R * y)

/-- The interior profile `y^λ (1 - ζ(4y)) ζ(y)` for `y > 0`, with the cutoff `ζ` of the partition. -/
noncomputable def interiorProfile (lam y : ℝ) : ℝ :=
  if 0 < y then y ^ lam * ((1 - radialPartitionCutoff (4 * y)) * radialPartitionCutoff y) else 0

/-- The point `(x, t)` of `ℝ^{n+1}`. -/
noncomputable def joinTime {n : ℕ} (x : Space n) (t : ℝ) : Spacetime n :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp x) t)

end ConeMultiplier
