/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib

/-!
# Cone multipliers on `ℝ^{n+1}`: the definitions of the main theorems

Points `z = (x, t)` and frequencies `w = (ξ, τ)` of `ℝ^{n+1} = ℝ^n × ℝ` are vectors with `n + 1`
coordinates, and the last coordinate is `t` or `τ`. The Fourier transform is Mathlib's,
`𝓕 f w = ∫ f(z) e^{-2πi w·z} dz`. The paper uses `e^{-i w·z}`. The symbol of the cone multiplier is
homogeneous of degree `0`, so both conventions give the same operators.
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal SchwartzMap FourierTransform

/-- The space `ℝ^{n+1}` of the points `(x, t)` and of the frequencies `(ξ, τ)`. -/
abbrev Spacetime (n : ℕ) : Type := EuclideanSpace ℝ (Fin (n + 1))

/-- `|ξ|` for `w = (ξ, τ)`. -/
noncomputable def spatialNorm {n : ℕ} (w : Spacetime n) : ℝ :=
  √(∑ i : Fin n, w i.castSucc ^ 2)

/-- `τ` for `w = (ξ, τ)`. -/
def temporal {n : ℕ} (w : Spacetime n) : ℝ := w (Fin.last n)

/-- The symbol `m_a^λ(ξ, τ) = (1 - |ξ|² / (a τ)²)_+^λ` of the cone multiplier of order `λ ≥ 0` and
aperture `a > 0`. It vanishes for `|ξ| ≥ a |τ|`, in particular for `τ = 0`. For `λ = 0` it is the
indicator function of `|ξ| < a |τ|`. -/
noncomputable def coneSymbol {n : ℕ} (lam a : ℝ) (w : Spacetime n) : ℝ :=
  if spatialNorm w < a * |temporal w| then
    (1 - spatialNorm w ^ 2 / (a * temporal w) ^ 2) ^ lam
  else 0

/-- The cone multiplier `T_a^λ f` of a Schwartz function `f`, the inverse Fourier integral of
`m_a^λ · 𝓕 f`. -/
noncomputable def coneOp {n : ℕ} (lam a : ℝ) (f : 𝓢(Spacetime n, ℂ)) : Spacetime n → ℂ :=
  𝓕⁻ fun w => (coneSymbol lam a w : ℂ) * 𝓕 f w

/-- `u` is the image of `f` under the cone multiplier of `L²(ℝ^{n+1})`: both are in `L²`, and the
Fourier transform of `u` is `m_a^λ` times the Fourier transform of `f`. This determines `u` up to
equality almost everywhere, so there is at most one continuous `u`. -/
def IsConeImage {n : ℕ} (lam a : ℝ) (f u : Spacetime n → ℂ) : Prop :=
  ∃ (hf : MemLp f 2) (hu : MemLp u 2),
    (𝓕 (hu.toLp u) : Lp ℂ 2 (volume : Measure (Spacetime n))) =ᵐ[volume]
      fun w => (coneSymbol lam a w : ℂ) *
        (𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure (Spacetime n))) w

/-! ## Maximal operators and their norms -/

/-- The maximal operator `M_E^λ f(z) = sup_{a ∈ E} |T_a^λ f(z)|`, with values in `[0, ∞]`. -/
noncomputable def maxOp {n : ℕ} (lam : ℝ) (E : Set ℝ) (f : 𝓢(Spacetime n, ℂ))
    (z : Spacetime n) : ℝ≥0∞ :=
  ⨆ a ∈ E, ‖coneOp lam a f z‖ₑ

/-- The norm `‖g‖_{L^p}` of a function with values in `[0, ∞]`. -/
noncomputable def strongNorm {n : ℕ} (p : ℝ) (g : Spacetime n → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ z, g z ^ p) ^ (1 / p)

/-- The weak norm `‖g‖_{L^{p,∞}} = sup_{α > 0} α |{g > α}|^{1/p}` of a function with values in
`[0, ∞]`. -/
noncomputable def weakNorm {n : ℕ} (p : ℝ) (g : Spacetime n → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ α : ℝ≥0, α * volume {z | (α : ℝ≥0∞) < g z} ^ (1 / p)

/-- The norm of `M_E^λ` from `L^p` to `L^p`: the least `C ∈ [0, ∞]` with
`‖M_E^λ f‖_{L^p} ≤ C ‖f‖_{L^p}` for all Schwartz functions `f`. -/
noncomputable def maxNorm (n : ℕ) (p lam : ℝ) (E : Set ℝ) : ℝ≥0∞ :=
  sInf {C | ∀ f : 𝓢(Spacetime n, ℂ),
    strongNorm p (maxOp lam E f) ≤ C * eLpNorm f (ENNReal.ofReal p)}

/-- The norm of `M_E^λ` from `L^p` to weak `L^p`: the least `C ∈ [0, ∞]` with
`‖M_E^λ f‖_{L^{p,∞}} ≤ C ‖f‖_{L^p}` for all Schwartz functions `f`. -/
noncomputable def maxNormWeak (n : ℕ) (p lam : ℝ) (E : Set ℝ) : ℝ≥0∞ :=
  sInf {C | ∀ f : 𝓢(Spacetime n, ℂ),
    weakNorm p (maxOp lam E f) ≤ C * eLpNorm f (ENNReal.ofReal p)}

/-- The number `D(E)` of dyadic octaves `[2^j, 2^{j+1})`, `j ∈ ℤ`, that `E` meets. -/
noncomputable def octaveCount (E : Set ℝ) : ℕ∞ :=
  {j : ℤ | (E ∩ Ico ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1))).Nonempty}.encard

/-- The growth `√(log(1 + D))`, and `∞` for `D = ∞`. -/
noncomputable def entropyGrowth (D : ℕ∞) : ℝ≥0∞ :=
  if D = ⊤ then ⊤ else ENNReal.ofReal √(Real.log (1 + D.toNat))

/-! ## Functions in `L^p` -/

/-- `T` is the bounded operator on `L^p` that extends the cone multiplier `T_a^λ`. -/
def IsConeExtension {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (lam a : ℝ)
    (T : Lp ℂ p (volume : Measure (Spacetime n)) →L[ℂ] Lp ℂ p (volume : Measure (Spacetime n))) :
    Prop :=
  ∀ f : 𝓢(Spacetime n, ℂ), T (f.toLp p) =ᵐ[volume] coneOp lam a f

/-- `U a` is `T_a^λ f` for each `a > 0`, for the bounded extension of `T_a^λ` to `L^p`, and for almost every
point `z` the function `a ↦ U a z` is continuous on `(0, ∞)`. For `p < ∞` two such families agree at almost
every point for all `a > 0` at the same time. -/
structure IsCanonicalFamily {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (lam : ℝ)
    (f : Lp ℂ p (volume : Measure (Spacetime n))) (U : ℝ → Spacetime n → ℂ) : Prop where
  continuous : ∀ᵐ z, ContinuousOn (fun a => U a z) (Ioi 0)
  extension : ∀ a, 0 < a → ∃ T : Lp ℂ p (volume : Measure (Spacetime n)) →L[ℂ]
    Lp ℂ p (volume : Measure (Spacetime n)), IsConeExtension p lam a T ∧ U a =ᵐ[volume] T f

/-- The distributional Fourier transform of `f` has its support in the slab `c₁ ≤ |τ| ≤ c₂`. -/
def HasSlabSpectrum {n : ℕ} (c₁ c₂ : ℝ) (f : Spacetime n → ℂ) : Prop :=
  ∀ g : 𝓢(Spacetime n, ℂ), HasCompactSupport g → (∀ w ∈ tsupport g, |temporal w| ∉ Icc c₁ c₂) →
    ∫ z, f z * 𝓕 g z = 0

/-! ## Thresholds -/

/-- Stein's threshold `λ_St(n, p) = max{0, n |1/p - 1/2| - 1/2}`. -/
noncomputable def lamSt (n : ℕ) (p : ℝ) : ℝ := max 0 (n * |1 / p - 1 / 2| - 1 / 2)

/-- The threshold `λ_max(n, p)` of the maximal operators: `max{0, (n-1)/2 - n/p}` for `p ≥ 2` and
`(n+1)(1/p - 1/2)` for `p < 2`. -/
noncomputable def lamMax (n : ℕ) (p : ℝ) : ℝ :=
  if 2 ≤ p then max 0 (((n : ℝ) - 1) / 2 - n / p) else ((n : ℝ) + 1) * (1 / p - 1 / 2)

end ConeMultiplier
