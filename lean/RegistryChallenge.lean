/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib

/-!
# Stein's cone multiplier conjecture, and maximal cone multipliers

The compared statements of *Stein's (1979) Cone Multiplier Conjecture Is True in Every Dimension* by Dave Goel: Theorems 1.1
to 1.4, Proposition 5.2, and the negative answer to Conjecture 1 of Chen, He, Li and Yan. The file imports Mathlib only.

* First come the definitions: the symbol and the operator of the cone multiplier, its maximal operators with their strong and
  weak norms, the number of octaves that a set of apertures meets, and the thresholds.
* Then come fifteen theorems with open proofs. The library `ConeMultiplier` proves them.

No theorem has a result of another author as a hypothesis. `n` is the dimension of `x`, so the space is `ℝ^{n+1}`, `n ≥ 2`.
The exponent `p` is a real number where only norms occur, and an element of `[0, ∞]` where the space `L^p` occurs. The norms of
the maximal operators are least constants for Schwartz functions, with values in `[0, ∞]`.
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

/-! ## The compared statements -/

/-- **Theorem 1.1, sufficiency** (Stein's conjecture): for `1 < p < ∞` and `λ > λ_St(n, p)` the operator `T_a^λ`
extends to a bounded operator on `L^p(ℝ^{n+1})`, and its norm is the same number `C` for all apertures `a`. -/
theorem theorem_1_1_sufficiency {n : ℕ} (hn : 2 ≤ n) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp : p < ∞) {lam : ℝ} (hlam : lamSt n p.toReal < lam) :
    ∃ C : ℝ, ∀ a : ℝ, 0 < a → ∃ T : Lp ℂ p (volume : Measure (Spacetime n)) →L[ℂ]
      Lp ℂ p (volume : Measure (Spacetime n)), IsConeExtension p lam a T ∧ ‖T‖ = C := by
  sorry

/-- **Theorem 1.1, necessity**: for `1 < p < ∞`, `p ≠ 2` and `0 ≤ λ ≤ λ_St(n, p)` no aperture has an `L^p`
bound. -/
theorem theorem_1_1_necessity {n : ℕ} (hn : 2 ≤ n) (p : ℝ≥0∞) (hp1 : 1 < p) (hp : p < ∞)
    (hp2 : p ≠ 2) {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ lamSt n p.toReal) {a : ℝ} (ha : 0 < a) :
    ¬ ∃ C : ℝ≥0, ∀ f : 𝓢(Spacetime n, ℂ), eLpNorm (coneOp lam a f) p ≤ C * eLpNorm f p := by
  sorry

/-- **Theorem 1.2**, the aperture-entropy law, for `1 < p < ∞`, `λ > λ_max(n, p)` and every nonempty set `E` of
apertures. The constants `c` and `C` depend on `n`, `p` and `λ` only. For `D(E) = ∞` the growth is `∞`, and then all
four numbers are `∞`. -/
theorem theorem_1_2_law {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p) {lam : ℝ}
    (hlam : lamMax n p < lam) :
    ∃ c C : ℝ≥0, 0 < c ∧ ∀ E : Set ℝ, E.Nonempty → E ⊆ Ioi 0 →
      c * entropyGrowth (octaveCount E) ≤ maxNormWeak n p lam E ∧
      maxNormWeak n p lam E ≤ maxNorm n p lam E ∧
      maxNorm n p lam E ≤ C * entropyGrowth (octaveCount E) := by
  sorry

/-- **Theorem 1.2**, "in particular": for `1 < p < ∞`, `λ > λ_max(n, p)` and a nonempty set `E` of apertures the
strong bound holds if and only if `D(E) < ∞`, and so does the weak bound. -/
theorem theorem_1_2_bounded_iff {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p) {lam : ℝ}
    (hlam : lamMax n p < lam) {E : Set ℝ} (hne : E.Nonempty) (hE : E ⊆ Ioi 0) :
    (maxNorm n p lam E < ⊤ ↔ octaveCount E < ⊤) ∧ (maxNormWeak n p lam E < ⊤ ↔ octaveCount E < ⊤) := by
  sorry

/-- **Theorem 1.2**, the extension to `L^p`: for `1 < p < ∞` and `λ > λ_max(n, p)` every `f ∈ L^p` has a family
`U a = T_a^λ f` that is continuous in `a` at almost every point. For all nonempty sets `E` of apertures that meet
finitely many octaves, its supremum over `a ∈ E` satisfies the strong and the weak bound with the same norms as for
Schwartz functions.
-/
theorem theorem_1_2_extension {n : ℕ} (hn : 2 ≤ n) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp : p < ∞) {lam : ℝ} (hlam : lamMax n p.toReal < lam)
    (f : Lp ℂ p (volume : Measure (Spacetime n))) :
    ∃ U : ℝ → Spacetime n → ℂ, IsCanonicalFamily p lam f U ∧
      ∀ E : Set ℝ, E.Nonempty → E ⊆ Ioi 0 → octaveCount E ≠ ⊤ →
        strongNorm p.toReal (fun z => ⨆ a ∈ E, ‖U a z‖ₑ) ≤ maxNorm n p.toReal lam E * ‖f‖ₑ ∧
        weakNorm p.toReal (fun z => ⨆ a ∈ E, ‖U a z‖ₑ) ≤ maxNormWeak n p.toReal lam E * ‖f‖ₑ := by
  sorry

/-- The maximal functions are measurable (Section 1.2): for every order `λ ≥ 0`, every set `E` of apertures and
every Schwartz function `f` the function `M_E^λ f` is Borel measurable, because each `T_a^λ f` is continuous. -/
theorem maxOp_measurable {n : ℕ} {lam : ℝ} (_ : 0 ≤ lam) (E : Set ℝ) (f : 𝓢(Spacetime n, ℂ)) :
    Measurable (maxOp lam E f) := by
  sorry

/-- For `f ∈ L^p`, `1 ≤ p ≤ ∞`, the supremum of the continuous family over any set `E` of apertures is measurable,
up to a set of measure zero, also for `D(E) = ∞`. -/
theorem canonicalFamily_measurable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {lam : ℝ}
    {f : Lp ℂ p (volume : Measure (Spacetime n))} {U : ℝ → Spacetime n → ℂ}
    (hU : IsCanonicalFamily p lam f U) {E : Set ℝ} (hE : E ⊆ Ioi 0) :
    AEMeasurable (fun z => ⨆ a ∈ E, ‖U a z‖ₑ) := by
  sorry

/-- **Theorem 1.2**, sharpness of the threshold: for `1 < p < ∞` and `0 ≤ λ ≤ λ_max(n, p)` there is no strong
bound over a compact interval `[a₀, a₁]`, `0 < a₀ < a₁`, even if the temporal frequencies of the inputs stay in
a slab `c₁ ≤ |τ| ≤ c₂`, `0 < c₁ < c₂`. The case `p = 2`, `λ = 0` is included. -/
theorem theorem_1_2_sharp {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ lamMax n p)
    {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha : a₀ < a₁) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hc : c₁ < c₂) :
    ¬ ∃ C : ℝ≥0, ∀ f : 𝓢(Spacetime n, ℂ), (∀ w, 𝓕 f w ≠ 0 → |temporal w| ∈ Icc c₁ c₂) →
      strongNorm p (maxOp lam (Icc a₀ a₁) f) ≤ C * eLpNorm f (ENNReal.ofReal p) := by
  sorry

/-- For every Schwartz symbol `ψ` in the frequency `τ` and every Schwartz function `f` there is exactly one
Schwartz function `g` with `𝓕 g = ψ(τ) 𝓕 f`. This is `P_slab f` in Theorem 1.3. -/
theorem existsUnique_slabProjection {n : ℕ} (ψ : 𝓢(ℝ, ℂ)) (f : 𝓢(Spacetime n, ℂ)) :
    ∃! g : 𝓢(Spacetime n, ℂ), ∀ w, 𝓕 g w = ψ (temporal w) * 𝓕 f w := by
  sorry

/-- **Theorem 1.3**, the maximal bound over all apertures, for `1 < p < ∞`, `λ > λ_max(n, p)` and `0 < c₁ < c₂`.
`ψ` is the symbol of `P_slab`, a Schwartz function with values `0` outside `c₁ ≤ |τ| ≤ c₂`, and `g = P_slab f` (see
the theorem before).
The constant `C` depends on `n`, `p`, `λ`, `c₁` and `c₂` only. In print the inverse Fourier transform is
`(2π)^{-1} ∫ ψ(τ) e^{iτt} dτ`; its `L¹` norm is the same number as the one of `𝓕⁻ ψ`. With `e^{-2πi tτ}` in
place of `e^{-i tτ}` the frequencies change by the factor `2π`, so only the names of the arbitrary numbers `c₁`
and `c₂` change. -/
theorem theorem_1_3_bound {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p) {lam : ℝ}
    (hlam : lamMax n p < lam) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ < c₂) :
    ∃ C : ℝ≥0, ∀ ψ : 𝓢(ℝ, ℂ), (∀ τ, ψ τ ≠ 0 → |τ| ∈ Icc c₁ c₂) → ∀ f g : 𝓢(Spacetime n, ℂ),
      (∀ w, 𝓕 g w = ψ (temporal w) * 𝓕 f w) →
      strongNorm p (maxOp lam (Ioi 0) g) ≤
        C * eLpNorm (𝓕⁻ (ψ : ℝ → ℂ)) 1 * eLpNorm f (ENNReal.ofReal p) := by
  sorry

/-- **Theorem 1.3**, convergence, for `1 < p < ∞` and `λ > λ_max(n, p)`: if the temporal frequencies of
`f ∈ L^p` stay in a slab `c₁ ≤ |τ| ≤ c₂`, `0 < c₁ < c₂`, then `T_a^λ f → f` as `a → ∞` at almost every point, for the
family that is continuous in `a`. Such a family exists by Theorem 1.2. -/
theorem theorem_1_3_convergence {n : ℕ} (hn : 2 ≤ n) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp : p < ∞) {lam : ℝ} (hlam : lamMax n p.toReal < lam) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ < c₂)
    (f : Lp ℂ p (volume : Measure (Spacetime n))) (hf : HasSlabSpectrum c₁ c₂ f)
    {U : ℝ → Spacetime n → ℂ} (hU : IsCanonicalFamily p lam f U) :
    ∀ᵐ z, Tendsto (fun a => U a z) atTop (𝓝 (f z)) := by
  sorry

/-- **Proposition 5.2**, the lower bound for every order `λ > 0`, every finite `p ≥ 1` and every nonempty set `E` of
apertures. -/
theorem proposition_5_2 {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 ≤ p) {lam : ℝ} (hlam : 0 < lam) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ E : Set ℝ, E.Nonempty → E ⊆ Ioi 0 →
      c * entropyGrowth (octaveCount E) ≤ maxNormWeak n p lam E := by
  sorry

/-- **Theorem 1.4.** For every sequence of apertures `a_k → ∞`, or `a_k → 0`, there is a continuous real
function `f` on `ℝ^{n+1}` that decays faster than every power, and `u a λ` is the continuous function that
represents `T_a^λ f`, such that for almost every point `z`: for every compact interval `[λ₀, λ₁] ⊂ (0, ∞)` there
is a subsequence along which `inf_{λ ∈ [λ₀, λ₁]} |T_{a_k}^λ f(z)| → ∞`, and `|T_{a_k}^λ f(z)|` is unbounded in
`k` for all `λ > 0` simultaneously. -/
theorem theorem_1_4 {n : ℕ} (hn : 2 ≤ n) (a : ℕ → ℝ) (ha : ∀ k, 0 < a k)
    (hlim : Tendsto a atTop atTop ∨ Tendsto a atTop (𝓝 0)) :
    ∃ f : Spacetime n → ℝ, Continuous f ∧ (∀ N : ℕ, ∃ C : ℝ, ∀ z, (1 + ‖z‖) ^ N * |f z| ≤ C) ∧
      ∃ u : ℝ → ℝ → Spacetime n → ℝ,
        (∀ b lam, 0 < b → 0 < lam → Continuous (u b lam) ∧
          IsConeImage lam b (fun z => (f z : ℂ)) fun z => (u b lam z : ℂ)) ∧
        ∀ᵐ z,
          (∀ lam₀ lam₁ : ℝ, 0 < lam₀ → lam₀ ≤ lam₁ → ∃ k : ℕ → ℕ, StrictMono k ∧
            Tendsto (fun j => ⨅ lam : Icc lam₀ lam₁, |u (a (k j)) lam z|) atTop atTop) ∧
          ∀ lam : ℝ, 0 < lam → ∀ M : ℝ, ∃ᶠ k in atTop, M < |u (a k) lam z| := by
  sorry

/-- **Conjecture 1 of Chen, He, Li and Yan**, the part on convergence, is false: there is one continuous real
function `f`, which lies in every `L^p`, `1 ≤ p ≤ ∞`, such that for every order `λ > 0` the functions `T_a^λ f`
do not converge to `f` as `a → ∞`, at almost every point. Here `v a` is any choice of the function
`T_a^λ f ∈ L²` for each `a`. Since `f` lies in `L²` and in every `L^p`, this is also the image of `f` under the
extension of `T_a^λ` to `L^p`, where it exists. -/
theorem conjecture_1_convergence_false {n : ℕ} (hn : 2 ≤ n) :
    ∃ f : Spacetime n → ℝ, Continuous f ∧
      (∀ p : ℝ≥0∞, MemLp (fun z => (f z : ℂ)) p) ∧
      ∀ lam : ℝ, 0 < lam → ∀ v : ℝ → Spacetime n → ℂ,
        (∀ a, 0 < a → IsConeImage lam a (fun z => (f z : ℂ)) (v a)) →
        ∀ᵐ z, ¬ Tendsto (fun a => v a z) atTop (𝓝 (f z : ℂ)) := by
  sorry

/-- **Conjecture 1 of Chen, He, Li and Yan**, the part on boundedness, is false: for every finite `p ≥ 1` and every
order `λ > 0` the maximal operator over all apertures is not bounded on `L^p`, not even into weak `L^p`. -/
theorem conjecture_1_boundedness_false {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 ≤ p) {lam : ℝ}
    (hlam : 0 < lam) :
    maxNorm n p lam (Ioi 0) = ⊤ ∧ maxNormWeak n p lam (Ioi 0) = ⊤ := by
  sorry

end ConeMultiplier
