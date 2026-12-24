/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Defs
import OAI.Analysis.Fourier.LocalSmoothing.Main
public import ConeMultiplier.Slab.Bound
public import ConeMultiplier.Slab.Family
public import ConeMultiplier.Slab.Converge
public import ConeMultiplier.Slab.Projection
public import ConeMultiplier.Sharp.Necessity
public import ConeMultiplier.Fefferman.Main
public import ConeMultiplier.Many.Finiteness
public import ConeMultiplier.Div.Conjecture1
public import ConeMultiplier.Div.Theorem14

/-!
# The main theorems

Theorems 1.1 to 1.4, Proposition 5.2, and the negative answer to Conjecture 1 of Chen, He, Li and Yan. The
definitions stand in `Defs.lean`.

`n` is the dimension of `x`, so the space is `ℝ^{n+1}` with `n ≥ 2`. The exponent `p` is a real number in
Theorem 1.2 and in the bound of Theorem 1.3, and an element of `[0, ∞]` where the space `L^p` occurs. The
norms of maximal operators are least constants for Schwartz functions, as in print.

No theorem of another author is a hypothesis. The paper cites local smoothing for the wave equation and
C. Fefferman's theorem on the multiplier of the ball (1971). Both are proved in Lean too.
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.LocalSmoothing
open scoped ENNReal NNReal SchwartzMap FourierTransform

/-- **Theorem 1.1, sufficiency** (Stein's conjecture): for `1 < p < ∞` and `λ > λ_St(n, p)` the operator `T_a^λ`
extends to a bounded operator on `L^p(ℝ^{n+1})`, and its norm is the same number `C` for all apertures `a`. -/
theorem theorem_1_1_sufficiency {n : ℕ} (hn : 2 ≤ n) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp : p < ∞) {lam : ℝ} (hlam : lamSt n p.toReal < lam) :
    ∃ C : ℝ, ∀ a : ℝ, 0 < a → ∃ T : Lp ℂ p (volume : Measure (Spacetime n)) →L[ℂ]
      Lp ℂ p (volume : Measure (Spacetime n)), IsConeExtension p lam a T ∧ ‖T‖ = C :=
  theorem_1_1_sufficiency_proof euclidean_local_smoothing hn p hp1 hp hlam

/-- **Theorem 1.1, necessity**: for `1 < p < ∞`, `p ≠ 2` and `0 ≤ λ ≤ λ_St(n, p)` no aperture has an `L^p`
bound. -/
theorem theorem_1_1_necessity {n : ℕ} (hn : 2 ≤ n) (p : ℝ≥0∞) (hp1 : 1 < p) (hp : p < ∞)
    (hp2 : p ≠ 2) {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ lamSt n p.toReal) {a : ℝ} (ha : 0 < a) :
    ¬ ∃ C : ℝ≥0, ∀ f : 𝓢(Spacetime n, ℂ), eLpNorm (coneOp lam a f) p ≤ C * eLpNorm f p :=
  theorem_1_1_necessity_proof hn p hp1 hp hp2 (fun _ => ballMultiplierTheorem) hlam0 hlam ha

/-- **Theorem 1.2**, the aperture-entropy law, for `1 < p < ∞`, `λ > λ_max(n, p)` and every nonempty set `E` of
apertures. The constants `c` and `C` depend on `n`, `p` and `λ` only. For `D(E) = ∞` the growth is `∞`, and then all
four numbers are `∞`. -/
theorem theorem_1_2_law {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p) {lam : ℝ}
    (hlam : lamMax n p < lam) :
    ∃ c C : ℝ≥0, 0 < c ∧ ∀ E : Set ℝ, E.Nonempty → E ⊆ Ioi 0 →
      c * entropyGrowth (octaveCount E) ≤ maxNormWeak n p lam E ∧
      maxNormWeak n p lam E ≤ maxNorm n p lam E ∧
      maxNorm n p lam E ≤ C * entropyGrowth (octaveCount E) :=
  theorem_1_2_law_proof euclidean_local_smoothing hn hp hlam

/-- **Theorem 1.2**, "in particular": for `1 < p < ∞`, `λ > λ_max(n, p)` and a nonempty set `E` of apertures the
strong bound holds if and only if `D(E) < ∞`, and so does the weak bound. -/
theorem theorem_1_2_bounded_iff {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p) {lam : ℝ}
    (hlam : lamMax n p < lam) {E : Set ℝ} (hne : E.Nonempty) (hE : E ⊆ Ioi 0) :
    (maxNorm n p lam E < ⊤ ↔ octaveCount E < ⊤) ∧ (maxNormWeak n p lam E < ⊤ ↔ octaveCount E < ⊤) :=
  theorem_1_2_bounded_iff_proof euclidean_local_smoothing hn hp hlam hne hE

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
        weakNorm p.toReal (fun z => ⨆ a ∈ E, ‖U a z‖ₑ) ≤ maxNormWeak n p.toReal lam E * ‖f‖ₑ :=
  theorem_1_2_extension_proof euclidean_local_smoothing hn p hp1 hp hlam f

/-- The maximal functions are measurable (Section 1.2): for every order `λ ≥ 0`, every set `E` of apertures and
every Schwartz function `f` the function `M_E^λ f` is Borel measurable, because each `T_a^λ f` is continuous. -/
theorem maxOp_measurable {n : ℕ} {lam : ℝ} (_ : 0 ≤ lam) (E : Set ℝ) (f : 𝓢(Spacetime n, ℂ)) :
    Measurable (maxOp lam E f) :=
  measurable_maxOp lam E f

/-- For `f ∈ L^p`, `1 ≤ p ≤ ∞`, the supremum of the continuous family over any set `E` of apertures is measurable,
up to a set of measure zero, also for `D(E) = ∞`. -/
theorem canonicalFamily_measurable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {lam : ℝ}
    {f : Lp ℂ p (volume : Measure (Spacetime n))} {U : ℝ → Spacetime n → ℂ}
    (hU : IsCanonicalFamily p lam f U) {E : Set ℝ} (hE : E ⊆ Ioi 0) :
    AEMeasurable (fun z => ⨆ a ∈ E, ‖U a z‖ₑ) :=
  hU.aemeasurable_iSup hE

/-- **Theorem 1.2**, sharpness of the threshold: for `1 < p < ∞` and `0 ≤ λ ≤ λ_max(n, p)` there is no strong
bound over a compact interval `[a₀, a₁]`, `0 < a₀ < a₁`, even if the temporal frequencies of the inputs stay in
a slab `c₁ ≤ |τ| ≤ c₂`, `0 < c₁ < c₂`. The case `p = 2`, `λ = 0` is included. -/
theorem theorem_1_2_sharp {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ lamMax n p)
    {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha : a₀ < a₁) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hc : c₁ < c₂) :
    ¬ ∃ C : ℝ≥0, ∀ f : 𝓢(Spacetime n, ℂ), (∀ w, 𝓕 f w ≠ 0 → |temporal w| ∈ Icc c₁ c₂) →
      strongNorm p (maxOp lam (Icc a₀ a₁) f) ≤ C * eLpNorm f (ENNReal.ofReal p) :=
  theorem_1_2_sharp_proof hn hp (fun _ _ => ballMultiplierTheorem) hlam0 hlam ha₀ ha hc₁ hc

/-- For every Schwartz symbol `ψ` in the frequency `τ` and every Schwartz function `f` there is exactly one
Schwartz function `g` with `𝓕 g = ψ(τ) 𝓕 f`. This is `P_slab f` in Theorem 1.3. -/
theorem existsUnique_slabProjection {n : ℕ} (ψ : 𝓢(ℝ, ℂ)) (f : 𝓢(Spacetime n, ℂ)) :
    ∃! g : 𝓢(Spacetime n, ℂ), ∀ w, 𝓕 g w = ψ (temporal w) * 𝓕 f w :=
  slabProjection_existsUnique ψ f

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
        C * eLpNorm (𝓕⁻ (ψ : ℝ → ℂ)) 1 * eLpNorm f (ENNReal.ofReal p) :=
  theorem_1_3_bound_proof euclidean_local_smoothing hn hp hlam hc₁ hc

/-- **Theorem 1.3**, convergence, for `1 < p < ∞` and `λ > λ_max(n, p)`: if the temporal frequencies of
`f ∈ L^p` stay in a slab `c₁ ≤ |τ| ≤ c₂`, `0 < c₁ < c₂`, then `T_a^λ f → f` as `a → ∞` at almost every point, for the
family that is continuous in `a`. Such a family exists by Theorem 1.2. -/
theorem theorem_1_3_convergence {n : ℕ} (hn : 2 ≤ n) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp : p < ∞) {lam : ℝ} (hlam : lamMax n p.toReal < lam) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ < c₂)
    (f : Lp ℂ p (volume : Measure (Spacetime n))) (hf : HasSlabSpectrum c₁ c₂ f)
    {U : ℝ → Spacetime n → ℂ} (hU : IsCanonicalFamily p lam f U) :
    ∀ᵐ z, Tendsto (fun a => U a z) atTop (𝓝 (f z)) :=
  theorem_1_3_convergence_proof euclidean_local_smoothing hn p hp1 hp hlam hc₁ hc f hf hU

/-- **Proposition 5.2**, the lower bound for every order `λ > 0`, every finite `p ≥ 1` and every nonempty set `E` of
apertures. -/
theorem proposition_5_2 {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 ≤ p) {lam : ℝ} (hlam : 0 < lam) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ E : Set ℝ, E.Nonempty → E ⊆ Ioi 0 →
      c * entropyGrowth (octaveCount E) ≤ maxNormWeak n p lam E :=
  proposition_5_2_proof hn hp hlam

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
          ∀ lam : ℝ, 0 < lam → ∀ M : ℝ, ∃ᶠ k in atTop, M < |u (a k) lam z| :=
  theorem_1_4_proof (by omega) a ha hlim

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
        ∀ᵐ z, ¬ Tendsto (fun a => v a z) atTop (𝓝 (f z : ℂ)) :=
  no_ae_convergence (by omega)

/-- **Conjecture 1 of Chen, He, Li and Yan**, the part on boundedness, is false: for every finite `p ≥ 1` and every
order `λ > 0` the maximal operator over all apertures is not bounded on `L^p`, not even into weak `L^p`. -/
theorem conjecture_1_boundedness_false {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 ≤ p) {lam : ℝ}
    (hlam : 0 < lam) :
    maxNorm n p lam (Ioi 0) = ⊤ ∧ maxNormWeak n p lam (Ioi 0) = ⊤ := by
  have h := maxNormWeak_Ioi (n := n) (by omega) hp hlam
  exact ⟨top_le_iff.1 (h ▸ maxNormWeak_le_maxNorm (by linarith) lam (Ioi 0)), h⟩

end ConeMultiplier
