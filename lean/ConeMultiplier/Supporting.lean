/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.MainTheorems

/-!
# Further statements of the paper

Theorem 6.1, the remark on Proposition 5.2 after Theorem 1.2, and Propositions A.1 and A.2, the first one also for
inputs in a slab. They are not among the compared statements.
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal SchwartzMap FourierTransform

/-- **Theorem 6.1**: Theorem 1.4 with a function `f` that is dominated by a Schwartz function `η` whose Fourier
transform has compact support. One function `η` serves for all sequences of apertures. -/
theorem theorem_6_1 {n : ℕ} (hn : 2 ≤ n) :
    ∃ η : 𝓢(Spacetime n, ℂ), HasCompactSupport (𝓕 η : 𝓢(Spacetime n, ℂ)) ∧ ∀ a : ℕ → ℝ, (∀ k, 0 < a k) →
      (Tendsto a atTop atTop ∨ Tendsto a atTop (𝓝 0)) →
      ∃ f : Spacetime n → ℝ, Continuous f ∧ (∀ z, |f z| ≤ ‖η z‖) ∧ ∃ u : ℝ → ℝ → Spacetime n → ℝ,
        (∀ b lam, 0 < b → 0 < lam → Continuous (u b lam) ∧
          IsConeImage lam b (fun z => (f z : ℂ)) fun z => (u b lam z : ℂ)) ∧
        ∀ᵐ z,
          (∀ lam₀ lam₁ : ℝ, 0 < lam₀ → lam₀ ≤ lam₁ → ∃ k : ℕ → ℕ, StrictMono k ∧
            Tendsto (fun j => ⨅ lam : Icc lam₀ lam₁, |u (a (k j)) lam z|) atTop atTop) ∧
          ∀ lam : ℝ, 0 < lam → ∀ M : ℝ, ∃ᶠ k in atTop, M < |u (a k) lam z| :=
  universal_divergence (by omega)

/-- **Proposition 5.2, tested on one cube**, as said after Theorem 1.2: the lower bound needs only the values of
the maximal function on the cube `[0, 1]^{n+1}` and only inputs that are dominated by one fixed Schwartz
function `η`, which does not depend on `p`, `λ` or `E`. -/
theorem proposition_5_2_local {n : ℕ} (hn : 2 ≤ n) :
    ∃ η : 𝓢(Spacetime n, ℂ), HasCompactSupport (𝓕 η : 𝓢(Spacetime n, ℂ)) ∧ ∀ p lam : ℝ, 1 ≤ p → 0 < lam →
      ∃ c : ℝ≥0, 0 < c ∧ ∀ (E : Set ℝ) (K : ℝ≥0∞), E.Nonempty → E ⊆ Ioi 0 →
        (∀ f : 𝓢(Spacetime n, ℂ), (∀ z, ‖f z‖ ≤ ‖η z‖) →
          weakNorm p ({z : Spacetime n | ∀ i, z i ∈ Icc (0 : ℝ) 1}.indicator (maxOp lam E f)) ≤
            K * eLpNorm f (ENNReal.ofReal p)) →
        c * entropyGrowth (octaveCount E) ≤ K :=
  weak_lower_bound_local (by omega)

/-- **Proposition A.1**: for `p ≠ 2` a bound on `L^p` for one aperture forces `λ > λ_St(n, p)`. -/
theorem proposition_A_1 {n : ℕ} (hn : 2 ≤ n) (p : ℝ≥0∞) (hp1 : 1 < p) (hp : p < ∞) (hp2 : p ≠ 2) {lam : ℝ}
    (hlam0 : 0 ≤ lam) {a : ℝ} (ha : 0 < a)
    (hC : ∃ C : ℝ≥0, ∀ f : 𝓢(Spacetime n, ℂ), eLpNorm (coneOp lam a f) p ≤ C * eLpNorm f p) :
    lamSt n p.toReal < lam :=
  lt_of_not_ge fun h => theorem_1_1_necessity hn p hp1 hp hp2 hlam0 h ha hC

/-- The proof of **Proposition A.1** needs only inputs with temporal frequencies in a slab: a bound for one
aperture and these inputs forces `λ > λ_St(n, p)`, too. -/
theorem proposition_A_1_slab {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) {lam : ℝ} (hlam0 : 0 ≤ lam)
    {a : ℝ} (ha : 0 < a) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ < c₂)
    (hC : ∃ C : ℝ≥0, ∀ f : 𝓢(Spacetime n, ℂ), (∀ w, 𝓕 f w ≠ 0 → |temporal w| ∈ Icc c₁ c₂) →
      eLpNorm (coneOp lam a f) (ENNReal.ofReal p) ≤ C * eLpNorm f (ENNReal.ofReal p)) :
    lamSt n p < lam := by
  obtain ⟨C, hC⟩ := hC
  exact lt_of_not_ge fun h => ballOp_unbounded_lamSt hn hp hp2 (fun _ => ballMultiplierTheorem) hlam0 h
    ⟨C, fun g => ball_bound_of_cone_bound hp.le hlam0 ha hc₁ hc hC g⟩

/-- **Proposition A.2**, the strong bound: for `1 < p ≤ 2` a bound on `L^p` for the maximal operator over an
interval `[a₀, a₁]` of apertures, `0 < a₀ < a₁`, for inputs with temporal frequencies in a slab, forces
`λ > (n+1)(1/p - 1/2)`. For `p = 2` and `λ = 0` there is no such bound. -/
theorem proposition_A_2 {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p) {lam : ℝ} (hlam0 : 0 ≤ lam)
    {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha : a₀ < a₁) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ < c₂)
    (hC : ∃ C : ℝ≥0, ∀ f : 𝓢(Spacetime n, ℂ), (∀ w, 𝓕 f w ≠ 0 → |temporal w| ∈ Icc c₁ c₂) →
      strongNorm p (maxOp lam (Icc a₀ a₁) f) ≤ C * eLpNorm f (ENNReal.ofReal p)) :
    ((n : ℝ) + 1) * (1 / p - 1 / 2) < lam :=
  lt_of_not_ge fun h => interval_unbounded_le_two (by omega) hp hlam0 h ha₀ ha hc₁ hc hC

/-- **Proposition A.2**, the weak bound: for `1 < p < 2` a bound into weak `L^p` for an interval `[a₀, a₁]`,
`0 < a₀ < a₁`, forces `λ ≥ (n+1)(1/p - 1/2)`. -/
theorem proposition_A_2_weak {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p) {lam : ℝ} (hlam0 : 0 ≤ lam)
    {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha : a₀ < a₁) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ < c₂)
    (hC : ∃ C : ℝ≥0, ∀ f : 𝓢(Spacetime n, ℂ), (∀ w, 𝓕 f w ≠ 0 → |temporal w| ∈ Icc c₁ c₂) →
      weakNorm p (maxOp lam (Icc a₀ a₁) f) ≤ C * eLpNorm f (ENNReal.ofReal p)) :
    ((n : ℝ) + 1) * (1 / p - 1 / 2) ≤ lam :=
  le_of_not_gt fun h => interval_weak_unbounded (by omega) hp hlam0 h ha₀ ha hc₁ hc hC

end ConeMultiplier
