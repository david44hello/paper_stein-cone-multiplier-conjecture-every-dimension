/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Many.Theorem12

/-!
# Theorem 1.2: the maximal operator is bounded if and only if the apertures meet finitely many octaves
-/

@[expose] public section

namespace ConeMultiplier

open Set
open OAI.Analysis.Fourier.LocalSmoothing
open scoped ENNReal NNReal

theorem entropyGrowth_lt_top_iff {D : ℕ∞} : entropyGrowth D < ⊤ ↔ D < ⊤ := by
  rw [entropyGrowth]
  split_ifs with h
  · simp [h]
  · simp [lt_top_iff_ne_top, h]

/-- **Theorem 1.2**, the qualitative form: the strong bound, the weak bound and `D(E) < ∞` are
equivalent. -/
theorem theorem_1_2_bounded_iff_proof (hls : EuclideanLocalSmoothing) {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (hp : 1 < p) {lam : ℝ} (hlam : lamMax n p < lam) {E : Set ℝ} (hne : E.Nonempty) (hE : E ⊆ Ioi 0) :
    (maxNorm n p lam E < ⊤ ↔ octaveCount E < ⊤) ∧ (maxNormWeak n p lam E < ⊤ ↔ octaveCount E < ⊤) := by
  obtain ⟨c, C, hc, h⟩ := theorem_1_2_law_proof hls hn hp hlam
  obtain ⟨h1, h2, h3⟩ := h E hne hE
  have h4 : maxNormWeak n p lam E < ⊤ → octaveCount E < ⊤ := fun h5 => by
    by_contra h6
    rw [not_lt_top_iff] at h6
    rw [h6, entropyGrowth, ite_eq_left rfl, ENNReal.mul_top (ENNReal.coe_ne_zero.2 hc.ne')] at h1
    exact (h1.trans_lt h5).false
  have h5 : octaveCount E < ⊤ → maxNorm n p lam E < ⊤ := fun h6 =>
    h3.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (entropyGrowth_lt_top_iff.2 h6))
  exact ⟨⟨fun h6 => h4 (h2.trans_lt h6), h5⟩, h4, fun h6 => h2.trans_lt (h5 h6)⟩

end ConeMultiplier
