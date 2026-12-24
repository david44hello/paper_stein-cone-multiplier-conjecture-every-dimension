/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Upper.Octave
public import ConeMultiplier.Upper.Theorem11Dual
public import ConeMultiplier.Upper.Theorem11Extend

/-!
# Theorem 1.1, sufficiency
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.LocalSmoothing
open scoped ENNReal NNReal SchwartzMap FourierTransform

/-- For `q ≥ 2` the threshold of the maximal operators is Stein's threshold. -/
private theorem lamMax_eq_lamSt (n : ℕ) {q : ℝ} (hq : 2 ≤ q) : lamMax n q = lamSt n q := by
  have h1 : 1 / q ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hq
  rw [lamMax, lamSt, ite_eq_left hq, abs_of_nonpos (by linarith)]
  congr 1
  ring

/-- Stein's threshold is the same for the dual exponent. -/
private theorem lamSt_dual (n : ℕ) {q : ℝ} (hq : 1 < q) : lamSt n (q / (q - 1)) = lamSt n q := by
  have h1 : 1 / (q / (q - 1)) - 1 / 2 = -(1 / q - 1 / 2) := by
    have h2 : q - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [lamSt, lamSt, h1, abs_neg]

/-- The bound for `q > 2`, from the octave with one aperture. -/
private theorem coneOp_bound_gt_two (hls : EuclideanLocalSmoothing) {n : ℕ} (hn : 2 ≤ n) {q : ℝ}
    (hq : 2 < q) {lam : ℝ} (hlam : lamSt n q < lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : 𝓢(Spacetime n, ℂ), eLpNorm (coneOp lam 1 f) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal q) volume := by
  have h0 : 0 ≤ lam := (le_max_left _ _).trans hlam.le
  rw [← lamMax_eq_lamSt n hq.le] at hlam
  obtain ⟨C, hC, h⟩ := octave_bound hls hn hq hlam
  refine ⟨C, hC, fun f => le_trans (le_of_eq ?_) (h {1} (by simp) f)⟩
  have hq0 : 0 < q := by linarith
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top
    (continuous_coneOp h0 1 f).aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le, lpNorm]
  simp

/-- The bound for the aperture `1` and all finite exponents above `1`. -/
private theorem coneOp_bound_one (hls : EuclideanLocalSmoothing) {n : ℕ} (hn : 2 ≤ n) {q : ℝ}
    (hq : 1 < q) {lam : ℝ} (hlam : lamSt n q < lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : 𝓢(Spacetime n, ℂ), eLpNorm (coneOp lam 1 f) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal q) volume := by
  have h0 : 0 ≤ lam := (le_max_left _ _).trans hlam.le
  rcases lt_trichotomy q 2 with h2 | rfl | h2
  · have h3 : 2 < q / (q - 1) := by
      rw [lt_div_iff₀ (by linarith)]
      linarith
    obtain ⟨C, hC, h⟩ := coneOp_bound_gt_two hls hn h3 (lam := lam) (by rwa [lamSt_dual n hq])
    exact ⟨C, hC, coneOp_dual_bound h0 1 hq h⟩
  · refine ⟨1, zero_le_one, fun f => ?_⟩
    have h3 : ENNReal.ofReal 2 = 2 := by simp
    rw [h3, ENNReal.ofReal_one, one_mul]
    exact eLpNorm_coneOp_two_le h0 1 f
  · exact coneOp_bound_gt_two hls hn h2 hlam

/-- **Theorem 1.1, sufficiency**, from local smoothing. All apertures have the same norm. -/
theorem theorem_1_1_sufficiency_proof (hls : EuclideanLocalSmoothing) {n : ℕ} (hn : 2 ≤ n)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p < ∞) {lam : ℝ}
    (hlam : lamSt n p.toReal < lam) :
    ∃ C : ℝ, ∀ a : ℝ, 0 < a → ∃ T : Lp ℂ p (volume : Measure (Spacetime n)) →L[ℂ]
      Lp ℂ p (volume : Measure (Spacetime n)), IsConeExtension p lam a T ∧ ‖T‖ = C := by
  have h0 : 0 ≤ lam := (le_max_left _ _).trans hlam.le
  have hq : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp.ne).2 hp1
  obtain ⟨K, -, hK⟩ := coneOp_bound_one hls hn hq hlam
  rw [ENNReal.ofReal_toReal hp.ne] at hK
  obtain ⟨S, hS⟩ := exists_coneExtension hp.ne h0 hK
  have hS1 := coneOp_bound_of_extension hS
  refine ⟨‖S‖, fun a ha => ?_⟩
  have h1 := coneOp_bound_scale h0 p one_pos ha hS1
  obtain ⟨T, hT⟩ := exists_coneExtension hp.ne h0 h1
  have hT1 := coneOp_bound_scale h0 p ha one_pos (coneOp_bound_of_extension hT)
  exact ⟨T, hT, le_antisymm (opNorm_coneExtension_le hp.ne (norm_nonneg _) h1 hT)
    (opNorm_coneExtension_le hp.ne (norm_nonneg _) hT1 hS)⟩

end ConeMultiplier
