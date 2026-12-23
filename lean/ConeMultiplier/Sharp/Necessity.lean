/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Sharp.BallKernel
public import ConeMultiplier.Sharp.DeLeeuw
public import ConeMultiplier.Sharp.Wedge
public import ConeMultiplier.Many.Theorem12

/-!
# The thresholds of Theorems 1.1 and 1.2 are necessary
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal SchwartzMap FourierTransform

variable {n : ℕ}

theorem ballOp_unbounded_lamSt (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) {lam : ℝ}
    (hF : lam = 0 → BallMultiplierTheorem) (hlam0 : 0 ≤ lam) (hlam : lam ≤ lamSt n p) :
    ¬ ∃ C : ℝ≥0, ∀ g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      eLpNorm (ballOp lam g) (ENNReal.ofReal p) ≤ C * eLpNorm g (ENNReal.ofReal p) := by
  rcases hlam0.eq_or_lt with rfl | hpos
  · exact hF rfl n hn p hp hp2
  · refine ballOp_unbounded hn hp hpos ?_
    rw [lamSt] at hlam
    rcases le_max_iff.1 hlam with h | h
    · linarith
    · exact h

/-- **Theorem 1.1, necessity.** Fefferman's theorem is used for `λ = 0` only. -/
theorem theorem_1_1_necessity_proof (hn : 2 ≤ n) (p : ℝ≥0∞) (hp1 : 1 < p) (hp : p < ∞) (hp2 : p ≠ 2)
    {lam : ℝ} (hF : lam = 0 → BallMultiplierTheorem) (hlam0 : 0 ≤ lam) (hlam : lam ≤ lamSt n p.toReal) {a : ℝ}
    (ha : 0 < a) :
    ¬ ∃ C : ℝ≥0, ∀ f : 𝓢(Spacetime n, ℂ), eLpNorm (coneOp lam a f) p ≤ C * eLpNorm f p := by
  rintro ⟨C, hC⟩
  have hpr : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp.ne
  have h1 : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp.ne).2 hp1
  have h2 : p.toReal ≠ 2 := fun h => hp2 (by rw [← hpr, h, ENNReal.ofReal_ofNat])
  refine ballOp_unbounded_lamSt hn h1 h2 hF hlam0 hlam ⟨C, fun g => ?_⟩
  refine ball_bound_of_cone_bound h1.le hlam0 ha one_pos one_lt_two (fun f _ => ?_) g
  rw [hpr]
  exact hC f

/-- **Theorem 1.2**, sharpness of the threshold on an interval of apertures, also on a slab. Fefferman's
theorem is used for `λ = 0` and `p > 2` only. -/
theorem theorem_1_2_sharp_proof (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p) {lam : ℝ}
    (hF : lam = 0 → 2 < p → BallMultiplierTheorem) (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ lamMax n p) {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha : a₀ < a₁) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc : c₁ < c₂) :
    ¬ ∃ C : ℝ≥0, ∀ f : 𝓢(Spacetime n, ℂ), (∀ w, 𝓕 f w ≠ 0 → |temporal w| ∈ Icc c₁ c₂) →
      strongNorm p (maxOp lam (Icc a₀ a₁) f) ≤ C * eLpNorm f (ENNReal.ofReal p) := by
  have hp0 : 0 < p := by linarith
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rcases lt_trichotomy p 2 with h | rfl | h
  · rw [lamMax, ite_eq_right (not_le.2 h)] at hlam
    exact interval_unbounded_le_two (by omega) hp hlam0 hlam ha₀ ha hc₁ hc
  · rw [lamMax, ite_eq_left le_rfl, max_eq_left (by linarith)] at hlam
    exact interval_unbounded_le_two (by omega) hp hlam0 (by norm_num; exact hlam) ha₀ ha hc₁ hc
  · rintro ⟨C, hC⟩
    have h1 : (1 : ℝ) / p < 1 / 2 := one_div_lt_one_div_of_lt two_pos h
    have hSt : lamMax n p = lamSt n p := by
      rw [lamMax, ite_eq_left h.le, lamSt, abs_of_nonpos (by linarith)]
      congr 1
      ring
    refine ballOp_unbounded_lamSt hn hp h.ne' (fun h0 => hF h0 h) hlam0 (hSt ▸ hlam) ⟨C, fun g => ?_⟩
    refine ball_bound_of_cone_bound hp.le hlam0 ha₀ hc₁ hc (fun f hf => ?_) g
    refine le_trans ?_ (hC f hf)
    rw [eLpNorm_eq_lpNorm_enorm hp0 (continuous_coneOp_any lam a₀ f).aestronglyMeasurable]
    exact lpNorm_mono hp0.le fun z => le_iSup₂ (f := fun a (_ : a ∈ Icc a₀ a₁) => ‖coneOp lam a f z‖ₑ) a₀
      ⟨le_rfl, ha.le⟩

end ConeMultiplier
