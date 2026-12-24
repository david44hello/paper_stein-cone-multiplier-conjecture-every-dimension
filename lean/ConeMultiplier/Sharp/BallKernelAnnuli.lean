/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Sharp.Defs

/-!
# A function of size `‖x‖ ^ (-n/p)` on periodic annuli is not in `L^p`
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

variable {n : ℕ}

/-- The volume of an annulus is at least its width times the outer radius to the power `n - 1`. -/
theorem volume_annulus_ge (hn : 1 ≤ n) {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    ENNReal.ofReal ((a - b) * a ^ (n - 1)) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≤
      volume {x : EuclideanSpace ℝ (Fin n) | b ≤ ‖x‖ ∧ ‖x‖ ≤ a} := by
  have ha : 0 ≤ a := hb.trans hba
  have hsub : closedBall (0 : EuclideanSpace ℝ (Fin n)) a \ closedBall 0 b ⊆
      {x : EuclideanSpace ℝ (Fin n) | b ≤ ‖x‖ ∧ ‖x‖ ≤ a} := by
    rintro x ⟨hx1, hx2⟩
    rw [mem_closedBall_zero_iff] at hx1 hx2
    exact ⟨(not_le.1 hx2).le, hx1⟩
  have hpow : (a - b) * a ^ (n - 1) ≤ a ^ n - b ^ n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 : b ^ m ≤ a ^ m := pow_le_pow_left₀ hb hba m
    have h2 : b * b ^ m ≤ b * a ^ m := mul_le_mul_of_nonneg_left h1 hb
    rw [Nat.add_sub_cancel, pow_succ, pow_succ]
    nlinarith
  refine le_trans ?_ ((le_measure_sdiff (μ := volume)
    (s₁ := closedBall (0 : EuclideanSpace ℝ (Fin n)) a) (s₂ := closedBall 0 b)).trans
    (measure_mono hsub))
  rw [Measure.addHaar_closedBall volume _ ha, Measure.addHaar_closedBall volume _ hb,
    finrank_euclideanSpace_fin, ← ENNReal.sub_mul (fun _ _ => measure_ball_lt_top.ne),
    ← ENNReal.ofReal_sub _ (pow_nonneg hb n)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hpow) le_rfl

/-- The annulus in the coordinate `2πx`. -/
theorem volume_scaled_annulus_ge (hn : 1 ≤ n) {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    ENNReal.ofReal ((a - b) * a ^ (n - 1) / (2 * Real.pi) ^ n) *
        volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≤
      volume {x : EuclideanSpace ℝ (Fin n) | b ≤ 2 * Real.pi * ‖x‖ ∧ 2 * Real.pi * ‖x‖ ≤ a} := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have h := volume_annulus_ge hn (div_nonneg hb hpi.le)
    (div_le_div_of_nonneg_right hba hpi.le)
  have e1 : (a / (2 * Real.pi) - b / (2 * Real.pi)) * (a / (2 * Real.pi)) ^ (n - 1) =
      (a - b) * a ^ (n - 1) / (2 * Real.pi) ^ n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, div_pow, ← sub_div, div_mul_div_comm, pow_succ (2 * Real.pi) m,
      mul_comm (2 * Real.pi)]
  rw [e1] at h
  refine h.trans (measure_mono ?_)
  rintro x ⟨hx1, hx2⟩
  rw [div_le_iff₀ hpi] at hx1
  rw [le_div_iff₀ hpi] at hx2
  exact ⟨by linarith, by linarith⟩

/-- The annulus in the coordinate `2πx` is measurable. -/
theorem measurableSet_scaled_annulus (a b : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin n) |
      b ≤ 2 * Real.pi * ‖x‖ ∧ 2 * Real.pi * ‖x‖ ≤ a} := by
  have h : Measurable fun x : EuclideanSpace ℝ (Fin n) => 2 * Real.pi * ‖x‖ :=
    measurable_norm.const_mul _
  exact h (measurableSet_Icc (a := b) (b := a))

/-- On one annulus the integral of the `p`-th power is at least a constant over the radius. -/
theorem lintegral_scaled_annulus_ge (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p) {eps : ℝ} (heps : 0 < eps)
    {G : EuclideanSpace ℝ (Fin n) → ℂ} {a b : ℝ} (hb : 0 < b) (hba : b ≤ a)
    (hG : ∀ x : EuclideanSpace ℝ (Fin n), b ≤ 2 * Real.pi * ‖x‖ → 2 * Real.pi * ‖x‖ ≤ a →
      eps / (2 * Real.pi * ‖x‖) ^ ((n : ℝ) / p) ≤ ‖G x‖) :
    ENNReal.ofReal (eps ^ p * (a - b) / (2 * Real.pi) ^ n / a) *
        volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≤
      ∫⁻ x in {x : EuclideanSpace ℝ (Fin n) |
        b ≤ 2 * Real.pi * ‖x‖ ∧ 2 * Real.pi * ‖x‖ ≤ a}, ‖G x‖ₑ ^ p := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have ha : 0 < a := hb.trans_le hba
  have hpt : ∀ x ∈ {x : EuclideanSpace ℝ (Fin n) |
      b ≤ 2 * Real.pi * ‖x‖ ∧ 2 * Real.pi * ‖x‖ ≤ a},
      ENNReal.ofReal (eps ^ p / a ^ n) ≤ ‖G x‖ₑ ^ p := by
    rintro x ⟨hx1, hx2⟩
    have hx0 : 0 < 2 * Real.pi * ‖x‖ := hb.trans_le hx1
    have h1 : eps / a ^ ((n : ℝ) / p) ≤ ‖G x‖ :=
      (div_le_div_of_nonneg_left heps.le (Real.rpow_pos_of_pos hx0 _)
        (Real.rpow_le_rpow hx0.le hx2 (by positivity))).trans (hG x hx1 hx2)
    have h2 : (eps / a ^ ((n : ℝ) / p)) ^ p = eps ^ p / a ^ n := by
      rw [Real.div_rpow heps.le (Real.rpow_nonneg ha.le _), ← Real.rpow_mul ha.le,
        div_mul_cancel₀ _ hp.ne', Real.rpow_natCast]
    rw [← h2, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) h1 hp.le)
  calc ENNReal.ofReal (eps ^ p * (a - b) / (2 * Real.pi) ^ n / a) *
        volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
      = ENNReal.ofReal (eps ^ p / a ^ n) *
          (ENNReal.ofReal ((a - b) * a ^ (n - 1) / (2 * Real.pi) ^ n) *
            volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        field_simp
        ring
    _ ≤ ENNReal.ofReal (eps ^ p / a ^ n) * volume {x : EuclideanSpace ℝ (Fin n) |
          b ≤ 2 * Real.pi * ‖x‖ ∧ 2 * Real.pi * ‖x‖ ≤ a} :=
        mul_le_mul' le_rfl (volume_scaled_annulus_ge hn hb.le hba)
    _ = ∫⁻ _ in {x : EuclideanSpace ℝ (Fin n) |
          b ≤ 2 * Real.pi * ‖x‖ ∧ 2 * Real.pi * ‖x‖ ≤ a}, ENNReal.ofReal (eps ^ p / a ^ n) :=
        (setLIntegral_const _ _).symm
    _ ≤ _ := setLIntegral_mono' (measurableSet_scaled_annulus a b) hpt

/-- A shifted harmonic series with positive terms has the sum `∞`. -/
theorem tsum_ofReal_harmonic_eq_top {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    ∑' j : ℕ, ENNReal.ofReal (c / (s + 2 * Real.pi * j)) = ⊤ := by
  by_contra h
  have hpi : 0 < 2 * Real.pi := by positivity
  have h1 := (ENNReal.summable_toReal h).mul_left (2 * Real.pi / c)
  refine lt_irrefl (1 : ℝ) ((Real.summable_one_div_nat_add_rpow (s / (2 * Real.pi)) 1).1
    (h1.congr fun j => ?_))
  have h2 : 0 < s + 2 * Real.pi * j := by positivity
  have h3 : 0 < (j : ℝ) + s / (2 * Real.pi) := by positivity
  rw [ENNReal.toReal_ofReal (by positivity), Real.rpow_one, abs_of_pos h3]
  field_simp
  ring

/-- A lower bound of the critical size `(2π‖x‖) ^ (-n/p)` on annuli of a fixed width in every
period excludes the function from `L^p`. -/
theorem not_memLp_of_annular_lower (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p) {eps δ s : ℝ}
    (heps : 0 < eps) (hδ : 0 < δ) (hδpi : δ ≤ Real.pi / 3) (hs : δ < s)
    {G : EuclideanSpace ℝ (Fin n) → ℂ}
    (hG : ∀ (j : ℕ) (x : EuclideanSpace ℝ (Fin n)),
      |2 * Real.pi * ‖x‖ - (s + 2 * Real.pi * j)| ≤ δ →
        eps / (2 * Real.pi * ‖x‖) ^ ((n : ℝ) / p) ≤ ‖G x‖) :
    ¬ MemLp G (ENNReal.ofReal p) volume := by
  intro hmem
  have hpi : 0 < 2 * Real.pi := by positivity
  have hfin := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
    (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top hmem
  rw [ENNReal.toReal_ofReal hp.le] at hfin
  let S : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun j =>
    {x | s + 2 * Real.pi * j - δ ≤ 2 * Real.pi * ‖x‖ ∧
      2 * Real.pi * ‖x‖ ≤ s + 2 * Real.pi * j + δ}
  have hSm : ∀ j, MeasurableSet (S j) := fun j => measurableSet_scaled_annulus _ _
  have hlt : ∀ i j : ℕ, i < j → Disjoint (S i) (S j) := by
    intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro x ⟨-, hx1⟩ ⟨hx2, -⟩
    have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    have h2 := mul_le_mul_of_nonneg_left h1 hpi.le
    nlinarith [Real.pi_pos]
  have hSd : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt i j h
    · exact (hlt j i h).symm
  have hterm : ∀ j : ℕ,
      ENNReal.ofReal (eps ^ p * (2 * δ) / (2 * Real.pi) ^ n / (s + δ + 2 * Real.pi * j)) *
        volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≤ ∫⁻ x in S j, ‖G x‖ₑ ^ p := by
    intro j
    have hj : 0 ≤ 2 * Real.pi * (j : ℝ) := by positivity
    have h := lintegral_scaled_annulus_ge hn hp heps (G := G)
      (a := s + 2 * Real.pi * j + δ) (b := s + 2 * Real.pi * j - δ) (by linarith) (by linarith)
      (fun x h1 h2 => hG j x (abs_le.2 ⟨by linarith, by linarith⟩))
    have e1 : s + 2 * Real.pi * j + δ - (s + 2 * Real.pi * j - δ) = 2 * δ := by ring
    have e2 : s + 2 * Real.pi * j + δ = s + δ + 2 * Real.pi * j := by ring
    rw [e1] at h
    rw [← e2]
    exact h
  have htop : ∑' j, ∫⁻ x in S j, ‖G x‖ₑ ^ p = ⊤ := by
    refine top_le_iff.1 (le_trans (le_of_eq ?_) (ENNReal.tsum_le_tsum hterm))
    rw [ENNReal.tsum_mul_right, tsum_ofReal_harmonic_eq_top (by positivity) (by linarith),
      ENNReal.top_mul (measure_ball_pos volume _ one_pos).ne']
  rw [← lintegral_iUnion hSm hSd] at htop
  exact (((setLIntegral_le_lintegral _ _).trans_lt hfin).ne) htop

end ConeMultiplier
