/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Defs

/-!
# The symbol of the cone multiplier as a function of the ratio `|ξ| / |τ|`
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal SchwartzMap FourierTransform RealInnerProductSpace

/-- The profile `(1 - s²)_+^λ`, `s ≥ 0`. -/
noncomputable def profile (lam s : ℝ) : ℝ := if s < 1 then (1 - s ^ 2) ^ lam else 0

theorem coneSymbol_eq_profile {n : ℕ} {lam a : ℝ} (ha : 0 < a) {w : Spacetime n}
    (hw : temporal w ≠ 0) : coneSymbol lam a w = profile lam (spatialNorm w / |temporal w| / a) := by
  have h0 : 0 < |temporal w| := abs_pos.2 hw
  have h1 : spatialNorm w / |temporal w| / a < 1 ↔ spatialNorm w < a * |temporal w| := by
    rw [div_div, div_lt_one (by positivity), mul_comm]
  unfold coneSymbol profile
  simp only [h1]
  congr 3
  rw [div_div, div_pow, mul_comm |temporal w| a, mul_pow a |temporal w|, sq_abs, ← mul_pow]

theorem measurable_coneSymbol {n : ℕ} (lam a : ℝ) :
    Measurable (coneSymbol lam a : Spacetime n → ℝ) := by
  have h1 : Continuous (spatialNorm : Spacetime n → ℝ) := by unfold spatialNorm; fun_prop
  have h2 : Continuous (temporal : Spacetime n → ℝ) := by unfold temporal; fun_prop
  unfold coneSymbol
  refine Measurable.ite (measurableSet_lt h1.measurable (h2.abs.measurable.const_mul a)) ?_
    measurable_const
  exact ((measurable_const.sub ((h1.measurable.pow_const 2).div
    ((h2.measurable.const_mul a).pow_const 2)))).pow_const lam

private theorem base_mem {n : ℕ} {a : ℝ} {w : Spacetime n}
    (h : spatialNorm w < a * |temporal w|) :
    0 ≤ 1 - spatialNorm w ^ 2 / (a * temporal w) ^ 2 ∧
      1 - spatialNorm w ^ 2 / (a * temporal w) ^ 2 ≤ 1 := by
  have h0 : 0 ≤ spatialNorm w := Real.sqrt_nonneg _
  have h1 : spatialNorm w ^ 2 ≤ (a * temporal w) ^ 2 := by
    have h2 : (a * |temporal w|) ^ 2 = (a * temporal w) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
    rw [← h2]
    exact pow_le_pow_left₀ h0 h.le 2
  have h3 := div_le_one_of_le₀ h1 (sq_nonneg _)
  have h4 : 0 ≤ spatialNorm w ^ 2 / (a * temporal w) ^ 2 := by positivity
  exact ⟨by linarith, by linarith⟩

theorem coneSymbol_nonneg {n : ℕ} (lam a : ℝ) (w : Spacetime n) : 0 ≤ coneSymbol lam a w := by
  unfold coneSymbol
  split_ifs with h
  · exact Real.rpow_nonneg (base_mem h).1 _
  · exact le_rfl

theorem coneSymbol_le_one {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (a : ℝ) (w : Spacetime n) :
    coneSymbol lam a w ≤ 1 := by
  unfold coneSymbol
  split_ifs with h
  · exact Real.rpow_le_one (base_mem h).1 (base_mem h).2 hlam
  · exact zero_le_one

theorem coneSymbol_neg {n : ℕ} (lam a : ℝ) (w : Spacetime n) :
    coneSymbol lam a (-w) = coneSymbol lam a w := by
  have h1 : spatialNorm (-w) = spatialNorm w := by simp [spatialNorm]
  have h2 : temporal (-w) = -temporal w := by simp [temporal]
  simp only [coneSymbol, h1, h2, abs_neg, mul_neg, neg_sq]

/-- `0 ≤ 1 - (1 - s²)^λ ≤ max(1, Λ) s²` for `0 ≤ λ ≤ Λ` and `0 ≤ s < 1`. -/
theorem one_sub_profile {lam Lam s : ℝ} (hlam : 0 ≤ lam) (hLam : lam ≤ Lam) (hs : 0 ≤ s)
    (hs1 : s < 1) : 0 ≤ 1 - profile lam s ∧ 1 - profile lam s ≤ max 1 Lam * s ^ 2 := by
  have hb0 : 0 < 1 - s ^ 2 := by nlinarith
  have hb1 : 1 - s ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
  rw [profile, ite_eq_left hs1]
  refine ⟨by linarith [Real.rpow_le_one hb0.le hb1 hlam], ?_⟩
  have h1 : (1 - s ^ 2) ^ max 1 Lam ≤ (1 - s ^ 2) ^ lam :=
    Real.rpow_le_rpow_of_exponent_ge hb0 hb1 (hLam.trans (le_max_right _ _))
  have h2 := one_add_mul_self_le_rpow_one_add (s := -s ^ 2) (by nlinarith) (le_max_left 1 Lam)
  rw [← sub_eq_add_neg] at h2
  linarith

/-- The profile is close to its value at the ray of a packet, uniformly for `λ ∈ [λ₀, λ₁]`. -/
theorem exists_profile_near {N : ℕ} {a : Fin N → ℝ} (ha : ∀ j, 0 < a j)
    (hsep : ∀ i j, i < j → 8 * a i ≤ a j) {lam₀ lam₁ : ℝ} (_h₀ : 0 < lam₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i j, ∀ lam ∈ Icc lam₀ lam₁, ∀ r : ℝ, |r - a i / 2| ≤ δ →
      (a i / 3 < r ∧ r < 2 * a i / 3) ∧
        |profile lam (r / a j) - profile lam (a i / 2 / a j)| ≤ ε := by
  have hpair : ∀ q : Fin N × Fin N, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ lam ∈ Icc lam₀ lam₁, ∀ r : ℝ,
      |r - a q.1 / 2| ≤ δ → (a q.1 / 3 < r ∧ r < 2 * a q.1 / 3) ∧
        |profile lam (r / a q.2) - profile lam (a q.1 / 2 / a q.2)| ≤ ε := by
    rintro ⟨i, j⟩
    have hai := ha i
    have haj := ha j
    have hsmall : ∀ {x : ℝ}, 0 < x → ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < x := fun hx =>
      nhdsWithin_le_nhds (eventually_lt_nhds hx)
    have hrange : ∀ {δ r : ℝ}, δ < a i / 12 → |r - a i / 2| ≤ δ →
        a i / 3 < r ∧ r < 2 * a i / 3 := fun h1 h2 => by
      have h3 := abs_le.1 h2
      constructor <;> linarith
    rcases lt_or_ge j i with hij | hij
    · filter_upwards [hsmall (show 0 < a i / 12 by linarith)] with δ hδ lam _ r hr
      have h1 := hrange hδ hr
      have h2 := hsep j i hij
      refine ⟨h1, ?_⟩
      have h3 : ¬ r / a j < 1 := by
        rw [not_lt, one_le_div haj]
        linarith
      have h4 : ¬ a i / 2 / a j < 1 := by
        rw [not_lt, one_le_div haj]
        linarith
      simp only [profile, h3, h4, ite_false, sub_self, abs_zero]
      exact hε.le
    · have haij : a i ≤ a j := by
        rcases hij.eq_or_lt with h | h
        · rw [h]
        · linarith [hsep i j h]
      have hK : IsCompact (Icc lam₀ lam₁ ×ˢ Icc (0 : ℝ) (2 / 3)) := isCompact_Icc.prod isCompact_Icc
      have hc : ContinuousOn (fun q : ℝ × ℝ => (1 - q.2 ^ 2) ^ q.1)
          (Icc lam₀ lam₁ ×ˢ Icc (0 : ℝ) (2 / 3)) := by
        refine ContinuousOn.rpow (by fun_prop) (by fun_prop) fun q hq => Or.inl ?_
        have h1 := hq.2.1
        have h2 := hq.2.2
        nlinarith
      obtain ⟨δ', hδ', hu⟩ := Metric.uniformContinuousOn_iff.1
        (hK.uniformContinuousOn_of_continuous hc) ε hε
      filter_upwards [hsmall (show 0 < a i / 12 by linarith),
        hsmall (show 0 < δ' * a j by positivity)] with δ hδ hδ2 lam hlam r hr
      have h1 := hrange hδ hr
      refine ⟨h1, ?_⟩
      have hr1 : r / a j ∈ Icc (0 : ℝ) (2 / 3) := by
        refine ⟨div_nonneg (by linarith) haj.le, ?_⟩
        rw [div_le_iff₀ haj]
        linarith
      have hr2 : a i / 2 / a j ∈ Icc (0 : ℝ) (2 / 3) := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_iff₀ haj]
        linarith
      have h2 := hu (lam, r / a j) ⟨hlam, hr1⟩ (lam, a i / 2 / a j) ⟨hlam, hr2⟩ (by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, ← sub_div, abs_div,
          abs_of_pos haj, div_lt_iff₀ haj]
        exact hr.trans_lt hδ2)
      rw [Real.dist_eq] at h2
      rw [profile, profile, ite_eq_left (hr1.2.trans_lt (by norm_num)),
        ite_eq_left (hr2.2.trans_lt (by norm_num))]
      exact h2.le
  obtain ⟨δ, h1, h2⟩ := ((eventually_all.2 hpair).and self_mem_nhdsWithin).exists
  exact ⟨δ, h2, fun i j => h1 (i, j)⟩

/-- The sum of the deficits of the earlier packets. -/
theorem sum_one_sub_profile {N : ℕ} {a : Fin N → ℝ} (ha : ∀ j, 0 < a j)
    (hsep : ∀ i j, i < j → 8 * a i ≤ a j) {lam Lam : ℝ} (hlam : 0 ≤ lam) (hLam : lam ≤ Lam)
    (j : Fin N) :
    (∀ i, j < i → profile lam (a i / 2 / a j) = 0) ∧
      ∑ i ∈ Finset.Iic j, |1 - profile lam (a i / 2 / a j)| ≤ max 1 Lam := by
  have haj := ha j
  refine ⟨fun i hi => ?_, ?_⟩
  · have h1 := hsep j i hi
    rw [profile, ite_eq_right]
    rw [not_lt, one_le_div haj]
    linarith
  -- the sum of the squared ratios, by induction on `j`
  have hsq : ∀ (M : ℕ) (hM : M < N), ∑ i ∈ Finset.Iic (⟨M, hM⟩ : Fin N), a i ^ 2 ≤
      2 * a ⟨M, hM⟩ ^ 2 := by
    intro M
    induction M with
    | zero =>
      intro hM
      have h1 : Finset.Iic (⟨0, hM⟩ : Fin N) = {⟨0, hM⟩} := by
        ext i
        simp [Fin.le_def, Fin.ext_iff]
      rw [h1, Finset.sum_singleton]
      nlinarith [sq_nonneg (a ⟨0, hM⟩)]
    | succ M ih =>
      intro hM
      have h1 : Finset.Iic (⟨M + 1, hM⟩ : Fin N) =
          insert ⟨M + 1, hM⟩ (Finset.Iic (⟨M, by omega⟩ : Fin N)) := by
        ext i
        simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff]
        omega
      rw [h1, Finset.sum_insert (by simp [Fin.le_def])]
      have h2 := ih (by omega)
      have h3 := hsep ⟨M, by omega⟩ ⟨M + 1, hM⟩ (by simp [Fin.lt_def])
      have h4 := ha ⟨M, by omega⟩
      nlinarith
  have hterm : ∀ i ∈ Finset.Iic j, |1 - profile lam (a i / 2 / a j)| ≤
      max 1 Lam * (a i ^ 2 / (4 * a j ^ 2)) := by
    intro i hi
    have hai := ha i
    have haij : a i ≤ a j := by
      rcases (Finset.mem_Iic.1 hi).eq_or_lt with h | h
      · rw [h]
      · linarith [hsep i j h]
    have h1 := one_sub_profile hlam hLam (s := a i / 2 / a j) (by positivity)
      (by rw [div_lt_one haj]; linarith)
    rw [abs_of_nonneg h1.1]
    refine h1.2.trans_eq ?_
    congr 1
    field_simp
    ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_div]
  refine mul_le_of_le_one_right (le_trans zero_le_one (le_max_left _ _)) ?_
  rw [div_le_one (by positivity)]
  have h1 := hsq j.1 j.2
  nlinarith [sq_nonneg (a j)]

end ConeMultiplier
