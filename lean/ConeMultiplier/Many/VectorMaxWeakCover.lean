/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import OAI.Analysis.Fourier.Wave.Basic
public import ConeMultiplier.Defs

/-!
# Stopping balls and Minkowski's inequality for the vector valued maximal function

For an integrable `F ≥ 0` and a height `α` there are disjoint closed balls `B_j` with the mean of
`F` over `B_j` at least `α` and the mean over `5 B_j` at most `α`, and `F ≤ α` almost everywhere
outside of `⋃ 5 B_j`. This is Vitali's covering theorem with a stopping radius. It takes the place
of the dyadic decomposition of Calderon and Zygmund.
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.Wave
open scoped ENNReal NNReal

/-- Minkowski's inequality for a finite sum and an integral. -/
theorem vectorWeak_lintegral_minkowski {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {ι : Type} {q : ℝ} (hq : 1 < q) (s : Finset ι) (f : ι → X → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    (∑ i ∈ s, (∫⁻ x, f i x ∂μ) ^ q) ^ (1 / q) ≤
      ∫⁻ x, (∑ i ∈ s, f i x ^ q) ^ (1 / q) ∂μ := by
  have hq0 : 0 < q := by linarith
  by_cases htop : (∫⁻ x, (∑ i ∈ s, f i x ^ q) ^ (1 / q) ∂μ) = ⊤
  · rw [htop]
    exact le_top
  have hqq : q * (1 / q) = 1 := by field_simp
  have hcomp : ∀ i ∈ s, ∀ x, f i x ≤ (∑ j ∈ s, f j x ^ q) ^ (1 / q) := by
    intro i hi x
    calc
      f i x = (f i x ^ q) ^ (1 / q) := by rw [← ENNReal.rpow_mul, hqq, ENNReal.rpow_one]
      _ ≤ _ := ENNReal.rpow_le_rpow
        (Finset.single_le_sum (f := fun j => f j x ^ q) (fun j _ => bot_le) hi) (by positivity)
  have hafin : ∀ i ∈ s, (∫⁻ x, f i x ∂μ) ≠ ⊤ := fun i hi =>
    ne_top_of_le_ne_top htop (lintegral_mono (hcomp i hi))
  have hpq : (q.conjExponent).HolderConjugate q := (Real.HolderConjugate.conjExponent hq).symm
  have hS : (∑ i ∈ s, (∫⁻ x, f i x ∂μ) ^ q) ≠ ⊤ := by
    refine (ENNReal.sum_lt_top.mpr fun i hi => ?_).ne
    exact ENNReal.rpow_lt_top_of_nonneg hq0.le (hafin i hi)
  by_cases hS0 : (∑ i ∈ s, (∫⁻ x, f i x ∂μ) ^ q) = 0
  · rw [hS0, ENNReal.zero_rpow_of_pos (by positivity)]
    exact bot_le
  have hpow : ∀ i, ((∫⁻ x, f i x ∂μ) ^ (q - 1)) ^ q.conjExponent = (∫⁻ x, f i x ∂μ) ^ q := by
    intro i
    rw [← ENNReal.rpow_mul]
    congr 1
    rw [Real.conjExponent]
    have : q - 1 ≠ 0 := by linarith
    field_simp
  have hterm : ∀ i, (∫⁻ x, f i x ∂μ) ^ q = ∫⁻ x, (∫⁻ x, f i x ∂μ) ^ (q - 1) * f i x ∂μ := by
    intro i
    rw [lintegral_const_mul _ (hf i)]
    conv_lhs => rw [show q = (q - 1) + 1 by ring]
    rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one]
  have hmain : (∑ i ∈ s, (∫⁻ x, f i x ∂μ) ^ q) ≤
      (∑ i ∈ s, (∫⁻ x, f i x ∂μ) ^ q) ^ (1 / q.conjExponent) *
        ∫⁻ x, (∑ i ∈ s, f i x ^ q) ^ (1 / q) ∂μ := by
    calc
      _ = ∑ i ∈ s, ∫⁻ x, (∫⁻ x, f i x ∂μ) ^ (q - 1) * f i x ∂μ :=
        Finset.sum_congr rfl fun i _ => hterm i
      _ = ∫⁻ x, ∑ i ∈ s, (∫⁻ x, f i x ∂μ) ^ (q - 1) * f i x ∂μ :=
        (lintegral_finsetSum s fun i _ => (hf i).const_mul _).symm
      _ ≤ ∫⁻ x, (∑ i ∈ s, (∫⁻ x, f i x ∂μ) ^ q) ^ (1 / q.conjExponent) *
          (∑ i ∈ s, f i x ^ q) ^ (1 / q) ∂μ := by
        refine lintegral_mono fun x => ?_
        have h := ENNReal.inner_le_Lp_mul_Lq s
          (fun i => (∫⁻ x, f i x ∂μ) ^ (q - 1)) (fun i => f i x) hpq
        simpa only [hpow] using h
      _ = _ := by
        refine lintegral_const_mul _ ?_
        fun_prop
  have hsplit : (∑ i ∈ s, (∫⁻ x, f i x ∂μ) ^ q) =
      (∑ i ∈ s, (∫⁻ x, f i x ∂μ) ^ q) ^ (1 / q.conjExponent) *
        (∑ i ∈ s, (∫⁻ x, f i x ∂μ) ^ q) ^ (1 / q) := by
    rw [← ENNReal.rpow_add _ _ hS0 hS, one_div, one_div, hpq.inv_add_inv_eq_one, ENNReal.rpow_one]
  have hc0 : (∑ i ∈ s, (∫⁻ x, f i x ∂μ) ^ q) ^ (1 / q.conjExponent) ≠ 0 := by
    intro h
    rcases ENNReal.rpow_eq_zero_iff.mp h with h | h
    · exact hS0 h.1
    · exact hS h.1
  have hctop : (∑ i ∈ s, (∫⁻ x, f i x ∂μ) ^ q) ^ (1 / q.conjExponent) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hpq.nonneg) hS
  exact (ENNReal.mul_le_mul_iff_right hc0 hctop).mp (hsplit.symm.le.trans hmain)

/-- The volume of a closed ball in terms of the unit ball. -/
theorem vectorWeak_volume_closedBall {n : ℕ} (x : Space n) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) =
      ENNReal.ofReal (r ^ n) * volume (Metric.ball (0 : Space n) 1) := by
  rw [Measure.addHaar_closedBall volume x hr]
  simp only [Space, finrank_euclideanSpace, Fintype.card_fin]

/-- Scaling of a closed ball. -/
theorem vectorWeak_volume_closedBall_mul {n : ℕ} (x : Space n) {a r : ℝ} (ha : 0 ≤ a)
    (hr : 0 ≤ r) :
    volume (Metric.closedBall x (a * r)) =
      ENNReal.ofReal (a ^ n) * volume (Metric.closedBall x r) := by
  rw [vectorWeak_volume_closedBall x (mul_nonneg ha hr), vectorWeak_volume_closedBall x hr,
    mul_pow, ENNReal.ofReal_mul (by positivity), mul_assoc]

/-- The radii with large means are bounded, because `F` is integrable. -/
theorem vectorWeak_radius_bound {n : ℕ} [NeZero n] {F : Space n → ℝ≥0∞}
    (hfin : (∫⁻ x, F x) ≠ ⊤) {α : ℝ≥0∞} (hα0 : α ≠ 0) :
    ∃ R : ℝ, ∀ (x : Space n) (r : ℝ), 0 < r →
      α * volume (Metric.closedBall x r) < ∫⁻ y in Metric.closedBall x r, F y → r ≤ R := by
  have hv0 : volume (Metric.ball (0 : Space n) 1) ≠ 0 :=
    (Metric.measure_ball_pos volume 0 one_pos).ne'
  have hc0 : α * volume (Metric.ball (0 : Space n) 1) ≠ 0 := mul_ne_zero hα0 hv0
  have hKtop : (∫⁻ x, F x) / (α * volume (Metric.ball (0 : Space n) 1)) ≠ ⊤ :=
    ENNReal.div_ne_top hfin hc0
  refine ⟨max 1 ((∫⁻ x, F x) / (α * volume (Metric.ball (0 : Space n) 1))).toReal, ?_⟩
  intro x r hr hlt
  rcases le_total r 1 with h1 | h1
  · exact h1.trans (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  have h2 : ENNReal.ofReal (r ^ n) * (α * volume (Metric.ball (0 : Space n) 1)) ≤ ∫⁻ x, F x := by
    calc
      _ = α * volume (Metric.closedBall x r) := by
        rw [vectorWeak_volume_closedBall x hr.le]
        ring
      _ ≤ _ := hlt.le.trans (setLIntegral_le_lintegral _ _)
  have h3 : ENNReal.ofReal (r ^ n) ≤
      (∫⁻ x, F x) / (α * volume (Metric.ball (0 : Space n) 1)) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inr hfin)]
    exact h2
  exact (le_self_pow₀ h1 (NeZero.ne n)).trans
    ((ENNReal.ofReal_le_iff_le_toReal hKtop).mp h3)

/-- The stopping radius: the mean is large at `r` and no longer large at `5 r`. -/
theorem vectorWeak_stopping_radius {P : ℝ → Prop} {R : ℝ} (hR : ∀ r, 0 < r → P r → r ≤ R)
    (h : ∃ r, 0 < r ∧ P r) : ∃ r, 0 < r ∧ P r ∧ ¬ P (5 * r) := by
  by_contra hno
  push Not at hno
  obtain ⟨r, hr, hP⟩ := h
  have hall : ∀ k : ℕ, 0 < (5 : ℝ) ^ k * r ∧ P ((5 : ℝ) ^ k * r) := by
    intro k
    induction k with
    | zero => simpa using And.intro hr hP
    | succ k ih =>
      refine ⟨by positivity, ?_⟩
      rw [pow_succ', mul_assoc]
      exact hno _ ih.1 ih.2
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (R / r) (by norm_num : (1 : ℝ) < 5)
  have h1 := hR _ (hall k).1 (hall k).2
  rw [div_lt_iff₀ hr] at hk
  linarith

/-- A function is at most `α` almost everywhere where its centred means are at most `α`. -/
theorem vectorWeak_ae_le_of_means {n : ℕ} {F : Space n → ℝ≥0∞} (hF : Measurable F)
    (hfin : (∫⁻ x, F x) ≠ ⊤) (α : ℝ≥0∞) :
    ∀ᵐ x ∂(volume : Measure (Space n)), (∀ r, 0 < r →
      (∫⁻ y in Metric.closedBall x r, F y) ≤ α * volume (Metric.closedBall x r)) → F x ≤ α := by
  filter_upwards [(Besicovitch.vitaliFamily (volume : Measure (Space n))).ae_tendsto_lintegral_div
    hF.aemeasurable hfin] with x hx hmean
  have ht := hx.comp (Besicovitch.tendsto_filterAt volume x)
  refine le_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  exact ENNReal.div_le_of_le_mul (hmean r hr')

/-- The stopping balls of `F` at the height `α`. -/
theorem vectorWeak_stopping_balls {n : ℕ} [NeZero n] {F : Space n → ℝ≥0∞} (hF : Measurable F)
    (hfin : (∫⁻ x, F x) ≠ ⊤) {α : ℝ≥0∞} (hα0 : α ≠ 0) :
    ∃ (u : Set (Space n)) (r : Space n → ℝ), u.Countable ∧ (∀ c ∈ u, 0 < r c) ∧
      (u.PairwiseDisjoint fun c => Metric.closedBall c (r c)) ∧
      (∀ c ∈ u, α * volume (Metric.closedBall c (r c)) ≤
        ∫⁻ y in Metric.closedBall c (r c), F y) ∧
      (∀ c ∈ u, (∫⁻ y in Metric.closedBall c (5 * r c), F y) ≤
        α * volume (Metric.closedBall c (5 * r c))) ∧
      ∀ᵐ x ∂(volume : Measure (Space n)),
        (x ∉ ⋃ c ∈ u, Metric.closedBall c (5 * r c)) → F x ≤ α := by
  classical
  obtain ⟨R, hR⟩ := vectorWeak_radius_bound (n := n) hfin hα0
  let P : Space n → ℝ → Prop := fun x r =>
    α * volume (Metric.closedBall x r) < ∫⁻ y in Metric.closedBall x r, F y
  let E : Set (Space n) := {x | ∃ r, 0 < r ∧ P x r}
  have hstop : ∀ x, ∃ r, x ∈ E → 0 < r ∧ P x r ∧ ¬ P x (5 * r) := by
    intro x
    by_cases hx : x ∈ E
    · obtain ⟨r, hr⟩ := vectorWeak_stopping_radius (P := P x) (fun r hr hP => hR x r hr hP) hx
      exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose r hr using hstop
  obtain ⟨u, huE, hdisj, hcover⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall E (fun x => x) r R
      (fun x hx => hR x (r x) (hr x hx).1 (hr x hx).2.1) 5 (by norm_num)
  refine ⟨u, r, ?_, fun c hc => (hr c (huE hc)).1, hdisj,
    fun c hc => (hr c (huE hc)).2.1.le, fun c hc => le_of_not_gt (hr c (huE hc)).2.2, ?_⟩
  · refine hdisj.countable_of_nonempty_interior fun c hc => ?_
    exact ⟨c, Metric.ball_subset_interior_closedBall
      (Metric.mem_ball_self (hr c (huE hc)).1)⟩
  · filter_upwards [vectorWeak_ae_le_of_means hF hfin α] with x hx hxu
    apply hx
    intro ρ hρ
    by_contra hlt
    have hxE : x ∈ E := ⟨ρ, hρ, lt_of_not_ge hlt⟩
    obtain ⟨c, hc, hsub⟩ := hcover x hxE
    exact hxu (mem_iUnion₂.mpr
      ⟨c, hc, hsub (Metric.mem_closedBall_self (hr x hxE).1.le)⟩)

end ConeMultiplier
