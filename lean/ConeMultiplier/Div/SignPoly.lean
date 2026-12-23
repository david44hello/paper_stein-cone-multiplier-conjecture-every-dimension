/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib

/-!
# A trigonometric polynomial close to the sign of the cosine

`q = f^[r] (cos 2πφ)` with `f x = (3 x - x³) / 2`: `|q| ≤ 1`, only odd frequencies, and `q → sign` away
from the zeros of the cosine.
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal SchwartzMap FourierTransform RealInnerProductSpace

/-- `cos (2πφ) ≥ 0`, as a Boolean. -/
noncomputable def circleBit (φ : UnitAddCircle) : Bool := decide (0 ≤ (fourier 1 φ : ℂ).re)

/-- `cos (2πφ)`. -/
private noncomputable def circleCos (φ : UnitAddCircle) : ℝ := (fourier 1 φ : ℂ).re

private theorem continuous_circleCos : Continuous circleCos :=
  Complex.continuous_re.comp (fourier 1).continuous

private theorem circleCos_coe (t : ℝ) : circleCos (t : UnitAddCircle) = Real.cos (2 * Real.pi * t) := by
  rw [circleCos, fourier_coe_apply]
  have h : (2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (t : ℂ) / ((1 : ℝ) : ℂ)) =
      ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_ofReal_mul_I_re]

private theorem abs_circleCos_le (φ : UnitAddCircle) : |circleCos φ| ≤ 1 := by
  refine (Complex.abs_re_le_norm _).trans_eq ?_
  simp [fourier_apply]

private theorem circleBit_iff (φ : UnitAddCircle) : circleBit φ = true ↔ 0 ≤ circleCos φ := by
  simp [circleBit, circleCos]

private theorem measurableSet_circleBit (b : Bool) : MeasurableSet {φ | circleBit φ = b} := by
  have h1 : MeasurableSet {φ | circleBit φ = true} := by
    simp only [circleBit_iff]
    exact (isClosed_le continuous_const continuous_circleCos).measurableSet
  cases b with
  | true => exact h1
  | false =>
    convert h1.compl using 1
    ext φ
    simp

private theorem volume_circleCos_zero : volume {φ : UnitAddCircle | circleCos φ = 0} = 0 := by
  have hm : MeasurableSet {φ : UnitAddCircle | circleCos φ = 0} :=
    (isClosed_eq continuous_circleCos continuous_const).measurableSet
  rw [← (AddCircle.measurePreserving_mk (1 : ℝ) 0).measure_preimage hm.nullMeasurableSet]
  refine measure_mono_null (t := {t : ℝ | Real.cos (2 * Real.pi * t) = 0}) (fun t ht => ?_)
    ?_ |> fun h => le_antisymm ((Measure.restrict_apply_le _ _).trans h.le) bot_le
  · have h1 : circleCos (t : UnitAddCircle) = 0 := ht
    rwa [circleCos_coe] at h1
  · refine Set.Countable.measure_zero ?_ _
    refine (Set.countable_range fun k : ℤ => ((2 * k + 1) / 4 : ℝ)).mono fun t ht => ?_
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 ht
    refine ⟨k, ?_⟩
    have hpi := Real.pi_pos
    field_simp at hk ⊢
    linarith

/-- The cubic that pushes `[-1, 1]` to the signs. -/
private noncomputable def cubic (x : ℝ) : ℝ := (3 * x - x ^ 3) / 2

private theorem cubic_neg (x : ℝ) : cubic (-x) = -cubic x := by simp only [cubic]; ring

private theorem abs_cubic_le {x : ℝ} (hx : |x| ≤ 1) : |cubic x| ≤ 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  rw [abs_le, cubic]
  constructor
  · nlinarith [mul_nonneg (sq_nonneg (1 + x)) (show 0 ≤ 2 - x by linarith)]
  · nlinarith [mul_nonneg (sq_nonneg (1 - x)) (show 0 ≤ 2 + x by linarith)]

private theorem abs_iterate_cubic_le {x : ℝ} (hx : |x| ≤ 1) (r : ℕ) : |cubic^[r] x| ≤ 1 := by
  induction r with
  | zero => exact hx
  | succ r ih => rw [Function.iterate_succ_apply']; exact abs_cubic_le ih

private theorem tendsto_iterate_cubic {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) :
    Tendsto (fun r => cubic^[r] x) atTop (𝓝 1) := by
  have h : ∀ r, x ≤ cubic^[r] x ∧ cubic^[r] x ≤ 1 ∧ 1 - cubic^[r] x ≤ (1 - x / 2) ^ r := by
    intro r
    induction r with
    | zero =>
      refine ⟨le_rfl, h1, ?_⟩
      rw [pow_zero, Function.iterate_zero, id]
      linarith
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      set y := cubic^[r] x with hy
      obtain ⟨h2, h3, h4⟩ := ih
      have h5 : cubic y - y = y * (1 - y) * (1 + y) / 2 := by rw [cubic]; ring
      have h6 : 1 - cubic y = (1 - y) * ((1 - y) * (2 + y) / 2) := by rw [cubic]; ring
      have h7 : 0 ≤ 1 - y := by linarith
      have h8 : (1 - y) * (2 + y) / 2 ≤ 1 - x / 2 := by nlinarith
      have h9 : 0 ≤ (1 - y) * (2 + y) / 2 := by
        have : 0 ≤ 2 + y := by linarith
        positivity
      refine ⟨?_, ?_, ?_⟩
      · have : 0 ≤ y * (1 - y) * (1 + y) / 2 := by
          have : 0 ≤ y := by linarith
          have : 0 ≤ 1 + y := by linarith
          positivity
        linarith
      · have := mul_nonneg h7 h9
        linarith
      · rw [h6, pow_succ]
        exact mul_le_mul h4 h8 h9 (h7.trans h4)
  have hg : Tendsto (fun r : ℕ => 1 - (1 - x / 2) ^ r) atTop (𝓝 1) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - x / 2) (by linarith)
      (by linarith)).const_sub 1
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hg tendsto_const_nhds
    (fun r => by linarith [(h r).2.2]) fun r => (h r).2.1

private theorem iterate_cubic_neg (x : ℝ) (r : ℕ) : cubic^[r] (-x) = -cubic^[r] x := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, cubic_neg]

/-- Trigonometric polynomials with odd frequencies only. -/
private def OddTrig (u : UnitAddCircle → ℂ) : Prop :=
  ∃ (S : Finset ℤ) (c : ℤ → ℂ), (∀ k ∈ S, Odd k) ∧ ∀ φ, u φ = ∑ k ∈ S, c k * fourier k φ

private theorem oddTrig_of_sum {ι : Type} [DecidableEq ι] (I : Finset ι) (d : ι → ℂ) (m : ι → ℤ)
    (hm : ∀ i ∈ I, Odd (m i)) : OddTrig fun φ => ∑ i ∈ I, d i * fourier (m i) φ := by
  refine ⟨I.image m, fun k => ∑ i ∈ I with m i = k, d i, fun k hk => ?_, fun φ => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
    exact hm i hi
  · change ∑ i ∈ I, d i * fourier (m i) φ = _
    rw [← Finset.sum_fiberwise_of_maps_to (g := m) (t := I.image m)
      fun i hi => Finset.mem_image_of_mem m hi]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.1 hi).2]

private theorem oddTrig_cubic {u : UnitAddCircle → ℝ} (hu : OddTrig fun φ => (u φ : ℂ)) :
    OddTrig fun φ => ((cubic (u φ) : ℝ) : ℂ) := by
  classical
  obtain ⟨S, c, hS, h⟩ := hu
  have h1 := oddTrig_of_sum (S.disjSum (S ×ˢ S ×ˢ S))
    (Sum.elim (fun k => 3 / 2 * c k) fun q => -(1 / 2) * (c q.1 * c q.2.1 * c q.2.2))
    (Sum.elim id fun q => q.1 + q.2.1 + q.2.2) (fun i hi => by
      rcases Finset.mem_disjSum.1 hi with ⟨k, hk, rfl⟩ | ⟨q, hq, rfl⟩
      · exact hS k hk
      · simp only [Finset.mem_product] at hq
        exact ((hS _ hq.1).add_odd (hS _ hq.2.1)).add_odd (hS _ hq.2.2))
  convert h1 using 2 with φ
  rw [Finset.sum_disjSum]
  simp only [Sum.elim_inl, Sum.elim_inr, id]
  have h2 : ((cubic (u φ) : ℝ) : ℂ) = 3 / 2 * (u φ : ℂ) - 1 / 2 * ((u φ : ℂ) * ((u φ : ℂ) * (u φ : ℂ))) := by
    rw [cubic]
    push_cast
    ring
  have h3 : (u φ : ℂ) = ∑ k ∈ S, c k * fourier k φ := h φ
  have h4 : ∀ F : ℤ → ℂ, (∑ k ∈ S, F k) * ((∑ k ∈ S, F k) * ∑ k ∈ S, F k) =
      ∑ q ∈ S ×ˢ S ×ˢ S, F q.1 * (F q.2.1 * F q.2.2) := fun F => by
    rw [Finset.sum_mul_sum S S F F, ← Finset.sum_product' S S fun x y => F x * F y,
      Finset.sum_mul_sum, ← Finset.sum_product' S (S ×ˢ S) fun x y => F x * (F y.1 * F y.2)]
  rw [h2, h3, h4, sub_eq_add_neg, ← neg_mul, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => by ring
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [fourier_add, fourier_add]
    ring

private theorem oddTrig_iterate (r : ℕ) :
    OddTrig fun φ => ((cubic^[r] (circleCos φ) : ℝ) : ℂ) := by
  induction r with
  | zero =>
    have h := oddTrig_of_sum ({1, -1} : Finset ℤ) (fun _ => 1 / 2) id (by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> decide)
    convert h using 2 with φ
    rw [Finset.sum_pair (by decide)]
    simp only [id, Function.iterate_zero, circleCos, Complex.re_eq_add_conj, fourier_neg]
    ring
  | succ r ih =>
    simp only [Function.iterate_succ_apply']
    exact oddTrig_cubic ih

theorem exists_signPoly {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (S : Finset ℤ) (c : ℤ → ℂ) (q : UnitAddCircle → ℝ), 0 ∉ S ∧ Continuous q ∧
      (∀ φ, (q φ : ℂ) = ∑ k ∈ S, c k * fourier k φ) ∧ (∀ φ, |q φ| ≤ 1) ∧
      volume {φ | δ < |q φ - if circleBit φ then 1 else -1|} ≤ ENNReal.ofReal ε := by
  have hcub : Continuous cubic := by unfold cubic; fun_prop
  have hqc : ∀ r, Continuous fun φ => cubic^[r] (circleCos φ) := fun r =>
    (hcub.iterate r).comp continuous_circleCos
  have hae : ∀ᵐ φ : UnitAddCircle, Tendsto (fun r => cubic^[r] (circleCos φ)) atTop
      (𝓝 (if circleBit φ then 1 else -1)) := by
    have h0 : ∀ᵐ φ : UnitAddCircle, circleCos φ ≠ 0 := by
      rw [ae_iff]
      simpa using volume_circleCos_zero
    filter_upwards [h0] with φ hφ
    have hle := abs_le.1 (abs_circleCos_le φ)
    rcases lt_or_gt_of_ne hφ with h | h
    · have h1 : circleBit φ = false := by
        rw [← Bool.not_eq_true, circleBit_iff]
        exact not_le.2 h
      have h2 := (tendsto_iterate_cubic (x := -circleCos φ) (by linarith) (by linarith)).neg
      simp only [iterate_cubic_neg, neg_neg] at h2
      simpa [h1] using h2
    · have h1 : circleBit φ = true := (circleBit_iff φ).2 h.le
      simpa [h1] using tendsto_iterate_cubic h hle.2
  have hfin : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by simp⟩
  have hmeas := (tendstoInMeasure_iff_norm.1 (tendstoInMeasure_of_tendsto_ae
    (fun r => (hqc r).aestronglyMeasurable) hae)) δ hδ
  obtain ⟨r, hr⟩ := (hmeas.eventually_le_const (ENNReal.ofReal_pos.2 hε)).exists
  obtain ⟨S, c, hS, h⟩ := oddTrig_iterate r
  refine ⟨S, c, fun φ => cubic^[r] (circleCos φ), fun h0 => by simpa using hS 0 h0, hqc r, h,
    fun φ => abs_iterate_cubic_le (abs_circleCos_le φ) r, le_trans (measure_mono fun φ hφ => ?_) hr⟩
  have h5 : δ < |cubic^[r] (circleCos φ) - if circleBit φ then 1 else -1| := hφ
  exact h5.le

/-- The signs of the cosines of `N` independent uniform angles are independent fair signs. -/
theorem volume_circleBits {N : ℕ} (bad : Finset (Fin N → Bool)) :
    volume {φ : Fin N → UnitAddCircle | (fun i => circleBit (φ i)) ∈ bad} =
      (bad.card : ℝ≥0∞) / 2 ^ N := by
  classical
  have hfin : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by simp⟩
  have hshift : ∀ φ : UnitAddCircle, circleCos (φ + ((1 / 2 : ℝ) : UnitAddCircle)) = -circleCos φ := by
    intro φ
    have h := fourier_add_half_inv_index (T := 1) (n := 1) one_ne_zero one_pos φ
    rw [Int.cast_one, div_one] at h
    rw [circleCos, h, Complex.neg_re, circleCos]
  have htrue : volume {φ : UnitAddCircle | circleBit φ = true} =
      volume {φ : UnitAddCircle | 0 < circleCos φ} := by
    refine measure_congr ?_
    have h0 : ∀ᵐ φ : UnitAddCircle, circleCos φ ≠ 0 := by
      rw [ae_iff]
      simpa using volume_circleCos_zero
    filter_upwards [h0] with φ hφ
    exact propext ((circleBit_iff φ).trans ⟨fun h => lt_of_le_of_ne h (Ne.symm hφ), le_of_lt⟩)
  have hfalse : volume {φ : UnitAddCircle | circleBit φ = false} =
      volume {φ : UnitAddCircle | 0 < circleCos φ} := by
    rw [← measure_preimage_add_right volume ((1 / 2 : ℝ) : UnitAddCircle)
      {φ : UnitAddCircle | 0 < circleCos φ}]
    congr 1
    ext φ
    have h1 : circleBit φ = false ↔ circleCos φ < 0 := by
      rw [← Bool.not_eq_true, circleBit_iff, not_le]
    simp only [mem_ofPred_eq, mem_preimage, hshift, h1, Left.neg_pos_iff]
  have hsum : volume {φ : UnitAddCircle | circleBit φ = true} +
      volume {φ : UnitAddCircle | circleBit φ = false} = 1 := by
    rw [← measure_union _ (measurableSet_circleBit false)]
    · rw [← measure_univ (μ := (volume : Measure UnitAddCircle))]
      congr 1
      ext φ
      cases h : circleBit φ <;> simp [h]
    · rw [Set.disjoint_left]
      intro φ h1 h2
      simp only [mem_ofPred_eq] at h1 h2
      rw [h1] at h2
      exact absurd h2 (by decide)
  have hhalf : ∀ b, volume {φ : UnitAddCircle | circleBit φ = b} = 2⁻¹ := by
    have h1 : volume {φ : UnitAddCircle | 0 < circleCos φ} = 2⁻¹ := by
      rw [htrue, hfalse, ← two_mul] at hsum
      exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm])
    intro b
    cases b
    · rw [hfalse, h1]
    · rw [htrue, h1]
  have hset : {φ : Fin N → UnitAddCircle | (fun i => circleBit (φ i)) ∈ bad} =
      ⋃ b ∈ bad, Set.univ.pi fun i => {φ : UnitAddCircle | circleBit φ = b i} := by
    ext φ
    simp only [mem_ofPred_eq, mem_iUnion, mem_univ_pi, exists_prop]
    refine ⟨fun h => ⟨_, h, fun i => rfl⟩, fun ⟨b, hb, h⟩ => ?_⟩
    have : (fun i => circleBit (φ i)) = b := funext h
    rwa [this]
  rw [hset, measure_biUnion_finset]
  · simp only [volume_pi_pi, hhalf, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.sum_const, nsmul_eq_mul]
    rw [div_eq_mul_inv, ENNReal.inv_pow]
  · intro b _ b' _ hbb'
    rw [Function.onFun, Set.disjoint_left]
    intro φ h1 h2
    refine hbb' (funext fun i => ?_)
    have h3 : circleBit (φ i) = b i := h1 i (mem_univ i)
    have h4 : circleBit (φ i) = b' i := h2 i (mem_univ i)
    rw [← h3, ← h4]
  · intro b _
    exact MeasurableSet.univ_pi fun i => measurableSet_circleBit (b i)

theorem measurable_circleBit : Measurable circleBit :=
  measurable_to_bool (measurableSet_circleBit true)

end ConeMultiplier
