/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Fefferman.Defs

/-!
# A small set that contains a part of many tubes, whose continuations are disjoint
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.Wave
open scoped ENNReal NNReal SchwartzMap FourierTransform RealInnerProductSpace

/-- The induction behind the separation: a leading term beats all the later ones. -/
private theorem sep_aux {a : ℕ → ℝ} {W : ℝ} {i₀ m : ℕ} (h0 : ∀ i < i₀, a i = 0)
    (h1 : a i₀ = (1 / 2 : ℝ) ^ (i₀ + 1) * W)
    (h2 : ∀ i, i₀ < i → i < m → -((1 / 2 : ℝ) ^ (i + 1) * W) ≤ a i) {k : ℕ} (hk : i₀ + 1 ≤ k) :
    k ≤ m → (1 / 2 : ℝ) ^ k * W ≤ ∑ i ∈ Finset.range k, a i := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro _
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi => h0 i (Finset.mem_range.1 hi), h1, zero_add]
  | succ k hk ih =>
    intro hkm
    have h3 := ih (by omega)
    have h4 := h2 k (by omega) (by omega)
    have h5 : (1 / 2 : ℝ) ^ k * W = 2 * ((1 / 2 : ℝ) ^ (k + 1) * W) := by ring
    rw [Finset.sum_range_succ]
    linarith

/-- The separation, with a sign: `e` has the first bit that differs. -/
private theorem sep_signed {m : ℕ} {e e' : Fin m → Bool} {i₀ : Fin m} (h0 : ∀ i < i₀, e i = e' i)
    (h1 : e i₀ = true) (h1' : e' i₀ = false) {t : ℝ} (ht : 2 ≤ t) :
    (1 / 2 : ℝ) ^ m ≤ treeLine e t - treeLine e' t := by
  have hm : (0 : ℝ) < m := by exact_mod_cast i₀.pos
  set a : ℕ → ℝ := fun i => if h : i < m then
    ((if e ⟨i, h⟩ then (1 / 2 : ℝ) ^ (i + 1) * (t - i / m) else 0) -
      (if e' ⟨i, h⟩ then (1 / 2 : ℝ) ^ (i + 1) * (t - i / m) else 0)) else 0 with ha
  have hsum : treeLine e t - treeLine e' t = ∑ i ∈ Finset.range m, a i := by
    rw [treeLine_eq_sum, treeLine_eq_sum, ← Finset.sum_sub_distrib, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [ha]
  have hw : ∀ i : ℕ, i < m → 1 ≤ t - (i : ℝ) / m := by
    intro i hi
    have : (i : ℝ) / m ≤ 1 := (div_le_one hm).2 (by exact_mod_cast hi.le)
    linarith
  have hanti : ∀ i : ℕ, (i₀ : ℕ) < i → t - (i : ℝ) / m ≤ t - ((i₀ : ℕ) : ℝ) / m := by
    intro i hi
    have : ((i₀ : ℕ) : ℝ) / m ≤ (i : ℝ) / m := by
      gcongr
    linarith
  have key := sep_aux (a := a) (W := t - ((i₀ : ℕ) : ℝ) / m) (i₀ := i₀) (m := m)
    (by
      intro i hi
      have him : i < m := hi.trans i₀.2
      have := h0 ⟨i, him⟩ hi
      simp [ha, him, this])
    (by simp [ha, h1, h1'])
    (by
      intro i hi him
      have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (i + 1) := by positivity
      have h3 := mul_le_mul_of_nonneg_left (hanti i hi) hp.le
      have h4 := mul_pos hp (lt_of_lt_of_le one_pos (hw i him))
      simp only [ha, him, dite_true]
      split_ifs <;> linarith)
    (k := m) (by have := i₀.2; omega) le_rfl
  rw [hsum]
  refine le_trans ?_ key
  exact le_mul_of_one_le_right (by positivity) (hw i₀ i₀.2)

/-- For `t ≥ 2` the lines are separated. -/
theorem treeLine_separated {m : ℕ} (_hm : 0 < m) {e e' : Fin m → Bool} (h : e ≠ e') {t : ℝ} (ht : 2 ≤ t) :
    (1 / 2 : ℝ) ^ m ≤ |treeLine e t - treeLine e' t| := by
  classical
  have hne : (Finset.univ.filter fun i => e i ≠ e' i).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact ⟨i, by simpa using hi⟩
  set i₀ := (Finset.univ.filter fun i => e i ≠ e' i).min' hne with hi₀
  have h1 : e i₀ ≠ e' i₀ := (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
  have h0 : ∀ i < i₀, e i = e' i := by
    intro i hi
    by_contra hc
    exact absurd (Finset.min'_le _ i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hc⟩)) (not_le.2 hi)
  cases h2 : e i₀ with
  | true =>
    have h3 : e' i₀ = false := by
      cases h4 : e' i₀ with
      | true => exact absurd (h2.trans h4.symm) h1
      | false => rfl
    exact (sep_signed h0 h2 h3 ht).trans (le_abs_self _)
  | false =>
    have h3 : e' i₀ = true := by
      cases h4 : e' i₀ with
      | false => exact absurd (h2.trans h4.symm) h1
      | true => rfl
    rw [abs_sub_comm]
    exact (sep_signed (fun i hi => (h0 i hi).symm) h3 h2 ht).trans (le_abs_self _)

/-- `∑_{r<k} 2^{-(r+1)} (r+1) = 2 - (k+2) 2^{-k}`. -/
private theorem sum_arith_geom (k : ℕ) :
    ∑ r ∈ Finset.range k, (1 / 2 : ℝ) ^ (r + 1) * ((r : ℝ) + 1) = 2 - ((k : ℝ) + 2) * (1 / 2) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private theorem sum_arith_geom_le (k : ℕ) :
    ∑ r ∈ Finset.range k, (1 / 2 : ℝ) ^ (r + 1) * ((r : ℝ) + 1) ≤ 2 := by
  rw [sum_arith_geom]
  have : (0 : ℝ) ≤ ((k : ℝ) + 2) * (1 / 2) ^ k := by positivity
  linarith

/-- The start of a line, with the first `j` bits only. -/
private noncomputable def treeBase (m : ℕ) {j : ℕ} (g : Fin j → Bool) (t : ℝ) : ℝ :=
  ∑ i : Fin j, if g i then (1 / 2 : ℝ) ^ ((i : ℕ) + 1) * (t - (i : ℕ) / m) else 0

/-- For `t` in the `j`-th interval only the first `j` bits matter. -/
private theorem treeLine_near_base {m j : ℕ} (hm : 0 < m) (hj : j ≤ m) {t : ℝ}
    (ht : t ∈ Icc ((j : ℝ) / m) (((j : ℝ) + 1) / m)) (e : Fin m → Bool) :
    |treeLine e t - treeBase m (fun i : Fin j => e (Fin.castLE hj i)) t| ≤ 2 * (1 / 2) ^ j / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set a : ℕ → ℝ := fun i => if h : i < m then
    (if e ⟨i, h⟩ then (1 / 2 : ℝ) ^ (i + 1) * (t - i / m) else 0) else 0 with ha
  have h1 : treeLine e t = ∑ i ∈ Finset.range m, a i := by
    rw [treeLine_eq_sum, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [ha]
  have h2 : treeBase m (fun i : Fin j => e (Fin.castLE hj i)) t = ∑ i ∈ Finset.range j, a i := by
    rw [treeBase, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have him : (i : ℕ) < m := i.2.trans_le hj
    simp only [ha, him, dite_true]
    rfl
  have h3 : ∑ i ∈ Finset.range m, a i =
      ∑ i ∈ Finset.range j, a i + ∑ r ∈ Finset.range (m - j), a (j + r) := by
    rw [← Finset.sum_range_add, Nat.add_sub_cancel' hj]
  have h4 : ∀ r : ℕ, |a (j + r)| ≤ (1 / 2 : ℝ) ^ j / m * ((1 / 2 : ℝ) ^ (r + 1) * ((r : ℝ) + 1)) := by
    intro r
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j / m * ((1 / 2 : ℝ) ^ (r + 1) * ((r : ℝ) + 1)) := by positivity
    simp only [ha]
    split_ifs with h5 h6
    · have h7 : |t - ((j + r : ℕ) : ℝ) / m| ≤ ((r : ℝ) + 1) / m := by
        have e1 : ((j + r : ℕ) : ℝ) / m = (j : ℝ) / m + (r : ℝ) / m := by push_cast; ring
        have e2 : ((j : ℝ) + 1) / m = (j : ℝ) / m + 1 / m := by ring
        have e3 : ((r : ℝ) + 1) / m = (r : ℝ) / m + 1 / m := by ring
        have e4 : (0 : ℝ) ≤ (r : ℝ) / m := by positivity
        have e5 : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
        have e6 := ht.1
        have e7 := ht.2
        rw [e1, e3, abs_le]
        constructor <;> linarith
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (j + r + 1))]
      calc (1 / 2 : ℝ) ^ (j + r + 1) * |t - ((j + r : ℕ) : ℝ) / m|
          ≤ (1 / 2 : ℝ) ^ (j + r + 1) * (((r : ℝ) + 1) / m) := by gcongr
        _ = _ := by ring
    · simpa using hnn
    · simpa using hnn
  rw [h1, h2, h3, add_sub_cancel_left]
  calc |∑ r ∈ Finset.range (m - j), a (j + r)|
      ≤ ∑ r ∈ Finset.range (m - j), |a (j + r)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ Finset.range (m - j), (1 / 2 : ℝ) ^ j / m * ((1 / 2 : ℝ) ^ (r + 1) * ((r : ℝ) + 1)) :=
        Finset.sum_le_sum fun r _ => h4 r
    _ = (1 / 2 : ℝ) ^ j / m * ∑ r ∈ Finset.range (m - j), (1 / 2 : ℝ) ^ (r + 1) * ((r : ℝ) + 1) := by
        rw [Finset.mul_sum]
    _ ≤ (1 / 2 : ℝ) ^ j / m * 2 := by
        gcongr
        exact sum_arith_geom_le _
    _ = 2 * (1 / 2) ^ j / m := by ring

/-- The section of the tree at `t` in the `j`-th interval. -/
private theorem volume_section_le {m j : ℕ} (hm : 0 < m) (hj : j ≤ m) {t : ℝ}
    (ht : t ∈ Icc ((j : ℝ) / m) (((j : ℝ) + 1) / m)) :
    volume (Prod.mk t ⁻¹' treeSet m) ≤ ENNReal.ofReal (4 / m + 2 ^ j * (1 / 2) ^ m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set δ : ℝ := 2 * (1 / 2) ^ j / m with hδ
  have hsub : Prod.mk t ⁻¹' treeSet m ⊆
      ⋃ g : Fin j → Bool, Icc (treeBase m g t - δ) (treeBase m g t + δ + (1 / 2) ^ m) := by
    rintro y ⟨-, e, he⟩
    refine mem_iUnion.2 ⟨fun i : Fin j => e (Fin.castLE hj i), ?_⟩
    have h1 := abs_le.1 (treeLine_near_base hm hj ht e)
    have h2 : 0 ≤ y - treeLine e t := he.1
    have h3 : y - treeLine e t ≤ (1 / 2) ^ m := he.2
    constructor <;> linarith [h1.1, h1.2]
  have hlen : ∀ g : Fin j → Bool,
      volume (Icc (treeBase m g t - δ) (treeBase m g t + δ + (1 / 2) ^ m)) =
        ENNReal.ofReal (2 * δ + (1 / 2) ^ m) := by
    intro g
    rw [Real.volume_Icc]
    congr 1
    ring
  calc volume (Prod.mk t ⁻¹' treeSet m)
      ≤ volume (⋃ g : Fin j → Bool, Icc (treeBase m g t - δ) (treeBase m g t + δ + (1 / 2) ^ m)) :=
        measure_mono hsub
    _ ≤ ∑ g : Fin j → Bool, volume (Icc (treeBase m g t - δ) (treeBase m g t + δ + (1 / 2) ^ m)) :=
        measure_iUnion_fintype_le _ _
    _ = ((2 ^ j : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * δ + (1 / 2) ^ m) := by
        simp only [hlen, Finset.sum_const, nsmul_eq_mul]
        simp
    _ = ENNReal.ofReal (4 / m + 2 ^ j * (1 / 2) ^ m) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have h5 : (2 : ℝ) ^ j * (1 / 2) ^ j = 1 := by rw [← mul_pow]; norm_num
        rw [hδ]
        push_cast
        calc (2 : ℝ) ^ j * (2 * (2 * (1 / 2) ^ j / m) + (1 / 2) ^ m)
            = 4 * ((2 : ℝ) ^ j * (1 / 2) ^ j) / m + 2 ^ j * (1 / 2) ^ m := by ring
          _ = _ := by rw [h5, mul_one]

private theorem continuous_treeLine {m : ℕ} (e : Fin m → Bool) : Continuous (treeLine e) := by
  unfold treeLine
  fun_prop

private theorem isClosed_treeSet (m : ℕ) : IsClosed (treeSet m) := by
  have h : treeSet m = ⋃ e : Fin m → Bool, {x : ℝ × ℝ | x.1 ∈ Icc (0 : ℝ) 1 ∧
      x.2 - treeLine e x.1 ∈ Icc (0 : ℝ) ((1 / 2) ^ m)} := by
    ext x
    simp only [treeSet, mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨h1, e, h2⟩ => ⟨e, h1, h2⟩, fun ⟨e, h1, h2⟩ => ⟨h1, e, h2⟩⟩
  rw [h]
  refine isClosed_iUnion_of_finite fun e => ?_
  have h1 : Continuous fun x : ℝ × ℝ => x.2 - treeLine e x.1 :=
    continuous_snd.sub ((continuous_treeLine e).comp continuous_fst)
  exact (isClosed_Icc.preimage continuous_fst).inter (isClosed_Icc.preimage h1)

/-- The intervals `[j/m, (j+1)/m]` cover `[0,1]`. -/
private theorem exists_interval {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ j < m, t ∈ Icc ((j : ℝ) / m) (((j : ℝ) + 1) / m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rcases ht.2.lt_or_eq with h | h
  · have h0 : 0 ≤ t * m := mul_nonneg ht.1 hm'.le
    refine ⟨⌊t * m⌋₊, ?_, ?_, ?_⟩
    · rw [Nat.floor_lt h0]
      nlinarith
    · rw [div_le_iff₀ hm']
      exact Nat.floor_le h0
    · rw [le_div_iff₀ hm']
      exact (Nat.lt_floor_add_one _).le
  · refine ⟨m - 1, by omega, ?_, ?_⟩
    · rw [h, div_le_one hm']
      exact_mod_cast Nat.sub_le m 1
    · rw [h, le_div_iff₀ hm', one_mul]
      have : ((m - 1 : ℕ) : ℝ) + 1 = m := by exact_mod_cast Nat.sub_add_cancel hm
      exact this.ge

/-- The section is at most the step function of the bounds. -/
private theorem volume_section_le_sum {m : ℕ} (hm : 0 < m) (t : ℝ) :
    volume (Prod.mk t ⁻¹' treeSet m) ≤ ∑ j ∈ Finset.range m,
      (Icc ((j : ℝ) / m) (((j : ℝ) + 1) / m)).indicator
        (fun _ => ENNReal.ofReal (4 / m + 2 ^ j * (1 / 2) ^ m)) t := by
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · obtain ⟨j, hj, hjt⟩ := exists_interval hm ht
    refine (volume_section_le hm hj.le hjt).trans ?_
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun j : ℕ =>
      (Icc ((j : ℝ) / m) (((j : ℝ) + 1) / m)).indicator
        (fun _ => ENNReal.ofReal (4 / m + 2 ^ j * (1 / 2) ^ m)) t) (fun _ _ => zero_le)
        (Finset.mem_range.2 hj))
    simp only [indicator_of_mem hjt]
  · have : Prod.mk t ⁻¹' treeSet m = ∅ := by
      ext y
      simp only [mem_preimage, mem_empty_iff_false, iff_false]
      exact fun h => ht h.1
    rw [this, measure_empty]
    exact zero_le

private theorem sum_two_pow (m : ℕ) : ∑ j ∈ Finset.range m, (2 : ℝ) ^ j = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

private theorem sum_bound {m : ℕ} (hm : 0 < m) :
    ∑ j ∈ Finset.range m, (4 / m + 2 ^ j * (1 / 2) ^ m) * (1 / m : ℝ) ≤ 5 / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h5 : (2 : ℝ) ^ m * (1 / 2) ^ m = 1 := by rw [← mul_pow]; norm_num
  have h6 : (0 : ℝ) < (1 / 2) ^ m := by positivity
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul, sum_two_pow, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hm'.ne', mul_one_div]
  gcongr
  linarith

/-- For `0 ≤ t ≤ 1` the `2^m` tubes of width `2^{-m}` lie in a set of area at most `5/m`. -/
theorem volume_treeSet_le {m : ℕ} (hm : 0 < m) : volume (treeSet m) ≤ ENNReal.ofReal (5 / m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Measure.volume_eq_prod, Measure.prod_apply (isClosed_treeSet m).measurableSet]
  calc ∫⁻ t : ℝ, volume (Prod.mk t ⁻¹' treeSet m)
      ≤ ∫⁻ t : ℝ, ∑ j ∈ Finset.range m, (Icc ((j : ℝ) / m) (((j : ℝ) + 1) / m)).indicator
          (fun _ => ENNReal.ofReal (4 / m + 2 ^ j * (1 / 2) ^ m)) t :=
        lintegral_mono fun t => volume_section_le_sum hm t
    _ = ∑ j ∈ Finset.range m, ENNReal.ofReal ((4 / m + 2 ^ j * (1 / 2) ^ m) * (1 / m : ℝ)) := by
        rw [lintegral_finsetSum _ fun j _ => measurable_const.indicator measurableSet_Icc]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc,
          ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring
    _ = ENNReal.ofReal (∑ j ∈ Finset.range m, (4 / m + 2 ^ j * (1 / 2) ^ m) * (1 / m : ℝ)) :=
        (ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity).symm
    _ ≤ ENNReal.ofReal (5 / m) := ENNReal.ofReal_le_ofReal (sum_bound hm)

end ConeMultiplier
