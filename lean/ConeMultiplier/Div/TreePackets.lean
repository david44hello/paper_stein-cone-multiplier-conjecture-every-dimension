/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Div.Expansion
public import ConeMultiplier.Div.SignPoly
public import ConeMultiplier.StoppedTreePoly

/-!
# The stopped-tree packets as trigonometric polynomials on the torus
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

private theorem packets_of_tree {m B N : ℕ} (hB : 1 ≤ B) {ε : ℝ} (hε : 0 < ε) (hN1 : 0 < N)
    (h : Fin N → MvPolynomial (Fin N) ℝ) (ord : Fin N ≃ Fin N)
    (hdeg : ∀ (j : Fin N) (d : Fin N →₀ ℕ), d ∈ (h j).support →
      (∀ i : Fin N, d i ≤ 1) ∧ d j = 1 ∧ (∀ i : Fin N, d i ≠ 0 → ord i ≤ ord j))
    (hcube : ∀ s : Fin N → ℝ, (∀ i : Fin N, |s i| ≤ 1) →
      (∀ j : Fin N, |MvPolynomial.eval s (h j)| ≤ 1) ∧
      |∑ j : Fin N, MvPolynomial.eval s (h j)| ≤ (B : ℝ))
    (hcard : (Finset.univ.filter fun ε : Fin N → Bool =>
      ¬ ∃ k : Fin N, (m : ℝ) / 3 ≤ |∑ j : Fin N, if j ≤ k then
        MvPolynomial.eval (fun i => if ε i then (1 : ℝ) else -1) (h j) else 0|).card
      * B ^ 2 ≤ m * 2 ^ N) :
    ∃ (K : Fin N → Finset (Fin N → ℤ)) (C : Fin N → (Fin N → ℤ) → ℂ) (ord : Fin N ≃ Fin N)
      (G : Fin N → (Fin N → UnitAddCircle) → ℝ),
      (∀ j φ, (G j φ : ℂ) = ∑ k ∈ K j, C j k * ∏ i, (fourier (k i) (φ i) : ℂ)) ∧
      (∀ j, ∀ k ∈ K j, k j ≠ 0 ∧ ∀ i, k i ≠ 0 → ord i ≤ ord j) ∧
      (∀ j, Continuous (G j)) ∧ (∀ j φ, |G j φ| ≤ 1) ∧ (∀ φ, |∑ j, G j φ| ≤ B) ∧
      volume {φ | ∀ j, |∑ i ∈ Finset.Iic j, G i φ| < (m : ℝ) / 3 - 1} ≤
        ENNReal.ofReal (m / B ^ 2 + ε) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  -- the prefix polynomials are uniformly continuous on the cube
  let pre : (Fin N → ℝ) → Fin N → ℝ := fun s k =>
    ∑ i ∈ Finset.Iic k, MvPolynomial.eval s (h i)
  have hprec : Continuous pre := continuous_pi fun k =>
    continuous_finsetSum _ fun i _ => MvPolynomial.continuous_eval (h i)
  have hK : IsCompact (Set.univ.pi fun _ : Fin N => Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff_le.1
    (hK.uniformContinuousOn_of_continuous hprec.continuousOn) 1 one_pos
  obtain ⟨S, c, q, hS, hqc, hq, hq1, hqm⟩ := exists_signPoly hδ (div_pos hε hN0)
  have hexp := fun j => exists_expansion (h j) (fun d hd i => (hdeg j d hd).1 i) S c q hq
  choose K C hKC hKS using hexp
  have hmem : ∀ φ : Fin N → UnitAddCircle, ∀ i, |q (φ i)| ≤ 1 := fun φ i => hq1 _
  refine ⟨K, C, ord, fun j φ => MvPolynomial.eval (fun i => q (φ i)) (h j), hKC, fun j k hk => ?_,
    fun j => ?_, fun j φ => (hcube _ (hmem φ)).1 j, fun φ => (hcube _ (hmem φ)).2, ?_⟩
  · obtain ⟨d, hd, hdk⟩ := hKS j k hk
    obtain ⟨h1, h2, h3⟩ := hdeg j d hd
    refine ⟨fun h0 => hS (h0 ▸ (hdk j).2 h2), fun i hi => h3 i fun h0 => hi ((hdk i).1 h0)⟩
  · exact (MvPolynomial.continuous_eval (h j)).comp
      (continuous_pi fun i => hqc.comp (continuous_apply i))
  -- the exceptional set
  set bad : Finset (Fin N → Bool) := Finset.univ.filter fun ε : Fin N → Bool =>
    ¬ ∃ k : Fin N, (m : ℝ) / 3 ≤ |∑ j : Fin N, if j ≤ k then
      MvPolynomial.eval (fun i => if ε i then (1 : ℝ) else -1) (h j) else 0| with hbad
  have hprob : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by simp⟩
  have hsub : {φ : Fin N → UnitAddCircle | ∀ j, |∑ i ∈ Finset.Iic j,
      MvPolynomial.eval (fun i => q (φ i)) (h i)| < (m : ℝ) / 3 - 1} ⊆
      {φ | (fun i => circleBit (φ i)) ∈ bad} ∪
        ⋃ i, Function.eval i ⁻¹' {φ : UnitAddCircle | δ < |q φ - if circleBit φ then 1 else -1|} := by
    intro φ hφ
    by_contra hcon
    rw [mem_union, not_or, mem_iUnion, not_exists] at hcon
    obtain ⟨h1, h2⟩ := hcon
    have h3 : ∃ k : Fin N, (m : ℝ) / 3 ≤ |∑ j : Fin N, if j ≤ k then
        MvPolynomial.eval (fun i => if circleBit (φ i) then (1 : ℝ) else -1) (h j) else 0| := by
      by_contra h4
      exact h1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h4⟩)
    obtain ⟨k, hk⟩ := h3
    have h5 : ∑ j : Fin N, (if j ≤ k then
        MvPolynomial.eval (fun i => if circleBit (φ i) then (1 : ℝ) else -1) (h j) else 0) =
        pre (fun i => if circleBit (φ i) then 1 else -1) k := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j
      simp
    rw [h5] at hk
    have h6 := hδu (fun i => q (φ i)) (fun i _ => abs_le.1 (hmem φ i))
      (fun i => if circleBit (φ i) then 1 else -1)
      (fun i _ => by
        show (if circleBit (φ i) then (1 : ℝ) else -1) ∈ Icc (-1 : ℝ) 1
        split_ifs <;> norm_num)
      ((dist_pi_le_iff hδ.le).2 fun i => by
        rw [Real.dist_eq]
        exact not_lt.1 (h2 i))
    have h7 := (dist_pi_le_iff zero_le_one).1 h6 k
    rw [Real.dist_eq] at h7
    have h8 : |pre (fun i => q (φ i)) k| < (m : ℝ) / 3 - 1 := hφ k
    have h9 := abs_sub_abs_le_abs_sub (pre (fun i => if circleBit (φ i) then 1 else -1) k)
      (pre (fun i => q (φ i)) k)
    rw [abs_sub_comm] at h9
    linarith
  have hm1 : MeasurableSet {φ : UnitAddCircle | δ < |q φ - if circleBit φ then 1 else -1|} := by
    refine measurableSet_lt measurable_const (Measurable.abs (hqc.measurable.sub ?_))
    exact Measurable.ite (measurable_circleBit (measurableSet_singleton true)) measurable_const
      measurable_const
  have hev : ∀ i : Fin N, volume (Function.eval i ⁻¹'
      {φ : UnitAddCircle | δ < |q φ - if circleBit φ then 1 else -1|} : Set (Fin N → UnitAddCircle)) ≤
      ENNReal.ofReal (ε / N) := fun i => by
    have h1 := (measurePreserving_eval (fun _ : Fin N => (volume : Measure UnitAddCircle)) i)
    exact (h1.measure_preimage hm1.nullMeasurableSet).trans_le hqm
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [ENNReal.ofReal_add (by positivity) hε.le]
  refine add_le_add ?_ ?_
  · rw [volume_circleBits]
    have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
    have h1 : (bad.card : ℝ) / 2 ^ N ≤ m / B ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : ((bad.card * B ^ 2 : ℕ) : ℝ) ≤ ((m * 2 ^ N : ℕ) : ℝ) := Nat.cast_le.2 hcard
      push_cast at h2
      exact h2
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h1)
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  · refine (measure_iUnion_le _).trans ?_
    rw [tsum_fintype]
    refine (Finset.sum_le_sum fun i _ => hev i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hN0.le, mul_div_cancel₀ _ hN0.ne']

/-- For `m, B ≥ 1` and `N = 2^m - 1` there are `N` real trigonometric polynomials `G_j` on the torus
with `|G_j| ≤ 1` and `|∑ G_j| ≤ B`. Every frequency of `G_j` has a nonzero `j`-th entry and involves
only `j` and ancestors of `j`. Outside a set of measure `m/B² + ε` some partial sum is at least
`m/3 - 1` in absolute value. -/
theorem exists_treePackets {m B : ℕ} (hm : 1 ≤ m) (hB : 1 ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : Fin (2 ^ m - 1) → Finset (Fin (2 ^ m - 1) → ℤ))
      (C : Fin (2 ^ m - 1) → (Fin (2 ^ m - 1) → ℤ) → ℂ)
      (ord : Fin (2 ^ m - 1) ≃ Fin (2 ^ m - 1))
      (G : Fin (2 ^ m - 1) → (Fin (2 ^ m - 1) → UnitAddCircle) → ℝ),
      (∀ j φ, (G j φ : ℂ) = ∑ k ∈ K j, C j k * ∏ i, (fourier (k i) (φ i) : ℂ)) ∧
      (∀ j, ∀ k ∈ K j, k j ≠ 0 ∧ ∀ i, k i ≠ 0 → ord i ≤ ord j) ∧
      (∀ j, Continuous (G j)) ∧ (∀ j φ, |G j φ| ≤ 1) ∧ (∀ φ, |∑ j, G j φ| ≤ B) ∧
      volume {φ | ∀ j, |∑ i ∈ Finset.Iic j, G i φ| < (m : ℝ) / 3 - 1} ≤
        ENNReal.ofReal (m / B ^ 2 + ε) := by
  obtain ⟨h, ord, hdeg, hcube, hcard⟩ := stopped_binary_tree_mvpolynomial_and_kolmogorov m B hm hB
  refine packets_of_tree hB hε ?_ h ord hdeg hcube ?_
  · have := Nat.one_lt_two_pow (n := m) (by omega)
    omega
  · convert hcard

end ConeMultiplier
