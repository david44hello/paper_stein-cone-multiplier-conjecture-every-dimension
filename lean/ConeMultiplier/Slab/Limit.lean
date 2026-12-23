/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Many.Theorem12
public import ConeMultiplier.Upper.Theorem11Extend

/-!
# Limits of `T_a^λ g_m` that are uniform in the aperture

If the maximal functions of `g_{m+1} - g_m` have rapidly decreasing norms, then at almost every point the
functions `a ↦ T_a^λ g_m` converge uniformly in `a`.
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal SchwartzMap FourierTransform

variable {n : ℕ}

theorem le_rpow_one_div_iff {x y : ℝ≥0∞} {q : ℝ} (hq : 0 < q) : x ≤ y ^ (1 / q) ↔ x ^ q ≤ y := by
  rw [one_div, ENNReal.le_rpow_inv_iff hq]

theorem rpow_one_div_le_iff {x y : ℝ≥0∞} {q : ℝ} (hq : 0 < q) : x ^ (1 / q) ≤ y ↔ x ≤ y ^ q := by
  rw [one_div, ENNReal.rpow_inv_le_iff hq]

theorem coneOp_sub {lam : ℝ} (hlam : 0 ≤ lam) (a : ℝ) (f g : 𝓢(Spacetime n, ℂ)) (z : Spacetime n) :
    coneOp lam a (f - g) z = coneOp lam a f z - coneOp lam a g z := by
  have h1 : f - g = f + (-1 : ℂ) • g := by rw [neg_one_smul, sub_eq_add_neg]
  rw [h1, coneOp_add hlam, coneOp_smul hlam, Pi.add_apply, Pi.smul_apply, neg_one_smul, sub_eq_add_neg]

private theorem weighted_integral_le {q : ℝ} (hq : 0 < q) {S : Spacetime n → ℝ≥0∞} (hS : Measurable S)
    {K : ℝ≥0∞} {m : ℕ} (h : strongNorm q S ≤ K * (1 / 8) ^ m) :
    ∫⁻ z, (4 ^ m * S z) ^ q ≤ K ^ q * ((1 / 2) ^ q) ^ m := by
  have h1 : ∫⁻ z, S z ^ q ≤ (K * (1 / 8) ^ m) ^ q := by
    have h2 := ENNReal.rpow_le_rpow h hq.le
    rwa [strongNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one] at h2
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  rw [lintegral_const_mul _ (hS.pow_const q)]
  refine (mul_le_mul_right h1 _).trans ?_
  have h3 : (4 : ℝ≥0∞) ^ m * (1 / 8) ^ m = (1 / 2) ^ m := by
    rw [← mul_pow]
    congr 1
    rw [show (8 : ℝ≥0∞) = 4 * 2 by norm_num, one_div, one_div, ENNReal.mul_inv (by simp) (by simp),
      ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hq.le, mul_left_comm, h3, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    mul_comm (m : ℝ) q]

/-- Rapidly decreasing norms give a geometric bound at almost every point. -/
theorem ae_geometric_of_strongNorm {q : ℝ} (hq : 0 < q) {S : ℕ → Spacetime n → ℝ≥0∞}
    (hS : ∀ m, Measurable (S m)) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (h : ∀ m, strongNorm q (S m) ≤ K * (1 / 8) ^ m) :
    ∀ᵐ z, ∃ B : ℝ, 0 ≤ B ∧ ∀ m, S m z ≤ ENNReal.ofReal (B * (1 / 4) ^ m) := by
  have hr : ((1 / 2 : ℝ≥0∞)) ^ q < 1 := ENNReal.rpow_lt_one (by simp) hq
  have hm : ∀ m, Measurable fun z => (4 ^ m * S m z) ^ q := fun m => ((hS m).const_mul _).pow_const q
  have h1 : ∫⁻ z, ∑' m, (4 ^ m * S m z) ^ q ≠ ⊤ := by
    rw [lintegral_tsum fun m => (hm m).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun m => weighted_integral_le hq (hS m) (h m))
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq.le hK)
      (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hr).ne')
  filter_upwards [ae_lt_top (Measurable.tsum hm) h1] with z hz
  set A : ℝ≥0∞ := (∑' m, (4 ^ m * S m z) ^ q) ^ (1 / q) with hA
  have hAt : A ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hz.ne
  refine ⟨A.toReal, ENNReal.toReal_nonneg, fun m => ?_⟩
  have h2 : 4 ^ m * S m z ≤ A := by
    rw [hA, le_rpow_one_div_iff hq]
    exact ENNReal.le_tsum (f := fun m => (4 ^ m * S m z) ^ q) m
  have h3 : S m z ≤ A * (1 / 4) ^ m := by
    calc S m z = (1 / 4) ^ m * (4 ^ m * S m z) := by
          rw [← mul_assoc, ← mul_pow, one_div, ENNReal.inv_mul_cancel (by simp) (by simp), one_pow, one_mul]
      _ ≤ (1 / 4) ^ m * A := mul_le_mul_right h2 _
      _ = _ := mul_comm _ _
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hAt,
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat]
  exact h3

/-- At almost every point the functions `a ↦ T_a^λ g_m` converge uniformly on `E`. -/
theorem ae_tendstoUniformlyOn_coneOp {q : ℝ} (hq : 0 < q) {lam : ℝ} (hlam : 0 ≤ lam) {E : Set ℝ}
    (g : ℕ → 𝓢(Spacetime n, ℂ)) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (h : ∀ m, strongNorm q (maxOp lam E (g (m + 1) - g m)) ≤ K * (1 / 8) ^ m) :
    ∀ᵐ z, TendstoUniformlyOn (fun m a => coneOp lam a (g m) z)
      (fun a => limUnder atTop fun m => coneOp lam a (g m) z) atTop E := by
  filter_upwards [ae_geometric_of_strongNorm hq (fun m => measurable_maxOp lam E (g (m + 1) - g m)) hK h]
    with z hz
  obtain ⟨B, hB, hz⟩ := hz
  have h1 : ∀ a ∈ E, ∀ m, dist (coneOp lam a (g m) z) (coneOp lam a (g (m + 1)) z) ≤ B * (1 / 4) ^ m := by
    intro a ha m
    have h2 : ‖coneOp lam a (g (m + 1) - g m) z‖ₑ ≤ ENNReal.ofReal (B * (1 / 4) ^ m) :=
      (le_iSup₂ (f := fun b (_ : b ∈ E) => ‖coneOp lam b (g (m + 1) - g m) z‖ₑ) a ha).trans (hz m)
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity), coneOp_sub hlam] at h2
    rwa [dist_comm, dist_eq_norm]
  have h3 : ∀ a ∈ E, Tendsto (fun m => coneOp lam a (g m) z) atTop
      (𝓝 (limUnder atTop fun m => coneOp lam a (g m) z)) := fun a ha =>
    (cauchySeq_of_le_geometric (1 / 4) B (by norm_num) (h1 a ha)).tendsto_limUnder
  have h4 : Tendsto (fun m : ℕ => B * (1 / 4 : ℝ) ^ m / (1 - 1 / 4)) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
      (by norm_num)).const_mul B).div_const (1 - 1 / 4)
    simpa using this
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  filter_upwards [(tendsto_order.1 h4).2 ε hε] with m hm a ha
  rw [dist_comm]
  exact (dist_le_of_le_geometric_of_tendsto (1 / 4) B (by norm_num) (h1 a ha) (h3 a ha) m).trans_lt hm

/-- Fatou's lemma for the strong norm of a supremum over the apertures. -/
theorem strongNorm_iSup_le_of_tendsto {q : ℝ} (hq : 0 < q) {E : Set ℝ} {F : ℕ → ℝ → Spacetime n → ℂ}
    {U : ℝ → Spacetime n → ℂ} (hF : ∀ m, Measurable fun z => ⨆ a ∈ E, ‖F m a z‖ₑ)
    (h : ∀ᵐ z, ∀ a ∈ E, Tendsto (fun m => F m a z) atTop (𝓝 (U a z))) {R : ℕ → ℝ≥0∞} {L : ℝ≥0∞}
    (hR : Tendsto R atTop (𝓝 L)) (hb : ∀ m, strongNorm q (fun z => ⨆ a ∈ E, ‖F m a z‖ₑ) ≤ R m) :
    strongNorm q (fun z => ⨆ a ∈ E, ‖U a z‖ₑ) ≤ L := by
  rw [strongNorm, rpow_one_div_le_iff hq]
  have h1 : ∀ m, ∫⁻ z, (⨆ a ∈ E, ‖F m a z‖ₑ) ^ q ≤ R m ^ q := fun m => by
    have h2 := hb m
    rwa [strongNorm, rpow_one_div_le_iff hq] at h2
  have h2 : ∫⁻ z, (⨆ a ∈ E, ‖U a z‖ₑ) ^ q ≤
      ∫⁻ z, liminf (fun m => (⨆ a ∈ E, ‖F m a z‖ₑ) ^ q) atTop := by
    refine lintegral_mono_ae ?_
    filter_upwards [h] with z hz
    rw [← le_rpow_one_div_iff hq]
    refine iSup₂_le fun a ha => ?_
    rw [le_rpow_one_div_iff hq]
    have h3 : Tendsto (fun m => ‖F m a z‖ₑ ^ q) atTop (𝓝 (‖U a z‖ₑ ^ q)) :=
      (ENNReal.continuous_rpow_const.tendsto _).comp (hz a ha).enorm
    rw [← h3.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun m => ENNReal.rpow_le_rpow
      (le_iSup₂ (f := fun b (_ : b ∈ E) => ‖F m b z‖ₑ) a ha) hq.le)
  refine h2.trans ((lintegral_liminf_le fun m => (hF m).pow_const q).trans ?_)
  have h4 : Tendsto (fun m => R m ^ q) atTop (𝓝 (L ^ q)) :=
    (ENNReal.continuous_rpow_const.tendsto _).comp hR
  rw [← h4.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall h1)

/-- The same for the weak norm. -/
theorem weakNorm_iSup_le_of_tendsto {q : ℝ} (hq : 0 < q) {E : Set ℝ} {F : ℕ → ℝ → Spacetime n → ℂ}
    {U : ℝ → Spacetime n → ℂ}
    (h : ∀ᵐ z, ∀ a ∈ E, Tendsto (fun m => F m a z) atTop (𝓝 (U a z))) {R : ℕ → ℝ≥0∞} {L : ℝ≥0∞}
    (hR : Tendsto R atTop (𝓝 L)) (hb : ∀ m, weakNorm q (fun z => ⨆ a ∈ E, ‖F m a z‖ₑ) ≤ R m) :
    weakNorm q (fun z => ⨆ a ∈ E, ‖U a z‖ₑ) ≤ L := by
  refine iSup_le fun α => ?_
  rcases eq_or_ne α 0 with rfl | hα
  · simp
  have hα0 : (α : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hα
  have key : ∀ (v : ℝ≥0∞) (Q : ℝ≥0∞), α * v ^ (1 / q) ≤ Q ↔ v ≤ (Q / α) ^ q := fun v Q => by
    rw [← rpow_one_div_le_iff hq, ENNReal.le_div_iff_mul_le (Or.inl hα0) (Or.inl ENNReal.coe_ne_top),
      mul_comm]
  rw [key]
  set D : ℕ → Set (Spacetime n) := fun M => ⋂ m ≥ M, {z | (α : ℝ≥0∞) < ⨆ a ∈ E, ‖F m a z‖ₑ} with hD
  have hmono : Monotone D := fun M N hMN z hz => by
    simp only [hD, mem_iInter] at hz ⊢
    exact fun m hm => hz m (hMN.trans hm)
  have h1 : volume {z | (α : ℝ≥0∞) < ⨆ a ∈ E, ‖U a z‖ₑ} ≤ volume (⋃ M, D M) := by
    refine measure_mono_ae ?_
    filter_upwards [h] with z hz hz2
    have hz3 : (α : ℝ≥0∞) < ⨆ a ∈ E, ‖U a z‖ₑ := hz2
    simp only [lt_iSup_iff] at hz3
    obtain ⟨a, ha, hz4⟩ := hz3
    obtain ⟨M, hM⟩ := eventually_atTop.1 ((hz a ha).enorm.eventually (lt_mem_nhds hz4))
    refine mem_iUnion.2 ⟨M, mem_iInter₂.2 fun m hm => ?_⟩
    exact (hM m hm).trans_le (le_iSup₂ (f := fun b (_ : b ∈ E) => ‖F m b z‖ₑ) a ha)
  refine h1.trans ?_
  rw [hmono.measure_iUnion]
  refine iSup_le fun M => ?_
  rw [← key]
  refine ge_of_tendsto hR ?_
  filter_upwards [eventually_ge_atTop M] with m hm
  refine le_trans ?_ (hb m)
  refine le_trans ?_ (le_iSup (fun β : ℝ≥0 => (β : ℝ≥0∞) *
    volume {z | (β : ℝ≥0∞) < ⨆ a ∈ E, ‖F m a z‖ₑ} ^ (1 / q)) α)
  exact mul_le_mul_right (ENNReal.rpow_le_rpow (measure_mono (iInter₂_subset m hm)) (by positivity)) _

end ConeMultiplier
