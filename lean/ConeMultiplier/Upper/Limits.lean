/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Upper.Family
public import ConeMultiplier.Upper.JoinTime

/-!
# Limits of symbols, and the `L^p` norm of suprema

Bounds for finite sums of pieces of a symbol pass to the full symbol: the operators converge at
every point by dominated convergence, and the norms by Fatou's lemma.
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

theorem continuous_char {d : ℕ} (z : Space d) :
    Continuous fun w : Space d => Real.fourierChar (inner ℝ w z) :=
  Real.continuous_fourierChar.comp (Continuous.inner continuous_id continuous_const)

/-- If uniformly bounded symbols converge almost everywhere, then the operators converge at every
point. -/
theorem tendsto_symbolOp {d : ℕ} {m : ℕ → Space d → ℂ} {m₀ : Space d → ℂ} {B : ℝ}
    (hm : ∀ i, AEStronglyMeasurable (m i) volume) (hB : ∀ i w, ‖m i w‖ ≤ B)
    (h : ∀ᵐ w, Tendsto (fun i => m i w) atTop (𝓝 (m₀ w))) (f : 𝓢(Space d, ℂ)) (z : Space d) :
    Tendsto (fun i => symbolOp (m i) f z) atTop (𝓝 (symbolOp m₀ f z)) := by
  simp only [symbolOp, Real.fourierInv_eq]
  have hf : Integrable (𝓕 (f : Space d → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 f).integrable
  refine tendsto_integral_filter_of_dominated_convergence (fun w => B * ‖𝓕 (f : Space d → ℂ) w‖)
    (Eventually.of_forall fun i => ?_) (Eventually.of_forall fun i => Eventually.of_forall fun w => ?_)
    (hf.norm.const_mul B) ?_
  · refine AEStronglyMeasurable.smul ?_ ((hm i).mul hf.aestronglyMeasurable)
    exact (continuous_subtype_val.comp (continuous_char z)).aestronglyMeasurable
  · rw [Circle.norm_smul, norm_mul]
    exact mul_le_mul_of_nonneg_right (hB i w) (norm_nonneg _)
  · filter_upwards [h] with w hw
    exact (hw.mul_const _).const_smul _

/-- The operator with a finite sum of bounded symbols. -/
theorem symbolOp_sum {d : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℂ) {m : ι → Space d → ℂ}
    (hm : ∀ i ∈ s, AEStronglyMeasurable (m i) volume) (hB : ∀ i ∈ s, ∃ B : ℝ, ∀ w, ‖m i w‖ ≤ B)
    (f : 𝓢(Space d, ℂ)) (z : Space d) :
    symbolOp (fun w => ∑ i ∈ s, c i * m i w) f z = ∑ i ∈ s, c i * symbolOp (m i) f z := by
  have hf : Integrable (𝓕 (f : Space d → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 f).integrable
  have hi : ∀ i ∈ s, Integrable fun w => Real.fourierChar (inner ℝ w z) • (m i w * 𝓕 (f : Space d → ℂ) w) := by
    intro i hi
    obtain ⟨B, hB⟩ := hB i hi
    have h1 : Integrable fun w => m i w * 𝓕 (f : Space d → ℂ) w :=
      hf.bdd_mul (hm i hi) (Eventually.of_forall hB)
    exact h1.congr' ((continuous_char z).aestronglyMeasurable.smul h1.aestronglyMeasurable)
      (Eventually.of_forall fun w => (Circle.norm_smul _ _).symm)
  simp only [symbolOp, Real.fourierInv_eq]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum s fun i hs => (hi i hs).const_mul (c i)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [Finset.sum_mul, Finset.smul_sum, Circle.smul_def, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

section Norm

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ}

theorem lpNorm_mono (hp : 0 ≤ p) {g h : X → ℝ≥0∞} (hgh : ∀ x, g x ≤ h x) :
    lpNorm p g μ ≤ lpNorm p h μ :=
  ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow (hgh x) hp) (by positivity)

theorem lpNorm_add_le (hp : 1 ≤ p) {g h : X → ℝ≥0∞} (hg : AEMeasurable g μ) (hh : AEMeasurable h μ) :
    lpNorm p (fun x => g x + h x) μ ≤ lpNorm p g μ + lpNorm p h μ :=
  ENNReal.lintegral_Lp_add_le hg hh hp

theorem lpNorm_zero (hp : 0 < p) : lpNorm p (fun _ : X => (0 : ℝ≥0∞)) μ = 0 := by
  simp [lpNorm, ENNReal.zero_rpow_of_pos hp, hp]

theorem lpNorm_sum_le (hp : 1 ≤ p) {ι : Type*} (s : Finset ι) {g : ι → X → ℝ≥0∞}
    (hg : ∀ i ∈ s, AEMeasurable (g i) μ) :
    lpNorm p (fun x => ∑ i ∈ s, g i x) μ ≤ ∑ i ∈ s, lpNorm p (g i) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lpNorm_zero (lt_of_lt_of_le one_pos hp)]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    refine (lpNorm_add_le hp (hg i (Finset.mem_insert_self _ _))
      (Finset.aemeasurable_fun_sum _ fun j hj => hg j (Finset.mem_insert_of_mem hj))).trans ?_
    gcongr
    exact ih fun j hj => hg j (Finset.mem_insert_of_mem hj)

theorem lpNorm_const_mul (hp : 0 < p) (c : ℝ≥0∞) {g : X → ℝ≥0∞} (hg : AEMeasurable g μ) :
    lpNorm p (fun x => c * g x) μ = c * lpNorm p g μ := by
  simp only [lpNorm, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [lintegral_const_mul'' _ (hg.pow_const p), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

theorem lpNorm_rpow (hp : 0 < p) (g : X → ℝ≥0∞) : lpNorm p g μ ^ p = ∫⁻ x, g x ^ p ∂μ := by
  rw [lpNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

theorem eLpNorm_eq_lpNorm_enorm (hp : 0 < p) {g : X → ℂ} (hg : AEStronglyMeasurable g μ) :
    eLpNorm g (ENNReal.ofReal p) μ = lpNorm p (fun x => ‖g x‖ₑ) μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top hg,
    ENNReal.toReal_ofReal hp.le, lpNorm]

/-- **Fatou** for suprema over a finite set. -/
theorem lpNorm_iSup_le_of_tendsto {κ : Type*} (hp : 0 < p) {F : ℕ → κ → X → ℂ} {F₀ : κ → X → ℂ}
    (A : Finset κ) (hF : ∀ M, ∀ a ∈ A, Measurable (F M a))
    (h : ∀ a ∈ A, ∀ x, Tendsto (fun M => F M a x) atTop (𝓝 (F₀ a x))) {K : ℝ≥0∞}
    (hK : ∀ M, lpNorm p (fun x => ⨆ a ∈ A, ‖F M a x‖ₑ) μ ≤ K) :
    lpNorm p (fun x => ⨆ a ∈ A, ‖F₀ a x‖ₑ) μ ≤ K := by
  refine lpNorm_le_of_rpow hp ?_
  have h1 : ∀ x, (⨆ a ∈ A, ‖F₀ a x‖ₑ) ^ p ≤ liminf (fun M => (⨆ a ∈ A, ‖F M a x‖ₑ) ^ p) atTop := by
    intro x
    have h2 : (⨆ a ∈ A, ‖F₀ a x‖ₑ) ≤ liminf (fun M => ⨆ a ∈ A, ‖F M a x‖ₑ) atTop := by
      refine iSup₂_le fun a ha => ?_
      rw [← ((h a ha x).enorm).liminf_eq]
      exact liminf_le_liminf (Eventually.of_forall fun M =>
        le_iSup₂ (f := fun a (_ : a ∈ A) => ‖F M a x‖ₑ) a ha)
    refine (ENNReal.rpow_le_rpow h2 hp.le).trans (le_of_eq ?_)
    exact (ENNReal.orderIsoRpow p hp).liminf_apply
  calc ∫⁻ x, (⨆ a ∈ A, ‖F₀ a x‖ₑ) ^ p ∂μ
      ≤ ∫⁻ x, liminf (fun M => (⨆ a ∈ A, ‖F M a x‖ₑ) ^ p) atTop ∂μ := lintegral_mono h1
    _ ≤ liminf (fun M => ∫⁻ x, (⨆ a ∈ A, ‖F M a x‖ₑ) ^ p ∂μ) atTop :=
        lintegral_liminf_le fun M => (Measurable.biSup _ A.countable_toSet
          fun a ha => (hF M a ha).enorm).pow_const p
    _ ≤ K ^ p := by
        refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
        obtain ⟨M, hM⟩ := hb.exists
        refine hM.trans ?_
        rw [← lpNorm_rpow hp]
        exact ENNReal.rpow_le_rpow (hK M) hp.le

end Norm

end ConeMultiplier
