/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Upper.JoinTime

/-!
# One octave of apertures: sums and limits of symbols, norms of suprema
-/

@[expose] public section

namespace ConeMultiplier.Octave

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

variable {d : ℕ}

/-! ### Sums and limits of symbols -/

theorem integrable_fourier (f : 𝓢(Space d, ℂ)) : Integrable (𝓕 (f : Space d → ℂ)) := by
  rw [← SchwartzMap.fourier_coe]
  exact (𝓕 f).integrable

theorem integrable_symbol {m : Space d → ℂ} (hm : Measurable m) {M : ℝ} (hM : ∀ w, ‖m w‖ ≤ M)
    (f : 𝓢(Space d, ℂ)) : Integrable fun w => m w * 𝓕 (f : Space d → ℂ) w :=
  (integrable_fourier f).bdd_mul hm.aestronglyMeasurable (Eventually.of_forall hM)

theorem symbolOp_const_mul (c : ℂ) (m : Space d → ℂ) (f : Space d → ℂ) (z : Space d) :
    symbolOp (fun w => c * m w) f z = c * symbolOp m f z := by
  rw [symbolOp, symbolOp, Real.fourierInv_eq, Real.fourierInv_eq, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [Circle.smul_def, smul_eq_mul]
  ring

theorem symbolOp_sum {ι : Type*} (s : Finset ι) {m : ι → Space d → ℂ}
    (hm : ∀ i ∈ s, Measurable (m i)) (hM : ∀ i ∈ s, ∃ M, ∀ w, ‖m i w‖ ≤ M) (f : 𝓢(Space d, ℂ))
    (z : Space d) :
    symbolOp (fun w => ∑ i ∈ s, m i w) f z = ∑ i ∈ s, symbolOp (m i) f z := by
  classical
  have hint : ∀ i ∈ s, Integrable fun w => m i w * 𝓕 (f : Space d → ℂ) w := fun i hi => by
    obtain ⟨M, hM'⟩ := hM i hi
    exact integrable_symbol (hm i hi) hM' f
  clear hm hM
  induction s using Finset.induction_on with
  | empty => simp [symbolOp, Real.fourierInv_eq]
  | insert i s hi ih =>
    have h1 := fun j hj => hint j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, ← ih h1, symbolOp, symbolOp, symbolOp,
      ← fourierInv_add_of_integrable (hint i (Finset.mem_insert_self i s)) ?_]
    · refine congrFun (congrArg _ (funext fun w => ?_)) z
      rw [Finset.sum_insert hi, add_mul]
    · simp only [Finset.sum_mul]
      exact integrable_finsetSum s h1

/-- Dominated convergence for the operators with bounded symbols. -/
theorem tendsto_symbolOp {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {m : ι → Space d → ℂ}
    {m₀ : Space d → ℂ} {M : ℝ} (hm : ∀ i, Measurable (m i)) (hM : ∀ i w, ‖m i w‖ ≤ M)
    (h : ∀ᵐ w, Tendsto (fun i => m i w) l (𝓝 (m₀ w))) (f : 𝓢(Space d, ℂ)) (z : Space d) :
    Tendsto (fun i => symbolOp (m i) f z) l (𝓝 (symbolOp m₀ f z)) := by
  simp only [symbolOp, Real.fourierInv_eq]
  have hch : Continuous fun w : Space d => Real.fourierChar (inner ℝ w z) :=
    Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun w => M * ‖𝓕 (f : Space d → ℂ) w‖) ?_ ?_ ((integrable_fourier f).norm.const_mul M) ?_
  · exact Eventually.of_forall fun i => hch.aestronglyMeasurable.smul
      ((hm i).aestronglyMeasurable.mul (integrable_fourier f).aestronglyMeasurable)
  · refine Eventually.of_forall fun i => Eventually.of_forall fun w => ?_
    rw [Circle.norm_smul, norm_mul]
    exact mul_le_mul_of_nonneg_right (hM i w) (norm_nonneg _)
  · filter_upwards [h] with w hw
    exact (hw.mul_const _).const_smul _

/-! ### Norms of suprema -/

section Norms

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ}

theorem lpNorm_mono (hp : 0 < p) {g h : X → ℝ≥0∞} (hgh : ∀ x, g x ≤ h x) :
    lpNorm p g μ ≤ lpNorm p h μ :=
  ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow (hgh x) hp.le) (by positivity)

theorem lpNorm_rpow (hp : 0 < p) (g : X → ℝ≥0∞) : lpNorm p g μ ^ p = ∫⁻ x, g x ^ p ∂μ := by
  rw [lpNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

theorem lpNorm_const_mul (hp : 0 < p) {c : ℝ≥0∞} (hc : c ≠ ⊤) (g : X → ℝ≥0∞) :
    lpNorm p (fun x => c * g x) μ = c * lpNorm p g μ := by
  simp only [lpNorm, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le hc),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne',
    ENNReal.rpow_one]

/-- Fatou's lemma for the maximal functions of a convergent family. -/
theorem lpNorm_sup_le_of_tendsto (hp : 0 < p) {ι : Type*} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] (A : Finset ℝ) {F : ι → ℝ → X → ℂ} {G : ℝ → X → ℂ}
    (hF : ∀ i a, Measurable (F i a)) (h : ∀ a ∈ A, ∀ x, Tendsto (fun i => F i a x) l (𝓝 (G a x)))
    {B : ℝ≥0∞} (hB : ∀ i, lpNorm p (fun x => ⨆ a ∈ A, ‖F i a x‖ₑ) μ ≤ B) :
    lpNorm p (fun x => ⨆ a ∈ A, ‖G a x‖ₑ) μ ≤ B := by
  refine lpNorm_le_of_rpow hp ?_
  set S : ι → X → ℝ≥0∞ := fun i x => ⨆ a ∈ A, ‖F i a x‖ₑ with hS
  have hSm : ∀ i, Measurable (S i) := fun i => measurable_finsetSup A fun a => (hF i a).enorm
  have h1 : ∀ x, (⨆ a ∈ A, ‖G a x‖ₑ) ≤ liminf (fun i => S i x) l := fun x => by
    refine iSup₂_le fun a ha => ?_
    rw [← (h a ha x).enorm.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun i =>
      le_iSup₂ (f := fun a (_ : a ∈ A) => ‖F i a x‖ₑ) a ha)
  have h2 : ∀ x, (liminf (fun i => S i x) l) ^ p = liminf (fun i => S i x ^ p) l := fun x =>
    (ENNReal.orderIsoRpow p hp).liminf_apply
  calc _ ≤ ∫⁻ x, liminf (fun i => S i x ^ p) l ∂μ :=
        lintegral_mono fun x => (ENNReal.rpow_le_rpow (h1 x) hp.le).trans_eq (h2 x)
    _ ≤ liminf (fun i => ∫⁻ x, S i x ^ p ∂μ) l := lintegral_liminf_le fun i => (hSm i).pow_const p
    _ ≤ liminf (fun _ : ι => B ^ p) l := by
        refine liminf_le_liminf (Eventually.of_forall fun i => ?_)
        rw [← lpNorm_rpow hp]
        exact ENNReal.rpow_le_rpow (hB i) hp.le
    _ = B ^ p := liminf_const _

theorem lpNorm_sup_add_le (hp : 1 ≤ p) (A : Finset ℝ) {u v : ℝ → X → ℂ}
    (hu : ∀ a, Measurable (u a)) (hv : ∀ a, Measurable (v a)) :
    lpNorm p (fun x => ⨆ a ∈ A, ‖u a x + v a x‖ₑ) μ ≤
      lpNorm p (fun x => ⨆ a ∈ A, ‖u a x‖ₑ) μ + lpNorm p (fun x => ⨆ a ∈ A, ‖v a x‖ₑ) μ := by
  have hp0 : 0 < p := by linarith
  refine (lpNorm_mono hp0 (h := (fun x => ⨆ a ∈ A, ‖u a x‖ₑ) + fun x => ⨆ a ∈ A, ‖v a x‖ₑ)
    fun x => ?_).trans (ENNReal.lintegral_Lp_add_le
      (measurable_finsetSup A fun a => (hu a).enorm).aemeasurable
      (measurable_finsetSup A fun a => (hv a).enorm).aemeasurable hp)
  refine iSup₂_le fun a ha => (enorm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact le_iSup₂ (f := fun a (_ : a ∈ A) => ‖u a x‖ₑ) a ha
  · exact le_iSup₂ (f := fun a (_ : a ∈ A) => ‖v a x‖ₑ) a ha

theorem lpNorm_sup_sum_le (hp : 1 ≤ p) (A : Finset ℝ) {u : ℝ → X → ℂ} {v : ℕ → ℝ → X → ℂ}
    (hu : ∀ a, Measurable (u a)) (hv : ∀ j a, Measurable (v j a)) (N : ℕ) :
    lpNorm p (fun x => ⨆ a ∈ A, ‖u a x + ∑ j ∈ Finset.range N, v j a x‖ₑ) μ ≤
      lpNorm p (fun x => ⨆ a ∈ A, ‖u a x‖ₑ) μ +
        ∑ j ∈ Finset.range N, lpNorm p (fun x => ⨆ a ∈ A, ‖v j a x‖ₑ) μ := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [Finset.sum_range_succ, ← add_assoc]
    refine (lpNorm_sup_add_le hp A (u := fun a x => u a x + ∑ j ∈ Finset.range N, v j a x)
      (fun a => (hu a).add (Finset.measurable_sum _ fun j _ => hv j a)) (hv N)).trans ?_
    gcongr

theorem lpNorm_sup_const_mul (hp : 0 < p) (A : Finset ℝ) (c : ℂ) (v : ℝ → X → ℂ) :
    lpNorm p (fun x => ⨆ a ∈ A, ‖c * v a x‖ₑ) μ = ‖c‖ₑ * lpNorm p (fun x => ⨆ a ∈ A, ‖v a x‖ₑ) μ := by
  rw [← lpNorm_const_mul hp enorm_ne_top]
  simp only [enorm_mul, ENNReal.mul_iSup]

end Norms

end ConeMultiplier.Octave
