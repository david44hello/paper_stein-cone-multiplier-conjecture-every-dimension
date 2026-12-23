/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Fefferman.Defs

/-!
# A bump whose projection to the positive frequencies does not vanish beside it
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.Wave
open scoped ENNReal NNReal SchwartzMap FourierTransform RealInnerProductSpace

section Aux

open scoped Real

/-- The factor `e^{2πi s (t - u)} e^{-ε s}` as one exponential. -/
private noncomputable def halfRate (ε t u : ℝ) : ℂ := ((-ε : ℝ) : ℂ) + ((2 * π * (t - u) : ℝ) : ℂ) * Complex.I

private theorem halfRate_re (ε t u : ℝ) : (halfRate ε t u).re = -ε := by
  simp [halfRate]

private theorem halfRate_im (ε t u : ℝ) : (halfRate ε t u).im = 2 * π * (t - u) := by
  simp [halfRate]

private theorem halfLine_eq_setIntegral (φ : 𝓢(ℝ, ℂ)) (t : ℝ) :
    halfLine φ t = ∫ s in Ioi (0 : ℝ), Complex.exp (((2 * π * (s * t) : ℝ) : ℂ) * Complex.I) * 𝓕 φ s := by
  rw [halfLine, Real.fourierInv_eq', ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  by_cases hs : 0 < s
  · simp [Set.indicator, hs, mul_comm s t]
  · simp [Set.indicator, hs]

private theorem integrable_kernel (φ : 𝓢(ℝ, ℂ)) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (Function.uncurry fun s u : ℝ => Complex.exp (halfRate ε t u * s) * φ u)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have h1 : Integrable (fun s : ℝ => Complex.exp (((-ε : ℝ) : ℂ) * s)) (volume.restrict (Ioi (0 : ℝ))) :=
    integrableOn_exp_mul_complex_Ioi (by simpa using hε) 0
  have h2 := h1.mul_prod (φ.integrable (μ := volume))
  have h3 := h2.bdd_mul (c := 1)
    (f := fun z : ℝ × ℝ => Complex.exp (((2 * π * (t - z.2) * z.1 : ℝ) : ℂ) * Complex.I))
    (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun z => (Complex.norm_exp_ofReal_mul_I _).le)
  refine h3.congr (Eventually.of_forall fun z => ?_)
  simp only [Function.uncurry, halfRate]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private theorem exp_mul_fourier (φ : 𝓢(ℝ, ℂ)) (ε t s : ℝ) :
    Complex.exp (((-ε * s : ℝ) : ℂ)) * (Complex.exp (((2 * π * (s * t) : ℝ) : ℂ) * Complex.I) * 𝓕 φ s) =
      ∫ u, Complex.exp (halfRate ε t u * s) * φ u := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul, ← mul_assoc, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [smul_eq_mul, halfRate]
  rw [← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private theorem regularized_eq (φ : 𝓢(ℝ, ℂ)) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ s in Ioi (0 : ℝ), Complex.exp (((-ε * s : ℝ) : ℂ)) *
        (Complex.exp (((2 * π * (s * t) : ℝ) : ℂ) * Complex.I) * 𝓕 φ s) =
      ∫ u, (-(halfRate ε t u)⁻¹) * φ u := by
  simp_rw [exp_mul_fourier]
  rw [integral_integral_swap (integrable_kernel φ t hε)]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only
  rw [integral_mul_const, integral_exp_mul_complex_Ioi (by rw [halfRate_re]; linarith)]
  simp [neg_div]

private theorem tendsto_eps : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem tendsto_regularized (φ : 𝓢(ℝ, ℂ)) (t : ℝ) :
    Tendsto (fun j : ℕ => ∫ s in Ioi (0 : ℝ), Complex.exp (((-(1 / ((j : ℝ) + 1)) * s : ℝ) : ℂ)) *
        (Complex.exp (((2 * π * (s * t) : ℝ) : ℂ) * Complex.I) * 𝓕 φ s)) atTop (𝓝 (halfLine φ t)) := by
  rw [halfLine_eq_setIntegral]
  refine tendsto_integral_of_dominated_convergence (fun s => ‖𝓕 φ s‖) (fun j => ?_)
    ((𝓕 φ).integrable.norm.integrableOn) (fun j => ?_) (Eventually.of_forall fun s => ?_)
  · exact Continuous.aestronglyMeasurable (by have := (𝓕 φ).continuous; fun_prop)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
    have hs' : (0 : ℝ) < s := hs
    have hj : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp, Complex.ofReal_re]
    refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
    nlinarith
  · have h1 : Tendsto (fun j : ℕ => Complex.exp (((-(1 / ((j : ℝ) + 1)) * s : ℝ) : ℂ))) atTop (𝓝 1) := by
      have h2 : Tendsto (fun j : ℕ => -(1 / ((j : ℝ) + 1)) * s) atTop (𝓝 0) := by
        simpa using (tendsto_eps.neg.mul_const s)
      have h3 := (Complex.continuous_exp.comp Complex.continuous_ofReal).tendsto (0 : ℝ)
      simpa [Function.comp_def] using h3.comp h2
    simpa using h1.mul_const (Complex.exp (((2 * π * (s * t) : ℝ) : ℂ) * Complex.I) * 𝓕 φ s)

private theorem one_le_norm_halfRate {ε t u : ℝ} (h : 1 ≤ u - t) : 1 ≤ ‖halfRate ε t u‖ := by
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  rw [halfRate_im, abs_mul, abs_of_pos Real.two_pi_pos, abs_sub_comm, abs_of_pos (by linarith)]
  nlinarith [Real.pi_gt_three]

private theorem tendsto_denominators (φ : 𝓢(ℝ, ℂ)) (t : ℝ) (hφ : ∀ u, φ u ≠ 0 → 1 ≤ u - t) :
    Tendsto (fun j : ℕ => ∫ u, (-(halfRate (1 / ((j : ℝ) + 1)) t u)⁻¹) * φ u) atTop
      (𝓝 (∫ u, (-(halfRate 0 t u)⁻¹) * φ u)) := by
  refine tendsto_integral_of_dominated_convergence (fun u => ‖φ u‖) (fun j => ?_)
    φ.integrable.norm (fun j => Eventually.of_forall fun u => ?_) (Eventually.of_forall fun u => ?_)
  · refine Measurable.aestronglyMeasurable ?_
    have := φ.continuous.measurable
    unfold halfRate
    fun_prop
  · by_cases hu : φ u = 0
    · simp [hu]
    · rw [norm_mul, norm_neg, norm_inv]
      exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le_norm_halfRate (hφ u hu)))
  · by_cases hu : φ u = 0
    · simp [hu]
    · refine Tendsto.mul_const _ (Tendsto.neg (Tendsto.inv₀ ?_ ?_))
      · unfold halfRate
        refine Tendsto.add_const _ ?_
        exact (Complex.continuous_ofReal.tendsto (-0 : ℝ)).comp tendsto_eps.neg
      · exact norm_pos_iff.1 (zero_lt_one.trans_le (one_le_norm_halfRate (hφ u hu)))

/-- Beside the support the projection is the Cauchy integral. -/
private theorem halfLine_eq_cauchy (φ : 𝓢(ℝ, ℂ)) (t : ℝ) (hφ : ∀ u, φ u ≠ 0 → 1 ≤ u - t) :
    halfLine φ t = ∫ u, (-(halfRate 0 t u)⁻¹) * φ u := by
  refine tendsto_nhds_unique (tendsto_regularized φ t) ?_
  refine (tendsto_denominators φ t hφ).congr fun j => ?_
  exact (regularized_eq φ t (by positivity)).symm

private theorem neg_inv_halfRate_zero (t u : ℝ) :
    -(halfRate 0 t u)⁻¹ = (2 * π * Complex.I)⁻¹ * (((u - t)⁻¹ : ℝ) : ℂ) := by
  have h : halfRate 0 t u = -(2 * π * Complex.I * ((u - t : ℝ) : ℂ)) := by
    simp only [halfRate]
    push_cast
    ring
  rw [h, inv_neg, neg_neg, mul_inv, Complex.ofReal_inv]

/-- The bump with centre `5/2`, radii `1/4` and `1/2`. -/
private noncomputable def bump : ContDiffBump (5 / 2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private theorem bump_support {u : ℝ} (hu : bump u ≠ 0) : u ∈ Icc (2 : ℝ) 3 := by
  have h : u ∈ Function.support bump := hu
  rw [bump.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at h
  have h1 : bump.rOut = 1 / 2 := rfl
  rw [h1] at h
  constructor <;> linarith [h.1, h.2]

private theorem bump_compact : HasCompactSupport fun u : ℝ => ((bump u : ℝ) : ℂ) :=
  bump.hasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero

private theorem bump_smooth : ContDiff ℝ (⊤ : ℕ∞) fun u : ℝ => ((bump u : ℝ) : ℂ) :=
  Complex.ofRealCLM.contDiff.comp bump.contDiff

private noncomputable def bumpS : 𝓢(ℝ, ℂ) := bump_compact.toSchwartzMap bump_smooth

private theorem bumpS_apply (u : ℝ) : bumpS u = ((bump u : ℝ) : ℂ) := rfl

private theorem bumpS_support {u : ℝ} (hu : bumpS u ≠ 0) : u ∈ Icc (2 : ℝ) 3 :=
  bump_support fun h => hu (by rw [bumpS_apply, h, Complex.ofReal_zero])

private theorem halfLine_bumpS {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    halfLine bumpS t = (2 * π * Complex.I)⁻¹ * ((∫ u, (u - t)⁻¹ * bump u : ℝ) : ℂ) := by
  rw [halfLine_eq_cauchy _ _ fun u hu => by linarith [(bumpS_support hu).1, ht.2], ← integral_complex_ofReal,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [neg_inv_halfRate_zero, bumpS_apply]
  push_cast
  ring

private theorem kernel_bounds {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    1 / 3 * bump u ≤ (u - t)⁻¹ * bump u ∧ (u - t)⁻¹ * bump u ≤ bump u := by
  by_cases hu : bump u = 0
  · simp [hu]
  · have h := bump_support hu
    have h1 : 1 ≤ u - t := by linarith [h.1, ht.2]
    have h3 : u - t ≤ 3 := by linarith [h.2, ht.1]
    constructor
    · refine mul_le_mul_of_nonneg_right ?_ bump.nonneg
      rw [one_div]
      exact inv_anti₀ (by linarith) h3
    · exact mul_le_of_le_one_left bump.nonneg (inv_le_one_of_one_le₀ h1)

private theorem integrable_kernel_bump {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Integrable fun u : ℝ => (u - t)⁻¹ * bump u := by
  refine (bump.integrable (μ := volume)).mono' ?_ (Eventually.of_forall fun u => ?_)
  · have := bump.continuous.measurable
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · have h := kernel_bounds (u := u) ht
    rw [Real.norm_of_nonneg (le_trans (mul_nonneg (by norm_num) bump.nonneg) h.1)]
    exact h.2

private theorem integral_kernel_ge {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    1 / 3 * ∫ u, bump u ≤ ∫ u, (u - t)⁻¹ * bump u := by
  rw [← integral_const_mul]
  exact integral_mono ((bump.integrable (μ := volume)).const_mul _) (integrable_kernel_bump ht)
    fun u => (kernel_bounds ht).1

private theorem norm_two_pi_I_inv : ‖(2 * π * Complex.I : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
  simp [abs_of_pos Real.pi_pos]

end Aux

theorem exists_halfLine_bump : ∃ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ ∧ (∀ t, φ t ≠ 0 → t ∈ Icc (2 : ℝ) 3) ∧
    (∀ t, ‖φ t‖ ≤ 1) ∧ ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc (0 : ℝ) 1, c ≤ ‖halfLine φ t‖ := by
  have hpos : 0 < ∫ u, bump u := bump.integral_pos
  refine ⟨bumpS, bump_compact, fun t => bumpS_support, fun t => ?_,
    (2 * Real.pi)⁻¹ * (1 / 3 * ∫ u, bump u), by positivity, fun t ht => ?_⟩
  · rw [bumpS_apply, Complex.norm_real, Real.norm_of_nonneg bump.nonneg]
    exact bump.le_one
  · have h := integral_kernel_ge ht
    rw [halfLine_bumpS ht, norm_mul, norm_two_pi_I_inv, Complex.norm_real,
      Real.norm_of_nonneg (le_trans (by positivity) h)]
    exact mul_le_mul_of_nonneg_left h (by positivity)

end ConeMultiplier
