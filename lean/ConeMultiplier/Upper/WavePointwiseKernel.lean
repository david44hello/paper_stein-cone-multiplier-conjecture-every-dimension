/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Upper.WavePointwiseAmplitude

/-!
# The kernel of a shell in the variables `r` and `η`, with uniform decay
-/

@[expose] public section

namespace ConeMultiplier

namespace WaveRep

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open OAI.Analysis.Fourier.LocalSmoothing
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

/-- The Fourier transform in `y`. -/
noncomputable def partialHat (A : ℝ × ℝ → ℂ) (τ η : ℝ) : ℂ := 𝓕 (fun y : ℝ => A (τ, y)) η

/-- The kernel `∫ e^{2πirτ} B(τ, η) dτ`. -/
noncomputable def waveKernel (A : ℝ × ℝ → ℂ) (r η : ℝ) : ℂ :=
  ∫ τ : ℝ, phase (r * τ) * partialHat A τ η

theorem partialHat_eq (A : ℝ × ℝ → ℂ) (τ η : ℝ) :
    partialHat A τ η = ∫ y : ℝ, phase (-(y * η)) * A (τ, y) :=
  fourier_real_phase _ _

theorem stronglyMeasurable_partialHat {A : ℝ × ℝ → ℂ} (hA : Continuous A) :
    StronglyMeasurable fun q : ℝ × ℝ => partialHat A q.1 q.2 := by
  simp only [partialHat_eq]
  have h : Continuous fun z : (ℝ × ℝ) × ℝ => phase (-(z.2 * z.1.2)) * A (z.1.1, z.2) :=
    (continuous_phase.comp (by fun_prop)).mul (hA.comp (by fun_prop))
  exact h.stronglyMeasurable.integral_prod_right'

theorem phase_eq_exp (s : ℝ) : phase s = Complex.exp (Complex.I * ((2 * Real.pi * s : ℝ) : ℂ)) := by
  rw [phase, mul_comm]

theorem two_pi_ge_one : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]

/-- The decay of `B(τ, η)` in `η`, for one symbol. -/
theorem partialHat_bound {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (p : ℝ × ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ η : ℝ, ‖partialHat (fun z => amp φ (p, z)) τ η‖ ≤
      (Icc (1 / 2 : ℝ) 2).indicator (fun _ => C) τ * (1 + ‖η‖) ^ (-((2 : ℕ) : ℝ)) := by
  have hsm : ContDiff ℝ ∞ (fun q : ℝ × ℝ => amp φ (p, q)) :=
    (contDiff_amp hφ).comp (contDiff_const.prodMk contDiff_id)
  have hsupp : tsupport (fun q : ℝ × ℝ => amp φ (p, q)) ⊆ univ ×ˢ Icc (0 : ℝ) 14 := by
    refine closure_minimal (fun q hq => ⟨trivial, ?_⟩) (isClosed_univ.prod isClosed_Icc)
    exact (tsupport_amp φ (subset_tsupport _ (show amp φ (p, q) ≠ 0 from hq))).2.2
  obtain ⟨C, hC, h⟩ := uniform_fourier_integral_polynomial_decay (μ := (volume : Measure ℝ))
    (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 2)) (isCompact_Icc (a := (0 : ℝ)) (b := 14)) hsm hsupp 2
  refine ⟨C, hC, fun τ η => ?_⟩
  by_cases hτ : τ ∈ Icc (1 / 2 : ℝ) 2
  · rw [indicator_of_mem hτ]
    have h1 := h τ hτ (-(2 * Real.pi * η))
    have h2 : partialHat (fun z => amp φ (p, z)) τ η = ∫ y : ℝ, Complex.exp (Complex.I *
        (inner ℝ (-(2 * Real.pi * η)) y : ℂ)) * amp φ (p, (τ, y)) := by
      rw [partialHat_eq]
      refine integral_congr_ae (.of_forall fun y => ?_)
      have h3 : inner ℝ (-(2 * Real.pi * η)) y = 2 * Real.pi * (-(y * η)) := by
        simp only [RCLike.inner_apply, conj_trivial]
        ring
      simp only [phase_eq_exp, h3]
    rw [h2]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC)
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by simp)
    rw [norm_neg, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    nlinarith [norm_nonneg η, two_pi_ge_one]
  · rw [indicator_of_notMem hτ, zero_mul, partialHat_eq]
    simp only [amp_eq_zero_left φ p hτ, mul_zero, integral_zero, norm_zero, le_refl]

theorem integrable_amp_slice {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (p : ℝ × ℝ) :
    Integrable fun z : ℝ × ℝ => amp φ (p, z) := by
  refine (continuous_amp_slice hφ p).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc (a := (1 / 2 : ℝ)) (b := 2)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 14)))
    fun z hz => ?_
  exact (tsupport_amp φ (subset_tsupport _ (show amp φ (p, z) ≠ 0 from hz))).2

theorem integrable_amp_line {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (p : ℝ × ℝ) (τ : ℝ) :
    Integrable fun y : ℝ => amp φ (p, (τ, y)) := by
  refine ((continuous_amp_slice hφ p).comp (by fun_prop :
    Continuous fun y : ℝ => (τ, y))).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 14))
    fun y hy => ?_
  exact (tsupport_amp φ (subset_tsupport _ (show amp φ (p, (τ, y)) ≠ 0 from hy))).2.2

/-- The kernel as an integral over the plane. -/
theorem waveKernel_eq_plane {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (p : ℝ × ℝ) (r η : ℝ) :
    waveKernel (fun z => amp φ (p, z)) r η =
      ∫ z : ℝ × ℝ, phase (r * z.1 - z.2 * η) * amp φ (p, z) := by
  have hi : Integrable (fun z : ℝ × ℝ => phase (r * z.1 - z.2 * η) * amp φ (p, z))
      ((volume : Measure ℝ).prod volume) := by
    refine (integrable_amp_slice hφ p).mono ((continuous_phase.comp (by fun_prop)).mul
      (continuous_amp_slice hφ p)).aestronglyMeasurable (.of_forall fun z => ?_)
    rw [norm_mul, norm_phase, one_mul]
  rw [Measure.volume_eq_prod, integral_prod _ hi, waveKernel]
  refine integral_congr_ae (.of_forall fun τ => ?_)
  simp only
  rw [partialHat_eq, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only
  rw [sub_eq_add_neg, phase_add]
  ring

theorem rpow_split {A r η : ℝ} (hr : |r| ≤ A) (hη : |η| ≤ A) (m : ℕ) :
    (1 + A) ^ (-((m + 8 : ℕ) : ℝ)) ≤ ((1 + |r|) ^ 4)⁻¹ * ((1 + |η|) ^ (m + 4))⁻¹ := by
  have hA : 0 ≤ A := (abs_nonneg r).trans hr
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← mul_inv]
  refine inv_anti₀ (by positivity) ?_
  rw [show m + 8 = 4 + (m + 4) by ring, pow_add (1 + A)]
  gcongr

/-- The uniform decay of the kernel. -/
theorem waveKernel_bound {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ Icc (1 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1, ∀ r η : ℝ,
      ‖waveKernel (fun z => amp φ (p, z)) r η‖ ≤
        C * (((1 + |r|) ^ 4)⁻¹ * ((1 + |η|) ^ (m + 4))⁻¹) := by
  let L := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
  have hsm : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × WithLp 2 (ℝ × ℝ) => amp φ (q.1, L q.2)) :=
    (contDiff_amp hφ).comp (contDiff_fst.prodMk (L.contDiff.comp contDiff_snd))
  set S : Set (WithLp 2 (ℝ × ℝ)) := L ⁻¹' (Icc (1 / 2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 14) with hS
  have hSc : IsCompact S := L.toHomeomorph.isCompact_preimage.2 (isCompact_Icc.prod isCompact_Icc)
  have hsupp : tsupport (fun q : (ℝ × ℝ) × WithLp 2 (ℝ × ℝ) => amp φ (q.1, L q.2)) ⊆
      univ ×ˢ S := by
    refine closure_minimal (fun q hq => ⟨trivial, ?_⟩) (isClosed_univ.prod hSc.isClosed)
    exact (tsupport_amp φ (subset_tsupport _ (show amp φ (q.1, L q.2) ≠ 0 from hq))).2
  obtain ⟨C, hC, h⟩ := uniform_fourier_integral_polynomial_decay
    (μ := (volume : Measure (WithLp 2 (ℝ × ℝ))))
    ((isCompact_Icc (a := (1 : ℝ)) (b := 2)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
    hSc hsm hsupp (m + 8)
  refine ⟨C, hC, fun p hp r η => ?_⟩
  set X : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (2 * Real.pi * r, -(2 * Real.pi * η)) with hX
  have h1 := h p hp X
  have h2 : waveKernel (fun z => amp φ (p, z)) r η = ∫ w : WithLp 2 (ℝ × ℝ),
      Complex.exp (Complex.I * (inner ℝ X w : ℂ)) * amp φ (p, L w) := by
    rw [waveKernel_eq_plane hφ, ← (WithLp.volume_preserving_ofLp ℝ ℝ).integral_comp
      (MeasurableEquiv.toLp 2 (ℝ × ℝ)).symm.measurableEmbedding]
    refine integral_congr_ae (.of_forall fun w => ?_)
    have h3 : inner ℝ X w = 2 * Real.pi * (r * (WithLp.ofLp w).1 - (WithLp.ofLp w).2 * η) := by
      rw [WithLp.prod_inner_apply]
      simp only [hX, RCLike.inner_apply, conj_trivial]
      ring
    simp only [phase_eq_exp, h3]
    rfl
  rw [h2]
  refine h1.trans (mul_le_mul_of_nonneg_left (rpow_split ?_ ?_ m) hC)
  · refine le_trans ?_ (WithLp.norm_fst_le ℝ X)
    change |r| ≤ ‖2 * Real.pi * r‖
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi), Real.norm_eq_abs]
    nlinarith [abs_nonneg r, two_pi_ge_one]
  · refine le_trans ?_ (WithLp.norm_snd_le ℝ X)
    change |η| ≤ ‖-(2 * Real.pi * η)‖
    rw [norm_neg, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi), Real.norm_eq_abs]
    nlinarith [abs_nonneg η, two_pi_ge_one]

/-- Fourier inversion in `y`. -/
theorem amp_inversion {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (p : ℝ × ℝ) (τ y : ℝ) :
    ∫ η : ℝ, phase (η * y) * partialHat (fun z => amp φ (p, z)) τ η = amp φ (p, (τ, y)) := by
  obtain ⟨C, hC, h⟩ := partialHat_bound hφ p
  have h1 : Integrable (𝓕 fun y : ℝ => amp φ (p, (τ, y))) := by
    refine Integrable.mono' ((integrable_one_add_norm (E := ℝ) (μ := volume)
      (r := ((2 : ℕ) : ℝ)) (by simp)).const_mul
        ((Icc (1 / 2 : ℝ) 2).indicator (fun _ => C) τ)) ?_ (.of_forall fun η => h τ η)
    exact ((stronglyMeasurable_partialHat (continuous_amp_slice hφ p)).comp_measurable
      (by fun_prop : Measurable fun η : ℝ => (τ, η))).aestronglyMeasurable
  have h2 := congrFun (((continuous_amp_slice hφ p).comp (by fun_prop :
    Continuous fun y : ℝ => (τ, y))).fourierInv_fourier_eq (integrable_amp_line hφ p τ) h1) y
  rw [fourierInv_real_phase] at h2
  exact h2

end WaveRep

end ConeMultiplier
