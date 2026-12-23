/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Many.ShellKernelDeriv
public import ConeMultiplier.Many.ShellKernelRadial

/-!
# The size of the kernel of one shell
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set Metric
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

private theorem shellKernel_profile_compact {φ : ℝ → ℝ}
    (hs : ∀ y, φ y ≠ 0 → 1 / 2 < y ∧ y < 2) :
    HasCompactSupport φ := by
  have hsub : Function.support φ ⊆ Icc (1 / 2 : ℝ) 2 := by
    intro y hy
    exact ⟨(hs y hy).1.le, (hs y hy).2.le⟩
  change IsCompact (closure (Function.support φ))
  exact (isCompact_Icc : IsCompact (Icc (1 / 2 : ℝ) 2)).of_isClosed_subset
    isClosed_closure (closure_minimal hsub isClosed_Icc)

private theorem shellKernel_profile_zero_nonpos {φ : ℝ → ℝ}
    (hs : ∀ y, φ y ≠ 0 → 1 / 2 < y ∧ y < 2) :
    ∀ y, y ≤ 0 → φ y = 0 := by
  intro y hy
  by_contra hne
  have hpos := (hs y hne).1
  linarith

private theorem shellKernel_profile_smooth {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (R : ℝ) :
    ContDiff ℝ ∞ (shellProfile φ R) := by
  exact hφ.comp (contDiff_const.mul contDiff_id)

private theorem shellKernel_scaled_zero_nonpos {φ : ℝ → ℝ}
    (hs : ∀ y, y ≤ 0 → φ y = 0) {R : ℝ} (hR : 0 ≤ R) :
    ∀ y, y ≤ 0 → shellProfile φ R y = 0 := by
  intro y hy
  exact hs (R * y) (mul_nonpos_of_nonneg_of_nonpos hR hy)

private theorem shellKernel_time_support {τ : ℝ}
    (hτ : timeCut τ + timeCut (-τ) ≠ 0) :
    1 / 2 < |τ| ∧ |τ| < 2 := by
  by_cases hp : timeCut τ = 0
  · have hm : timeCut (-τ) ≠ 0 := by
      intro hm
      exact hτ (by simp [hp, hm])
    have ht : 1 / 2 < -τ ∧ -τ < 2 :=
      positiveDyadicPower_support
        (show positiveDyadicPower 0 (-τ) ≠ 0 from hm)
    have hneg : τ < 0 := by
      linarith [ht.1]
    simpa only [abs_of_neg hneg] using ht
  · have ht : 1 / 2 < τ ∧ τ < 2 :=
      positiveDyadicPower_support
        (show positiveDyadicPower 0 τ ≠ 0 from hp)
    have hnonneg : 0 ≤ τ := by
      linarith [ht.1]
    simpa only [abs_of_nonneg hnonneg] using ht

private theorem shellKernel_symbol_support {n : ℕ} {φ : ℝ → ℝ}
    (hs : ∀ y, φ y ≠ 0 → 1 / 2 < y ∧ y < 2)
    {R a : ℝ} (hR : 0 < R) {w : Spacetime n}
    (hw : coneFamily (shellProfile φ R) a w ≠ 0) :
    (1 / 2 < |temporal w| ∧ |temporal w| < 2) ∧
      (1 / 2 : ℝ) / R < coneHeight a w ∧ coneHeight a w < 2 / R := by
  have hp : φ (R * coneHeight a w) ≠ 0 := by
    intro hz
    apply hw
    simp [coneFamily, shellProfile, hz]
  have ht : timeCut (temporal w) + timeCut (-temporal w) ≠ 0 := by
    intro hz
    apply hw
    simp [coneFamily, hz]
  have hprofile := hs (R * coneHeight a w) hp
  refine ⟨shellKernel_time_support ht, ?_, ?_⟩
  · apply (div_lt_iff₀ hR).2
    nlinarith [hprofile.1]
  · apply (lt_div_iff₀ hR).2
    nlinarith [hprofile.2]

private theorem shellKernel_spatial_sq_support {n : ℕ} {φ : ℝ → ℝ}
    (hs : ∀ y, φ y ≠ 0 → 1 / 2 < y ∧ y < 2)
    {R a : ℝ} (hR : 0 < R) (ha : 0 < a) {w : Spacetime n}
    (hw : coneFamily (shellProfile φ R) a w ≠ 0) :
    (1 - 2 / R) * (a * temporal w) ^ 2 < spatialNorm w ^ 2 ∧
      spatialNorm w ^ 2 <
        (1 - (1 / 2 : ℝ) / R) * (a * temporal w) ^ 2 := by
  have hsupport := shellKernel_symbol_support hs hR hw
  have ht0 : temporal w ≠ 0 := by
    intro hz
    have ht := hsupport.1.1
    norm_num [hz] at ht
  have hd : 0 < (a * temporal w) ^ 2 :=
    sq_pos_of_ne_zero (mul_ne_zero (ne_of_gt ha) ht0)
  have hlo := hsupport.2.1
  have hhi := hsupport.2.2
  dsimp only [coneHeight] at hlo hhi
  constructor
  · apply (lt_div_iff₀ hd).1
    linarith
  · apply (div_lt_iff₀ hd).1
    linarith

private theorem shellKernel_symbol_norm_le {n : ℕ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hs : ∀ y, y ≤ 0 → φ y = 0)
    {R : ℝ} (hR : 0 ≤ R) (a : ℝ) {w : Spacetime n}
    (hw : coneFamily (shellProfile φ R) a w ≠ 0) :
    ‖w‖ ≤ 8 := by
  have hf : SymbolFamily 3 (coneFamily (n := n) (shellProfile φ R)) :=
    symbolFamily_coneFamily (shellKernel_profile_smooth hφ R)
      (shellKernel_scaled_zero_nonpos hs hR)
  have hb := (hf.annulus a w hw).2
  norm_num at hb
  exact hb

private theorem shellKernel_inv_bounds {R : ℝ} (hR : 4 ≤ R) :
    0 ≤ R⁻¹ ∧ R⁻¹ ≤ (1 / 4 : ℝ) := by
  have hR0 : 0 < R := by linarith
  refine ⟨inv_nonneg.mpr hR0.le, ?_⟩
  simpa only [one_div] using
    (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hR)

private theorem shellKernel_radial_factors_nonneg {R : ℝ} (hR : 4 ≤ R) :
    0 ≤ 1 - 2 / R ∧ 0 ≤ 1 - (1 / 2 : ℝ) / R := by
  obtain ⟨hi0, hi4⟩ := shellKernel_inv_bounds hR
  constructor <;> simp only [div_eq_mul_inv] <;> nlinarith

private theorem shellKernel_sqrt_lower {R : ℝ} (hR : 4 ≤ R) :
    (1 / 2 : ℝ) ≤ Real.sqrt (1 - 2 / R) := by
  have hf := shellKernel_radial_factors_nonneg hR
  have hi := shellKernel_inv_bounds hR
  apply WaveRep.le_of_sq_le_sq' ?_ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt hf.1]
  simp only [div_eq_mul_inv]
  nlinarith [hi.2]

private theorem shellKernel_sqrt_width {R : ℝ} (hR : 4 ≤ R) :
    Real.sqrt (1 - (1 / 2 : ℝ) / R) - Real.sqrt (1 - 2 / R) ≤ 2 / R := by
  have hf := shellKernel_radial_factors_nonneg hR
  have hi := shellKernel_inv_bounds hR
  have hmono :
      Real.sqrt (1 - 2 / R) ≤ Real.sqrt (1 - (1 / 2 : ℝ) / R) := by
    apply Real.sqrt_le_sqrt
    simp only [div_eq_mul_inv]
    nlinarith [hi.1]
  have hlo := shellKernel_sqrt_lower hR
  have hhi :
      (1 / 2 : ℝ) ≤ Real.sqrt (1 - (1 / 2 : ℝ) / R) :=
    hlo.trans hmono
  have hsqlo := Real.sq_sqrt hf.1
  have hsqhi := Real.sq_sqrt hf.2
  have hprod := mul_nonneg
    (sub_nonneg.mpr hmono)
    (show 0 ≤ Real.sqrt (1 - (1 / 2 : ℝ) / R) +
        Real.sqrt (1 - 2 / R) - 1 by linarith)
  simp only [div_eq_mul_inv] at hsqlo hsqhi hprod ⊢
  nlinarith [hi.1]

private theorem shellKernel_lt_of_sq_lt_sq {x y : ℝ}
    (hy : 0 ≤ y) (h : x ^ 2 < y ^ 2) : x < y := by
  by_contra hxy
  have hle : y ≤ x := le_of_not_gt hxy
  have hprod := mul_nonneg
    (sub_nonneg.mpr hle)
    (show 0 ≤ x + y by linarith)
  nlinarith

private theorem shellKernel_radial_window {n : ℕ} {φ : ℝ → ℝ}
    (hs : ∀ y, φ y ≠ 0 → 1 / 2 < y ∧ y < 2)
    {R a : ℝ} (hR : 4 ≤ R) (ha : a ∈ Icc (1 : ℝ) 2)
    {w : Spacetime n} (hw : coneFamily (shellProfile φ R) a w ≠ 0) :
    a * |temporal w| * Real.sqrt (1 - 2 / R) < spatialNorm w ∧
      spatialNorm w <
        a * |temporal w| * Real.sqrt (1 - (1 / 2 : ℝ) / R) := by
  have hR0 : 0 < R := by linarith
  have ha0 : 0 < a := by linarith [ha.1]
  have hf := shellKernel_radial_factors_nonneg hR
  have hsquares := shellKernel_spatial_sq_support hs hR0 ha0 hw
  have hp0 : 0 ≤ a * |temporal w| :=
    mul_nonneg ha0.le (abs_nonneg _)
  have hp2 : (a * |temporal w|) ^ 2 = (a * temporal w) ^ 2 := by
    simp only [mul_pow, sq_abs]
  have hlo2 :
      (a * |temporal w| * Real.sqrt (1 - 2 / R)) ^ 2 =
        (1 - 2 / R) * (a * temporal w) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hf.1, hp2]
    ring
  have hhi2 :
      (a * |temporal w| * Real.sqrt (1 - (1 / 2 : ℝ) / R)) ^ 2 =
        (1 - (1 / 2 : ℝ) / R) * (a * temporal w) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hf.2, hp2]
    ring
  constructor
  · apply shellKernel_lt_of_sq_lt_sq
      (show 0 ≤ spatialNorm w from Real.sqrt_nonneg _)
    rw [hlo2]
    exact hsquares.1
  · apply shellKernel_lt_of_sq_lt_sq
      (mul_nonneg hp0 (Real.sqrt_nonneg _))
    rw [hhi2]
    exact hsquares.2

private theorem shellKernel_radial_width {R a τ : ℝ}
    (hR : 4 ≤ R) (ha : a ∈ Icc (1 : ℝ) 2) (hτ : |τ| ≤ 2) :
    a * |τ| * Real.sqrt (1 - (1 / 2 : ℝ) / R) -
        a * |τ| * Real.sqrt (1 - 2 / R) ≤ 8 / R := by
  have hR0 : 0 < R := by linarith
  have ha0 : 0 ≤ a := by linarith [ha.1]
  have hp0 : 0 ≤ a * |τ| := mul_nonneg ha0 (abs_nonneg _)
  have hp4 : a * |τ| ≤ 4 := by
    calc
      a * |τ| ≤ 2 * |τ| :=
        mul_le_mul_of_nonneg_right ha.2 (abs_nonneg _)
      _ ≤ 4 := by linarith
  calc
    a * |τ| * Real.sqrt (1 - (1 / 2 : ℝ) / R) -
        a * |τ| * Real.sqrt (1 - 2 / R) =
        (a * |τ|) *
          (Real.sqrt (1 - (1 / 2 : ℝ) / R) -
            Real.sqrt (1 - 2 / R)) := by ring
    _ ≤ (a * |τ|) * (2 / R) :=
      mul_le_mul_of_nonneg_left (shellKernel_sqrt_width hR) hp0
    _ ≤ 4 * (2 / R) :=
      mul_le_mul_of_nonneg_right hp4 (by positivity)
    _ = 8 / R := by ring

private theorem shellKernel_spatial_annulus {n : ℕ} {φ : ℝ → ℝ}
    (hs : ∀ y, φ y ≠ 0 → 1 / 2 < y ∧ y < 2)
    {R a : ℝ} (hR : 4 ≤ R) (ha : a ∈ Icc (1 : ℝ) 2)
    {w : Spacetime n} (hw : coneFamily (shellProfile φ R) a w ≠ 0) :
    (1 / 4 : ℝ) < spatialNorm w ∧ spatialNorm w < 4 := by
  have hR0 : 0 < R := by linarith
  have ht := (shellKernel_symbol_support hs hR0 hw).1
  have hwindow := shellKernel_radial_window hs hR ha hw
  have ha0 : 0 ≤ a := by linarith [ha.1]
  have hp0 : 0 ≤ a * |temporal w| :=
    mul_nonneg ha0 (abs_nonneg _)
  have hplower : (1 / 2 : ℝ) < a * |temporal w| := by
    calc
      (1 / 2 : ℝ) < |temporal w| := ht.1
      _ = 1 * |temporal w| := by ring
      _ ≤ a * |temporal w| :=
        mul_le_mul_of_nonneg_right ha.1 (abs_nonneg _)
  have hpupper : a * |temporal w| < 4 := by
    calc
      a * |temporal w| ≤ 2 * |temporal w| :=
        mul_le_mul_of_nonneg_right ha.2 (abs_nonneg _)
      _ < 4 := by linarith [ht.2]
  have hrootupper :
      Real.sqrt (1 - (1 / 2 : ℝ) / R) ≤ 1 := by
    have hi := shellKernel_inv_bounds hR
    have harg : 1 - (1 / 2 : ℝ) / R ≤ 1 := by
      simp only [div_eq_mul_inv]
      nlinarith [hi.1]
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt harg
  constructor
  · calc
      (1 / 4 : ℝ) < (a * |temporal w|) * (1 / 2) := by
        nlinarith [hplower]
      _ ≤ a * |temporal w| * Real.sqrt (1 - 2 / R) :=
        mul_le_mul_of_nonneg_left (shellKernel_sqrt_lower hR) hp0
      _ < spatialNorm w := hwindow.1
  · calc
      spatialNorm w <
          a * |temporal w| * Real.sqrt (1 - (1 / 2 : ℝ) / R) :=
        hwindow.2
      _ ≤ (a * |temporal w|) * 1 :=
        mul_le_mul_of_nonneg_left hrootupper hp0
      _ = a * |temporal w| := mul_one _
      _ < 4 := hpupper

private theorem shellKernel_real_uniform_bound {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |φ y| ≤ C := by
  obtain ⟨C, hC, hbound⟩ := hc.exists_bound_iteratedFDeriv hφ 0
  refine ⟨C, hC, ?_⟩
  intro y
  simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
    hbound 0 (le_refl 0) y

private theorem shellKernel_symbol_uniform_bound {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (R a : ℝ) (w : Spacetime n),
      ‖coneFamily (shellProfile φ R) a w‖ ≤ C := by
  obtain ⟨A, hA, hAbound⟩ :=
    shellKernel_real_uniform_bound
      (φ := (apertureCut : ℝ → ℝ))
      apertureCut.contDiff apertureCut.hasCompactSupport
  obtain ⟨T, hT, hTbound⟩ :=
    shellKernel_real_uniform_bound
      (contDiff_positiveDyadicPower 0)
      (hasCompactSupport_positiveDyadicPower 0)
  obtain ⟨M, hM, hMbound⟩ := shellKernel_real_uniform_bound hφ hc
  refine ⟨A * (T + T) * M,
    mul_nonneg (mul_nonneg hA (add_nonneg hT hT)) hM, ?_⟩
  intro n R a w
  have ht :
      |timeCut (temporal w) + timeCut (-temporal w)| ≤ T + T := by
    exact (abs_add_le _ _).trans
      (add_le_add
        (show |timeCut (temporal w)| ≤ T from hTbound (temporal w))
        (show |timeCut (-temporal w)| ≤ T from hTbound (-temporal w)))
  have hprod :
      |apertureCut a| *
          |timeCut (temporal w) + timeCut (-temporal w)| *
          |φ (R * coneHeight a w)| ≤
        A * (T + T) * M :=
    mul_le_mul
      (mul_le_mul (hAbound a) ht (abs_nonneg _) hA)
      (hMbound (R * coneHeight a w))
      (abs_nonneg _)
      (mul_nonneg hA (add_nonneg hT hT))
  simpa only [coneFamily, shellProfile, Complex.norm_real,
    Real.norm_eq_abs, abs_mul] using hprod

private theorem shellKernel_integral_norm_bound
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [T2Space E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {S : Set E} (hS : IsCompact S) {f : E → ℂ}
    (hsupport : Function.support f ⊆ S) {C : ℝ}
    (hbound : ∀ ξ ∈ S, ‖f ξ‖ ≤ C) :
    (∫ ξ, ‖f ξ‖ ∂μ) ≤ C * μ.real S := by
  have heq : (∫ ξ, ‖f ξ‖ ∂μ) = ∫ ξ in S, ‖f ξ‖ ∂μ := by
    rw [← integral_indicator hS.measurableSet]
    congr 1
    ext ξ
    by_cases hξ : ξ ∈ S
    · simp [hξ]
    · have hz : f ξ = 0 := by
        by_contra hn
        exact hξ (hsupport hn)
      simp [hξ, hz]
  rw [heq]
  have hb := norm_setIntegral_le_of_norm_le_const_ae'
    (μ := μ) (s := S) (f := fun ξ => ‖f ξ‖)
    hS.measure_lt_top
    (Filter.Eventually.of_forall fun ξ hξ => by simpa using hbound ξ hξ)
  have hn : 0 ≤ ∫ ξ in S, ‖f ξ‖ ∂μ :=
    integral_nonneg (fun ξ => norm_nonneg (f ξ))
  simpa only [Real.norm_eq_abs, abs_of_nonneg hn] using hb

private theorem shellKernel_zeroth_bound (n : ℕ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : ∀ y, y ≤ 0 → φ y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ a ∈ Icc (1 : ℝ) 2,
      ∀ z : Spacetime n,
        ‖𝓕⁻ (coneFamily (n := n) (shellProfile φ R) a) z‖ ≤ C := by
  obtain ⟨B, hB, hBbound⟩ := shellKernel_symbol_uniform_bound hφ hc
  refine ⟨B * volume.real (closedBall (0 : Spacetime n) 8),
    mul_nonneg hB ENNReal.toReal_nonneg, ?_⟩
  intro R hR a ha z
  have hR0 : 0 ≤ R := by linarith
  have hsupport :
      Function.support (coneFamily (n := n) (shellProfile φ R) a) ⊆
        closedBall (0 : Spacetime n) 8 := by
    intro w hw
    simpa only [mem_closedBall, dist_zero_right] using
      shellKernel_symbol_norm_le hφ hs hR0 a hw
  calc
    ‖𝓕⁻ (coneFamily (n := n) (shellProfile φ R) a) z‖ ≤
        ∫ w : Spacetime n, ‖coneFamily (shellProfile φ R) a w‖ := by
      rw [WaveRep.fourierInv_eq_phase]
      calc
        ‖∫ w : Spacetime n,
            WaveRep.phase (inner ℝ w z) * coneFamily (shellProfile φ R) a w‖ ≤
            ∫ w : Spacetime n,
              ‖WaveRep.phase (inner ℝ w z) *
                coneFamily (shellProfile φ R) a w‖ :=
          norm_integral_le_integral_norm _
        _ = ∫ w : Spacetime n, ‖coneFamily (shellProfile φ R) a w‖ := by
          simp only [norm_mul, WaveRep.norm_phase, one_mul]
    _ ≤ B * volume.real (closedBall (0 : Spacetime n) 8) :=
      shellKernel_integral_norm_bound
        (isCompact_closedBall (0 : Spacetime n) 8)
        hsupport (fun w _ => hBbound n R a w)

private theorem shellKernel_symbol_compact {n : ℕ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hs : ∀ y, y ≤ 0 → φ y = 0)
    {R : ℝ} (hR : 0 ≤ R) (a : ℝ) :
    HasCompactSupport (coneFamily (n := n) (shellProfile φ R) a) := by
  have hsupport :
      Function.support (coneFamily (n := n) (shellProfile φ R) a) ⊆
        closedBall (0 : Spacetime n) 8 := by
    intro w hw
    simpa only [mem_closedBall, dist_zero_right] using
      shellKernel_symbol_norm_le hφ hs hR a hw
  change IsCompact
    (closure (Function.support (coneFamily (n := n) (shellProfile φ R) a)))
  exact (isCompact_closedBall (0 : Spacetime n) 8).of_isClosed_subset
    isClosed_closure (closure_minimal hsupport isClosed_closedBall)

/-- The symbol of a shell as a function of `|ξ|`, for a fixed `τ`. -/
private noncomputable def shellKernel_slice (φ : ℝ → ℝ) (R a τ r : ℝ) : ℂ :=
  ((apertureCut a * (timeCut τ + timeCut (-τ)) *
    φ (R * (1 - r ^ 2 / (a * τ) ^ 2)) : ℝ) : ℂ)

private theorem shellKernel_coneFamily_joinTime {n : ℕ} (φ : ℝ → ℝ) (R a τ : ℝ) (ξ : Space n) :
    coneFamily (shellProfile φ R) a (joinTime ξ τ) = shellKernel_slice φ R a τ ‖ξ‖ := by
  simp only [coneFamily, shellProfile, shellKernel_slice, coneHeight,
    WaveRep.spatialNorm_joinTime, WaveRep.temporal_joinTime]

private theorem shellKernel_continuous_slice {φ : ℝ → ℝ} (hφ : Continuous φ) (R a τ : ℝ) :
    Continuous (shellKernel_slice φ R a τ) := by
  refine Complex.continuous_ofReal.comp (continuous_const.mul (hφ.comp ?_))
  exact continuous_const.mul (continuous_const.sub ((continuous_pow 2).div_const _))

/-- Every `r ≥ 0` is the norm of a vector. -/
private theorem shellKernel_exists_norm_eq {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    ∃ ξ : Space n, ‖ξ‖ = r := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact exists_norm_eq (Space n) hr

/-- The support of the slice, for one `τ`. -/
private theorem shellKernel_slice_window {n : ℕ} (hn : 1 ≤ n) {φ : ℝ → ℝ}
    (hs : ∀ y, φ y ≠ 0 → 1 / 2 < y ∧ y < 2)
    {R a : ℝ} (hR : 4 ≤ R) (ha : a ∈ Icc (1 : ℝ) 2) {τ r : ℝ} (hr : 0 ≤ r)
    (hne : shellKernel_slice φ R a τ r ≠ 0) :
    (1 / 2 < |τ| ∧ |τ| < 2) ∧
      r ∈ Icc (max (1 / 4) (a * |τ| * Real.sqrt (1 - 2 / R)))
        (min 4 (a * |τ| * Real.sqrt (1 - (1 / 2 : ℝ) / R))) := by
  obtain ⟨ξ, rfl⟩ := shellKernel_exists_norm_eq hn hr
  rw [← shellKernel_coneFamily_joinTime] at hne
  have ht := (shellKernel_symbol_support hs (by linarith) hne).1
  have hw := shellKernel_radial_window hs hR ha hne
  have hann := shellKernel_spatial_annulus hs hR ha hne
  rw [WaveRep.temporal_joinTime] at ht hw
  rw [WaveRep.spatialNorm_joinTime] at hw hann
  exact ⟨ht, max_le hann.1.le hw.1.le, le_min hann.2.le hw.2.le⟩

/-- The integral in `ξ`, for one `τ`. -/
private theorem shellKernel_slice_bound {n : ℕ} (hn : 1 ≤ n) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hs : ∀ y, φ y ≠ 0 → 1 / 2 < y ∧ y < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 4 ≤ R → ∀ a ∈ Icc (1 : ℝ) 2, ∀ (x : Space n) (τ : ℝ),
      ‖∫ ξ : Space n, WaveRep.phase (inner ℝ ξ x) * shellKernel_slice φ R a τ ‖ξ‖‖ ≤
        C * R⁻¹ * (1 + ‖x‖) ^ (-(((n : ℝ) - 1) / 2)) := by
  obtain ⟨B, hB, hBbound⟩ :=
    shellKernel_symbol_uniform_bound hφ (shellKernel_profile_compact hs)
  obtain ⟨C, hC, hbound⟩ := radial_shell_fourier_bound hn
  refine ⟨C * B * 8, by positivity, ?_⟩
  intro R hR a ha x τ
  have hR0 : 0 < R := by linarith
  have hD0 : 0 ≤ (1 + ‖x‖) ^ (-(((n : ℝ) - 1) / 2)) := by positivity
  by_cases hzero : ∀ r, 0 ≤ r → shellKernel_slice φ R a τ r = 0
  · have hz : (∫ ξ : Space n,
        WaveRep.phase (inner ℝ ξ x) * shellKernel_slice φ R a τ ‖ξ‖) = 0 := by
      simp only [hzero _ (norm_nonneg _), mul_zero, integral_zero]
    rw [hz, norm_zero]
    positivity
  push Not at hzero
  obtain ⟨r₀, hr₀, hne₀⟩ := hzero
  obtain ⟨ht, hmem⟩ := shellKernel_slice_window hn hs hR ha hr₀ hne₀
  refine (hbound (shellKernel_slice φ R a τ) B _ _
    (shellKernel_continuous_slice hφ.continuous R a τ) hB ?_ (le_max_left _ _)
    (hmem.1.trans hmem.2) (min_le_left _ _)
    (fun r hr hne => (shellKernel_slice_window hn hs hR ha hr hne).2) x).trans ?_
  · intro r
    have hsq : shellKernel_slice φ R a τ r = shellKernel_slice φ R a τ |r| := by
      simp only [shellKernel_slice, sq_abs]
    obtain ⟨ξ, hξ⟩ := shellKernel_exists_norm_eq hn (abs_nonneg r)
    rw [hsq, ← hξ, ← shellKernel_coneFamily_joinTime]
    exact hBbound n R a _
  · have hwidth := shellKernel_radial_width hR ha ht.2.le
    have hdiff : min 4 (a * |τ| * Real.sqrt (1 - (1 / 2 : ℝ) / R)) -
        max (1 / 4) (a * |τ| * Real.sqrt (1 - 2 / R)) ≤ 8 / R :=
      (sub_le_sub (min_le_right _ _) (le_max_right _ _)).trans hwidth
    refine mul_le_mul_of_nonneg_right ?_ hD0
    calc
      _ ≤ C * B * (8 / R) := mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = C * B * 8 * R⁻¹ := by ring

/-- Fubini: the kernel as an integral in `τ` of the integrals in `ξ`. -/
private theorem shellKernel_fubini {n : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : ∀ y, y ≤ 0 → φ y = 0) {R : ℝ} (hR : 0 ≤ R) (a : ℝ) (x : Space n) (t : ℝ) :
    𝓕⁻ (coneFamily (n := n) (shellProfile φ R) a) (joinTime x t) =
      ∫ τ : ℝ, WaveRep.phase (τ * t) *
        ∫ ξ : Space n, WaveRep.phase (inner ℝ ξ x) * shellKernel_slice φ R a τ ‖ξ‖ := by
  have hfamily : SymbolFamily 3 (coneFamily (n := n) (shellProfile φ R)) :=
    symbolFamily_coneFamily (shellKernel_profile_smooth hφ R)
      (shellKernel_scaled_zero_nonpos hs hR)
  have hcont : Continuous (coneFamily (n := n) (shellProfile φ R) a) :=
    (hfamily.smooth.comp (contDiff_const.prodMk contDiff_id)).continuous
  have hint : Integrable fun w : Spacetime n =>
      WaveRep.phase (inner ℝ w (joinTime x t)) * coneFamily (shellProfile φ R) a w :=
    ((WaveRep.continuous_phase.comp (by fun_prop)).mul hcont).integrable_of_hasCompactSupport
      (shellKernel_symbol_compact hφ hs hR a).mul_left
  rw [WaveRep.fourierInv_eq_phase, WaveRep.integral_joinTime,
    Measure.volume_eq_prod, integral_prod_symm _ (WaveRep.integrable_joinTime hint)]
  refine integral_congr_ae (.of_forall fun τ => ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only [WaveRep.inner_joinTime, WaveRep.phase_add, shellKernel_coneFamily_joinTime]
  ring

/-- The size of the kernel near the origin: the shell has the width `1/R`, and the Fourier
transform of the sphere decays like `|x|^{-(n-1)/2}`. -/
theorem shell_kernel_size {n : ℕ} (hn : 1 ≤ n) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : ∀ y, φ y ≠ 0 → 1 / 2 < y ∧ y < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 4 ≤ R → ∀ a ∈ Icc (1 : ℝ) 2, ∀ (x : Space n) (t : ℝ),
      ‖𝓕⁻ (coneFamily (n := n) (shellProfile φ R) a) (joinTime x t)‖ ≤
        C * R⁻¹ * (1 + ‖x‖) ^ (-(((n : ℝ) - 1) / 2)) := by
  have hc : HasCompactSupport φ := shellKernel_profile_compact hs
  have hs0 : ∀ y, y ≤ 0 → φ y = 0 := shellKernel_profile_zero_nonpos hs
  obtain ⟨C, hC, hbound⟩ := shellKernel_slice_bound hn hφ hs
  refine ⟨C * volume.real (Icc (-2 : ℝ) 2), mul_nonneg hC ENNReal.toReal_nonneg, ?_⟩
  intro R hR a ha x t
  rw [shellKernel_fubini hφ hs0 (by linarith)]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (shellKernel_integral_norm_bound (μ := volume) (isCompact_Icc : IsCompact (Icc (-2 : ℝ) 2))
    (C := C * R⁻¹ * (1 + ‖x‖) ^ (-(((n : ℝ) - 1) / 2))) ?_ ?_).trans_eq (by ring)
  · intro τ hτ
    by_contra hout
    refine hτ ?_
    have hz : ∀ r, 0 ≤ r → shellKernel_slice φ R a τ r = 0 := by
      intro r hr
      by_contra hne
      exact hout (abs_le.1 (shellKernel_slice_window hn hs hR ha hr hne).1.2.le)
    simp only [hz _ (norm_nonneg _), mul_zero, integral_zero]
  · intro τ _
    rw [norm_mul, WaveRep.norm_phase, one_mul]
    exact hbound R hR a ha x τ

private theorem shellKernel_decay_from_moments (J : ℕ) {R r k C : ℝ}
    (hR : 1 ≤ R) (hr : 0 ≤ r) (hk : 0 ≤ k) (hC : 0 ≤ C)
    (hzero : k ≤ C) (hmoment : r ^ J * k ≤ C * R ^ J) :
    k ≤ ((2 : ℝ) ^ J * C) * (R / (1 + r)) ^ J := by
  have htwo : 0 ≤ (2 : ℝ) ^ J := by
    positivity
  have hconstant : 0 ≤ (2 : ℝ) ^ J * C := mul_nonneg htwo hC
  have hRpow : (1 : ℝ) ≤ R ^ J := by
    calc
      1 = (1 : ℝ) ^ J := by simp
      _ ≤ R ^ J := by gcongr
  have hweighted : (1 + r) ^ J * k ≤ ((2 : ℝ) ^ J * C) * R ^ J := by
    by_cases hr1 : r ≤ 1
    · have hp : (1 + r) ^ J ≤ (2 : ℝ) ^ J := by
        gcongr
        linarith
      calc
        (1 + r) ^ J * k ≤ (2 : ℝ) ^ J * k :=
          mul_le_mul_of_nonneg_right hp hk
        _ ≤ (2 : ℝ) ^ J * C :=
          mul_le_mul_of_nonneg_left hzero htwo
        _ = ((2 : ℝ) ^ J * C) * 1 := by ring
        _ ≤ ((2 : ℝ) ^ J * C) * R ^ J :=
          mul_le_mul_of_nonneg_left hRpow hconstant
    · have hp : (1 + r) ^ J ≤ (2 * r) ^ J := by
        gcongr
        linarith
      calc
        (1 + r) ^ J * k ≤ (2 * r) ^ J * k :=
          mul_le_mul_of_nonneg_right hp hk
        _ = (2 : ℝ) ^ J * (r ^ J * k) := by
          rw [mul_pow]
          ring
        _ ≤ (2 : ℝ) ^ J * (C * R ^ J) :=
          mul_le_mul_of_nonneg_left hmoment htwo
        _ = ((2 : ℝ) ^ J * C) * R ^ J := by ring
  have hden : 0 < (1 + r) ^ J := pow_pos (by linarith) J
  rw [div_pow, ← mul_div_assoc]
  apply (le_div_iff₀ hden).2
  simpa only [mul_comm k ((1 + r) ^ J)] using hweighted

/-- Fixed-parameter derivative integrability does not require the quantitative
uniform derivative estimate. -/
private theorem shellKernel_derivative_norm_integrable (n i : ℕ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : ∀ y, y ≤ 0 → φ y = 0)
    {R : ℝ} (hR : 1 ≤ R) (a : ℝ) :
    Integrable (fun w : Spacetime n =>
      ‖iteratedFDeriv ℝ i (coneFamily (shellProfile φ R) a) w‖) := by
  have hR0 : 0 ≤ R := by linarith
  have hfamily : SymbolFamily 3 (coneFamily (n := n) (shellProfile φ R)) :=
    symbolFamily_coneFamily (shellKernel_profile_smooth hφ R)
      (shellKernel_scaled_zero_nonpos hs hR0)
  have hsm : ContDiff ℝ ∞ (coneFamily (n := n) (shellProfile φ R) a) :=
    hfamily.smooth.comp (contDiff_const.prodMk contDiff_id)
  have hcompact :
      HasCompactSupport (coneFamily (n := n) (shellProfile φ R) a) :=
    shellKernel_symbol_compact hφ hs hR0 a
  have hderivCompact :
      HasCompactSupport
        (iteratedFDeriv ℝ i (coneFamily (n := n) (shellProfile φ R) a)) := by
    exact hcompact.iteratedFDeriv i
  have hderivContinuous :
      Continuous
        (iteratedFDeriv ℝ i (coneFamily (n := n) (shellProfile φ R) a)) :=
    hsm.continuous_iteratedFDeriv (by simp)
  exact (hderivContinuous.integrable_of_hasCompactSupport hderivCompact).norm

/-- The remaining quantitative frequency-side estimate, separated from
fixed-parameter integrability. -/
private theorem shellKernel_derivative_integral_bound (n J : ℕ) (_ : 0 < J)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : ∀ y, y ≤ 0 → φ y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ a ∈ Icc (1 : ℝ) 2,
      ∀ i : ℕ, i ≤ J →
        (∫ w : Spacetime n,
          ‖iteratedFDeriv ℝ i (coneFamily (shellProfile φ R) a) w‖) ≤
            C * R ^ J := by
  obtain ⟨C, hC, hbound⟩ := shell_symbol_derivative_bound n J hφ hc hs
  refine ⟨C * volume.real (closedBall (0 : Spacetime n) 8),
    mul_nonneg hC ENNReal.toReal_nonneg, ?_⟩
  intro R hR a ha i hi
  have h := shellKernel_integral_norm_bound (μ := volume)
    (isCompact_closedBall (0 : Spacetime n) 8)
    (f := fun w : Spacetime n =>
      ((‖iteratedFDeriv ℝ i (coneFamily (shellProfile φ R) a) w‖ : ℝ) : ℂ))
    (C := C * R ^ J)
    (fun w hw => support_iteratedFDeriv_shell_subset hs (zero_le_one.trans hR) a i
      (fun hz => hw (by simp [hz])))
    (fun w _ => by simpa using hbound R hR a ha i hi w)
  simp only [Complex.norm_real, norm_norm] at h
  exact h.trans_eq (by ring)

/-- The frequency-side input: derivatives through order `J` have uniformly
bounded `L¹` norms after division by `R ^ J`. -/
private theorem shellKernel_derivative_l1_bounds (n J : ℕ) (hJ : 0 < J)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : ∀ y, y ≤ 0 → φ y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ a ∈ Icc (1 : ℝ) 2,
      ∀ i : ℕ, i ≤ J →
        Integrable (fun w : Spacetime n =>
          ‖iteratedFDeriv ℝ i (coneFamily (shellProfile φ R) a) w‖) ∧
        (∫ w : Spacetime n,
          ‖iteratedFDeriv ℝ i (coneFamily (shellProfile φ R) a) w‖) ≤
            C * R ^ J := by
  obtain ⟨C, hC, hbound⟩ :=
    shellKernel_derivative_integral_bound n J hJ hφ hc hs
  refine ⟨C, hC, ?_⟩
  intro R hR a ha i hi
  exact ⟨shellKernel_derivative_norm_integrable n i hφ hs hR a,
    hbound R hR a ha i hi⟩

/-- Only the positive-order Fourier moment remains after the uniform
zeroth-order estimate. -/
private theorem shellKernel_positive_moment_bound (n J : ℕ) (hJ : 0 < J)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : ∀ y, y ≤ 0 → φ y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ a ∈ Icc (1 : ℝ) 2,
      ∀ z : Spacetime n,
        ‖z‖ ^ J * ‖𝓕⁻ (coneFamily (n := n) (shellProfile φ R) a) z‖ ≤
          C * R ^ J := by
  obtain ⟨C, hC, hbound⟩ := shellKernel_derivative_l1_bounds n J hJ hφ hc hs
  refine ⟨(2 : ℝ) ^ J * ((J + 1 : ℕ) : ℝ) * C, by positivity, ?_⟩
  intro R hR a ha z
  have hfamily : SymbolFamily 3 (coneFamily (n := n) (shellProfile φ R)) :=
    symbolFamily_coneFamily (shellKernel_profile_smooth hφ R)
      (shellKernel_scaled_zero_nonpos hs (by linarith))
  have hsm : ContDiff ℝ ∞ (coneFamily (n := n) (shellProfile φ R) a) :=
    hfamily.smooth.comp (contDiff_const.prodMk contDiff_id)
  have hInt :
      ∀ (k i : ℕ), (k : ℕ∞) ≤ (0 : ℕ∞) → (i : ℕ∞) ≤ (J : ℕ∞) →
        Integrable (fun w : Spacetime n =>
          ‖w‖ ^ k * ‖iteratedFDeriv ℝ i (coneFamily (shellProfile φ R) a) w‖) := by
    intro k i hk hi
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hk)
    have hiJ : i ≤ J := by exact_mod_cast hi
    subst k
    simpa only [pow_zero, one_mul] using (hbound R hR a ha i hiJ).1
  have hsum :
      (∑ p ∈ Finset.range 1 ×ˢ Finset.range (J + 1),
        ∫ w : Spacetime n,
          ‖w‖ ^ p.1 *
            ‖iteratedFDeriv ℝ p.2 (coneFamily (shellProfile φ R) a) w‖) ≤
        ((J + 1 : ℕ) : ℝ) * (C * R ^ J) := by
    calc
      _ ≤ ∑ _p ∈ Finset.range 1 ×ˢ Finset.range (J + 1), C * R ^ J := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hp0, hpi⟩ := Finset.mem_product.mp hp
        have hpzero : p.1 = 0 := by
          have hpone : p.1 < 1 := Finset.mem_range.mp hp0
          omega
        have hpiJ : p.2 ≤ J :=
          Nat.le_of_lt_succ (Finset.mem_range.mp hpi)
        simpa only [hpzero, pow_zero, one_mul] using
          (hbound R hR a ha p.2 hpiJ).2
      _ = ((J + 1 : ℕ) : ℝ) * (C * R ^ J) := by
        simp [Finset.sum_const, nsmul_eq_mul]
  have hfourier :=
    Real.pow_mul_norm_iteratedFDeriv_fourier_le
      (K := (0 : ℕ∞)) (N := (J : ℕ∞))
      (f := coneFamily (n := n) (shellProfile φ R) a)
      (hsm.of_le (by simp)) hInt
      (k := 0) (n := J) (by simp) le_rfl (-z)
  have hmoment :
      ‖z‖ ^ J * ‖𝓕⁻ (coneFamily (n := n) (shellProfile φ R) a) z‖ ≤
        (2 : ℝ) ^ J *
          (∑ p ∈ Finset.range 1 ×ˢ Finset.range (J + 1),
            ∫ w : Spacetime n,
              ‖w‖ ^ p.1 *
                ‖iteratedFDeriv ℝ p.2 (coneFamily (shellProfile φ R) a) w‖) := by
    rw [Real.fourierInv_eq_fourier_neg]
    simpa only [norm_neg, norm_iteratedFDeriv_zero, pow_zero, one_mul,
      Nat.cast_zero, mul_zero, zero_mul, zero_add, Nat.zero_add] using hfourier
  calc
    ‖z‖ ^ J * ‖𝓕⁻ (coneFamily (n := n) (shellProfile φ R) a) z‖ ≤
        (2 : ℝ) ^ J *
          (∑ p ∈ Finset.range 1 ×ˢ Finset.range (J + 1),
            ∫ w : Spacetime n,
              ‖w‖ ^ p.1 *
                ‖iteratedFDeriv ℝ p.2 (coneFamily (shellProfile φ R) a) w‖) :=
      hmoment
    _ ≤ (2 : ℝ) ^ J * (((J + 1 : ℕ) : ℝ) * (C * R ^ J)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((2 : ℝ) ^ J * ((J + 1 : ℕ) : ℝ) * C) * R ^ J := by ring

/-- The remaining analytic input for rapid decay: uniform zeroth and `J`th
Fourier moments. Compact frequency support and derivative bounds of order
`J` should establish these simultaneously. -/
private theorem shellKernel_moment_bounds (n J : ℕ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : ∀ y, y ≤ 0 → φ y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ a ∈ Icc (1 : ℝ) 2,
      ∀ z : Spacetime n,
        ‖𝓕⁻ (coneFamily (n := n) (shellProfile φ R) a) z‖ ≤ C ∧
        ‖z‖ ^ J * ‖𝓕⁻ (coneFamily (n := n) (shellProfile φ R) a) z‖ ≤
          C * R ^ J := by
  obtain ⟨C₀, hC₀, hzero⟩ := shellKernel_zeroth_bound n hφ hc hs
  by_cases hJ : J = 0
  · refine ⟨C₀, hC₀, ?_⟩
    intro R hR a ha z
    have hb := hzero R hR a ha z
    exact ⟨hb, by simpa only [hJ, pow_zero, one_mul, mul_one] using hb⟩
  · obtain ⟨C₁, hC₁, hmoment⟩ :=
      shellKernel_positive_moment_bound n J (Nat.pos_of_ne_zero hJ) hφ hc hs
    refine ⟨C₀ + C₁, add_nonneg hC₀ hC₁, ?_⟩
    intro R hR a ha z
    have hC₀le : C₀ ≤ C₀ + C₁ := by linarith
    have hC₁le : C₁ ≤ C₀ + C₁ := by linarith
    have hRpow : 0 ≤ R ^ J := pow_nonneg (by linarith) J
    exact ⟨(hzero R hR a ha z).trans hC₀le,
      (hmoment R hR a ha z).trans
        (mul_le_mul_of_nonneg_right hC₁le hRpow)⟩

/-- The decay of the kernel at distances beyond `R`, of every order. -/
theorem shell_kernel_decay (n J : ℕ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : ∀ y, y ≤ 0 → φ y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ a ∈ Icc (1 : ℝ) 2, ∀ z : Spacetime n,
      ‖𝓕⁻ (coneFamily (n := n) (shellProfile φ R) a) z‖ ≤ C * (R / (1 + ‖z‖)) ^ J := by
  obtain ⟨C, hC, hbound⟩ := shellKernel_moment_bounds n J hφ hc hs
  refine ⟨(2 : ℝ) ^ J * C, mul_nonneg (by positivity) hC, ?_⟩
  intro R hR a ha z
  obtain ⟨hzero, hmoment⟩ := hbound R hR a ha z
  exact shellKernel_decay_from_moments J hR (norm_nonneg z)
    (norm_nonneg _) hC hzero hmoment

end ConeMultiplier
