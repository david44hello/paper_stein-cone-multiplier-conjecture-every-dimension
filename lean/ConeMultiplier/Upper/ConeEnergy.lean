/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Upper.Family

/-!
# The integrals over the aperture of the symbols of the shells
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

private lemma energy_bump_bounds {c : ℝ} (f : ContDiffBump c) (x : ℝ) :
    0 ≤ f x ∧ f x ≤ 1 := by
  constructor
  · exact f.nonneg
  · exact f.le_one

private lemma energy_bump_abs_le_one {c : ℝ} (f : ContDiffBump c) (x : ℝ) :
    |f x| ≤ 1 := by
  obtain ⟨h₀, h₁⟩ := energy_bump_bounds f x
  exact abs_le.mpr ⟨by linarith, h₁⟩

private lemma energy_timeCut_abs_le_one (t : ℝ) :
    |timeCut t| ≤ 1 := by
  obtain ⟨h₀, h₁⟩ := energy_bump_bounds radialPartitionCutoff t
  obtain ⟨h₂, h₃⟩ := energy_bump_bounds radialPartitionCutoff (2 * t)
  unfold timeCut positiveDyadicPower
  split_ifs
  · simp only [Real.rpow_zero, one_mul]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · norm_num

private lemma energy_timeCut_sum_abs_le_two (t : ℝ) :
    |timeCut t + timeCut (-t)| ≤ 2 := by
  calc
    |timeCut t + timeCut (-t)| ≤ |timeCut t| + |timeCut (-t)| :=
      abs_add_le _ _
    _ ≤ 1 + 1 :=
      add_le_add (energy_timeCut_abs_le_one t) (energy_timeCut_abs_le_one (-t))
    _ = 2 := by norm_num

private lemma energy_profile_bound {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hs : ∀ y, φ y ≠ 0 → 1 / 8 < y ∧ y < 2) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y, |φ y| ≤ M := by
  have hc : IsCompact ((fun y : ℝ => |φ y|) '' Icc (1 / 8 : ℝ) 2) :=
    isCompact_Icc.image hφ.abs
  obtain ⟨M, hM⟩ := hc.bddAbove
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro y
  by_cases hy : φ y = 0
  · simpa only [hy, abs_zero] using (le_max_right M (0 : ℝ))
  · have hyI : y ∈ Icc (1 / 8 : ℝ) 2 :=
      ⟨(hs y hy).1.le, (hs y hy).2.le⟩
    exact (hM (mem_image_of_mem _ hyI)).trans (le_max_left _ _)

private lemma energy_coneFamily_norm_le {n : ℕ} {Φ : ℝ → ℝ} {M : ℝ}
    (hM : ∀ y, |Φ y| ≤ M) (b : ℝ) (w : Spacetime n) :
    ‖coneFamily Φ b w‖ ≤ 2 * M := by
  simp only [coneFamily, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  calc
    |apertureCut b| * |timeCut (temporal w) + timeCut (-temporal w)| *
        |Φ (coneHeight b w)| ≤ 1 * 2 * M :=
      mul_le_mul
        (mul_le_mul (energy_bump_abs_le_one apertureCut b)
          (energy_timeCut_sum_abs_le_two (temporal w))
          (abs_nonneg _) (by norm_num))
        (hM _) (abs_nonneg _) (by norm_num)
    _ = 2 * M := by ring

private lemma energy_coneFamily_norm_sq_le {n : ℕ} {Φ : ℝ → ℝ} {M : ℝ}
    (hM : ∀ y, |Φ y| ≤ M) (b : ℝ) (w : Spacetime n) :
    ‖coneFamily Φ b w‖ ^ 2 ≤ (2 * M) ^ 2 := by
  have h := energy_coneFamily_norm_le hM b w
  have hn := norm_nonneg (coneFamily Φ b w)
  have hp : 0 ≤ 2 * M + ‖coneFamily Φ b w‖ := by linarith
  have hprod := mul_nonneg (sub_nonneg.mpr h) hp
  nlinarith only [hprod]

private lemma energy_coneHeight_eq {n : ℕ} (b : ℝ) (w : Spacetime n) :
    coneHeight b w =
      1 - (spatialNorm w / |temporal w|) ^ 2 / b ^ 2 := by
  simp only [coneHeight, div_pow, mul_pow, sq_abs, div_div]
  rw [mul_comm (temporal w ^ 2) (b ^ 2)]

/-- A height window is contained in an explicit interval; no infimum is needed. -/
private lemma energy_height_window {ρ b R : ℝ}
    (hρ : 0 ≤ ρ) (hb : b ∈ Icc (1 : ℝ) 2) (hR : 1 ≤ R)
    (hlower : 0 ≤ 1 - ρ ^ 2 / b ^ 2)
    (hupper : R * (1 - ρ ^ 2 / b ^ 2) ≤ 2) :
    b ∈ Icc ρ (ρ + 8 / R) := by
  have hb0 : 0 < b := by linarith [hb.1]
  have hR0 : 0 < R := by linarith
  have hb2 : 0 < b ^ 2 := pow_pos hb0 2
  have hρsq : ρ ^ 2 ≤ b ^ 2 := by
    have hq : ρ ^ 2 / b ^ 2 ≤ 1 := by linarith
    simpa only [one_mul] using (div_le_iff₀ hb2).mp hq
  have hρb : ρ ≤ b := by
    by_contra h
    have hlt : b < ρ := lt_of_not_ge h
    have hp : 0 < (ρ - b) * (ρ + b) :=
      mul_pos (sub_pos.mpr hlt) (by linarith)
    nlinarith
  have hb2le : b ^ 2 ≤ 4 := by
    have hp : 0 ≤ (2 - b) * (2 + b) :=
      mul_nonneg (sub_nonneg.mpr hb.2) (by linarith [hb.1])
    nlinarith
  have hh : 1 - ρ ^ 2 / b ^ 2 ≤ 2 / R := by
    apply (le_div_iff₀ hR0).mpr
    nlinarith [hupper]
  have hdiff : b ^ 2 - ρ ^ 2 ≤ 8 / R := by
    calc
      b ^ 2 - ρ ^ 2 = b ^ 2 * (1 - ρ ^ 2 / b ^ 2) := by
        field_simp [ne_of_gt hb0]
      _ ≤ 4 * (2 / R) :=
        mul_le_mul hb2le hh hlower (by norm_num)
      _ = 8 / R := by ring
  have hfactor : 0 ≤ (b - ρ) * (b + ρ - 1) :=
    mul_nonneg (sub_nonneg.mpr hρb) (by linarith [hb.1])
  refine ⟨hρb, ?_⟩
  nlinarith only [hdiff, hfactor]

private lemma energy_coneFamily_localization {n : ℕ} {φ : ℝ → ℝ}
    (hs : ∀ y, φ y ≠ 0 → 1 / 8 < y ∧ y < 2)
    {R b : ℝ} {w : Spacetime n} (hR : 1 ≤ R)
    (hb : b ∈ Icc (1 : ℝ) 2)
    (hne : coneFamily (shellProfile φ R) b w ≠ 0) :
    b ∈ Icc (spatialNorm w / |temporal w|)
      (spatialNorm w / |temporal w| + 8 / R) := by
  have hφne : φ (R * coneHeight b w) ≠ 0 := by
    intro hz
    apply hne
    simp [coneFamily, shellProfile, hz]
  have hwindow := hs _ hφne
  have hR0 : 0 < R := by linarith
  have hheight : 0 ≤ coneHeight b w := by
    by_contra h
    have hn := mul_neg_of_pos_of_neg hR0 (lt_of_not_ge h)
    linarith [hwindow.1]
  have hρ : 0 ≤ spatialNorm w / |temporal w| :=
    div_nonneg (by unfold spatialNorm; exact Real.sqrt_nonneg _) (abs_nonneg _)
  exact energy_height_window hρ hb hR
    (by simpa only [energy_coneHeight_eq] using hheight)
    (by simpa only [energy_coneHeight_eq] using hwindow.2.le)

/-- The measure-theoretic comparison for a bounded localized integrand. -/
private lemma energy_integral_le_of_localized {f : ℝ → ℝ} {K L a : ℝ}
    (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hnonneg : ∀ b, 0 ≤ f b)
    (hbound : ∀ b ∈ Icc (1 : ℝ) 2, f b ≤ K)
    (hsupport : ∀ b ∈ Icc (1 : ℝ) 2, f b ≠ 0 → b ∈ Icc a (a + L)) :
    ∫ b in (1 : ℝ)..2, f b ≤ K * L := by
  classical
  let g : ℝ → ℝ := (Icc a (a + L)).indicator (fun _ => K)
  have hg : Integrable g (volume : Measure ℝ) := by
    dsimp [g]
    exact (integrable_indicator_iff measurableSet_Icc).2
      (integrableOn_const (by simp [Real.volume_Icc]))
  have hgnonneg : ∀ b, 0 ≤ g b := by
    intro b
    by_cases hb : b ∈ Icc a (a + L)
    · simpa only [g, Set.indicator_of_mem hb] using hK
    · simp [g, hb]
  have hdom : ∀ᵐ b ∂(volume.restrict (Ioc (1 : ℝ) 2)), f b ≤ g b := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with b hb
    have hb' : b ∈ Icc (1 : ℝ) 2 := ⟨hb.1.le, hb.2⟩
    by_cases hmem : b ∈ Icc a (a + L)
    · simpa only [g, Set.indicator_of_mem hmem] using hbound b hb'
    · have hz : f b = 0 := by
        by_contra hne
        exact hmem (hsupport b hb' hne)
      simp [g, hmem, hz]
  rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  calc
    ∫ b in Ioc (1 : ℝ) 2, f b ≤ ∫ b in Ioc (1 : ℝ) 2, g b :=
      integral_mono_of_nonneg (ae_of_all _ hnonneg) hg.integrableOn hdom
    _ ≤ ∫ b, g b :=
      setIntegral_le_integral hg (ae_of_all _ hgnonneg)
    _ = K * L := by
      dsimp [g]
      rw [integral_indicator measurableSet_Icc, setIntegral_const]
      simp [Measure.real, Real.volume_Icc, hL, mul_comm]

private lemma energy_shell_integral_le {n : ℕ} {φ : ℝ → ℝ}
    (hs : ∀ y, φ y ≠ 0 → 1 / 8 < y ∧ y < 2)
    {M : ℝ} (hM : ∀ y, |φ y| ≤ M)
    (R : ℝ) (hR : 1 ≤ R) (w : Spacetime n) :
    ∫ b in (1 : ℝ)..2, ‖coneFamily (shellProfile φ R) b w‖ ^ 2 ≤
      8 * (2 * M) ^ 2 / R := by
  have hR0 : 0 < R := by linarith
  calc
    ∫ b in (1 : ℝ)..2, ‖coneFamily (shellProfile φ R) b w‖ ^ 2 ≤
        (2 * M) ^ 2 * (8 / R) := by
      refine energy_integral_le_of_localized
        (a := spatialNorm w / |temporal w|)
        (K := (2 * M) ^ 2) (L := 8 / R)
        (sq_nonneg _) (div_nonneg (by norm_num) hR0.le)
        (fun b => sq_nonneg _) ?_ ?_
      · intro b hb
        exact energy_coneFamily_norm_sq_le
          (Φ := shellProfile φ R) (fun y => hM (R * y)) b w
      · intro b hb hne
        apply energy_coneFamily_localization hs hR hb
        intro hz
        exact hne (by simp [hz])
    _ = 8 * (2 * M) ^ 2 / R := by ring

private lemma energy_closed_profile_bound {f : ℝ → ℝ} (hf : Continuous f)
    (hs : ∀ y, f y ≠ 0 → y ∈ Icc (1 / 8 : ℝ) 2) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y, |f y| ≤ M := by
  have hc : IsCompact ((fun y : ℝ => |f y|) '' Icc (1 / 8 : ℝ) 2) :=
    isCompact_Icc.image hf.abs
  obtain ⟨M, hM⟩ := hc.bddAbove
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro y
  by_cases hy : f y = 0
  · simpa only [hy, abs_zero] using (le_max_right M (0 : ℝ))
  · exact (hM (mem_image_of_mem _ (hs y hy))).trans (le_max_left _ _)

private lemma energy_interval_bound {f : ℝ → ℝ} (hf : Continuous f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ b ∈ Icc (1 : ℝ) 2, |f b| ≤ B := by
  have hc : IsCompact ((fun b : ℝ => |f b|) '' Icc (1 : ℝ) 2) :=
    isCompact_Icc.image hf.abs
  obtain ⟨B, hB⟩ := hc.bddAbove
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro b hb
  exact (hB (mem_image_of_mem _ hb)).trans (le_max_left _ _)

private lemma energy_deriv_profile_support {φ : ℝ → ℝ}
    (hs : ∀ y, φ y ≠ 0 → 1 / 8 < y ∧ y < 2) :
    ∀ y, deriv φ y ≠ 0 → y ∈ Icc (1 / 8 : ℝ) 2 := by
  have hts : tsupport φ ⊆ Icc (1 / 8 : ℝ) 2 := by
    change closure (Function.support φ) ⊆ Icc (1 / 8 : ℝ) 2
    apply closure_minimal ?_ isClosed_Icc
    intro y hy
    exact ⟨(hs y hy).1.le, (hs y hy).2.le⟩
  intro y hy
  exact hts (support_deriv_subset hy)

/-- On the profile window, both localization and the height-derivative bound hold. -/
private lemma energy_height_window_data {n : ℕ} {R b : ℝ} {w : Spacetime n}
    (hb : b ∈ Icc (1 : ℝ) 2) (hR : 1 ≤ R)
    (hz : R * coneHeight b w ∈ Icc (1 / 8 : ℝ) 2) :
    b ∈ Icc (spatialNorm w / |temporal w|)
      (spatialNorm w / |temporal w| + 8 / R) ∧
      0 ≤ 2 * (spatialNorm w / |temporal w|) ^ 2 / b ^ 3 ∧
      2 * (spatialNorm w / |temporal w|) ^ 2 / b ^ 3 ≤ 2 := by
  have hb0 : 0 < b := by linarith [hb.1]
  have hR0 : 0 < R := by linarith
  have hheight : 0 ≤ coneHeight b w := by
    nlinarith [hz.1]
  have hρ : 0 ≤ spatialNorm w / |temporal w| :=
    div_nonneg (by unfold spatialNorm; exact Real.sqrt_nonneg _) (abs_nonneg _)
  have hloc := energy_height_window hρ hb hR
    (by simpa only [energy_coneHeight_eq] using hheight)
    (by simpa only [energy_coneHeight_eq] using hz.2)
  have hh : 0 ≤ 1 - (spatialNorm w / |temporal w|) ^ 2 / b ^ 2 := by
    simpa only [energy_coneHeight_eq] using hheight
  have hb2 : 0 < b ^ 2 := pow_pos hb0 2
  have hb3 : 0 < b ^ 3 := pow_pos hb0 3
  have hq : (spatialNorm w / |temporal w|) ^ 2 / b ^ 2 ≤ 1 := by
    linarith
  have hρsq : (spatialNorm w / |temporal w|) ^ 2 ≤ b ^ 2 := by
    simpa only [one_mul] using (div_le_iff₀ hb2).mp hq
  have hb23 : b ^ 2 ≤ b ^ 3 := by
    have hp := mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hb.1)
    nlinarith only [hp]
  refine ⟨hloc, ?_, ?_⟩
  · positivity
  · apply (div_le_iff₀ hb3).mpr
    nlinarith only [hρsq, hb23]

private lemma energy_aperture_contDiff :
    ContDiff ℝ ∞ (fun x : ℝ => apertureCut x) :=
  apertureCut.contDiff

private lemma energy_normalized_height_hasDerivAt (ρ : ℝ) {b : ℝ} (hb : b ≠ 0) :
    HasDerivAt (fun x : ℝ => 1 - ρ ^ 2 / x ^ 2)
      (2 * ρ ^ 2 / b ^ 3) b := by
  convert (hasDerivAt_const b (1 : ℝ)).sub
    ((hasDerivAt_const b (ρ ^ 2)).div
      ((hasDerivAt_id b).pow 2) (pow_ne_zero 2 hb)) using 1
  · rfl
  · dsimp
    field_simp [hb]
    ring

/-- The calculus identity retains the aperture derivative to avoid endpoint issues. -/
private lemma energy_derivative_formula {n : ℕ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {R b : ℝ} {w : Spacetime n} (hb : b ≠ 0) :
    deriv (fun x => coneFamily (shellProfile φ R) x w) b =
      (((deriv (fun x : ℝ => apertureCut x) b *
          (timeCut (temporal w) + timeCut (-temporal w))) *
          φ (R * coneHeight b w) +
        apertureCut b * (timeCut (temporal w) + timeCut (-temporal w)) *
          deriv φ (R * coneHeight b w) *
          (R * (2 * (spatialNorm w / |temporal w|) ^ 2 / b ^ 3)) : ℝ) : ℂ) := by
  have ha : HasDerivAt (fun x : ℝ => apertureCut x)
      (deriv (fun x : ℝ => apertureCut x) b) b :=
    (energy_aperture_contDiff.differentiable (by simp) b).hasDerivAt
  have hh : HasDerivAt (fun x : ℝ => coneHeight x w)
      (2 * (spatialNorm w / |temporal w|) ^ 2 / b ^ 3) b := by
    simpa only [energy_coneHeight_eq] using
      energy_normalized_height_hasDerivAt (spatialNorm w / |temporal w|) hb
  have hp : HasDerivAt φ (deriv φ (R * coneHeight b w)) (R * coneHeight b w) :=
    (hφ.differentiable (by simp) (R * coneHeight b w)).hasDerivAt
  have hc := hp.comp b (hh.const_mul R)
  have hprod := (ha.mul_const
    (timeCut (temporal w) + timeCut (-temporal w))).mul hc
  simpa only [coneFamily, shellProfile, Function.comp_def, Pi.mul_apply, mul_assoc] using
    hprod.ofReal_comp.deriv

private lemma energy_derivative_pointwise_bound (n : ℕ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ)
    (hs : ∀ y, φ y ≠ 0 → 1 / 8 < y ∧ y < 2) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ R : ℝ, 1 ≤ R → ∀ w : Spacetime n,
      ∀ b ∈ Icc (1 : ℝ) 2,
        ‖deriv (fun x => coneFamily (shellProfile φ R) x w) b‖ ≤ A * R ∧
        (deriv (fun x => coneFamily (shellProfile φ R) x w) b ≠ 0 →
          b ∈ Icc (spatialNorm w / |temporal w|)
            (spatialNorm w / |temporal w| + 8 / R)) := by
  obtain ⟨B, hB0, hB⟩ :=
    energy_interval_bound (energy_aperture_contDiff.continuous_deriv (by simp))
  obtain ⟨M, hM0, hM⟩ := energy_profile_bound hφ.continuous hs
  obtain ⟨N, hN0, hN⟩ :=
    energy_closed_profile_bound (hφ.continuous_deriv (by simp))
      (energy_deriv_profile_support hs)
  refine ⟨2 * B * M + 4 * N, by positivity, ?_⟩
  intro R hR w b hb
  have hR0 : 0 < R := by linarith
  have hb0 : 0 < b := by linarith [hb.1]
  by_cases hz : R * coneHeight b w ∈ Icc (1 / 8 : ℝ) 2
  · have hdata := energy_height_window_data hb hR hz
    refine ⟨?_, fun _ => hdata.1⟩
    rw [energy_derivative_formula hφ hb0.ne']
    simp only [Complex.norm_real, Real.norm_eq_abs]
    have hbB := hB b hb
    have ha1 := energy_bump_abs_le_one apertureCut b
    have ht2 := energy_timeCut_sum_abs_le_two (temporal w)
    have hvM := hM (R * coneHeight b w)
    have hdN := hN (R * coneHeight b w)
    have hj0 := hdata.2.1
    have hj2 := hdata.2.2
    calc
      |deriv (fun x : ℝ => apertureCut x) b *
            (timeCut (temporal w) + timeCut (-temporal w)) *
            φ (R * coneHeight b w) +
          apertureCut b * (timeCut (temporal w) + timeCut (-temporal w)) *
            deriv φ (R * coneHeight b w) *
            (R * (2 * (spatialNorm w / |temporal w|) ^ 2 / b ^ 3))| ≤
          |deriv (fun x : ℝ => apertureCut x) b *
            (timeCut (temporal w) + timeCut (-temporal w)) *
            φ (R * coneHeight b w)| +
          |apertureCut b * (timeCut (temporal w) + timeCut (-temporal w)) *
            deriv φ (R * coneHeight b w) *
            (R * (2 * (spatialNorm w / |temporal w|) ^ 2 / b ^ 3))| :=
        abs_add_le _ _
      _ = |deriv (fun x : ℝ => apertureCut x) b| *
            |timeCut (temporal w) + timeCut (-temporal w)| *
            |φ (R * coneHeight b w)| +
          |apertureCut b| * |timeCut (temporal w) + timeCut (-temporal w)| *
            |deriv φ (R * coneHeight b w)| *
            (|R| * |2 * (spatialNorm w / |temporal w|) ^ 2 / b ^ 3|) := by
        simp only [abs_mul]
      _ ≤ B * 2 * M + 1 * 2 * N * (R * 2) := by
        rw [abs_of_pos hR0, abs_of_nonneg hj0]
        gcongr
      _ ≤ (2 * B * M + 4 * N) * R := by
        have hscale : 2 * B * M ≤ (2 * B * M) * R := by
          calc
            2 * B * M = (2 * B * M) * 1 := by ring
            _ ≤ (2 * B * M) * R :=
              mul_le_mul_of_nonneg_left hR (by positivity)
        nlinarith only [hscale]
  · have hv : φ (R * coneHeight b w) = 0 := by
      by_contra hne
      exact hz ⟨(hs _ hne).1.le, (hs _ hne).2.le⟩
    have hd : deriv φ (R * coneHeight b w) = 0 := by
      by_contra hne
      exact hz (energy_deriv_profile_support hs _ hne)
    have hd0 : deriv (fun x => coneFamily (shellProfile φ R) x w) b = 0 := by
      rw [energy_derivative_formula hφ hb0.ne']
      simp [hv, hd]
    constructor
    · rw [hd0, norm_zero]
      positivity
    · intro hne
      exact False.elim (hne hd0)

/-- The differentiated-symbol estimate. -/
private lemma energy_derivative_integral_bound (n : ℕ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ)
    (hs : ∀ y, φ y ≠ 0 → 1 / 8 < y ∧ y < 2) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ R : ℝ, 1 ≤ R → ∀ w : Spacetime n,
      ∫ b in (1 : ℝ)..2,
        ‖deriv (fun b => coneFamily (shellProfile φ R) b w) b‖ ^ 2 ≤ D * R := by
  obtain ⟨A, hA0, hA⟩ := energy_derivative_pointwise_bound n hφ hs
  refine ⟨8 * A ^ 2, by positivity, ?_⟩
  intro R hR w
  have hR0 : 0 < R := by linarith
  calc
    ∫ b in (1 : ℝ)..2,
        ‖deriv (fun b => coneFamily (shellProfile φ R) b w) b‖ ^ 2 ≤
        (A * R) ^ 2 * (8 / R) := by
      refine energy_integral_le_of_localized
        (a := spatialNorm w / |temporal w|)
        (K := (A * R) ^ 2) (L := 8 / R)
        (sq_nonneg _) (by positivity) (fun b => sq_nonneg _) ?_ ?_
      · intro b hb
        have hh := (hA R hR w b hb).1
        have hp :
            0 ≤ A * R +
              ‖deriv (fun x => coneFamily (shellProfile φ R) x w) b‖ := by
          positivity
        have hprod := mul_nonneg (sub_nonneg.mpr hh) hp
        nlinarith only [hprod]
      · intro b hb hne
        apply (hA R hR w b hb).2
        intro hz
        exact hne (by simp [hz])
    _ = (8 * A ^ 2) * R := by
      field_simp [hR0.ne']

/-- At each frequency the shell of width `1/R` is met by the apertures of a set of length `C/R`. -/
theorem coneFamily_energy (n : ℕ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : ∀ y, φ y ≠ 0 → 1 / 8 < y ∧ y < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ w : Spacetime n,
      ∫ b in (1 : ℝ)..2, ‖coneFamily (shellProfile φ R) b w‖ ^ 2 ≤ C / R ∧
      ∫ b in (1 : ℝ)..2, ‖deriv (fun b => coneFamily (shellProfile φ R) b w) b‖ ^ 2 ≤ C * R ∧
      ‖coneFamily (shellProfile φ R) 1 w‖ ^ 2 ≤ C := by
  obtain ⟨M, hM0, hM⟩ := energy_profile_bound hφ.continuous hs
  obtain ⟨D, hD, hDE⟩ := energy_derivative_integral_bound n hφ hs
  refine ⟨D + 8 * (2 * M) ^ 2 + (2 * M) ^ 2, ?_, ?_⟩
  · nlinarith [sq_nonneg (2 * M)]
  · intro R hR w
    have hR0 : 0 < R := by linarith
    refine ⟨?_, ?_, ?_⟩
    · exact (energy_shell_integral_le hs hM R hR w).trans
        (div_le_div_of_nonneg_right
          (by nlinarith [sq_nonneg (2 * M)]) hR0.le)
    · exact (hDE R hR w).trans
        (mul_le_mul_of_nonneg_right
          (by nlinarith [sq_nonneg (2 * M)]) hR0.le)
    · exact (energy_coneFamily_norm_sq_le
        (Φ := shellProfile φ R) (fun y => hM (R * y)) 1 w).trans
          (by nlinarith [sq_nonneg (2 * M)])

end ConeMultiplier
