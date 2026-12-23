/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Many.Defs
public import ConeMultiplier.Upper.FamilySharp
public import ConeMultiplier.Upper.FamilyTwo
public import OAI.Analysis.Fourier.BochnerRiesz.LittlewoodPaleyEndpoint
public import OAI.Analysis.Fourier.BochnerRiesz.SchwartzDuality
public import OAI.Analysis.Fourier.BochnerRiesz.Pairing
public import OAI.Analysis.Fourier.BochnerRiesz.LittlewoodPaleyIntegral
public import OAI.Analysis.Fourier.SquareFunction.Shell.L2

/-!
# Signed sums of Littlewood-Paley pieces
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set Metric
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

private noncomputable def signedSymbol {d : ℕ} (χ : Space d → ℂ) (s : Finset ℤ)
    (ε : ℤ → ℂ) (w : Space d) : ℂ :=
  ∑ k ∈ s, ε k * χ ((2 : ℝ) ^ (-k) • w)

private theorem compactSupport_of_norm_bound {d : ℕ} {m : Space d → ℂ} {R : ℝ}
    (h : ∀ w, m w ≠ 0 → ‖w‖ ≤ R) : HasCompactSupport m := by
  change IsCompact (closure (Function.support m))
  apply (isCompact_closedBall (0 : Space d) R).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_closedBall
  intro w hw
  change m w ≠ 0 at hw
  simpa only [mem_closedBall, dist_zero_right] using h w hw

private theorem compactSupport_mul_right {d : ℕ} {a b : Space d → ℂ}
    (ha : HasCompactSupport a) : HasCompactSupport (fun w => a w * b w) := by
  change IsCompact (closure (Function.support (fun w => a w * b w)))
  apply (show IsCompact (closure (Function.support a)) from ha).of_isClosed_subset
    isClosed_closure
  apply closure_mono
  intro w hw
  change a w * b w ≠ 0 at hw
  change a w ≠ 0
  intro haw
  exact hw (by rw [haw, zero_mul])

private theorem annular_compactSupport {d N : ℕ} {χ : Space d → ℂ}
    (hχ : IsAnnular N χ) : HasCompactSupport χ := by
  exact compactSupport_of_norm_bound fun w hw => (hχ.annulus w hw).2

private theorem annular_norm_bounded {d N : ℕ} {χ : Space d → ℂ}
    (hχ : IsAnnular N χ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w, ‖χ w‖ ≤ M := by
  have hc : IsCompact (tsupport χ) := annular_compactSupport hχ
  obtain ⟨M, hM⟩ := (hc.image hχ.smooth.continuous.norm).bddAbove
  refine ⟨max 0 M, le_max_left _ _, ?_⟩
  intro w
  by_cases hw : χ w = 0
  · simpa only [hw, norm_zero] using (le_max_left 0 M)
  · have hws : w ∈ tsupport χ :=
      subset_closure (show w ∈ Function.support χ from hw)
    exact (hM ⟨w, hws, rfl⟩).trans (le_max_right _ _)

private theorem annular_inverse_hasSchwartz {d N : ℕ} {χ : Space d → ℂ}
    (hχ : IsAnnular N χ) :
    ∃ K : 𝓢(Space d, ℂ), (K : Space d → ℂ) = 𝓕⁻ χ := by
  refine ⟨𝓕⁻ ((annular_compactSupport hχ).toSchwartzMap hχ.smooth), ?_⟩
  rw [SchwartzMap.fourierInv_coe]
  rfl

/-- All normalized dilations of the inverse kernel have the bounds needed by `sum_sharp`. -/
private theorem annular_dilated_kernel_estimates {d N : ℕ} {χ : Space d → ℂ}
    (hχ : IsAnnular N χ) (q : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      (∀ k : ℤ, Differentiable ℝ
        (dilatedKernel (𝓕⁻ χ) ((2 : ℝ) ^ k))) ∧
      (∀ (k : ℤ) (u : Space d),
        ‖dilatedKernel (𝓕⁻ χ) ((2 : ℝ) ^ k) u‖ ≤
          C * ((2 : ℝ) ^ k) ^ d *
            ((2 : ℝ) ^ k * ‖u‖ + 1) ^ (-q)) ∧
      (∀ (k : ℤ) (u : Space d),
        ‖fderiv ℝ (dilatedKernel (𝓕⁻ χ) ((2 : ℝ) ^ k)) u‖ ≤
          C * (((2 : ℝ) ^ k) ^ d * (2 : ℝ) ^ k) *
            ((2 : ℝ) ^ k * ‖u‖ + 1) ^ (-q)) := by
  obtain ⟨K, hK⟩ := annular_inverse_hasSchwartz hχ
  obtain ⟨C, hC, hdec⟩ := schwartz_kernel_decay K q
  have hdiff : Differentiable ℝ (𝓕⁻ χ) := by
    rw [← hK]
    exact K.differentiable
  have hdec₀ : ∀ u : Space d,
      ‖𝓕⁻ χ u‖ ≤ C * (‖u‖ + 1) ^ (-q) := by
    intro u
    rw [← hK]
    exact (hdec u).1
  have hdec₁ : ∀ u : Space d,
      ‖fderiv ℝ (𝓕⁻ χ) u‖ ≤ C * (‖u‖ + 1) ^ (-q) := by
    intro u
    rw [← hK]
    exact (hdec u).2
  refine ⟨C, hC, ?_, ?_, ?_⟩
  · intro k
    exact differentiable_dilatedKernel hdiff _
  · intro k u
    exact dilatedKernel_decay (zpow_pos (by norm_num) k) hdec₀ u
  · intro k u
    exact dilatedKernel_derivative_decay (zpow_pos (by norm_num) k) hdiff hdec₁ u

private theorem annular_dilate_norm_bound {d N : ℕ} {χ : Space d → ℂ}
    (hχ : IsAnnular N χ) (k : ℤ) (w : Space d)
    (hw : χ ((2 : ℝ) ^ (-k) • w) ≠ 0) :
    ‖w‖ ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ (N : ℤ) := by
  have hk : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) _
  have hmk : 0 < (2 : ℝ) ^ (-k) := zpow_pos (by norm_num) _
  have hb := (hχ.annulus ((2 : ℝ) ^ (-k) • w) hw).2
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hmk] at hb
  calc
    ‖w‖ = (2 : ℝ) ^ k * ((2 : ℝ) ^ (-k) * ‖w‖) := by
      rw [zpow_neg, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hk), one_mul]
    _ ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ (N : ℤ) :=
      mul_le_mul_of_nonneg_left hb hk.le

private theorem annular_dilate_smooth {d N : ℕ} {χ : Space d → ℂ}
    (hχ : IsAnnular N χ) (k : ℤ) :
    ContDiff ℝ ∞ (dilateSymbol χ k) := by
  have hd : ContDiff ℝ ∞
      (fun w : Space d => (2 : ℝ) ^ (-k) • w) :=
    (show ContDiff ℝ ∞ (fun _ : Space d => (2 : ℝ) ^ (-k)) from
      contDiff_const).smul
      (show ContDiff ℝ ∞ (fun w : Space d => w) from contDiff_id)
  exact hχ.smooth.comp hd

private theorem annular_dilate_compact {d N : ℕ} {χ : Space d → ℂ}
    (hχ : IsAnnular N χ) (k : ℤ) :
    HasCompactSupport (dilateSymbol χ k) := by
  apply compactSupport_of_norm_bound
    (R := (2 : ℝ) ^ k * (2 : ℝ) ^ (N : ℤ))
  intro w hw
  exact annular_dilate_norm_bound hχ k w hw

private theorem annular_dilate_integrable {d N : ℕ} {χ : Space d → ℂ}
    (hχ : IsAnnular N χ) (k : ℤ) :
    Integrable (dilateSymbol χ k) := by
  exact ((annular_dilate_compact hχ k).toSchwartzMap
    (annular_dilate_smooth hχ k)).integrable

private theorem annular_symbolOp_eq_convolve {d N : ℕ} {χ : Space d → ℂ}
    (hχ : IsAnnular N χ) (k : ℤ) (f : 𝓢(Space d, ℂ)) (x : Space d) :
    symbolOp (dilateSymbol χ k) f x =
      convolveKernel (𝓕⁻ (dilateSymbol χ k)) f x := by
  have h := (inverseFourier_smul_eq_convolve
    (m := dilateSymbol χ k) (f := (f : Space d → ℂ))
    (annular_dilate_integrable hχ k) f.integrable x).2
  simpa only [symbolOp, smul_eq_mul, mul_comm] using h

private theorem signedSymbol_smooth {d N : ℕ} {χ : Space d → ℂ}
    (hχ : IsAnnular N χ) (s : Finset ℤ) (ε : ℤ → ℂ) :
    ContDiff ℝ ∞ (signedSymbol χ s ε) := by
  classical
  unfold signedSymbol
  apply ContDiff.sum
  intro k _
  have hd : ContDiff ℝ ∞
      (fun w : Space d => (2 : ℝ) ^ (-k) • w) := by
    exact
      (show ContDiff ℝ ∞ (fun _ : Space d => (2 : ℝ) ^ (-k)) from
        contDiff_const).smul
        (show ContDiff ℝ ∞ (fun w : Space d => w) from contDiff_id)
  exact contDiff_const.mul (hχ.smooth.comp hd)

private theorem signedSymbol_compact {d N : ℕ} {χ : Space d → ℂ}
    (hχ : IsAnnular N χ) (s : Finset ℤ) (ε : ℤ → ℂ) :
    HasCompactSupport (signedSymbol χ s ε) := by
  classical
  let R : ℝ := ∑ k ∈ s, (2 : ℝ) ^ k * (2 : ℝ) ^ (N : ℤ)
  apply compactSupport_of_norm_bound (R := R)
  intro w hw
  by_contra h
  apply hw
  unfold signedSymbol
  apply Finset.sum_eq_zero
  intro k hk
  have hz : χ ((2 : ℝ) ^ (-k) • w) = 0 := by
    by_contra hn
    apply h
    calc
      ‖w‖ ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ (N : ℤ) :=
        annular_dilate_norm_bound hχ k w hn
      _ ≤ R := by
        dsimp [R]
        exact Finset.single_le_sum
          (f := fun j : ℤ => (2 : ℝ) ^ j * (2 : ℝ) ^ (N : ℤ))
          (fun j _ => by positivity) hk
  rw [hz, mul_zero]

private theorem signedSymbol_even {d N : ℕ} {χ : Space d → ℂ}
    (hχ : IsAnnular N χ) (s : Finset ℤ) (ε : ℤ → ℂ) :
    ∀ w, signedSymbol χ s ε (-w) = signedSymbol χ s ε w := by
  intro w
  unfold signedSymbol
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_neg, hχ.even]

/-- Finite overlap gives a bound independent of the number of signed pieces. -/
private theorem signedSymbol_norm_le {d N : ℕ} {χ : Space d → ℂ}
    (hχ : IsAnnular N χ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ w, ‖χ w‖ ≤ M) (s : Finset ℤ) (ε : ℤ → ℂ)
    (hε : ∀ k, ‖ε k‖ ≤ 1) (w : Space d) :
    ‖signedSymbol χ s ε w‖ ≤ (2 * (N : ℝ) + 1) * M := by
  classical
  let a := s.filter (fun k => χ ((2 : ℝ) ^ (-k) • w) ≠ 0)
  have he : signedSymbol χ s ε w =
      ∑ k ∈ a, ε k * χ ((2 : ℝ) ^ (-k) • w) := by
    unfold signedSymbol
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro k hk hka
    have hz : χ ((2 : ℝ) ^ (-k) • w) = 0 := by
      by_contra hn
      exact hka (Finset.mem_filter.mpr ⟨hk, hn⟩)
    rw [hz, mul_zero]
  rw [he]
  calc
    ‖∑ k ∈ a, ε k * χ ((2 : ℝ) ^ (-k) • w)‖ ≤
        ∑ k ∈ a, ‖ε k * χ ((2 : ℝ) ^ (-k) • w)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ k ∈ a, M := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul]
      calc
        ‖ε k‖ * ‖χ ((2 : ℝ) ^ (-k) • w)‖ ≤
            1 * ‖χ ((2 : ℝ) ^ (-k) • w)‖ :=
          mul_le_mul_of_nonneg_right (hε k) (norm_nonneg _)
        _ ≤ M := by
          simpa only [one_mul] using hbound ((2 : ℝ) ^ (-k) • w)
    _ = (a.card : ℝ) * M := by simp
    _ ≤ (2 * (N : ℝ) + 1) * M := by
      apply mul_le_mul_of_nonneg_right _ hM
      exact_mod_cast card_dyadic_annular_support_le χ hχ.annulus s w

private noncomputable def signedFrequency {d N : ℕ} {χ : Space d → ℂ}
    (hχ : IsAnnular N χ) (s : Finset ℤ) (ε : ℤ → ℂ)
    (f : 𝓢(Space d, ℂ)) : 𝓢(Space d, ℂ) :=
  (compactSupport_mul_right (b := fun w => (𝓕 f : 𝓢(Space d, ℂ)) w)
    (signedSymbol_compact hχ s ε)).toSchwartzMap
      ((signedSymbol_smooth hχ s ε).mul
        ((𝓕 f : 𝓢(Space d, ℂ)).smooth ⊤))

private theorem signedFrequency_coe {d N : ℕ} {χ : Space d → ℂ}
    (hχ : IsAnnular N χ) (s : Finset ℤ) (ε : ℤ → ℂ)
    (f : 𝓢(Space d, ℂ)) :
    (signedFrequency hχ s ε f : Space d → ℂ) =
      fun w => signedSymbol χ s ε w * (𝓕 f : 𝓢(Space d, ℂ)) w := by
  rfl

private theorem signedSymbol_frequency_integrable {d N : ℕ} {χ : Space d → ℂ}
    (hχ : IsAnnular N χ) (s : Finset ℤ) (ε : ℤ → ℂ)
    (f : 𝓢(Space d, ℂ)) :
    Integrable (fun w => signedSymbol χ s ε w * (𝓕 f : 𝓢(Space d, ℂ)) w) := by
  rw [← signedFrequency_coe hχ s ε f]
  exact (signedFrequency hχ s ε f).integrable

private theorem signedSymbol_hasSchwartz {d N : ℕ} {χ : Space d → ℂ}
    (hχ : IsAnnular N χ) (s : Finset ℤ) (ε : ℤ → ℂ)
    (f : 𝓢(Space d, ℂ)) :
    ∃ F : 𝓢(Space d, ℂ),
      (F : Space d → ℂ) = symbolOp (signedSymbol χ s ε) f := by
  refine ⟨𝓕⁻ (signedFrequency hχ s ε f), ?_⟩
  rw [SchwartzMap.fourierInv_coe, signedFrequency_coe]
  simp only [symbolOp, SchwartzMap.fourier_coe]

private theorem signedSymbol_memLp {d N : ℕ} {χ : Space d → ℂ}
    (hχ : IsAnnular N χ) (s : Finset ℤ) (ε : ℤ → ℂ)
    (f : 𝓢(Space d, ℂ)) (r : ℝ≥0∞) :
    MemLp (symbolOp (signedSymbol χ s ε) f) r volume := by
  obtain ⟨F, hF⟩ := signedSymbol_hasSchwartz hχ s ε f
  rw [← hF]
  exact F.memLp r

private theorem signedSymbol_continuous {d N : ℕ} {χ : Space d → ℂ}
    (hχ : IsAnnular N χ) (s : Finset ℤ) (ε : ℤ → ℂ)
    (f : 𝓢(Space d, ℂ)) :
    Continuous (symbolOp (signedSymbol χ s ε) f) := by
  obtain ⟨F, hF⟩ := signedSymbol_hasSchwartz hχ s ε f
  rw [← hF]
  exact F.continuous

private theorem signedSymbol_integral_pairing {d N : ℕ} {χ : Space d → ℂ}
    (hχ : IsAnnular N χ) (s : Finset ℤ) (ε : ℤ → ℂ)
    (f g : 𝓢(Space d, ℂ)) :
    (∫ x, g x * symbolOp (signedSymbol χ s ε) f x) =
      ∫ x, f x * symbolOp (signedSymbol χ s ε) g x := by
  simpa only [symbolOp, SchwartzMap.fourier_coe] using
    even_multiplier_integral_pairing (signedSymbol_even hχ s ε) f g
      (signedSymbol_frequency_integrable hχ s ε f)
      (signedSymbol_frequency_integrable hχ s ε g)

/-- The finite signed multiplier is the finite signed sum of the individual multipliers. -/
private theorem signedSymbol_op_eq_sum {d N : ℕ} {χ : Space d → ℂ}
    (hχ : IsAnnular N χ) (s : Finset ℤ) (ε : ℤ → ℂ)
    (f : 𝓢(Space d, ℂ)) (x : Space d) :
    symbolOp (signedSymbol χ s ε) f x =
      ∑ k ∈ s, ε k * symbolOp (dilateSymbol χ k) f x := by
  have hi (k : ℤ) :
      Integrable (fun w => ε k *
        (dilateSymbol χ k w * 𝓕 (f : Space d → ℂ) w)) := by
    simpa only [signedSymbol, Finset.sum_singleton, dilateSymbol,
      mul_assoc, SchwartzMap.fourier_coe] using
      signedSymbol_frequency_integrable hχ {k} ε f
  have he :
      (fun w => signedSymbol χ s ε w * 𝓕 (f : Space d → ℂ) w) =
        fun w => ∑ k ∈ s, ε k *
          (dilateSymbol χ k w * 𝓕 (f : Space d → ℂ) w) := by
    funext w
    simp only [signedSymbol, Finset.sum_mul, mul_assoc, dilateSymbol]
  change (𝓕⁻ (fun w =>
    signedSymbol χ s ε w * 𝓕 (f : Space d → ℂ) w)) x = _
  rw [he, fourierInv_finset_sum s _ (fun k _ => hi k)]
  apply Finset.sum_congr rfl
  intro k _
  rw [fourierInv_const_mul]
  rfl

private theorem signedSymbol_op_eq_sum_convolve {d N : ℕ} {χ : Space d → ℂ}
    (hχ : IsAnnular N χ) (s : Finset ℤ) (ε : ℤ → ℂ)
    (f : 𝓢(Space d, ℂ)) (x : Space d) :
    symbolOp (signedSymbol χ s ε) f x =
      ∑ k ∈ s, ε k *
        convolveKernel (𝓕⁻ (dilateSymbol χ k)) f x := by
  rw [signedSymbol_op_eq_sum hχ s ε f x]
  apply Finset.sum_congr rfl
  intro k _
  rw [annular_symbolOp_eq_convolve hχ k f x]

/-- Convert a squared-integral estimate into the corresponding `eLpNorm` estimate. -/
private theorem eLpNorm_two_le_of_integral_sq_le {d : ℕ}
    {u v : Space d → ℂ}
    (hu : AEStronglyMeasurable u volume)
    (hv : AEStronglyMeasurable v volume)
    (hup : MemLp u 2 volume) (hvp : MemLp v 2 volume)
    {B : ℝ} (hB : 0 ≤ B)
    (h : (∫ x, ‖u x‖ ^ 2) ≤ B ^ 2 * ∫ x, ‖v x‖ ^ 2) :
    eLpNorm u 2 volume ≤ ENNReal.ofReal B * eLpNorm v 2 volume := by
  have hu₂ : eLpNorm u 2 volume ^ (2 : ℕ) =
      ENNReal.ofReal (∫ x, ‖u x‖ ^ 2) := by
    simpa using
      (eLpNorm_two_rpow_general volume hu).trans
        (lintegral_enorm_two_eq_ofReal_integral hup)
  have hv₂ : eLpNorm v 2 volume ^ (2 : ℕ) =
      ENNReal.ofReal (∫ x, ‖v x‖ ^ 2) := by
    simpa using
      (eLpNorm_two_rpow_general volume hv).trans
        (lintegral_enorm_two_eq_ofReal_integral hvp)
  have hpow : eLpNorm u 2 volume ^ (2 : ℕ) ≤
      (ENNReal.ofReal B * eLpNorm v 2 volume) ^ (2 : ℕ) := by
    calc
      _ = ENNReal.ofReal (∫ x, ‖u x‖ ^ 2) := hu₂
      _ ≤ ENNReal.ofReal (B ^ 2 * ∫ x, ‖v x‖ ^ 2) :=
        ENNReal.ofReal_le_ofReal h
      _ = (ENNReal.ofReal B * eLpNorm v 2 volume) ^ (2 : ℕ) := by
        rw [mul_pow, hv₂, ENNReal.ofReal_mul (sq_nonneg B)]
        simp only [pow_two, ENNReal.ofReal_mul hB]
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
  simpa using hpow

/-- Plancherel and the uniform pointwise symbol bound give the squared `L²` estimate. -/
private theorem signedSymbol_integral_sq_le {d N : ℕ} {χ : Space d → ℂ}
    (hχ : IsAnnular N χ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ w, ‖χ w‖ ≤ M) (s : Finset ℤ) (ε : ℤ → ℂ)
    (hε : ∀ k, ‖ε k‖ ≤ 1) (f : 𝓢(Space d, ℂ)) :
    (∫ x, ‖symbolOp (signedSymbol χ s ε) f x‖ ^ 2) ≤
      ((2 * (N : ℝ) + 1) * M) ^ 2 * ∫ x, ‖f x‖ ^ 2 := by
  let m : Space d → ℂ := signedSymbol χ s ε
  let B : ℝ := (2 * (N : ℝ) + 1) * M
  let u : WaveL2 d := f.toLp 2 volume
  have hu : (u : Space d → ℂ) =ᵐ[volume] (f : Space d → ℂ) :=
    f.coeFn_toLp 2 volume
  have hm : Continuous m := (signedSymbol_smooth hχ s ε).continuous
  have hc : HasCompactSupport m := signedSymbol_compact hχ s ε
  have hB : 0 ≤ B := mul_nonneg (by positivity) hM
  have hpoint : ∀ᵐ w ∂volume, ‖m w‖ ≤ B :=
    Eventually.of_forall fun w => signedSymbol_norm_le hχ hM hbound s ε hε w
  have hmf : MemLp
      (fun ξ => m ξ * ((Lp.fourierTransformₗᵢ (Space d) ℂ) u) ξ) 2 volume :=
    memLp_mul_bounded_symbol m hm.aestronglyMeasurable B hpoint
      ((Lp.fourierTransformₗᵢ (Space d) ℂ) u)
  have hop : ‖fourierMultiplierL2 m u hmf‖ ≤ B * ‖u‖ :=
    norm_fourierMultiplierL2_le m u hm.aestronglyMeasurable B hB hpoint
  calc
    (∫ x, ‖symbolOp m f x‖ ^ 2) = ‖fourierMultiplierL2 m u hmf‖ ^ 2 := by
      simpa only [symbolOp] using
        integral_norm_sq_inverse_fourier_mul_repr u hu hm hc f.integrable hmf
    _ ≤ (B * ‖u‖) ^ 2 := by
      gcongr
    _ = B ^ 2 * ∫ x, ‖f x‖ ^ 2 := by
      rw [mul_pow, integral_norm_sq_of_ae_L2 u (f : Space d → ℂ) hu]

private theorem signed_littlewoodPaley_two {d N : ℕ} [NeZero d]
    {χ : Space d → ℂ} (hχ : IsAnnular N χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Finset ℤ) (ε : ℤ → ℂ), (∀ k, ‖ε k‖ ≤ 1) →
      ∀ f : 𝓢(Space d, ℂ),
        eLpNorm (symbolOp (signedSymbol χ s ε) f) 2 volume ≤
          ENNReal.ofReal C * eLpNorm f 2 volume := by
  obtain ⟨M, hM, hbound⟩ := annular_norm_bounded hχ
  have hB : 0 ≤ (2 * (N : ℝ) + 1) * M := mul_nonneg (by positivity) hM
  refine ⟨(2 * (N : ℝ) + 1) * M, hB, ?_⟩
  intro s ε hε f
  exact eLpNorm_two_le_of_integral_sq_le
    (signedSymbol_continuous hχ s ε f).aestronglyMeasurable
    f.continuous.aestronglyMeasurable
    (signedSymbol_memLp hχ s ε f 2) (f.memLp 2 volume) hB
    (signedSymbol_integral_sq_le hχ hM hbound s ε hε f)

/-- The signs can be placed on the inputs of the unsigned convolution operators. -/
private theorem sqSum_const_mul_le {d : ℕ} (s : Finset ℤ)
    (ε : ℤ → ℂ) (hε : ∀ k, ‖ε k‖ ≤ 1)
    (g : ℤ → Space d → ℂ) (x : Space d) :
    sqSum s (fun k y => ε k * g k y) x ≤ sqSum s g x := by
  unfold sqSum
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro k _
  have hle : ‖ε k * g k x‖ ≤ ‖g k x‖ := by
    rw [norm_mul]
    calc
      ‖ε k‖ * ‖g k x‖ ≤ 1 * ‖g k x‖ :=
        mul_le_mul_of_nonneg_right (hε k) (norm_nonneg _)
      _ = ‖g k x‖ := one_mul _
  nlinarith [norm_nonneg (ε k * g k x), norm_nonneg (g k x)]

private theorem eLpNorm_sqSum_const_mul_le {d : ℕ} (s : Finset ℤ)
    (ε : ℤ → ℂ) (hε : ∀ k, ‖ε k‖ ≤ 1)
    (g : ℤ → Space d → ℂ) (hg : ∀ k, Measurable (g k))
    (r : ℝ≥0∞) :
    eLpNorm (sqSum s (fun k y => ε k * g k y)) r volume ≤
      eLpNorm (sqSum s g) r volume := by
  apply eLpNorm_mono_ae
    (measurable_sqSum s (fun k => measurable_const.mul (hg k))).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (sqSum_nonneg _ _ _),
      Real.norm_of_nonneg (sqSum_nonneg _ _ _)]
    exact sqSum_const_mul_le s ε hε g x

private theorem exists_nat_kernel_exponent (C : ℝ) :
    ∃ L : ℕ, 1 ≤ L ∧ C ≤ (2 : ℝ) ^ L := by
  have hpow : ∀ n : ℕ, (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
        rw [pow_succ]
        push_cast
        have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
        nlinarith
  obtain ⟨n, hn⟩ := exists_nat_gt C
  refine ⟨n + 1, by omega, ?_⟩
  have hp := hpow (n + 1)
  push_cast at hp
  linarith

/-- Once the arbitrary-input `L²` synthesis estimate is available, `sum_sharp` supplies
the unsigned-kernel synthesis estimate on Schwartz inputs at every `p > 2`. -/
private theorem annular_synthesis_gt_two_of_L2 {d N : ℕ} [NeZero d]
    {χ : Space d → ℂ} (hχ : IsAnnular N χ) {p : ℝ} (hp : 2 < p)
    {B₂ : ℝ≥0∞} (hB₂ : B₂ ≠ ⊤)
    (htwo : ∀ (s : Finset ℤ) (g : ℤ → Space d → ℂ),
      (∀ k, Measurable (g k)) → (∀ k, Integrable (g k)) →
      (∀ k, MemLp (g k) 2 volume) →
      eLpNorm (fun x => ∑ k ∈ s,
        convolveKernel (dilatedKernel (𝓕⁻ χ) ((2 : ℝ) ^ k)) (g k) x) 2 volume ≤
        B₂ * eLpNorm (sqSum s g) 2 volume) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ (s : Finset ℤ) (F : ℤ → 𝓢(Space d, ℂ)),
      eLpNorm (fun x => ∑ k ∈ s,
        convolveKernel (dilatedKernel (𝓕⁻ χ) ((2 : ℝ) ^ k)) (F k) x)
          (ENNReal.ofReal p) volume ≤
        B * eLpNorm (sqSum s (fun k => (F k : Space d → ℂ)))
          (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, hKd, hK, hK'⟩ :=
    annular_dilated_kernel_estimates hχ ((d : ℝ) + 2)
  obtain ⟨L, hL, hCL⟩ := exists_nat_kernel_exponent C
  obtain ⟨κ, hκ⟩ := annular_inverse_hasSchwartz hχ
  have hK₀c : Continuous (𝓕⁻ χ) := by
    rw [← hκ]
    exact κ.continuous
  have hK₀i : Integrable (𝓕⁻ χ) := by
    rw [← hκ]
    exact κ.integrable
  have hK₀b : BddAbove (range fun x => ‖𝓕⁻ χ x‖) := by
    obtain ⟨A, hA, hdec⟩ := schwartz_kernel_decay κ 0
    refine ⟨A, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [← hκ]
    simpa using (hdec x).1
  let Bp : ℝ≥0∞ := eLpNorm (𝓕⁻ χ) 1 volume
  have hBp : Bp ≠ ⊤ := by
    dsimp [Bp]
    rw [← hκ]
    exact (κ.memLp 1 volume).eLpNorm_ne_top
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith)
  have hbase : ∀ g : Space d → ℂ,
      Integrable g → MemLp g (ENNReal.ofReal p) volume →
      eLpNorm (convolveKernel (𝓕⁻ χ) g) (ENNReal.ofReal p) volume ≤
        Bp * eLpNorm g (ENNReal.ofReal p) volume := by
    intro g hgi hgp
    exact convolution_bound_of_schwartz_ae hK₀c hK₀i hK₀b hp1
      ENNReal.ofReal_ne_top hBp
      (fun f => eLpNorm_convolveKernel_le hK₀c f.continuous.measurable hp1
        ENNReal.ofReal_ne_top)
      hgi hgp
  obtain ⟨D, hD, hsharp⟩ :=
    sum_sharp d (q := (d : ℝ) + 2) hp (by linarith)
  have hfactor : 1 + B₂ + (L : ℝ≥0∞) * Bp ≠ ⊤ := by
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr ⟨by simp, hB₂⟩,
        ENNReal.mul_ne_top (by simp) hBp⟩
  refine ⟨D * (1 + B₂ + (L : ℝ≥0∞) * Bp),
    ENNReal.mul_ne_top hD hfactor, ?_⟩
  intro s F
  have hsub : ∀ s' ⊆ s, ∀ g : ℤ → Space d → ℂ,
      (∀ k, Measurable (g k)) → (∀ k, Integrable (g k)) →
      (∀ k, MemLp (g k) 2 volume) →
      eLpNorm (fun x => ∑ k ∈ s',
        convolveKernel (dilatedKernel (𝓕⁻ χ) ((2 : ℝ) ^ k)) (g k) x) 2 volume ≤
        B₂ * eLpNorm (sqSum s g) 2 volume := by
    intro s' hs' g hg₁ hg₂ hg₃
    refine (htwo s' g hg₁ hg₂ hg₃).trans
      (mul_le_mul_right (eLpNorm_mono_ae
        (measurable_sqSum s' hg₁).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)) _)
    rw [Real.norm_of_nonneg (sqSum_nonneg _ _ _),
      Real.norm_of_nonneg (sqSum_nonneg _ _ _)]
    exact Real.sqrt_le_sqrt
      (Finset.sum_le_sum_of_subset_of_nonneg hs' fun _ _ _ => by positivity)
  have hscale : ∀ k ∈ s,
      eLpNorm
        (convolveKernel (dilatedKernel (𝓕⁻ χ) ((2 : ℝ) ^ k)) (F k))
        (ENNReal.ofReal p) volume ≤
      Bp * eLpNorm (F k) (ENNReal.ofReal p) volume := by
    intro k _
    exact convolve_dilatedKernel_bound (𝓕⁻ χ) (F k)
      (p := ENNReal.ofReal p) (B := Bp) (a := (2 : ℝ) ^ k)
      (F k).integrable ((F k).memLp (ENNReal.ofReal p) volume)
      hbase (zpow_pos (by norm_num) k)
  have hFb : ∀ k, BddAbove (range fun x => ‖F k x‖) := by
    intro k
    obtain ⟨A, hA, hdec⟩ := schwartz_kernel_decay (F k) 0
    refine ⟨A, ?_⟩
    rintro _ ⟨x, rfl⟩
    simpa using (hdec x).1
  exact hsharp ℂ s
    (fun k => dilatedKernel (𝓕⁻ χ) ((2 : ℝ) ^ k))
    (fun k => (F k : Space d → ℂ)) C L hC.le hL hCL hKd hK hK'
    (fun k => (F k).continuous.measurable)
    (fun k => (F k).integrable)
    (fun k => (F k).memLp 2 volume) hFb B₂ Bp hB₂ hsub hscale

/-- The inverse Fourier transform of a dyadically dilated symbol is the
corresponding normalized kernel dilation. -/
private theorem annular_fourierInv_dilate {d : ℕ} (m : Space d → ℂ) (k : ℤ) :
    𝓕⁻ (dilateSymbol m k) = dilatedKernel (𝓕⁻ m) ((2 : ℝ) ^ k) := by
  funext z
  set r : ℝ := (2 : ℝ) ^ (-k) with hr
  have hr0 : 0 < r := by positivity
  have h2 : (2 : ℝ) ^ k = r⁻¹ := by rw [hr, zpow_neg, inv_inv]
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure (Space d))
    (fun v => Real.fourierChar (inner ℝ v (r⁻¹ • z)) • m v) r (hR := hr0.le)
  rw [dilatedKernel, h2, Real.fourierInv_eq, Real.fourierInv_eq]
  have hl : ∀ v : Space d,
      Real.fourierChar (inner ℝ (r • v) (r⁻¹ • z)) • m (r • v) =
        Real.fourierChar (inner ℝ v z) • dilateSymbol m k v := by
    intro v
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      mul_inv_cancel₀ hr0.ne', one_mul]
    rfl
  simp only [hl, Space, finrank_euclideanSpace, Fintype.card_fin] at h
  rw [h, inv_pow, Complex.real_smul]
  rfl

/-- Enlarge the annulus by one octave and choose a smooth cutoff equal to one
on the support of the original symbol. Evenness of this auxiliary cutoff is not needed. -/
private theorem annular_enlarged_cutoff {d N : ℕ} {χ : Space d → ℂ}
    (hχ : IsAnnular N χ) :
    ∃ ψ : Space d → ℂ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      (∀ w, ψ w ≠ 0 →
        (2 : ℝ) ^ (-((N + 1 : ℕ) : ℤ)) ≤ ‖w‖ ∧
          ‖w‖ ≤ (2 : ℝ) ^ ((N + 1 : ℕ) : ℤ)) ∧
      (∀ w, χ w ≠ 0 → ψ w = 1) := by
  have hlo :
      (2 : ℝ) ^ (-((N + 1 : ℕ) : ℤ)) < (2 : ℝ) ^ (-(N : ℤ)) :=
    (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr (by omega)
  have hmid : (2 : ℝ) ^ (-(N : ℤ)) ≤ (2 : ℝ) ^ (N : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hhi :
      (2 : ℝ) ^ (N : ℤ) < (2 : ℝ) ^ ((N + 1 : ℕ) : ℤ) :=
    (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr (by omega)
  obtain ⟨ψ, hψ, hcψ, _, hone, hband⟩ :=
    exists_annular_cutoff (n := d)
      (a := (2 : ℝ) ^ (-((N + 1 : ℕ) : ℤ)))
      (b := (2 : ℝ) ^ (-(N : ℤ)))
      (c := (2 : ℝ) ^ (N : ℤ))
      (d := (2 : ℝ) ^ ((N + 1 : ℕ) : ℤ))
      (zpow_pos (by norm_num) _) hlo hmid hhi
  refine ⟨ψ, hψ, hcψ, ?_, ?_⟩
  · intro w hw
    exact ⟨(hband w hw).1.le, (hband w hw).2.le⟩
  · intro w hw
    exact hone w (hχ.annulus w hw).1 (hχ.annulus w hw).2

/-- The annular projection with its scale adjusted to the cycles-frequency convention. -/
private noncomputable def cycleProject {d : ℕ} (ψ : Space d → ℂ) (k : ℤ)
    (f : 𝓢(Space d, ℂ)) : 𝓢(Space d, ℂ) :=
  annularProject ψ ((2 * Real.pi)⁻¹ * (2 : ℝ) ^ (-k)) f

private theorem fourier_cycleProject {d : ℕ} {ψ : Space d → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (k : ℤ) (f : 𝓢(Space d, ℂ)) (w : Space d) :
    (𝓕 (cycleProject ψ k f) : 𝓢(Space d, ℂ)) w =
      ψ ((2 : ℝ) ^ (-k) • w) * (𝓕 f : 𝓢(Space d, ℂ)) w := by
  have hpi : 0 < (2 : ℝ) * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have he :
      ((2 * Real.pi)⁻¹ * (2 : ℝ) ^ (-k)) * (2 * Real.pi) =
        (2 : ℝ) ^ (-k) := by
    calc
      _ = ((2 * Real.pi)⁻¹ * (2 * Real.pi)) * (2 : ℝ) ^ (-k) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (ne_of_gt hpi), one_mul]
  simpa only [cycleProject, smul_smul, he] using
    fourier_annularProject
      (h := (2 * Real.pi)⁻¹ * (2 : ℝ) ^ (-k)) hψ hcψ
      (mul_pos (inv_pos.mpr hpi) (zpow_pos (by norm_num) (-k))) f w

/-- The finite Hilbert norm is the square sum used by `sum_sharp`. -/
private theorem vectorNorm_finset_eq_sqSum {d : ℕ}
    (s : Finset ℤ) (g : ℤ → Space d → ℂ) (x : Space d) :
    vectorNorm (fun i : s => g i.val x) = sqSum s g x := by
  calc
    vectorNorm (fun i : s => g i.val x) =
        √((vectorNorm (fun i : s => g i.val x)) ^ 2) :=
      (Real.sqrt_sq
        (show 0 ≤ vectorNorm (fun i : s => g i.val x) from norm_nonneg _)).symm
    _ = sqSum s g x := by
      rw [vectorNorm_sq]
      change √(∑ i ∈ s.attach, ‖g i.val x‖ ^ 2) =
        √(∑ k ∈ s, ‖g k x‖ ^ 2)
      exact congrArg Real.sqrt
        (Finset.sum_attach s (fun k : ℤ => ‖g k x‖ ^ 2))

/-- The adjusted projections obey the usual annular square-function estimate. -/
private theorem cycleProject_sqSum_bound {d N : ℕ} [NeZero d]
    {ψ : Space d → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hband : ∀ w, ψ w ≠ 0 →
      (2 : ℝ) ^ (-(N : ℤ)) ≤ ‖w‖ ∧ ‖w‖ ≤ (2 : ℝ) ^ (N : ℤ))
    {p : ℝ} (hp : 2 < p) :
    ∃ A : ℝ, 0 < A ∧ ∀ (s : Finset ℤ) (f : 𝓢(Space d, ℂ)),
      eLpNorm (sqSum s (fun k => (cycleProject ψ k f : Space d → ℂ)))
        (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨A, hA, hbound⟩ :=
    littlewoodPaley_annular_projection_uniform_dilation_ge_two hψ hcψ hband hp.le
  refine ⟨A, hA, ?_⟩
  intro s f
  have hpi : 0 < (2 : ℝ) * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hnorm := hbound ((2 * Real.pi)⁻¹) (inv_pos.mpr hpi) s f
  change eLpNorm
      (fun x => vectorNorm (fun i : s => cycleProject ψ i.val f x))
      (ENNReal.ofReal p) volume ≤
    ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) volume at hnorm
  have he :
      (fun x => vectorNorm (fun i : s => cycleProject ψ i.val f x)) =
        sqSum s (fun k => (cycleProject ψ k f : Space d → ℂ)) := by
    funext x
    exact vectorNorm_finset_eq_sqSum s
      (fun k => (cycleProject ψ k f : Space d → ℂ)) x
  rw [he] at hnorm
  exact hnorm

/-- The enlarged projection does not change the output of the original multiplier. -/
private theorem annular_symbolOp_cycleProject {d : ℕ} {χ ψ : Space d → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hone : ∀ w, χ w ≠ 0 → ψ w = 1)
    (k : ℤ) (f : 𝓢(Space d, ℂ)) :
    symbolOp (dilateSymbol χ k) (cycleProject ψ k f) =
      symbolOp (dilateSymbol χ k) f := by
  have hfour (w : Space d) :
      𝓕 (cycleProject ψ k f : Space d → ℂ) w =
        ψ ((2 : ℝ) ^ (-k) • w) * 𝓕 (f : Space d → ℂ) w := by
    simpa only [SchwartzMap.fourier_coe] using fourier_cycleProject hψ hcψ k f w
  unfold symbolOp
  apply congrArg (fun a : Space d → ℂ => 𝓕⁻ a)
  funext w
  rw [hfour]
  simp only [dilateSymbol]
  by_cases hw : χ ((2 : ℝ) ^ (-k) • w) = 0
  · simp only [hw, zero_mul]
  · rw [hone _ hw, one_mul]

private theorem convolveKernel_const_mul {d : ℕ}
    (K f : Space d → ℂ) (c : ℂ) (x : Space d) :
    convolveKernel K (fun y => c * f y) x = c * convolveKernel K f x := by
  simp only [convolveKernel, smul_eq_mul, mul_assoc, integral_const_mul]

/-- Place the signs on the projected Schwartz inputs, leaving the kernels unsigned. -/
private theorem signedSymbol_eq_projected_synthesis {d N : ℕ} {χ ψ : Space d → ℂ}
    (hχ : IsAnnular N χ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hone : ∀ w, χ w ≠ 0 → ψ w = 1)
    (s : Finset ℤ) (ε : ℤ → ℂ) (f : 𝓢(Space d, ℂ)) :
    symbolOp (signedSymbol χ s ε) f =
      fun x => ∑ k ∈ s,
        convolveKernel (dilatedKernel (𝓕⁻ χ) ((2 : ℝ) ^ k))
          (ε k • cycleProject ψ k f : 𝓢(Space d, ℂ)) x := by
  funext x
  rw [signedSymbol_op_eq_sum hχ s ε f x]
  apply Finset.sum_congr rfl
  intro k _
  rw [← annular_fourierInv_dilate χ k]
  change ε k * symbolOp (dilateSymbol χ k) f x =
    convolveKernel (𝓕⁻ (dilateSymbol χ k))
      (fun y => ε k * cycleProject ψ k f y) x
  rw [convolveKernel_const_mul,
    ← annular_symbolOp_eq_convolve hχ k (cycleProject ψ k f) x,
    congrFun (annular_symbolOp_cycleProject hψ hcψ hone k f) x]

private theorem annular_const_symbolFamily {d N : ℕ} {χ : Space d → ℂ}
    (hχ : IsAnnular N χ) :
    SymbolFamily N (fun _ : ℝ => χ) := by
  refine ⟨hχ.smooth.comp contDiff_snd, ?_⟩
  intro _ w hw
  exact hχ.annulus w hw

/-- Evaluation of the convolution for a constant family gives the scalar convolution. -/
private theorem annular_familyKernel_convolve_apply {d N : ℕ} {χ : Space d → ℂ}
    (hχ : IsAnnular N χ) (A : Finset ℝ) (k : ℤ)
    {f : Space d → ℂ} (hf : Integrable f) (x : Space d) (a : A) :
    convolveKernel (familyKernel (fun _ : ℝ => χ) A k) f x a =
      convolveKernel (𝓕⁻ (dilateSymbol χ k)) f x := by
  exact eval_integral
    (f := fun y => f y • familyKernel (fun _ : ℝ => χ) A k (x - y))
    (fun _ => (inverseFourier_smul_eq_convolve
      (annular_dilate_integrable hχ k) hf x).1) a

private theorem annular_dilated_convolve_continuous {d N : ℕ} {χ : Space d → ℂ}
    (hχ : IsAnnular N χ) (k : ℤ)
    {f : Space d → ℂ} (hf : Integrable f) :
    Continuous (convolveKernel (dilatedKernel (𝓕⁻ χ) ((2 : ℝ) ^ k)) f) := by
  obtain ⟨C, _, hKd, hK, _⟩ := annular_dilated_kernel_estimates hχ 0
  apply continuous_convolveKernel hf (hKd k).continuous
  refine ⟨C * ((2 : ℝ) ^ k) ^ d, ?_⟩
  rintro _ ⟨x, rfl⟩
  simpa using hK k x

/-- The outstanding finite-overlap estimate is entirely an `L²` synthesis statement. -/
private theorem annular_synthesis_two {d N : ℕ} [NeZero d]
    {χ : Space d → ℂ} (hχ : IsAnnular N χ) :
    ∃ B₂ : ℝ≥0∞, B₂ ≠ ⊤ ∧
      ∀ (s : Finset ℤ) (g : ℤ → Space d → ℂ),
        (∀ k, Measurable (g k)) → (∀ k, Integrable (g k)) →
        (∀ k, MemLp (g k) 2 volume) →
        eLpNorm (fun x => ∑ k ∈ s,
          convolveKernel (dilatedKernel (𝓕⁻ χ) ((2 : ℝ) ^ k)) (g k) x)
            2 volume ≤
          B₂ * eLpNorm (sqSum s g) 2 volume := by
  classical
  obtain ⟨M, hM, hbound⟩ := annular_norm_bounded hχ
  have hsq (w : Space d) : ‖χ w‖ ^ 2 ≤ M ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hM).2 (hbound w)
  have hV₀ (w : Space d) :
      (∫ b in (1 : ℝ)..2, ‖(fun _ : ℝ => χ) b w‖ ^ 2) ≤ M ^ 2 := by
    calc
      (∫ b in (1 : ℝ)..2, ‖(fun _ : ℝ => χ) b w‖ ^ 2) =
          ‖χ w‖ ^ 2 := by
        rw [intervalIntegral.integral_const]
        norm_num
      _ ≤ M ^ 2 := hsq w
  have hV₁ (w : Space d) :
      (∫ b in (1 : ℝ)..2,
        ‖deriv (fun b => (fun _ : ℝ => χ) b w) b‖ ^ 2) ≤ (0 : ℝ) := by
    simp
  have hV₂ (w : Space d) :
      ‖(fun _ : ℝ => χ) 1 w‖ ^ 2 ≤ M ^ 2 :=
    hsq w
  let C : ℝ :=
    √((2 * (N : ℝ) + 1) * (M ^ 2 + 2 * √(M ^ 2 * 0)))
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, ?_⟩
  intro s g hgm hgi hg2
  let A : Finset ℝ := {1}
  let a : A := ⟨1, by simp [A]⟩
  have hA : ∀ b ∈ A, b ∈ Icc (1 : ℝ) 2 := by
    intro b hb
    have hb1 : b = 1 := by simpa [A] using hb
    subst b
    constructor <;> norm_num
  have hfamily :=
    family_two (annular_const_symbolFamily hχ) hV₀ hV₁ hV₂
      hA s hgm hgi hg2
  have hc : Continuous (fun x => ∑ k ∈ s,
      convolveKernel (dilatedKernel (𝓕⁻ χ) ((2 : ℝ) ^ k)) (g k) x) :=
    continuous_finsetSum s fun k _ =>
      annular_dilated_convolve_continuous hχ k (hgi k)
  refine (eLpNorm_mono_ae hc.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)).trans hfamily
  have he :
      (∑ k ∈ s,
        convolveKernel (familyKernel (fun _ : ℝ => χ) A k) (g k) x) a =
      ∑ k ∈ s,
        convolveKernel (dilatedKernel (𝓕⁻ χ) ((2 : ℝ) ^ k)) (g k) x := by
    rw [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [annular_familyKernel_convolve_apply hχ A k (hgi k) x a,
      annular_fourierInv_dilate]
  rw [← he]
  exact norm_le_pi_norm _ a

/-- The remaining estimate is the signed-kernel application of `sum_sharp` for `p > 2`. -/
private theorem signed_littlewoodPaley_gt_two {d N : ℕ} [NeZero d]
    {χ : Space d → ℂ} (hχ : IsAnnular N χ) {p : ℝ} (hp : 2 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Finset ℤ) (ε : ℤ → ℂ), (∀ k, ‖ε k‖ ≤ 1) →
      ∀ f : 𝓢(Space d, ℂ),
        eLpNorm (symbolOp (signedSymbol χ s ε) f) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨B₂, hB₂, htwo⟩ := annular_synthesis_two hχ
  obtain ⟨B, hB, hsynthesis⟩ :=
    annular_synthesis_gt_two_of_L2 hχ hp hB₂ htwo
  obtain ⟨ψ, hψ, hcψ, hband, hone⟩ := annular_enlarged_cutoff hχ
  obtain ⟨A, hA, hlp⟩ :=
    cycleProject_sqSum_bound (N := N + 1) hψ hcψ hband hp
  have hBA : B * ENNReal.ofReal A ≠ ⊤ :=
    ENNReal.mul_ne_top hB ENNReal.ofReal_ne_top
  refine ⟨(B * ENNReal.ofReal A).toReal, ENNReal.toReal_nonneg, ?_⟩
  intro s ε hε f
  rw [ENNReal.ofReal_toReal hBA,
    signedSymbol_eq_projected_synthesis hχ hψ hcψ hone s ε f]
  refine (hsynthesis s (fun k => ε k • cycleProject ψ k f)).trans ?_
  calc
    B * eLpNorm
        (sqSum s (fun k =>
          ((ε k • cycleProject ψ k f : 𝓢(Space d, ℂ)) : Space d → ℂ)))
        (ENNReal.ofReal p) volume ≤
      B * (ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) volume) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        change eLpNorm
          (sqSum s (fun k y => ε k * cycleProject ψ k f y))
          (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) volume
        exact
          (eLpNorm_sqSum_const_mul_le s ε hε
            (fun k => (cycleProject ψ k f : Space d → ℂ))
            (fun k => (cycleProject ψ k f).continuous.measurable)
            (ENNReal.ofReal p)).trans (hlp s f)
    _ = (B * ENNReal.ofReal A) * eLpNorm f (ENNReal.ofReal p) volume := by
      ac_rfl

/-- The remaining analytic estimate: finite overlap at `p = 2`, and the signed-kernel
application of `sum_sharp` at `p > 2`. -/
private theorem signed_littlewoodPaley_ge_two {d N : ℕ} [NeZero d]
    {χ : Space d → ℂ} (hχ : IsAnnular N χ) {p : ℝ} (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Finset ℤ) (ε : ℤ → ℂ), (∀ k, ‖ε k‖ ≤ 1) →
      ∀ f : 𝓢(Space d, ℂ),
        eLpNorm (symbolOp (signedSymbol χ s ε) f) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  rcases eq_or_lt_of_le hp with h | h
  · subst p
    simpa using signed_littlewoodPaley_two hχ
  · exact signed_littlewoodPaley_gt_two hχ h

/-- Signed sums of dyadic pieces are bounded on `L^p`, `1 < p < ∞`, uniformly in the signs. -/
theorem signed_littlewoodPaley {d N : ℕ} [NeZero d] {χ : Space d → ℂ} (hχ : IsAnnular N χ) {p : ℝ}
    (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Finset ℤ) (ε : ℤ → ℂ), (∀ k, ‖ε k‖ ≤ 1) → ∀ f : 𝓢(Space d, ℂ),
      eLpNorm (symbolOp (fun w => ∑ k ∈ s, ε k * χ ((2 : ℝ) ^ (-k) • w)) f)
        (ENNReal.ofReal p) volume ≤ ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  by_cases htwo : 2 ≤ p
  · exact signed_littlewoodPaley_ge_two hχ htwo
  have hplt : p < 2 := lt_of_not_ge htwo
  have hq : 2 < p / (p - 1) := by
    apply (lt_div_iff₀ (by linarith : 0 < p - 1)).2
    linarith
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  obtain ⟨C, hC, hbound⟩ := signed_littlewoodPaley_ge_two hχ hq.le
  refine ⟨C, hC, ?_⟩
  intro s ε hε f
  change eLpNorm (symbolOp (signedSymbol χ s ε) f) (ENNReal.ofReal p) volume ≤
    ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume
  apply eLpNorm_le_of_schwartz_pairing hp
    (signedSymbol_memLp hχ s ε f (ENNReal.ofReal p))
  intro g
  rw [signedSymbol_integral_pairing hχ s ε f g]
  calc
    ‖∫ x, f x * symbolOp (signedSymbol χ s ε) g x‖ₑ ≤
        eLpNorm f (ENNReal.ofReal p) volume *
          eLpNorm (symbolOp (signedSymbol χ s ε) g)
            (ENNReal.ofReal (p / (p - 1))) volume :=
      enorm_integral_mul_le_eLpNorm volume f.continuous.aestronglyMeasurable
        (signedSymbol_continuous hχ s ε g).aestronglyMeasurable hpq
    _ ≤ eLpNorm f (ENNReal.ofReal p) volume *
        (ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume) :=
      mul_le_mul_of_nonneg_left (hbound s ε hε g) (by positivity)
    _ = (ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume) *
        eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume := by
      ac_rfl

end ConeMultiplier
