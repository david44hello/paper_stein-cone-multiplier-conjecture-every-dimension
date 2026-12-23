/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Many.TemporalBand
public import ConeMultiplier.Upper.DyadicMax
public import ConeMultiplier.Many.MixedMax
public import ConeMultiplier.Many.Slices

/-!
# The temporal maximal inequality (Lemma 3.2)
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

private theorem iSup_rpow_le {ι : Type} {p : ℝ} (hp : 1 ≤ p) (F : ι → ℂ) :
    (⨆ i, ‖F i‖ₑ) ^ p ≤ 2 ^ (p - 1) * ((⨆ i, ‖(F i).re‖ₑ) ^ p + (⨆ i, ‖(F i).im‖ₑ) ^ p) := by
  refine (ENNReal.rpow_le_rpow (iSup_le fun i => ?_) (by linarith)).trans
    (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp)
  have h : ‖F i‖ₑ ≤ ‖(F i).re‖ₑ + ‖(F i).im‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (Complex.norm_le_abs_re_add_abs_im _)
  exact h.trans (add_le_add (le_iSup (fun i => ‖(F i).re‖ₑ) i) (le_iSup (fun i => ‖(F i).im‖ₑ) i))

/-- **Lemma 3.2** on the line. -/
theorem temporal_max_real {p : ℝ} (hp : 1 < p) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ι : Type) [Fintype ι] (s : Finset ℤ) (h : ℤ → ι → 𝓢(ℝ, ℂ)), IsBand N s h →
      ∫⁻ t, (⨆ i, ‖∑ k ∈ s, h k i t‖ₑ) ^ p ≤ ENNReal.ofReal (C * rootLog (Fintype.card ι)) ^ p *
        ∫⁻ t, (∑ k ∈ s, (⨆ i, ‖h k i t‖ₑ) ^ (2 : ℝ)) ^ (p / 2) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C₀, hC₀⟩ := max_le_dyadicSquare hp
  obtain ⟨C₁, hC₁, h₁⟩ := dyadicSquare_band hp N
  refine ⟨2 * C₁ ^ (1 / p) * C₀, by positivity, fun ι _ s h hh => ?_⟩
  set Q := ∫⁻ t, (∑ k ∈ s, (⨆ i, ‖h k i t‖ₑ) ^ (2 : ℝ)) ^ (p / 2) with hQ
  set L := ENNReal.ofReal (C₀ * √(Real.log (2 + Fintype.card ι))) ^ p with hL
  have hcont : ∀ i, Continuous fun t => ∑ k ∈ s, h k i t := fun i =>
    continuous_finsetSum _ fun k _ => (h k i).continuous
  have hmem : ∀ i, MemLp (fun t => ∑ k ∈ s, h k i t) (ENNReal.ofReal p) := fun i =>
    memLp_finsetSum _ fun k _ => (h k i).memLp _ _
  have hre := hC₀ ι (fun i t => (∑ k ∈ s, h k i t).re)
    (fun i => Complex.continuous_re.comp (hcont i)) (fun i => (hmem i).re)
  have him := hC₀ ι (fun i t => (∑ k ∈ s, h k i t).im)
    (fun i => Complex.continuous_im.comp (hcont i)) (fun i => (hmem i).im)
  have hmeas : Measurable fun t => (⨆ i, ‖(∑ k ∈ s, h k i t).re‖ₑ) ^ p :=
    (Measurable.iSup fun i => (Complex.continuous_re.comp (hcont i)).measurable.enorm).pow_const _
  calc ∫⁻ t, (⨆ i, ‖∑ k ∈ s, h k i t‖ₑ) ^ p
      ≤ ∫⁻ t, 2 ^ (p - 1) * ((⨆ i, ‖(∑ k ∈ s, h k i t).re‖ₑ) ^ p +
          (⨆ i, ‖(∑ k ∈ s, h k i t).im‖ₑ) ^ p) :=
        lintegral_mono fun t => iSup_rpow_le hp.le _
    _ = 2 ^ (p - 1) * ((∫⁻ t, (⨆ i, ‖(∑ k ∈ s, h k i t).re‖ₑ) ^ p) +
          ∫⁻ t, (⨆ i, ‖(∑ k ∈ s, h k i t).im‖ₑ) ^ p) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
          ENNReal.ofNat_ne_top), lintegral_add_left hmeas]
    _ ≤ 2 ^ (p - 1) * (L * (ENNReal.ofReal C₁ * Q) + L * (ENNReal.ofReal C₁ * Q)) :=
        mul_le_mul_right (add_le_add (hre.trans (mul_le_mul_right (h₁ ι s h hh).1 _))
          (him.trans (mul_le_mul_right (h₁ ι s h hh).2 _))) _
    _ = ENNReal.ofReal (2 * C₁ ^ (1 / p) * C₀ * rootLog (Fintype.card ι)) ^ p * Q := by
        have e1 : (2 : ℝ≥0∞) ^ (p - 1) * 2 = 2 ^ p := by
          conv_lhs => rw [show (2 : ℝ≥0∞) ^ (p - 1) * 2 = 2 ^ (p - 1) * 2 ^ (1 : ℝ) by
            rw [ENNReal.rpow_one]]
          rw [← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top, sub_add_cancel]
        have e2 : ENNReal.ofReal (2 * C₁ ^ (1 / p) * C₀ * rootLog (Fintype.card ι)) ^ p =
            2 ^ p * ENNReal.ofReal C₁ * L := by
          rw [hL, mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
            ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hC₁ _) hp0.le, ← Real.rpow_mul hC₁,
            one_div_mul_cancel hp0.ne', Real.rpow_one, ENNReal.ofReal_ofNat]
          rfl
        rw [e2, ← e1]
        ring

private theorem measurable_line {n : ℕ} (x : Space n) : Measurable fun t : ℝ => joinTime x t :=
  measurePreserving_joinTime.measurable.comp (measurable_const.prodMk measurable_id)

/-- **Lemma 3.2** on `ℝ^{n+1}`. -/
theorem temporal_max (n : ℕ) {p : ℝ} (hp : 1 < p) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ι : Type) [Fintype ι] (s : Finset ℤ) (h : ℤ → ι → 𝓢(Spacetime n, ℂ)),
      (∀ k ∈ s, ∀ i w, 𝓕 (h k i : Spacetime n → ℂ) w ≠ 0 →
        (2 : ℝ) ^ (k - (N : ℤ)) ≤ |temporal w| ∧ |temporal w| ≤ (2 : ℝ) ^ (k + (N : ℤ))) →
      ∫⁻ z, (⨆ i, ‖∑ k ∈ s, h k i z‖ₑ) ^ p ≤ ENNReal.ofReal (C * rootLog (Fintype.card ι)) ^ p *
        ∫⁻ z, (∑ k ∈ s, (⨆ i, ‖h k i z‖ₑ) ^ (2 : ℝ)) ^ (p / 2) := by
  obtain ⟨C, hC, h₁⟩ := temporal_max_real hp N
  refine ⟨C, hC, fun ι _ s h hh => ?_⟩
  have hm1 : Measurable fun z : Spacetime n => (⨆ i, ‖∑ k ∈ s, h k i z‖ₑ) ^ p :=
    (Measurable.iSup fun i => (continuous_finsetSum _ fun k _ =>
      (h k i).continuous).measurable.enorm).pow_const _
  have hm2 : Measurable fun z : Spacetime n =>
      (∑ k ∈ s, (⨆ i, ‖h k i z‖ₑ) ^ (2 : ℝ)) ^ (p / 2) :=
    (Finset.measurable_fun_sum _ fun k _ => (Measurable.iSup fun i =>
      (h k i).continuous.measurable.enorm).pow_const _).pow_const _
  rw [lintegral_joinTime hm1, lintegral_joinTime hm2,
    ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)]
  refine lintegral_mono fun x => ?_
  choose g hg using fun k i => exists_timeLine (h k i) x
  have hband : IsBand N s g := by
    intro k hk i τ hτ
    have hfun : (g k i : ℝ → ℂ) = fun v => h k i (joinTime x v) := funext (hg k i)
    by_contra hcon
    refine hτ ?_
    rw [hfun]
    refine fourier_slice_eq_zero (h k i) (fun ξ => ?_) x
    by_contra h2
    refine hcon ?_
    have h3 := hh k hk i _ h2
    rwa [show temporal (joinTime ξ τ) = τ from joinTime_last ξ τ] at h3
  have h4 := h₁ ι s g hband
  simp only [hg] at h4
  exact h4

end ConeMultiplier
