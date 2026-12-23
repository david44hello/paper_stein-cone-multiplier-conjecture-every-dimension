/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Upper.Family
public import ConeMultiplier.Upper.WavePointwiseFubini

/-!
# A shell of the cone multiplier as an average of half waves
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open OAI.Analysis.Fourier.LocalSmoothing
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff
open WaveRep

/-- The restriction of a Schwartz function to the time `v` is a Schwartz function. -/
theorem exists_timeSlice {n : ℕ} (f : 𝓢(Spacetime n, ℂ)) (v : ℝ) :
    ∃ g : 𝓢(Space n, ℂ), ∀ x, g x = f (joinTime x v) :=
  WaveRep.exists_slice f v

/-- The restriction of a Schwartz function to the time `v`. -/
noncomputable def timeSlice {n : ℕ} (f : 𝓢(Spacetime n, ℂ)) (v : ℝ) : 𝓢(Space n, ℂ) :=
  (exists_timeSlice f v).choose

/-- The half waves of the slices of `f`, with a weight that decays in `u/R`. -/
noncomputable def waveInput {n : ℕ} (m : ℕ) (χ : Space n → ℂ) (R : ℝ) (f : 𝓢(Spacetime n, ℂ))
    (x : Space n) (z : ℝ × ℝ) : ℝ≥0∞ :=
  decay m (z.1 / R) * ‖halfWaveIntegral z.1 (annularProject χ 1 (timeSlice f z.2)) x‖ₑ

private theorem timeSlice_apply {n : ℕ} (f : 𝓢(Spacetime n, ℂ)) (v : ℝ) (x : Space n) :
    timeSlice f v x = f (joinTime x v) :=
  (exists_timeSlice f v).choose_spec x

private theorem waveInput_eq {n : ℕ} (m : ℕ) {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (R : ℝ) (f : 𝓢(Spacetime n, ℂ)) (x : Space n) (z : ℝ × ℝ) :
    waveInput m χ R f x z =
      decay m (z.1 / R) * ‖sliceWave (fun ξ => χ ((2 * Real.pi) • ξ)) f x z.1 z.2‖ₑ := by
  rw [waveInput, halfWave_eq hχ hc f (timeSlice f z.2) z.2 (timeSlice_apply f z.2), sliceWave]

private theorem continuous_scaled {n : ℕ} {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ) :
    Continuous fun ξ : Space n => χ ((2 * Real.pi) • ξ) :=
  hχ.continuous.comp (by fun_prop)

private theorem integrable_scaled {n : ℕ} {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) : Integrable fun ξ : Space n => χ ((2 * Real.pi) • ξ) :=
  (continuous_scaled hχ).integrable_of_hasCompactSupport
    (hc.comp_smul (by positivity : (2 * Real.pi : ℝ) ≠ 0))

theorem measurable_waveInput {n : ℕ} (m : ℕ) {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (R : ℝ) (f : 𝓢(Spacetime n, ℂ)) :
    Measurable fun q : Space n × (ℝ × ℝ) => waveInput m χ R f q.1 q.2 := by
  simp only [waveInput_eq m hχ hc]
  exact ((measurable_decay m).comp (by fun_prop :
    Measurable fun q : Space n × (ℝ × ℝ) => q.2.1 / R)).mul
      (stronglyMeasurable_sliceWave (continuous_scaled hχ) f).measurable.enorm

private theorem decay_mul (m k : ℕ) (x : ℝ) : decay (m + k) x = decay m x * decay k x := by
  rw [decay, decay, decay, ← ENNReal.ofReal_mul (by positivity), pow_add, mul_inv]

/-- The substitution `u = Rη` in the first variable. -/
private theorem lintegral_scale_fst {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) {R : ℝ} (hR : 0 < R) :
    ∫⁻ p : ℝ × ℝ, F (p.1 * R, p.2) = ENNReal.ofReal R⁻¹ * ∫⁻ p, F p := by
  have hm : Measurable fun p : ℝ × ℝ => F (p.1 * R, p.2) := hF.comp (by fun_prop)
  have h1 : ∀ v : ℝ, ∫⁻ y : ℝ, F (y * R, v) = ENNReal.ofReal R⁻¹ * ∫⁻ u : ℝ, F (u, v) := by
    intro v
    have h := lintegral_scale (f := fun u => F (u, v)) (hF.comp (by fun_prop)) hR.ne' 0
    rw [← h, ← mul_assoc, abs_of_pos hR, ← ENNReal.ofReal_mul (by positivity),
      inv_mul_cancel₀ hR.ne', ENNReal.ofReal_one, one_mul]
    simp only [zero_add, mul_comm]
  rw [Measure.volume_eq_prod, lintegral_prod_symm' _ hm, lintegral_prod_symm' _ hF]
  simp only [h1]
  exact lintegral_const_mul _ (Measurable.lintegral_prod_left' hF)

private theorem lineAverage_eq (m : ℕ) (R a : ℝ) {W : ℝ × ℝ → ℝ≥0∞} (hW : Measurable W) (t : ℝ) :
    lineAverage R a (fun z => decay m (z.1 / R) * W z) t =
      ∫⁻ z : ℝ × ℝ, decay 4 (z.1 / R) *
        (decay 4 (t - z.2 + z.1 * a) * (decay m (z.1 / R) * W z)) := by
  rw [lineAverage, lintegral_planarMeasure]
  exact ((measurable_decay 4).comp (by fun_prop)).mul
    (((measurable_decay m).comp (by fun_prop)).mul hW)

private theorem integral_bound (m : ℕ) {R : ℝ} (hR : 0 < R) (a t : ℝ) {C : ℝ} (hC : 0 ≤ C)
    {K W : ℝ → ℝ → ℂ} (hW : StronglyMeasurable fun z : ℝ × ℝ => W z.1 z.2)
    (hK : ∀ r η, ‖K r η‖ ≤ C * (((1 + |r|) ^ 4)⁻¹ * ((1 + |η|) ^ (m + 4))⁻¹)) :
    ‖∫ p : ℝ × ℝ, K (t - p.2 + p.1 * R * a) p.1 * W (p.1 * R) p.2‖ₑ ≤
      ENNReal.ofReal (C * R⁻¹) *
        lineAverage R a (fun z => decay m (z.1 / R) * ‖W z.1 z.2‖ₑ) t := by
  have hWm : Measurable fun z : ℝ × ℝ => ‖W z.1 z.2‖ₑ := hW.measurable.enorm
  set F : ℝ × ℝ → ℝ≥0∞ := fun z => decay 4 (z.1 / R) *
    (decay 4 (t - z.2 + z.1 * a) * (decay m (z.1 / R) * ‖W z.1 z.2‖ₑ)) with hF
  have hFm : Measurable F :=
    ((measurable_decay 4).comp (by fun_prop)).mul (((measurable_decay 4).comp (by fun_prop)).mul
      (((measurable_decay m).comp (by fun_prop)).mul hWm))
  have hKe : ∀ r η, ‖K r η‖ₑ ≤ ENNReal.ofReal C * (decay 4 r * decay (m + 4) η) := by
    intro r η
    rw [← ofReal_norm, decay, decay, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal (hK r η)
  calc ‖∫ p : ℝ × ℝ, K (t - p.2 + p.1 * R * a) p.1 * W (p.1 * R) p.2‖ₑ
      ≤ ∫⁻ p : ℝ × ℝ, ‖K (t - p.2 + p.1 * R * a) p.1 * W (p.1 * R) p.2‖ₑ :=
        enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ p : ℝ × ℝ, ENNReal.ofReal C * F (p.1 * R, p.2) := by
        refine lintegral_mono fun p => ?_
        rw [enorm_mul]
        refine (mul_le_mul_left (hKe _ _) _).trans_eq ?_
        simp only [hF, mul_div_cancel_right₀ p.1 hR.ne', decay_mul m 4]
        ring
    _ = ENNReal.ofReal C * (ENNReal.ofReal R⁻¹ * ∫⁻ p, F p) := by
        have hs : Measurable fun p : ℝ × ℝ => F (p.1 * R, p.2) := hFm.comp (by fun_prop)
        rw [lintegral_const_mul _ hs, lintegral_scale_fst hFm hR]
    _ = _ := by rw [lineAverage_eq m R a hWm, ENNReal.ofReal_mul hC, mul_assoc]

/-- **The wave representation of a shell**, as a pointwise bound: `|S_a f(x, t)|` is at most a
constant times `R⁻¹` times the average over a neighbourhood of the line `v = t + ua` of the half
waves `|e^{-2πiu|D|} f(·, v)|` at `x`. -/
theorem wave_pointwise {n : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : ∀ y, φ y ≠ 0 → 1 / 2 < y ∧ y < 2) {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ)
    (h1 : ∀ ξ : Space n, 1 / 8 ≤ ‖ξ‖ → ‖ξ‖ ≤ 8 → χ ((2 * Real.pi) • ξ) = 1) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 4 ≤ R → ∀ a ∈ Icc (1 : ℝ) 2, ∀ (f : 𝓢(Spacetime n, ℂ))
      (x : Space n) (t : ℝ),
      ‖symbolOp (halfFamily (shellProfile φ R) a) f (joinTime x t)‖ₑ ≤
        ENNReal.ofReal (C * R⁻¹) * lineAverage R a (waveInput m χ R f x) t := by
  obtain ⟨C, hC, hK⟩ := waveKernel_bound hφ m
  refine ⟨C, hC, fun R hR a ha f x t => ?_⟩
  have hR0 : 0 < R := by linarith
  have hp : ((a, R⁻¹) : ℝ × ℝ) ∈ Icc (1 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨ha, ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩⟩
  obtain ⟨D, hD, hB⟩ := partialHat_bound hφ (a, R⁻¹)
  have h2 : Integrable ((Icc (1 / 2 : ℝ) 2).indicator fun _ => D) :=
    (integrable_indicator_iff measurableSet_Icc).2 (by simp)
  have h3 : Integrable fun η : ℝ => (1 + ‖η‖) ^ (-((2 : ℕ) : ℝ)) :=
    integrable_one_add_norm (by simp)
  rw [wave_representation (continuous_scaled hχ) (integrable_scaled hχ hc)
    (continuous_amp_slice hφ (a, R⁻¹)) h2 h3 hB (amp_inversion hφ (a, R⁻¹)) R a
    (halfFamily_eq_amp hs h1 hR ha) f x t]
  have h4 : waveInput m χ R f x = fun z => decay m (z.1 / R) *
      ‖sliceWave (fun ξ => χ ((2 * Real.pi) • ξ)) f x z.1 z.2‖ₑ :=
    funext fun z => waveInput_eq m hχ hc R f x z
  rw [h4]
  exact integral_bound m hR0 a t hC
    (stronglyMeasurable_sliceWave_fixed (continuous_scaled hχ) f x) (hK _ hp)

end ConeMultiplier
