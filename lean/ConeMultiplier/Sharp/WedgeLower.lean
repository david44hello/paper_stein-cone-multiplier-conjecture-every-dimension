/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Sharp.RadialKernel
public import ConeMultiplier.Sharp.WedgeFormula
public import ConeMultiplier.Upper.JoinTime

/-!
# The size of the cone operator at the points `(x, -a|x|)`
-/

@[expose] public section

namespace ConeMultiplier.WedgeAux

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.Wave
open scoped ENNReal NNReal SchwartzMap FourierTransform

variable {n : ℕ}

/-- The part of the wave that does not oscillate, and the part of frequency `-2θ`. -/
theorem phase_mul_wave (A B θ : ℝ) :
    WaveRep.phase (-θ) * ((A * Real.cos (2 * Real.pi * θ) + B * Real.sin (2 * Real.pi * θ) : ℝ) : ℂ) =
      ((A : ℂ) - B * Complex.I) / 2 +
        ((A : ℂ) + B * Complex.I) / 2 * WaveRep.phase (-(2 * θ)) := by
  have h1 : WaveRep.phase (-θ) =
      (Real.cos (2 * Real.pi * θ) : ℂ) - (Real.sin (2 * Real.pi * θ) : ℂ) * Complex.I := by
    rw [WaveRep.phase, Complex.exp_mul_I, mul_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have h2 : WaveRep.phase (-(2 * θ)) = WaveRep.phase (-θ) * WaveRep.phase (-θ) := by
    rw [← WaveRep.phase_add]
    congr 1
    ring
  have h3 : (Real.cos (2 * Real.pi * θ) : ℂ) ^ 2 + (Real.sin (2 * Real.pi * θ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (2 * Real.pi * θ)
  rw [h2, h1, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
  generalize (Real.cos (2 * Real.pi * θ) : ℂ) = co at *
  generalize (Real.sin (2 * Real.pi * θ) : ℂ) = si at *
  linear_combination (((A : ℂ) - B * Complex.I) / 2) * h3 +
    ((co - si * Complex.I) * B * si - ((A : ℂ) - B * Complex.I) / 2 * si ^ 2) * Complex.I_sq

theorem norm_half_wave (A B : ℝ) :
    ‖((A : ℂ) + B * Complex.I) / 2‖ = ‖((A : ℂ) - B * Complex.I) / 2‖ := by
  have h : (A : ℂ) - B * Complex.I = (starRingEnd ℂ) ((A : ℂ) + B * Complex.I) := by
    simp [sub_eq_add_neg]
  rw [h, norm_div, norm_div, RCLike.norm_conj]

theorem half_wave_ne_zero {A B : ℝ} (h : 0 < A ^ 2 + B ^ 2) :
    0 < ‖((A : ℂ) - B * Complex.I) / 2‖ := by
  rw [norm_pos_iff]
  intro h0
  have h1 : (A : ℂ) - B * Complex.I = 0 := by simpa using h0
  have h2 := congrArg Complex.re h1
  have h3 := congrArg Complex.im h1
  simp at h2 h3
  rw [h2, h3] at h
  norm_num at h

/-- A function that is continuous on an interval and vanishes outside is integrable. -/
theorem integrable_of_Icc {F : ℝ → ℂ} {c₁ c₂ : ℝ} (hF : ContinuousOn F (Icc c₁ c₂))
    (h0 : ∀ τ, F τ ≠ 0 → τ ∈ Icc c₁ c₂) : Integrable F :=
  (integrableOn_iff_integrable_of_support_subset h0).1 (hF.integrableOn_compact isCompact_Icc)

theorem continuous_ballKernel (lam : ℝ) : Continuous (ballKernel n lam) :=
  continuous_fourierInv_any _

theorem rpow_split {a τ r s d : ℝ} (ha : 0 < a) (hτ : 0 < τ) (hr : 0 < r) (hs : s = n - d) :
    a ^ (-s) * r ^ d * (a * τ) ^ n = τ ^ s * (a * τ * r) ^ d := by
  have hb : 0 < a * τ := mul_pos ha hτ
  have h1 : (a * τ) ^ n = (a ^ s * τ ^ s) * (a * τ) ^ d := by
    rw [← Real.mul_rpow ha.le hτ.le, ← Real.rpow_add hb, hs, sub_add_cancel, Real.rpow_natCast]
  have h2 : a ^ (-s) * a ^ s = 1 := by rw [← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero]
  rw [h1, Real.mul_rpow hb.le hr.le]
  linear_combination (r ^ d * τ ^ s * (a * τ) ^ d) * h2

/-- The normalized integrand at the point `(x, -a|x|)`. -/
noncomputable def waveFactor (n : ℕ) (lam d a : ℝ) (x : Space n) (τ : ℝ) : ℂ :=
  WaveRep.phase (-(a * τ * ‖x‖)) * ((((a * τ * ‖x‖) ^ d : ℝ) : ℂ) * ballKernel n lam ((a * τ) • x))

/-- The main part of `waveFactor`. -/
noncomputable def waveMain (A B u τ : ℝ) : ℂ :=
  ((A : ℂ) - B * Complex.I) / 2 + ((A : ℂ) + B * Complex.I) / 2 * WaveRep.phase (-(τ * u))

theorem continuousOn_waveFactor {lam d a c₁ c₂ : ℝ} (ha : 0 < a) (hc : 0 < c₁) {x : Space n}
    (hx : 0 < ‖x‖) : ContinuousOn (waveFactor n lam d a x) (Icc c₁ c₂) := by
  have h1 : Continuous fun τ : ℝ => WaveRep.phase (-(a * τ * ‖x‖)) :=
    WaveRep.continuous_phase.comp (by fun_prop)
  have h2 : Continuous fun τ : ℝ => ballKernel n lam ((a * τ) • x) :=
    (continuous_ballKernel lam).comp (by fun_prop)
  have h3 : ContinuousOn (fun τ : ℝ => (a * τ * ‖x‖) ^ d) (Icc c₁ c₂) := by
    refine ContinuousOn.rpow_const (by fun_prop) fun τ hτ => Or.inl ?_
    have : 0 < τ := hc.trans_le hτ.1
    positivity
  exact h1.continuousOn.mul ((Complex.continuous_ofReal.comp_continuousOn h3).mul h2.continuousOn)

theorem continuous_waveMain (A B u : ℝ) : Continuous (waveMain A B u) := by
  unfold waveMain
  exact continuous_const.add (continuous_const.mul (WaveRep.continuous_phase.comp (by fun_prop)))

/-- The integral of a weight against `waveMain`. -/
theorem integral_waveMain {g : ℝ → ℂ} (hg : Integrable g) (A B u : ℝ) :
    ∫ τ, g τ * waveMain A B u τ = ((A : ℂ) - B * Complex.I) / 2 * (∫ τ, g τ) +
      ((A : ℂ) + B * Complex.I) / 2 * 𝓕 g u := by
  have h1 : Integrable fun τ => WaveRep.phase (-(τ * u)) * g τ := by
    refine hg.mono ((WaveRep.continuous_phase.comp (by fun_prop)).aestronglyMeasurable.mul
      hg.aestronglyMeasurable) (.of_forall fun τ => ?_)
    rw [norm_mul, WaveRep.norm_phase, one_mul]
  rw [WaveRep.fourier_real_phase, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hg.const_mul _) (h1.const_mul _)]
  refine integral_congr_ae (.of_forall fun τ => ?_)
  simp only [waveMain]
  ring

/-- A positive lower bound of a power on an interval. -/
theorem exists_rpow_lower {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (s : ℝ) :
    ∃ m : ℝ, 0 < m ∧ ∀ a ∈ Icc a₀ a₁, m ≤ a ^ s := by
  rcases (Icc a₀ a₁).eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  obtain ⟨b, hb, hm⟩ := isCompact_Icc.exists_isMinOn h (f := fun a : ℝ => a ^ s)
    (ContinuousOn.rpow_const continuousOn_id fun a ha => Or.inl (ha₀.trans_le ha.1).ne')
  exact ⟨b ^ s, Real.rpow_pos_of_pos (ha₀.trans_le hb.1) s, fun a ha => hm ha⟩

/-- `waveFactor` is `waveMain` up to `O(1/|x|)`. -/
theorem norm_waveFactor_sub {lam A B C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : Space n, 1 ≤ ‖x‖ →
      ‖((‖x‖ ^ (((n : ℝ) + 1) / 2 + lam) : ℝ) : ℂ) * ballKernel n lam x -
        ((A * Real.cos (2 * Real.pi * ‖x‖) + B * Real.sin (2 * Real.pi * ‖x‖) : ℝ) : ℂ)‖ ≤ C / ‖x‖)
    {a τ b : ℝ} (hb : 0 < b) (hab : b ≤ a * τ) {x : Space n} (hx : 1 ≤ b * ‖x‖) :
    ‖waveFactor n lam (((n : ℝ) + 1) / 2 + lam) a x τ - waveMain A B (2 * a * ‖x‖) τ‖ ≤
      C / (b * ‖x‖) := by
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
  have h1 : ‖(a * τ) • x‖ = a * τ * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (hb.le.trans hab)]
  have h2 : b * ‖x‖ ≤ a * τ * ‖x‖ := mul_le_mul_of_nonneg_right hab hx0
  have h3 := h ((a * τ) • x) (by rw [h1]; exact hx.trans h2)
  rw [h1] at h3
  have h4 : waveMain A B (2 * a * ‖x‖) τ = WaveRep.phase (-(a * τ * ‖x‖)) *
      ((A * Real.cos (2 * Real.pi * (a * τ * ‖x‖)) +
        B * Real.sin (2 * Real.pi * (a * τ * ‖x‖)) : ℝ) : ℂ) := by
    rw [phase_mul_wave, waveMain, show τ * (2 * a * ‖x‖) = 2 * (a * τ * ‖x‖) by ring]
  rw [h4, waveFactor, ← mul_sub, norm_mul, WaveRep.norm_phase, one_mul]
  exact h3.trans (div_le_div_of_nonneg_left hC (by linarith) h2)

/-- The normalized integral is the integral of the weight against `waveFactor`. -/
theorem normalize_integral {lam d a s : ℝ} (ha : 0 < a) (hs : s = n - d) {ψ : ℝ → ℝ}
    (hψ : ∀ τ, ψ τ ≠ 0 → 0 < τ) {x : Space n} (hx : 0 < ‖x‖) :
    ((a ^ (-s) * ‖x‖ ^ d : ℝ) : ℂ) * ∫ τ : ℝ, WaveRep.phase (τ * -(a * ‖x‖)) *
        ((ψ τ : ℂ) * ((((a * τ) ^ n : ℝ) : ℂ) * ballKernel n lam ((a * τ) • x))) =
      ∫ τ : ℝ, ((ψ τ * τ ^ s : ℝ) : ℂ) * waveFactor n lam d a x τ := by
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun τ => ?_)
  by_cases h0 : ψ τ = 0
  · simp [h0]
  have h1 := congrArg (fun y : ℝ => (y : ℂ)) (rpow_split (n := n) ha (hψ τ h0) hx hs)
  beta_reduce
  rw [waveFactor, show τ * -(a * ‖x‖) = -(a * τ * ‖x‖) by ring]
  push_cast at h1 ⊢
  linear_combination (WaveRep.phase (-(a * τ * ‖x‖)) * ψ τ * ballKernel n lam ((a * τ) • x)) * h1

/-- The weight has a positive integral. -/
theorem integral_weight_pos {ψ : ℝ → ℝ} {c₁ c₂ : ℝ} (s : ℝ) (hc₁ : 0 < c₁) (hψc : Continuous ψ)
    (hψ0 : ∀ τ, 0 ≤ ψ τ) (hψs : ∀ τ, ψ τ ≠ 0 → τ ∈ Icc c₁ c₂) (hψ1 : ∃ τ, ψ τ ≠ 0)
    (hi : Integrable fun τ => ψ τ * τ ^ s) : 0 < ∫ τ, ψ τ * τ ^ s := by
  have h1 : ∀ τ, 0 ≤ ψ τ * τ ^ s := fun τ => by
    by_cases h : ψ τ = 0
    · simp [h]
    · exact mul_nonneg (hψ0 τ) (Real.rpow_nonneg (hc₁.le.trans (hψs τ h).1) s)
  rw [integral_pos_iff_support_of_nonneg h1 hi]
  have h2 : Function.support (fun τ => ψ τ * τ ^ s) = Function.support ψ := by
    ext τ
    simp only [Function.mem_support]
    refine ⟨fun h => left_ne_zero_of_mul h, fun h => mul_ne_zero h ?_⟩
    exact (Real.rpow_pos_of_pos (hc₁.trans_le (hψs τ h).1) s).ne'
  rw [h2]
  exact hψc.isOpen_support.measure_pos volume hψ1

/-- The integral against `waveFactor` is bounded below, for large `|x|` and all apertures. -/
theorem exists_lower_normalized {lam A B C : ℝ} (hC : 0 ≤ C) (hAB : 0 < A ^ 2 + B ^ 2)
    (hK : ∀ x : Space n, 1 ≤ ‖x‖ →
      ‖((‖x‖ ^ (((n : ℝ) + 1) / 2 + lam) : ℝ) : ℂ) * ballKernel n lam x -
        ((A * Real.cos (2 * Real.pi * ‖x‖) + B * Real.sin (2 * Real.pi * ‖x‖) : ℝ) : ℂ)‖ ≤ C / ‖x‖)
    {a₀ c₁ c₂ : ℝ} (ha₀ : 0 < a₀) (hc₁ : 0 < c₁) {g : ℝ → ℝ} (hg0 : ∀ τ, 0 ≤ g τ)
    (hgc : ContinuousOn g (Icc c₁ c₂)) (hgs : ∀ τ, g τ ≠ 0 → τ ∈ Icc c₁ c₂) (hG : 0 < ∫ τ, g τ) :
    ∃ c R : ℝ, 0 < c ∧ 1 ≤ R ∧ ∀ x : Space n, R ≤ ‖x‖ → ∀ a, a₀ ≤ a →
      c ≤ ‖∫ τ, (g τ : ℂ) * waveFactor n lam (((n : ℝ) + 1) / 2 + lam) a x τ‖ := by
  set G := ∫ τ, g τ with hGdef
  set κ := ‖((A : ℂ) - B * Complex.I) / 2‖ with hκdef
  have hκ : 0 < κ := half_wave_ne_zero hAB
  have hb : 0 < a₀ * c₁ := mul_pos ha₀ hc₁
  have hgC : ContinuousOn (fun τ => (g τ : ℂ)) (Icc c₁ c₂) :=
    Complex.continuous_ofReal.comp_continuousOn hgc
  have hgi : Integrable fun τ => (g τ : ℂ) :=
    integrable_of_Icc hgC fun τ h => hgs τ (by simpa using h)
  have hgr : Integrable g := (integrableOn_iff_integrable_of_support_subset hgs).1
    (hgc.integrableOn_compact isCompact_Icc)
  have hRL := ((tendsto_zero_iff_norm_tendsto_zero.1 (Real.zero_at_infty_fourier
    fun τ => (g τ : ℂ))).mono_left atTop_le_cocompact).eventually_le_const
    (show (0 : ℝ) < G / 4 by positivity)
  obtain ⟨T, hT⟩ := eventually_atTop.1 hRL
  refine ⟨κ * G / 2, max 1 (max (1 / (a₀ * c₁)) (max (T / (2 * a₀)) (4 * C / (a₀ * c₁ * κ)))),
    by positivity, le_max_left _ _, fun x hx a ha => ?_⟩
  simp only [max_le_iff] at hx
  obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
  have hx0 : 0 < ‖x‖ := by linarith
  have ha' : 0 < a := ha₀.trans_le ha
  rw [div_le_iff₀ hb] at hx2
  rw [div_le_iff₀ (by positivity)] at hx3 hx4
  have hF : ‖𝓕 (fun τ => (g τ : ℂ)) (2 * a * ‖x‖)‖ ≤ G / 4 := by
    refine hT _ (hx3.trans ?_)
    nlinarith [mul_le_mul_of_nonneg_right ha hx0.le]
  have hE : C / (a₀ * c₁ * ‖x‖) ≤ κ / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hi1 : Integrable fun τ =>
      (g τ : ℂ) * waveFactor n lam (((n : ℝ) + 1) / 2 + lam) a x τ :=
    integrable_of_Icc (hgC.mul (continuousOn_waveFactor ha' hc₁ hx0)) fun τ h =>
      hgs τ (by simpa using left_ne_zero_of_mul h)
  have hi2 : Integrable fun τ => (g τ : ℂ) * waveMain A B (2 * a * ‖x‖) τ :=
    integrable_of_Icc (hgC.mul (continuous_waveMain A B _).continuousOn) fun τ h =>
      hgs τ (by simpa using left_ne_zero_of_mul h)
  have h1 : ‖(∫ τ, (g τ : ℂ) * waveFactor n lam (((n : ℝ) + 1) / 2 + lam) a x τ) -
      ∫ τ, (g τ : ℂ) * waveMain A B (2 * a * ‖x‖) τ‖ ≤ G * (κ / 4) := by
    rw [← integral_sub hi1 hi2, hGdef, ← integral_mul_const]
    refine norm_integral_le_of_norm_le (hgr.mul_const _) (.of_forall fun τ => ?_)
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hg0 τ)]
    by_cases h0 : g τ = 0
    · simp [h0]
    refine mul_le_mul_of_nonneg_left ((norm_waveFactor_sub hC hK hb ?_ ?_).trans hE) (hg0 τ)
    · exact mul_le_mul ha (hgs τ h0).1 hc₁.le ha'.le
    · linarith
  rw [integral_waveMain hgi, integral_complex_ofReal] at h1
  have h2 : ‖((A : ℂ) - B * Complex.I) / 2 * ((∫ τ, g τ : ℝ) : ℂ)‖ = κ * G := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hG.le]
  have h3 : ‖((A : ℂ) + B * Complex.I) / 2 * 𝓕 (fun τ => (g τ : ℂ)) (2 * a * ‖x‖)‖ ≤
      κ * (G / 4) := by
    rw [norm_mul, norm_half_wave]
    exact mul_le_mul_of_nonneg_left hF hκ.le
  set J := ∫ τ, (g τ : ℂ) * waveFactor n lam (((n : ℝ) + 1) / 2 + lam) a x τ
  set P := ((A : ℂ) - B * Complex.I) / 2 * ((∫ τ, g τ : ℝ) : ℂ)
  set Q := ((A : ℂ) + B * Complex.I) / 2 * 𝓕 (fun τ => (g τ : ℂ)) (2 * a * ‖x‖)
  have h4 : ‖P‖ ≤ ‖J‖ + ‖J - (P + Q)‖ + ‖Q‖ := by
    calc ‖P‖ = ‖J - (J - (P + Q)) - Q‖ := by congr 1; ring
      _ ≤ ‖J - (J - (P + Q))‖ + ‖Q‖ := norm_sub_le _ _
      _ ≤ ‖J‖ + ‖J - (P + Q)‖ + ‖Q‖ := by gcongr; exact norm_sub_le _ _
  rw [h2] at h4
  linarith

/-- The integral of `coneOp_joinTime` at the time `-a|x|` is at least `c |x|^{-d}`. -/
theorem exists_lower (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam) {a₀ a₁ c₁ c₂ : ℝ} (ha₀ : 0 < a₀)
    (hc₁ : 0 < c₁) {ψ : ℝ → ℝ} (hψc : Continuous ψ) (hψ0 : ∀ τ, 0 ≤ ψ τ)
    (hψs : ∀ τ, ψ τ ≠ 0 → τ ∈ Icc c₁ c₂) (hψ1 : ∃ τ, ψ τ ≠ 0) :
    ∃ c R : ℝ, 0 < c ∧ 1 ≤ R ∧ ∀ x : Space n, R ≤ ‖x‖ → ∀ a ∈ Icc a₀ a₁,
      c * ‖x‖ ^ (-(((n : ℝ) + 1) / 2 + lam)) ≤
        ‖∫ τ : ℝ, WaveRep.phase (τ * -(a * ‖x‖)) *
          ((ψ τ : ℂ) * ((((a * τ) ^ n : ℝ) : ℂ) * ballKernel n lam ((a * τ) • x)))‖ := by
  obtain ⟨A, B, C, hC, hAB, hK⟩ := ballKernel_asymptotic hn hlam
  set d : ℝ := ((n : ℝ) + 1) / 2 + lam with hd
  set s : ℝ := n - d with hs
  have hgc : ContinuousOn (fun τ => ψ τ * τ ^ s) (Icc c₁ c₂) :=
    hψc.continuousOn.mul (ContinuousOn.rpow_const continuousOn_id fun τ hτ =>
      Or.inl (hc₁.trans_le hτ.1).ne')
  have hgs : ∀ τ, ψ τ * τ ^ s ≠ 0 → τ ∈ Icc c₁ c₂ := fun τ h => hψs τ (left_ne_zero_of_mul h)
  have hG := integral_weight_pos s hc₁ hψc hψ0 hψs hψ1
    ((integrableOn_iff_integrable_of_support_subset hgs).1
      (hgc.integrableOn_compact isCompact_Icc))
  have hg0 : ∀ τ, 0 ≤ ψ τ * τ ^ s := fun τ => by
    by_cases h : ψ τ = 0
    · simp [h]
    · exact mul_nonneg (hψ0 τ) (Real.rpow_nonneg (hc₁.le.trans (hψs τ h).1) s)
  obtain ⟨c, R, hc, hR, h⟩ := exists_lower_normalized hC hAB hK ha₀ hc₁ hg0 hgc hgs hG
  obtain ⟨m, hm, hma⟩ := exists_rpow_lower (a₁ := a₁) ha₀ s
  refine ⟨m * c, R, mul_pos hm hc, hR, fun x hx a ha => ?_⟩
  have hx0 : 0 < ‖x‖ := by linarith
  have ha' : 0 < a := ha₀.trans_le ha.1
  have h1 := h x hx a ha.1
  rw [← hd, ← normalize_integral ha' hs (fun τ h => hc₁.trans_le (hψs τ h).1) hx0, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
  set I := ‖∫ τ : ℝ, WaveRep.phase (τ * -(a * ‖x‖)) *
    ((ψ τ : ℂ) * ((((a * τ) ^ n : ℝ) : ℂ) * ballKernel n lam ((a * τ) • x)))‖
  have h2 : a ^ s * ‖x‖ ^ (-d) * (a ^ (-s) * ‖x‖ ^ d * I) = I := by
    have h3 : a ^ s * a ^ (-s) = 1 := by rw [← Real.rpow_add ha', add_neg_cancel, Real.rpow_zero]
    have h4 : ‖x‖ ^ (-d) * ‖x‖ ^ d = 1 := by
      rw [← Real.rpow_add hx0, neg_add_cancel, Real.rpow_zero]
    calc _ = (a ^ s * a ^ (-s)) * (‖x‖ ^ (-d) * ‖x‖ ^ d) * I := by ring
      _ = I := by rw [h3, h4, one_mul, one_mul]
  rw [← h2]
  calc m * c * ‖x‖ ^ (-d) = m * ‖x‖ ^ (-d) * c := by ring
    _ ≤ a ^ s * ‖x‖ ^ (-d) * (a ^ (-s) * ‖x‖ ^ d * I) := by
      gcongr
      exact hma a ha

end ConeMultiplier.WedgeAux
