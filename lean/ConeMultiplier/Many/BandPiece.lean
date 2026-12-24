/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Many.Dominate
public import ConeMultiplier.Upper.DyadicMax
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The means of one band-limited function over dyadic intervals

A function `g` with frequencies `|τ| ~ 2^k` is nearly constant on intervals shorter than `2^{-k}`
and has small means over intervals that are longer. Both follow from one estimate for the operators
with the symbols `σ(2^{-k} τ)`, applied to the derivative and to the antiderivative of `g`.
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

/-! ### Convolution with a decaying kernel -/

/-- The weight `c (c|a - u| + 1)^{-2}`. -/
private theorem weight_shift {c L a t : ℝ} (hc : 0 < c) (hL : 1 ≤ c * L) (hat : |a - t| ≤ L) (u : ℝ) :
    normalizedTimePower c 2 (a - u) ≤ ENNReal.ofReal (4 * (c * L)) * normalizedTimePower L⁻¹ 2 (t - u) := by
  have hL0 : 0 < L := by
    by_contra h
    nlinarith [not_lt.1 h]
  rw [normalizedTimePower, normalizedTimePower, ← ENNReal.ofReal_mul hc.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : L⁻¹ * |t - u| + 1 ≤ 2 * (c * |a - u| + 1) := by
    have h2 : |t - u| ≤ |a - u| + L := by
      have := abs_sub_le t a u
      rw [abs_sub_comm t a] at this
      linarith
    have h3 : L⁻¹ ≤ c := by
      rw [inv_le_iff_one_le_mul₀ hL0]
      linarith
    have h4 : L⁻¹ * |t - u| ≤ L⁻¹ * |a - u| + 1 := by
      calc L⁻¹ * |t - u| ≤ L⁻¹ * (|a - u| + L) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = L⁻¹ * |a - u| + 1 := by field_simp
    have h5 : L⁻¹ * |a - u| ≤ c * |a - u| := mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
    have h6 : 0 ≤ c * |a - u| := by positivity
    linarith
  have hx : 0 < L⁻¹ * |t - u| + 1 := by positivity
  have hy : 0 < c * |a - u| + 1 := by positivity
  rw [Real.rpow_neg hx.le, Real.rpow_neg hy.le, Real.rpow_two, Real.rpow_two]
  have h7 : ((c * |a - u| + 1) ^ 2)⁻¹ ≤ 4 * ((L⁻¹ * |t - u| + 1) ^ 2)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ (by positivity), mul_assoc, inv_mul_eq_div, ← mul_div_assoc,
      le_div_iff₀ (by positivity)]
    nlinarith
  calc c * ((c * |a - u| + 1) ^ 2)⁻¹ ≤ c * (4 * ((L⁻¹ * |t - u| + 1) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left h7 hc.le
    _ = _ := by field_simp

/-- Convolution with the `L¹`-dilates of a Schwartz function, against the maximal function of order
`r` at a point in the distance `L`. -/
private theorem conv_le_maximal {r : ℝ} (hr : 1 < r) (φ : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ≥0, ∀ (g : ℝ → ℂ) (c L a t : ℝ), Measurable g → 0 < c → 1 ≤ c * L → |a - t| ≤ L →
      ∫⁻ u, ‖g u‖ₑ * ‖(c : ℂ) * φ (c * (a - u))‖ₑ ≤
        C * (ENNReal.ofReal (c * L) * ballMaximal volume (fun u => ‖g u‖ₑ ^ r) t) ^ (1 / r) := by
  have hr0 : 0 < r := by linarith
  have hconj : r.HolderConjugate (r / (r - 1)) := Real.HolderConjugate.conjExponent hr
  obtain ⟨D, hD⟩ : ∃ D : ℝ, 0 ≤ D ∧ ∀ x, ‖φ x‖ ≤ D * (|x| + 1) ^ (-(2 : ℝ)) := by
    obtain ⟨D₀, h₀⟩ := φ.decay 0 0
    obtain ⟨D₂, h₂⟩ := φ.decay 2 0
    refine ⟨2 * D₀ + 2 * D₂, by linarith [h₀.1, h₂.1], fun x => ?_⟩
    have h3 := h₀.2 x
    have h4 := h₂.2 x
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h3 h4
    have hx : 0 < |x| + 1 := by positivity
    rw [Real.rpow_neg hx.le, Real.rpow_two, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    nlinarith [norm_nonneg (φ x), sq_nonneg (|x| - 1), mul_nonneg (norm_nonneg (φ x)) (sq_nonneg (|x| - 1))]
  set M₂ := linePolynomialMass 2 with hM₂
  have hM₂t : M₂ ≠ ⊤ := linePolynomialMass_two_ne_top
  set K : ℝ≥0∞ := ENNReal.ofReal D * ((4 * M₂) ^ (1 / r) * M₂ ^ (1 / (r / (r - 1)))) with hK
  have hKt : K ≠ ⊤ := by
    have h1 : (0 : ℝ) ≤ 1 / r := by positivity
    have h2 : 0 ≤ 1 / (r / (r - 1)) := by
      have : 0 < r - 1 := by linarith
      positivity
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg h1 (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hM₂t))
      (ENNReal.rpow_ne_top_of_nonneg h2 hM₂t))
  refine ⟨K.toNNReal, fun g c L a t hg hc hcL hat => ?_⟩
  rw [ENNReal.coe_toNNReal hKt]
  set Mg := ballMaximal volume (fun u => ‖g u‖ₑ ^ r) t with hMg
  have hL0 : 0 < L := by
    by_contra h
    nlinarith [not_lt.1 h]
  -- the measure with the density of the weight
  set w : ℝ → ℝ≥0∞ := fun u => normalizedTimePower c 2 (a - u) with hw
  have hwm : Measurable w := (measurable_normalizedTimePower c 2).comp (measurable_const.sub measurable_id)
  set ν := (volume : Measure ℝ).withDensity w with hν
  have hint : ∀ F : ℝ → ℝ≥0∞, Measurable F → ∫⁻ u, F u ∂ν = ∫⁻ u, F u * w u := fun F hF => by
    rw [hν, lintegral_withDensity_eq_lintegral_mul _ hwm hF]
    exact lintegral_congr fun u => mul_comm _ _
  have hmass : ∫⁻ _, 1 ∂ν = M₂ := by
    rw [hint _ measurable_const, hM₂, ← normalized_line_polynomial_mass hc 2 a,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun u => ?_
    show 1 * normalizedTimePower c 2 (a - u) = _
    rw [one_mul, normalizedTimePower, dist_comm, Real.dist_eq]
  have hker : ∀ u, ‖(c : ℂ) * φ (c * (a - u))‖ₑ ≤ ENNReal.ofReal D * w u := fun u => by
    show _ ≤ ENNReal.ofReal D * normalizedTimePower c 2 (a - u)
    rw [normalizedTimePower, ← mul_assoc, ← ENNReal.ofReal_mul hD.1,
      ← ENNReal.ofReal_mul (mul_nonneg hD.1 hc.le), ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    have h := hD.2 (c * (a - u))
    rw [abs_mul, abs_of_pos hc] at h
    calc c * ‖φ (c * (a - u))‖ ≤ c * (D * (c * |a - u| + 1) ^ (-(2 : ℝ))) :=
          mul_le_mul_of_nonneg_left h hc.le
      _ = _ := by ring
  have hpow : ∫⁻ u, ‖g u‖ₑ ^ r ∂ν ≤ 4 * M₂ * (ENNReal.ofReal (c * L) * Mg) := by
    rw [hint _ (hg.enorm.pow_const r)]
    calc ∫⁻ u, ‖g u‖ₑ ^ r * w u
        ≤ ∫⁻ u, ENNReal.ofReal (4 * (c * L)) *
            (‖g u‖ₑ ^ r * normalizedTimePower L⁻¹ 2 (t - u)) := by
          refine lintegral_mono fun u => ?_
          rw [mul_left_comm]
          exact mul_le_mul_right (weight_shift hc hcL hat u) _
      _ = ENNReal.ofReal (4 * (c * L)) *
            ∫⁻ u, ‖g u‖ₑ ^ r * normalizedTimePower L⁻¹ 2 (t - u) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (4 * (c * L)) * (M₂ * Mg) :=
          mul_le_mul_right (normalized_timePower_le_maximal (inv_pos.2 hL0) two_pos
            (hg.enorm.pow_const r) t) _
      _ = _ := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
          ring
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hconj (f := fun u => ‖g u‖ₑ) (g := fun _ => 1)
    hg.enorm.aemeasurable aemeasurable_const
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, hmass] at hhold
  calc ∫⁻ u, ‖g u‖ₑ * ‖(c : ℂ) * φ (c * (a - u))‖ₑ
      ≤ ∫⁻ u, ENNReal.ofReal D * (‖g u‖ₑ * w u) := by
        refine lintegral_mono fun u => ?_
        rw [mul_left_comm]
        exact mul_le_mul_right (hker u) _
    _ = ENNReal.ofReal D * ∫⁻ u, ‖g u‖ₑ ∂ν := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hint _ hg.enorm]
    _ ≤ ENNReal.ofReal D * ((4 * M₂ * (ENNReal.ofReal (c * L) * Mg)) ^ (1 / r) *
          M₂ ^ (1 / (r / (r - 1)))) := by
        refine mul_le_mul_right (hhold.trans (mul_le_mul_left
          (ENNReal.rpow_le_rpow hpow (by positivity)) _)) _
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / r), hK]
        ring

/-! ### Multipliers on the line -/

private theorem integrable_symbol_line {σ : ℝ → ℂ} (hσ : Continuous σ) {B : ℝ} (hB : ∀ x, ‖σ x‖ ≤ B)
    (c : ℝ) (ψ : 𝓢(ℝ, ℂ)) : Integrable fun τ => σ (c⁻¹ * τ) * ψ τ :=
  ψ.integrable.bdd_mul (hσ.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun _ => hB _)

/-- The operator with the symbol `σ(τ/c)` is the convolution with a dilate of `𝓕⁻ σ`. -/
private theorem multiplier_eq_conv (σ g : 𝓢(ℝ, ℂ)) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    𝓕⁻ (fun τ : ℝ => σ (c⁻¹ * τ) * 𝓕 (g : ℝ → ℂ) τ) x =
      ∫ u, g u * ((c : ℂ) * (𝓕⁻ σ : 𝓢(ℝ, ℂ)) (c * (x - u))) := by
  have hσi : Integrable fun τ : ℝ => Real.fourierChar (τ * x) • σ (c⁻¹ * τ) := by
    have h1 : Integrable fun τ : ℝ => σ (c⁻¹ * τ) :=
      (integrable_comp_mul_left_iff (fun τ => σ τ) (inv_ne_zero hc.ne')).2 σ.integrable
    exact h1.congr' (((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_id.mul continuous_const))).smul (σ.continuous.comp
        (continuous_const.mul continuous_id))).aestronglyMeasurable)
      (Eventually.of_forall fun τ => (Circle.norm_smul _ _).symm)
  have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
    (e := Real.fourierChar) (L := LinearMap.mul ℝ ℝ) (f := (g : ℝ → ℂ))
    (g := fun τ : ℝ => Real.fourierChar (τ * x) • σ (c⁻¹ * τ)) Real.continuous_fourierChar
    (by simpa using continuous_mul) g.integrable hσi
  have h2 : 𝓕⁻ (fun τ : ℝ => σ (c⁻¹ * τ) * 𝓕 (g : ℝ → ℂ) τ) x =
      ∫ τ, VectorFourier.fourierIntegral Real.fourierChar volume (LinearMap.mul ℝ ℝ) (g : ℝ → ℂ) τ •
        (Real.fourierChar (τ * x) • σ (c⁻¹ * τ)) := by
    rw [Real.fourierInv_eq]
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    have h3 : 𝓕 (g : ℝ → ℂ) τ =
        VectorFourier.fourierIntegral Real.fourierChar volume (LinearMap.mul ℝ ℝ) (g : ℝ → ℂ) τ := by
      rw [Real.fourier_real_eq]
      rfl
    simp only [h3, Circle.smul_def, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [mul_comm x τ]
    ring
  rw [h2, hflip]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [smul_eq_mul]
  congr 1
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, VectorFourier.fourierIntegral]
  have h4 := Measure.integral_comp_mul_left
    (fun s : ℝ => Real.fourierChar (s * (c * (x - u))) • σ s) c⁻¹
  rw [inv_inv, abs_of_pos hc, Complex.real_smul] at h4
  simp only [RCLike.inner_apply, conj_trivial]
  calc _ = ∫ τ, Real.fourierChar (c⁻¹ * τ * (c * (x - u))) • σ (c⁻¹ * τ) := by
        refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
        simp only [LinearMap.flip_apply, LinearMap.mul_apply']
        rw [smul_smul, ← AddChar.map_add_eq_mul]
        congr 2
        field_simp
        ring
    _ = _ := by
        rw [h4]
        congr 2
        funext s
        rw [mul_comm s]

/-- The derivative of an inverse Fourier integral. -/
private theorem hasDerivAt_fourierInv {ψ : ℝ → ℂ} (h0 : Integrable ψ)
    (h1 : Integrable fun τ : ℝ => τ • ψ τ) (x : ℝ) :
    HasDerivAt (𝓕⁻ ψ) (𝓕⁻ (fun τ : ℝ => (2 * Real.pi * Complex.I * τ) * ψ τ) x) x := by
  have h2 := (Real.hasDerivAt_fourier h0 h1 (-x)).scomp x (hasDerivAt_neg x)
  have h3 : (𝓕 ψ ∘ fun y : ℝ => -y) = 𝓕⁻ ψ := by
    funext y
    rw [Function.comp_apply, Real.fourierInv_eq_fourier_neg]
  rw [h3] at h2
  convert h2 using 1
  rw [Real.fourierInv_eq_fourier_neg, neg_one_smul, Real.fourier_real_eq, Real.fourier_real_eq,
    ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
  simp only [Circle.smul_def, smul_eq_mul]
  ring

/-- The pointwise bound for the operator with the symbol `σ(τ/c)`. -/
private theorem multiplier_le_maximal {r : ℝ} (hr : 1 < r) (σ : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ≥0, ∀ (g : 𝓢(ℝ, ℂ)) (c L a t : ℝ), 0 < c → 1 ≤ c * L → |a - t| ≤ L →
      ‖𝓕⁻ (fun τ : ℝ => σ (c⁻¹ * τ) * 𝓕 (g : ℝ → ℂ) τ) a‖ₑ ≤
        C * (ENNReal.ofReal (c * L) * ballMaximal volume (fun u => ‖g u‖ₑ ^ r) t) ^ (1 / r) := by
  obtain ⟨C, h⟩ := conv_le_maximal hr (𝓕⁻ σ : 𝓢(ℝ, ℂ))
  refine ⟨C, fun g c L a t hc hcL hat => ?_⟩
  rw [multiplier_eq_conv σ g hc a]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_trans (le_of_eq ?_)
    (h g c L a t g.continuous.measurable hc hcL hat))
  simp only [enorm_mul]

/-! ### The two cutoffs -/

/-- A smooth cutoff of the band, its product with `2πiτ` and its quotient by `2πiτ`. -/
private theorem exists_band_symbols (N : ℕ) :
    ∃ χ : ℝ → ℂ, ∃ θ ρ : 𝓢(ℝ, ℂ), (∀ τ, (2 : ℝ) ^ (-(N : ℤ)) ≤ |τ| → |τ| ≤ (2 : ℝ) ^ (N : ℤ) → χ τ = 1) ∧
      (∀ τ : ℝ, θ τ = (2 * Real.pi * Complex.I * τ) * χ τ) ∧
      ∀ τ : ℝ, (2 * Real.pi * Complex.I * τ) * ρ τ = χ τ := by
  have h2 : (0 : ℝ) < 2 ^ (-(N : ℤ)) := by positivity
  have h3 : (2 : ℝ) ^ (-(N : ℤ)) ≤ 2 ^ (N : ℤ) := zpow_le_zpow_right₀ one_le_two (by omega)
  let b₁ : ContDiffBump (0 : ℝ) := ⟨2 ^ (N : ℤ), 2 * 2 ^ (N : ℤ), by positivity, by linarith⟩
  let b₀ : ContDiffBump (0 : ℝ) := ⟨2 ^ (-(N : ℤ)) / 4, 2 ^ (-(N : ℤ)) / 2, by positivity, by linarith⟩
  set χ : ℝ → ℂ := fun τ => ((b₁ τ - b₀ τ : ℝ) : ℂ) with hχ
  have hsm : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp (b₁.contDiff.sub b₀.contDiff)
  have hcs : HasCompactSupport χ := by
    refine (b₁.hasCompactSupport.sub b₀.hasCompactSupport).comp_left (g := fun x : ℝ => (x : ℂ)) ?_
    simp
  have hzero : ∀ τ, |τ| < 2 ^ (-(N : ℤ)) / 4 → χ τ = 0 := fun τ hτ => by
    have e1 : b₁ τ = 1 := b₁.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      show |τ| ≤ 2 ^ (N : ℤ)
      linarith)
    have e0 : b₀ τ = 1 := b₀.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      exact hτ.le)
    simp only [hχ, e1, e0, sub_self, Complex.ofReal_zero]
  have hlin : ContDiff ℝ ∞ fun τ : ℝ => (2 * Real.pi * Complex.I * τ : ℂ) :=
    contDiff_const.mul Complex.ofRealCLM.contDiff
  have hne : ∀ τ : ℝ, τ ≠ 0 → (2 * Real.pi * Complex.I * τ : ℂ) ≠ 0 := fun τ hτ => by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
    · exact_mod_cast Real.pi_ne_zero
    · exact_mod_cast hτ
  have hρ : ContDiff ℝ ∞ fun τ : ℝ => χ τ / (2 * Real.pi * Complex.I * τ) := by
    rw [contDiff_iff_contDiffAt]
    intro τ
    by_cases hτ : τ = 0
    · have hev : (fun τ : ℝ => χ τ / (2 * Real.pi * Complex.I * τ)) =ᶠ[𝓝 τ] fun _ => 0 := by
        have hball : Metric.ball (0 : ℝ) (2 ^ (-(N : ℤ)) / 4) ∈ 𝓝 τ := by
          rw [hτ]
          exact Metric.ball_mem_nhds _ (by positivity)
        filter_upwards [hball] with y hy
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
        rw [hzero y hy, zero_div]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · simp only [div_eq_mul_inv]
      exact hsm.contDiffAt.mul ((hlin.contDiffAt (x := τ)).inv (hne τ hτ))
  have hθc : HasCompactSupport fun τ : ℝ => (2 * Real.pi * Complex.I * τ) * χ τ := hcs.mul_left
  have hρc : HasCompactSupport fun τ : ℝ => χ τ / (2 * Real.pi * Complex.I * τ) := by
    simp only [div_eq_mul_inv]
    exact hcs.mul_right
  refine ⟨χ, hθc.toSchwartzMap (hlin.mul hsm), hρc.toSchwartzMap hρ, fun τ h4 h5 => ?_,
    fun τ => rfl, fun τ => ?_⟩
  · have e1 : b₁ τ = 1 := b₁.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      exact h5)
    have e0 : b₀ τ = 0 := b₀.zero_of_le_dist (by
      rw [dist_zero_right, Real.norm_eq_abs]
      show 2 ^ (-(N : ℤ)) / 2 ≤ |τ|
      linarith)
    simp only [hχ, e1, e0, sub_zero, Complex.ofReal_one]
  · show (2 * Real.pi * Complex.I * τ) * (χ τ / (2 * Real.pi * Complex.I * τ)) = χ τ
    by_cases hτ : τ = 0
    · rw [hzero τ (by rw [hτ, abs_zero]; positivity), zero_div, mul_zero]
    · rw [mul_div_cancel₀ _ (hne τ hτ)]

/-! ### The derivative and the antiderivative of a band-limited function -/

/-- For a function with frequencies `|τ| ~ c`: its derivative is bounded by `c` times the maximal
function, at points in the distance `L ≥ 1/c`, and it is `c⁻¹` times the derivative of a function
with the same bound. -/
theorem band_derivatives {r : ℝ} (hr : 1 < r) (N : ℕ) :
    ∃ C : ℝ≥0, ∀ (k : ℤ) (g : 𝓢(ℝ, ℂ)), (∀ τ, 𝓕 (g : ℝ → ℂ) τ ≠ 0 →
        (2 : ℝ) ^ (k - (N : ℤ)) ≤ |τ| ∧ |τ| ≤ (2 : ℝ) ^ (k + (N : ℤ))) →
      ∃ g' G : ℝ → ℂ, (∀ x, HasDerivAt (g : ℝ → ℂ) (((2 : ℝ) ^ k : ℝ) * g' x) x) ∧
        (∀ x, HasDerivAt G (((2 : ℝ) ^ k : ℝ) * g x) x) ∧
        ∀ L a t : ℝ, 1 ≤ (2 : ℝ) ^ k * L → |a - t| ≤ L →
          ‖g' a‖ₑ ≤ C * (ENNReal.ofReal ((2 : ℝ) ^ k * L) *
            ballMaximal volume (fun u => ‖g u‖ₑ ^ r) t) ^ (1 / r) ∧
          ‖G a‖ₑ ≤ C * (ENNReal.ofReal ((2 : ℝ) ^ k * L) *
            ballMaximal volume (fun u => ‖g u‖ₑ ^ r) t) ^ (1 / r) := by
  obtain ⟨χ, θ, ρ, hχ1, hθ, hρ⟩ := exists_band_symbols N
  obtain ⟨C₁, h₁⟩ := multiplier_le_maximal hr θ
  obtain ⟨C₂, h₂⟩ := multiplier_le_maximal hr ρ
  refine ⟨C₁ + C₂, fun k g hg => ?_⟩
  set c : ℝ := 2 ^ k with hc
  have hc0 : 0 < c := by positivity
  have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
  set ĝ : 𝓢(ℝ, ℂ) := 𝓕 g with hĝ
  have hĝe : (ĝ : ℝ → ℂ) = 𝓕 (g : ℝ → ℂ) := SchwartzMap.fourier_coe g
  have hband : ∀ τ : ℝ, χ (c⁻¹ * τ) * ĝ τ = ĝ τ := fun τ => by
    by_cases h0 : ĝ τ = 0
    · rw [h0, mul_zero]
    · rw [hĝe] at h0
      obtain ⟨h3, h4⟩ := hg τ h0
      rw [hχ1, one_mul]
      · rw [abs_mul, abs_of_pos (inv_pos.2 hc0), inv_mul_eq_div, le_div_iff₀ hc0, hc,
          ← zpow_add₀ two_ne_zero, add_comm]
        exact h3
      · rw [abs_mul, abs_of_pos (inv_pos.2 hc0), inv_mul_eq_div, div_le_iff₀ hc0, hc,
          ← zpow_add₀ two_ne_zero, add_comm]
        exact h4
  have hinv : 𝓕⁻ (ĝ : ℝ → ℂ) = g := by
    rw [← SchwartzMap.fourierInv_coe, hĝ, FourierPair.fourierInv_fourier_eq]
  have hmoment : ∀ (σ : 𝓢(ℝ, ℂ)), Integrable (fun τ : ℝ => σ (c⁻¹ * τ) * ĝ τ) ∧
      Integrable fun τ : ℝ => τ • (σ (c⁻¹ * τ) * ĝ τ) := fun σ => by
    obtain ⟨B, hB⟩ := σ.decay 0 0
    have hB' : ∀ x, ‖σ x‖ ≤ B := fun x => by simpa using hB.2 x
    refine ⟨integrable_symbol_line σ.continuous hB' c ĝ, ?_⟩
    have h5 : Integrable fun τ : ℝ => ‖τ‖ ^ 1 * ‖ĝ τ‖ := ĝ.integrable_pow_mul volume 1
    refine (h5.const_mul B).mono' ((continuous_id.smul ((σ.continuous.comp
      (continuous_const.mul continuous_id)).mul ĝ.continuous)).aestronglyMeasurable)
      (Eventually.of_forall fun τ => ?_)
    rw [norm_smul, norm_mul, pow_one]
    calc ‖τ‖ * (‖σ (c⁻¹ * τ)‖ * ‖ĝ τ‖) ≤ ‖τ‖ * (B * ‖ĝ τ‖) := by
          gcongr
          exact hB' _
      _ = _ := by ring
  have hscale : ∀ τ : ℝ, (2 * Real.pi * Complex.I * τ : ℂ) =
      c * (2 * Real.pi * Complex.I * ((c⁻¹ * τ : ℝ) : ℂ)) := fun τ => by
    push_cast
    field_simp
  refine ⟨𝓕⁻ (fun τ : ℝ => θ (c⁻¹ * τ) * 𝓕 (g : ℝ → ℂ) τ),
    𝓕⁻ (fun τ : ℝ => ρ (c⁻¹ * τ) * 𝓕 (g : ℝ → ℂ) τ), fun x => ?_, fun x => ?_,
    fun L a t hL hat => ⟨(h₁ g c L a t hc0 hL hat).trans ?_, (h₂ g c L a t hc0 hL hat).trans ?_⟩⟩
  · have h5 : Integrable fun τ : ℝ => τ • ĝ τ := by
      refine (ĝ.integrable_pow_mul volume 1).mono'
        (continuous_id.smul ĝ.continuous).aestronglyMeasurable (Eventually.of_forall fun τ => ?_)
      rw [norm_smul, pow_one]
    have h6 := hasDerivAt_fourierInv ĝ.integrable h5 x
    rw [hinv] at h6
    convert h6 using 1
    rw [Real.fourierInv_eq, Real.fourierInv_eq, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    simp only [Circle.smul_def, smul_eq_mul]
    rw [hscale τ, ← hĝe, hθ]
    have h8 := hband τ
    calc _ = (Real.fourierChar (inner ℝ τ x) : ℂ) * c * (2 * Real.pi * Complex.I * ((c⁻¹ * τ : ℝ) : ℂ)) *
          (χ (c⁻¹ * τ) * ĝ τ) := by ring
      _ = _ := by rw [h8]; ring
  · have h6 := hasDerivAt_fourierInv (hmoment ρ).1 (hmoment ρ).2 x
    rw [hĝe] at h6
    convert h6 using 1
    rw [← congrFun hinv x, Real.fourierInv_eq, Real.fourierInv_eq, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    simp only [Circle.smul_def, smul_eq_mul]
    rw [hscale τ, ← hĝe]
    have h7 := hρ (c⁻¹ * τ)
    have h8 := hband τ
    calc _ = (Real.fourierChar (inner ℝ τ x) : ℂ) * c * (χ (c⁻¹ * τ) * ĝ τ) := by rw [h8]; ring
      _ = _ := by rw [← h7]; ring
  · gcongr
    simp
  · gcongr
    simp

end ConeMultiplier
