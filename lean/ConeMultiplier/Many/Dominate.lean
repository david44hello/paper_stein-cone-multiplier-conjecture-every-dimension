/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Many.MixedMax
public import OAI.Analysis.Fourier.Radial.Kernel

/-!
# Kernels adapted to rectangles are dominated by the two maximal functions
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

private noncomputable def powerProfile (q r : ℝ) : ℝ :=
  (1 + r) ^ (-q)

private noncomputable def ballProfile (ρ r : ℝ) : ℝ :=
  if r ≤ ρ then 1 else 0

private noncomputable def truncatedPowerProfile (q ρ r : ℝ) : ℝ :=
  if r ≤ ρ then powerProfile q r else 0

/-- A normalized product majorant at the two rectangle scales. -/
private noncomputable def rectMajorant (n : ℕ) (j k : ℤ)
    (A B : ℝ → ℝ) (w : Spacetime n) : ℝ :=
  (((2 : ℝ) ^ (j + k)) ^ n * (2 : ℝ) ^ k) *
    A ((2 : ℝ) ^ (j + k) * ‖spatial w‖) *
    B ((2 : ℝ) ^ k * |temporal w|)

private theorem spatial_joinTime_aux {n : ℕ} (x : Space n) (t : ℝ) :
    spatial (joinTime x t) = x := by
  ext i
  change joinTime x t i.castSucc = x i
  exact joinTime_castSucc x t i

private theorem spatial_sub_aux {n : ℕ} (z y : Spacetime n) :
    spatial (z - y) = spatial z - spatial y := by
  ext i
  rfl

private theorem temporal_sub_aux {n : ℕ} (z y : Spacetime n) :
    temporal (z - y) = temporal z - temporal y := by
  rfl

private theorem measurable_spatial_aux {n : ℕ} :
    Measurable (spatial (n := n)) := by
  unfold spatial
  fun_prop

private theorem measurable_temporal_aux {n : ℕ} :
    Measurable (temporal (n := n)) := by
  unfold temporal
  fun_prop

/-- Allocate `n + 1` powers of decay to space and two powers to time. -/
private theorem powerProfile_joinTime (n : ℕ) (x : Space n) (t : ℝ) :
    powerProfile ((n : ℝ) + 3) ‖joinTime x t‖ ≤
      powerProfile ((n : ℝ) + 1) ‖x‖ * powerProfile 2 |t| := by
  unfold powerProfile
  have hx :
      (1 + ‖joinTime x t‖) ^ (-((n : ℝ) + 1)) ≤
        (1 + ‖x‖) ^ (-((n : ℝ) + 1)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity)
      (by linarith [WaveRep.norm_le_joinTime x t])
      (neg_nonpos.mpr (by positivity))
  have ht :
      (1 + ‖joinTime x t‖) ^ (-(2 : ℝ)) ≤
        (1 + |t|) ^ (-(2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity)
      (by linarith [WaveRep.abs_le_joinTime x t])
      (by norm_num)
  calc
    (1 + ‖joinTime x t‖) ^ (-((n : ℝ) + 3)) =
        (1 + ‖joinTime x t‖) ^ (-((n : ℝ) + 1)) *
          (1 + ‖joinTime x t‖) ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_add (by positivity)]
      congr 1
      ring
    _ ≤ (1 + ‖x‖) ^ (-((n : ℝ) + 1)) *
        (1 + |t|) ^ (-(2 : ℝ)) :=
      mul_le_mul hx ht (by positivity) (by positivity)

/-- A separable bound on the original kernel gives the corresponding normalized
rectangle majorant. -/
private theorem norm_rectKernel_le_majorant {n : ℕ}
    {K : Spacetime n → ℂ} {c : ℝ} {A B : ℝ → ℝ}
    (hK : ∀ (x : Space n) (t : ℝ),
      ‖K (joinTime x t)‖ ≤ c * A ‖x‖ * B |t|)
    (j k : ℤ) (w : Spacetime n) :
    ‖rectKernel K j k w‖ ≤ c * rectMajorant n j k A B w := by
  have ha : 0 < (2 : ℝ) ^ (j + k) := zpow_pos (by norm_num) _
  have hb : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) _
  have hab : 0 < ((2 : ℝ) ^ (j + k)) ^ n * (2 : ℝ) ^ k :=
    mul_pos (pow_pos ha _) hb
  have hs := hK ((2 : ℝ) ^ (j + k) • spatial w)
    ((2 : ℝ) ^ k * temporal w)
  simp only [norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_pos ha, abs_of_pos hb] at hs
  calc
    ‖rectKernel K j k w‖ =
        (((2 : ℝ) ^ (j + k)) ^ n * (2 : ℝ) ^ k) *
          ‖K (joinTime ((2 : ℝ) ^ (j + k) • spatial w)
            ((2 : ℝ) ^ k * temporal w))‖ := by
      simp only [rectKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (pow_pos ha n), abs_of_pos hb]
    _ ≤ (((2 : ℝ) ^ (j + k)) ^ n * (2 : ℝ) ^ k) *
        (c * A ((2 : ℝ) ^ (j + k) * ‖spatial w‖) *
          B ((2 : ℝ) ^ k * |temporal w|)) :=
      mul_le_mul_of_nonneg_left hs hab.le
    _ = c * rectMajorant n j k A B w := by
      dsimp only [rectMajorant]
      ring

/-- Lift the real-valued majorant through the nonnegative convolution integral. -/
private theorem rectKernel_integral_le_majorant {n : ℕ}
    {K : Spacetime n → ℂ} {c : ℝ} {A B : ℝ → ℝ}
    (hK : ∀ (x : Space n) (t : ℝ),
      ‖K (joinTime x t)‖ ≤ c * A ‖x‖ * B |t|)
    (j k : ℤ) (g : Spacetime n → ℂ) (z : Spacetime n) :
    (∫⁻ y, ‖rectKernel K j k (z - y)‖ₑ * ‖g y‖ₑ) ≤
      ∫⁻ y, ENNReal.ofReal (c * rectMajorant n j k A B (z - y)) * ‖g y‖ₑ := by
  refine lintegral_mono (fun y => ?_)
  have h := ENNReal.ofReal_le_ofReal
    (norm_rectKernel_le_majorant (A := A) (B := B) hK j k (z - y))
  have h' :
      ‖rectKernel K j k (z - y)‖ₑ ≤
        ENNReal.ofReal (c * rectMajorant n j k A B (z - y)) := by
    simpa only [ofReal_norm] using h
  simpa only [mul_comm] using (mul_le_mul_right h' ‖g y‖ₑ)

noncomputable def linePolynomialMass (q : ℝ) : ℝ≥0∞ :=
  ∫⁻ t : ℝ, ENNReal.ofReal ((|t| + 1) ^ (-q))

private noncomputable def normalizedSpacePower (n : ℕ) (a q : ℝ)
    (x : Space n) : ℝ≥0∞ :=
  ENNReal.ofReal (a ^ n) * ENNReal.ofReal ((a * ‖x‖ + 1) ^ (-q))

noncomputable def normalizedTimePower (b q t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal b * ENNReal.ofReal ((b * |t| + 1) ^ (-q))

private theorem measurable_normalizedSpacePower (n : ℕ) (a q : ℝ) :
    Measurable (normalizedSpacePower n a q) := by
  unfold normalizedSpacePower
  exact measurable_const.mul
    (((measurable_const.mul continuous_norm.measurable).add_const 1).pow_const
      (-q)).ennreal_ofReal

theorem measurable_normalizedTimePower (b q : ℝ) :
    Measurable (normalizedTimePower b q) := by
  unfold normalizedTimePower
  exact measurable_const.mul
    (((measurable_const.mul measurable_id.abs).add_const 1).pow_const
      (-q)).ennreal_ofReal

private theorem normalizedSpacePower_ne_top (n : ℕ) (a q : ℝ) (x : Space n) :
    normalizedSpacePower n a q x ≠ ⊤ := by
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

theorem linePolynomialMass_two_ne_top :
    linePolynomialMass 2 ≠ ⊤ := by
  have hi : Integrable (fun t : ℝ => (|t| + 1) ^ (-(2 : ℝ))) := by
    simpa only [Real.norm_eq_abs, add_comm] using
      (integrable_one_add_norm (E := ℝ) (r := (2 : ℝ)) (by norm_num))
  have h := hi.hasFiniteIntegral
  change (∫⁻ t : ℝ, ‖(|t| + 1) ^ (-(2 : ℝ))‖ₑ) < ⊤ at h
  apply ne_of_lt
  simpa only [linePolynomialMass, Real.enorm_eq_ofReal
    (Real.rpow_nonneg (by positivity : 0 ≤ |(_ : ℝ)| + 1) (-(2 : ℝ)))] using h

/-- The temporal normalization cancels the one-dimensional change of volume. -/
theorem normalized_line_polynomial_mass {a : ℝ} (ha : 0 < a)
    (q x : ℝ) :
    ENNReal.ofReal a *
        (∫⁻ y : ℝ, ENNReal.ofReal ((a * dist y x + 1) ^ (-q))) =
      linePolynomialMass q := by
  let F : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal ((|t| + 1) ^ (-q))
  have hF : Measurable F :=
    ((measurable_id.abs.add_const 1).pow_const (-q)).ennreal_ofReal
  have hshift :
      (∫⁻ y : ℝ, ENNReal.ofReal ((a * dist y x + 1) ^ (-q))) =
        ∫⁻ y : ℝ, F (a * y) := by
    calc
      _ = ∫⁻ y : ℝ, ENNReal.ofReal ((a * |y| + 1) ^ (-q)) := by
        simpa only [dist_eq_norm, Real.norm_eq_abs] using
          (lintegral_sub_right_eq_self (μ := volume)
            (fun y : ℝ => ENNReal.ofReal ((a * |y| + 1) ^ (-q))) x)
      _ = _ := by
        simp only [F, abs_mul, abs_of_pos ha]
  rw [hshift]
  simpa only [zero_add, abs_of_pos ha, linePolynomialMass, F] using
    (lintegral_scale hF ha.ne' (0 : ℝ))

/-- Normalized polynomial kernels on the time axis are controlled by the line
maximal function. -/
theorem normalized_timePower_le_maximal {a q : ℝ}
    (ha : 0 < a) (hq : 0 < q) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) (x : ℝ) :
    (∫⁻ y : ℝ, f y * normalizedTimePower a q (x - y)) ≤
      linePolynomialMass q * ballMaximal volume f x := by
  have hball : ∀ (u r : ℝ), 0 < r →
      volume (Metric.ball u r) ≠ 0 ∧ volume (Metric.ball u r) ≠ ⊤ := by
    intro u r hr
    simpa only [Real.volume_ball] using
      (show ENNReal.ofReal (2 * r) ≠ 0 ∧ ENNReal.ofReal (2 * r) ≠ ⊤ from
        ⟨ENNReal.ofReal_ne_zero_iff.mpr (by positivity), ENNReal.ofReal_ne_top⟩)
  have h := OAI.Analysis.Fourier.Radial.integral_scaled_polynomial_kernel_le_maximal
    volume hf hball hq ha x
  have hnormalized :
      (∫⁻ y : ℝ, f y *
        (ENNReal.ofReal a * ENNReal.ofReal ((a * dist y x + 1) ^ (-q)))) ≤
        linePolynomialMass q * ballMaximal volume f x := by
    calc
      _ = ENNReal.ofReal a *
          (∫⁻ y : ℝ, f y * ENNReal.ofReal ((a * dist y x + 1) ^ (-q))) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        apply lintegral_congr
        intro y
        ac_rfl
      _ ≤ ENNReal.ofReal a *
          (ballMaximal volume f x *
            (∫⁻ y : ℝ, ENNReal.ofReal ((a * dist y x + 1) ^ (-q)))) :=
        mul_le_mul_right h _
      _ = (ENNReal.ofReal a *
          (∫⁻ y : ℝ, ENNReal.ofReal ((a * dist y x + 1) ^ (-q)))) *
            ballMaximal volume f x := by
        ac_rfl
      _ = _ := by
        rw [normalized_line_polynomial_mass ha q x]
  simpa only [normalizedTimePower, dist_eq_norm, Real.norm_eq_abs, abs_sub_comm]
    using hnormalized

private theorem normalized_spacePower_le_maximal {n : ℕ} {a q : ℝ}
    (ha : 0 < a) (hq : 0 < q) {f : Space n → ℝ≥0∞}
    (hf : Measurable f) (x : Space n) :
    (∫⁻ y, f y * normalizedSpacePower n a q (x - y)) ≤
      polynomialKernelMass n q * ballMaximal volume f x := by
  simpa only [normalizedSpacePower, dist_eq_norm, norm_sub_rev] using
    (normalized_polynomial_kernel_le_maximal ha hq hf x)

/-- Tonelli in space and time, with the spatial factor taken outside the
temporal integral. -/
private theorem lintegral_product_coords {n : ℕ}
    {F : Spacetime n → ℝ≥0∞} (hF : Measurable F)
    {A : Space n → ℝ≥0∞} (hA : Measurable A) (hAfin : ∀ x, A x ≠ ⊤)
    {B : ℝ → ℝ≥0∞} (hB : Measurable B) (z : Spacetime n) :
    (∫⁻ y, F y * (A (spatial (z - y)) * B (temporal (z - y)))) =
      ∫⁻ x : Space n, A (spatial z - x) *
        (∫⁻ t : ℝ, F (joinTime x t) * B (temporal z - t)) := by
  have hsp : Measurable fun y : Spacetime n => spatial (z - y) :=
    measurable_spatial_aux.comp (measurable_const.sub measurable_id)
  have htm : Measurable fun y : Spacetime n => temporal (z - y) :=
    measurable_temporal_aux.comp (measurable_const.sub measurable_id)
  have hI : Measurable fun y : Spacetime n =>
      F y * (A (spatial (z - y)) * B (temporal (z - y))) :=
    hF.mul ((hA.comp hsp).mul (hB.comp htm))
  rw [lintegral_joinTime hI]
  apply lintegral_congr
  intro x
  simp only [spatial_sub_aux, temporal_sub_aux, spatial_joinTime_aux,
    WaveRep.temporal_joinTime]
  calc
    _ = ∫⁻ t : ℝ, A (spatial z - x) *
        (F (joinTime x t) * B (temporal z - t)) := by
      apply lintegral_congr
      intro t
      ac_rfl
    _ = _ := lintegral_const_mul' _ _ (hAfin _)

/-- Apply the normalized temporal estimate first and the spatial estimate
second. All dilation factors have already been cancelled. -/
private theorem normalized_product_polynomial_kernel_le_mixed (n : ℕ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {F : Spacetime n → ℝ≥0∞} (hF : Measurable F) (z : Spacetime n) :
    (∫⁻ y, F y *
      (normalizedSpacePower n a ((n : ℝ) + 1) (spatial (z - y)) *
        normalizedTimePower b 2 (temporal (z - y)))) ≤
      (polynomialKernelMass n ((n : ℝ) + 1) * linePolynomialMass 2) *
        maxSpace (maxTime F) z := by
  have hslice (x : Space n) : Measurable fun t : ℝ => F (joinTime x t) :=
    hF.comp
      (WaveRep.continuous_joinTime.comp
        (continuous_const.prodMk continuous_id)).measurable
  have houter :
      Measurable fun x : Space n => maxTime F (joinTime x (temporal z)) :=
    (measurable_maxTime hF).comp
      (WaveRep.continuous_joinTime.comp
        (continuous_id.prodMk continuous_const)).measurable
  rw [lintegral_product_coords hF
    (measurable_normalizedSpacePower n a ((n : ℝ) + 1))
    (normalizedSpacePower_ne_top n a ((n : ℝ) + 1))
    (measurable_normalizedTimePower b 2) z]
  calc
    _ ≤ ∫⁻ x : Space n, normalizedSpacePower n a ((n : ℝ) + 1)
        (spatial z - x) *
          (linePolynomialMass 2 * maxTime F (joinTime x (temporal z))) := by
      apply lintegral_mono
      intro x
      have ht :
          (∫⁻ t : ℝ, F (joinTime x t) *
            normalizedTimePower b 2 (temporal z - t)) ≤
              linePolynomialMass 2 * maxTime F (joinTime x (temporal z)) := by
        simpa only [maxTime, spatial_joinTime_aux, WaveRep.temporal_joinTime] using
          (normalized_timePower_le_maximal hb (by norm_num : (0 : ℝ) < 2)
            (hslice x) (temporal z))
      exact mul_le_mul_right ht _
    _ = linePolynomialMass 2 *
        (∫⁻ x : Space n, maxTime F (joinTime x (temporal z)) *
          normalizedSpacePower n a ((n : ℝ) + 1) (spatial z - x)) := by
      rw [← lintegral_const_mul' _ _ linePolynomialMass_two_ne_top]
      apply lintegral_congr
      intro x
      ac_rfl
    _ ≤ linePolynomialMass 2 *
        (polynomialKernelMass n ((n : ℝ) + 1) *
          maxSpace (maxTime F) z) := by
      exact mul_le_mul_right
        (normalized_spacePower_le_maximal ha
          (by positivity : (0 : ℝ) < (n : ℝ) + 1) houter (spatial z)) _
    _ = _ := by
      ac_rfl

/-- The remaining polynomial estimate is purely a positive product-kernel
estimate; it no longer involves an arbitrary kernel. -/
private theorem polynomial_rectMajorant_dominate (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ℝ), 0 ≤ c →
      ∀ (j k : ℤ) (g : Spacetime n → ℂ), Measurable g → ∀ z,
        (∫⁻ y, ENNReal.ofReal
          (c * rectMajorant n j k
            (powerProfile ((n : ℝ) + 1)) (powerProfile 2) (z - y)) * ‖g y‖ₑ) ≤
          ENNReal.ofReal (C * c) * maxSpace (maxTime fun y => ‖g y‖ₑ) z := by
  let M : ℝ≥0∞ :=
    polynomialKernelMass n ((n : ℝ) + 1) * linePolynomialMass 2
  have hM : M ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ne_of_lt (polynomialKernelMass_lt_top (by linarith :
        (n : ℝ) < (n : ℝ) + 1)))
      linePolynomialMass_two_ne_top
  have hC : 0 ≤ M.toReal := ENNReal.toReal_nonneg
  refine ⟨M.toReal, hC, ?_⟩
  intro c hc j k g hg z
  let a : ℝ := (2 : ℝ) ^ (j + k)
  let b : ℝ := (2 : ℝ) ^ k
  have ha : 0 < a := zpow_pos (by norm_num) _
  have hb : 0 < b := zpow_pos (by norm_num) _
  have heq (w : Spacetime n) :
      ENNReal.ofReal
        (c * rectMajorant n j k
          (powerProfile ((n : ℝ) + 1)) (powerProfile 2) w) =
        ENNReal.ofReal c *
          (normalizedSpacePower n a ((n : ℝ) + 1) (spatial w) *
            normalizedTimePower b 2 (temporal w)) := by
    change ENNReal.ofReal
      (c * (a ^ n * b * (1 + a * ‖spatial w‖) ^ (-((n : ℝ) + 1)) *
        (1 + b * |temporal w|) ^ (-(2 : ℝ)))) =
      ENNReal.ofReal c *
        ((ENNReal.ofReal (a ^ n) *
          ENNReal.ofReal ((a * ‖spatial w‖ + 1) ^ (-((n : ℝ) + 1)))) *
          (ENNReal.ofReal b *
            ENNReal.ofReal ((b * |temporal w| + 1) ^ (-(2 : ℝ)))))
    have hab : 0 ≤ a ^ n * b := by positivity
    have hap :
        0 ≤ a ^ n * b * (1 + a * ‖spatial w‖) ^ (-((n : ℝ) + 1)) := by
      positivity
    rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_mul hap,
      ENNReal.ofReal_mul hab, ENNReal.ofReal_mul (pow_nonneg ha.le n)]
    rw [add_comm 1 (a * ‖spatial w‖), add_comm 1 (b * |temporal w|)]
    ac_rfl
  calc
    _ = ENNReal.ofReal c *
        (∫⁻ y, ‖g y‖ₑ *
          (normalizedSpacePower n a ((n : ℝ) + 1) (spatial (z - y)) *
            normalizedTimePower b 2 (temporal (z - y)))) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro y
      rw [heq]
      ac_rfl
    _ ≤ ENNReal.ofReal c *
        (M * maxSpace (maxTime fun y => ‖g y‖ₑ) z) :=
      mul_le_mul_right
        (normalized_product_polynomial_kernel_le_mixed n ha hb hg.enorm z) _
    _ = _ := by
      rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal hM]
      ac_rfl

/-- A kernel with polynomial decay, dilated to any rectangle, is dominated by the two maximal
functions. -/
theorem rectKernel_dominate (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Spacetime n → ℂ) (c : ℝ), 0 ≤ c → Measurable K →
      (∀ z, ‖K z‖ ≤ c * (1 + ‖z‖) ^ (-((n : ℝ) + 3))) → ∀ (j k : ℤ) (g : Spacetime n → ℂ),
      Measurable g → ∀ z, ∫⁻ y, ‖rectKernel K j k (z - y)‖ₑ * ‖g y‖ₑ ≤
        ENNReal.ofReal (C * c) * maxSpace (maxTime fun y => ‖g y‖ₑ) z := by
  obtain ⟨C, hC, hbound⟩ := polynomial_rectMajorant_dominate n
  refine ⟨C, hC, ?_⟩
  intro K c hc _hKm hK j k g hg z
  have hsep : ∀ (x : Space n) (t : ℝ),
      ‖K (joinTime x t)‖ ≤
        c * powerProfile ((n : ℝ) + 1) ‖x‖ * powerProfile 2 |t| := by
    intro x t
    have h := (hK (joinTime x t)).trans
      (mul_le_mul_of_nonneg_left (powerProfile_joinTime n x t) hc)
    simpa only [powerProfile, mul_assoc] using h
  exact (rectKernel_integral_le_majorant
    (A := powerProfile ((n : ℝ) + 1)) (B := powerProfile 2)
    hsep j k g z).trans (hbound c hc j k g hg z)

/-- The ball support implies separate spatial and temporal cutoffs. -/
private theorem sphere_joinTime_bound {n : ℕ}
    {K : Spacetime n → ℂ} {c ρ : ℝ}
    (hK : ∀ z,
      ‖K z‖ ≤ c * (1 + ‖spatial z‖) ^ (-(((n : ℝ) - 1) / 2)))
    (hsupport : ∀ z, ρ < ‖z‖ → K z = 0)
    (x : Space n) (t : ℝ) :
    ‖K (joinTime x t)‖ ≤
      c * truncatedPowerProfile (((n : ℝ) - 1) / 2) ρ ‖x‖ *
        ballProfile ρ |t| := by
  by_cases hx : ‖x‖ ≤ ρ
  · by_cases ht : |t| ≤ ρ
    · simpa [truncatedPowerProfile, ballProfile, powerProfile,
        hx, ht, spatial_joinTime_aux] using hK (joinTime x t)
    · have hz : ρ < ‖joinTime x t‖ :=
        lt_of_lt_of_le (lt_of_not_ge ht) (WaveRep.abs_le_joinTime x t)
      simp [truncatedPowerProfile, ballProfile, ht, hsupport _ hz]
  · have hz : ρ < ‖joinTime x t‖ :=
      lt_of_lt_of_le (lt_of_not_ge hx) (WaveRep.norm_le_joinTime x t)
    simp [truncatedPowerProfile, hx, hsupport _ hz]

private theorem measurable_ballProfile (ρ : ℝ) :
    Measurable (ballProfile ρ) := by
  change Measurable ((Iic ρ).indicator (fun _ : ℝ => (1 : ℝ)))
  exact measurable_const.indicator measurableSet_Iic

private theorem measurable_truncatedPowerProfile (q ρ : ℝ) :
    Measurable (truncatedPowerProfile q ρ) := by
  change Measurable ((Iic ρ).indicator (fun r : ℝ => (1 + r) ^ (-q)))
  exact ((measurable_const.add measurable_id).pow_const (-q)).indicator
    measurableSet_Iic

private theorem truncatedPowerProfile_nonneg {q ρ r : ℝ} (hr : 0 ≤ r) :
    0 ≤ truncatedPowerProfile q ρ r := by
  unfold truncatedPowerProfile powerProfile
  split_ifs <;> positivity

private noncomputable def normalizedTruncatedSpace (n : ℕ) (a ρ : ℝ)
    (x : Space n) : ℝ≥0∞ :=
  ENNReal.ofReal
    (a ^ n * truncatedPowerProfile (((n : ℝ) - 1) / 2) ρ (a * ‖x‖))

private noncomputable def normalizedTimeBall (b ρ t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (b * ballProfile ρ (b * |t|))

private theorem measurable_normalizedTruncatedSpace (n : ℕ) (a ρ : ℝ) :
    Measurable (normalizedTruncatedSpace n a ρ) := by
  unfold normalizedTruncatedSpace
  exact (measurable_const.mul
    ((measurable_truncatedPowerProfile (((n : ℝ) - 1) / 2) ρ).comp
      (measurable_const.mul continuous_norm.measurable))).ennreal_ofReal

private theorem measurable_normalizedTimeBall (b ρ : ℝ) :
    Measurable (normalizedTimeBall b ρ) := by
  unfold normalizedTimeBall
  exact (measurable_const.mul
    ((measurable_ballProfile ρ).comp
      (measurable_const.mul measurable_id.abs))).ennreal_ofReal

private theorem normalizedTruncatedSpace_ne_top (n : ℕ) (a ρ : ℝ)
    (x : Space n) :
    normalizedTruncatedSpace n a ρ x ≠ ⊤ := by
  exact ENNReal.ofReal_ne_top

/-- A closed interval cutoff is bounded by a polynomial profile at its radius. -/
private theorem ballProfile_le_powerProfile {ρ r : ℝ}
    (hρ : 1 ≤ ρ) (hr : 0 ≤ r) :
    ballProfile ρ r ≤ 4 * powerProfile 2 (r / ρ) := by
  have hρpos : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ
  by_cases h : r ≤ ρ
  · have hdiv : r / ρ ≤ 1 := (div_le_one hρpos).2 h
    have hpow :
        (2 : ℝ) ^ (-(2 : ℝ)) ≤
          (1 + r / ρ) ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (by linarith) (by norm_num)
    have hquarter : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
      norm_num [Real.rpow_neg, Real.rpow_two]
    rw [hquarter] at hpow
    have hresult :
        (1 : ℝ) ≤ 4 * (1 + r / ρ) ^ (-(2 : ℝ)) := by
      linarith
    simpa [ballProfile, powerProfile, h] using hresult
  · have hresult : (0 : ℝ) ≤ 4 * powerProfile 2 (r / ρ) := by
      unfold powerProfile
      positivity
    simpa [ballProfile, h] using hresult

/-- The normalized temporal cutoff costs a factor proportional to its radius. -/
private theorem normalized_timeBall_le_timePower {b ρ : ℝ}
    (hb : 0 < b) (hρ : 1 ≤ ρ) (t : ℝ) :
    normalizedTimeBall b ρ t ≤
      ENNReal.ofReal (4 * ρ) * normalizedTimePower (b / ρ) 2 t := by
  have hρpos : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ
  have h := mul_le_mul_of_nonneg_left
    (ballProfile_le_powerProfile hρ (mul_nonneg hb.le (abs_nonneg t))) hb.le
  change ENNReal.ofReal (b * ballProfile ρ (b * |t|)) ≤ _
  calc
    _ ≤ ENNReal.ofReal (b * (4 * powerProfile 2 ((b * |t|) / ρ))) :=
      ENNReal.ofReal_le_ofReal h
    _ = _ := by
      unfold normalizedTimePower powerProfile
      rw [← ENNReal.ofReal_mul (div_nonneg hb.le hρpos.le),
        ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * ρ)]
      congr 1
      have harg : (b * |t|) / ρ = (b / ρ) * |t| := by
        ring
      rw [harg, add_comm 1 ((b / ρ) * |t|)]
      have hcoeff : (4 * ρ) * (b / ρ) = 4 * b := by
        field_simp [hρpos.ne']
      calc
        b * (4 * ((b / ρ) * |t| + 1) ^ (-(2 : ℝ))) =
            (4 * b) * ((b / ρ) * |t| + 1) ^ (-(2 : ℝ)) := by
          ring
        _ = (4 * ρ) *
            ((b / ρ) * ((b / ρ) * |t| + 1) ^ (-(2 : ℝ))) := by
          rw [← mul_assoc, hcoeff]

private theorem normalized_timeBall_le_maximal {b ρ : ℝ}
    (hb : 0 < b) (hρ : 1 ≤ ρ) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) (x : ℝ) :
    (∫⁻ y : ℝ, f y * normalizedTimeBall b ρ (x - y)) ≤
      (ENNReal.ofReal (4 * ρ) * linePolynomialMass 2) *
        ballMaximal volume f x := by
  have hρpos : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ
  calc
    _ ≤ ∫⁻ y : ℝ, f y *
        (ENNReal.ofReal (4 * ρ) *
          normalizedTimePower (b / ρ) 2 (x - y)) := by
      apply lintegral_mono
      intro y
      exact mul_le_mul' le_rfl (normalized_timeBall_le_timePower hb hρ (x - y))
    _ = ENNReal.ofReal (4 * ρ) *
        (∫⁻ y : ℝ, f y * normalizedTimePower (b / ρ) 2 (x - y)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro y
      ac_rfl
    _ ≤ ENNReal.ofReal (4 * ρ) *
        (linePolynomialMass 2 * ballMaximal volume f x) := by
      exact mul_le_mul' le_rfl
        (normalized_timePower_le_maximal (div_pos hb hρpos)
          (by norm_num : (0 : ℝ) < 2) hf x)
    _ = _ := by
      ac_rfl

private theorem truncatedPowerProfile_mono_radius {q ρ R r : ℝ}
    (hr : 0 ≤ r) (hρR : ρ ≤ R) :
    truncatedPowerProfile q ρ r ≤ truncatedPowerProfile q R r := by
  by_cases hρ : r ≤ ρ
  · simp [truncatedPowerProfile, hρ, hρ.trans hρR]
  · by_cases hR : r ≤ R
    · have hp : 0 ≤ powerProfile q r := by
        unfold powerProfile
        positivity
      simpa [truncatedPowerProfile, hρ, hR] using hp
    · simp [truncatedPowerProfile, hρ, hR]

private theorem normalizedTruncatedSpace_mono_radius (n : ℕ)
    {a ρ R : ℝ} (ha : 0 < a) (hρR : ρ ≤ R) (x : Space n) :
    normalizedTruncatedSpace n a ρ x ≤ normalizedTruncatedSpace n a R x := by
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_left
    (truncatedPowerProfile_mono_radius
      (mul_nonneg ha.le (norm_nonneg x)) hρR)
    (pow_nonneg ha.le n)

/-- A polynomial profile has a uniform positive lower bound on the unit interval. -/
private theorem powerProfile_unit_interval_lower (m : ℕ) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    1 ≤ (2 : ℝ) ^ m * powerProfile (m : ℝ) r := by
  have hpow :
      (2 : ℝ) ^ (-(m : ℝ)) ≤ (1 + r) ^ (-(m : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity)
      (by linarith) (neg_nonpos.mpr (Nat.cast_nonneg m))
  calc
    (1 : ℝ) = (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
      simp
    _ ≤ (2 : ℝ) ^ m * powerProfile (m : ℝ) r :=
      mul_le_mul_of_nonneg_left hpow (by positivity)

/-- The innermost spatial ball is controlled by one integrable polynomial profile. -/
private theorem truncatedPowerProfile_one_le (n : ℕ) (hn : 1 ≤ n)
    {r : ℝ} (hr : 0 ≤ r) :
    truncatedPowerProfile (((n : ℝ) - 1) / 2) 1 r ≤
      (2 : ℝ) ^ (n + 1) * powerProfile ((n : ℝ) + 1) r := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hq : 0 ≤ ((n : ℝ) - 1) / 2 := by linarith
  by_cases h : r ≤ 1
  · have hdecay :
        powerProfile (((n : ℝ) - 1) / 2) r ≤ 1 := by
      have hp := Real.rpow_le_rpow_of_nonpos
        (show (0 : ℝ) < 1 by norm_num)
        (show (1 : ℝ) ≤ 1 + r by linarith)
        (neg_nonpos.mpr hq)
      simpa only [powerProfile, Real.one_rpow] using hp
    have hshape :
        1 ≤ (2 : ℝ) ^ (n + 1) * powerProfile ((n : ℝ) + 1) r := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (powerProfile_unit_interval_lower (n + 1) hr h)
    simpa [truncatedPowerProfile, h] using hdecay.trans hshape
  · have hp :
        0 ≤ (2 : ℝ) ^ (n + 1) * powerProfile ((n : ℝ) + 1) r := by
      unfold powerProfile
      positivity
    simpa [truncatedPowerProfile, h] using hp

/-- Adding one dyadic annulus costs one polynomial kernel at the outer scale. -/
private theorem truncatedPowerProfile_double_le (n : ℕ) (hn : 1 ≤ n)
    {R r : ℝ} (hR : 1 ≤ R) (hr : 0 ≤ r) :
    truncatedPowerProfile (((n : ℝ) - 1) / 2) (2 * R) r ≤
      truncatedPowerProfile (((n : ℝ) - 1) / 2) R r +
        (R ^ (-(((n : ℝ) - 1) / 2)) * (2 : ℝ) ^ (n + 1)) *
          powerProfile ((n : ℝ) + 1) (r / (2 * R)) := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hq : 0 ≤ ((n : ℝ) - 1) / 2 := by linarith
  have htail :
      0 ≤ (R ^ (-(((n : ℝ) - 1) / 2)) * (2 : ℝ) ^ (n + 1)) *
        powerProfile ((n : ℝ) + 1) (r / (2 * R)) := by
    unfold powerProfile
    positivity
  by_cases hsmall : r ≤ R
  · have hlarge : r ≤ 2 * R := by linarith
    have h :
        powerProfile (((n : ℝ) - 1) / 2) r ≤
          powerProfile (((n : ℝ) - 1) / 2) r +
            (R ^ (-(((n : ℝ) - 1) / 2)) * (2 : ℝ) ^ (n + 1)) *
              powerProfile ((n : ℝ) + 1) (r / (2 * R)) :=
      le_add_of_nonneg_right htail
    simpa [truncatedPowerProfile, hsmall, hlarge] using h
  · by_cases hlarge : r ≤ 2 * R
    · have hratio0 : 0 ≤ r / (2 * R) := div_nonneg hr (by positivity)
      have hratio1 : r / (2 * R) ≤ 1 :=
        (div_le_one (by positivity : 0 < 2 * R)).2 hlarge
      have hshape :
          1 ≤ (2 : ℝ) ^ (n + 1) *
            powerProfile ((n : ℝ) + 1) (r / (2 * R)) := by
        simpa only [Nat.cast_add, Nat.cast_one] using
          (powerProfile_unit_interval_lower (n + 1) hratio0 hratio1)
      have hdecay :
          powerProfile (((n : ℝ) - 1) / 2) r ≤
            R ^ (-(((n : ℝ) - 1) / 2)) := by
        unfold powerProfile
        exact Real.rpow_le_rpow_of_nonpos hRpos
          (by linarith [lt_of_not_ge hsmall]) (neg_nonpos.mpr hq)
      have h :
          powerProfile (((n : ℝ) - 1) / 2) r ≤
            (R ^ (-(((n : ℝ) - 1) / 2)) * (2 : ℝ) ^ (n + 1)) *
              powerProfile ((n : ℝ) + 1) (r / (2 * R)) := by
        calc
          _ ≤ R ^ (-(((n : ℝ) - 1) / 2)) := hdecay
          _ ≤ R ^ (-(((n : ℝ) - 1) / 2)) *
              ((2 : ℝ) ^ (n + 1) *
                powerProfile ((n : ℝ) + 1) (r / (2 * R))) :=
            le_mul_of_one_le_right (Real.rpow_nonneg hRpos.le _) hshape
          _ = _ := by ring
      simpa [truncatedPowerProfile, hsmall, hlarge] using h
    · simpa [truncatedPowerProfile, hsmall, hlarge] using htail

/-- In dimension zero the spatial profile is identically one. -/
private theorem normalizedTruncatedSpace_zero_eq {a ρ : ℝ}
    (hρ : 1 ≤ ρ) (x : Space 0) :
    normalizedTruncatedSpace 0 a ρ x = normalizedSpacePower 0 a 1 x := by
  have hx : x = 0 := by
    ext i
    exact Fin.elim0 i
  have hρ0 : (0 : ℝ) ≤ ρ := le_trans zero_le_one hρ
  simp [normalizedTruncatedSpace, normalizedSpacePower, truncatedPowerProfile,
    powerProfile, hx, hρ0]

/-- The scalar unit-radius comparison after spatial normalization. -/
private theorem normalizedTruncatedSpace_one_le (n : ℕ) (hn : 1 ≤ n)
    {a : ℝ} (ha : 0 < a) (x : Space n) :
    normalizedTruncatedSpace n a 1 x ≤
      ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) *
        normalizedSpacePower n a ((n : ℝ) + 1) x := by
  have h := mul_le_mul_of_nonneg_left
    (truncatedPowerProfile_one_le n hn (mul_nonneg ha.le (norm_nonneg x)))
    (pow_nonneg ha.le n)
  calc
    _ ≤ ENNReal.ofReal
        (a ^ n * ((2 : ℝ) ^ (n + 1) *
          powerProfile ((n : ℝ) + 1) (a * ‖x‖))) :=
      ENNReal.ofReal_le_ofReal h
    _ = _ := by
      unfold normalizedSpacePower powerProfile
      rw [← ENNReal.ofReal_mul (pow_nonneg ha.le n),
        ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1))]
      congr 1
      rw [add_comm 1 (a * ‖x‖)]
      ring

/-- Cancellation of the normalization at the outer annular scale. -/
private theorem annular_normalization_coeff (n : ℕ) {a R : ℝ} (hR : 0 < R) :
    a ^ n * (R ^ (-(((n : ℝ) - 1) / 2)) * (2 : ℝ) ^ (n + 1)) =
      ((2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n *
        R ^ (((n : ℝ) + 1) / 2)) * (a / (2 * R)) ^ n := by
  have hscale :
      ((2 : ℝ) ^ n * R ^ n) * (a / (2 * R)) ^ n = a ^ n := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    field_simp [hR.ne']
  rw [show (((n : ℝ) + 1) / 2) =
      (n : ℝ) + (-(((n : ℝ) - 1) / 2)) by ring,
    Real.rpow_add hR, Real.rpow_natCast]
  calc
    _ = ((2 : ℝ) ^ (n + 1) * R ^ (-(((n : ℝ) - 1) / 2))) * a ^ n := by
      ring
    _ = ((2 : ℝ) ^ (n + 1) * R ^ (-(((n : ℝ) - 1) / 2))) *
        (((2 : ℝ) ^ n * R ^ n) * (a / (2 * R)) ^ n) := by
      rw [hscale]
    _ = _ := by ring

/-- One dyadic enlargement, expressed using normalized nonnegative kernels. -/
private theorem normalizedTruncatedSpace_double_le (n : ℕ) (hn : 1 ≤ n)
    {a R : ℝ} (ha : 0 < a) (hR : 1 ≤ R) (x : Space n) :
    normalizedTruncatedSpace n a (2 * R) x ≤
      normalizedTruncatedSpace n a R x +
        ENNReal.ofReal
          ((2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * R ^ (((n : ℝ) + 1) / 2)) *
          normalizedSpacePower n (a / (2 * R)) ((n : ℝ) + 1) x := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hscale : 0 < a / (2 * R) := div_pos ha (by positivity)
  have h := mul_le_mul_of_nonneg_left
    (truncatedPowerProfile_double_le n hn hR
      (mul_nonneg ha.le (norm_nonneg x)))
    (pow_nonneg ha.le n)
  have hold :
      0 ≤ a ^ n *
        truncatedPowerProfile (((n : ℝ) - 1) / 2) R (a * ‖x‖) :=
    mul_nonneg (pow_nonneg ha.le n)
      (truncatedPowerProfile_nonneg (mul_nonneg ha.le (norm_nonneg x)))
  have htail_nonneg :
      0 ≤ a ^ n *
        ((R ^ (-(((n : ℝ) - 1) / 2)) * (2 : ℝ) ^ (n + 1)) *
          powerProfile ((n : ℝ) + 1) ((a * ‖x‖) / (2 * R))) := by
    unfold powerProfile
    positivity
  have htail :
      ENNReal.ofReal
        (a ^ n *
          ((R ^ (-(((n : ℝ) - 1) / 2)) * (2 : ℝ) ^ (n + 1)) *
            powerProfile ((n : ℝ) + 1) ((a * ‖x‖) / (2 * R)))) =
        ENNReal.ofReal
          ((2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * R ^ (((n : ℝ) + 1) / 2)) *
          normalizedSpacePower n (a / (2 * R)) ((n : ℝ) + 1) x := by
    unfold normalizedSpacePower powerProfile
    rw [← ENNReal.ofReal_mul (pow_nonneg hscale.le n),
      ← ENNReal.ofReal_mul
        (by positivity :
          (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n *
            R ^ (((n : ℝ) + 1) / 2))]
    have harg : (a * ‖x‖) / (2 * R) = (a / (2 * R)) * ‖x‖ := by ring
    rw [harg, add_comm 1 ((a / (2 * R)) * ‖x‖)]
    congr 1
    calc
      _ = (a ^ n *
          (R ^ (-(((n : ℝ) - 1) / 2)) * (2 : ℝ) ^ (n + 1))) *
            (((a / (2 * R)) * ‖x‖ + 1) ^ (-((n : ℝ) + 1))) := by
        ring
      _ = _ := by
        rw [annular_normalization_coeff n hRpos]
        ring
  calc
    _ ≤ ENNReal.ofReal
        (a ^ n *
          (truncatedPowerProfile (((n : ℝ) - 1) / 2) R (a * ‖x‖) +
            (R ^ (-(((n : ℝ) - 1) / 2)) * (2 : ℝ) ^ (n + 1)) *
              powerProfile ((n : ℝ) + 1) ((a * ‖x‖) / (2 * R)))) :=
      ENNReal.ofReal_le_ofReal h
    _ = ENNReal.ofReal
          (a ^ n * truncatedPowerProfile (((n : ℝ) - 1) / 2) R (a * ‖x‖)) +
        ENNReal.ofReal
          (a ^ n *
            ((R ^ (-(((n : ℝ) - 1) / 2)) * (2 : ℝ) ^ (n + 1)) *
              powerProfile ((n : ℝ) + 1) ((a * ‖x‖) / (2 * R)))) := by
      rw [mul_add, ENNReal.ofReal_add hold htail_nonneg]
    _ = _ := by
      change normalizedTruncatedSpace n a R x + _ = _
      rw [htail]

/-- A finite nonnegative scalar can be taken outside the polynomial estimate. -/
private theorem scaled_spacePower_le_maximal {n : ℕ} {a q : ℝ}
    (ha : 0 < a) (hq : 0 < q) {f : Space n → ℝ≥0∞}
    (hf : Measurable f) (d : ℝ) (x : Space n) :
    (∫⁻ y, f y * (ENNReal.ofReal d * normalizedSpacePower n a q (x - y))) ≤
      ENNReal.ofReal d * (polynomialKernelMass n q * ballMaximal volume f x) := by
  calc
    _ = ENNReal.ofReal d *
        (∫⁻ y, f y * normalizedSpacePower n a q (x - y)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro y
      ac_rfl
    _ ≤ _ := mul_le_mul' le_rfl (normalized_spacePower_le_maximal ha hq hf x)

/-- Only positive spatial dimensions and dyadic support radii remain.
The scalar base estimate and the one-annulus estimate are given above. -/
private theorem dyadic_normalized_truncatedSpace_le_maximal (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (a : ℝ), 0 < a →
      ∀ (f : Space n → ℝ≥0∞), Measurable f → ∀ x,
        (∫⁻ y, f y * normalizedTruncatedSpace n a ((2 : ℝ) ^ N) (x - y)) ≤
          ENNReal.ofReal (C * ((2 : ℝ) ^ N) ^ (((n : ℝ) + 1) / 2)) *
            ballMaximal volume f x := by
  let A : ℝ := (2 : ℝ) ^ (n + 1)
  let B : ℝ := A * (2 : ℝ) ^ n
  let P : ℝ := (polynomialKernelMass n ((n : ℝ) + 1)).toReal
  let s : ℝ := ((n : ℝ) + 1) / 2
  let C : ℝ := (A + B) * P
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hP : 0 ≤ P := ENNReal.toReal_nonneg
  have hC : 0 ≤ C := mul_nonneg (add_nonneg hA hB) hP
  have hmass : polynomialKernelMass n ((n : ℝ) + 1) ≠ ⊤ :=
    ne_of_lt (polynomialKernelMass_lt_top (by linarith))
  have hPeq : ENNReal.ofReal P = polynomialKernelMass n ((n : ℝ) + 1) :=
    ENNReal.ofReal_toReal hmass
  have hAP : A * P ≤ C := by
    dsimp only [C]
    nlinarith [mul_nonneg hB hP]
  have hBP : B * P ≤ C := by
    dsimp only [C]
    nlinarith [mul_nonneg hA hP]
  have hs : 1 ≤ s := by
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [s]
    linarith
  have htwo : (2 : ℝ) ≤ (2 : ℝ) ^ s := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs
  have hpow (N : ℕ) : (1 : ℝ) ≤ (2 : ℝ) ^ N := by
    induction N with
    | zero => norm_num
    | succ N ih =>
        rw [pow_succ]
        nlinarith
  refine ⟨C, hC, ?_⟩
  intro N
  induction N with
  | zero =>
      intro a ha f hf x
      simp only [pow_zero, Real.one_rpow, mul_one]
      calc
        _ ≤ ∫⁻ y, f y *
            (ENNReal.ofReal A *
              normalizedSpacePower n a ((n : ℝ) + 1) (x - y)) := by
          apply lintegral_mono
          intro y
          exact mul_le_mul' le_rfl
            (normalizedTruncatedSpace_one_le n hn ha (x - y))
        _ ≤ ENNReal.ofReal A *
            (polynomialKernelMass n ((n : ℝ) + 1) * ballMaximal volume f x) :=
          scaled_spacePower_le_maximal ha (by positivity) hf A x
        _ = ENNReal.ofReal (A * P) * ballMaximal volume f x := by
          rw [← hPeq, ENNReal.ofReal_mul hA]
          ac_rfl
        _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal hAP) le_rfl
  | succ N ih =>
      intro a ha f hf x
      let R : ℝ := (2 : ℝ) ^ N
      have hR : 1 ≤ R := hpow N
      have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
      have hRs : 0 ≤ R ^ s := Real.rpow_nonneg hRpos.le _
      have hBR : 0 ≤ B * R ^ s := mul_nonneg hB hRs
      have hCR : 0 ≤ C * R ^ s := mul_nonneg hC hRs
      have hnext : (2 : ℝ) ^ (N + 1) = 2 * R := by
        dsimp only [R]
        rw [pow_succ]
        ring
      have hmeas :
          Measurable fun y : Space n =>
            f y * normalizedTruncatedSpace n a R (x - y) :=
        hf.mul ((measurable_normalizedTruncatedSpace n a R).comp
          (measurable_const.sub measurable_id))
      have hcoeff : (C + B * P) * R ^ s ≤ C * (2 * R) ^ s := by
        have hcc : C + B * P ≤ C * (2 : ℝ) ^ s := by
          calc
            _ ≤ C * 2 := by linarith [hBP]
            _ ≤ _ := mul_le_mul_of_nonneg_left htwo hC
        calc
          _ ≤ (C * (2 : ℝ) ^ s) * R ^ s :=
            mul_le_mul_of_nonneg_right hcc hRs
          _ = _ := by
            rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hRpos.le]
            ring
      rw [hnext]
      calc
        _ ≤ ∫⁻ y, f y * normalizedTruncatedSpace n a R (x - y) +
            f y * (ENNReal.ofReal (B * R ^ s) *
              normalizedSpacePower n (a / (2 * R)) ((n : ℝ) + 1) (x - y)) := by
          apply lintegral_mono
          intro y
          calc
            _ ≤ f y *
                (normalizedTruncatedSpace n a R (x - y) +
                  ENNReal.ofReal (B * R ^ s) *
                    normalizedSpacePower n (a / (2 * R)) ((n : ℝ) + 1)
                      (x - y)) :=
              mul_le_mul' le_rfl (normalizedTruncatedSpace_double_le n hn ha hR (x - y))
            _ = _ := mul_add _ _ _
        _ = (∫⁻ y, f y * normalizedTruncatedSpace n a R (x - y)) +
            (∫⁻ y, f y * (ENNReal.ofReal (B * R ^ s) *
              normalizedSpacePower n (a / (2 * R)) ((n : ℝ) + 1) (x - y))) :=
          lintegral_add_left hmeas _
        _ ≤ ENNReal.ofReal (C * R ^ s) * ballMaximal volume f x +
            ENNReal.ofReal (B * R ^ s) *
              (polynomialKernelMass n ((n : ℝ) + 1) * ballMaximal volume f x) :=
          add_le_add (ih a ha f hf x)
            (scaled_spacePower_le_maximal (div_pos ha (by positivity))
              (by positivity) hf (B * R ^ s) x)
        _ = ENNReal.ofReal ((C + B * P) * R ^ s) * ballMaximal volume f x := by
          rw [← hPeq, ← mul_assoc, ← ENNReal.ofReal_mul hBR,
            ← add_mul, ← ENNReal.ofReal_add hCR (mul_nonneg hBR hP)]
          rw [show C * R ^ s + (B * R ^ s) * P =
            (C + B * P) * R ^ s by ring]
        _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal hcoeff) le_rfl

/-- The purely spatial truncated radial estimate. This is the remaining
analytic step: the spatial mass has order `ρ^((n+1)/2)`. -/
private theorem normalized_truncatedSpace_le_maximal (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ a : ℝ), 1 ≤ ρ → 0 < a →
      ∀ (f : Space n → ℝ≥0∞), Measurable f → ∀ x,
        (∫⁻ y, f y * normalizedTruncatedSpace n a ρ (x - y)) ≤
          ENNReal.ofReal (C * ρ ^ (((n : ℝ) + 1) / 2)) *
            ballMaximal volume f x := by
  by_cases hn : n = 0
  · subst n
    let C : ℝ := (polynomialKernelMass 0 1).toReal
    have hmass : polynomialKernelMass 0 1 ≠ ⊤ :=
      ne_of_lt (polynomialKernelMass_lt_top (by norm_num))
    have hC : 0 ≤ C := ENNReal.toReal_nonneg
    have hCeq : ENNReal.ofReal C = polynomialKernelMass 0 1 :=
      ENNReal.ofReal_toReal hmass
    refine ⟨C, hC, ?_⟩
    intro ρ a hρ ha f hf x
    have hρpow : (1 : ℝ) ≤ ρ ^ ((((0 : ℕ) : ℝ) + 1) / 2) := by
      simpa only [Nat.cast_zero, Real.one_rpow] using
        (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hρ
          (by norm_num : (0 : ℝ) ≤ ((0 : ℝ) + 1) / 2))
    calc
      _ = ∫⁻ y, f y * normalizedSpacePower 0 a 1 (x - y) := by
        apply lintegral_congr
        intro y
        rw [normalizedTruncatedSpace_zero_eq hρ]
      _ ≤ polynomialKernelMass 0 1 * ballMaximal volume f x :=
        normalized_spacePower_le_maximal ha (by norm_num) hf x
      _ ≤ _ := by
        apply mul_le_mul' _ le_rfl
        rw [← hCeq]
        exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hC hρpow)
  · have hn' : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    obtain ⟨D, hD, hdyadic⟩ := dyadic_normalized_truncatedSpace_le_maximal n hn'
    let s : ℝ := ((n : ℝ) + 1) / 2
    have hs : 0 ≤ s := by
      dsimp only [s]
      positivity
    refine ⟨D * (2 : ℝ) ^ s, mul_nonneg hD (by positivity), ?_⟩
    intro ρ a hρ ha f hf x
    obtain ⟨N, hNlo, hNhi⟩ :=
      exists_nat_pow_near hρ (show (1 : ℝ) < 2 by norm_num)
    have hρupper : ρ ≤ (2 : ℝ) ^ (N + 1) := hNhi.le
    have hradius : (2 : ℝ) ^ (N + 1) ≤ 2 * ρ := by
      rw [pow_succ]
      nlinarith
    have hspow : ((2 : ℝ) ^ (N + 1)) ^ s ≤ (2 * ρ) ^ s :=
      Real.rpow_le_rpow (by positivity) hradius hs
    have hcoeff :
        D * ((2 : ℝ) ^ (N + 1)) ^ s ≤
          (D * (2 : ℝ) ^ s) * ρ ^ s := by
      calc
        _ ≤ D * (2 * ρ) ^ s := mul_le_mul_of_nonneg_left hspow hD
        _ = _ := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2)
            (by linarith : (0 : ℝ) ≤ ρ)]
          ring
    calc
      _ ≤ ∫⁻ y, f y *
          normalizedTruncatedSpace n a ((2 : ℝ) ^ (N + 1)) (x - y) := by
        apply lintegral_mono
        intro y
        exact mul_le_mul' le_rfl
          (normalizedTruncatedSpace_mono_radius n ha hρupper (x - y))
      _ ≤ ENNReal.ofReal
          (D * ((2 : ℝ) ^ (N + 1)) ^ (((n : ℝ) + 1) / 2)) *
            ballMaximal volume f x :=
        hdyadic (N + 1) a ha f hf x
      _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal hcoeff) le_rfl

/-- The remaining sphere estimate concerns an explicit truncated product
majorant. Its spatial mass has order `ρ^((n+1)/2)` and its temporal mass
has order `ρ`. -/
private theorem sphere_rectMajorant_dominate (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c ρ : ℝ), 0 ≤ c → 1 ≤ ρ →
      ∀ (j k : ℤ) (g : Spacetime n → ℂ), Measurable g → ∀ z,
        (∫⁻ y, ENNReal.ofReal
          (c * rectMajorant n j k
            (truncatedPowerProfile (((n : ℝ) - 1) / 2) ρ)
            (ballProfile ρ) (z - y)) * ‖g y‖ₑ) ≤
          ENNReal.ofReal (C * c * ρ ^ (((n : ℝ) + 3) / 2)) *
            maxSpace (maxTime fun y => ‖g y‖ₑ) z := by
  obtain ⟨Cs, hCs, hspace⟩ := normalized_truncatedSpace_le_maximal n
  let L : ℝ := (linePolynomialMass 2).toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hLeq : ENNReal.ofReal L = linePolynomialMass 2 :=
    ENNReal.ofReal_toReal linePolynomialMass_two_ne_top
  refine ⟨4 * Cs * L, by positivity, ?_⟩
  intro c ρ hc hρ j k g hg z
  have hρpos : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ
  let a : ℝ := (2 : ℝ) ^ (j + k)
  let b : ℝ := (2 : ℝ) ^ k
  have ha : 0 < a := zpow_pos (by norm_num) _
  have hb : 0 < b := zpow_pos (by norm_num) _
  let S : ℝ≥0∞ := ENNReal.ofReal (Cs * ρ ^ (((n : ℝ) + 1) / 2))
  let T : ℝ≥0∞ := ENNReal.ofReal (4 * ρ) * linePolynomialMass 2
  have hT : T ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top linePolynomialMass_two_ne_top
  have hslice (x : Space n) :
      Measurable fun t : ℝ => ‖g (joinTime x t)‖ₑ :=
    hg.enorm.comp
      (WaveRep.continuous_joinTime.comp
        (continuous_const.prodMk continuous_id)).measurable
  have houter :
      Measurable fun x : Space n =>
        maxTime (fun y => ‖g y‖ₑ) (joinTime x (temporal z)) :=
    (measurable_maxTime hg.enorm).comp
      (WaveRep.continuous_joinTime.comp
        (continuous_id.prodMk continuous_const)).measurable
  have hproduct :
      (∫⁻ y, ‖g y‖ₑ *
        (normalizedTruncatedSpace n a ρ (spatial (z - y)) *
          normalizedTimeBall b ρ (temporal (z - y)))) ≤
        (S * T) * maxSpace (maxTime fun y => ‖g y‖ₑ) z := by
    rw [lintegral_product_coords hg.enorm
      (measurable_normalizedTruncatedSpace n a ρ)
      (normalizedTruncatedSpace_ne_top n a ρ)
      (measurable_normalizedTimeBall b ρ) z]
    calc
      _ ≤ ∫⁻ x : Space n, normalizedTruncatedSpace n a ρ (spatial z - x) *
          (T * maxTime (fun y => ‖g y‖ₑ) (joinTime x (temporal z))) := by
        apply lintegral_mono
        intro x
        have ht :
            (∫⁻ t : ℝ, ‖g (joinTime x t)‖ₑ *
              normalizedTimeBall b ρ (temporal z - t)) ≤
                T * maxTime (fun y => ‖g y‖ₑ)
                  (joinTime x (temporal z)) := by
          simpa only [T, maxTime, spatial_joinTime_aux,
            WaveRep.temporal_joinTime] using
              (normalized_timeBall_le_maximal hb hρ (hslice x) (temporal z))
        exact mul_le_mul' le_rfl ht
      _ = T *
          (∫⁻ x : Space n,
            maxTime (fun y => ‖g y‖ₑ) (joinTime x (temporal z)) *
              normalizedTruncatedSpace n a ρ (spatial z - x)) := by
        rw [← lintegral_const_mul' _ _ hT]
        apply lintegral_congr
        intro x
        ac_rfl
      _ ≤ T * (S * maxSpace (maxTime fun y => ‖g y‖ₑ) z) := by
        have hs :
            (∫⁻ x : Space n,
              maxTime (fun y => ‖g y‖ₑ) (joinTime x (temporal z)) *
                normalizedTruncatedSpace n a ρ (spatial z - x)) ≤
              S * maxSpace (maxTime fun y => ‖g y‖ₑ) z := by
          simpa only [S, maxSpace] using
            (hspace ρ a hρ ha
              (fun x : Space n =>
                maxTime (fun y => ‖g y‖ₑ) (joinTime x (temporal z)))
              houter (spatial z))
        exact mul_le_mul' le_rfl hs
      _ = _ := by
        ac_rfl
  have heq (w : Spacetime n) :
      ENNReal.ofReal
        (c * rectMajorant n j k
          (truncatedPowerProfile (((n : ℝ) - 1) / 2) ρ)
          (ballProfile ρ) w) =
        ENNReal.ofReal c *
          (normalizedTruncatedSpace n a ρ (spatial w) *
            normalizedTimeBall b ρ (temporal w)) := by
    change ENNReal.ofReal
      (c * (a ^ n * b *
        truncatedPowerProfile (((n : ℝ) - 1) / 2) ρ (a * ‖spatial w‖) *
        ballProfile ρ (b * |temporal w|))) =
      ENNReal.ofReal c *
        (ENNReal.ofReal
          (a ^ n *
            truncatedPowerProfile (((n : ℝ) - 1) / 2) ρ (a * ‖spatial w‖)) *
          ENNReal.ofReal (b * ballProfile ρ (b * |temporal w|)))
    have hA :
        0 ≤ a ^ n *
          truncatedPowerProfile (((n : ℝ) - 1) / 2) ρ (a * ‖spatial w‖) :=
      mul_nonneg (pow_nonneg ha.le n)
        (truncatedPowerProfile_nonneg (mul_nonneg ha.le (norm_nonneg _)))
    rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul hc]
    congr 1
    ring
  have hrpow :
      ρ ^ (((n : ℝ) + 3) / 2) =
        ρ ^ (((n : ℝ) + 1) / 2) * ρ := by
    rw [show (((n : ℝ) + 3) / 2) = (((n : ℝ) + 1) / 2) + 1 by ring,
      Real.rpow_add hρpos, Real.rpow_one]
  have hcoeff :
      ENNReal.ofReal c * (S * T) =
        ENNReal.ofReal ((4 * Cs * L) * c * ρ ^ (((n : ℝ) + 3) / 2)) := by
    dsimp only [S, T]
    rw [← hLeq,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * ρ),
      ← ENNReal.ofReal_mul
        (mul_nonneg hCs (Real.rpow_nonneg hρpos.le _)),
      ← ENNReal.ofReal_mul hc]
    congr 1
    rw [hrpow]
    ring
  calc
    _ = ENNReal.ofReal c *
        (∫⁻ y, ‖g y‖ₑ *
          (normalizedTruncatedSpace n a ρ (spatial (z - y)) *
            normalizedTimeBall b ρ (temporal (z - y)))) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro y
      rw [heq]
      ac_rfl
    _ ≤ ENNReal.ofReal c *
        ((S * T) * maxSpace (maxTime fun y => ‖g y‖ₑ) z) :=
      mul_le_mul' le_rfl hproduct
    _ = _ := by
      rw [← mul_assoc, hcoeff]

/-- A kernel with the decay `|x|^{-(n-1)/2}` of the sphere up to the distance `ρ` costs the power
`ρ^{(n+3)/2}`. -/
theorem rectKernel_dominate_sphere (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Spacetime n → ℂ) (c ρ : ℝ), 0 ≤ c → 1 ≤ ρ → Measurable K →
      (∀ z, ‖K z‖ ≤ c * (1 + ‖spatial z‖) ^ (-(((n : ℝ) - 1) / 2))) → (∀ z, ρ < ‖z‖ → K z = 0) →
      ∀ (j k : ℤ) (g : Spacetime n → ℂ), Measurable g → ∀ z,
        ∫⁻ y, ‖rectKernel K j k (z - y)‖ₑ * ‖g y‖ₑ ≤
          ENNReal.ofReal (C * c * ρ ^ (((n : ℝ) + 3) / 2)) *
            maxSpace (maxTime fun y => ‖g y‖ₑ) z := by
  obtain ⟨C, hC, hbound⟩ := sphere_rectMajorant_dominate n
  refine ⟨C, hC, ?_⟩
  intro K c ρ hc hρ _hKm hK hsupport j k g hg z
  have hsep := sphere_joinTime_bound hK hsupport
  exact (rectKernel_integral_le_majorant
    (A := truncatedPowerProfile (((n : ℝ) - 1) / 2) ρ)
    (B := ballProfile ρ) hsep j k g z).trans
      (hbound c ρ hc hρ j k g hg z)

end ConeMultiplier
