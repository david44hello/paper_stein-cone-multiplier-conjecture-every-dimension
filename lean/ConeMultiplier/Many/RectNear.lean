/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Many.RectDefs
public import ConeMultiplier.Many.Dominate
public import ConeMultiplier.Many.ShellKernel

/-!
# The shells in all rectangles, `p` near `1`
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

/-! ## The kernel, split at the distance `ρ` -/

private theorem joinTime_eta {n : ℕ} (z : Spacetime n) : joinTime (spatial z) (temporal z) = z := by
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [joinTime, spatial, temporal]

private theorem measurable_rectKernel {n : ℕ} {K : Spacetime n → ℂ} (hK : Measurable K) (j k : ℤ) :
    Measurable (rectKernel K j k) := by
  have h1 : Continuous fun z : Spacetime n => (2 : ℝ) ^ (j + k) • spatial z := by
    unfold spatial
    fun_prop
  have h2 : Continuous fun z : Spacetime n => (2 : ℝ) ^ k * temporal z := by
    unfold temporal
    fun_prop
  exact (hK.comp (measurePreserving_joinTime.measurable.comp
    (h1.measurable.prodMk h2.measurable))).const_mul _

/-- The convolution is at most the sum of the two parts of the kernel. -/
private theorem convolve_split {n : ℕ} {K K₁ K₂ : Spacetime n → ℂ} (h : ∀ z, K z = K₁ z + K₂ z)
    (h₁ : Measurable K₁) (j k : ℤ) {g : Spacetime n → ℂ} (hg : Measurable g) (z : Spacetime n) :
    ‖convolveKernel (rectKernel K j k) g z‖ₑ ≤
      (∫⁻ y, ‖rectKernel K₁ j k (z - y)‖ₑ * ‖g y‖ₑ) +
        ∫⁻ y, ‖rectKernel K₂ j k (z - y)‖ₑ * ‖g y‖ₑ := by
  have hm : Measurable fun y => ‖rectKernel K₁ j k (z - y)‖ₑ * ‖g y‖ₑ :=
    ((measurable_rectKernel h₁ j k).comp (measurable_const.sub measurable_id)).enorm.mul hg.enorm
  rw [← lintegral_add_left hm]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y => ?_)
  have h3 : rectKernel K j k (z - y) = rectKernel K₁ j k (z - y) + rectKernel K₂ j k (z - y) := by
    simp only [rectKernel, h, mul_add]
  rw [enorm_smul, h3, ← add_mul, mul_comm]
  exact mul_le_mul_left (enorm_add_le _ _) _

/-! ## The powers of `R` -/

/-- The power of `R` from the ball `‖z‖ ≤ R^{1+δ}`, `δ = 2ε/(n+3)`. -/
private theorem inner_power (n : ℕ) {R ε : ℝ} (hR : 0 < R) :
    R⁻¹ * (R ^ (1 + 2 * ε / ((n : ℝ) + 3))) ^ (((n : ℝ) + 3) / 2) =
      R ^ (((n : ℝ) + 1) / 2 + ε) := by
  have hn : (n : ℝ) + 3 ≠ 0 := by positivity
  rw [← Real.rpow_neg_one, ← Real.rpow_mul hR.le, ← Real.rpow_add hR]
  congr 1
  field_simp
  ring

/-- Outside of the ball the decay of high order pays for the power `R^{n+3}`. -/
private theorem outer_power (n J : ℕ) {R δ u : ℝ} (hR : 1 ≤ R) (hu : R ^ (1 + δ) ≤ u)
    (hJn : (n : ℝ) + 3 ≤ J) (hJ : (n : ℝ) + 3 ≤ δ * ((J : ℝ) - (n + 3))) :
    (R / u) ^ J ≤ u ^ (-((n : ℝ) + 3)) := by
  have hR0 : 0 < R := by linarith
  have hu0 : 0 < u := (Real.rpow_pos_of_pos hR0 _).trans_le hu
  have h1 : (R / u) ^ J = R ^ (J : ℝ) * u ^ (-((J : ℝ) - (n + 3))) * u ^ (-((n : ℝ) + 3)) := by
    rw [mul_assoc, ← Real.rpow_add hu0, ← Real.rpow_natCast, Real.div_rpow hR0.le hu0.le,
      div_eq_mul_inv, ← Real.rpow_neg hu0.le]
    congr 2
    ring
  have h2 : u ^ (-((J : ℝ) - (n + 3))) ≤ (R ^ (1 + δ)) ^ (-((J : ℝ) - (n + 3))) :=
    Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hR0 _) hu (by linarith)
  have h3 : R ^ (J : ℝ) * u ^ (-((J : ℝ) - (n + 3))) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hR0.le _)).trans ?_
    rw [← Real.rpow_mul hR0.le, ← Real.rpow_add hR0]
    refine Real.rpow_le_one_of_one_le_of_nonpos hR ?_
    nlinarith
  rw [h1]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hu0.le _) h3

/-! ## The bound at every point -/

private theorem measurable_shellKernel (n : ℕ) (φ : ℝ → ℝ) (R a : ℝ) :
    Measurable (shellKernel n φ R a) :=
  (continuous_fourierInv_any _).measurable

/-- One shell in one rectangle is dominated by the two maximal functions, with the constant
`R^{(n+1)/2+ε}`. -/
private theorem shell_pointwise {n : ℕ} (hn : 1 ≤ n) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : ∀ y, φ y ≠ 0 → 1 / 2 < y ∧ y < 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 4 ≤ R → ∀ a ∈ Icc (1 : ℝ) 2, ∀ (j k : ℤ) (g : Spacetime n → ℂ),
      Measurable g → ∀ z, ‖convolveKernel (rectKernel (shellKernel n φ R a) j k) g z‖ₑ ≤
        ENNReal.ofReal (C * R ^ (((n : ℝ) + 1) / 2 + ε)) *
          maxSpace (maxTime fun y => ‖g y‖ₑ) z := by
  have hs0 : ∀ y, y ≤ 0 → φ y = 0 := fun y hy => by
    by_contra h
    linarith [(hs y h).1]
  have hc : HasCompactSupport φ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 2)) fun y hy => ⟨(hs y hy).1.le, (hs y hy).2.le⟩
  have hn3 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  set δ : ℝ := 2 * ε / ((n : ℝ) + 3) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨J, hJ⟩ := exists_nat_ge (((n : ℝ) + 3) / δ + ((n : ℝ) + 3))
  have hJn : (n : ℝ) + 3 ≤ J := by
    have : 0 < ((n : ℝ) + 3) / δ := by positivity
    linarith
  have hJ1 : (n : ℝ) + 3 ≤ δ * ((J : ℝ) - (n + 3)) := by
    rw [← div_le_iff₀' hδ0]
    linarith
  obtain ⟨C₁, hC₁, hsize⟩ := shell_kernel_size hn hφ hs
  obtain ⟨C₂, hC₂, hdecay⟩ := shell_kernel_decay n J hφ hc hs0
  obtain ⟨D₁, hD₁, hdom⟩ := rectKernel_dominate n
  obtain ⟨D₂, hD₂, hsph⟩ := rectKernel_dominate_sphere n
  refine ⟨D₂ * C₁ + D₁ * C₂, by positivity, fun R hR a ha j k g hg z => ?_⟩
  have hR0 : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  set ρ : ℝ := R ^ (1 + δ) with hρ
  have hρ1 : 1 ≤ ρ := Real.one_le_rpow hR1 (by linarith)
  set B : Set (Spacetime n) := {z | ‖z‖ ≤ ρ} with hB
  have hBm : MeasurableSet B := measurableSet_le measurable_norm measurable_const
  have hKm := measurable_shellKernel n φ R a
  have hin : ∀ z, ‖B.indicator (shellKernel n φ R a) z‖ ≤
      C₁ * R⁻¹ * (1 + ‖spatial z‖) ^ (-(((n : ℝ) - 1) / 2)) := fun z => by
    refine (norm_indicator_le_norm_self _ _).trans ?_
    have h := hsize R hR a ha (spatial z) (temporal z)
    rwa [joinTime_eta] at h
  have hin0 : ∀ z, ρ < ‖z‖ → B.indicator (shellKernel n φ R a) z = 0 := fun z hz =>
    indicator_of_notMem (show z ∉ B from fun h => absurd hz (not_lt.2 h)) _
  have hout : ∀ z, ‖Bᶜ.indicator (shellKernel n φ R a) z‖ ≤
      C₂ * (1 + ‖z‖) ^ (-((n : ℝ) + 3)) := fun z => by
    by_cases hz : z ∈ Bᶜ
    · rw [indicator_of_mem hz]
      have hz1 : ρ < ‖z‖ := not_le.1 hz
      refine (hdecay R hR1 a ha z).trans (mul_le_mul_of_nonneg_left ?_ hC₂)
      exact outer_power n J hR1 (by linarith) hJn hJ1
    · rw [indicator_of_notMem hz, norm_zero]
      positivity
  have hsum := convolve_split (fun z => (indicator_self_add_compl_apply B (shellKernel n φ R a) z).symm)
    (hKm.indicator hBm) j k hg z
  have h1 := hsph _ _ ρ (by positivity) hρ1 (hKm.indicator hBm) hin hin0 j k g hg z
  have h2 := hdom _ _ hC₂ (hKm.indicator hBm.compl) hout j k g hg z
  refine (hsum.trans (add_le_add h1 h2)).trans ?_
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h3 : D₂ * (C₁ * R⁻¹) * ρ ^ (((n : ℝ) + 3) / 2) = D₂ * C₁ * R ^ (((n : ℝ) + 1) / 2 + ε) := by
    rw [← inner_power n hR0, hρ, hδ]
    ring
  have h4 : 1 ≤ R ^ (((n : ℝ) + 1) / 2 + ε) := Real.one_le_rpow hR1 (by positivity)
  rw [h3, add_mul]
  exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) h4)

/-! ## The square function -/

private theorem rectSquare_le {n : ℕ} {φ : ℝ → ℝ} {R : ℝ} {A : Finset ℝ} {S : Finset (ℤ × ℤ)}
    {g : ℤ × ℤ → Spacetime n → ℂ} {B : ℝ≥0∞} {M : ℤ × ℤ → ℝ≥0∞} {p : ℝ} (hp : 0 < p)
    {z : Spacetime n}
    (h : ∀ q, ∀ a ∈ A, ‖convolveKernel (rectKernel (shellKernel n φ R a) q.1 q.2) (g q) z‖ₑ ≤
      B * M q) :
    rectSquare φ R A S g z ^ p ≤ B ^ p * (∑ q ∈ S, M q ^ (2 : ℝ)) ^ (p / 2) := by
  rw [rectSquare, ← ENNReal.rpow_mul, one_div_mul_eq_div]
  have h1 : ∑ q ∈ S, (⨆ a ∈ A, ‖convolveKernel (rectKernel (shellKernel n φ R a) q.1 q.2)
      (g q) z‖ₑ) ^ (2 : ℝ) ≤ B ^ (2 : ℝ) * ∑ q ∈ S, M q ^ (2 : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
    exact ENNReal.rpow_le_rpow (iSup₂_le (h q)) zero_le_two
  refine (ENNReal.rpow_le_rpow h1 (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_div_cancel₀ p two_ne_zero]

/-- Near `p = 1` the size of the kernel costs the power `R^{(n+1)/2}`. -/
theorem rectSquare_near_one {n : ℕ} (hn : 1 ≤ n) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : ∀ y, φ y ≠ 0 → 1 / 2 < y ∧ y < 2) {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 4 ≤ R → ∀ A : Finset ℝ, (∀ a ∈ A, a ∈ Icc (1 : ℝ) 2) →
      ∀ (S : Finset (ℤ × ℤ)) (g : ℤ × ℤ → Spacetime n → ℂ), (∀ q, Measurable (g q)) →
      (∀ q, Integrable (g q)) → (∀ q, ∃ B : ℝ, ∀ z, ‖g q z‖ ≤ B) →
      ∫⁻ z, rectSquare φ R A S g z ^ p ≤ ENNReal.ofReal (C * R ^ (((n : ℝ) + 1) / 2 + ε)) ^ p *
        ∫⁻ z, (∑ q ∈ S, ‖g q z‖ₑ ^ (2 : ℝ)) ^ (p / 2) := by
  have hp0 : 0 < p := by linarith
  have : NeZero n := ⟨by omega⟩
  obtain ⟨C₁, hC₁, hpt⟩ := shell_pointwise hn hφ hs hε
  obtain ⟨C₂, hmax⟩ := vector_maximal_mixed n hp one_lt_two
  refine ⟨(C₂ : ℝ) ^ (1 / p) * C₁, by positivity, fun R hR A hA S g hgm _ _ => ?_⟩
  have hR0 : 0 < R := by linarith
  set P : ℝ := R ^ (((n : ℝ) + 1) / 2 + ε) with hP
  have hP0 : 0 ≤ P := Real.rpow_nonneg hR0.le _
  have hconst : ENNReal.ofReal ((C₂ : ℝ) ^ (1 / p) * C₁ * P) ^ p =
      ENNReal.ofReal (C₁ * P) ^ p * C₂ := by
    rw [mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le, ← Real.rpow_mul C₂.coe_nonneg,
      one_div_mul_cancel hp0.ne', Real.rpow_one, ENNReal.ofReal_coe_nnreal, mul_comm]
  calc ∫⁻ z, rectSquare φ R A S g z ^ p
      ≤ ∫⁻ z, ENNReal.ofReal (C₁ * P) ^ p *
          (∑ q ∈ S, maxSpace (maxTime fun y => ‖g q y‖ₑ) z ^ (2 : ℝ)) ^ (p / 2) :=
        lintegral_mono fun z => rectSquare_le hp0 fun q a ha =>
          hpt R hR a (hA a ha) q.1 q.2 (g q) (hgm q) z
    _ = ENNReal.ofReal (C₁ * P) ^ p *
          ∫⁻ z, (∑ q ∈ S, maxSpace (maxTime fun y => ‖g q y‖ₑ) z ^ (2 : ℝ)) ^ (p / 2) :=
        lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)
    _ ≤ ENNReal.ofReal (C₁ * P) ^ p *
          (C₂ * ∫⁻ z, (∑ q ∈ S, ‖g q z‖ₑ ^ (2 : ℝ)) ^ (p / 2)) :=
        mul_le_mul_right (hmax (ℤ × ℤ) S (fun q y => ‖g q y‖ₑ) fun q => (hgm q).enorm) _
    _ = ENNReal.ofReal ((C₂ : ℝ) ^ (1 / p) * C₁ * P) ^ p *
          ∫⁻ z, (∑ q ∈ S, ‖g q z‖ₑ ^ (2 : ℝ)) ^ (p / 2) := by rw [hconst, mul_assoc]

end ConeMultiplier
