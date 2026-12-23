/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Many.TemporalMax
public import ConeMultiplier.Many.ProductLP

/-!
# The projections to the ratios `|ξ|/|τ| ~ 2^j`
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

/-! ## The pieces are Schwartz functions with temporal frequencies `~ 2^k` -/

section Pieces

variable {n N : ℕ} {χ₁ : Space n → ℂ} {χ₂ : ℝ → ℂ}

private theorem annular_temperate {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {χ : V → ℂ} (h : IsAnnular N χ) : χ.HasTemperateGrowth := by
  have hc : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V) ((2 : ℝ) ^ (N : ℤ)))
      fun v hv => by simpa using (h.annulus v hv).2
  exact hc.hasTemperateGrowth h.smooth

/-- `spatial` as a linear map. -/
private noncomputable def spatialLinear (n : ℕ) : Spacetime n →ₗ[ℝ] Space n where
  toFun := spatial
  map_add' v w := by ext i; simp [spatial]
  map_smul' c w := by ext i; simp [spatial]

private theorem rectSymbol_apply (j k : ℤ) (w : Spacetime n) :
    rectSymbol (bandSymbol χ₁ χ₂) j k w =
      χ₁ ((2 : ℝ) ^ (-(j + k)) • spatial w) * χ₂ ((2 : ℝ) ^ (-k) * temporal w) := by
  have h : ∀ (x : Space n) (t : ℝ), spatial (joinTime x t) = x := fun x t => by
    ext i
    simp [spatial]
  simp only [rectSymbol, rectPoint, bandSymbol, h, WaveRep.temporal_joinTime]

private theorem rectSymbol_temperate (h₁ : IsAnnular N χ₁) (h₂ : IsAnnular N χ₂) (j k : ℤ) :
    (rectSymbol (bandSymbol χ₁ χ₂) j k).HasTemperateGrowth := by
  have h3 := (annular_temperate h₁).comp
    ((2 : ℝ) ^ (-(j + k)) • (spatialLinear n).toContinuousLinearMap).hasTemperateGrowth
  have h4 := (annular_temperate h₂).comp ((2 : ℝ) ^ (-k) •
    (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n) : Spacetime n →L[ℝ] ℝ)).hasTemperateGrowth
  have h5 : rectSymbol (bandSymbol χ₁ χ₂) j k =
      (χ₁ ∘ ((2 : ℝ) ^ (-(j + k)) • (spatialLinear n).toContinuousLinearMap)) *
        (χ₂ ∘ ((2 : ℝ) ^ (-k) •
          (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n) : Spacetime n →L[ℝ] ℝ))) := by
    funext w
    rw [rectSymbol_apply]
    rfl
  rw [h5]
  exact h3.mul h4

/-- A piece of a Schwartz function is a Schwartz function. -/
private theorem exists_piece (h₁ : IsAnnular N χ₁) (h₂ : IsAnnular N χ₂) (j k : ℤ)
    (f : 𝓢(Spacetime n, ℂ)) :
    ∃ g : 𝓢(Spacetime n, ℂ),
      (g : Spacetime n → ℂ) = symbolOp (rectSymbol (bandSymbol χ₁ χ₂) j k) f ∧
      ∀ w, 𝓕 (g : Spacetime n → ℂ) w =
        rectSymbol (bandSymbol χ₁ χ₂) j k w * 𝓕 (f : Spacetime n → ℂ) w := by
  have h : ∀ w, (SchwartzMap.smulLeftCLM ℂ (rectSymbol (bandSymbol χ₁ χ₂) j k) (𝓕 f) :
      𝓢(Spacetime n, ℂ)) w = rectSymbol (bandSymbol χ₁ χ₂) j k w * 𝓕 (f : Spacetime n → ℂ) w :=
    fun w => by
      rw [SchwartzMap.smulLeftCLM_apply_apply (rectSymbol_temperate h₁ h₂ j k), smul_eq_mul,
        SchwartzMap.fourier_coe]
  refine ⟨SchwartzMap.fourierMultiplierCLM ℂ (rectSymbol (bandSymbol χ₁ χ₂) j k) f, ?_, fun w => ?_⟩
  · rw [SchwartzMap.fourierMultiplierCLM_apply, SchwartzMap.fourierInv_coe, symbolOp]
    exact congrArg _ (funext h)
  · rw [← SchwartzMap.fourier_coe, SchwartzMap.fourierMultiplierCLM_apply,
      FourierTransform.fourier_fourierInv_eq]
    exact h w

/-- The symbol of a piece lives at the temporal frequencies `|τ| ~ 2^k`. -/
private theorem temporal_rectSymbol (h₂ : IsAnnular N χ₂) {j k : ℤ} {w : Spacetime n}
    (h : rectSymbol (bandSymbol χ₁ χ₂) j k w ≠ 0) :
    (2 : ℝ) ^ (k - (N : ℤ)) ≤ |temporal w| ∧ |temporal w| ≤ (2 : ℝ) ^ (k + (N : ℤ)) := by
  rw [rectSymbol_apply] at h
  obtain ⟨h3, h4⟩ := h₂.annulus _ (right_ne_zero_of_mul h)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-k)), zpow_neg _ k] at h3 h4
  rw [le_inv_mul_iff₀ (by positivity), ← zpow_add₀ two_ne_zero, ← sub_eq_add_neg] at h3
  rw [inv_mul_le_iff₀ (by positivity), ← zpow_add₀ two_ne_zero] at h4
  exact ⟨h3, h4⟩

/-- One ratio: the sum over the scales `k` is dominated by the square function. -/
private theorem one_ratio (h₁ : IsAnnular N χ₁) (h₂ : IsAnnular N χ₂) {p : ℝ} (hp : 1 < p) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (j : ℤ) (s : Finset ℤ) (f : 𝓢(Spacetime n, ℂ)),
      ∫⁻ z, ‖∑ k ∈ s, symbolOp (rectSymbol (bandSymbol χ₁ χ₂) j k) f z‖ₑ ^ p ≤
        ENNReal.ofReal A * ∫⁻ z,
          (∑ k ∈ s, ‖symbolOp (rectSymbol (bandSymbol χ₁ χ₂) j k) f z‖ₑ ^ (2 : ℝ)) ^ (p / 2) := by
  obtain ⟨C, hC, h⟩ := temporal_max n hp N
  have hr : 0 ≤ rootLog (Fintype.card Unit) := Real.sqrt_nonneg _
  refine ⟨(C * rootLog (Fintype.card Unit)) ^ p, by positivity, fun j s f => ?_⟩
  choose g hg hgf using fun k => exists_piece h₁ h₂ j k f
  have h3 := h Unit s (fun k _ => g k) fun k _ _ w hw =>
    temporal_rectSymbol h₂ fun h0 => hw (by rw [hgf, h0, zero_mul])
  simp only [ciSup_unique, hg] at h3
  rwa [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith)] at h3

end Pieces

/-- The square functions of the single ratios add up to the square function of all rectangles. -/
private theorem sum_ratios {n : ℕ} {p : ℝ} (hp : 2 ≤ p) (J s : Finset ℤ)
    {G : ℤ → ℤ → Spacetime n → ℂ} (hG : ∀ j k, Continuous (G j k)) :
    ∑ j ∈ J, ∫⁻ z, (∑ k ∈ s, ‖G j k z‖ₑ ^ (2 : ℝ)) ^ (p / 2) ≤
      ∫⁻ z, (∑ q ∈ J ×ˢ s, ‖G q.1 q.2 z‖ₑ ^ (2 : ℝ)) ^ (p / 2) := by
  rw [← lintegral_finsetSum _ fun j _ => (Finset.measurable_fun_sum _ fun k _ =>
    (hG j k).measurable.enorm.pow_const _).pow_const _]
  refine lintegral_mono fun z => ?_
  rw [Finset.sum_product]
  exact sum_rpow_le_rpow_sum J _ (by linarith)

/-! ## The theorem -/

/-- The projections to the ratios `|ξ|/|τ| ~ 2^j`, cut off in the temporal frequency. -/
theorem ratio_projection_sum {n N : ℕ} [NeZero n] {χ₁ : Space n → ℂ} {χ₂ : ℝ → ℂ}
    (h₁ : IsAnnular N χ₁) (h₂ : IsAnnular N χ₂) {p : ℝ} (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J s : Finset ℤ) (f : 𝓢(Spacetime n, ℂ)),
      ∑ j ∈ J, ∫⁻ z, ‖∑ k ∈ s, symbolOp (rectSymbol (bandSymbol χ₁ χ₂) j k) f z‖ₑ ^ p ≤
        ENNReal.ofReal C * ∫⁻ z, ‖f z‖ₑ ^ p := by
  have hp1 : 1 < p := by linarith
  obtain ⟨A, hA, h3⟩ := one_ratio h₁ h₂ hp1
  obtain ⟨C, hC, h4⟩ := product_littlewoodPaley h₁ h₂ hp1
  refine ⟨A * C, by positivity, fun J s f => ?_⟩
  refine (Finset.sum_le_sum fun j _ => h3 j s f).trans ?_
  rw [← Finset.mul_sum, ENNReal.ofReal_mul hA, mul_assoc]
  exact mul_le_mul_right ((sum_ratios hp J s fun j k => continuous_symbolOp _ _).trans
    (h4 (J ×ˢ s) f)) _

end ConeMultiplier
