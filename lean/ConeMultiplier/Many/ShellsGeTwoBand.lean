/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Many.Defs
public import ConeMultiplier.Upper.OctaveLimit
public import ConeMultiplier.Upper.OctaveSymbol
public import ConeMultiplier.Upper.WavePointwiseCoords
public import OAI.Analysis.Fourier.BochnerRiesz.Cutoff

/-!
# The projection to the ratios `|ξ|/|τ| ~ 2^j`

The finite sums over `k` of the pieces `χ₁(2^{-(j+k)} ξ) χ₂(2^{-k} τ)` of a Schwartz function are
Schwartz functions. For the partition of unity `χ₂` in `|τ|` and for `χ₁ = 1` on `[1/4, 4]` the sum
over all `k` is `1` where `1/2 ≤ |ξ|/(2^j |τ|) ≤ 2`.
-/

@[expose] public section

namespace ConeMultiplier.ManyShells

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

/-! ### Coordinates -/

theorem norm_spatial {n : ℕ} (w : Spacetime n) : ‖spatial w‖ = spatialNorm w := by
  rw [spatialNorm, EuclideanSpace.norm_eq]
  simp only [spatial, Real.norm_eq_abs, sq_abs]

theorem spatial_rectPoint {n : ℕ} (j k : ℤ) (w : Spacetime n) :
    spatial (rectPoint j k w) = (2 : ℝ) ^ (-(j + k)) • spatial w := by
  ext i
  rw [rectPoint, spatial]
  exact WaveRep.joinTime_castSucc _ _ i

theorem temporal_rectPoint {n : ℕ} (j k : ℤ) (w : Spacetime n) :
    temporal (rectPoint j k w) = (2 : ℝ) ^ (-k) * temporal w := WaveRep.temporal_joinTime _ _

theorem rectSymbol_band {n : ℕ} (χ₁ : Space n → ℂ) (χ₂ : ℝ → ℂ) (j k : ℤ) (w : Spacetime n) :
    rectSymbol (bandSymbol χ₁ χ₂) j k w =
      χ₁ ((2 : ℝ) ^ (-(j + k)) • spatial w) * χ₂ ((2 : ℝ) ^ (-k) * temporal w) := by
  rw [rectSymbol, bandSymbol, spatial_rectPoint, temporal_rectPoint]

theorem contDiff_spatial {n : ℕ} : ContDiff ℝ ∞ (spatial (n := n)) := by
  rw [contDiff_euclidean]
  intro i
  exact (EuclideanSpace.proj (𝕜 := ℝ) (i.castSucc : Fin (n + 1)) : Spacetime n →L[ℝ] ℝ).contDiff

theorem contDiff_temporal {n : ℕ} : ContDiff ℝ ∞ (temporal (n := n)) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n) : Spacetime n →L[ℝ] ℝ).contDiff

theorem norm_sq_eq {n : ℕ} (w : Spacetime n) : ‖w‖ ^ 2 = ‖spatial w‖ ^ 2 + temporal w ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [spatial, temporal, Real.norm_eq_abs, sq_abs]

/-! ### The symbols of the rectangles -/

section Band

variable {n N : ℕ} {χ₁ : Space n → ℂ} {χ₂ : ℝ → ℂ}

theorem contDiff_rectSymbol (h₁ : IsAnnular N χ₁) (h₂ : IsAnnular N χ₂) (j k : ℤ) :
    ContDiff ℝ ∞ (rectSymbol (bandSymbol χ₁ χ₂) j k) := by
  have h : rectSymbol (bandSymbol χ₁ χ₂) j k = fun w =>
      χ₁ ((2 : ℝ) ^ (-(j + k)) • spatial w) * χ₂ ((2 : ℝ) ^ (-k) * temporal w) :=
    funext (rectSymbol_band χ₁ χ₂ j k)
  rw [h]
  exact (h₁.smooth.comp (contDiff_spatial.const_smul _)).mul
    (h₂.smooth.comp (contDiff_const.mul contDiff_temporal))

theorem hasCompactSupport_rectSymbol (h₁ : IsAnnular N χ₁) (h₂ : IsAnnular N χ₂) (j k : ℤ) :
    HasCompactSupport (rectSymbol (bandSymbol χ₁ χ₂) j k) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Spacetime n)
    ((2 : ℝ) ^ (j + k) * 2 ^ (N : ℤ) + 2 ^ k * 2 ^ (N : ℤ))) fun w hw => ?_
  by_contra h
  rw [rectSymbol_band] at h
  have h3 := (h₁.annulus _ (left_ne_zero_of_mul h)).2
  have h4 := (h₂.annulus _ (right_ne_zero_of_mul h)).2
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), zpow_neg,
    inv_mul_le_iff₀ (by positivity)] at h3
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity), zpow_neg,
    inv_mul_le_iff₀ (by positivity), Real.norm_eq_abs] at h4
  refine hw (mem_closedBall_zero_iff.2 ?_)
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  have h5 : temporal w ^ 2 = |temporal w| ^ 2 := (sq_abs _).symm
  have h6 := norm_nonneg (spatial w)
  have h7 := abs_nonneg (temporal w)
  rw [norm_sq_eq, h5]
  nlinarith [mul_nonneg h6 h7, mul_self_le_mul_self (add_nonneg h6 h7) (add_le_add h3 h4)]

/-- The finite sums over `k` of the pieces of a Schwartz function are Schwartz functions. -/
theorem exists_projection (h₁ : IsAnnular N χ₁) (h₂ : IsAnnular N χ₂) (j : ℤ) (s : Finset ℤ)
    (f : 𝓢(Spacetime n, ℂ)) :
    ∃ F : 𝓢(Spacetime n, ℂ),
      (∀ z, F z = ∑ k ∈ s, symbolOp (rectSymbol (bandSymbol χ₁ χ₂) j k) f z) ∧
      ∀ w, 𝓕 (F : Spacetime n → ℂ) w =
        (∑ k ∈ s, rectSymbol (bandSymbol χ₁ χ₂) j k w) * 𝓕 (f : Spacetime n → ℂ) w := by
  set M : Spacetime n → ℂ := fun w => ∑ k ∈ s, rectSymbol (bandSymbol χ₁ χ₂) j k w with hM
  have hs : ContDiff ℝ ∞ M := ContDiff.sum fun k _ => contDiff_rectSymbol h₁ h₂ j k
  have hc : HasCompactSupport M := by
    have h : ∀ t : Finset ℤ, HasCompactSupport fun w : Spacetime n =>
        ∑ k ∈ t, rectSymbol (bandSymbol χ₁ χ₂) j k w := fun t => by
      induction t using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact HasCompactSupport.zero
      | insert k t hk ih =>
        simp only [Finset.sum_insert hk]
        exact (hasCompactSupport_rectSymbol h₁ h₂ j k).add ih
    exact h s
  have hf : ContDiff ℝ ∞ (𝓕 (f : Spacetime n → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 f).smooth ⊤
  let G : 𝓢(Spacetime n, ℂ) := (hc.mul_right (f' := 𝓕 (f : Spacetime n → ℂ))).toSchwartzMap (hs.mul hf)
  have hG : ∀ w, G w = M w * 𝓕 (f : Spacetime n → ℂ) w := fun w => rfl
  refine ⟨𝓕⁻ G, fun z => ?_, fun w => ?_⟩
  · rw [← Octave.symbolOp_sum s (fun k _ => (contDiff_rectSymbol h₁ h₂ j k).continuous.measurable)
      (fun k _ => (hasCompactSupport_rectSymbol h₁ h₂ j k).exists_bound_of_continuous
        (contDiff_rectSymbol h₁ h₂ j k).continuous) f z, SchwartzMap.fourierInv_coe]
    rfl
  · rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
    exact hG w

end Band

/-! ### The cutoffs -/

/-- The partition function `θ(|τ|)`. -/
noncomputable def timeBand (t : ℝ) : ℂ := ((timeCut t + timeCut (-t) : ℝ) : ℂ)

theorem timeBand_eq (t : ℝ) : timeBand t = ((timeCut |t| : ℝ) : ℂ) := by
  rw [timeBand, Octave.timeCut_add_neg]

theorem timeBand_support {t : ℝ} (h : timeBand t ≠ 0) : 1 / 2 < |t| ∧ |t| < 2 := by
  rw [timeBand_eq] at h
  exact positiveDyadicPower_support (δ := 0) fun h0 => h (by rw [timeCut, h0, Complex.ofReal_zero])

theorem isAnnular_timeBand : IsAnnular 3 timeBand where
  smooth := by
    have h : ContDiff ℝ ∞ timeCut := contDiff_positiveDyadicPower 0
    exact Complex.ofRealCLM.contDiff.comp (h.add (h.comp contDiff_neg))
  even t := by rw [timeBand, timeBand, neg_neg, add_comm]
  annulus t ht := by
    have h := timeBand_support ht
    rw [Real.norm_eq_abs]
    norm_num
    constructor <;> linarith [h.1, h.2]

/-- A smooth even function on `ℝ^n` that is `1` for `1/4 ≤ |ξ| ≤ 4`. -/
theorem exists_spaceBand (n : ℕ) : ∃ χ : Space n → ℂ, IsAnnular 3 χ ∧ (∃ B : ℝ, ∀ ξ, ‖χ ξ‖ ≤ B) ∧
    ∀ ξ, 1 / 4 ≤ ‖ξ‖ → ‖ξ‖ ≤ 4 → χ ξ = 1 := by
  obtain ⟨χ, hχ, hc, -, h1, hband⟩ := exists_annular_cutoff (n := n) (a := 1 / 8) (b := 1 / 4)
    (c := 4) (d := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hχ.continuous
  refine ⟨fun ξ => (χ ξ + χ (-ξ)) / 2, ⟨?_, fun ξ => ?_, fun ξ hξ => ?_⟩, ⟨B, fun ξ => ?_⟩,
    fun ξ h2 h3 => ?_⟩
  · exact (hχ.add (hχ.comp contDiff_neg)).div_const 2
  · simp only [neg_neg, add_comm]
  · have h2 : 1 / 8 < ‖ξ‖ ∧ ‖ξ‖ < 8 := by
      by_cases h3 : χ ξ = 0
      · have h4 : χ (-ξ) ≠ 0 := fun h4 => hξ (by simp only [h3, h4, add_zero, zero_div])
        simpa only [norm_neg] using hband _ h4
      · exact hband _ h3
    norm_num
    constructor <;> linarith [h2.1, h2.2]
  · rw [norm_div, Complex.norm_ofNat, div_le_iff₀ two_pos]
    linarith [norm_add_le (χ ξ) (χ (-ξ)), hB ξ, hB (-ξ)]
  · simp only [h1 ξ h2 h3, h1 (-ξ) (by rwa [norm_neg]) (by rwa [norm_neg])]
    norm_num

/-! ### The sums over `k` -/

/-- The finite sums over `k` of the symbols are bounded. -/
theorem norm_sum_rectSymbol_le {n : ℕ} {χ₁ : Space n → ℂ} {B : ℝ} (hB : ∀ ξ, ‖χ₁ ξ‖ ≤ B) (j : ℤ)
    (s : Finset ℤ) (w : Spacetime n) :
    ‖∑ k ∈ s, rectSymbol (bandSymbol χ₁ timeBand) j k w‖ ≤ B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have h1 : ∑ k ∈ s, timeCut ((2 : ℝ) ^ (-k) * |temporal w|) ≤ 1 := by
    by_cases hw : temporal w = 0
    · simp only [hw, abs_zero, mul_zero, Octave.timeCut_of_nonpos le_rfl, Finset.sum_const_zero,
        zero_le_one]
    · exact sum_le_hasSum s (fun _ _ => Octave.timeCut_nonneg _) (Octave.hasSum_timeCut (abs_pos.2 hw))
  calc _ ≤ ∑ k ∈ s, B * timeCut ((2 : ℝ) ^ (-k) * |temporal w|) := by
        refine norm_sum_le_of_le _ fun k _ => ?_
        rw [rectSymbol_band, norm_mul, timeBand_eq, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Octave.timeCut_nonneg _), abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-k))]
        exact mul_le_mul_of_nonneg_right (hB _) (Octave.timeCut_nonneg _)
    _ = B * ∑ k ∈ s, timeCut ((2 : ℝ) ^ (-k) * |temporal w|) := by rw [Finset.mul_sum]
    _ ≤ B * 1 := mul_le_mul_of_nonneg_left h1 hB0
    _ = B := mul_one B

/-- Where `|ξ|/(2^j |τ|)` is in `[1/2, 2]`, the sum over all `k` is `1`. -/
theorem hasSum_rectSymbol {n : ℕ} {χ₁ : Space n → ℂ} (h1 : ∀ ξ, 1 / 4 ≤ ‖ξ‖ → ‖ξ‖ ≤ 4 → χ₁ ξ = 1)
    {j : ℤ} {w : Spacetime n} (hw : temporal w ≠ 0)
    (hl : 1 / 2 * ((2 : ℝ) ^ j * |temporal w|) ≤ spatialNorm w)
    (hu : spatialNorm w ≤ 2 * ((2 : ℝ) ^ j * |temporal w|)) :
    HasSum (fun k : ℤ => rectSymbol (bandSymbol χ₁ timeBand) j k w) 1 := by
  have h := Complex.hasSum_ofReal.2 (Octave.hasSum_timeCut (abs_pos.2 hw))
  rw [Complex.ofReal_one] at h
  refine h.congr_fun fun k => ?_
  have h2 : timeBand ((2 : ℝ) ^ (-k) * temporal w) =
      ((timeCut ((2 : ℝ) ^ (-k) * |temporal w|) : ℝ) : ℂ) := by
    rw [timeBand_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-k))]
  rw [rectSymbol_band]
  by_cases h0 : timeBand ((2 : ℝ) ^ (-k) * temporal w) = 0
  · rw [← h2, h0, mul_zero]
  · have h3 := timeBand_support h0
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-k))] at h3
    have hj : (0 : ℝ) < 2 ^ j := by positivity
    have hjk : (0 : ℝ) < 2 ^ (-(j + k)) := by positivity
    have h4 : (2 : ℝ) ^ (-(j + k)) * (2 ^ j * |temporal w|) = 2 ^ (-k) * |temporal w| := by
      rw [← mul_assoc, ← zpow_add₀ two_ne_zero]
      congr 2
      ring
    have h5 : ‖(2 : ℝ) ^ (-(j + k)) • spatial w‖ = 2 ^ (-(j + k)) * spatialNorm w := by
      rw [norm_smul, norm_spatial, Real.norm_eq_abs, abs_of_pos hjk]
    have h6 := mul_le_mul_of_nonneg_left hl hjk.le
    have h7 := mul_le_mul_of_nonneg_left hu hjk.le
    rw [mul_left_comm, h4] at h6 h7
    rw [h1 _ (by rw [h5]; linarith [h3.1]) (by rw [h5]; linarith [h3.2]), one_mul, h2]

end ConeMultiplier.ManyShells
