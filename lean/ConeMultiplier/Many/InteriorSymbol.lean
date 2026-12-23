/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Many.Defs
public import ConeMultiplier.Upper.OctaveParts

/-!
# The interior over many octaves: the symbols of the rectangles

For `b ∈ [1, 2]` the symbol `Φ(1 - |ξ|²/(2^j b τ)²)` is the sum over `k` of the symbols of the
rectangles `(j, k)`.
-/

@[expose] public section

namespace ConeMultiplier.Interior

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

variable {n : ℕ}

theorem spatialNorm_eq (w : Spacetime n) : spatialNorm w = ‖spatial w‖ := by
  rw [spatialNorm, EuclideanSpace.norm_eq]
  simp only [spatial, Real.norm_eq_abs, sq_abs]

theorem spatial_joinTime (x : Space n) (t : ℝ) : spatial (joinTime x t) = x := by
  ext i
  simp [spatial]

theorem joinTime_spatial_temporal (w : Spacetime n) : joinTime (spatial w) (temporal w) = w := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [temporal]
  · simp [spatial]

/-- The aperture `b` in the rectangle `(j, k)` is the aperture `2^j b`. -/
theorem coneHeight_rectPoint (b : ℝ) (j k : ℤ) (w : Spacetime n) :
    coneHeight b (rectPoint j k w) = coneHeight ((2 : ℝ) ^ j * b) w := by
  have h : (2 : ℝ) ^ (-(j + k)) = 2 ^ (-j) * 2 ^ (-k) := by
    rw [neg_add, zpow_add₀ two_ne_zero]
  have h2 : (2 : ℝ) ^ (-j) * 2 ^ j = 1 := by
    rw [← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero]
  have h0 : (2 : ℝ) ^ (-(j + k)) ≠ 0 := by positivity
  have h3 : (b * ((2 : ℝ) ^ (-k) * temporal w)) ^ 2 =
      ((2 : ℝ) ^ (-(j + k))) ^ 2 * ((2 : ℝ) ^ j * b * temporal w) ^ 2 := by
    rw [h]
    linear_combination (-(b * 2 ^ (-k) * temporal w) ^ 2 * (2 ^ (-j) * 2 ^ j + 1)) * h2
  rw [coneHeight, coneHeight, rectPoint, WaveRep.spatialNorm_joinTime, WaveRep.temporal_joinTime,
    norm_smul, ← spatialNorm_eq, Real.norm_of_nonneg (by positivity), h3, mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero 2 h0)]

theorem rectSymbol_coneFamily (Φ : ℝ → ℝ) {b : ℝ} (hb : b ∈ Icc (1 : ℝ) 2) (j k : ℤ)
    (w : Spacetime n) : rectSymbol (coneFamily Φ b) j k w =
      ((timeCut ((2 : ℝ) ^ (-k) * |temporal w|) * Φ (coneHeight ((2 : ℝ) ^ j * b) w) : ℝ) : ℂ) := by
  have hc : (0 : ℝ) < 2 ^ (-k) := by positivity
  rw [rectSymbol, coneFamily, coneHeight_rectPoint, WaveRep.apertureCut_eq_one hb, one_mul,
    Octave.timeCut_add_neg, rectPoint, WaveRep.temporal_joinTime, abs_mul, abs_of_pos hc]

/-- The partition of unity in `|τ|`. -/
theorem hasSum_rectSymbol (Φ : ℝ → ℝ) {b : ℝ} (hb : b ∈ Icc (1 : ℝ) 2) (j : ℤ) {w : Spacetime n}
    (hw : temporal w ≠ 0) : HasSum (fun k : ℤ => rectSymbol (coneFamily Φ b) j k w)
      (heightSymbol Φ ((2 : ℝ) ^ j * b) w) := by
  simp only [rectSymbol_coneFamily Φ hb]
  have h := (Octave.hasSum_timeCut (abs_pos.2 hw)).mul_right (Φ (coneHeight ((2 : ℝ) ^ j * b) w))
  rw [one_mul] at h
  exact Complex.hasSum_ofReal.2 h

theorem norm_sum_rectSymbol_le {Φ : ℝ → ℝ} {M : ℝ} (hM : ∀ y, |Φ y| ≤ M) {b : ℝ}
    (hb : b ∈ Icc (1 : ℝ) 2) (j : ℤ) (s : Finset ℤ) (w : Spacetime n) :
    ‖∑ k ∈ s, rectSymbol (coneFamily Φ b) j k w‖ ≤ M := by
  simp only [rectSymbol_coneFamily Φ hb]
  rw [← Complex.ofReal_sum, Complex.norm_real, ← Finset.sum_mul, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => Octave.timeCut_nonneg _)]
  have h1 : ∑ k ∈ s, timeCut ((2 : ℝ) ^ (-k) * |temporal w|) ≤ 1 := by
    by_cases hw : temporal w = 0
    · simp only [hw, abs_zero, mul_zero, Octave.timeCut_of_nonpos le_rfl, Finset.sum_const_zero,
        zero_le_one]
    · exact sum_le_hasSum s (fun _ _ => Octave.timeCut_nonneg _)
        (Octave.hasSum_timeCut (abs_pos.2 hw))
  calc _ ≤ 1 * M := mul_le_mul h1 (hM _) (abs_nonneg _) zero_le_one
    _ = M := one_mul M

theorem measurable_rectSymbol {Φ : ℝ → ℝ} (hΦ : Measurable Φ) {b : ℝ} (hb : b ∈ Icc (1 : ℝ) 2)
    (j k : ℤ) : Measurable (rectSymbol (coneFamily (n := n) Φ b) j k) := by
  have htm : Measurable (temporal : Spacetime n → ℝ) := by unfold temporal; fun_prop
  have h1 : Measurable timeCut := (contDiff_positiveDyadicPower 0).continuous.measurable
  rw [show rectSymbol (coneFamily (n := n) Φ b) j k = _ from
    funext fun w => rectSymbol_coneFamily Φ hb j k w]
  exact Complex.measurable_ofReal.comp ((h1.comp (measurable_const.mul htm.abs)).mul
    (hΦ.comp (Octave.measurable_coneHeight _)))

/-- The support of the symbol of a rectangle in the temporal frequency. -/
theorem temporal_of_rectSymbol_ne_zero {Φ : ℝ → ℝ} {b : ℝ} (hb : b ∈ Icc (1 : ℝ) 2) {j k : ℤ}
    {w : Spacetime n} (h : rectSymbol (coneFamily Φ b) j k w ≠ 0) :
    1 / 2 ≤ (2 : ℝ) ^ (-k) * |temporal w| ∧ (2 : ℝ) ^ (-k) * |temporal w| ≤ 2 := by
  rw [rectSymbol_coneFamily Φ hb] at h
  have h1 : timeCut ((2 : ℝ) ^ (-k) * |temporal w|) ≠ 0 := fun h0 => h (by
    rw [h0, zero_mul, Complex.ofReal_zero])
  have h2 : 0 ≤ (2 : ℝ) ^ (-k) * |temporal w| := by positivity
  constructor
  · by_contra h3
    exact h1 (positiveDyadicPower_zero_near 0 (by rw [abs_of_nonneg h2]; exact (not_le.1 h3).le))
  · by_contra h3
    exact h1 (positiveDyadicPower_zero_far 0 (by rw [abs_of_nonneg h2]; exact (not_le.1 h3).le))

/-- A bound for all finite sums over the scales is a bound for the homogeneous symbols. -/
theorem height_of_rects {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {M : ℝ} (hM : ∀ y, |Φ y| ≤ M) {p : ℝ}
    (hp : 0 < p) {b : ℝ} (hb : b ∈ Icc (1 : ℝ) 2) (J : Finset ℤ) (f : 𝓢(Spacetime n, ℂ)) {K : ℝ≥0∞}
    (h : ∀ s : Finset ℤ, lpNorm p (fun z => ⨆ j ∈ J,
      ‖∑ k ∈ s, symbolOp (rectSymbol (coneFamily Φ b) j k) f z‖ₑ) volume ≤ K) :
    lpNorm p (fun z => ⨆ j ∈ J, ‖symbolOp (heightSymbol Φ ((2 : ℝ) ^ j * b)) f z‖ₑ) volume ≤ K := by
  have hm : ∀ j k, Measurable (rectSymbol (coneFamily (n := n) Φ b) j k) := fun j k =>
    measurable_rectSymbol hΦ.continuous.measurable hb j k
  have he : ∀ (s : Finset ℤ) (j : ℤ) (z : Spacetime n),
      symbolOp (fun w => ∑ k ∈ s, rectSymbol (coneFamily Φ b) j k w) f z =
        ∑ k ∈ s, symbolOp (rectSymbol (coneFamily Φ b) j k) f z := fun s j z =>
    Octave.symbolOp_sum s (fun k _ => hm j k)
      (fun k _ => ⟨M, fun w => by simpa using norm_sum_rectSymbol_le hM hb j {k} w⟩) f z
  refine lpNorm_iSup_le_of_tendsto hp
    (F := fun N j z => symbolOp (fun w => ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
      rectSymbol (coneFamily Φ b) j k w) f z) J
    (fun N j _ => (continuous_symbolOp _ _).measurable) (fun j _ z => ?_) fun N => ?_
  · refine Octave.tendsto_symbolOp (M := M) (fun N => Finset.measurable_sum _ fun k _ => hm j k)
      (fun N w => norm_sum_rectSymbol_le hM hb j _ w) ?_ f z
    filter_upwards [Octave.ae_temporal_ne_zero n] with w hw
    exact (hasSum_rectSymbol Φ hb j hw).comp tendsto_Icc_int
  · simp only [he]
    exact h _

end ConeMultiplier.Interior
