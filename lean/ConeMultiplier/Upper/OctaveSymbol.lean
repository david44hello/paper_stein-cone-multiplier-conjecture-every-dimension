/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Upper.JoinTime
public import ConeMultiplier.Upper.WavePointwiseAmplitude

/-!
# One octave of apertures: pointwise facts on the symbols
-/

@[expose] public section

namespace ConeMultiplier.Octave

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

/-! ### The cutoff of the partition -/

theorem cutoff_eq_one {y : ℝ} (hy : |y| ≤ 1) : radialPartitionCutoff y = 1 :=
  radialPartitionCutoff.one_of_mem_closedBall (by
    simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, radialPartitionCutoff]
      using hy)

theorem cutoff_eq_zero {y : ℝ} (hy : 2 ≤ |y|) : radialPartitionCutoff y = 0 :=
  radialPartitionCutoff.zero_of_le_dist (by
    simpa only [dist_zero_right, Real.norm_eq_abs, radialPartitionCutoff] using hy)

/-! ### The height and the symbol of the cone -/

theorem coneHeight_le_one {n : ℕ} (a : ℝ) (w : Spacetime n) : coneHeight a w ≤ 1 := by
  have : 0 ≤ spatialNorm w ^ 2 / (a * temporal w) ^ 2 := by positivity
  rw [coneHeight]; linarith

theorem coneHeight_pos_iff {n : ℕ} {a : ℝ} (ha : 0 < a) {w : Spacetime n} (hw : temporal w ≠ 0) :
    0 < coneHeight a w ↔ spatialNorm w < a * |temporal w| := by
  have h0 : 0 < (a * temporal w) ^ 2 := by positivity
  have h1 : 0 ≤ spatialNorm w := Real.sqrt_nonneg _
  have h2 : 0 ≤ a * |temporal w| := by positivity
  have h3 : (a * temporal w) ^ 2 = (a * |temporal w|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
  rw [coneHeight, sub_pos, div_lt_one h0, h3]
  exact pow_lt_pow_iff_left₀ h1 h2 two_ne_zero

theorem coneSymbol_eq {n : ℕ} {lam : ℝ} (hlam : 0 < lam) {a : ℝ} (ha : 0 < a) {w : Spacetime n}
    (hw : temporal w ≠ 0) : coneSymbol lam a w = (max (coneHeight a w) 0) ^ lam := by
  by_cases h : 0 < coneHeight a w
  · rw [max_eq_left h.le, coneSymbol, ite_eq_left ((coneHeight_pos_iff ha hw).1 h), coneHeight]
  · rw [max_eq_right (not_lt.1 h), coneSymbol, ite_eq_right (fun h' => h ((coneHeight_pos_iff ha hw).2 h')),
      Real.zero_rpow hlam.ne']

theorem interiorProfile_eq {lam : ℝ} (hlam : 0 < lam) {y : ℝ} (hy : y ≤ 1) :
    interiorProfile lam y = (max y 0) ^ lam * (1 - radialPartitionCutoff (2 ^ 2 * y)) := by
  by_cases h : 0 < y
  · rw [interiorProfile, ite_eq_left h, max_eq_left h.le,
      cutoff_eq_one (abs_le.2 ⟨by linarith, hy⟩), mul_one]
    norm_num
  · rw [interiorProfile, ite_eq_right h, max_eq_right (not_lt.1 h), Real.zero_rpow hlam.ne', zero_mul]

/-- The interior profile is the sum of two dyadic pieces. -/
theorem interiorProfile_eq_add (lam : ℝ) : interiorProfile lam = fun y =>
    positiveDyadicPower lam y + (2 : ℝ) ^ (-lam) * positiveDyadicPower lam (2 * y) := by
  funext y
  by_cases h : 0 < y
  · have h2 := dyadicPower_partial_sum lam h 0 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Real.one_rpow,
      one_mul, pow_one] at h2
    rw [h2, interiorProfile, ite_eq_left h]
    congr 1
    norm_num
    by_cases h3 : y ≤ 1
    · rw [cutoff_eq_one (abs_le.2 ⟨by linarith, h3⟩), mul_one]
    · have h4 : radialPartitionCutoff (4 * y) = 0 :=
        cutoff_eq_zero (by rw [abs_of_pos (by linarith)]; linarith)
      rw [h4]; ring
  · have h2 : ¬ 0 < 2 * y := by linarith
    simp only [interiorProfile, positiveDyadicPower, ite_eq_right h, ite_eq_right h2, mul_zero, add_zero]

theorem contDiff_interiorProfile (lam : ℝ) : ContDiff ℝ ∞ (interiorProfile lam) := by
  rw [interiorProfile_eq_add]
  exact (contDiff_positiveDyadicPower lam).add (contDiff_const.mul
    ((contDiff_positiveDyadicPower lam).comp (contDiff_const.mul contDiff_id)))

theorem interiorProfile_support {lam y : ℝ} (h : interiorProfile lam y ≠ 0) : 1 / 8 < y ∧ y < 2 := by
  rw [interiorProfile_eq_add] at h
  by_cases h1 : positiveDyadicPower lam y = 0
  · have h2 : positiveDyadicPower lam (2 * y) ≠ 0 := by
      intro h2; exact h (by simp only [h1, h2, mul_zero, add_zero])
    have := positiveDyadicPower_support h2
    constructor <;> linarith
  · have := positiveDyadicPower_support h1
    constructor <;> linarith

/-! ### Dilates -/

theorem temporal_smul {n : ℕ} (c : ℝ) (w : Spacetime n) : temporal (c • w) = c * temporal w := rfl

theorem spatialNorm_sq {n : ℕ} (w : Spacetime n) :
    spatialNorm w ^ 2 = ∑ i : Fin n, w i.castSucc ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem coneHeight_smul {n : ℕ} (a : ℝ) {c : ℝ} (hc : c ≠ 0) (w : Spacetime n) :
    coneHeight a (c • w) = coneHeight a w := by
  have h : spatialNorm (c • w) ^ 2 = c ^ 2 * spatialNorm w ^ 2 := by
    rw [spatialNorm_sq, spatialNorm_sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PiLp.smul_apply, smul_eq_mul, mul_pow]
  have h2 : (a * (c * temporal w)) ^ 2 = c ^ 2 * (a * temporal w) ^ 2 := by ring
  rw [coneHeight, coneHeight, h, temporal_smul, h2, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

theorem timeCut_eq {s : ℝ} (hs : 0 < s) :
    timeCut s = radialPartitionCutoff s - radialPartitionCutoff (2 * s) := by
  rw [timeCut, positiveDyadicPower, ite_eq_left hs, Real.rpow_zero, one_mul]

theorem timeCut_of_nonpos {s : ℝ} (hs : s ≤ 0) : timeCut s = 0 := by
  rw [timeCut, positiveDyadicPower, ite_eq_right (not_lt.2 hs)]

theorem timeCut_nonneg (s : ℝ) : 0 ≤ timeCut s := by
  by_cases hs : 0 < s
  · rw [timeCut_eq hs, sub_nonneg]
    by_cases h1 : s ≤ 1
    · rw [cutoff_eq_one (y := s) (abs_le.2 ⟨by linarith, h1⟩)]
      exact radialPartitionCutoff.le_one
    · rw [cutoff_eq_zero (y := 2 * s) (by rw [abs_of_pos (by linarith)]; linarith)]
      exact radialPartitionCutoff.nonneg
  · rw [timeCut_of_nonpos (not_lt.1 hs)]

theorem timeCut_add_neg (x : ℝ) : timeCut x + timeCut (-x) = timeCut |x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, timeCut_of_nonpos (s := -x) (by linarith), add_zero]
  · rw [abs_of_nonpos h, timeCut_of_nonpos (s := x) h, zero_add]

/-- The partition of unity on the half line. -/
theorem hasSum_timeCut {s : ℝ} (hs : 0 < s) :
    HasSum (fun k : ℤ => timeCut ((2 : ℝ) ^ (-k) * s)) 1 := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt s (by norm_num : (1 : ℝ) < 2)
  set r : ℝ := (2 : ℝ) ^ (-(N : ℤ)) * s with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by
    rw [hr, zpow_neg, zpow_natCast, inv_mul_le_iff₀ (by positivity), mul_one]
    exact hN.le
  have h1 := hasSum_dyadicPower_positive 0 hr0 0
  rw [Real.rpow_zero, one_mul, pow_zero, one_mul, cutoff_eq_one (abs_le.2 ⟨by linarith, hr1⟩)] at h1
  have hinj : Function.Injective fun j : ℕ => (N : ℤ) - j := fun i j h => by
    simp only at h; omega
  rw [← hinj.hasSum_iff]
  · refine h1.congr_fun ?_ |> id
    intro j
    simp only [Function.comp_apply, neg_zero, Real.rpow_zero, one_mul, zero_add, timeCut]
    congr 1
    rw [hr, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
    congr 2
    ring
  · intro k hk
    have hk' : (N : ℤ) + 1 ≤ k := by
      by_contra h
      exact hk ⟨((N : ℤ) - k).toNat, by simp only; omega⟩
    refine positiveDyadicPower_zero_near 0 ?_
    have h2 : (2 : ℝ) ^ (-k) ≤ 2 ^ (-(N : ℤ) + (-1)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_add₀ two_ne_zero, zpow_neg_one] at h2
    rw [abs_of_pos (by positivity)]
    calc _ ≤ 2 ^ (-(N : ℤ)) * 2⁻¹ * s := mul_le_mul_of_nonneg_right h2 hs.le
      _ = r / 2 := by rw [hr]; ring
      _ ≤ 1 / 2 := by linarith

theorem dilate_coneFamily_eq {n : ℕ} (Φ : ℝ → ℝ) {a : ℝ} (ha : a ∈ Icc (1 : ℝ) 2) (k : ℤ)
    (w : Spacetime n) : dilateSymbol (coneFamily Φ a) k w =
      ((timeCut ((2 : ℝ) ^ (-k) * |temporal w|) * Φ (coneHeight a w) : ℝ) : ℂ) := by
  have hc : (0 : ℝ) < 2 ^ (-k) := by positivity
  rw [dilateSymbol, coneFamily, WaveRep.apertureCut_eq_one ha, one_mul, coneHeight_smul a hc.ne',
    timeCut_add_neg, temporal_smul, abs_mul, abs_of_pos hc]

/-- The partial sums over the scales are bounded. -/
theorem norm_sum_dilate_le {n : ℕ} {Φ : ℝ → ℝ} {M : ℝ} (hM : ∀ y, |Φ y| ≤ M) {a : ℝ}
    (ha : a ∈ Icc (1 : ℝ) 2) (s : Finset ℤ) (w : Spacetime n) :
    ‖∑ k ∈ s, dilateSymbol (coneFamily Φ a) k w‖ ≤ M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  simp only [dilate_coneFamily_eq Φ ha]
  rw [← Complex.ofReal_sum, Complex.norm_real, ← Finset.sum_mul, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => timeCut_nonneg _)]
  have h1 : ∑ k ∈ s, timeCut ((2 : ℝ) ^ (-k) * |temporal w|) ≤ 1 := by
    by_cases hw : temporal w = 0
    · simp only [hw, abs_zero, mul_zero, timeCut_of_nonpos le_rfl, Finset.sum_const_zero, zero_le_one]
    · exact sum_le_hasSum s (fun _ _ => timeCut_nonneg _) (hasSum_timeCut (abs_pos.2 hw))
  calc _ ≤ 1 * M := mul_le_mul h1 (hM _) (abs_nonneg _) zero_le_one
    _ = M := one_mul M

/-- The partial sums over the shells are bounded. -/
theorem abs_partial_sum_le {lam : ℝ} (hlam : 0 < lam) {y : ℝ} (hy : y ≤ 1) (N : ℕ) :
    |interiorProfile lam y + ∑ j ∈ Finset.range N, ((2 : ℝ) ^ (j + 2)) ^ (-lam) *
      positiveDyadicPower lam ((2 : ℝ) ^ (j + 2) * y)| ≤ 1 := by
  have h := dyadicPower_partial_sum_all hlam y 2 N
  simp only [add_comm 2] at h
  rw [h, interiorProfile_eq hlam hy, ← mul_add]
  set u := radialPartitionCutoff ((2 : ℝ) ^ (N + 2) * y) with hu
  have hu0 : 0 ≤ u := radialPartitionCutoff.nonneg
  have hu1 : u ≤ 1 := radialPartitionCutoff.le_one
  have h1 : 0 ≤ (max y 0) ^ lam := Real.rpow_nonneg (le_max_right _ _) _
  have h2 : (max y 0) ^ lam ≤ 1 := Real.rpow_le_one (le_max_right _ _) (max_le hy zero_le_one) hlam.le
  rw [show (1 - radialPartitionCutoff (2 ^ 2 * y) + (radialPartitionCutoff (2 ^ 2 * y) - u)) = 1 - u by
    ring, abs_of_nonneg (mul_nonneg h1 (by linarith))]
  exact (mul_le_mul h2 (by linarith : 1 - u ≤ 1) (by linarith) zero_le_one).trans_eq (one_mul 1)

/-! ### Measurability -/

theorem measurable_coneHeight {n : ℕ} (a : ℝ) : Measurable (coneHeight (n := n) a) := by
  have htm : Measurable (temporal : Spacetime n → ℝ) := by unfold temporal; fun_prop
  have hsm : Measurable (spatialNorm : Spacetime n → ℝ) := by unfold spatialNorm; fun_prop
  unfold coneHeight
  exact measurable_const.sub ((hsm.pow_const 2).div ((measurable_const.mul htm).pow_const 2))

theorem measurable_dilate {n : ℕ} {Φ : ℝ → ℝ} (hΦ : Measurable Φ) {a : ℝ}
    (ha : a ∈ Icc (1 : ℝ) 2) (k : ℤ) : Measurable (dilateSymbol (coneFamily (n := n) Φ a) k) := by
  have htm : Measurable (temporal : Spacetime n → ℝ) := by unfold temporal; fun_prop
  have h : dilateSymbol (coneFamily (n := n) Φ a) k = fun w =>
      ((timeCut ((2 : ℝ) ^ (-k) * |temporal w|) * Φ (coneHeight a w) : ℝ) : ℂ) :=
    funext fun w => dilate_coneFamily_eq Φ ha k w
  rw [h]
  have h1 : Measurable timeCut := (contDiff_positiveDyadicPower 0).continuous.measurable
  exact Complex.measurable_ofReal.comp ((h1.comp (measurable_const.mul htm.abs)).mul
    (hΦ.comp (measurable_coneHeight a)))

/-- The time axis is a null set of the frequencies. -/
theorem ae_temporal_ne_zero (n : ℕ) : ∀ᵐ w : Spacetime n, temporal w ≠ 0 := by
  have h : MeasurableSet {w : Spacetime n | temporal w = 0} := by
    have htm : Measurable (temporal : Spacetime n → ℝ) := by unfold temporal; fun_prop
    exact htm (measurableSet_singleton 0)
  rw [ae_iff]
  simp only [ne_eq, not_not]
  rw [← lintegral_indicator_one h, lintegral_joinTime (measurable_one.indicator h)]
  refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun x => ?_)
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with t ht
  refine Set.indicator_of_notMem ?_ _
  simpa [temporal] using ht

end ConeMultiplier.Octave
