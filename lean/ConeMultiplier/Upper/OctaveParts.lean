/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Upper.Octave
public import ConeMultiplier.Upper.Limits

/-!
# Shells and interior at every aperture, and limits over the scales
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open OAI.Analysis.Fourier.LocalSmoothing
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

/-! ## The cutoffs -/

theorem radialPartitionCutoff_one {y : ℝ} (hy : |y| ≤ 1) : radialPartitionCutoff y = 1 :=
  radialPartitionCutoff.one_of_mem_closedBall (by
    simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, radialPartitionCutoff]
      using hy)

theorem radialPartitionCutoff_zero {y : ℝ} (hy : 2 ≤ |y|) : radialPartitionCutoff y = 0 :=
  radialPartitionCutoff.zero_of_le_dist (by
    simpa only [dist_zero_right, Real.norm_eq_abs, radialPartitionCutoff] using hy)

theorem coneHeight_le_one {n : ℕ} (b : ℝ) (w : Spacetime n) : coneHeight b w ≤ 1 := by
  rw [coneHeight]
  have : 0 ≤ spatialNorm w ^ 2 / (b * temporal w) ^ 2 := by positivity
  linarith

theorem coneHeight_pos_iff {n : ℕ} {b : ℝ} (hb : 0 < b) {w : Spacetime n} (hw : temporal w ≠ 0) :
    0 < coneHeight b w ↔ spatialNorm w < b * |temporal w| := by
  have h1 : 0 < b * |temporal w| := by positivity
  have h2 : (b * temporal w) ^ 2 = (b * |temporal w|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
  have h3 : 0 ≤ spatialNorm w := Real.sqrt_nonneg _
  rw [coneHeight, h2, sub_pos, div_lt_one (by positivity)]
  exact ⟨fun h => lt_of_pow_lt_pow_left₀ 2 h1.le h, fun h => pow_lt_pow_left₀ h h3 two_ne_zero⟩

theorem coneSymbol_eq_height {n : ℕ} {lam b : ℝ} (hlam : 0 < lam) (hb : 0 < b) {w : Spacetime n}
    (hw : temporal w ≠ 0) : coneSymbol lam b w = (max (coneHeight b w) 0) ^ lam := by
  by_cases h : 0 < coneHeight b w
  · rw [coneSymbol, ite_eq_left ((coneHeight_pos_iff hb hw).1 h), max_eq_left h.le, coneHeight]
  · rw [coneSymbol, ite_eq_right fun h' => h ((coneHeight_pos_iff hb hw).2 h'), max_eq_right (not_lt.1 h),
      Real.zero_rpow hlam.ne']

theorem interiorProfile_eq {lam y : ℝ} (hlam : 0 < lam) (hy : y ≤ 1) :
    interiorProfile lam y = (max y 0) ^ lam * (1 - radialPartitionCutoff (4 * y)) := by
  rw [interiorProfile]
  split_ifs with h
  · rw [radialPartitionCutoff_one (y := y) (by rw [abs_of_pos h]; exact hy), mul_one,
      max_eq_left h.le]
  · rw [max_eq_right (not_lt.1 h), Real.zero_rpow hlam.ne', zero_mul]

/-- The shells and the interior, at every aperture `b > 0`. -/
theorem hasSum_shells {n : ℕ} {lam : ℝ} (hlam : 0 < lam) {b : ℝ} (hb : 0 < b)
    {w : Spacetime n} (hw : temporal w ≠ 0) :
    HasSum (fun j : ℕ => ((2 : ℝ) ^ (j + 2)) ^ (-lam) *
        positiveDyadicPower lam ((2 : ℝ) ^ (j + 2) * coneHeight b w))
      (coneSymbol lam b w - interiorProfile lam (coneHeight b w)) := by
  have h := hasSum_dyadicPower hlam (coneHeight b w) 2
  have h1 : coneSymbol lam b w - interiorProfile lam (coneHeight b w) =
      (max (coneHeight b w) 0) ^ lam * radialPartitionCutoff ((2 : ℝ) ^ 2 * coneHeight b w) := by
    rw [coneSymbol_eq_height hlam hb hw, interiorProfile_eq hlam (coneHeight_le_one b w)]
    norm_num
    ring
  rw [h1]
  simpa only [add_comm 2] using h

theorem timeCut_of_nonpos {y : ℝ} (hy : y ≤ 0) : timeCut y = 0 := by
  rw [timeCut, positiveDyadicPower, ite_eq_right (not_lt.2 hy)]

/-- The partition of unity on the positive half line. -/
theorem hasSum_timeCut {s : ℝ} (hs : 0 < s) :
    HasSum (fun k : ℤ => timeCut ((2 : ℝ) ^ (-k) * s)) 1 := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, s ≤ 2 ^ K := by
    obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt s (one_lt_two : (1 : ℝ) < 2)
    exact ⟨K, hK.le⟩
  set s' : ℝ := (2 : ℝ) ^ (-(K : ℤ)) * s with hs'
  have h2 : (0 : ℝ) < 2 ^ (-(K : ℤ)) := by positivity
  have hs0 : 0 < s' := by positivity
  have hs1 : s' ≤ 1 := by
    rw [hs', zpow_neg, zpow_natCast, inv_mul_le_iff₀ (by positivity), mul_one]
    exact hK
  have h := hasSum_dyadicPower_positive 0 hs0 0
  rw [Real.rpow_zero, one_mul, pow_zero, one_mul, radialPartitionCutoff_one
    (by rw [abs_of_pos hs0]; exact hs1)] at h
  let g : ℕ → ℤ := fun j => (K : ℤ) - j
  have hg : Function.Injective g := fun i j hij => by
    have : (K : ℤ) - i = K - j := hij
    omega
  refine (hg.hasSum_iff ?_).1 ?_
  · intro k hk
    have hk' : (K : ℤ) < k := by
      by_contra hcon
      exact hk ⟨((K : ℤ) - k).toNat, by simp only [g]; omega⟩
    refine positiveDyadicPower_zero_near 0 ?_
    have h3 : (2 : ℝ) ^ (-k) ≤ 2 ^ (-(K : ℤ)) * (1 / 2) := by
      calc (2 : ℝ) ^ (-k) ≤ 2 ^ (-(K : ℤ) + (-1)) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = _ := by rw [zpow_add₀ two_ne_zero]; norm_num
    rw [abs_of_pos (by positivity)]
    calc (2 : ℝ) ^ (-k) * s ≤ 2 ^ (-(K : ℤ)) * (1 / 2) * s := by gcongr
      _ = s' * (1 / 2) := by rw [hs']; ring
      _ ≤ 1 / 2 := by linarith
  · convert h using 1
    funext j
    simp only [Function.comp, g, zero_add, neg_zero, Real.rpow_zero, one_mul]
    rw [timeCut, hs', ← mul_assoc]
    congr 2
    rw [show -((K : ℤ) - j) = (j : ℤ) + (-(K : ℤ)) by ring, zpow_add₀ two_ne_zero, zpow_natCast]

theorem hasSum_timeCut_abs {t : ℝ} (ht : t ≠ 0) :
    HasSum (fun k : ℤ => timeCut ((2 : ℝ) ^ (-k) * t) + timeCut (-((2 : ℝ) ^ (-k) * t))) 1 := by
  rcases lt_or_gt_of_ne ht with h | h
  · have h1 := hasSum_timeCut (neg_pos.2 h)
    have h2 : (fun k : ℤ => timeCut ((2 : ℝ) ^ (-k) * t) + timeCut (-((2 : ℝ) ^ (-k) * t))) =
        fun k : ℤ => timeCut ((2 : ℝ) ^ (-k) * -t) := by
      funext k
      have h3 : (2 : ℝ) ^ (-k) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h.le
      rw [timeCut_of_nonpos h3, zero_add, mul_neg]
    rw [h2]
    exact h1
  · have h1 := hasSum_timeCut h
    have h2 : (fun k : ℤ => timeCut ((2 : ℝ) ^ (-k) * t) + timeCut (-((2 : ℝ) ^ (-k) * t))) =
        fun k : ℤ => timeCut ((2 : ℝ) ^ (-k) * t) := by
      funext k
      have h3 : -((2 : ℝ) ^ (-k) * t) ≤ 0 := neg_nonpos.2 (by positivity)
      rw [timeCut_of_nonpos h3, add_zero]
    rw [h2]
    exact h1

theorem temporal_smul {n : ℕ} (c : ℝ) (w : Spacetime n) : temporal (c • w) = c * temporal w := rfl

theorem spatialNorm_smul {n : ℕ} (c : ℝ) (w : Spacetime n) :
    spatialNorm (c • w) ^ 2 = c ^ 2 * spatialNorm w ^ 2 := by
  have h : ∀ v : Spacetime n, spatialNorm v ^ 2 = ∑ i : Fin n, v i.castSucc ^ 2 := fun v =>
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [h, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.smul_apply, smul_eq_mul, mul_pow]

theorem coneHeight_smul {n : ℕ} {c : ℝ} (hc : c ≠ 0) (b : ℝ) (w : Spacetime n) :
    coneHeight b (c • w) = coneHeight b w := by
  rw [coneHeight, coneHeight, spatialNorm_smul, temporal_smul,
    show (b * (c * temporal w)) ^ 2 = c ^ 2 * (b * temporal w) ^ 2 by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

theorem apertureCut_one {a : ℝ} (ha : a ∈ Icc (1 : ℝ) 2) : apertureCut a = 1 :=
  apertureCut.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    exact ⟨by simp only [apertureCut]; linarith [ha.1], by simp only [apertureCut]; linarith [ha.2]⟩)

/-! ## From finitely many scales to all scales -/

theorem measurable_coneHeight {n : ℕ} (b : ℝ) : Measurable fun w : Spacetime n => coneHeight b w := by
  unfold coneHeight spatialNorm temporal
  fun_prop

theorem ae_temporal_ne_zero (n : ℕ) : ∀ᵐ w : Spacetime n, temporal w ≠ 0 := by
  have h : (volume : Measure (Spacetime n)) {w | temporal w = 0} = 0 := by
    have h1 : {w : Spacetime n | temporal w = 0} =
        (LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n) :
          Spacetime n →L[ℝ] ℝ).toLinearMap : Set (Spacetime n)) := by
      ext w
      rfl
    rw [h1]
    refine Measure.addHaar_submodule volume _ fun htop => ?_
    have h2 : (EuclideanSpace.single (Fin.last n) (1 : ℝ) : Spacetime n) ∈
        LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n) :
          Spacetime n →L[ℝ] ℝ).toLinearMap := by rw [htop]; trivial
    have h3 : (EuclideanSpace.single (Fin.last n) (1 : ℝ) : Spacetime n) (Fin.last n) = 0 := h2
    simp at h3
  exact measure_eq_zero_iff_ae_notMem.1 h

theorem tendsto_Icc_int : Tendsto (fun M : ℕ => Finset.Icc (-(M : ℤ)) M) atTop atTop := by
  refine tendsto_atTop_finset_of_monotone (fun i j hij => Finset.Icc_subset_Icc (by omega) (by omega)) ?_
  intro x
  exact ⟨x.natAbs, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩

/-- At each frequency at most `2N + 1` pieces are not zero. -/
theorem norm_sum_dilate_le {d N : ℕ} {m : ℝ → Space d → ℂ} (hm : SymbolFamily N m) (a : ℝ) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ w, ‖m a w‖ ≤ B) (s : Finset ℤ) (w : Space d) :
    ‖∑ k ∈ s, dilateSymbol (m a) k w‖ ≤ (2 * N + 1) * B := by
  classical
  have h1 := card_dyadic_annular_support_le (m a) (hm.annulus a) s w
  calc ‖∑ k ∈ s, dilateSymbol (m a) k w‖ ≤ ∑ k ∈ s, ‖dilateSymbol (m a) k w‖ := norm_sum_le _ _
    _ = ∑ k ∈ s.filter (fun k => m a ((2 : ℝ) ^ (-k) • w) ≠ 0), ‖dilateSymbol (m a) k w‖ := by
        rw [Finset.sum_filter_of_ne]
        intro k _ hk h0
        exact hk (by rw [dilateSymbol, h0, norm_zero])
    _ ≤ (s.filter (fun k => m a ((2 : ℝ) ^ (-k) • w) ≠ 0)).card • B :=
        Finset.sum_le_card_nsmul _ _ _ fun k _ => hB _
    _ ≤ (2 * N + 1) * B := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hB0

theorem abs_timeCut_le (y : ℝ) : |timeCut y| ≤ 1 := by
  rw [timeCut, positiveDyadicPower]
  split_ifs with h
  · rw [Real.rpow_zero, one_mul, abs_le]
    have h1 := radialPartitionCutoff.nonneg (x := y)
    have h2 := radialPartitionCutoff.le_one (x := y)
    have h3 := radialPartitionCutoff.nonneg (x := 2 * y)
    have h4 := radialPartitionCutoff.le_one (x := 2 * y)
    constructor <;> linarith
  · norm_num

theorem norm_coneFamily_le {n : ℕ} {Φ : ℝ → ℝ} {M : ℝ} (hM : ∀ y, |Φ y| ≤ M) (a : ℝ)
    (w : Spacetime n) : ‖coneFamily Φ a w‖ ≤ 2 * M := by
  have h0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  rw [coneFamily, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
  have h1 : |apertureCut a| ≤ 1 := by
    rw [abs_of_nonneg apertureCut.nonneg]; exact apertureCut.le_one
  have h2 : |timeCut (temporal w) + timeCut (-temporal w)| ≤ 2 :=
    (abs_add_le _ _).trans (by linarith [abs_timeCut_le (temporal w), abs_timeCut_le (-temporal w)])
  calc _ ≤ 1 * 2 * M := mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) (hM _)
        (abs_nonneg _) (by norm_num)
    _ = _ := by ring

/-- A bound for all finite sums over the scales is a bound for the homogeneous symbol. -/
theorem height_of_scales {n : ℕ} {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hs : ∀ y, y ≤ 0 → Φ y = 0) {M : ℝ}
    (hM : ∀ y, |Φ y| ≤ M) {p : ℝ} (hp : 0 < p) {A : Finset ℝ} (hA : ∀ a ∈ A, a ∈ Icc (1 : ℝ) 2)
    (f : 𝓢(Spacetime n, ℂ)) {K : ℝ≥0∞}
    (h : ∀ s : Finset ℤ, lpNorm p (fun z => ⨆ a ∈ A,
      ‖∑ k ∈ s, symbolOp (dilateSymbol (coneFamily Φ a) k) f z‖ₑ) volume ≤ K) :
    lpNorm p (fun z => ⨆ a ∈ A, ‖symbolOp (fun w => ((Φ (coneHeight a w) : ℝ) : ℂ)) f z‖ₑ) volume
      ≤ K := by
  have hfam := symbolFamily_coneFamily (n := n) hΦ hs
  have h0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hc : ∀ a k, Continuous (dilateSymbol (coneFamily (n := n) Φ a) k) := fun a k =>
    (dilate_family hfam k a).1
  have he : ∀ (s : Finset ℤ) (a : ℝ) (z : Spacetime n),
      symbolOp (fun w => ∑ k ∈ s, dilateSymbol (coneFamily Φ a) k w) f z =
        ∑ k ∈ s, symbolOp (dilateSymbol (coneFamily Φ a) k) f z := by
    intro s a z
    have h1 := symbolOp_sum s (fun _ => 1) (m := fun k => dilateSymbol (coneFamily (n := n) Φ a) k)
      (fun k _ => (hc a k).aestronglyMeasurable)
      (fun k _ => ⟨2 * M, fun w => norm_coneFamily_le hM a _⟩) f z
    simpa only [one_mul] using h1
  refine lpNorm_iSup_le_of_tendsto hp
    (F := fun M a z => symbolOp (fun w => ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
      dilateSymbol (coneFamily Φ a) k w) f z) A
    (fun M a _ => (continuous_symbolOp _ _).measurable) (fun a ha z => ?_) fun M => ?_
  · refine tendsto_symbolOp (B := (2 * (3 : ℕ) + 1) * (2 * M))
      (fun i => (continuous_finsetSum _ fun k _ => hc a k).aestronglyMeasurable)
      (fun i w => norm_sum_dilate_le hfam a (by positivity) (norm_coneFamily_le hM a) _ w) ?_ f z
    filter_upwards [ae_temporal_ne_zero n] with w hw
    exact (hasSum_dilate_coneFamily Φ (hA a ha) hw).comp tendsto_Icc_int
  · simp only [he]
    exact h _

end ConeMultiplier
