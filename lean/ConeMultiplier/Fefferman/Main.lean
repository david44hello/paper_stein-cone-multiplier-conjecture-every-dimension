/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Fefferman.Tree
public import ConeMultiplier.Fefferman.HalfLine
public import ConeMultiplier.Fefferman.Tube
public import ConeMultiplier.Fefferman.Core
public import ConeMultiplier.Fefferman.Product
public import ConeMultiplier.Fefferman.Dual

/-!
# Fefferman's theorem on the ball
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.Wave
open scoped ENNReal NNReal SchwartzMap FourierTransform RealInnerProductSpace

/-- A smooth bump on the line as a Schwartz function. -/
private theorem exists_bump (c : ℝ) {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    ∃ χ : 𝓢(ℝ, ℂ), HasCompactSupport χ ∧ (∀ y, ‖χ y‖ ≤ 1) ∧ (∀ y, |y - c| ≤ r → χ y = 1) ∧
      ∀ y, χ y ≠ 0 → |y - c| < R := by
  let b : ContDiffBump c := ⟨r, R, hr, hR⟩
  have hcs : HasCompactSupport fun y => (b y : ℂ) := b.hasCompactSupport.comp_left Complex.ofReal_zero
  refine ⟨hcs.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff), hcs, fun y => ?_, fun y hy => ?_,
    fun y hy => ?_⟩
  · change ‖(b y : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_of_nonneg b.nonneg]
    exact b.le_one
  · change (b y : ℂ) = 1
    rw [b.one_of_mem_closedBall (by rwa [Metric.mem_closedBall, Real.dist_eq]), Complex.ofReal_one]
  · change (b y : ℂ) ≠ 0 at hy
    have h : y ∈ Function.support b := fun h => hy (by rw [h, Complex.ofReal_zero])
    rwa [b.support_eq, Metric.mem_ball, Real.dist_eq] at h

private theorem exists_direction (d : ℕ) (s : ℝ) : ∃ (v : Space (d + 2)) (r : ℝ), 0 < r ∧ ‖v‖ = 1 ∧
    ∀ ξ : Space (d + 2), ⟪v, ξ⟫ = r * (ξ 0 + s * ξ 1) := by
  set w : Space (d + 2) := EuclideanSpace.single 0 1 + s • EuclideanSpace.single 1 1 with hw
  have h1 : ∀ ξ : Space (d + 2), ⟪w, ξ⟫ = ξ 0 + s * ξ 1 := fun ξ => by
    rw [hw, inner_add_left, real_inner_smul_left, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_left]
    simp
  have h2 : w ≠ 0 := fun h => by
    have h3 := h1 (EuclideanSpace.single 0 1)
    rw [h, inner_zero_left] at h3
    simp at h3
  have h4 : 0 < ‖w‖ := norm_pos_iff.2 h2
  refine ⟨‖w‖⁻¹ • w, ‖w‖⁻¹, inv_pos.2 h4, ?_, fun ξ => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h4.ne']
  · rw [real_inner_smul_left, h1]

/-- A piece of a tube in the plane: `a ≤ t ≤ b`, and `M (y - s t + c)` in `[α, β]`. -/
private def tubeSet (M s c a b α β : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Icc a b ∧ M * (z.2 - s * z.1 + c) ∈ Icc α β}

private theorem measurableSet_tubeSet (M s c a b α β : ℝ) : MeasurableSet (tubeSet M s c a b α β) :=
  ((isClosed_Icc.preimage continuous_fst).inter
    (isClosed_Icc.preimage (f := fun z : ℝ × ℝ => M * (z.2 - s * z.1 + c)) (by fun_prop))).measurableSet

private theorem volume_tubeSet {M : ℝ} (hM : 0 < M) (s c a b α β : ℝ) :
    volume (tubeSet M s c a b α β) = ENNReal.ofReal ((β - α) / M) * ENNReal.ofReal (b - a) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_tubeSet M s c a b α β)]
  have h : ∀ t : ℝ, volume (Prod.mk t ⁻¹' tubeSet M s c a b α β) =
      (Icc a b).indicator (fun _ => ENNReal.ofReal ((β - α) / M)) t := fun t => by
    by_cases ht : t ∈ Icc a b
    · have h1 : Prod.mk t ⁻¹' tubeSet M s c a b α β = Icc (α / M + s * t - c) (β / M + s * t - c) := by
        ext y
        simp only [tubeSet, mem_preimage, mem_ofPred_eq, ht, true_and]
        change (α ≤ M * (y - s * t + c) ∧ M * (y - s * t + c) ≤ β) ↔ α / M + s * t - c ≤ y ∧ y ≤ β / M + s * t - c
        rw [← div_le_iff₀' hM, ← le_div_iff₀' hM]
        constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith
      rw [h1, Real.volume_Icc, indicator_of_mem ht]
      congr 1
      ring
    · have h1 : Prod.mk t ⁻¹' tubeSet M s c a b α β = ∅ := by
        ext y
        simp only [tubeSet, mem_preimage, mem_ofPred_eq, ht, false_and, mem_empty_iff_false]
      rw [h1, measure_empty, indicator_of_notMem ht]
  simp_rw [h]
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]

/-- The points whose first two coordinates lie in `P` and whose others have absolute value at most `ρ`. -/
private def boxSet (d : ℕ) (P : Set (ℝ × ℝ)) (ρ : ℝ) : Set (Space (d + 2)) :=
  {x | (x 0, x 1) ∈ P ∧ ∀ i : Fin d, x i.succ.succ ∈ Icc (-ρ) ρ}

private theorem measurableSet_boxSet (d : ℕ) {P : Set (ℝ × ℝ)} (hP : MeasurableSet P) (ρ : ℝ) :
    MeasurableSet (boxSet d P ρ) := by
  have h1 : Measurable fun x : Space (d + 2) => (x 0, x 1) := by fun_prop
  have h2 : boxSet d P ρ = (fun x : Space (d + 2) => (x 0, x 1)) ⁻¹' P ∩
      ⋂ i : Fin d, (fun x : Space (d + 2) => x i.succ.succ) ⁻¹' Icc (-ρ) ρ := by
    ext x
    simp [boxSet]
  rw [h2]
  exact (h1 hP).inter (MeasurableSet.iInter fun i =>
    (by fun_prop : Measurable fun x : Space (d + 2) => x i.succ.succ) measurableSet_Icc)

private theorem volume_boxSet (d : ℕ) {P : Set (ℝ × ℝ)} (hP : MeasurableSet P) (ρ : ℝ) :
    volume (boxSet d P ρ) = volume P * ENNReal.ofReal (2 * ρ) ^ d := by
  have h1 := lintegral_plane_mul_prod (d := d) (F := P.indicator 1) (g := (Icc (-ρ) ρ).indicator 1)
    (measurable_one.indicator hP) (measurable_one.indicator measurableSet_Icc)
  rw [lintegral_indicator_one hP, lintegral_indicator_one measurableSet_Icc, Real.volume_Icc,
    show ρ - -ρ = 2 * ρ by ring] at h1
  rw [← h1, ← lintegral_indicator_one (measurableSet_boxSet d hP ρ)]
  refine lintegral_congr fun x => ?_
  by_cases h2 : (x 0, x 1) ∈ P
  · by_cases h3 : ∀ i : Fin d, x i.succ.succ ∈ Icc (-ρ) ρ
    · rw [indicator_of_mem (show x ∈ boxSet d P ρ from ⟨h2, h3⟩), indicator_of_mem h2,
        Finset.prod_eq_one fun i _ => indicator_of_mem (h3 i) _]
      simp
    · obtain ⟨i, hi⟩ := not_forall.1 h3
      rw [indicator_of_notMem fun h : x ∈ boxSet d P ρ => h3 h.2,
        Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _), mul_zero]
  · rw [indicator_of_notMem fun h : x ∈ boxSet d P ρ => h2 h.1, indicator_of_notMem h2, zero_mul]

private theorem measurableSet_treeSet (m : ℕ) : MeasurableSet (treeSet m) := by
  have h : treeSet m = ⋃ e : Fin m → Bool, {x : ℝ × ℝ | x.1 ∈ Icc (0 : ℝ) 1} ∩
      {x | x.2 - treeLine e x.1 ∈ Icc (0 : ℝ) ((1 / 2) ^ m)} := by
    ext x
    simp [treeSet]
  rw [h]
  refine MeasurableSet.iUnion fun e => ((isClosed_Icc.preimage continuous_fst).inter
    (isClosed_Icc.preimage (f := fun x : ℝ × ℝ => x.2 - treeLine e x.1) ?_)).measurableSet
  unfold treeLine
  fun_prop

private theorem half_pow_mul (m : ℕ) : (2 : ℝ) ^ m * (1 / 2) ^ m = 1 := by
  rw [← mul_pow]
  norm_num

private theorem two_pow_mul_ofReal (m : ℕ) {κ : ℝ} :
    (2 : ℝ≥0∞) ^ m * ENNReal.ofReal (κ / 2 ^ m) = ENNReal.ofReal κ := by
  rw [show (2 : ℝ≥0∞) ^ m = ENNReal.ofReal (2 ^ m) by rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat],
    ← ENNReal.ofReal_mul (by positivity), mul_div_cancel₀ _ (by positivity)]

/-- What a bound for `p > 2` would give for the tree of depth `m`. -/
private theorem tree_inequality (d : ℕ) {p : ℝ} (hp : 2 < p) {C : ℝ≥0}
    (hC : ∀ g : 𝓢(Space (d + 2), ℂ),
      eLpNorm (ballOp 0 g) (ENNReal.ofReal p) ≤ C * eLpNorm g (ENNReal.ofReal p))
    {φ : 𝓢(ℝ, ℂ)} (hφc : HasCompactSupport φ) (hφ : ∀ t, φ t ≠ 0 → t ∈ Icc (2 : ℝ) 3)
    (hφ1 : ∀ t, ‖φ t‖ ≤ 1) {c : ℝ} (hc : ∀ t ∈ Icc (0 : ℝ) 1, c ≤ ‖halfLine φ t‖) {m : ℕ} (hm : 0 < m) :
    ENNReal.ofReal c ^ 2 * ENNReal.ofReal (1 / 2) * ENNReal.ofReal (2 * 1) ^ d ≤
      C ^ 2 * (ENNReal.ofReal (5 / m) * ENNReal.ofReal (2 * 1) ^ d) ^ (1 - 2 / p) *
        (ENNReal.ofReal (2 * 2) ^ d) ^ (2 / p) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨χ, hχc, hχ1, hχe, hχ⟩ := exists_bump (1 / 2) (r := 1 / 4) (R := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨θ, hθc, hθ1, hθe, hθ⟩ := exists_bump 0 (r := 1) (R := 2) one_pos one_lt_two
  have hM : (0 : ℝ) < 2 ^ m := by positivity
  choose v r hr hv hvi using fun e : Fin m → Bool => exists_direction d (treeSlope e)
  choose f hf hHf using fun e : Fin m → Bool =>
    exists_tube (d := d) hφc hχc hθc hM (treeSlope e) (treeShift e) (hr e) (hvi e)
  have hline : ∀ (e : Fin m → Bool) (x : Space (d + 2)),
      x 1 - treeSlope e * x 0 + treeShift e = x 1 - treeLine e (x 0) := fun e x => by
    rw [treeLine]
    ring
  -- where `f e` lives
  have hsupp : ∀ e x, f e x ≠ 0 → x ∈ boxSet d (tubeSet (2 ^ m) (treeSlope e) (treeShift e) 2 3 0 1) 2 ∧
      0 < 2 ^ m * (x 1 - treeLine e (x 0)) ∧ 2 ^ m * (x 1 - treeLine e (x 0)) < 1 := by
    intro e x hx
    rw [hf] at hx
    have h1 := hφ _ (left_ne_zero_of_mul (left_ne_zero_of_mul hx))
    have h2 := abs_lt.1 (hχ _ (right_ne_zero_of_mul (left_ne_zero_of_mul hx)))
    have h3 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hx)
    refine ⟨⟨⟨h1, by constructor <;> linarith [h2.1, h2.2]⟩, fun i => ?_⟩, ?_, ?_⟩
    · have h4 := abs_lt.1 (hθ _ (h3 i (Finset.mem_univ i)))
      constructor <;> linarith [h4.1, h4.2]
    · rw [← hline]
      linarith [h2.1]
    · rw [← hline]
      linarith [h2.2]
  have hdisj : ∀ x e e', e ≠ e' → f e x = 0 ∨ f e' x = 0 := by
    intro x e e' hne
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    obtain ⟨⟨⟨h3, -⟩, -⟩, h4, h5⟩ := hsupp e x h1
    obtain ⟨-, h6, h7⟩ := hsupp e' x h2
    have h3' : 2 ≤ x 0 := h3.1
    have h8 := mul_le_mul_of_nonneg_left (treeLine_separated hm hne h3') hM.le
    rw [half_pow_mul] at h8
    have h10 : (2 : ℝ) ^ m * |treeLine e (x 0) - treeLine e' (x 0)| =
        |2 ^ m * (treeLine e (x 0) - treeLine e' (x 0))| := by rw [abs_mul, abs_of_pos hM]
    rw [h10] at h8
    have h9 : |(2 : ℝ) ^ m * (treeLine e (x 0) - treeLine e' (x 0))| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith
    linarith
  have hcard : (Finset.univ : Finset (Fin m → Bool)).card = 2 ^ m := by simp
  have key := sum_halfSpaceOp_le hp hC v hv f hdisj (measurableSet_boxSet d (measurableSet_treeSet m) 1)
  refine le_trans ?_ (key.trans ?_)
  · -- the left side
    have h1 : ∀ e, ENNReal.ofReal c ^ 2 * (ENNReal.ofReal ((3 / 4 - 1 / 4) / 2 ^ m) * ENNReal.ofReal (1 - 0) *
        ENNReal.ofReal (2 * 1) ^ d) ≤
        ∫⁻ x in boxSet d (treeSet m) 1, ‖halfSpaceOp (v e) (f e) x‖ₑ ^ 2 := by
      intro e
      have hms := measurableSet_boxSet d
        (measurableSet_tubeSet (2 ^ m) (treeSlope e) (treeShift e) 0 1 (1 / 4) (3 / 4)) 1
      rw [← volume_tubeSet hM (treeSlope e) (treeShift e), ← volume_boxSet d (measurableSet_tubeSet _ _ _ _ _ _ _),
        ← setLIntegral_const]
      have hsub : boxSet d (tubeSet (2 ^ m) (treeSlope e) (treeShift e) 0 1 (1 / 4) (3 / 4)) 1 ⊆
          boxSet d (treeSet m) 1 := by
        rintro x ⟨⟨h2, h3⟩, h4⟩
        have h5 : (2 : ℝ) ^ m * (x 1 - treeLine e (x 0)) ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
          rw [← hline]
          exact h3
        refine ⟨⟨h2, e, ?_, ?_⟩, h4⟩
        · have := h5.1
          by_contra h6
          have := mul_neg_of_pos_of_neg hM (not_le.1 h6)
          linarith
        · have h6 := h5.2
          rw [← mul_le_mul_iff_right₀ hM, half_pow_mul]
          linarith
      refine le_trans ?_ (lintegral_mono_set hsub)
      refine setLIntegral_mono' hms fun x hx => ?_
      obtain ⟨⟨h2, h3⟩, h4⟩ := hx
      have h5 : χ (2 ^ m * (x 1 - treeSlope e * x 0 + treeShift e)) = 1 :=
        hχe _ (abs_le.2 (by constructor <;> linarith [h3.1, h3.2]))
      have h6 : ∏ i : Fin d, θ (x i.succ.succ) = 1 := Finset.prod_eq_one fun i _ =>
        hθe _ (abs_le.2 (by constructor <;> linarith [(h4 i).1, (h4 i).2]))
      rw [hHf, h5, h6, mul_one, mul_one, ← ofReal_norm]
      gcongr
      exact hc _ h2
    calc _ = ∑ _e : Fin m → Bool, ENNReal.ofReal c ^ 2 * (ENNReal.ofReal ((3 / 4 - 1 / 4) / 2 ^ m) *
          ENNReal.ofReal (1 - 0) * ENNReal.ofReal (2 * 1) ^ d) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul, sub_zero, ENNReal.ofReal_one, mul_one, Nat.cast_pow,
            Nat.cast_ofNat, ← two_pow_mul_ofReal m (κ := 1 / 2), show (3 / 4 - 1 / 4 : ℝ) = 1 / 2 by norm_num]
          ring
      _ ≤ _ := Finset.sum_le_sum fun e _ => h1 e
  · -- the right side
    have h1 : ∀ e, ∫⁻ x, ‖f e x‖ₑ ^ p ≤ ENNReal.ofReal ((1 - 0) / 2 ^ m) * ENNReal.ofReal (3 - 2) *
        ENNReal.ofReal (2 * 2) ^ d := by
      intro e
      have hms := measurableSet_boxSet d
        (measurableSet_tubeSet (2 ^ m) (treeSlope e) (treeShift e) 2 3 0 1) 2
      rw [← volume_tubeSet hM (treeSlope e) (treeShift e), ← volume_boxSet d (measurableSet_tubeSet _ _ _ _ _ _ _),
        ← lintegral_indicator_one hms]
      refine lintegral_mono fun x => ?_
      by_cases hx : f e x = 0
      · rw [hx, enorm_zero, ENNReal.zero_rpow_of_pos hp0]
        exact bot_le
      · rw [indicator_of_mem (hsupp e x hx).1, Pi.one_apply]
        refine ENNReal.rpow_le_one ?_ hp0.le
        rw [← ofReal_norm, ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hf, norm_mul, norm_mul, norm_prod]
        exact (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          ((mul_le_of_le_one_left (norm_nonneg _) (hφ1 _)).trans (hχ1 _))).trans
          (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => hθ1 _)
    have h2 : ∑ e, ∫⁻ x, ‖f e x‖ₑ ^ p ≤ ENNReal.ofReal (2 * 2) ^ d := by
      refine (Finset.sum_le_sum fun e _ => h1 e).trans_eq ?_
      rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← mul_assoc,
        two_pow_mul_ofReal, sub_zero, show (3 - 2 : ℝ) = 1 by norm_num, ENNReal.ofReal_one, one_mul, one_mul]
    have h3 : volume (boxSet d (treeSet m) 1) ≤ ENNReal.ofReal (5 / m) * ENNReal.ofReal (2 * 1) ^ d := by
      rw [volume_boxSet d (measurableSet_treeSet m)]
      exact mul_le_mul_left (volume_treeSet_le hm) _
    have h4 : 0 ≤ 1 - 2 / p := by
      rw [sub_nonneg, div_le_one hp0]
      exact hp.le
    exact mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow h3 h4))
      (ENNReal.rpow_le_rpow h2 (by positivity))

/-- The case `p > 2`. -/
theorem ballOp_unbounded_gt_two (d : ℕ) {p : ℝ} (hp : 2 < p) :
    ¬ ∃ C : ℝ≥0, ∀ g : 𝓢(Space (d + 2), ℂ),
      eLpNorm (ballOp 0 g) (ENNReal.ofReal p) ≤ C * eLpNorm g (ENNReal.ofReal p) := by
  rintro ⟨C, hC⟩
  obtain ⟨φ, hφc, hφ, hφ1, c, hc0, hc⟩ := exists_halfLine_bump
  have hp0 : 0 < p := by linarith
  have hexp : 0 < 1 - 2 / p := by
    rw [sub_pos, div_lt_one hp0]
    exact hp
  have h1 : Tendsto (fun m : ℕ => C ^ 2 * (ENNReal.ofReal (5 / m) * ENNReal.ofReal (2 * 1) ^ d) ^ (1 - 2 / p) *
      (ENNReal.ofReal (2 * 2) ^ d) ^ (2 / p)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun m : ℕ => ENNReal.ofReal (5 / m) * ENNReal.ofReal (2 * 1) ^ d) atTop (𝓝 0) := by
      have h3 := ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat (5 : ℝ))
      rw [ENNReal.ofReal_zero] at h3
      simpa using ENNReal.Tendsto.mul_const h3
        (Or.inr (ENNReal.pow_ne_top ENNReal.ofReal_ne_top : ENNReal.ofReal (2 * 1) ^ d ≠ ⊤))
    have h4 := (ENNReal.continuous_rpow_const (y := 1 - 2 / p)).tendsto 0 |>.comp h2
    rw [ENNReal.zero_rpow_of_pos hexp] at h4
    have h5 := ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞) ^ 2) h4
      (Or.inr (ENNReal.pow_ne_top ENNReal.coe_ne_top))) (b := (ENNReal.ofReal (2 * 2) ^ d) ^ (2 / p))
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)))
    simpa [Function.comp_def] using h5
  have h6 := ge_of_tendsto h1 ((eventually_gt_atTop 0).mono fun m hm =>
    tree_inequality d hp hC hφc hφ hφ1 hc hm)
  have h7 : 0 < ENNReal.ofReal c ^ 2 * ENNReal.ofReal (1 / 2) * ENNReal.ofReal (2 * 1) ^ d := by
    have : 0 < ENNReal.ofReal c := ENNReal.ofReal_pos.2 hc0
    have h8 : 0 < ENNReal.ofReal (1 / 2) := ENNReal.ofReal_pos.2 (by norm_num)
    have h9 : 0 < ENNReal.ofReal (2 * 1) := ENNReal.ofReal_pos.2 (by norm_num)
    positivity
  exact absurd h6 (not_le.2 h7)

/-- **Fefferman's theorem**: for `n ≥ 2` and `p ≠ 2` the indicator function of the unit ball is not a
multiplier of `L^p(ℝ^n)`. -/
theorem ballMultiplierTheorem : BallMultiplierTheorem := by
  intro n hn p hp hp2 h
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, by omega⟩
  rcases lt_or_gt_of_ne hp2 with h2 | h2
  · obtain ⟨C, hC⟩ := h
    have hq : 2 < p / (p - 1) := by
      rw [lt_div_iff₀ (by linarith)]
      linarith
    refine ballOp_unbounded_gt_two d hq ⟨C, fun g => ballOp_dual_bound (by linarith) (fun f => ?_) g⟩
    have e : p / (p - 1) / (p / (p - 1) - 1) = p := by
      have h3 : p - 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [e]
    exact hC f
  · exact ballOp_unbounded_gt_two d h2 h

end ConeMultiplier
