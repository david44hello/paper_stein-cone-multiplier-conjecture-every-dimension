/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Upper.JoinTime
public import ConeMultiplier.Many.ShellsLtTwoRect

/-!
# A function with decay `|x|^{-d}` on a wedge is not in `L^p` for `p d ≤ n + 1`
-/

@[expose] public section

namespace ConeMultiplier.WedgeAux

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.Wave
open scoped ENNReal NNReal Pointwise

variable {n : ℕ}

/-- `∫_{|x| ≥ R} |x|^{-q} dx = ∞` for `q ≤ n`. -/
theorem lintegral_tail_eq_top (hn : 1 ≤ n) {q R : ℝ} (hq : q ≤ n) (hR : 1 ≤ R) :
    ∫⁻ x : Space n, ENNReal.ofReal ((Ici R).indicator (fun r => r ^ (-q)) ‖x‖) = ∞ := by
  by_contra h
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set F : ℝ → ℝ := (Ici R).indicator (fun r => r ^ (-q)) with hF
  have hm : Measurable F := (measurable_id.pow_const (-q)).indicator measurableSet_Ici
  have h0 : ∀ r, 0 ≤ F r := fun r =>
    indicator_nonneg (fun s hs => Real.rpow_nonneg (by linarith [mem_Ici.1 hs]) _) r
  have h1 : Integrable (fun x : Space n => F ‖x‖) := by
    refine ⟨(hm.comp measurable_norm).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x => h0 _)]
    exact lt_top_iff_ne_top.2 h
  have h2 := (integrable_fun_norm_addHaar (volume : Measure (Space n)) (f := F)).1 h1
  rw [finrank_euclideanSpace, Fintype.card_fin] at h2
  refine not_integrableOn_Ioi_inv (a := R) ?_
  refine Integrable.mono' (h2.mono_set (Ioi_subset_Ioi (by linarith)))
    measurable_inv.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_)
  have hr : R < r := hr
  have hr0 : 0 < r := by linarith
  have h3 : F r = r ^ (-q) := indicator_of_mem (mem_Ici.2 hr.le) _
  rw [Real.norm_of_nonneg (by positivity), h3, smul_eq_mul, ← Real.rpow_natCast,
    ← Real.rpow_add hr0, ← Real.rpow_neg_one, Nat.cast_sub hn]
  refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
  push_cast
  linarith

/-- The wedge `|x| ≥ R`, `-a₁|x| ≤ t ≤ -a₀|x|`. -/
def wedge (n : ℕ) (R a₀ a₁ : ℝ) : Set (Spacetime n) :=
  {z | R ≤ spatialNorm z ∧ -(a₁ * spatialNorm z) ≤ temporal z ∧ temporal z ≤ -(a₀ * spatialNorm z)}

theorem continuous_spatialNorm : Continuous (spatialNorm : Spacetime n → ℝ) := by
  unfold spatialNorm
  fun_prop

theorem continuous_temporal : Continuous (temporal : Spacetime n → ℝ) := by
  unfold temporal
  fun_prop

theorem measurableSet_wedge (R a₀ a₁ : ℝ) : MeasurableSet (wedge n R a₀ a₁) := by
  have h1 := (continuous_spatialNorm (n := n)).measurable
  have h2 := (continuous_temporal (n := n)).measurable
  exact (measurableSet_le measurable_const h1).inter
    ((measurableSet_le (h1.const_mul a₁).neg h2).inter (measurableSet_le h2 (h1.const_mul a₀).neg))

/-- The integral of `|x|^{-pd}` over the wedge, first over `t`. -/
theorem lintegral_wedge_slice {p c d R a₀ a₁ : ℝ} (hc : 0 < c) (hR : 1 ≤ R)
    (ha : a₀ < a₁) (x : Space n) :
    ∫⁻ t : ℝ, (wedge n R a₀ a₁).indicator
        (fun z => ENNReal.ofReal (c * spatialNorm z ^ (-d)) ^ p) (joinTime x t) =
      ENNReal.ofReal (c ^ p * (a₁ - a₀)) *
        ENNReal.ofReal ((Ici R).indicator (fun r => r ^ (-(p * d - 1))) ‖x‖) := by
  by_cases hx : R ≤ ‖x‖
  · have hx0 : 0 < ‖x‖ := by linarith
    have h1 : ∀ t : ℝ, (wedge n R a₀ a₁).indicator
        (fun z => ENNReal.ofReal (c * spatialNorm z ^ (-d)) ^ p) (joinTime x t) =
        (Icc (-(a₁ * ‖x‖)) (-(a₀ * ‖x‖))).indicator
          (fun _ => ENNReal.ofReal (c * ‖x‖ ^ (-d)) ^ p) t := by
      intro t
      simp only [indicator, wedge, mem_ofPred_eq, WaveRep.spatialNorm_joinTime,
        WaveRep.temporal_joinTime, hx, true_and, mem_Icc]
    simp only [h1]
    rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc,
      indicator_of_mem (mem_Ici.2 hx), ENNReal.ofReal_rpow_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (by linarith))]
    congr 1
    have h2 : ‖x‖ ^ (-(p * d - 1)) = (‖x‖ ^ (-d)) ^ p * ‖x‖ := by
      rw [← Real.rpow_mul hx0.le, ← Real.rpow_add_one hx0.ne']
      congr 1
      ring
    rw [h2, Real.mul_rpow hc.le (by positivity)]
    ring
  · have h1 : ∀ t : ℝ, (wedge n R a₀ a₁).indicator
        (fun z => ENNReal.ofReal (c * spatialNorm z ^ (-d)) ^ p) (joinTime x t) = 0 := by
      intro t
      refine indicator_of_notMem (fun h => hx ?_) _
      have h2 := h.1
      rwa [WaveRep.spatialNorm_joinTime] at h2
    simp only [h1, lintegral_zero]
    rw [indicator_of_notMem (by simpa using hx)]
    simp

/-- A function that is at least `c |x|^{-d}` on the wedge is not in `L^p` if `p d ≤ n + 1`. -/
theorem lintegral_eq_top_of_wedge (hn : 1 ≤ n) {p c d R a₀ a₁ : ℝ} (hp : 0 < p) (hc : 0 < c)
    (hR : 1 ≤ R) (ha : a₀ < a₁) (hd : p * d ≤ n + 1) {G : Spacetime n → ℝ≥0∞}
    (hG : ∀ (x : Space n) (t : ℝ), R ≤ ‖x‖ → -(a₁ * ‖x‖) ≤ t → t ≤ -(a₀ * ‖x‖) →
      ENNReal.ofReal (c * ‖x‖ ^ (-d)) ≤ G (joinTime x t)) :
    ∫⁻ z, G z ^ p = ∞ := by
  rw [← top_le_iff]
  have hm : Measurable ((wedge n R a₀ a₁).indicator
      (fun z => ENNReal.ofReal (c * spatialNorm z ^ (-d)) ^ p)) :=
    (((continuous_spatialNorm.measurable.pow_const (-d)).const_mul c).ennreal_ofReal.pow_const
      p).indicator (measurableSet_wedge R a₀ a₁)
  have h1 : ∫⁻ z, (wedge n R a₀ a₁).indicator
      (fun z => ENNReal.ofReal (c * spatialNorm z ^ (-d)) ^ p) z = ∞ := by
    rw [lintegral_joinTime hm]
    simp only [lintegral_wedge_slice hc hR ha]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_tail_eq_top hn (by linarith) hR, ENNReal.mul_top]
    have h2 : 0 < c ^ p * (a₁ - a₀) := mul_pos (by positivity) (by linarith)
    simpa using h2
  rw [← h1]
  refine lintegral_mono fun z => ?_
  by_cases hz : z ∈ wedge n R a₀ a₁
  · rw [indicator_of_mem hz]
    refine ENNReal.rpow_le_rpow ?_ hp.le
    have h2 := hG (spatial z) (temporal z)
    rw [ShellsLt.norm_spatial, ShellsLt.joinTime_spatial] at h2
    exact h2 hz.1 hz.2.1 hz.2.2
  · rw [indicator_of_notMem hz]
    exact zero_le

/-- A function that is at least `c |x|^{-d}` on the wedge is not in weak `L^p` if `p d < n + 1`. -/
theorem weakNorm_eq_top_of_wedge (hn : 1 ≤ n) {p c d R a₀ a₁ : ℝ} (hp : 0 < p) (hc : 0 < c)
    (hR : 1 ≤ R) (ha : a₀ < a₁) (hd0 : 0 < d) (hd : p * d < n + 1) {G : Spacetime n → ℝ≥0∞}
    (hG : ∀ (x : Space n) (t : ℝ), R ≤ ‖x‖ → -(a₁ * ‖x‖) ≤ t → t ≤ -(a₀ * ‖x‖) →
      ENNReal.ofReal (c * ‖x‖ ^ (-d)) ≤ G (joinTime x t)) :
    weakNorm p G = ∞ := by
  by_contra hne
  -- a ball in the wedge between `|x| = 1` and `|x| = 2`
  have hs := continuous_spatialNorm (n := n)
  have ht := continuous_temporal (n := n)
  have hopen : IsOpen {z : Spacetime n | 1 < spatialNorm z ∧ spatialNorm z < 2 ∧
      -(a₁ * spatialNorm z) < temporal z ∧ temporal z < -(a₀ * spatialNorm z)} :=
    (isOpen_lt continuous_const hs).inter ((isOpen_lt hs continuous_const).inter
      ((isOpen_lt (hs.const_mul a₁).neg ht).inter (isOpen_lt ht (hs.const_mul a₀).neg)))
  have hmem : joinTime (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (3 / 2 : ℝ)) (-((a₀ + a₁) / 2 * (3 / 2))) ∈
      {z : Spacetime n | 1 < spatialNorm z ∧ spatialNorm z < 2 ∧
        -(a₁ * spatialNorm z) < temporal z ∧ temporal z < -(a₀ * spatialNorm z)} := by
    have h1 : ‖EuclideanSpace.single (⟨0, hn⟩ : Fin n) (3 / 2 : ℝ)‖ = 3 / 2 := by
      rw [PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]
    simp only [mem_ofPred_eq, WaveRep.spatialNorm_joinTime, WaveRep.temporal_joinTime, h1]
    refine ⟨by norm_num, by norm_num, by linarith, by linarith⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen _ hmem
  set B := Metric.ball (joinTime (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (3 / 2 : ℝ))
    (-((a₀ + a₁) / 2 * (3 / 2)))) ε with hB
  set V : ℝ := (volume B).toReal with hV
  have hV0 : 0 < V := ENNReal.toReal_pos (Metric.measure_ball_pos volume _ hε).ne' measure_ball_lt_top.ne
  -- the test at the height `α` on the ball dilated by `r`
  have key : ∀ r : ℝ, R ≤ r → c / 2 * (2 * r) ^ (-d) * (r ^ (n + 1) * V) ^ (1 / p) ≤ (weakNorm p G).toReal := by
    intro r hr
    have hr0 : 0 < r := by linarith
    have hα : 0 ≤ c / 2 * (2 * r) ^ (-d) := by positivity
    have hsub : r • B ⊆ {z | (((c / 2 * (2 * r) ^ (-d)).toNNReal : ℝ≥0) : ℝ≥0∞) < G z} := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨h1, h2, h3, h4⟩ := hball hz
      have h5 : ‖spatial (r • z)‖ = r * spatialNorm z := by
        have h9 : ∑ i : Fin n, (r • z) i.castSucc ^ 2 = r ^ 2 * ∑ i : Fin n, z i.castSucc ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [PiLp.smul_apply, smul_eq_mul, mul_pow]
        rw [ShellsLt.norm_spatial, spatialNorm, h9, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr0.le, spatialNorm]
      have h6 := hG (spatial (r • z)) (temporal (r • z))
      rw [ShellsLt.joinTime_spatial, h5, show temporal (r • z) = r * temporal z from rfl] at h6
      refine lt_of_lt_of_le ?_ (h6 (by nlinarith) (by nlinarith) (by nlinarith))
      change ENNReal.ofReal _ < _
      have h7 : (2 * r) ^ (-d) ≤ (r * spatialNorm z) ^ (-d) :=
        Real.rpow_le_rpow_of_nonpos (by nlinarith) (by nlinarith) (by linarith)
      have h8 : 0 < (2 * r) ^ (-d) := by positivity
      exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hc (h8.trans_le h7))).2 (by nlinarith)
    have h1 : ENNReal.ofReal (c / 2 * (2 * r) ^ (-d)) * volume (r • B) ^ (1 / p) ≤ weakNorm p G := by
      refine le_trans ?_ (le_iSup (fun β : ℝ≥0 => (β : ℝ≥0∞) * volume {z | (β : ℝ≥0∞) < G z} ^ (1 / p))
        (c / 2 * (2 * r) ^ (-d)).toNNReal)
      exact mul_le_mul_right (ENNReal.rpow_le_rpow (measure_mono hsub) (by positivity)) _
    have h2 := ENNReal.toReal_mono hne h1
    rw [Measure.addHaar_smul, finrank_euclideanSpace, Fintype.card_fin, abs_of_pos (by positivity),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hα, ← ENNReal.toReal_rpow, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ← hV] at h2
    exact h2
  -- the left side grows like a positive power of `r`
  have he : 0 < ((n : ℝ) + 1) / p - d := by
    rw [sub_pos, lt_div_iff₀ hp]
    linarith
  set κ : ℝ := c / 2 * 2 ^ (-d) * V ^ (1 / p) with hκ
  have hκ0 : 0 < κ := by positivity
  obtain ⟨r, hr1, hr2⟩ := ((eventually_ge_atTop R).and
    ((tendsto_rpow_atTop he).eventually_gt_atTop ((weakNorm p G).toReal / κ))).exists
  have hr0 : 0 < r := by linarith
  have h1 := key r hr1
  have h2 : c / 2 * (2 * r) ^ (-d) * (r ^ (n + 1) * V) ^ (1 / p) = κ * r ^ (((n : ℝ) + 1) / p - d) := by
    rw [Real.mul_rpow two_pos.le hr0.le, Real.mul_rpow (by positivity) hV0.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hr0.le, sub_eq_add_neg, Real.rpow_add hr0, hκ]
    push_cast
    rw [mul_one_div]
    ring
  rw [h2] at h1
  rw [div_lt_iff₀ hκ0] at hr2
  linarith

end ConeMultiplier.WedgeAux
