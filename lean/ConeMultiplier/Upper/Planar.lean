/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib

/-!
# The planar averaging estimate (Lemma 2.1), for positive operators

The averages `∫∫ (1+|u|/R)^{-4} (1+|t-v+ua|)^{-4} G(u,v) du dv` over neighbourhoods of the lines
`v = t + ua`, `1 ≤ a ≤ 2`: the supremum over `a` loses one logarithm of `R` for every `p ≥ 2`.
For `p = 2` this is Schur's test for `A A*`; for `p > 2` it follows from `p = 2` by Jensen's
inequality, because the operators are positive.
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

/-- The weight `(1 + |x|)^{-m}`. -/
noncomputable def decay (m : ℕ) (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (((1 + |x|) ^ m)⁻¹)

theorem measurable_decay (m : ℕ) : Measurable (decay m) := by
  unfold decay
  exact ENNReal.measurable_ofReal.comp
    (((measurable_const.add measurable_id.abs).pow_const m).inv)

theorem decay_le_one (m : ℕ) (x : ℝ) : decay m x ≤ 1 := by
  rw [decay, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [abs_nonneg x])))

theorem decay_neg (m : ℕ) (x : ℝ) : decay m (-x) = decay m x := by rw [decay, abs_neg, decay]

theorem lintegral_decay_two : ∫⁻ x, decay 2 x ≠ ∞ := by
  have h := finite_integral_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)
  refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun x => ?_) h)
  rw [decay, Real.norm_eq_abs, Real.rpow_neg (by positivity)]
  norm_cast

theorem lintegral_scale {f : ℝ → ℝ≥0∞} (hf : Measurable f) {a : ℝ} (ha : a ≠ 0) (c : ℝ) :
    ENNReal.ofReal |a| * ∫⁻ x, f (c + a * x) = ∫⁻ x, f x := by
  have h := Real.smul_map_volume_mul_left ha
  have h1 : Measurable fun y => f (c + y) := hf.comp (measurable_const_add c)
  calc ENNReal.ofReal |a| * ∫⁻ x, f (c + a * x)
      = ENNReal.ofReal |a| * ∫⁻ y, f (c + y) ∂(Measure.map (a * ·) volume) := by
        rw [lintegral_map h1 (measurable_const_mul a)]
    _ = ∫⁻ y, f (c + y) ∂(ENNReal.ofReal |a| • Measure.map (a * ·) volume) := by
        rw [lintegral_smul_measure, smul_eq_mul]
    _ = ∫⁻ y, f (c + y) := by rw [h]
    _ = _ := lintegral_add_left_eq_self f c

theorem lintegral_decay_div {R : ℝ} (hR : 0 < R) (m : ℕ) :
    ∫⁻ x, decay m (x / R) = ENNReal.ofReal R * ∫⁻ x, decay m x := by
  have h := lintegral_scale (measurable_decay m) (inv_ne_zero hR.ne') 0
  rw [← h, ← mul_assoc, abs_of_pos (inv_pos.2 hR), ← ENNReal.ofReal_mul hR.le,
    mul_inv_cancel₀ hR.ne', ENNReal.ofReal_one, one_mul]
  refine lintegral_congr fun x => ?_
  rw [zero_add, div_eq_inv_mul]

private theorem mul_inv_le {x y c z : ℝ} (hx : 0 < x) (hz : 0 < z) (h : y * z ≤ c * x) :
    x⁻¹ * y ≤ c * z⁻¹ := by
  rw [inv_mul_eq_div, ← div_eq_mul_inv, div_le_div_iff₀ hx hz]
  exact h

/-- The kernel of `A A*`. -/
theorem kernel_bound {R r b : ℝ} (hR : 1 ≤ R) (hb : |b| ≤ 1) :
    ∫⁻ u, decay 4 (u / R) * decay 2 (r + u * b) ≤
      14 * (ENNReal.ofReal R * ∫⁻ x, decay 2 x) * (decay 2 r + decay 1 r * decay 1 (r / R)) := by
  have hR0 : 0 < R := by linarith
  set I := ∫⁻ x, decay 2 x with hI
  have h42 : ∀ x, decay 4 x ≤ decay 2 x := fun x => by
    refine ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity) ?_)
    exact pow_le_pow_right₀ (by linarith [abs_nonneg x]) (by norm_num)
  have hnear : ∀ u, |u * b| ≤ |r| / 2 → decay 2 (r + u * b) ≤ 4 * decay 2 r := by
    intro u hu
    rw [decay, decay, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : |r| / 2 ≤ |r + u * b| := by
      have := abs_sub_abs_le_abs_sub r (-(u * b))
      rw [abs_neg, sub_neg_eq_add] at this
      linarith
    have h2 : (1 + |r|) ^ 2 ≤ 4 * (1 + |r + u * b|) ^ 2 := by nlinarith [abs_nonneg r]
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  rcases eq_or_ne b 0 with rfl | hb0
  · calc ∫⁻ u, decay 4 (u / R) * decay 2 (r + u * 0)
        ≤ ∫⁻ u, decay 2 (u / R) * (4 * decay 2 r) :=
          lintegral_mono fun u => mul_le_mul' (h42 _)
            (hnear u (by rw [mul_zero, abs_zero]; positivity))
      _ = ENNReal.ofReal R * I * (4 * decay 2 r) := by
          rw [lintegral_mul_const _ (show Measurable fun u : ℝ => decay 2 (u / R) from
            (measurable_decay 2).comp (measurable_id.div_const R)), lintegral_decay_div hR0]
      _ ≤ _ := by
          rw [show ENNReal.ofReal R * I * (4 * decay 2 r) =
            4 * (ENNReal.ofReal R * I) * decay 2 r by ring]
          gcongr
          · norm_num
          · exact le_self_add
  have hb1 : 0 < |b| := abs_pos.2 hb0
  set y : ℝ := |r| / (2 * |b| * R) with hy
  have hy0 : 0 ≤ y := by positivity
  have hpt : ∀ u, decay 4 (u / R) * decay 2 (r + u * b) ≤
      decay 2 (u / R) * (4 * decay 2 r) +
        ENNReal.ofReal (((1 + y) ^ 2)⁻¹) * (decay 2 (u / R) * decay 2 (r + u * b)) := by
    intro u
    rcases le_or_gt |u * b| (|r| / 2) with hu | hu
    · exact (mul_le_mul' (h42 _) (hnear u hu)).trans le_self_add
    · refine le_trans ?_ le_add_self
      rw [← mul_assoc]
      refine mul_le_mul_left ?_ _
      rw [decay, decay, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : y ≤ |u / R| := by
        rw [hy, abs_div, abs_of_pos hR0, div_le_div_iff₀ (by positivity) hR0]
        rw [abs_mul] at hu
        nlinarith
      rw [← mul_inv]
      refine inv_anti₀ (by positivity) ?_
      calc (1 + y) ^ 2 * (1 + |u / R|) ^ 2 ≤ (1 + |u / R|) ^ 2 * (1 + |u / R|) ^ 2 := by gcongr
        _ = (1 + |u / R|) ^ 4 := by ring
  have hm1 : Measurable fun u : ℝ => decay 2 (u / R) :=
    (measurable_decay 2).comp (measurable_id.div_const R)
  have hm2 : Measurable fun u : ℝ => decay 2 (r + u * b) :=
    (measurable_decay 2).comp (measurable_const.add (measurable_id.mul_const b))
  -- the two bounds for the integral of the second part
  have hJ1 : ∫⁻ u, decay 2 (u / R) * decay 2 (r + u * b) ≤ ENNReal.ofReal R * I := by
    rw [hI, ← lintegral_decay_div hR0]
    exact lintegral_mono fun u => mul_le_of_le_one_right' (decay_le_one 2 _)
  have hJ2 : ∫⁻ u, decay 2 (u / R) * decay 2 (r + u * b) ≤ ENNReal.ofReal |b|⁻¹ * I := by
    have h1 := lintegral_scale (measurable_decay 2) hb0 r
    have h2 : ENNReal.ofReal |b|⁻¹ * I = ∫⁻ u, decay 2 (r + b * u) := by
      rw [hI, ← h1, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hb1.ne',
        ENNReal.ofReal_one, one_mul]
    rw [h2]
    refine lintegral_mono fun u => ?_
    rw [mul_comm b u]
    exact mul_le_of_le_one_left' (decay_le_one 2 _)
  have hJ : ENNReal.ofReal (((1 + y) ^ 2)⁻¹) * ∫⁻ u, decay 2 (u / R) * decay 2 (r + u * b) ≤
      14 * (ENNReal.ofReal R * I) * (decay 1 r * decay 1 (r / R)) := by
    have h1 : ∫⁻ u, decay 2 (u / R) * decay 2 (r + u * b) ≤
        ENNReal.ofReal (min R |b|⁻¹) * I := by
      rcases le_total R |b|⁻¹ with h | h
      · rw [min_eq_left h]; exact hJ1
      · rw [min_eq_right h]; exact hJ2
    have hz : (0 : ℝ) ≤ |r| := abs_nonneg r
    have h2 : ENNReal.ofReal (((1 + y) ^ 2)⁻¹) * ENNReal.ofReal (min R |b|⁻¹) ≤
        14 * ENNReal.ofReal R * (decay 1 r * decay 1 (r / R)) := by
      rw [decay, decay, show (14 : ℝ≥0∞) = ENNReal.ofReal 14 by simp,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [pow_one, pow_one, ← mul_inv, abs_div, abs_of_pos hR0]
      refine mul_inv_le (by positivity) (by positivity) ?_
      set X : ℝ := |b|⁻¹ with hX
      have hX1 : 1 ≤ X := (one_le_inv₀ hb1).2 hb
      have hyX : 2 * R * y = |r| * X := by
        rw [hy, hX]
        field_simp
      have hmin1 : min R X ≤ R := min_le_left _ _
      have hmin2 : min R X ≤ X := min_le_right _ _
      have hmin0 : 0 ≤ min R X := le_min hR0.le (by linarith)
      have e1 : min R X * |r| ≤ 2 * R * y := by rw [hyX]; nlinarith
      have e2 : min R X * (|r| / R) ≤ 2 * R * y := by
        have : min R X * (|r| / R) ≤ R * (|r| / R) := mul_le_mul_of_nonneg_right hmin1 (by positivity)
        rw [mul_div_cancel₀ _ hR0.ne'] at this
        rw [hyX]
        nlinarith
      have e3 : min R X * |r| * (|r| / R) ≤ 4 * R * y ^ 2 := by
        have h3 : 4 * R * y ^ 2 = (|r| * X) * (|r| * X) / R := by
          rw [← hyX]
          field_simp
          ring
        have h4 : min R X * |r| ≤ X * |r| := mul_le_mul_of_nonneg_right hmin2 hz
        have h5 : |r| ≤ |r| * X := le_mul_of_one_le_right hz hX1
        rw [h3, ← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ hR0.le
        calc min R X * |r| * |r| ≤ X * |r| * |r| := mul_le_mul_of_nonneg_right h4 hz
          _ ≤ X * |r| * (|r| * X) := mul_le_mul_of_nonneg_left h5 (by positivity)
          _ = _ := by ring
      nlinarith [mul_nonneg hR0.le hy0, mul_nonneg hR0.le (sq_nonneg y)]
    calc _ ≤ ENNReal.ofReal (((1 + y) ^ 2)⁻¹) * (ENNReal.ofReal (min R |b|⁻¹) * I) := by gcongr
      _ = ENNReal.ofReal (((1 + y) ^ 2)⁻¹) * ENNReal.ofReal (min R |b|⁻¹) * I := by ring
      _ ≤ 14 * ENNReal.ofReal R * (decay 1 r * decay 1 (r / R)) * I := by gcongr
      _ = _ := by ring
  calc ∫⁻ u, decay 4 (u / R) * decay 2 (r + u * b)
      ≤ ∫⁻ u, (decay 2 (u / R) * (4 * decay 2 r) +
        ENNReal.ofReal (((1 + y) ^ 2)⁻¹) * (decay 2 (u / R) * decay 2 (r + u * b))) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal R * I * (4 * decay 2 r) +
        ENNReal.ofReal (((1 + y) ^ 2)⁻¹) * ∫⁻ u, decay 2 (u / R) * decay 2 (r + u * b) := by
        rw [lintegral_add_left (hm1.mul_const _), lintegral_mul_const _ hm1,
          lintegral_decay_div hR0, lintegral_const_mul _ (show Measurable fun u : ℝ =>
            decay 2 (u / R) * decay 2 (r + u * b) from hm1.mul hm2)]
    _ ≤ 14 * (ENNReal.ofReal R * I) * decay 2 r +
        14 * (ENNReal.ofReal R * I) * (decay 1 r * decay 1 (r / R)) := by
        refine add_le_add ?_ hJ
        rw [show ENNReal.ofReal R * I * (4 * decay 2 r) =
          4 * (ENNReal.ofReal R * I) * decay 2 r by ring]
        gcongr
        norm_num
    _ = _ := by rw [mul_add]

/-- The integral of the majorant is logarithmic. -/
theorem lintegral_log_kernel {R : ℝ} (hR : 1 ≤ R) :
    ∫⁻ r, decay 1 r * decay 1 (r / R) ≤
      2 * ENNReal.ofReal (Real.log (1 + R)) + 2 * ∫⁻ x, decay 2 x := by
  have hR0 : 0 < R := by linarith
  set g : ℝ → ℝ≥0∞ := (Icc 0 R).indicator fun x => ENNReal.ofReal (1 + x)⁻¹ with hg
  have hgm : Measurable g := by
    refine Measurable.indicator ?_ measurableSet_Icc
    exact ENNReal.measurable_ofReal.comp ((measurable_const.add measurable_id).inv)
  have hgi : ∫⁻ x, g x = ENNReal.ofReal (Real.log (1 + R)) := by
    have h1 : ContinuousOn (fun x : ℝ => (1 + x)⁻¹) (Icc 0 R) :=
      ContinuousOn.inv₀ (by fun_prop) fun x hx => by linarith [hx.1]
    rw [hg, lintegral_indicator measurableSet_Icc,
      ← ofReal_integral_eq_lintegral_ofReal h1.integrableOn_Icc
        ((ae_restrict_mem measurableSet_Icc).mono fun x hx => by
          have := hx.1
          simp only [Pi.zero_apply]
          positivity),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR0.le]
    congr 1
    rw [intervalIntegral.integral_comp_add_left (fun x => x⁻¹) 1, add_zero,
      integral_inv_of_pos one_pos (by linarith), div_one]
  have hneg : ∫⁻ x, g (-x) = ∫⁻ x, g x := by
    have h1 := lintegral_scale hgm (a := -1) (by norm_num) 0
    rw [abs_neg, abs_one, ENNReal.ofReal_one, one_mul] at h1
    rw [← h1]
    exact lintegral_congr fun x => by rw [zero_add, neg_one_mul]
  have hpt : ∀ r, decay 1 r * decay 1 (r / R) ≤
      g r + g (-r) + ENNReal.ofReal (2 / R) * decay 2 (r / R) := by
    intro r
    rcases le_or_gt |r| R with h | h
    · refine le_trans ?_ le_self_add
      refine (mul_le_of_le_one_right' (decay_le_one 1 _)).trans ?_
      rcases le_total 0 r with h0 | h0
      · refine le_trans ?_ le_self_add
        rw [abs_of_nonneg h0] at h
        rw [hg, indicator_of_mem (show r ∈ Icc 0 R from ⟨h0, h⟩), decay, pow_one, abs_of_nonneg h0]
      · refine le_trans ?_ le_add_self
        rw [abs_of_nonpos h0] at h
        rw [hg, indicator_of_mem (show -r ∈ Icc 0 R from ⟨by linarith, h⟩), decay, pow_one,
          abs_of_nonpos h0]
    · refine le_trans ?_ le_add_self
      rw [decay, decay, decay, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [pow_one, pow_one, abs_div, abs_of_pos hR0]
      have h1 : R * (1 + |r| / R) = R + |r| := by field_simp
      have h2 : (0 : ℝ) < 1 + |r| / R := by positivity
      rw [← mul_inv, ← one_div, ← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
  have hm : Measurable fun x : ℝ => decay 2 (x / R) :=
    (measurable_decay 2).comp (measurable_id.div_const R)
  calc ∫⁻ r, decay 1 r * decay 1 (r / R)
      ≤ ∫⁻ r, (g r + g (-r) + ENNReal.ofReal (2 / R) * decay 2 (r / R)) := lintegral_mono hpt
    _ = (∫⁻ x, g x) + (∫⁻ x, g x) + ENNReal.ofReal (2 / R) * (ENNReal.ofReal R * ∫⁻ x, decay 2 x) := by
        rw [lintegral_add_left (show Measurable fun x => g x + g (-x) from
          hgm.add (hgm.comp measurable_neg)), lintegral_add_left hgm, hneg,
          lintegral_const_mul _ hm, lintegral_decay_div hR0]
    _ = _ := by
        rw [hgi, ← mul_assoc (ENNReal.ofReal (2 / R)), ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hR0.ne',
          two_mul (ENNReal.ofReal (Real.log (1 + R)))]
        simp

theorem pair_bound (x y : ℝ) : decay 4 x * decay 4 y ≤ decay 2 (x - y) * decay 2 x := by
  rw [decay, decay, decay, decay, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_inv, ← mul_inv]
  refine inv_anti₀ (by positivity) ?_
  have h1 : 1 + |x - y| ≤ (1 + |x|) * (1 + |y|) := by
    nlinarith [abs_sub x y, abs_nonneg x, abs_nonneg y, mul_nonneg (abs_nonneg x) (abs_nonneg y)]
  calc (1 + |x - y|) ^ 2 * (1 + |x|) ^ 2 ≤ ((1 + |x|) * (1 + |y|)) ^ 2 * (1 + |x|) ^ 2 := by gcongr
    _ = (1 + |x|) ^ 4 * (1 + |y|) ^ 2 := by ring
    _ ≤ (1 + |x|) ^ 4 * (1 + |y|) ^ 4 := by
        gcongr
        · linarith [abs_nonneg y]
        · norm_num

/-- The measure `(1 + |u|/R)^{-4} du dv`. -/
noncomputable def planarMeasure (R : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity fun z => decay 4 (z.1 / R)

theorem measurable_planar_weight (R : ℝ) : Measurable fun z : ℝ × ℝ => decay 4 (z.1 / R) :=
  (measurable_decay 4).comp (measurable_fst.div_const R)

theorem lintegral_planarMeasure (R : ℝ) {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂planarMeasure R = ∫⁻ z, decay 4 (z.1 / R) * f z :=
  lintegral_withDensity_eq_lintegral_mul _ (measurable_planar_weight R) hf

/-- The average of `G` over a neighbourhood of the line `v = t + u a`. -/
noncomputable def lineAverage (R a : ℝ) (G : ℝ × ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ z, decay 4 (t - z.2 + z.1 * a) * G z ∂planarMeasure R

theorem measurable_line_weight (a : ℝ) :
    Measurable fun q : ℝ × (ℝ × ℝ) => decay 4 (q.1 - q.2.2 + q.2.1 * a) :=
  (measurable_decay 4).comp (by fun_prop)

instance (R : ℝ) : SFinite (planarMeasure R) := by unfold planarMeasure; infer_instance

theorem measurable_lineAverage (R a : ℝ) {G : ℝ × ℝ → ℝ≥0∞} (hG : Measurable G) :
    Measurable (lineAverage R a G) :=
  Measurable.lintegral_prod_right' (f := fun q : ℝ × (ℝ × ℝ) =>
    decay 4 (q.1 - q.2.2 + q.2.1 * a) * G q.2)
    ((measurable_line_weight a).mul (hG.comp measurable_snd))

theorem lintegral_shift (c : ℝ) : ∫⁻ v, decay 2 (c - v) = ∫⁻ x, decay 2 x := by
  have h1 := lintegral_scale (measurable_decay 2) (a := -1) (by norm_num) c
  rw [abs_neg, abs_one, ENNReal.ofReal_one, one_mul] at h1
  rw [← h1]
  exact lintegral_congr fun x => by rw [neg_one_mul, ← sub_eq_add_neg]

/-- The kernel of `A A*` for two apertures. -/
theorem planar_pair {R a b t s : ℝ} (hR : 1 ≤ R) (hab : |a - b| ≤ 1) :
    ∫⁻ z, decay 4 (t - z.2 + z.1 * a) * decay 4 (s - z.2 + z.1 * b) ∂planarMeasure R ≤
      14 * (ENNReal.ofReal R * ∫⁻ x, decay 2 x) * (∫⁻ x, decay 2 x) *
        (decay 2 (t - s) + decay 1 (t - s) * decay 1 ((t - s) / R)) := by
  have hm : ∀ a t : ℝ, Measurable fun z : ℝ × ℝ => decay 4 (t - z.2 + z.1 * a) := fun a t =>
    (measurable_decay 4).comp (by fun_prop)
  rw [lintegral_planarMeasure R (show Measurable fun z : ℝ × ℝ =>
    decay 4 (t - z.2 + z.1 * a) * decay 4 (s - z.2 + z.1 * b) from (hm a t).mul (hm b s)), Measure.volume_eq_prod,
    lintegral_prod _ (show Measurable fun z : ℝ × ℝ => decay 4 (z.1 / R) *
      (decay 4 (t - z.2 + z.1 * a) * decay 4 (s - z.2 + z.1 * b)) from
        (measurable_planar_weight R).mul ((hm a t).mul (hm b s))).aemeasurable]
  set I := ∫⁻ x, decay 2 x with hI
  calc ∫⁻ u, ∫⁻ v, decay 4 (u / R) * (decay 4 (t - v + u * a) * decay 4 (s - v + u * b))
      ≤ ∫⁻ u, decay 4 (u / R) * decay 2 (t - s + u * (a - b)) * I := by
        refine lintegral_mono fun u => ?_
        have hm2 : Measurable fun v : ℝ => decay 2 (t + u * a - v) :=
          (measurable_decay 2).comp (by fun_prop)
        calc ∫⁻ v, decay 4 (u / R) * (decay 4 (t - v + u * a) * decay 4 (s - v + u * b))
            ≤ ∫⁻ v, decay 4 (u / R) * decay 2 (t - s + u * (a - b)) * decay 2 (t + u * a - v) := by
              refine lintegral_mono fun v => ?_
              rw [mul_assoc]
              refine mul_le_mul_right ((pair_bound _ _).trans_eq ?_) _
              congr 2 <;> ring
          _ = _ := by rw [lintegral_const_mul _ hm2, lintegral_shift]
    _ = (∫⁻ u, decay 4 (u / R) * decay 2 (t - s + u * (a - b))) * I :=
        lintegral_mul_const _ (((measurable_decay 4).comp (by fun_prop)).mul
          ((measurable_decay 2).comp (by fun_prop)))
    _ ≤ 14 * (ENNReal.ofReal R * I) * (decay 2 (t - s) + decay 1 (t - s) * decay 1 ((t - s) / R)) *
        I := mul_le_mul_left (kernel_bound hR hab) I
    _ = _ := by ring

/-- A measurable choice of the largest of finitely many functions, written with weights. -/
theorem exists_weights {ι X : Type*} [MeasurableSpace X] (A : Finset ι) (P : ι → X → ℝ≥0∞)
    (hP : ∀ i, Measurable (P i)) {H : X → ℝ≥0∞} (hH : Measurable H) :
    ∃ h : ι → X → ℝ≥0∞, (∀ i, Measurable (h i)) ∧ (∀ t, ∑ i ∈ A, h i t ≤ H t) ∧
      ∀ t, H t * ⨆ i ∈ A, P i t ≤ ∑ i ∈ A, h i t * P i t := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ _ => 0, fun _ => measurable_const, by simp, by simp⟩
  | insert b A hbA ih =>
    obtain ⟨h, h1, h2, h3⟩ := ih
    have hS : Measurable fun t => ⨆ i ∈ A, P i t :=
      Measurable.biSup A A.countable_toSet fun i _ => hP i
    set E : Set X := {t | ⨆ i ∈ A, P i t ≤ P b t} with hE
    have hEm : MeasurableSet E := measurableSet_le hS (hP b)
    refine ⟨fun i => if i = b then E.indicator H else Eᶜ.indicator (h i), fun i => ?_, fun t => ?_,
      fun t => ?_⟩
    · dsimp only
      split_ifs
      · exact hH.indicator hEm
      · exact (h1 i).indicator hEm.compl
    · rw [Finset.sum_insert hbA]
      simp only [ite_true]
      have h4 : ∑ i ∈ A, (if i = b then E.indicator H else Eᶜ.indicator (h i)) t =
          ∑ i ∈ A, Eᶜ.indicator (h i) t :=
        Finset.sum_congr rfl fun i hi => by rw [ite_eq_right (ne_of_mem_of_not_mem hi hbA)]
      rw [h4]
      by_cases ht : t ∈ E
      · simp [ht]
      · simpa [ht] using h2 t
    · rw [Finset.sum_insert hbA, Finset.iSup_insert]
      simp only [ite_true]
      have h4 : ∑ i ∈ A, (if i = b then E.indicator H else Eᶜ.indicator (h i)) t * P i t =
          ∑ i ∈ A, Eᶜ.indicator (h i) t * P i t :=
        Finset.sum_congr rfl fun i hi => by rw [ite_eq_right (ne_of_mem_of_not_mem hi hbA)]
      rw [h4]
      by_cases ht : t ∈ E
      · rw [sup_eq_left.2 (show ⨆ i ∈ A, P i t ≤ P b t from ht)]
        simp [ht]
      · rw [sup_eq_right.2 (not_le.1 ht).le]
        simpa [ht] using h3 t

theorem lintegral_cauchy_schwarz {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, f x * g x ∂μ) ^ 2 ≤ (∫⁻ x, f x ^ 2 ∂μ) * ∫⁻ x, g x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf.aemeasurable
    hg.aemeasurable
  have h2 := pow_le_pow_left' h 2
  refine h2.trans_eq ?_
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul]
  norm_num

/-- The planar estimate for `p = 2`. -/
theorem planar_two {R : ℝ} (hR : 1 ≤ R) (A : Finset ℝ) (hA : ∀ a ∈ A, a ∈ Icc (1 : ℝ) 2)
    {G : ℝ × ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ t, (⨆ a ∈ A, lineAverage R a G t) ^ 2 ≤
      14 * (ENNReal.ofReal R * ∫⁻ x, decay 2 x) * (∫⁻ x, decay 2 x) *
        ((∫⁻ x, decay 2 x) + (2 * ENNReal.ofReal (Real.log (1 + R)) + 2 * ∫⁻ x, decay 2 x)) *
          ∫⁻ z, G z ^ 2 ∂planarMeasure R := by
  set I := ∫⁻ x, decay 2 x with hI
  set c : ℝ≥0∞ := 14 * (ENNReal.ofReal R * I) * I with hc
  set k : ℝ → ℝ≥0∞ := fun r => c * (decay 2 r + decay 1 r * decay 1 (r / R)) with hk
  have hkm0 : Measurable fun r : ℝ => decay 2 r + decay 1 r * decay 1 (r / R) :=
    (measurable_decay 2).add ((measurable_decay 1).mul
      ((measurable_decay 1).comp (measurable_id.div_const R)))
  have hkm : Measurable k := hkm0.const_mul c
  have hkneg : ∀ r, k (-r) = k r := fun r => by
    simp only [hk, neg_div, decay_neg]
  set J : ℝ≥0∞ := c * (I + (2 * ENNReal.ofReal (Real.log (1 + R)) + 2 * I)) with hJ
  have hkJ : ∫⁻ r, k r ≤ J := by
    rw [hk, lintegral_const_mul _ hkm0, lintegral_add_left (measurable_decay 2)]
    exact mul_le_mul_right (add_le_add_right (lintegral_log_kernel hR) _) _
  have hkJ' : ∀ t, ∫⁻ s, k (t - s) ≤ J := fun t => by
    have h1 := lintegral_scale hkm (a := -1) (by norm_num) t
    rw [abs_neg, abs_one, ENNReal.ofReal_one, one_mul] at h1
    refine le_trans (le_of_eq ?_) hkJ
    rw [← h1]
    exact lintegral_congr fun x => by rw [neg_one_mul, ← sub_eq_add_neg]
  set N : ℝ → ℝ≥0∞ := fun t => ⨆ a ∈ A, lineAverage R a G t with hN
  have hPm : ∀ a, Measurable (lineAverage R a G) := fun a => measurable_lineAverage R a hG
  have hNm : Measurable N := Measurable.biSup A A.countable_toSet fun a _ => hPm a
  set Y := ∫⁻ z, G z ^ 2 ∂planarMeasure R with hY
  -- the bound for a bounded function with bounded support below `N`
  have key : ∀ H : ℝ → ℝ≥0∞, Measurable H → (∀ t, H t ≤ N t) → ∫⁻ t, H t ^ 2 ≠ ∞ →
      ∫⁻ t, H t ^ 2 ≤ J * Y := by
    intro H hH hHN hfin
    obtain ⟨h, h1, h2, h3⟩ := exists_weights A (fun a => lineAverage R a G) hPm hH
    set Φ : ℝ × ℝ → ℝ≥0∞ := fun z => ∑ a ∈ A, ∫⁻ t : ℝ, h a t * decay 4 (t - z.2 + z.1 * a) with hΦ
    have hjoint : ∀ a, Measurable fun q : (ℝ × ℝ) × ℝ =>
        h a q.2 * decay 4 (q.2 - q.1.2 + q.1.1 * a) := fun a =>
      ((h1 a).comp measurable_snd).mul ((measurable_decay 4).comp (by fun_prop))
    have hΦm : Measurable Φ := Finset.measurable_sum A fun a _ =>
      Measurable.lintegral_prod_right' (hjoint a)
    have e1 : ∫⁻ t, H t ^ 2 ≤ ∫⁻ z, G z * Φ z ∂planarMeasure R := by
      calc ∫⁻ t, H t ^ 2 ≤ ∫⁻ t, ∑ a ∈ A, h a t * lineAverage R a G t :=
            lintegral_mono fun t => by
              rw [sq]
              exact (mul_le_mul_right (hHN t) _).trans (h3 t)
        _ = ∑ a ∈ A, ∫⁻ t, h a t * lineAverage R a G t :=
            lintegral_finsetSum A fun a _ => (h1 a).mul (hPm a)
        _ = ∑ a ∈ A, ∫⁻ z, (G z * ∫⁻ t : ℝ, h a t * decay 4 (t - z.2 + z.1 * a)) ∂planarMeasure R := by
            refine Finset.sum_congr rfl fun a _ => ?_
            have hjm : Measurable fun q : ℝ × (ℝ × ℝ) =>
                h a q.1 * (decay 4 (q.1 - q.2.2 + q.2.1 * a) * G q.2) :=
              ((h1 a).comp measurable_fst).mul
                ((measurable_line_weight a).mul (hG.comp measurable_snd))
            calc ∫⁻ t, h a t * lineAverage R a G t
                = ∫⁻ t, ∫⁻ z, h a t * (decay 4 (t - z.2 + z.1 * a) * G z) ∂planarMeasure R := by
                  refine lintegral_congr fun t => ?_
                  rw [lineAverage, lintegral_const_mul]
                  exact ((measurable_decay 4).comp (by fun_prop)).mul hG
              _ = ∫⁻ z, (∫⁻ t : ℝ, h a t * (decay 4 (t - z.2 + z.1 * a) * G z)) ∂planarMeasure R :=
                  lintegral_lintegral_swap hjm.aemeasurable
              _ = _ := by
                  refine lintegral_congr fun z => ?_
                  rw [← lintegral_const_mul _ (show Measurable fun t =>
                    h a t * decay 4 (t - z.2 + z.1 * a) from
                      (h1 a).mul ((measurable_decay 4).comp (by fun_prop)))]
                  exact lintegral_congr fun t => by ring
        _ = ∫⁻ z, G z * Φ z ∂planarMeasure R := by
            have m0 : ∀ a ∈ A, Measurable fun z : ℝ × ℝ =>
                G z * ∫⁻ t : ℝ, h a t * decay 4 (t - z.2 + z.1 * a) := fun a _ =>
              hG.mul (Measurable.lintegral_prod_right' (hjoint a))
            rw [← lintegral_finsetSum A m0]
            exact lintegral_congr fun z => by rw [hΦ, Finset.mul_sum]
    have e2 : ∫⁻ z, Φ z ^ 2 ∂planarMeasure R ≤ J * ∫⁻ t, H t ^ 2 := by
      calc ∫⁻ z, Φ z ^ 2 ∂planarMeasure R
          = ∑ a ∈ A, ∑ b ∈ A, ∫⁻ t : ℝ, ∫⁻ s : ℝ, h a t * h b s *
              ∫⁻ z : ℝ × ℝ, decay 4 (t - z.2 + z.1 * a) * decay 4 (s - z.2 + z.1 * b) ∂planarMeasure R := by
            have e3 : ∀ z, Φ z ^ 2 = ∑ a ∈ A, ∑ b ∈ A, ∫⁻ t : ℝ, ∫⁻ s : ℝ,
                h a t * h b s * (decay 4 (t - z.2 + z.1 * a) * decay 4 (s - z.2 + z.1 * b)) := by
              intro z
              rw [sq, hΦ, Finset.sum_mul_sum]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              have m1 : ∀ a, Measurable fun t => h a t * decay 4 (t - z.2 + z.1 * a) := fun a =>
                (h1 a).mul ((measurable_decay 4).comp (by fun_prop))
              rw [← lintegral_mul_const _ (m1 a)]
              refine lintegral_congr fun t => ?_
              rw [← lintegral_const_mul _ (m1 b)]
              exact lintegral_congr fun s => by ring
            have m4 : ∀ a b, Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) => h a q.2.1 * h b q.2.2 *
                (decay 4 (q.2.1 - q.1.2 + q.1.1 * a) * decay 4 (q.2.2 - q.1.2 + q.1.1 * b)) :=
              fun a b => (((h1 a).comp (by fun_prop)).mul ((h1 b).comp (by fun_prop))).mul
                (((measurable_decay 4).comp (by fun_prop)).mul
                  ((measurable_decay 4).comp (by fun_prop)))
            have e5 : ∀ (a b : ℝ) (z : ℝ × ℝ), ∫⁻ t : ℝ, ∫⁻ s : ℝ, h a t * h b s *
                (decay 4 (t - z.2 + z.1 * a) * decay 4 (s - z.2 + z.1 * b)) =
                ∫⁻ q : ℝ × ℝ, h a q.1 * h b q.2 *
                (decay 4 (q.1 - z.2 + z.1 * a) * decay 4 (q.2 - z.2 + z.1 * b)) := fun a b z => by
              rw [Measure.volume_eq_prod, lintegral_prod]
              exact ((m4 a b).comp (measurable_const.prodMk measurable_id)).aemeasurable
            simp only [e3, e5]
            rw [lintegral_finsetSum A fun a _ => Finset.measurable_sum A fun b _ =>
              Measurable.lintegral_prod_right' (m4 a b)]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [lintegral_finsetSum A fun b _ => Measurable.lintegral_prod_right' (m4 a b)]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [lintegral_lintegral_swap (m4 a b).aemeasurable]
            have e6 : ∀ q : ℝ × ℝ, ∫⁻ z : ℝ × ℝ, h a q.1 * h b q.2 *
                (decay 4 (q.1 - z.2 + z.1 * a) * decay 4 (q.2 - z.2 + z.1 * b)) ∂planarMeasure R =
                h a q.1 * h b q.2 * ∫⁻ z : ℝ × ℝ,
                decay 4 (q.1 - z.2 + z.1 * a) * decay 4 (q.2 - z.2 + z.1 * b) ∂planarMeasure R :=
              fun q => lintegral_const_mul _ (((measurable_decay 4).comp (by fun_prop)).mul
                  ((measurable_decay 4).comp (by fun_prop)))
            have m7 : Measurable fun q : ℝ × ℝ => ∫⁻ z : ℝ × ℝ, h a q.1 * h b q.2 *
                (decay 4 (q.1 - z.2 + z.1 * a) * decay 4 (q.2 - z.2 + z.1 * b)) ∂planarMeasure R :=
              Measurable.lintegral_prod_right' (f := fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
                h a q.1.1 * h b q.1.2 * (decay 4 (q.1.1 - q.2.2 + q.2.1 * a) *
                  decay 4 (q.1.2 - q.2.2 + q.2.1 * b))) ((m4 a b).comp measurable_swap)
            rw [Measure.volume_eq_prod, lintegral_prod _ m7.aemeasurable]
            exact lintegral_congr fun t => lintegral_congr fun s => e6 (t, s)
        _ ≤ ∑ a ∈ A, ∑ b ∈ A, ∫⁻ t, ∫⁻ s, h a t * h b s * k (t - s) := by
            refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
            refine lintegral_mono fun t => lintegral_mono fun s => ?_
            refine mul_le_mul_right (planar_pair hR ?_) _
            have h4 := hA a ha
            have h5 := hA b hb
            exact abs_le.2 ⟨by linarith [h4.1, h5.2], by linarith [h4.2, h5.1]⟩
        _ = ∫⁻ t, ∫⁻ s, (∑ a ∈ A, h a t) * (∑ b ∈ A, h b s) * k (t - s) := by
            have m5 : ∀ a b, Measurable fun q : ℝ × ℝ => h a q.1 * h b q.2 * k (q.1 - q.2) :=
              fun a b => (((h1 a).comp measurable_fst).mul ((h1 b).comp measurable_snd)).mul
                (hkm.comp (by fun_prop))
            have m6 : ∀ a b, Measurable fun t => ∫⁻ s, h a t * h b s * k (t - s) := fun a b =>
              Measurable.lintegral_prod_right' (m5 a b)
            rw [← Finset.sum_congr rfl fun a _ => lintegral_finsetSum A fun b _ => m6 a b,
              ← lintegral_finsetSum A fun a _ => Finset.measurable_sum A fun b _ => m6 a b]
            refine lintegral_congr fun t => ?_
            have m8 : ∀ a b, Measurable fun s => h a t * h b s * k (t - s) := fun a b =>
              (m5 a b).comp (measurable_const.prodMk measurable_id)
            rw [← Finset.sum_congr rfl fun a _ => lintegral_finsetSum A fun b _ => m8 a b,
              ← lintegral_finsetSum A fun a _ => Finset.measurable_sum A fun b _ => m8 a b]
            refine lintegral_congr fun s => ?_
            rw [Finset.sum_mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_mul]
        _ ≤ ∫⁻ t, ∫⁻ s, H t * H s * k (t - s) :=
            lintegral_mono fun t => lintegral_mono fun s =>
              mul_le_mul_left (mul_le_mul' (h2 t) (h2 s)) _
        _ ≤ J * ∫⁻ t, H t ^ 2 := by
            have m9 : Measurable fun q : ℝ × ℝ => H q.1 ^ 2 * k (q.1 - q.2) :=
              ((hH.comp measurable_fst).pow_const 2).mul (hkm.comp (by fun_prop))
            have m10 : Measurable fun q : ℝ × ℝ => H q.2 ^ 2 * k (q.1 - q.2) :=
              ((hH.comp measurable_snd).pow_const 2).mul (hkm.comp (by fun_prop))
            have e7 : ∀ x y : ℝ≥0∞, 2 * (x * y) ≤ x ^ 2 + y ^ 2 := fun x y => by
              rcases eq_or_ne x ∞ with rfl | hx
              · simp
              rcases eq_or_ne y ∞ with rfl | hy
              · simp
              lift x to ℝ≥0 using hx
              lift y to ℝ≥0 using hy
              norm_cast
              have := two_mul_le_add_sq (x : ℝ) y
              rw [← NNReal.coe_le_coe]
              push_cast
              linarith
            have e8 : ∫⁻ t, ∫⁻ s, H t ^ 2 * k (t - s) ≤ J * ∫⁻ t, H t ^ 2 := by
              calc _ = ∫⁻ t, H t ^ 2 * ∫⁻ s, k (t - s) := lintegral_congr fun t =>
                    lintegral_const_mul _ (hkm.comp (by fun_prop))
                _ ≤ ∫⁻ t, H t ^ 2 * J := lintegral_mono fun t => mul_le_mul_right (hkJ' t) _
                _ = _ := by rw [lintegral_mul_const _ (hH.pow_const 2), mul_comm]
            have e9 : ∫⁻ t, ∫⁻ s, H s ^ 2 * k (t - s) ≤ J * ∫⁻ t, H t ^ 2 := by
              rw [lintegral_lintegral_swap m10.aemeasurable]
              refine le_trans (le_of_eq ?_) e8
              refine lintegral_congr fun s => lintegral_congr fun t => ?_
              rw [← hkneg (s - t), neg_sub]
            have e10 : 2 * ∫⁻ t, ∫⁻ s, H t * H s * k (t - s) ≤ 2 * (J * ∫⁻ t, H t ^ 2) := by
              calc 2 * ∫⁻ t, ∫⁻ s, H t * H s * k (t - s)
                  = ∫⁻ t, ∫⁻ s, 2 * (H t * H s) * k (t - s) := by
                    have m11 : Measurable fun q : ℝ × ℝ => H q.1 * H q.2 * k (q.1 - q.2) :=
                      ((hH.comp measurable_fst).mul (hH.comp measurable_snd)).mul
                        (hkm.comp (by fun_prop))
                    rw [← lintegral_const_mul _ (Measurable.lintegral_prod_right' m11)]
                    refine lintegral_congr fun t => ?_
                    have m12 : Measurable fun s => H t * H s * k (t - s) :=
                      m11.comp (measurable_const.prodMk measurable_id)
                    change 2 * ∫⁻ s, H t * H s * k (t - s) = _
                    rw [← lintegral_const_mul _ m12]
                    exact lintegral_congr fun s => by ring
                _ ≤ ∫⁻ t, ∫⁻ s, (H t ^ 2 * k (t - s) + H s ^ 2 * k (t - s)) :=
                    lintegral_mono fun t => lintegral_mono fun s => by
                      rw [← add_mul]
                      exact mul_le_mul_left (e7 _ _) _
                _ = (∫⁻ t, ∫⁻ s, H t ^ 2 * k (t - s)) + ∫⁻ t, ∫⁻ s, H s ^ 2 * k (t - s) := by
                    rw [← lintegral_add_left (Measurable.lintegral_prod_right' m9)]
                    exact lintegral_congr fun t =>
                      lintegral_add_left (m9.comp (measurable_const.prodMk measurable_id)) _
                _ ≤ (J * ∫⁻ t, H t ^ 2) + J * ∫⁻ t, H t ^ 2 := add_le_add e8 e9
                _ = _ := by ring
            exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 e10
    -- conclusion
    rcases eq_or_ne (∫⁻ t, H t ^ 2) 0 with h0 | h0
    · rw [h0]; exact bot_le
    have e3 := lintegral_cauchy_schwarz (planarMeasure R) hG hΦm
    have e4 : (∫⁻ t, H t ^ 2) * ∫⁻ t, H t ^ 2 ≤ J * Y * ∫⁻ t, H t ^ 2 := by
      calc (∫⁻ t, H t ^ 2) * ∫⁻ t, H t ^ 2 = (∫⁻ t, H t ^ 2) ^ 2 := (sq _).symm
        _ ≤ (∫⁻ z, G z * Φ z ∂planarMeasure R) ^ 2 := pow_le_pow_left' e1 2
        _ ≤ Y * ∫⁻ z, Φ z ^ 2 ∂planarMeasure R := e3
        _ ≤ Y * (J * ∫⁻ t, H t ^ 2) := mul_le_mul_right e2 _
        _ = _ := by ring
    exact (ENNReal.mul_le_mul_iff_left h0 hfin).1 e4
  -- approximation of `N`
  set T : ℕ → ℝ → ℝ≥0∞ := fun m => (Icc (-(m : ℝ)) m).indicator fun t => min (N t) m with hT
  have hTm : ∀ m, Measurable (T m) := fun m =>
    (hNm.min measurable_const).indicator measurableSet_Icc
  have hTN : ∀ m t, T m t ≤ N t := fun m t => by
    simp only [hT, indicator]
    split_ifs
    · exact min_le_left _ _
    · exact bot_le
  have hTfin : ∀ m, ∫⁻ t, T m t ^ 2 ≠ ∞ := fun m => by
    have h1 : ∀ t, T m t ^ 2 ≤ (Icc (-(m : ℝ)) m).indicator (fun _ => (m : ℝ≥0∞) ^ 2) t := fun t => by
      simp only [hT, indicator]
      split_ifs
      · exact pow_le_pow_left' (min_le_right _ _) 2
      · simp
    refine ne_top_of_le_ne_top ?_ (lintegral_mono h1)
    rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
    exact ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  have hmono : Monotone fun m t => T m t ^ 2 := by
    intro m m' hmm t
    refine pow_le_pow_left' ?_ 2
    have h2 : (m : ℝ) ≤ m' := by exact_mod_cast hmm
    simp only [hT, indicator, mem_Icc]
    split_ifs with h3 h4
    · exact min_le_min le_rfl (by exact_mod_cast hmm)
    · exact absurd ⟨by linarith [h3.1], h3.2.trans h2⟩ h4
    · exact bot_le
    · exact le_rfl
  have hsup : ∀ t, N t ^ 2 ≤ ⨆ m, T m t ^ 2 := by
    intro t
    have h1 : Tendsto (fun m : ℕ => T m t) atTop (𝓝 (N t)) := by
      have h2 : Tendsto (fun m : ℕ => min (N t) (m : ℝ≥0∞)) atTop (𝓝 (min (N t) ∞)) :=
        tendsto_const_nhds.min ENNReal.tendsto_nat_nhds_top
      rw [min_eq_left le_top] at h2
      refine h2.congr' ?_
      obtain ⟨m₀, hm₀⟩ := exists_nat_ge |t|
      filter_upwards [eventually_ge_atTop m₀] with m hm
      have h3 : |t| ≤ m := hm₀.trans (by exact_mod_cast hm)
      simp only [hT, indicator, mem_Icc, abs_le.1 h3, and_self, ite_true]
    have h4 : Tendsto (fun m : ℕ => T m t ^ 2) atTop (𝓝 (N t ^ 2)) :=
      ((ENNReal.continuous_pow 2).tendsto _).comp h1
    refine le_of_tendsto h4 (Eventually.of_forall fun m => ?_)
    exact le_iSup (fun m => T m t ^ 2) m
  calc ∫⁻ t, N t ^ 2 ≤ ∫⁻ t, ⨆ m, T m t ^ 2 := lintegral_mono hsup
    _ = ⨆ m, ∫⁻ t, T m t ^ 2 := lintegral_iSup (fun m => (hTm m).pow_const 2) hmono
    _ ≤ J * Y := iSup_le fun m => key (T m) (hTm m) (hTN m) (hTfin m)

/-- Jensen's inequality for a measure of mass at most `c`. -/
theorem lintegral_jensen {X : Type*} [MeasurableSpace X] (μ : Measure X) {f : X → ℝ≥0∞}
    (hf : Measurable f) {c : ℝ≥0∞} (hc : μ univ ≤ c) {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ x, f x ∂μ) ^ q ≤ c ^ (q - 1) * ∫⁻ x, f x ^ q ∂μ := by
  rcases hq.eq_or_lt with rfl | hq1
  · simp
  have hq0 : 0 < q := by linarith
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (Real.HolderConjugate.conjExponent hq1)
    hf.aemeasurable (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at h
  have h2 := ENNReal.rpow_le_rpow h hq0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at h2
  refine h2.trans ?_
  rw [mul_comm]
  have h3 : 1 / Real.conjExponent q * q = q - 1 := by
    rw [Real.conjExponent]
    field_simp
  rw [h3]
  gcongr

theorem biSup_rpow {ι : Type*} (A : Finset ι) (x : ι → ℝ≥0∞) {q : ℝ} (hq : 0 < q) :
    (⨆ i ∈ A, x i) ^ q = ⨆ i ∈ A, x i ^ q := by
  have h := (ENNReal.orderIsoRpow q hq).map_iSup₂ fun i (_ : i ∈ A) => x i
  simpa only [ENNReal.orderIsoRpow_apply] using h

/-- **The planar averaging estimate** (Lemma 2.1) for `p ≥ 2`, uniformly in the finite set of
apertures. -/
theorem planar_estimate {p : ℝ} (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ A : Finset ℝ, (∀ a ∈ A, a ∈ Icc (1 : ℝ) 2) →
      ∀ G : ℝ × ℝ → ℝ≥0∞, Measurable G →
        ∫⁻ t, (⨆ a ∈ A, lineAverage R a G t) ^ p ≤
          ENNReal.ofReal (C * R ^ (p - 1) * (1 + Real.log (1 + R))) *
            ∫⁻ z, G z ^ p ∂planarMeasure R := by
  set I := ∫⁻ x, decay 2 x with hI
  have hItop : I ≠ ∞ := lintegral_decay_two
  set i : ℝ := I.toReal with hi
  have hi0 : 0 ≤ i := ENNReal.toReal_nonneg
  have hIi : I = ENNReal.ofReal i := (ENNReal.ofReal_toReal hItop).symm
  set q : ℝ := p / 2 with hq
  have hq1 : 1 ≤ q := by rw [hq]; linarith
  have hq0 : 0 < q := by linarith
  refine ⟨(i * i) ^ (2 * (q - 1)) * (14 * i * i * (3 * i + 2)) + 1, by positivity,
    fun R hR A hA G hG => ?_⟩
  have hR0 : 0 < R := by linarith
  have hlog : 0 ≤ Real.log (1 + R) := Real.log_nonneg (by linarith)
  -- the total mass of the averages
  have hmass : ∀ a t, ∫⁻ z, decay 4 (t - z.2 + z.1 * a) ∂planarMeasure R ≤
      ENNReal.ofReal (R * (i * i)) := by
    intro a t
    have hm : Measurable fun z : ℝ × ℝ => decay 4 (t - z.2 + z.1 * a) :=
      (measurable_decay 4).comp (by fun_prop)
    have h42 : ∀ x, decay 4 x ≤ decay 2 x := fun x => by
      refine ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity) ?_)
      exact pow_le_pow_right₀ (by linarith [abs_nonneg x]) (by norm_num)
    rw [lintegral_planarMeasure R hm, Measure.volume_eq_prod,
      lintegral_prod _ (show Measurable fun z : ℝ × ℝ => decay 4 (z.1 / R) *
        decay 4 (t - z.2 + z.1 * a) from (measurable_planar_weight R).mul hm).aemeasurable]
    calc ∫⁻ u, ∫⁻ v, decay 4 (u / R) * decay 4 (t - v + u * a)
        ≤ ∫⁻ u, decay 2 (u / R) * I := by
          refine lintegral_mono fun u => ?_
          calc ∫⁻ v, decay 4 (u / R) * decay 4 (t - v + u * a)
              ≤ ∫⁻ v, decay 2 (u / R) * decay 2 (t + u * a - v) := lintegral_mono fun v => by
                rw [show t - v + u * a = t + u * a - v by ring]
                exact mul_le_mul' (h42 _) (h42 _)
            _ = _ := by
                rw [lintegral_const_mul _ (show Measurable fun v : ℝ => decay 2 (t + u * a - v) from
                  (measurable_decay 2).comp (by fun_prop)), lintegral_shift]
      _ = ENNReal.ofReal R * I * I := by
          rw [lintegral_mul_const _ (show Measurable fun u : ℝ => decay 2 (u / R) from
            (measurable_decay 2).comp (by fun_prop)), lintegral_decay_div hR0]
      _ = _ := by
          rw [hIi, ← ENNReal.ofReal_mul hR0.le, ← ENNReal.ofReal_mul (by positivity), mul_assoc]
  set c : ℝ≥0∞ := ENNReal.ofReal (R * (i * i)) with hc
  have hGq : Measurable fun z => G z ^ q := hG.pow_const q
  -- Jensen
  have hj : ∀ a t, lineAverage R a G t ^ q ≤ c ^ (q - 1) * lineAverage R a (fun z => G z ^ q) t := by
    intro a t
    have hm : Measurable fun z : ℝ × ℝ => decay 4 (t - z.2 + z.1 * a) :=
      (measurable_decay 4).comp (by fun_prop)
    have e1 : ∀ f : ℝ × ℝ → ℝ≥0∞, Measurable f → lineAverage R a f t =
        ∫⁻ z, f z ∂(planarMeasure R).withDensity fun z => decay 4 (t - z.2 + z.1 * a) :=
      fun f hf => (lintegral_withDensity_eq_lintegral_mul _ hm hf).symm
    rw [e1 G hG, e1 _ hGq]
    refine lintegral_jensen _ hG ?_ hq1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hmass a t
  have hstep : ∀ t, (⨆ a ∈ A, lineAverage R a G t) ^ p ≤
      (c ^ (q - 1)) ^ 2 * (⨆ a ∈ A, lineAverage R a (fun z => G z ^ q) t) ^ 2 := by
    intro t
    have h1 : (⨆ a ∈ A, lineAverage R a G t) ^ p = ((⨆ a ∈ A, lineAverage R a G t) ^ q) ^ 2 := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, hq]
      congr 1
      push_cast
      ring
    rw [h1, ← mul_pow, biSup_rpow A _ hq0]
    refine pow_le_pow_left' (iSup₂_le fun a ha => (hj a t).trans ?_) 2
    exact mul_le_mul_right (le_iSup₂ (f := fun (a : ℝ) (_ : a ∈ A) =>
      lineAverage R a (fun z => G z ^ q) t) a ha) _
  have hmeas : Measurable fun t => (⨆ a ∈ A, lineAverage R a (fun z => G z ^ q) t) ^ 2 :=
    (Measurable.biSup A A.countable_toSet fun a _ => measurable_lineAverage R a hGq).pow_const 2
  have hGp : ∀ z, (G z ^ q) ^ 2 = G z ^ p := fun z => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, hq]
    congr 1
    push_cast
    ring
  have h2 := planar_two hR A hA hGq
  simp only [hGp] at h2
  calc ∫⁻ t, (⨆ a ∈ A, lineAverage R a G t) ^ p
      ≤ ∫⁻ t, (c ^ (q - 1)) ^ 2 * (⨆ a ∈ A, lineAverage R a (fun z => G z ^ q) t) ^ 2 :=
        lintegral_mono hstep
    _ = (c ^ (q - 1)) ^ 2 * ∫⁻ t, (⨆ a ∈ A, lineAverage R a (fun z => G z ^ q) t) ^ 2 :=
        lintegral_const_mul _ hmeas
    _ ≤ (c ^ (q - 1)) ^ 2 * _ := mul_le_mul_right h2 _
    _ ≤ _ := by
        rw [← mul_assoc]
        refine mul_le_mul_left ?_ _
        rw [← hI, hIi, hc, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith),
          ← ENNReal.ofReal_pow (by positivity), show (14 : ℝ≥0∞) = ENNReal.ofReal 14 by simp,
          show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
        simp only [← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num),
          ← ENNReal.ofReal_mul hR0.le, ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 14 by norm_num)]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have e1 : ((R * (i * i)) ^ (q - 1)) ^ 2 = R ^ (p - 2) * (i * i) ^ (2 * (q - 1)) := by
          rw [Real.mul_rpow hR0.le (by positivity), mul_pow, ← Real.rpow_natCast,
            ← Real.rpow_natCast, ← Real.rpow_mul hR0.le, ← Real.rpow_mul (by positivity), hq]
          congr 2 <;> push_cast <;> ring
        have e2 : R ^ (p - 1) = R ^ (p - 2) * R := by
          rw [← Real.rpow_add_one hR0.ne']
          congr 1
          ring
        rw [e1, e2]
        have e3 : i + (2 * Real.log (1 + R) + 2 * i) ≤ (3 * i + 2) * (1 + Real.log (1 + R)) := by
          nlinarith [mul_nonneg hi0 hlog]
        have hP : 0 ≤ R ^ (p - 2) := Real.rpow_nonneg hR0.le _
        have hK : 0 ≤ (i * i) ^ (2 * (q - 1)) := Real.rpow_nonneg (by positivity) _
        calc R ^ (p - 2) * (i * i) ^ (2 * (q - 1)) *
              (14 * (R * i) * i * (i + (2 * Real.log (1 + R) + 2 * i)))
            ≤ R ^ (p - 2) * (i * i) ^ (2 * (q - 1)) *
              (14 * (R * i) * i * ((3 * i + 2) * (1 + Real.log (1 + R)))) := by gcongr
          _ = (i * i) ^ (2 * (q - 1)) * (14 * i * i * (3 * i + 2)) * (R ^ (p - 2) * R) *
              (1 + Real.log (1 + R)) := by ring
          _ ≤ _ := by
              gcongr
              linarith

end ConeMultiplier
