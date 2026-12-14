/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Core
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Planar `AA*` Schur Kernel Bounds, Logarithmic Row Integral, and Finite Schur Test (§2.2, Lemma 2.1)

Unconditional pure-Mathlib `v4.35.0` proof of `planar_schur_kernel_pointwise_and_row_bound`:
1. Small-slope regime (`L b ≤ h / 2`): `planarKernel L h b ≤ 16 (1 + h)^{-3}`.
2. Large-slope regime (`h / 2 < L b`): `planarKernel L h b ≤ min 2 (L b)^{-1} ≤ 4 (1 + h)^{-1}`.
3. Uniform piecewise majorant (`0 ≤ b ≤ 1`): `planarKernel L h b ≤ planarMajorant L h`.
4. Logarithmic row integral (`L ≥ 1`, `M ≥ 0`): `∫_0^M planarMajorant L h dh ≤ 40 log(2 + L)`.
5. Finite Schur test (`K ≥ 0`, row sum `≤ M₁`, col sum `≤ M₂`).
-/

@[expose] public section

namespace ConeMultiplier

open scoped BigOperators

/-! ### Private Helpers -/

private lemma inv_cube_pos_integral_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ y in a..b, ((1 + y) ^ 3)⁻¹) ≤ (1 / 2 : ℝ) * ((1 + a) ^ 2)⁻¹ - (1 / 2 : ℝ) * ((1 + b) ^ 2)⁻¹ := by
  have hderiv : ∀ y ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => -(1 / 2 : ℝ) * ((1 + x) ^ 2)⁻¹) (((1 + y) ^ 3)⁻¹) y := by
    intro y hy
    rw [Set.uIcc_of_le hab] at hy
    have h1y : 1 + y ≠ 0 := by linarith [hy.1]
    have hpow : HasDerivAt (fun x : ℝ => (1 + x) ^ 2) (2 * (1 + y)) y := by
      have hlin : HasDerivAt (fun x : ℝ => 1 + x) 1 y := (hasDerivAt_id y).const_add (1 : ℝ)
      convert hlin.pow 2 using 1
      ring
    have hinv : HasDerivAt (fun x : ℝ => ((1 + x) ^ 2)⁻¹) (-(2 * (1 + y)) / ((1 + y) ^ 2) ^ 2) y :=
      hpow.inv (pow_ne_zero 2 h1y)
    have hmul := hinv.const_mul (-(1 / 2 : ℝ))
    convert hmul using 1
    field_simp [h1y]
  have hint : IntervalIntegrable (fun y : ℝ => ((1 + y) ^ 3)⁻¹) MeasureTheory.volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.inv₀ ((continuousOn_const.add continuousOn_id).pow 3) ?_
    intro y hy
    rw [Set.uIcc_of_le hab] at hy
    exact pow_ne_zero 3 (by linarith [hy.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring_nf
  exact le_rfl

private lemma inv_abs_cube_integral_le_one (a b : ℝ) (hab : a ≤ b) :
    (∫ y in a..b, ((1 + |y|) ^ 3)⁻¹) ≤ 1 := by
  have hcont : Continuous (fun y : ℝ => ((1 + |y|) ^ 3)⁻¹) := by
    refine Continuous.inv₀ ((continuous_const.add continuous_abs).pow 3) ?_
    intro y
    exact pow_ne_zero 3 (by linarith [abs_nonneg y])
  have hpos_half : ∀ u v : ℝ, 0 ≤ u → u ≤ v → (∫ y in u..v, ((1 + |y|) ^ 3)⁻¹) ≤ 1 / 2 := by
    intro u v hu huv
    have heq : (∫ y in u..v, ((1 + |y|) ^ 3)⁻¹) = ∫ y in u..v, ((1 + y) ^ 3)⁻¹ := by
      refine intervalIntegral.integral_congr (fun y hy => ?_)
      rw [Set.uIcc_of_le huv] at hy
      rw [abs_of_nonneg (le_trans hu hy.1)]
    rw [heq]
    have hle := inv_cube_pos_integral_le hu huv
    have h1u : 1 ≤ (1 + u) ^ 2 := by nlinarith
    have h1v : 0 ≤ ((1 + v) ^ 2)⁻¹ := by positivity
    have hinv_le : ((1 + u) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1u
    linarith
  have hneg_half : ∀ u v : ℝ, u ≤ v → v ≤ 0 → (∫ y in u..v, ((1 + |y|) ^ 3)⁻¹) ≤ 1 / 2 := by
    intro u v huv hv
    have hcomp : (∫ y in u..v, ((1 + |y|) ^ 3)⁻¹) = ∫ y in (-v)..(-u), ((1 + |y|) ^ 3)⁻¹ := by
      have h := intervalIntegral.integral_comp_neg (a := u) (b := v) (f := fun y : ℝ => ((1 + |y|) ^ 3)⁻¹)
      simpa only [abs_neg] using h
    rw [hcomp]
    exact hpos_half (-v) (-u) (by linarith) (by linarith)
  by_cases ha : 0 ≤ a
  · exact le_trans (hpos_half a b ha hab) (by norm_num)
  · by_cases hb : b ≤ 0
    · exact le_trans (hneg_half a b hab hb) (by norm_num)
    · push Not at ha hb
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable a 0) (hcont.intervalIntegrable 0 b)]
      have h1 := hneg_half a 0 (le_of_lt ha) le_rfl
      have h2 := hpos_half 0 b le_rfl (le_of_lt hb)
      linarith

private lemma planarKernel_small_slope (L h b : ℝ)
    (hL : 1 ≤ L) (hh : 0 ≤ h) (hb : 0 ≤ b) (hslope : L * b ≤ h / 2) :
    planarKernel L h b ≤ 16 * ((1 + h) ^ 3)⁻¹ := by
  rw [planarKernel]
  have hLpos : 0 < L := by linarith
  have hcont : Continuous (fun u : ℝ => ((1 + |h - u * b|) ^ 3)⁻¹) := by
    refine Continuous.inv₀ ((continuous_const.add (continuous_const.sub (continuous_id.mul continuous_const)).abs).pow 3) ?_
    intro u
    exact pow_ne_zero 3 (by linarith [abs_nonneg (h - u * b)])
  have hmono : (∫ u in (-L)..L, ((1 + |h - u * b|) ^ 3)⁻¹) ≤
      ∫ _u in (-L)..L, 8 * ((1 + h) ^ 3)⁻¹ := by
    refine intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable _ _)
      intervalIntegrable_const (fun u hu => ?_)
    have habs_u : |u| ≤ L := abs_le.mpr hu
    have hub : |u * b| ≤ h / 2 := by
      rw [abs_mul, abs_of_nonneg hb]
      exact le_trans (mul_le_mul_of_nonneg_right habs_u hb) hslope
    have hdiff : h / 2 ≤ |h - u * b| := by
      have htri := abs_sub_abs_le_abs_sub h (u * b)
      rw [abs_of_nonneg hh] at htri
      linarith
    have hbase : (1 + h) / 2 ≤ 1 + |h - u * b| := by linarith
    have hbase_pos : 0 < (1 + h) / 2 := by linarith
    have hpow : ((1 + h) / 2) ^ 3 ≤ (1 + |h - u * b|) ^ 3 :=
      pow_le_pow_left₀ (le_of_lt hbase_pos) hbase 3
    have hinv : ((1 + |h - u * b|) ^ 3)⁻¹ ≤ (((1 + h) / 2) ^ 3)⁻¹ :=
      inv_anti₀ (pow_pos hbase_pos 3) hpow
    calc
      ((1 + |h - u * b|) ^ 3)⁻¹ ≤ (((1 + h) / 2) ^ 3)⁻¹ := hinv
      _ = 8 * ((1 + h) ^ 3)⁻¹ := by
        rw [div_pow, inv_div]
        norm_num
        ring
  have hconst_int : (∫ _u in (-L)..L, (8 : ℝ) * ((1 + h) ^ 3)⁻¹) =
      2 * L * (8 * ((1 + h) ^ 3)⁻¹) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hconst_int] at hmono
  calc
    L⁻¹ * ∫ u in (-L)..L, ((1 + |h - u * b|) ^ 3)⁻¹
        ≤ L⁻¹ * (2 * L * (8 * ((1 + h) ^ 3)⁻¹)) :=
          mul_le_mul_of_nonneg_left hmono (le_of_lt (inv_pos.mpr hLpos))
    _ = 16 * ((1 + h) ^ 3)⁻¹ := by field_simp [ne_of_gt hLpos]; ring

private lemma planarKernel_large_slope (L h b : ℝ)
    (hL : 1 ≤ L) (hh : 0 ≤ h) (hb : 0 < b) (hslope : h / 2 < L * b) :
    planarKernel L h b ≤ min 2 (L * b)⁻¹ ∧ min 2 (L * b)⁻¹ ≤ 4 * (1 + h)⁻¹ := by
  have hLpos : 0 < L := by linarith
  have hcont : Continuous (fun u : ℝ => ((1 + |h - u * b|) ^ 3)⁻¹) := by
    refine Continuous.inv₀ ((continuous_const.add (continuous_const.sub (continuous_id.mul continuous_const)).abs).pow 3) ?_
    intro u
    exact pow_ne_zero 3 (by linarith [abs_nonneg (h - u * b)])
  refine ⟨le_min ?_ ?_, ?_⟩
  · rw [planarKernel]
    have hle1 : (∫ u in (-L)..L, ((1 + |h - u * b|) ^ 3)⁻¹) ≤ ∫ _u in (-L)..L, (1 : ℝ) := by
      refine intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable _ _)
        intervalIntegrable_const (fun u _ => ?_)
      have h1 : 1 ≤ (1 + |h - u * b|) ^ 3 := by
        have h0 : 1 ≤ 1 + |h - u * b| := by linarith [abs_nonneg (h - u * b)]
        exact one_le_pow₀ h0
      exact inv_le_one_of_one_le₀ h1
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle1
    calc
      L⁻¹ * ∫ u in (-L)..L, ((1 + |h - u * b|) ^ 3)⁻¹ ≤ L⁻¹ * (L - -L) :=
        mul_le_mul_of_nonneg_left hle1 (le_of_lt (inv_pos.mpr hLpos))
      _ = 2 := by field_simp [ne_of_gt hLpos]; ring
  · rw [planarKernel]
    have hsub : (∫ u in (-L)..L, ((1 + |h - u * b|) ^ 3)⁻¹) =
        b⁻¹ * ∫ y in (h - L * b)..(h + L * b), ((1 + |y|) ^ 3)⁻¹ := by
      have h1 : (fun u : ℝ => ((1 + |h - u * b|) ^ 3)⁻¹) =
          (fun u : ℝ => ((1 + |(-b) * u + h|) ^ 3)⁻¹) := by
        funext u
        have hlin : h - u * b = (-b) * u + h := by ring
        rw [hlin]
      rw [h1]
      have hcomp := intervalIntegral.integral_comp_mul_add
        (f := fun y : ℝ => ((1 + |y|) ^ 3)⁻¹) (a := -L) (b := L) (c := -b) (d := h)
        (neg_ne_zero.mpr (ne_of_gt hb))
      rw [hcomp]
      have hneg_swap : (-b)⁻¹ • ∫ y in ((-b) * (-L) + h)..((-b) * L + h), ((1 + |y|) ^ 3)⁻¹ =
          b⁻¹ * ∫ y in (h - L * b)..(h + L * b), ((1 + |y|) ^ 3)⁻¹ := by
        rw [show (-b) * (-L) + h = h + L * b by ring,
          show (-b) * L + h = h - L * b by ring,
          intervalIntegral.integral_symm (h + L * b) (h - L * b), smul_eq_mul, inv_neg]
        ring
      exact hneg_swap
    rw [hsub]
    have hint1 : (∫ y in (h - L * b)..(h + L * b), ((1 + |y|) ^ 3)⁻¹) ≤ 1 :=
      inv_abs_cube_integral_le_one (h - L * b) (h + L * b) (by nlinarith)
    calc
      L⁻¹ * (b⁻¹ * ∫ y in (h - L * b)..(h + L * b), ((1 + |y|) ^ 3)⁻¹)
          ≤ L⁻¹ * (b⁻¹ * 1) := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt (inv_pos.mpr hLpos))
            exact mul_le_mul_of_nonneg_left hint1 (le_of_lt (inv_pos.mpr hb))
      _ = (L * b)⁻¹ := by rw [mul_one, mul_inv, mul_comm]
  · by_cases hh1 : h ≤ 1
    · refine le_trans (min_le_left _ _) ?_
      rw [← div_eq_mul_inv, le_div_iff₀ (by linarith)]
      linarith
    · push Not at hh1
      refine le_trans (min_le_right _ _) ?_
      have hLb_pos : 0 < L * b := by positivity
      have h1 : (L * b)⁻¹ ≤ 2 / h := by
        rw [inv_le_iff_one_le_mul₀ hLb_pos, div_mul_eq_mul_div, one_le_div (by linarith)]
        linarith
      have h2 : 2 / h ≤ 4 * (1 + h)⁻¹ := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      exact le_trans h1 h2

private lemma planarMajorant_integral_le (L M : ℝ) (hL : 1 ≤ L) (hM : 0 ≤ M) :
    (∫ h in (0 : ℝ)..M, planarMajorant L h) ≤ 40 * Real.log (2 + L) := by
  have he_lt_3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog2L_ge1 : 1 ≤ Real.log (2 + L) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hlog_1p2L : Real.log (1 + 2 * L) ≤ 2 * Real.log (2 + L) := by
    have hsq : 1 + 2 * L ≤ (2 + L) ^ 2 := by nlinarith
    calc
      Real.log (1 + 2 * L) ≤ Real.log ((2 + L) ^ 2) := Real.log_le_log (by linarith) hsq
      _ = 2 * Real.log (2 + L) := by rw [Real.log_pow]; norm_num
  have hint_inv : ∀ u : ℝ, 0 ≤ u → (∫ h in (0 : ℝ)..u, 16 * (1 + h)⁻¹) = 16 * Real.log (1 + u) := by
    intro u hu
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hcomp := intervalIntegral.integral_comp_add_left (f := fun x : ℝ => x⁻¹)
      (a := (0 : ℝ)) (b := u) (1 : ℝ)
    rw [hcomp, add_zero, integral_inv_of_pos zero_lt_one (by linarith), div_one]
  by_cases hM2L : M ≤ 2 * L
  · have heq : (∫ h in (0 : ℝ)..M, planarMajorant L h) = ∫ h in (0 : ℝ)..M, 16 * (1 + h)⁻¹ := by
      refine intervalIntegral.integral_congr (fun h hh => ?_)
      rw [Set.uIcc_of_le hM] at hh
      simp [planarMajorant, le_trans hh.2 hM2L]
    rw [heq, hint_inv M hM]
    have hmono : Real.log (1 + M) ≤ Real.log (1 + 2 * L) :=
      Real.log_le_log (by linarith) (by linarith)
    linarith
  · push Not at hM2L
    have hcont1 : ContinuousOn (fun h : ℝ => 16 * (1 + h)⁻¹) (Set.uIcc 0 (2 * L)) := by
      refine continuousOn_const.mul (ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) ?_)
      intro h hh; rw [Set.uIcc_of_le (by linarith)] at hh; linarith [hh.1]
    have hcont2 : ContinuousOn (fun h : ℝ => 16 * ((1 + h) ^ 3)⁻¹) (Set.uIcc (2 * L) M) := by
      refine continuousOn_const.mul
        (ContinuousOn.inv₀ ((continuousOn_const.add continuousOn_id).pow 3) ?_)
      intro h hh; rw [Set.uIcc_of_le (le_of_lt hM2L)] at hh
      exact pow_ne_zero 3 (by linarith [hh.1])
    have heq1 : (∫ h in (0 : ℝ)..(2 * L), planarMajorant L h) =
        ∫ h in (0 : ℝ)..(2 * L), 16 * (1 + h)⁻¹ := by
      refine intervalIntegral.integral_congr (fun h hh => ?_)
      rw [Set.uIcc_of_le (by linarith)] at hh
      simp [planarMajorant, hh.2]
    have hint1_maj : IntervalIntegrable (planarMajorant L) MeasureTheory.volume 0 (2 * L) := by
      refine (hcont1.intervalIntegrable).congr (fun h hh => ?_)
      rw [Set.uIoc_of_le (by linarith)] at hh
      simp [planarMajorant, hh.2]
    have hae2 : ∀ h ∈ Set.Ioc (2 * L) M, planarMajorant L h = 16 * ((1 + h) ^ 3)⁻¹ := by
      intro h hh
      have hgt : ¬ h ≤ 2 * L := not_le.mpr hh.1
      simp [planarMajorant, hgt]
    have hint2_maj : IntervalIntegrable (planarMajorant L) MeasureTheory.volume (2 * L) M := by
      refine (hcont2.intervalIntegrable).congr_ae ?_
      refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc (fun h hh => ?_)
      rw [Set.uIoc_of_le (le_of_lt hM2L)] at hh
      exact (hae2 h hh).symm
    have heq2 : (∫ h in (2 * L)..M, planarMajorant L h) =
        ∫ h in (2 * L)..M, 16 * ((1 + h) ^ 3)⁻¹ := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with h hh
      rw [Set.uIoc_of_le (le_of_lt hM2L)] at hh
      exact hae2 h hh
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1_maj hint2_maj,
      heq1, heq2, hint_inv (2 * L) (by linarith), intervalIntegral.integral_const_mul]
    have htail := inv_cube_pos_integral_le (by linarith : 0 ≤ 2 * L) (le_of_lt hM2L)
    have h1 : ((1 + 2 * L) ^ 2)⁻¹ ≤ 1 / 9 := by
      have h9 : (9 : ℝ) ≤ (1 + 2 * L) ^ 2 := by nlinarith
      rw [one_div]
      exact inv_anti₀ (by norm_num) h9
    have h2 : 0 ≤ ((1 + M) ^ 2)⁻¹ := by positivity
    have htail16 : 16 * ∫ h in (2 * L)..M, ((1 + h) ^ 3)⁻¹ ≤ 8 := by linarith
    linarith

/-! ### Public Theorem (Verbatim `Challenge.lean` Signature) -/

/-- Section 2.2, Lemma 2.1 core (Planar `AA*` Schur Kernel Bounds, Logarithmic Row Integral, and Schur Test). -/
theorem planar_schur_kernel_pointwise_and_row_bound :
    (∀ (L h b : ℝ), 1 ≤ L → 0 ≤ h → 0 ≤ b → L * b ≤ h / 2 →
      planarKernel L h b ≤ 16 * ((1 + h) ^ 3)⁻¹) ∧
    (∀ (L h b : ℝ), 1 ≤ L → 0 ≤ h → 0 < b → h / 2 < L * b →
      planarKernel L h b ≤ min 2 (L * b)⁻¹ ∧ min 2 (L * b)⁻¹ ≤ 4 * (1 + h)⁻¹) ∧
    (∀ (L h b : ℝ), 1 ≤ L → 0 ≤ h → 0 ≤ b → b ≤ 1 →
      planarKernel L h b ≤ planarMajorant L h) ∧
    (∀ (L M : ℝ), 1 ≤ L → 0 ≤ M →
      (∫ h in (0 : ℝ)..M, planarMajorant L h) ≤ 40 * Real.log (2 + L)) ∧
    (∀ {ι κ : Type} [Fintype ι] [Fintype κ] (K : ι → κ → ℝ) (M1 M2 : ℝ) (f : κ → ℝ),
      0 ≤ M1 → 0 ≤ M2 →
      (∀ i j, 0 ≤ K i j) →
      (∀ i, ∑ j, K i j ≤ M1) →
      (∀ j, ∑ i, K i j ≤ M2) →
      ∑ i, (∑ j, K i j * f j) ^ 2 ≤ M1 * M2 * ∑ j, (f j) ^ 2) := by
  refine ⟨planarKernel_small_slope, planarKernel_large_slope, ?_, planarMajorant_integral_le, ?_⟩
  · intro L h b hL hh hb hb1
    rw [planarMajorant]
    by_cases h2L : h ≤ 2 * L
    · simp only [h2L, ↓reduceIte]
      by_cases hslope : L * b ≤ h / 2
      · have h1 := planarKernel_small_slope L h b hL hh hb hslope
        have hcube : ((1 + h) ^ 3)⁻¹ ≤ (1 + h)⁻¹ := by
          have h1h : 1 ≤ 1 + h := by linarith
          have hsq : 1 ≤ (1 + h) ^ 2 := by nlinarith
          have hle : 1 + h ≤ (1 + h) ^ 3 := by nlinarith
          exact inv_anti₀ (by linarith) hle
        linarith
      · push Not at hslope
        have hbpos : 0 < b := by nlinarith
        have h2 := planarKernel_large_slope L h b hL hh hbpos hslope
        have hinv_nn : 0 ≤ (1 + h)⁻¹ := by positivity
        linarith [h2.1, h2.2]
    · simp only [h2L, ↓reduceIte]
      push Not at h2L
      have hslope : L * b ≤ h / 2 := by nlinarith
      exact planarKernel_small_slope L h b hL hh hb hslope
  · intro ι κ _ _ K M1 M2 f hM1 hM2 hK hrow hcol
    have hcs : ∀ i : ι, (∑ j : κ, K i j * f j) ^ 2 ≤ M1 * ∑ j : κ, K i j * (f j) ^ 2 := by
      intro i
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset κ)
        (fun j => Real.sqrt (K i j)) (fun j => Real.sqrt (K i j) * f j)
      have hlhs : (∑ j : κ, Real.sqrt (K i j) * (Real.sqrt (K i j) * f j)) =
          ∑ j : κ, K i j * f j := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [← mul_assoc, Real.mul_self_sqrt (hK i j)]
      have hrhs1 : (∑ j : κ, Real.sqrt (K i j) ^ 2) = ∑ j : κ, K i j := by
        refine Finset.sum_congr rfl (fun j _ => Real.sq_sqrt (hK i j))
      have hrhs2 : (∑ j : κ, (Real.sqrt (K i j) * f j) ^ 2) = ∑ j : κ, K i j * (f j) ^ 2 := by
        refine Finset.sum_congr rfl (fun j _ => by rw [mul_pow, Real.sq_sqrt (hK i j)])
      rw [hlhs, hrhs1, hrhs2] at hsq
      have hsum_nn : 0 ≤ ∑ j : κ, K i j * (f j) ^ 2 :=
        Finset.sum_nonneg (fun j _ => mul_nonneg (hK i j) (sq_nonneg _))
      exact le_trans hsq (mul_le_mul_of_nonneg_right (hrow i) hsum_nn)
    calc
      ∑ i : ι, (∑ j : κ, K i j * f j) ^ 2
          ≤ ∑ i : ι, M1 * ∑ j : κ, K i j * (f j) ^ 2 := Finset.sum_le_sum (fun i _ => hcs i)
      _ = M1 * ∑ i : ι, ∑ j : κ, K i j * (f j) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = M1 * ∑ j : κ, ∑ i : ι, K i j * (f j) ^ 2 := by rw [Finset.sum_comm]
      _ = M1 * ∑ j : κ, (∑ i : ι, K i j) * (f j) ^ 2 := by
        congr 1
        refine Finset.sum_congr rfl (fun j _ => (Finset.sum_mul _ _ _).symm)
      _ ≤ M1 * ∑ j : κ, M2 * (f j) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hM1
        exact mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)
      _ = M1 * M2 * ∑ j : κ, (f j) ^ 2 := by rw [← Finset.mul_sum, mul_assoc]

end ConeMultiplier
