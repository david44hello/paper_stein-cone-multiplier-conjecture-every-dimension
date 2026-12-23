/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Many.RectDefs
public import ConeMultiplier.Upper.JoinTime
public import ConeMultiplier.Upper.Theorem11Scale

/-!
# The kernel of a rectangle is a dilate of the kernel of the unit rectangle
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

variable {n : ℕ}

/-- The dilation `(x, t) ↦ (c x, d t)` as a linear map. -/
noncomputable def rectScaleLin (n : ℕ) (c d : ℝ) : Spacetime n →ₗ[ℝ] Spacetime n where
  toFun w := WithLp.toLp 2 fun i => (if i = Fin.last n then d else c) * w i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' r x := by ext i; simp; ring

theorem rectScaleLin_apply (c d : ℝ) (w : Spacetime n) (i : Fin (n + 1)) :
    rectScaleLin n c d w i = (if i = Fin.last n then d else c) * w i := rfl

theorem rectScaleLin_comp {c d c' d' : ℝ} (hc : c * c' = 1) (hd : d * d' = 1) (w : Spacetime n) :
    rectScaleLin n c d (rectScaleLin n c' d' w) = w := by
  ext i
  rw [rectScaleLin_apply, rectScaleLin_apply, ← mul_assoc]
  split_ifs <;> simp [hc, hd]

/-- The dilation `(x, t) ↦ (c x, d t)`, `c, d ≠ 0`. -/
noncomputable def rectScale (n : ℕ) (c d : ℝ) (hc : c ≠ 0) (hd : d ≠ 0) :
    Spacetime n ≃L[ℝ] Spacetime n :=
  LinearEquiv.toContinuousLinearEquiv
    { rectScaleLin n c d with
      invFun := rectScaleLin n c⁻¹ d⁻¹
      left_inv := rectScaleLin_comp (inv_mul_cancel₀ hc) (inv_mul_cancel₀ hd)
      right_inv := rectScaleLin_comp (mul_inv_cancel₀ hc) (mul_inv_cancel₀ hd) }

theorem rectScale_apply {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) (w : Spacetime n) (i : Fin (n + 1)) :
    rectScale n c d hc hd w i = (if i = Fin.last n then d else c) * w i := rfl

theorem rectScale_eq {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) (w : Spacetime n) :
    rectScale n c d hc hd w = joinTime (c • spatial w) (d * temporal w) := by
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [rectScale_apply, joinTime_last]
    simp [temporal]
  · rw [rectScale_apply, joinTime_castSucc]
    simp [spatial, (Fin.castSucc_lt_last i).ne]

theorem rectScale_joinTime {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) (x : Space n) (t : ℝ) :
    rectScale n c d hc hd (joinTime x t) = joinTime (c • x) (d * t) := by
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [rectScale_apply, joinTime_last, joinTime_last]
    simp
  · rw [rectScale_apply, joinTime_castSucc, joinTime_castSucc]
    simp [(Fin.castSucc_lt_last i).ne]

theorem map_rectScale {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    Measure.map (rectScale n c d hc.ne' hd.ne') (volume : Measure (Spacetime n)) =
      ENNReal.ofReal ((c ^ n * d)⁻¹) • volume := by
  have h1 := (measurePreserving_joinTime (n := n)).map_eq
  have hm : Measurable (Prod.map (fun x : Space n => c • x) fun t : ℝ => d * t) :=
    (measurable_const_smul c).prodMap (measurable_const_mul d)
  conv_lhs => rw [← h1]
  rw [Measure.map_map (rectScale n c d hc.ne' hd.ne').continuous.measurable
    measurePreserving_joinTime.measurable]
  have h2 : (rectScale n c d hc.ne' hd.ne' ∘ fun z : Space n × ℝ => joinTime z.1 z.2) =
      (fun z : Space n × ℝ => joinTime z.1 z.2) ∘
        Prod.map (fun x : Space n => c • x) fun t : ℝ => d * t := by
    funext z
    exact rectScale_joinTime hc.ne' hd.ne' z.1 z.2
  rw [h2, ← Measure.map_map measurePreserving_joinTime.measurable hm,
    ← Measure.map_prod_map _ _ (measurable_const_smul c) (measurable_const_mul d),
    Measure.map_addHaar_smul volume hc.ne', Real.map_volume_mul_left hd.ne', finrank_euclideanSpace,
    Fintype.card_fin, abs_of_pos (by positivity), abs_of_pos (by positivity),
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, Measure.map_smul, h1,
    ← ENNReal.ofReal_mul (by positivity), ← mul_inv]
  exact measurePreserving_joinTime.measurable.aemeasurable

/-- The dilation that belongs to the rectangle `(j, k)`. -/
noncomputable def rectDil (n : ℕ) (j k : ℤ) : Spacetime n ≃L[ℝ] Spacetime n :=
  rectScale n ((2 : ℝ) ^ (j + k)) ((2 : ℝ) ^ k) (by positivity) (by positivity)

/-- The factor of the volume under `rectDil`. -/
noncomputable def rectVol (n : ℕ) (j k : ℤ) : ℝ := (((2 : ℝ) ^ (j + k)) ^ n * (2 : ℝ) ^ k)⁻¹

theorem rectVol_pos (n : ℕ) (j k : ℤ) : 0 < rectVol n j k := by unfold rectVol; positivity

theorem map_rectDil (n : ℕ) (j k : ℤ) :
    Measure.map (rectDil n j k) (volume : Measure (Spacetime n)) =
      ENNReal.ofReal (rectVol n j k) • volume :=
  map_rectScale (by positivity) (by positivity)

theorem lintegral_comp_rectDil (j k : ℤ) (F : Spacetime n → ℝ≥0∞) :
    ∫⁻ z, F (rectDil n j k z) = ENNReal.ofReal (rectVol n j k) * ∫⁻ z, F z := by
  have h := ((rectDil n j k).toHomeomorph.measurableEmbedding.lintegral_map
    (μ := (volume : Measure (Spacetime n))) F).symm
  refine h.trans ?_
  have h2 : Measure.map (rectDil n j k).toHomeomorph (volume : Measure (Spacetime n)) =
    ENNReal.ofReal (rectVol n j k) • volume := map_rectDil n j k
  rw [h2, lintegral_smul_measure, smul_eq_mul]

theorem rectKernel_eq (K : Spacetime n → ℂ) (j k : ℤ) (z : Spacetime n) :
    rectKernel K j k z = ((rectVol n j k)⁻¹ : ℝ) * K (rectDil n j k z) := by
  rw [rectKernel, rectDil, rectScale_eq, rectVol, inv_inv]

/-- Convolution with the kernel of a rectangle, in the coordinates of the unit rectangle. -/
theorem convolveKernel_rectKernel (K : Spacetime n → ℂ) (j k : ℤ) (g : Spacetime n → ℂ)
    (z : Spacetime n) :
    convolveKernel (rectKernel K j k) g z =
      convolveKernel K (fun y => g ((rectDil n j k).symm y)) (rectDil n j k z) := by
  have hv := rectVol_pos n j k
  have h := integral_comp_equiv (rectDil n j k) (map_rectDil n j k) fun y =>
    g ((rectDil n j k).symm y) • ((((rectVol n j k)⁻¹ : ℝ) : ℂ) * K (rectDil n j k z - y))
  rw [ENNReal.toReal_ofReal hv.le] at h
  simp only [ContinuousLinearEquiv.symm_apply_apply, ← map_sub, ← rectKernel_eq] at h
  rw [convolveKernel, h, convolveKernel, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [Complex.real_smul, smul_eq_mul]
  push_cast
  have : ((rectVol n j k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  field_simp

end ConeMultiplier
