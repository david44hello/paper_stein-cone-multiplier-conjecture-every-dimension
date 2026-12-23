/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Sharp.Defs
public import ConeMultiplier.Div.Modulate
public import ConeMultiplier.Sharp.DeLeeuwTensor

/-!
# Restriction of the cone multiplier to a horizontal plane (de Leeuw)
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal SchwartzMap FourierTransform RealInnerProductSpace

private theorem deLeeuw_ballSymbol_base {n : ℕ}
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ‖ξ‖ < 1) :
    0 ≤ 1 - ‖ξ‖ ^ 2 ∧ 1 - ‖ξ‖ ^ 2 ≤ 1 := by
  have hsq : ‖ξ‖ * ‖ξ‖ ≤ 1 * 1 :=
    mul_le_mul hξ.le hξ.le (norm_nonneg ξ) (by norm_num)
  constructor
  · nlinarith only [hsq]
  · nlinarith only [sq_nonneg ‖ξ‖]

private theorem deLeeuw_ballSymbol_nonneg {n : ℕ} (lam : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ballSymbol lam ξ := by
  classical
  unfold ballSymbol
  split_ifs with hξ
  · exact Real.rpow_nonneg (deLeeuw_ballSymbol_base hξ).1 _
  · exact le_rfl

private theorem deLeeuw_ballSymbol_le_one {n : ℕ} {lam : ℝ}
    (hlam : 0 ≤ lam) (ξ : EuclideanSpace ℝ (Fin n)) :
    ballSymbol lam ξ ≤ 1 := by
  classical
  unfold ballSymbol
  split_ifs with hξ
  · exact Real.rpow_le_one (deLeeuw_ballSymbol_base hξ).1
      (deLeeuw_ballSymbol_base hξ).2 hlam
  · exact zero_le_one

private theorem deLeeuw_measurable_ballSymbol {n : ℕ} (lam : ℝ) :
    Measurable (ballSymbol lam : EuclideanSpace ℝ (Fin n) → ℝ) := by
  classical
  unfold ballSymbol
  refine Measurable.ite
    (isOpen_lt continuous_norm continuous_const).measurableSet ?_ ?_
  · fun_prop
  · exact measurable_const

private theorem deLeeuw_ballSymbol_mul_norm_le {n : ℕ} {lam : ℝ}
    (hlam : 0 ≤ lam) (ξ : EuclideanSpace ℝ (Fin n)) (z : ℂ) :
    ‖(ballSymbol lam ξ : ℂ) * z‖ ≤ ‖z‖ := by
  have hnorm : ‖(ballSymbol lam ξ : ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (deLeeuw_ballSymbol_nonneg lam ξ)] using
      (deLeeuw_ballSymbol_le_one hlam ξ)
  calc
    ‖(ballSymbol lam ξ : ℂ) * z‖ =
        ‖(ballSymbol lam ξ : ℂ)‖ * ‖z‖ := norm_mul _ _
    _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg z)
    _ = ‖z‖ := one_mul _

private theorem deLeeuw_integrable_ballSymbol_mul {n : ℕ} {lam : ℝ}
    (hlam : 0 ≤ lam) {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) :
    Integrable fun ξ => (ballSymbol lam ξ : ℂ) * f ξ := by
  apply hf.norm.mono'
  · exact
      ((Complex.continuous_ofReal.measurable.comp
        (deLeeuw_measurable_ballSymbol lam)).aestronglyMeasurable).mul
        hf.aestronglyMeasurable
  · exact Eventually.of_forall fun ξ =>
      deLeeuw_ballSymbol_mul_norm_le hlam ξ (f ξ)

private theorem deLeeuw_ballOp_zero {n : ℕ} (lam : ℝ) :
    ballOp lam (0 : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) = 0 := by
  funext x
  simp [ballOp, Real.fourierInv_eq_fourier_neg, Real.fourier_eq]

private theorem deLeeuw_ballOp_apply {n : ℕ} (lam : ℝ)
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (x : EuclideanSpace ℝ (Fin n)) :
    ballOp lam g x =
      ∫ ξ, Real.fourierChar ⟪ξ, x⟫ •
        ((ballSymbol lam ξ : ℂ) * 𝓕 g ξ) := by
  simp only [ballOp, Real.fourierInv_eq_fourier_neg, Real.fourier_eq,
    inner_neg_right, neg_neg]

private theorem deLeeuw_measurable_inverseIntegral {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Measurable f) :
    Measurable (𝓕⁻ f) := by
  have hm : StronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        Real.fourierChar ⟪q.2, q.1⟫ • f q.2) := by
    apply Measurable.stronglyMeasurable
    exact
      ((Real.continuous_fourierChar.comp
        (continuous_snd.inner continuous_fst)).measurable).smul
        (hf.comp measurable_snd)
  have heq :
      𝓕⁻ f =
        fun x : EuclideanSpace ℝ (Fin n) =>
          ∫ ξ, Real.fourierChar ⟪ξ, x⟫ • f ξ := by
    funext x
    exact Real.fourierInv_eq f x
  rw [heq]
  exact hm.integral_prod_right'.measurable

private theorem deLeeuw_measurable_ballOp {n : ℕ} (lam : ℝ)
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Measurable (ballOp lam g) := by
  unfold ballOp
  apply deLeeuw_measurable_inverseIntegral
  exact
    (Complex.continuous_ofReal.measurable.comp
      (deLeeuw_measurable_ballSymbol lam)).mul
      (𝓕 g).continuous.measurable

private theorem deLeeuw_scaled_ballSymbol {n : ℕ} (lam : ℝ) {r : ℝ}
    (hr : 0 < r) (ξ : EuclideanSpace ℝ (Fin n)) :
    ballSymbol lam (r⁻¹ • ξ) =
      if ‖ξ‖ < r then (1 - ‖ξ‖ ^ 2 / r ^ 2) ^ lam else 0 := by
  have hnorm : ‖r⁻¹ • ξ‖ = ‖ξ‖ / r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    rw [div_eq_mul_inv, mul_comm]
  simp only [ballSymbol, hnorm, div_lt_one hr, div_pow]

private theorem deLeeuw_coneSymbol_slice {n : ℕ} (lam : ℝ) {a τ : ℝ}
    (ha : 0 < a) (hτ : 0 < τ)
    {w : Spacetime n} {ξ : EuclideanSpace ℝ (Fin n)}
    (hspatial : spatialNorm w = ‖ξ‖) (htemporal : temporal w = τ) :
    coneSymbol lam a w = ballSymbol lam ((a * τ)⁻¹ • ξ) := by
  rw [deLeeuw_scaled_ballSymbol lam (mul_pos ha hτ) ξ]
  simp only [coneSymbol, hspatial, htemporal, abs_of_pos hτ]

private theorem deLeeuw_coneSymbol_mul_norm_le {n : ℕ} {lam : ℝ}
    (hlam : 0 ≤ lam) (a : ℝ) (w : Spacetime n) (z : ℂ) :
    ‖(coneSymbol lam a w : ℂ) * z‖ ≤ ‖z‖ := by
  have hnorm : ‖(coneSymbol lam a w : ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (coneSymbol_nonneg lam a w)] using
      (coneSymbol_le_one hlam a w)
  calc
    ‖(coneSymbol lam a w : ℂ) * z‖ =
        ‖(coneSymbol lam a w : ℂ)‖ * ‖z‖ := norm_mul _ _
    _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg z)
    _ = ‖z‖ := one_mul _

private theorem deLeeuw_scalarSymbol_tendsto {ι : Type*} {l : Filter ι}
    {lam a τ ρ : ℝ} (hlam : 0 ≤ lam) (ha : 0 < a) (hτ : 0 < τ)
    {s t : ι → ℝ}
    (hs : Tendsto s l (𝓝 ρ)) (ht : Tendsto t l (𝓝 τ))
    (hboundary : ρ ≠ a * τ) :
    Tendsto
      (fun i => if s i < a * |t i| then
        (1 - s i ^ 2 / (a * t i) ^ 2) ^ lam else 0)
      l
      (𝓝 (if ρ < a * τ then (1 - ρ ^ 2 / (a * τ) ^ 2) ^ lam else 0)) := by
  have habs : Tendsto (fun i => |t i|) l (𝓝 τ) := by
    have habs' : Tendsto (fun i => |t i|) l (𝓝 |τ|) := ht.abs
    rwa [abs_of_pos hτ] at habs'
  have hmul : Tendsto (fun i => a * |t i|) l (𝓝 (a * τ)) :=
    tendsto_const_nhds.mul habs
  have hdenom : Tendsto (fun i => (a * t i) ^ 2) l (𝓝 ((a * τ) ^ 2)) :=
    (tendsto_const_nhds.mul ht).pow 2
  have hbase :
      Tendsto (fun i => 1 - s i ^ 2 / (a * t i) ^ 2) l
        (𝓝 (1 - ρ ^ 2 / (a * τ) ^ 2)) :=
    tendsto_const_nhds.sub
      ((hs.pow 2).div hdenom
        (pow_ne_zero 2 (mul_ne_zero (ne_of_gt ha) (ne_of_gt hτ))))
  have hpow :
      Tendsto (fun i => (1 - s i ^ 2 / (a * t i) ^ 2) ^ lam) l
        (𝓝 ((1 - ρ ^ 2 / (a * τ) ^ 2) ^ lam)) :=
    (Real.continuousAt_rpow_const _ lam (Or.inr hlam)).tendsto.comp hbase
  rcases lt_or_gt_of_ne hboundary with hlt | hgt
  · have hgap :
        Tendsto (fun i => a * |t i| - s i) l (𝓝 (a * τ - ρ)) :=
      hmul.sub hs
    have hpos : ∀ᶠ i in l, 0 < a * |t i| - s i :=
      (tendsto_order.mp hgap).1 0 (sub_pos.mpr hlt)
    have heq :
        (fun i => if s i < a * |t i| then
          (1 - s i ^ 2 / (a * t i) ^ 2) ^ lam else 0) =ᶠ[l]
        (fun i => (1 - s i ^ 2 / (a * t i) ^ 2) ^ lam) := by
      filter_upwards [hpos] with i hi
      exact ite_eq_left (sub_pos.mp hi)
    simpa only [ite_eq_left hlt] using (tendsto_congr' heq).2 hpow
  · have hgap :
        Tendsto (fun i => s i - a * |t i|) l (𝓝 (ρ - a * τ)) :=
      hs.sub hmul
    have hpos : ∀ᶠ i in l, 0 < s i - a * |t i| :=
      (tendsto_order.mp hgap).1 0 (sub_pos.mpr hgt)
    have heq :
        (fun i => if s i < a * |t i| then
          (1 - s i ^ 2 / (a * t i) ^ 2) ^ lam else 0) =ᶠ[l]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [hpos] with i hi
      exact ite_eq_right (not_lt_of_ge (le_of_lt (sub_pos.mp hi)))
    simpa only [ite_eq_right (not_lt_of_ge hgt.le)] using
      (tendsto_congr' heq).2
        (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℝ)) l (𝓝 0))

private theorem deLeeuw_coneSymbol_tendsto {n : ℕ} {ι : Type*} {l : Filter ι}
    {lam a τ : ℝ} (hlam : 0 ≤ lam) (ha : 0 < a) (hτ : 0 < τ)
    {w : ι → Spacetime n} (ξ : EuclideanSpace ℝ (Fin n))
    (hspatial : Tendsto (fun i => spatialNorm (w i)) l (𝓝 ‖ξ‖))
    (htemporal : Tendsto (fun i => temporal (w i)) l (𝓝 τ))
    (hboundary : ‖ξ‖ ≠ a * τ) :
    Tendsto (fun i => coneSymbol lam a (w i)) l
      (𝓝 (ballSymbol lam ((a * τ)⁻¹ • ξ))) := by
  rw [deLeeuw_scaled_ballSymbol lam (mul_pos ha hτ) ξ]
  exact deLeeuw_scalarSymbol_tendsto hlam ha hτ hspatial htemporal hboundary

private theorem deLeeuw_integral_symbol_tendsto
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {m : ℕ → X → ℝ} {s : X → ℝ} {v : X → ℂ}
    (hm : ∀ j, Measurable (m j))
    (hbound : ∀ j, ∀ᵐ x ∂μ, |m j x| ≤ 1)
    (hv : Integrable v μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun j => m j x) atTop (𝓝 (s x))) :
    Tendsto (fun j => ∫ x, (m j x : ℂ) * v x ∂μ) atTop
      (𝓝 (∫ x, (s x : ℂ) * v x ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖v x‖)
  · intro j
    exact
      ((Complex.continuous_ofReal.measurable.comp
        (hm j)).aestronglyMeasurable).mul hv.aestronglyMeasurable
  · exact hv.norm
  · intro j
    filter_upwards [hbound j] with x hx
    calc
      ‖(m j x : ℂ) * v x‖ = |m j x| * ‖v x‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1 * ‖v x‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)
      _ = ‖v x‖ := one_mul _
  · filter_upwards [hlim] with x hx
    exact
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hx).mul
        tendsto_const_nhds

private theorem deLeeuw_inverseIntegral_dilate {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℂ) {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∫ ξ, Real.fourierChar ⟪ξ, x⟫ • f (r • ξ)) =
      (r ^ n)⁻¹ •
        (∫ ξ, Real.fourierChar ⟪ξ, r⁻¹ • x⟫ • f ξ) := by
  have hchange :=
    Measure.integral_comp_smul_of_nonneg
      (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (fun ξ => Real.fourierChar ⟪ξ, r⁻¹ • x⟫ • f ξ)
      r (hR := hr.le)
  have hid (ξ : EuclideanSpace ℝ (Fin n)) :
      ⟪r • ξ, r⁻¹ • x⟫ = ⟪ξ, x⟫ := by
    rw [real_inner_smul_left, inner_smul_right, ← mul_assoc,
      mul_inv_cancel₀ hr.ne', one_mul]
  simpa only [hid, finrank_euclideanSpace_fin] using hchange

private theorem deLeeuw_fourier_dilate {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℂ) {r : ℝ} (hr : 0 < r)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    𝓕 (fun x => f (r • x)) ξ =
      (r ^ n)⁻¹ • 𝓕 f (r⁻¹ • ξ) := by
  simpa only [Real.fourier_eq, smul_neg, inner_neg_right] using
    deLeeuw_inverseIntegral_dilate f hr (-ξ)

private theorem deLeeuw_inverseIntegral_scaled_symbol {n : ℕ}
    (b f : EuclideanSpace ℝ (Fin n) → ℂ) {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∫ ξ, Real.fourierChar ⟪ξ, x⟫ •
      (b (r⁻¹ • ξ) * ((r ^ n)⁻¹ • f (r⁻¹ • ξ)))) =
      ∫ ξ, Real.fourierChar ⟪ξ, r • x⟫ • (b ξ * f ξ) := by
  calc
    (∫ ξ, Real.fourierChar ⟪ξ, x⟫ •
        (b (r⁻¹ • ξ) * ((r ^ n)⁻¹ • f (r⁻¹ • ξ)))) =
        (r ^ n)⁻¹ •
          (∫ ξ, Real.fourierChar ⟪ξ, x⟫ •
            (b (r⁻¹ • ξ) * f (r⁻¹ • ξ))) := by
      rw [← integral_smul]
      apply integral_congr_ae
      refine Eventually.of_forall ?_
      intro ξ
      dsimp only
      rw [mul_smul_comm, smul_comm]
    _ = ∫ ξ, Real.fourierChar ⟪ξ, r • x⟫ • (b ξ * f ξ) := by
      rw [deLeeuw_inverseIntegral_dilate
        (fun ξ => b ξ * f ξ) (inv_pos.mpr hr) x]
      simp only [inv_pow, inv_inv, smul_smul,
        inv_mul_cancel₀ (pow_ne_zero n hr.ne'), one_smul]

private noncomputable def deLeeuw_dilationEquiv (n : ℕ) (r : ℝ) (hr : r ≠ 0) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := r • x
  invFun x := r⁻¹ • x
  left_inv x := by simp [smul_smul, hr]
  right_inv x := by simp [smul_smul, hr]
  map_add' x y := smul_add _ _ _
  map_smul' c x := smul_comm _ _ _
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem deLeeuw_eLpNorm_dilate {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (hf : Measurable f) (P : ℝ≥0∞)
    {r : ℝ} (hr : 0 < r) :
    eLpNorm (fun x => f (r • x)) P =
      ENNReal.ofReal ((r ^ n)⁻¹) ^ (1 / P.toReal) * eLpNorm f P := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) => r • x) := by
    fun_prop
  have hm : AEMeasurable (fun x : EuclideanSpace ℝ (Fin n) => r • x)
      (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    hcont.measurable.aemeasurable
  have h :=
    (eLpNorm_map_measure (p := P) (g := f) hf.aestronglyMeasurable hm).symm
  rw [Measure.map_addHaar_smul
    (volume : Measure (EuclideanSpace ℝ (Fin n))) hr.ne'] at h
  simp only [finrank_euclideanSpace_fin,
    abs_of_pos (inv_pos.mpr (pow_pos hr n))] at h
  rw [eLpNorm_smul_measure_of_ne_zero (by positivity) _ _ _] at h
  simpa only [Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_one,
    smul_eq_mul] using h

private theorem deLeeuw_lintegral_le_of_tendsto
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : ℕ → X → ℂ} {g : X → ℂ}
    (hf : ∀ j, AEStronglyMeasurable (f j) μ)
    (hlim : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 (g x)))
    (p : ℝ) {B : ℝ≥0∞}
    (hb : ∀ j, (∫⁻ x, ‖f j x‖ₑ ^ p ∂μ) ≤ B) :
    (∫⁻ x, ‖g x‖ₑ ^ p ∂μ) ≤ B := by
  calc
    (∫⁻ x, ‖g x‖ₑ ^ p ∂μ) =
        ∫⁻ x, liminf (fun j => ‖f j x‖ₑ ^ p) atTop ∂μ := by
      apply lintegral_congr
      intro x
      have ht : Tendsto (fun j => ‖f j x‖ₑ ^ p) atTop
          (𝓝 (‖g x‖ₑ ^ p)) :=
        ENNReal.continuous_rpow_const.continuousAt.tendsto.comp
          (continuous_enorm.continuousAt.tendsto.comp (hlim x))
      exact ht.liminf_eq.symm
    _ ≤ liminf (fun j => ∫⁻ x, ‖f j x‖ₑ ^ p ∂μ) atTop :=
      lintegral_liminf_le' (fun j => (hf j).enorm.pow_const p)
    _ ≤ B := liminf_le_of_frequently_le (Frequently.of_forall hb)

private theorem deLeeuw_eLpNorm_le_of_tendsto
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : ℕ → X → ℂ} {g : X → ℂ}
    (hf : ∀ j, AEStronglyMeasurable (f j) μ)
    (hg : AEStronglyMeasurable g μ)
    (hlim : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 (g x)))
    {p : ℝ} (hp : 0 < p) {B : ℝ≥0∞}
    (hb : ∀ j, eLpNorm (f j) (ENNReal.ofReal p) μ ≤ B) :
    eLpNorm g (ENNReal.ofReal p) μ ≤ B := by
  have hP0 : ENNReal.ofReal p ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr hp)
  have hnorm (u : X → ℂ) (hu : AEStronglyMeasurable u μ) :
      eLpNorm u (ENNReal.ofReal p) μ =
        (∫⁻ x, ‖u x‖ₑ ^ p ∂μ) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hP0 ENNReal.ofReal_ne_top hu,
      ENNReal.toReal_ofReal hp.le]
  have hb' : ∀ j, (∫⁻ x, ‖f j x‖ₑ ^ p ∂μ) ≤ B ^ p := by
    intro j
    have hpow := ENNReal.rpow_le_rpow (hb j) hp.le
    rw [hnorm (f j) (hf j)] at hpow
    simpa only [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne',
      ENNReal.rpow_one] using hpow
  have hint : (∫⁻ x, ‖g x‖ₑ ^ p ∂μ) ≤ B ^ p :=
    deLeeuw_lintegral_le_of_tendsto μ hf hlim p hb'
  rw [hnorm g hg]
  calc
    (∫⁻ x, ‖g x‖ₑ ^ p ∂μ) ^ (1 / p) ≤ (B ^ p) ^ (1 / p) :=
      ENNReal.rpow_le_rpow hint (by positivity)
    _ = B := by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-- The finite-exponent norm of a product in separate variables factors. -/
private theorem deLeeuw_eLpNorm_tensor
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    {f : X → ℂ} {g : Y → ℂ}
    (hf : Measurable f) (hg : Measurable g)
    {p : ℝ} (hp : 0 < p) :
    eLpNorm (fun z : X × Y => f z.1 * g z.2)
        (ENNReal.ofReal p) (μ.prod ν) =
      eLpNorm f (ENNReal.ofReal p) μ *
        eLpNorm g (ENNReal.ofReal p) ν := by
  have hP0 : ENNReal.ofReal p ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr hp)
  have hf' : AEStronglyMeasurable f μ := hf.aestronglyMeasurable
  have hg' : AEStronglyMeasurable g ν := hg.aestronglyMeasurable
  have hfg : Measurable (fun z : X × Y => f z.1 * g z.2) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have hint :
      (∫⁻ z : X × Y, ‖f z.1 * g z.2‖ₑ ^ p ∂μ.prod ν) =
        (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) * (∫⁻ y, ‖g y‖ₑ ^ p ∂ν) := by
    calc
      (∫⁻ z : X × Y, ‖f z.1 * g z.2‖ₑ ^ p ∂μ.prod ν) =
          ∫⁻ z : X × Y, ‖f z.1‖ₑ ^ p * ‖g z.2‖ₑ ^ p ∂μ.prod ν := by
        apply lintegral_congr
        intro z
        rw [enorm_mul, ENNReal.mul_rpow_of_nonneg]
        positivity
      _ = (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) * (∫⁻ y, ‖g y‖ₑ ^ p ∂ν) :=
        lintegral_prod_mul (hf'.enorm.pow_const p) (hg'.enorm.pow_const p)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hP0 ENNReal.ofReal_ne_top
      hfg.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hP0 ENNReal.ofReal_ne_top hf',
    eLpNorm_eq_lintegral_rpow_enorm_toReal hP0 ENNReal.ofReal_ne_top hg']
  simp only [ENNReal.toReal_ofReal hp.le]
  rw [hint, ENNReal.mul_rpow_of_nonneg]
  positivity

/-- Fatou and cancellation of the nonzero temporal factor complete the restriction argument
once normalized approximants have been constructed. -/
private theorem deLeeuw_tensor_bound_of_tendsto
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    {H : X → ℂ} {φ : Y → ℂ}
    (hH : Measurable H) (hφ : Measurable φ)
    {p : ℝ} (hp : 0 < p)
    (hφ0 : eLpNorm φ (ENNReal.ofReal p) ν ≠ 0)
    (hφtop : eLpNorm φ (ENNReal.ofReal p) ν ≠ ⊤)
    {u : ℕ → X × Y → ℂ}
    (hu : ∀ j, AEStronglyMeasurable (u j) (μ.prod ν))
    (hlim : ∀ z, Tendsto (fun j => u j z) atTop (𝓝 (H z.1 * φ z.2)))
    {B : ℝ≥0∞}
    (hb : ∀ j, eLpNorm (u j) (ENNReal.ofReal p) (μ.prod ν) ≤
      B * eLpNorm φ (ENNReal.ofReal p) ν) :
    eLpNorm H (ENNReal.ofReal p) μ ≤ B := by
  have hprod : Measurable (fun z : X × Y => H z.1 * φ z.2) :=
    (hH.comp measurable_fst).mul (hφ.comp measurable_snd)
  have hfatou :=
    deLeeuw_eLpNorm_le_of_tendsto (μ.prod ν)
      hu hprod.aestronglyMeasurable hlim hp hb
  rw [deLeeuw_eLpNorm_tensor μ ν hH hφ hp] at hfatou
  have hinv :
      eLpNorm φ (ENNReal.ofReal p) ν *
        (eLpNorm φ (ENNReal.ofReal p) ν)⁻¹ = 1 := by
    rw [mul_comm, ENNReal.inv_mul_cancel hφ0 hφtop]
  have hcancel := mul_le_mul_of_nonneg_right hfatou
    (show (0 : ℝ≥0∞) ≤ (eLpNorm φ (ENNReal.ofReal p) ν)⁻¹ from bot_le)
  simpa only [mul_assoc, hinv, mul_one] using hcancel

private theorem deLeeuw_temporal_slab {c₁ c₂ N τ : ℝ}
    (hc₁ : 0 < c₁) (hc : c₁ < c₂) (hN : 1 ≤ N)
    (hτ : |N * (τ - (c₁ + c₂) / 2)| ≤ (c₂ - c₁) / 4) :
    |τ| ∈ Icc c₁ c₂ := by
  have hNpos : 0 < N := by
    linarith
  rw [abs_mul, abs_of_pos hNpos] at hτ
  have hmul :
      |τ - (c₁ + c₂) / 2| ≤ N * |τ - (c₁ + c₂) / 2| := by
    nlinarith [abs_nonneg (τ - (c₁ + c₂) / 2)]
  have hdist : |τ - (c₁ + c₂) / 2| ≤ (c₂ - c₁) / 4 :=
    hmul.trans hτ
  rcases abs_le.mp hdist with ⟨hlo, hhi⟩
  have hτpos : 0 < τ := by
    linarith
  rw [abs_of_pos hτpos]
  constructor <;> linarith

/-- A nonzero rescaled cutoff value places the temporal frequency inside the slab. -/
private theorem deLeeuw_frequency_bump_slab {c₁ c₂ N τ : ℝ}
    (hc₁ : 0 < c₁) (hc : c₁ < c₂) (hN : 1 ≤ N)
    {ψ : ℝ → ℂ}
    (hψsupport : ∀ u : ℝ, (c₂ - c₁) / 4 ≤ |u| → ψ u = 0)
    (hne : ψ (N * (τ - (c₁ + c₂) / 2)) ≠ 0) :
    |τ| ∈ Icc c₁ c₂ := by
  apply deLeeuw_temporal_slab hc₁ hc hN
  have hlt : |N * (τ - (c₁ + c₂) / 2)| < (c₂ - c₁) / 4 := by
    by_contra hn
    exact hne (hψsupport _ (not_lt.mp hn))
  exact hlt.le

/-- The Fourier factorization of a test function is enough to verify the slab hypothesis. -/
private theorem deLeeuw_slab_of_fourier_factorization
    {n : ℕ} {c₁ c₂ N : ℝ}
    (hc₁ : 0 < c₁) (hc : c₁ < c₂) (hN : 1 ≤ N)
    {ψ : ℝ → ℂ}
    (hψsupport : ∀ u : ℝ, (c₂ - c₁) / 4 ≤ |u| → ψ u = 0)
    (f : 𝓢(Spacetime n, ℂ)) (B : Spacetime n → ℂ)
    (hfactor : ∀ w, 𝓕 f w =
      B w * ψ (N * (temporal w - (c₁ + c₂) / 2))) :
    ∀ w, 𝓕 f w ≠ 0 → |temporal w| ∈ Icc c₁ c₂ := by
  intro w hw
  apply deLeeuw_frequency_bump_slab hc₁ hc hN hψsupport
  intro hz
  apply hw
  rw [hfactor w, hz, mul_zero]

/-- A nonzero Schwartz frequency cutoff with the prescribed support radius. -/
private theorem deLeeuw_exists_frequency_bump {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ : 𝓢(ℝ, ℂ), ψ 0 = 1 ∧
      ∀ u : ℝ, δ ≤ |u| → ψ u = 0 := by
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := δ / 2
      rOut := δ
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  have hsupp :
      Function.support (fun u : ℝ => (b u : ℂ)) =
        Function.support (b : ℝ → ℝ) := by
    ext u
    simp [Function.support]
  have hcompact : HasCompactSupport (fun u : ℝ => (b u : ℂ)) := by
    change IsCompact (closure (Function.support (fun u : ℝ => (b u : ℂ))))
    rw [hsupp]
    exact b.hasCompactSupport
  have hb0 : b 0 = 1 := by
    apply b.one_of_mem_closedBall
    simpa only [Metric.mem_closedBall, dist_self] using b.rIn_pos.le
  refine ⟨hcompact.toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff), ?_, ?_⟩
  · change (b (0 : ℝ) : ℂ) = 1
    simp only [hb0, Complex.ofReal_one]
  · intro u hu
    change (b u : ℂ) = 0
    have hbu : b u = 0 := by
      apply b.zero_of_le_dist
      change δ ≤ dist u (0 : ℝ)
      simpa only [Real.dist_eq, sub_zero] using hu
    simp only [hbu, Complex.ofReal_zero]

/-- Inverse Fourier transformation gives a nonzero temporal Schwartz profile. -/
private theorem deLeeuw_temporal_profile {δ : ℝ}
    (ψ : 𝓢(ℝ, ℂ)) (hψ0 : ψ 0 = 1)
    (hψsupport : ∀ u : ℝ, δ ≤ |u| → ψ u = 0) :
    ∃ φ : 𝓢(ℝ, ℂ), φ ≠ 0 ∧ 𝓕 φ = ψ ∧
      ∀ u : ℝ, δ ≤ |u| → 𝓕 φ u = 0 := by
  refine ⟨𝓕⁻ ψ, ?_, FourierTransform.fourier_fourierInv_eq ψ, ?_⟩
  · intro hz
    have hψzero : ψ = 0 := by
      calc
        ψ = 𝓕 (𝓕⁻ ψ : 𝓢(ℝ, ℂ)) :=
          (FourierTransform.fourier_fourierInv_eq ψ).symm
        _ = 0 := by simp [hz]
    simp [hψzero] at hψ0
  · intro u hu
    rw [FourierTransform.fourier_fourierInv_eq]
    exact hψsupport u hu

/-- A nonzero continuous temporal Schwartz profile has nonzero finite-exponent seminorm. -/
private theorem deLeeuw_temporal_norm_ne_zero
    {p : ℝ} (hp : 1 ≤ p)
    (φ : 𝓢(ℝ, ℂ)) (hφne : φ ≠ 0) :
    eLpNorm φ (ENNReal.ofReal p) ≠ 0 := by
  have hP0 : ENNReal.ofReal p ≠ 0 := by
    apply ne_of_gt
    exact ENNReal.ofReal_pos.mpr (by linarith)
  intro hz
  have hae : (φ : ℝ → ℂ) =ᵐ[volume] (0 : ℝ → ℂ) := by
    exact (eLpNorm_eq_zero_iff hP0).mp hz
  have heq : (φ : ℝ → ℂ) = (0 : ℝ → ℂ) := by
    exact (φ.continuous.ae_eq_iff_eq (volume : Measure ℝ)
      (show Continuous (0 : ℝ → ℂ) from continuous_const)).mp hae
  apply hφne
  ext t
  exact congrFun heq t

/-- The approximants `R e^{-2πi b R s} T_a^λ F_R (x, R s)`, where `F_R(x, t)` is `G(x)` times the
time profile. -/
private noncomputable def deLeeuw_approx {n : ℕ} (lam a : ℝ)
    (G : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (φ : 𝓢(ℝ, ℂ)) (b R : ℝ) (hR : R ≠ 0)
    (q : EuclideanSpace ℝ (Fin n) × ℝ) : ℂ :=
  (R : ℂ) * (WaveRep.phase (-(b * (R * q.2))) *
    coneOp lam a (DeLeeuwAux.timeTensor G (DeLeeuwAux.timeProfile φ b R hR))
      (joinTime q.1 (0 + R * q.2)))

private theorem deLeeuw_continuous_coneOp {n : ℕ} (lam a : ℝ) (f : 𝓢(Spacetime n, ℂ)) :
    Continuous (coneOp lam a f) :=
  continuous_fourierInv_any _

private theorem deLeeuw_measurable_approx {n : ℕ} (lam a : ℝ)
    (G : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (φ : 𝓢(ℝ, ℂ)) (b R : ℝ) (hR : R ≠ 0) :
    Measurable (deLeeuw_approx lam a G φ b R hR) := by
  have h1 : Measurable fun q : EuclideanSpace ℝ (Fin n) × ℝ =>
      WaveRep.phase (-(b * (R * q.2))) :=
    (WaveRep.continuous_phase.comp (by fun_prop)).measurable
  exact (h1.mul ((deLeeuw_continuous_coneOp lam a _).measurable.comp
    (DeLeeuwAux.measurable_joinTime_affine 0 R))).const_mul _

private theorem deLeeuw_approx_slab {n : ℕ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ < c₂)
    (G : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (φ : 𝓢(ℝ, ℂ))
    (hφsupport : ∀ u : ℝ, (c₂ - c₁) / 4 ≤ |u| → 𝓕 φ u = 0)
    {R : ℝ} (hR : 1 ≤ R) (hR0 : R ≠ 0) (w : Spacetime n)
    (hw : 𝓕 (DeLeeuwAux.timeTensor G
      (DeLeeuwAux.timeProfile φ ((c₁ + c₂) / 2) R hR0)) w ≠ 0) :
    |temporal w| ∈ Icc c₁ c₂ := by
  rw [← DeLeeuwAux.joinTime_parts w, DeLeeuwAux.fourier_timeTensor,
    DeLeeuwAux.fourier_timeProfile] at hw
  exact deLeeuw_frequency_bump_slab hc₁ hc hR hφsupport (right_ne_zero_of_mul hw)

private theorem deLeeuw_scaled_arith {r K C A B : ℝ≥0∞} (h : A ≤ C * B) :
    r * (K * A) ≤ C * (r * (K * B)) :=
  (mul_le_mul_right (mul_le_mul_right h K) r).trans_eq (by rw [mul_left_comm K, mul_left_comm r])

private theorem deLeeuw_eLpNorm_of_norm_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {P : ℝ≥0∞} (c : ℂ) {T U : X → ℂ} (hU : Measurable U) (hT : Measurable T)
    (hUT : ∀ q, ‖U q‖ = ‖c • T q‖) :
    eLpNorm U P μ = ‖c‖ₑ * eLpNorm T P μ := by
  rw [← eLpNorm_const_smul]
  exact eLpNorm_congr_norm_ae hU.aestronglyMeasurable
    (hT.const_smul c).aestronglyMeasurable (.of_forall hUT)

private theorem deLeeuw_measurable_dilate {n : ℕ} {R : ℝ} {T : Spacetime n → ℂ}
    (hT : Measurable T) :
    Measurable fun q : EuclideanSpace ℝ (Fin n) × ℝ => T (joinTime q.1 (0 + R * q.2)) :=
  hT.comp (DeLeeuwAux.measurable_joinTime_affine 0 R)

/-- An `L^p` bound on `ℝ^{n+1}` is kept under a dilation of the time variable. -/
private theorem deLeeuw_scaled_bound {n : ℕ} {P C : ℝ≥0∞} {R : ℝ} (hR : 0 < R)
    {T F : Spacetime n → ℂ} (hT : Measurable T) (hF : Measurable F)
    {U V : EuclideanSpace ℝ (Fin n) × ℝ → ℂ} (hU : Measurable U) (hV : Measurable V)
    (hUT : ∀ q, ‖U q‖ = ‖(R : ℂ) • T (joinTime q.1 (0 + R * q.2))‖)
    (hFV : ∀ q, ‖V q‖ = ‖(R : ℂ) • F (joinTime q.1 (0 + R * q.2))‖)
    (h : eLpNorm T P ≤ C * eLpNorm F P) :
    eLpNorm U P (volume.prod volume) ≤ C * eLpNorm V P (volume.prod volume) := by
  obtain ⟨K, hK⟩ := DeLeeuwAux.exists_eLpNorm_joinTime_affine n 0 hR P
  have h1 := (deLeeuw_eLpNorm_of_norm_eq (P := P) (μ := volume.prod volume) (R : ℂ) hU
    (deLeeuw_measurable_dilate hT) hUT).trans (congrArg _ (hK T hT))
  have h2 := (deLeeuw_eLpNorm_of_norm_eq (P := P) (μ := volume.prod volume) (R : ℂ) hV
    (deLeeuw_measurable_dilate hF) hFV).trans (congrArg _ (hK F hF))
  exact (h1.trans_le (deLeeuw_scaled_arith h)).trans_eq (congrArg _ h2.symm)

private theorem deLeeuw_norm_approx {n : ℕ} (lam a : ℝ)
    (G : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (φ : 𝓢(ℝ, ℂ)) (b R : ℝ) (hR : R ≠ 0)
    (q : EuclideanSpace ℝ (Fin n) × ℝ) :
    ‖deLeeuw_approx lam a G φ b R hR q‖ = ‖(R : ℂ) •
      coneOp lam a (DeLeeuwAux.timeTensor G (DeLeeuwAux.timeProfile φ b R hR))
        (joinTime q.1 (0 + R * q.2))‖ := by
  rw [deLeeuw_approx, smul_eq_mul, norm_mul, norm_mul, WaveRep.norm_phase, one_mul, norm_mul]

private theorem deLeeuw_norm_input {n : ℕ}
    (G : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (φ : 𝓢(ℝ, ℂ)) (b : ℝ) {R : ℝ} (hR : 0 < R)
    (q : EuclideanSpace ℝ (Fin n) × ℝ) :
    ‖G q.1 * φ q.2‖ = ‖(R : ℂ) •
      DeLeeuwAux.timeTensor G (DeLeeuwAux.timeProfile φ b R hR.ne')
        (joinTime q.1 (0 + R * q.2))‖ := by
  have h := congrArg norm (DeLeeuwAux.timeProfile_apply φ b hR q.2)
  rw [norm_mul, norm_mul, WaveRep.norm_phase, one_mul] at h
  rw [DeLeeuwAux.timeTensor_joinTime, zero_add, smul_eq_mul, norm_mul, norm_mul, norm_mul, ← h]
  ring

/-- The norms of the approximants: both sides of the hypothesis scale in the same way. -/
private theorem deLeeuw_approx_bound {n : ℕ} {p : ℝ} (hp : 0 < p) {lam a : ℝ} {C : ℝ≥0}
    (G : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (φ : 𝓢(ℝ, ℂ)) (b : ℝ) {R : ℝ} (hR : 0 < R)
    (h : eLpNorm (coneOp lam a (DeLeeuwAux.timeTensor G (DeLeeuwAux.timeProfile φ b R hR.ne')))
        (ENNReal.ofReal p) ≤
      C * eLpNorm (DeLeeuwAux.timeTensor G (DeLeeuwAux.timeProfile φ b R hR.ne'))
        (ENNReal.ofReal p)) :
    eLpNorm (deLeeuw_approx lam a G φ b R hR.ne') (ENNReal.ofReal p) (volume.prod volume) ≤
      (C * eLpNorm G (ENNReal.ofReal p)) * eLpNorm φ (ENNReal.ofReal p) := by
  have hGφ : Measurable fun q : EuclideanSpace ℝ (Fin n) × ℝ => G q.1 * φ q.2 :=
    (G.continuous.measurable.comp measurable_fst).mul (φ.continuous.measurable.comp measurable_snd)
  have h1 := deLeeuw_scaled_bound hR (deLeeuw_continuous_coneOp lam a _).measurable
    (DeLeeuwAux.timeTensor G (DeLeeuwAux.timeProfile φ b R hR.ne')).continuous.measurable
    (deLeeuw_measurable_approx lam a G φ b R hR.ne') hGφ
    (deLeeuw_norm_approx lam a G φ b R hR.ne') (deLeeuw_norm_input G φ b hR) h
  rwa [deLeeuw_eLpNorm_tensor volume volume G.continuous.measurable φ.continuous.measurable hp,
    ← mul_assoc] at h1

/-- The integrand of the limit without the symbol. -/
private noncomputable def deLeeuw_density {n : ℕ}
    (G : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (φ : 𝓢(ℝ, ℂ)) (x : EuclideanSpace ℝ (Fin n)) (s : ℝ)
    (q : EuclideanSpace ℝ (Fin n) × ℝ) : ℂ :=
  (WaveRep.phase ⟪q.1, x⟫ * 𝓕 G q.1) * (WaveRep.phase (q.2 * s) * 𝓕 φ q.2)

private theorem deLeeuw_integrable_density {n : ℕ}
    (G : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (φ : 𝓢(ℝ, ℂ)) (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    Integrable (deLeeuw_density G φ x s) (volume.prod volume) := by
  have h1 : Integrable fun ξ : EuclideanSpace ℝ (Fin n) => WaveRep.phase ⟪ξ, x⟫ * 𝓕 G ξ := by
    refine (𝓕 G).integrable.mono ((WaveRep.continuous_phase.comp (by fun_prop)).mul
      (𝓕 G).continuous).aestronglyMeasurable (.of_forall fun ξ => ?_)
    rw [norm_mul, WaveRep.norm_phase, one_mul]
  have h2 : Integrable fun v : ℝ => WaveRep.phase (v * s) * 𝓕 φ v := by
    refine (𝓕 φ).integrable.mono ((WaveRep.continuous_phase.comp (by fun_prop)).mul
      (𝓕 φ).continuous).aestronglyMeasurable (.of_forall fun v => ?_)
    rw [norm_mul, WaveRep.norm_phase, one_mul]
  exact h1.mul_prod h2

/-- Fourier inversion for the approximants after the substitution `τ = b + v/R`. -/
private theorem deLeeuw_approx_eq {n : ℕ} (lam a : ℝ)
    (G : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (φ : 𝓢(ℝ, ℂ)) (b : ℝ) {R : ℝ} (hR : 0 < R)
    (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    deLeeuw_approx lam a G φ b R hR.ne' (x, s) =
      ∫ q : EuclideanSpace ℝ (Fin n) × ℝ,
        (coneSymbol lam a (joinTime q.1 (b + R⁻¹ * q.2)) : ℂ) * deLeeuw_density G φ x s q
          ∂(volume.prod volume) := by
  set F := DeLeeuwAux.timeTensor G (DeLeeuwAux.timeProfile φ b R hR.ne') with hF
  let z : Spacetime n := joinTime x (0 + R * s)
  let g : Spacetime n → ℂ := fun w =>
    WaveRep.phase (inner ℝ w z) * ((coneSymbol lam a w : ℂ) * 𝓕 F w)
  have hg : Measurable g :=
    (WaveRep.continuous_phase.comp (by fun_prop)).measurable.mul
      ((Complex.measurable_ofReal.comp (measurable_coneSymbol lam a)).mul
        (𝓕 F).continuous.measurable)
  have h1 : coneOp lam a F z = ∫ w, g w := by
    rw [coneOp, WaveRep.fourierInv_eq_phase]
  have h2 := DeLeeuwAux.integral_joinTime_affine b (inv_pos.2 hR) hg
  rw [inv_inv, ← h1] at h2
  have h3 : deLeeuw_approx lam a G φ b R hR.ne' (x, s) =
      WaveRep.phase (-(b * (R * s))) * ((R : ℂ) * coneOp lam a F z) := by
    simp only [deLeeuw_approx, ← hF, z]
    ring
  rw [h3, ← h2, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun q => ?_)
  have h4 : R * (b + R⁻¹ * q.2 - b) = q.2 := by field_simp; ring
  have h5 : (inner ℝ q.1 x + (b + R⁻¹ * q.2) * (0 + R * s) : ℝ) =
      inner ℝ q.1 x + (b * (R * s) + q.2 * s) := by field_simp; ring
  have h6 : WaveRep.phase (-(b * (R * s))) * WaveRep.phase (b * (R * s)) = 1 := by
    rw [← WaveRep.phase_add, neg_add_cancel]
    simp [WaveRep.phase]
  simp only [g, z, WaveRep.inner_joinTime, hF, DeLeeuwAux.fourier_timeTensor,
    DeLeeuwAux.fourier_timeProfile, h4, h5, WaveRep.phase_add, deLeeuw_density]
  linear_combination (WaveRep.phase (inner ℝ q.1 x) * WaveRep.phase (q.2 * s) *
    ((coneSymbol lam a (joinTime q.1 (b + R⁻¹ * q.2)) : ℂ) * (𝓕 G q.1 * 𝓕 φ q.2))) * h6

/-- The limit integral splits. -/
private theorem deLeeuw_limit_eq {n : ℕ} (lam r : ℝ)
    (G : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (φ : 𝓢(ℝ, ℂ)) (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    ∫ q : EuclideanSpace ℝ (Fin n) × ℝ,
        (ballSymbol lam (r⁻¹ • q.1) : ℂ) * deLeeuw_density G φ x s q ∂(volume.prod volume) =
      (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) =>
        (ballSymbol lam (r⁻¹ • ξ) : ℂ) * 𝓕 G ξ)) x * φ s := by
  rw [WaveRep.fourierInv_eq_phase, DeLeeuwAux.schwartz_eq_phase φ s, ← integral_prod_mul]
  refine integral_congr_ae (.of_forall fun q => ?_)
  simp only [deLeeuw_density]
  ring

/-- The symbols converge off the sphere, that is almost everywhere. -/
private theorem deLeeuw_ae_symbol_tendsto {n : ℕ} {lam a b : ℝ} (hlam : 0 ≤ lam) (ha : 0 < a)
    (hb : 0 < b) {R : ℕ → ℝ} (hR : Tendsto (fun j => (R j)⁻¹) atTop (𝓝 0)) :
    ∀ᵐ q : EuclideanSpace ℝ (Fin n) × ℝ ∂(volume.prod volume),
      Tendsto (fun j => coneSymbol lam a (joinTime q.1 (b + (R j)⁻¹ * q.2))) atTop
        (𝓝 (ballSymbol lam ((a * b)⁻¹ • q.1))) := by
  have h1 : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n), ‖ξ‖ ≠ a * b := by
    have h := Measure.addHaar_sphere_of_ne_zero (volume : Measure (EuclideanSpace ℝ (Fin n))) 0
      (mul_pos ha hb).ne'
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with ξ hξ hn
    exact hξ (mem_sphere_zero_iff_norm.2 hn)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1] with q hq
  refine deLeeuw_coneSymbol_tendsto hlam ha hb q.1 ?_ ?_ hq
  · simp only [WaveRep.spatialNorm_joinTime]
    exact tendsto_const_nhds
  · simp only [WaveRep.temporal_joinTime]
    simpa using (hR.mul_const q.2).const_add b

/-- The analytic construction of normalized outputs; unlike the cancellation step,
it does not require that the temporal profile be nonzero. -/
private theorem deLeeuw_exists_normalized_approximants_core
    {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {lam a c₁ c₂ : ℝ} (hlam : 0 ≤ lam)
    (ha : 0 < a) (hc₁ : 0 < c₁) (hc : c₁ < c₂) {C : ℝ≥0}
    (h : ∀ f : 𝓢(Spacetime n, ℂ),
      (∀ w, 𝓕 f w ≠ 0 → |temporal w| ∈ Icc c₁ c₂) →
      eLpNorm (coneOp lam a f) (ENNReal.ofReal p) ≤
        C * eLpNorm f (ENNReal.ofReal p))
    (G : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (φ : 𝓢(ℝ, ℂ))
    (hφsupport : ∀ u : ℝ, (c₂ - c₁) / 4 ≤ |u| → 𝓕 φ u = 0) :
    ∃ u : ℕ → (EuclideanSpace ℝ (Fin n) × ℝ) → ℂ,
      (∀ j, AEStronglyMeasurable (u j)
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod
          (volume : Measure ℝ))) ∧
      (∀ z, Tendsto (fun j => u j z) atTop
        (𝓝 ((𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) =>
          (ballSymbol lam ((a * ((c₁ + c₂) / 2))⁻¹ • ξ) : ℂ) *
            𝓕 G ξ)) z.1 * φ z.2))) ∧
      (∀ j, eLpNorm (u j) (ENNReal.ofReal p)
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod
          (volume : Measure ℝ)) ≤
        (C * eLpNorm G (ENNReal.ofReal p)) *
          eLpNorm φ (ENNReal.ofReal p)) := by
  have hb : 0 < (c₁ + c₂) / 2 := by linarith
  have hR : ∀ j : ℕ, 0 < (j : ℝ) + 1 := fun j => by positivity
  have hR1 : ∀ j : ℕ, 1 ≤ (j : ℝ) + 1 := fun j => by
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hlim : Tendsto (fun j : ℕ => ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine ⟨fun j => deLeeuw_approx lam a G φ ((c₁ + c₂) / 2) ((j : ℝ) + 1) (hR j).ne',
    fun j => (deLeeuw_measurable_approx lam a G φ _ _ _).aestronglyMeasurable, ?_, fun j => ?_⟩
  · rintro ⟨x, s⟩
    simp only [deLeeuw_approx_eq lam a G φ _ (hR _) x s]
    rw [← deLeeuw_limit_eq lam (a * ((c₁ + c₂) / 2)) G φ x s]
    refine deLeeuw_integral_symbol_tendsto (volume.prod volume)
      (fun j => (measurable_coneSymbol lam a).comp
        (DeLeeuwAux.measurable_joinTime_affine _ _))
      (fun j => .of_forall fun q => ?_) (deLeeuw_integrable_density G φ x s)
      (deLeeuw_ae_symbol_tendsto hlam ha hb hlim)
    rw [abs_of_nonneg (coneSymbol_nonneg lam a _)]
    exact coneSymbol_le_one hlam a _
  · exact deLeeuw_approx_bound (by linarith) G φ _ (hR j)
      (h _ fun w hw => deLeeuw_approx_slab hc₁ hc G φ hφsupport (hR1 j) (hR j).ne' w hw)

/-- Construction and convergence of the demodulated, temporally rescaled cone outputs.
The remaining construction uses the volume-preserving splitting of spacetime and
Schwartz test functions with temporal Fourier support in the prescribed slab. -/
private theorem deLeeuw_exists_normalized_approximants
    {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {lam a c₁ c₂ : ℝ} (hlam : 0 ≤ lam)
    (ha : 0 < a) (hc₁ : 0 < c₁) (hc : c₁ < c₂) {C : ℝ≥0}
    (h : ∀ f : 𝓢(Spacetime n, ℂ),
      (∀ w, 𝓕 f w ≠ 0 → |temporal w| ∈ Icc c₁ c₂) →
      eLpNorm (coneOp lam a f) (ENNReal.ofReal p) ≤
        C * eLpNorm f (ENNReal.ofReal p))
    (G : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (φ : 𝓢(ℝ, ℂ)) (hφne : φ ≠ 0)
    (hφsupport : ∀ u : ℝ, (c₂ - c₁) / 4 ≤ |u| → 𝓕 φ u = 0) :
    ∃ u : ℕ → (EuclideanSpace ℝ (Fin n) × ℝ) → ℂ,
      eLpNorm φ (ENNReal.ofReal p) ≠ 0 ∧
      (∀ j, AEStronglyMeasurable (u j)
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod
          (volume : Measure ℝ))) ∧
      (∀ z, Tendsto (fun j => u j z) atTop
        (𝓝 ((𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) =>
          (ballSymbol lam ((a * ((c₁ + c₂) / 2))⁻¹ • ξ) : ℂ) *
            𝓕 G ξ)) z.1 * φ z.2))) ∧
      (∀ j, eLpNorm (u j) (ENNReal.ofReal p)
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod
          (volume : Measure ℝ)) ≤
        (C * eLpNorm G (ENNReal.ofReal p)) *
          eLpNorm φ (ENNReal.ofReal p)) := by
  have hφ0 := deLeeuw_temporal_norm_ne_zero hp φ hφne
  obtain ⟨u, hu, hlim, hb⟩ :=
    deLeeuw_exists_normalized_approximants_core
      hp hlam ha hc₁ hc h G φ hφsupport
  exact ⟨u, hφ0, hu, hlim, hb⟩

/-- The analytic restriction step with a nonzero temporal frequency cutoff supplied. -/
private theorem deLeeuw_horizontal_bound_of_frequency_bump
    {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {lam a c₁ c₂ : ℝ} (hlam : 0 ≤ lam)
    (ha : 0 < a) (hc₁ : 0 < c₁) (hc : c₁ < c₂) {C : ℝ≥0}
    (h : ∀ f : 𝓢(Spacetime n, ℂ),
      (∀ w, 𝓕 f w ≠ 0 → |temporal w| ∈ Icc c₁ c₂) →
      eLpNorm (coneOp lam a f) (ENNReal.ofReal p) ≤
        C * eLpNorm f (ENNReal.ofReal p))
    (ψ : 𝓢(ℝ, ℂ)) (hψ0 : ψ 0 = 1)
    (hψsupport : ∀ u : ℝ, (c₂ - c₁) / 4 ≤ |u| → ψ u = 0)
    (G : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    eLpNorm
      (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) =>
        (ballSymbol lam ((a * ((c₁ + c₂) / 2))⁻¹ • ξ) : ℂ) * 𝓕 G ξ))
      (ENNReal.ofReal p) ≤
        C * eLpNorm G (ENNReal.ofReal p) := by
  obtain ⟨φ, hφne, hφfourier, hφsupport⟩ :=
    deLeeuw_temporal_profile ψ hψ0 hψsupport
  obtain ⟨u, hφ0, hu, hlim, hb⟩ :=
    deLeeuw_exists_normalized_approximants
      hp hlam ha hc₁ hc h G φ hφne hφsupport
  have hφtop : eLpNorm φ (ENNReal.ofReal p) ≠ ⊤ :=
    (φ.memLp (ENNReal.ofReal p)).eLpNorm_ne_top
  have hscale :
      Measurable (fun ξ : EuclideanSpace ℝ (Fin n) =>
        (a * ((c₁ + c₂) / 2))⁻¹ • ξ) := by
    fun_prop
  have hH :
      Measurable
        (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) =>
          (ballSymbol lam ((a * ((c₁ + c₂) / 2))⁻¹ • ξ) : ℂ) *
            𝓕 G ξ)) := by
    apply deLeeuw_measurable_inverseIntegral
    exact
      (Complex.continuous_ofReal.measurable.comp
        ((deLeeuw_measurable_ballSymbol lam).comp hscale)).mul
        (𝓕 G).continuous.measurable
  exact deLeeuw_tensor_bound_of_tendsto
    (volume : Measure (EuclideanSpace ℝ (Fin n))) (volume : Measure ℝ)
    hH φ.continuous.measurable (by linarith : 0 < p)
    hφ0 hφtop hu hlim hb

/-- The remaining analytic restriction step, before spatial dilation is cancelled. -/
private theorem deLeeuw_horizontal_bound {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {lam a c₁ c₂ : ℝ} (hlam : 0 ≤ lam)
    (ha : 0 < a) (hc₁ : 0 < c₁) (hc : c₁ < c₂) {C : ℝ≥0}
    (h : ∀ f : 𝓢(Spacetime n, ℂ),
      (∀ w, 𝓕 f w ≠ 0 → |temporal w| ∈ Icc c₁ c₂) →
      eLpNorm (coneOp lam a f) (ENNReal.ofReal p) ≤
        C * eLpNorm f (ENNReal.ofReal p))
    (G : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    eLpNorm
      (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) =>
        (ballSymbol lam ((a * ((c₁ + c₂) / 2))⁻¹ • ξ) : ℂ) * 𝓕 G ξ))
      (ENNReal.ofReal p) ≤
        C * eLpNorm G (ENNReal.ofReal p) := by
  have hδ : 0 < (c₂ - c₁) / 4 := by
    linarith
  obtain ⟨ψ, hψ0, hψsupport⟩ := deLeeuw_exists_frequency_bump hδ
  exact deLeeuw_horizontal_bound_of_frequency_bump
    hp hlam ha hc₁ hc h ψ hψ0 hψsupport G

set_option maxHeartbeats 2000000 in
/-- An `L^p` bound for the cone multiplier on inputs with temporal frequencies in a slab gives the
same bound for the Bochner-Riesz multiplier. -/
theorem ball_bound_of_cone_bound {n : ℕ} {p : ℝ} (hp : 1 ≤ p) {lam a c₁ c₂ : ℝ} (hlam : 0 ≤ lam)
    (ha : 0 < a) (hc₁ : 0 < c₁) (hc : c₁ < c₂) {C : ℝ≥0}
    (h : ∀ f : 𝓢(Spacetime n, ℂ), (∀ w, 𝓕 f w ≠ 0 → |temporal w| ∈ Icc c₁ c₂) →
      eLpNorm (coneOp lam a f) (ENNReal.ofReal p) ≤ C * eLpNorm f (ENNReal.ofReal p))
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    eLpNorm (ballOp lam g) (ENNReal.ofReal p) ≤ C * eLpNorm g (ENNReal.ofReal p) := by
  by_cases hg : g = 0
  · subst g
    rw [deLeeuw_ballOp_zero]
    simp
  let τ₀ : ℝ := (c₁ + c₂) / 2
  let r : ℝ := a * τ₀
  have hτ₀ : 0 < τ₀ := by
    dsimp [τ₀]
    linarith
  have hr : 0 < r := mul_pos ha hτ₀
  let G : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (deLeeuw_dilationEquiv n r hr.ne') g
  have hG_apply (x : EuclideanSpace ℝ (Fin n)) :
      G x = g (r • x) := by
    rfl
  have hG_norm :
      eLpNorm G (ENNReal.ofReal p) =
        ENNReal.ofReal ((r ^ n)⁻¹) ^ (1 / (ENNReal.ofReal p).toReal) *
          eLpNorm g (ENNReal.ofReal p) := by
    change eLpNorm (fun x : EuclideanSpace ℝ (Fin n) => g (r • x))
        (ENNReal.ofReal p) =
      ENNReal.ofReal ((r ^ n)⁻¹) ^ (1 / (ENNReal.ofReal p).toReal) *
        eLpNorm g (ENNReal.ofReal p)
    exact deLeeuw_eLpNorm_dilate g g.continuous.measurable (ENNReal.ofReal p) hr
  have hG_fourier (ξ : EuclideanSpace ℝ (Fin n)) :
      𝓕 G ξ = (r ^ n)⁻¹ • 𝓕 g (r⁻¹ • ξ) := by
    simp only [SchwartzMap.fourier_coe]
    change 𝓕 (fun x : EuclideanSpace ℝ (Fin n) => g (r • x)) ξ =
      (r ^ n)⁻¹ • 𝓕 (g : EuclideanSpace ℝ (Fin n) → ℂ) (r⁻¹ • ξ)
    exact deLeeuw_fourier_dilate
      (g : EuclideanSpace ℝ (Fin n) → ℂ) hr ξ
  have hscaled_integral (x : EuclideanSpace ℝ (Fin n)) :
      (∫ ξ, Real.fourierChar ⟪ξ, x⟫ •
        ((ballSymbol lam (r⁻¹ • ξ) : ℂ) *
          ((r ^ n)⁻¹ • 𝓕 g (r⁻¹ • ξ)))) =
        ∫ ξ, Real.fourierChar ⟪ξ, r • x⟫ •
          ((ballSymbol lam ξ : ℂ) * 𝓕 g ξ) := by
    exact deLeeuw_inverseIntegral_scaled_symbol
      (fun ξ => (ballSymbol lam ξ : ℂ)) (fun ξ => 𝓕 g ξ) hr x
  have hscaled_op (x : EuclideanSpace ℝ (Fin n)) :
      (𝓕⁻ (fun ξ => (ballSymbol lam (r⁻¹ • ξ) : ℂ) * 𝓕 G ξ)) x =
        ballOp lam g (r • x) := by
    rw [Real.fourierInv_eq_fourier_neg, Real.fourier_eq,
      deLeeuw_ballOp_apply]
    simp only [inner_neg_right, neg_neg]
    simp_rw [hG_fourier]
    exact hscaled_integral x
  let q : ℝ≥0∞ :=
    ENNReal.ofReal ((r ^ n)⁻¹) ^ (1 / (ENNReal.ofReal p).toReal)
  have hq0 : q ≠ 0 := by
    dsimp [q]
    positivity
  have hqtop : q ≠ ⊤ := by
    dsimp [q]
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have hball_norm :
      eLpNorm (fun x => ballOp lam g (r • x)) (ENNReal.ofReal p) =
        q * eLpNorm (ballOp lam g) (ENNReal.ofReal p) := by
    exact deLeeuw_eLpNorm_dilate
      (ballOp lam g) (deLeeuw_measurable_ballOp lam g) (ENNReal.ofReal p) hr
  have hrestriction :
      eLpNorm
        (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) =>
          (ballSymbol lam (r⁻¹ • ξ) : ℂ) * 𝓕 G ξ))
        (ENNReal.ofReal p) ≤ C * eLpNorm G (ENNReal.ofReal p) := by
    exact deLeeuw_horizontal_bound hp hlam ha hc₁ hc h G
  have hscaled_bound :
      q * eLpNorm (ballOp lam g) (ENNReal.ofReal p) ≤
        q * (C * eLpNorm g (ENNReal.ofReal p)) := by
    calc
      q * eLpNorm (ballOp lam g) (ENNReal.ofReal p) =
          eLpNorm (fun x => ballOp lam g (r • x)) (ENNReal.ofReal p) :=
        hball_norm.symm
      _ = eLpNorm
          (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) =>
            (ballSymbol lam (r⁻¹ • ξ) : ℂ) * 𝓕 G ξ))
          (ENNReal.ofReal p) := by
        apply congrArg (fun f : EuclideanSpace ℝ (Fin n) → ℂ =>
          eLpNorm f (ENNReal.ofReal p)
            (volume : Measure (EuclideanSpace ℝ (Fin n))))
        funext x
        exact (hscaled_op x).symm
      _ ≤ C * eLpNorm G (ENNReal.ofReal p) := hrestriction
      _ = q * (C * eLpNorm g (ENNReal.ofReal p)) := by
        rw [hG_norm]
        exact mul_left_comm _ _ _
  have hcancel := mul_le_mul_of_nonneg_left hscaled_bound
    (show (0 : ℝ≥0∞) ≤ q⁻¹ from bot_le)
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hq0 hqtop, one_mul] using hcancel

end ConeMultiplier
