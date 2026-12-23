/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Upper.JoinTime
public import ConeMultiplier.Upper.WavePointwiseCoords

/-!
# Test functions `G(x) η(t)` on `ℝ^{n+1}` and affine changes of the time variable

`timeTensor G η` is the Schwartz function `(x, t) ↦ G(x) η(t)`, and `timeProfile φ b R` is the
Schwartz function on `ℝ` with the Fourier transform `τ ↦ 𝓕 φ (R (τ - b))`.
-/

@[expose] public section

namespace ConeMultiplier.DeLeeuwAux

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.Wave
open scoped ENNReal NNReal SchwartzMap FourierTransform

/-! ## The product of two Schwartz functions in separate variables -/

section Tensor

variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_decay (f : 𝓢(E, ℂ)) (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ m, ∀ x, (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ i f x‖ ≤ C :=
  ⟨2 ^ k * ((Finset.Iic (k, m)).sup fun q => SchwartzMap.seminorm ℝ q.1 q.2) f, by positivity,
    fun _ hi x => SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, m)) le_rfl hi f x⟩

theorem norm_iteratedFDeriv_comp_clm_le (L : D →L[ℝ] E) (f : 𝓢(E, ℂ)) (i : ℕ) (x : D) :
    ‖iteratedFDeriv ℝ i (fun y => f (L y)) x‖ ≤ ‖iteratedFDeriv ℝ i f (L x)‖ * ‖L‖ ^ i := by
  have h := L.iteratedFDeriv_comp_right (f.smooth ⊤) x (i := i) (mod_cast le_top)
  change ‖iteratedFDeriv ℝ i (f ∘ L) x‖ ≤ _
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq ?_
  simp

theorem decay_factor {L : D →L[ℝ] E} {f : 𝓢(E, ℂ)} {k i : ℕ} {A : ℝ} {z : D}
    (h : (1 + ‖L z‖) ^ k * ‖iteratedFDeriv ℝ i f (L z)‖ ≤ A) :
    (1 + ‖L z‖) ^ k * ‖iteratedFDeriv ℝ i (fun y => f (L y)) z‖ ≤ A * ‖L‖ ^ i := by
  calc (1 + ‖L z‖) ^ k * ‖iteratedFDeriv ℝ i (fun y => f (L y)) z‖
      ≤ (1 + ‖L z‖) ^ k * (‖iteratedFDeriv ℝ i f (L z)‖ * ‖L‖ ^ i) :=
        mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_comp_clm_le L f i z) (by positivity)
    _ = (1 + ‖L z‖) ^ k * ‖iteratedFDeriv ℝ i f (L z)‖ * ‖L‖ ^ i := by ring
    _ ≤ A * ‖L‖ ^ i := mul_le_mul_of_nonneg_right h (by positivity)

theorem tensor_decay {P : D →L[ℝ] E} {Q : D →L[ℝ] F} (hPQ : ∀ z, ‖z‖ ≤ ‖P z‖ + ‖Q z‖)
    (f : 𝓢(E, ℂ)) (g : 𝓢(F, ℂ)) (k m : ℕ) :
    ∃ C : ℝ, ∀ z, ‖z‖ ^ k * ‖iteratedFDeriv ℝ m (fun y => f (P y) * g (Q y)) z‖ ≤ C := by
  obtain ⟨A, hA, h1⟩ := exists_decay f k m
  obtain ⟨B, hB, h2⟩ := exists_decay g k m
  refine ⟨∑ i ∈ Finset.range (m + 1),
    (m.choose i : ℝ) * (A * ‖P‖ ^ i) * (B * ‖Q‖ ^ (m - i)), fun z => ?_⟩
  have hz : ‖z‖ ^ k ≤ (1 + ‖P z‖) ^ k * (1 + ‖Q z‖) ^ k := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg z) ?_ k
    nlinarith [hPQ z, mul_nonneg (norm_nonneg (P z)) (norm_nonneg (Q z))]
  have hf : ContDiff ℝ (⊤ : ℕ∞) fun y => f (P y) := (f.smooth ⊤).comp P.contDiff
  have hg : ContDiff ℝ (⊤ : ℕ∞) fun y => g (Q y) := (g.smooth ⊤).comp Q.contDiff
  have h := norm_iteratedFDeriv_mul_le hf hg z (n := m) (mod_cast le_top)
  refine (mul_le_mul hz h (norm_nonneg _) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have ha := decay_factor (L := P) (z := z) (h1 i hi' (P z))
  have hb := decay_factor (L := Q) (z := z) (h2 (m - i) (Nat.sub_le m i) (Q z))
  have hab := mul_le_mul ha hb (by positivity) (by positivity)
  calc (1 + ‖P z‖) ^ k * (1 + ‖Q z‖) ^ k * ((m.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun y => f (P y)) z‖ *
        ‖iteratedFDeriv ℝ (m - i) (fun y => g (Q y)) z‖)
      = (m.choose i : ℝ) * ((1 + ‖P z‖) ^ k * ‖iteratedFDeriv ℝ i (fun y => f (P y)) z‖ *
        ((1 + ‖Q z‖) ^ k * ‖iteratedFDeriv ℝ (m - i) (fun y => g (Q y)) z‖)) := by ring
    _ ≤ (m.choose i : ℝ) * (A * ‖P‖ ^ i * (B * ‖Q‖ ^ (m - i))) :=
        mul_le_mul_of_nonneg_left hab (by positivity)
    _ = (m.choose i : ℝ) * (A * ‖P‖ ^ i) * (B * ‖Q‖ ^ (m - i)) := by ring

/-- The Schwartz function `z ↦ f(P z) g(Q z)`, for linear maps `P`, `Q` that together control
`z`. -/
noncomputable def tensor (P : D →L[ℝ] E) (Q : D →L[ℝ] F) (hPQ : ∀ z, ‖z‖ ≤ ‖P z‖ + ‖Q z‖)
    (f : 𝓢(E, ℂ)) (g : 𝓢(F, ℂ)) : 𝓢(D, ℂ) where
  toFun z := f (P z) * g (Q z)
  smooth' := ((f.smooth ⊤).comp P.contDiff).mul ((g.smooth ⊤).comp Q.contDiff)
  decay' := tensor_decay hPQ f g

end Tensor

/-! ## The product `G(x) η(t)` -/

variable {n : ℕ}

/-- `(x, t) ↦ x` as a continuous linear map. -/
noncomputable def spacePart (n : ℕ) : Spacetime n →L[ℝ] Space n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => WithLp.toLp 2 fun i : Fin n => w i.castSucc
      map_add' := fun v w => by ext i; simp
      map_smul' := fun c w => by ext i; simp }

/-- `(x, t) ↦ t` as a continuous linear map. -/
noncomputable def timePart (n : ℕ) : Spacetime n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => w (Fin.last n)
      map_add' := fun v w => by simp
      map_smul' := fun c w => by simp }

theorem spacePart_joinTime (x : Space n) (t : ℝ) : spacePart n (joinTime x t) = x := by
  ext i
  change joinTime x t i.castSucc = x i
  exact joinTime_castSucc x t i

theorem timePart_joinTime (x : Space n) (t : ℝ) : timePart n (joinTime x t) = t :=
  joinTime_last x t

theorem joinTime_parts (w : Spacetime n) : joinTime (spacePart n w) (timePart n w) = w := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [joinTime_last]; rfl
  · rw [joinTime_castSucc]; rfl

theorem norm_le_parts (w : Spacetime n) : ‖w‖ ≤ ‖spacePart n w‖ + ‖timePart n w‖ := by
  have h := WaveRep.norm_sq_joinTime (spacePart n w) (timePart n w)
  rw [joinTime_parts] at h
  refine WaveRep.le_of_sq_le_sq' ?_ (by positivity)
  rw [h, Real.norm_eq_abs, add_sq, sq_abs]
  nlinarith [mul_nonneg (norm_nonneg (spacePart n w)) (abs_nonneg (timePart n w))]

/-- The Schwartz function `(x, t) ↦ G(x) η(t)`. -/
noncomputable def timeTensor (G : 𝓢(Space n, ℂ)) (η : 𝓢(ℝ, ℂ)) : 𝓢(Spacetime n, ℂ) :=
  tensor (spacePart n) (timePart n) norm_le_parts G η

theorem timeTensor_joinTime (G : 𝓢(Space n, ℂ)) (η : 𝓢(ℝ, ℂ)) (x : Space n) (t : ℝ) :
    timeTensor G η (joinTime x t) = G x * η t := by
  change G (spacePart n (joinTime x t)) * η (timePart n (joinTime x t)) = _
  rw [spacePart_joinTime, timePart_joinTime]

theorem fourier_timeTensor (G : 𝓢(Space n, ℂ)) (η : 𝓢(ℝ, ℂ)) (ξ : Space n) (τ : ℝ) :
    𝓕 (timeTensor G η) (joinTime ξ τ) = 𝓕 G ξ * 𝓕 η τ := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
    WaveRep.fourier_eq_phase, WaveRep.integral_joinTime, WaveRep.fourier_eq_phase,
    WaveRep.fourier_real_phase, Measure.volume_eq_prod, ← integral_prod_mul]
  refine integral_congr_ae (.of_forall fun q => ?_)
  simp only [WaveRep.inner_joinTime, timeTensor_joinTime]
  rw [neg_add, WaveRep.phase_add]
  ring

/-! ## The time profile -/

/-- `t ↦ R t` as a continuous linear equivalence. -/
noncomputable def timeScale (R : ℝ) (hR : R ≠ 0) : ℝ ≃L[ℝ] ℝ where
  toFun t := R * t
  invFun t := R⁻¹ * t
  left_inv t := inv_mul_cancel_left₀ hR t
  right_inv t := mul_inv_cancel_left₀ hR t
  map_add' s t := mul_add _ _ _
  map_smul' c t := by simp only [smul_eq_mul, RingHom.id_apply]; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The Schwartz function with the Fourier transform `τ ↦ 𝓕 φ (R (τ - b))`, that is
`t ↦ R⁻¹ e^{2πi b t} φ(t/R)` for `R > 0`. -/
noncomputable def timeProfile (φ : 𝓢(ℝ, ℂ)) (b R : ℝ) (hR : R ≠ 0) : 𝓢(ℝ, ℂ) :=
  𝓕⁻ (SchwartzMap.compSubConstCLM ℂ b
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (timeScale R hR) (𝓕 φ)))

theorem fourier_timeProfile (φ : 𝓢(ℝ, ℂ)) (b R : ℝ) (hR : R ≠ 0) (τ : ℝ) :
    𝓕 (timeProfile φ b R hR) τ = 𝓕 φ (R * (τ - b)) := by
  rw [timeProfile, FourierTransform.fourier_fourierInv_eq]
  rfl

theorem schwartz_eq_phase (φ : 𝓢(ℝ, ℂ)) (t : ℝ) :
    φ t = ∫ v, WaveRep.phase (v * t) * 𝓕 φ v := by
  have h : 𝓕⁻ (𝓕 φ) = φ := FourierTransform.fourierInv_fourier_eq φ
  conv_lhs => rw [← h]
  rw [SchwartzMap.fourierInv_coe, WaveRep.fourierInv_real_phase]

theorem integral_affine (g : ℝ → ℂ) (b : ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ v, g (b + c * v) = (c⁻¹ : ℝ) • ∫ v, g v := by
  rw [Measure.integral_comp_mul_left (fun y => g (b + y)) c, abs_of_pos (inv_pos.2 hc),
    integral_add_left_eq_self g b]

theorem timeProfile_apply (φ : 𝓢(ℝ, ℂ)) (b : ℝ) {R : ℝ} (hR : 0 < R) (s : ℝ) :
    (R : ℂ) * timeProfile φ b R hR.ne' (R * s) = WaveRep.phase (b * (R * s)) * φ s := by
  have h := integral_affine (fun v => WaveRep.phase (v * (R * s)) * 𝓕 φ (R * (v - b))) b
    (inv_pos.2 hR)
  rw [inv_inv, Complex.real_smul] at h
  rw [schwartz_eq_phase (timeProfile φ b R hR.ne') (R * s), schwartz_eq_phase φ s]
  simp only [fourier_timeProfile]
  rw [← h, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun v => ?_)
  have h1 : R * (b + R⁻¹ * v - b) = v := by field_simp; ring
  have h2 : (b + R⁻¹ * v) * (R * s) = b * (R * s) + v * s := by field_simp
  simp only [h1, h2, WaveRep.phase_add]
  ring

/-! ## Affine changes of the time variable -/

theorem map_affine (b : ℝ) {c : ℝ} (hc : 0 < c) :
    Measure.map (fun s : ℝ => b + c * s) volume = ENNReal.ofReal c⁻¹ • volume := by
  have h : (fun s : ℝ => b + c * s) = (fun s => b + s) ∘ fun s => c * s := rfl
  rw [h, ← Measure.map_map (measurable_const_add b) (measurable_const_mul c),
    Real.map_volume_mul_left hc.ne', Measure.map_smul, map_add_left_eq_self,
    abs_of_pos (inv_pos.2 hc)]
  exact (measurable_const_add b).aemeasurable

theorem measurable_joinTime_affine (b c : ℝ) :
    Measurable fun q : Space n × ℝ => joinTime q.1 (b + c * q.2) :=
  measurePreserving_joinTime.measurable.comp
    (measurable_fst.prodMk (measurable_const.add (measurable_snd.const_mul c)))

theorem map_joinTime_affine (b : ℝ) {c : ℝ} (hc : 0 < c) :
    Measure.map (fun q : Space n × ℝ => joinTime q.1 (b + c * q.2)) (volume.prod volume)
      = ENNReal.ofReal c⁻¹ • volume := by
  have hm : Measurable fun s : ℝ => b + c * s := measurable_const.add (measurable_id.const_mul c)
  have h1 : Measure.map (Prod.map id fun s : ℝ => b + c * s)
      ((volume : Measure (Space n)).prod volume)
      = ENNReal.ofReal c⁻¹ • (volume : Measure (Space n)).prod volume := by
    rw [← Measure.map_prod_map _ _ measurable_id hm, Measure.map_id, map_affine b hc,
      Measure.prod_smul_right]
  have h2 : (fun q : Space n × ℝ => joinTime q.1 (b + c * q.2))
      = (fun q : Space n × ℝ => joinTime q.1 q.2) ∘ Prod.map id fun s : ℝ => b + c * s := rfl
  rw [h2, ← Measure.map_map measurePreserving_joinTime.measurable (measurable_id.prodMap hm), h1,
    Measure.map_smul, measurePreserving_joinTime.map_eq]
  exact measurePreserving_joinTime.measurable.aemeasurable

theorem integral_joinTime_affine (b : ℝ) {c : ℝ} (hc : 0 < c) {g : Spacetime n → ℂ}
    (hg : Measurable g) :
    ∫ q : Space n × ℝ, g (joinTime q.1 (b + c * q.2)) ∂(volume.prod volume)
      = ((c⁻¹ : ℝ) : ℂ) * ∫ w, g w := by
  rw [← integral_map (φ := fun q : Space n × ℝ => joinTime q.1 (b + c * q.2))
      (measurable_joinTime_affine b c).aemeasurable hg.aestronglyMeasurable,
    map_joinTime_affine b hc, integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.2 hc).le,
    Complex.real_smul]

theorem exists_eLpNorm_joinTime_affine (n : ℕ) (b : ℝ) {c : ℝ} (hc : 0 < c) (P : ℝ≥0∞) :
    ∃ K : ℝ≥0∞, ∀ g : Spacetime n → ℂ, Measurable g →
      eLpNorm (fun q : Space n × ℝ => g (joinTime q.1 (b + c * q.2))) P (volume.prod volume)
        = K * eLpNorm g P := by
  refine ⟨ENNReal.ofReal c⁻¹ ^ (1 / P).toReal, fun g hg => ?_⟩
  have h := eLpNorm_map_measure (p := P) (g := g)
    (f := fun q : Space n × ℝ => joinTime q.1 (b + c * q.2)) (μ := volume.prod volume)
    hg.aestronglyMeasurable (measurable_joinTime_affine b c).aemeasurable
  rw [map_joinTime_affine b hc, eLpNorm_smul_measure_of_ne_zero
    (ENNReal.ofReal_pos.2 (inv_pos.2 hc)).ne' _ _ _, smul_eq_mul] at h
  exact h.symm

end ConeMultiplier.DeLeeuwAux
