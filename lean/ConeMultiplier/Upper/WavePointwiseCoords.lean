/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Upper.Family

/-!
# Coordinates `(x, t)` of `ℝ^{n+1}`, phases and the slices of a Schwartz function
-/

@[expose] public section

namespace ConeMultiplier

namespace WaveRep

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open OAI.Analysis.Fourier.LocalSmoothing
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

/-! ## The coordinates -/

theorem joinTime_castSucc {n : ℕ} (x : Space n) (t : ℝ) (i : Fin n) :
    joinTime x t i.castSucc = x i := by
  simp [joinTime]

theorem joinTime_last {n : ℕ} (x : Space n) (t : ℝ) : joinTime x t (Fin.last n) = t := by
  simp [joinTime]

theorem spatialNorm_joinTime {n : ℕ} (x : Space n) (t : ℝ) : spatialNorm (joinTime x t) = ‖x‖ := by
  rw [spatialNorm, EuclideanSpace.norm_eq]
  simp only [joinTime_castSucc, Real.norm_eq_abs, sq_abs]

theorem temporal_joinTime {n : ℕ} (x : Space n) (t : ℝ) : temporal (joinTime x t) = t :=
  joinTime_last x t

theorem inner_joinTime {n : ℕ} (ξ x : Space n) (τ t : ℝ) :
    inner ℝ (joinTime ξ τ) (joinTime x t) = inner ℝ ξ x + τ * t := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp only [joinTime_castSucc, joinTime_last]
  congr 1
  simp [mul_comm]

theorem norm_sq_joinTime {n : ℕ} (x : Space n) (t : ℝ) : ‖joinTime x t‖ ^ 2 = ‖x‖ ^ 2 + t ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_joinTime, real_inner_self_eq_norm_sq, sq t]

theorem le_of_sq_le_sq' {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b :=
  (le_abs_self a).trans ((sq_le_sq.1 h).trans_eq (abs_of_nonneg hb))

theorem norm_le_joinTime {n : ℕ} (x : Space n) (t : ℝ) : ‖x‖ ≤ ‖joinTime x t‖ :=
  le_of_sq_le_sq' (by rw [norm_sq_joinTime]; nlinarith [sq_nonneg t]) (norm_nonneg _)

theorem abs_le_joinTime {n : ℕ} (x : Space n) (t : ℝ) : |t| ≤ ‖joinTime x t‖ :=
  le_of_sq_le_sq' (by rw [norm_sq_joinTime, sq_abs]; nlinarith [sq_nonneg ‖x‖]) (norm_nonneg _)

theorem joinTime_eq_add {n : ℕ} (x : Space n) (t : ℝ) :
    joinTime x t = joinTime x 0 - joinTime 0 (-t) := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [joinTime_last]
  · simp [joinTime_castSucc]

/-- The isometry `x ↦ (x, 0)`. -/
noncomputable def joinZero (n : ℕ) : Space n →ₗᵢ[ℝ] Spacetime n where
  toFun x := joinTime x 0
  map_add' x y := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [joinTime_last]
    · simp [joinTime_castSucc]
  map_smul' c x := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [joinTime_last]
    · simp [joinTime_castSucc]
  norm_map' x := by
    have h := norm_sq_joinTime x 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem exists_slice {n : ℕ} (f : 𝓢(Spacetime n, ℂ)) (v : ℝ) :
    ∃ g : 𝓢(Space n, ℂ), ∀ x, g x = f (joinTime x v) := by
  refine ⟨SchwartzMap.compCLMOfAntilipschitz ℝ
    ((joinZero n).toContinuousLinearMap.hasTemperateGrowth) (joinZero n).antilipschitzWith
    (f.compSubConstCLM ℝ (joinTime 0 (-v))), fun x => ?_⟩
  rw [joinTime_eq_add x v]
  rfl

theorem continuous_joinTime {n : ℕ} : Continuous fun q : Space n × ℝ => joinTime q.1 q.2 := by
  unfold joinTime
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa using continuous_snd
  · simp only [Fin.snoc_castSucc]
    fun_prop

/-- `(x, t) ↦ joinTime x t` as a measurable equivalence. -/
noncomputable def joinEquiv (n : ℕ) : Space n × ℝ ≃ᵐ Spacetime n :=
  ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.prodCongr (MeasurableEquiv.refl ℝ)).trans
    (MeasurableEquiv.prodComm.trans
      ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last n)).symm.trans
        (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ))))

theorem joinEquiv_apply {n : ℕ} (q : Space n × ℝ) : joinEquiv n q = joinTime q.1 q.2 := by
  have h : joinEquiv n q = WithLp.toLp 2
      (Fin.insertNth (α := fun _ => ℝ) (Fin.last n) q.2 (WithLp.ofLp q.1)) := rfl
  rw [h, Fin.insertNth_last', joinTime]

theorem measurePreserving_joinEquiv (n : ℕ) : MeasurePreserving (joinEquiv n) := by
  have h1 : MeasurePreserving ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.prodCongr
      (MeasurableEquiv.refl ℝ)) (volume.prod volume) (volume.prod volume) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).prod
      (MeasurePreserving.id volume)
  have h2 : MeasurePreserving (Prod.swap : (Fin n → ℝ) × ℝ → ℝ × (Fin n → ℝ))
      (volume.prod volume) (volume.prod volume) := Measure.measurePreserving_swap
  have h3 := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm
  have h4 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1))).symm
  exact h4.comp (h3.comp (h2.comp h1))

theorem integral_joinTime {n : ℕ} (g : Spacetime n → ℂ) :
    ∫ w, g w = ∫ q : Space n × ℝ, g (joinTime q.1 q.2) := by
  rw [← (measurePreserving_joinEquiv n).integral_comp' g]
  simp only [joinEquiv_apply]

theorem integrable_joinTime {n : ℕ} {g : Spacetime n → ℂ} (hg : Integrable g) :
    Integrable fun q : Space n × ℝ => g (joinTime q.1 q.2) := by
  have h := ((measurePreserving_joinEquiv n).integrable_comp_emb
    (joinEquiv n).measurableEmbedding (g := g)).2 hg
  refine h.congr (.of_forall fun q => ?_)
  simp only [Function.comp_apply, joinEquiv_apply]

/-! ## The phase -/

/-- `e^{2πis}`. -/
noncomputable def phase (s : ℝ) : ℂ := Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I)

theorem phase_add (s t : ℝ) : phase (s + t) = phase s * phase t := by
  rw [phase, phase, phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem norm_phase (s : ℝ) : ‖phase s‖ = 1 := by
  rw [phase, Complex.norm_exp_ofReal_mul_I]

theorem continuous_phase : Continuous phase := by
  unfold phase
  fun_prop

theorem fourier_eq_phase {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] (f : V → ℂ) (w : V) :
    𝓕 f w = ∫ v, phase (-inner ℝ v w) * f v := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (.of_forall fun v => ?_)
  have h : -2 * Real.pi * inner ℝ v w = 2 * Real.pi * (-inner ℝ v w) := by ring
  simp only [smul_eq_mul, phase, h]

theorem fourierInv_eq_phase {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] (f : V → ℂ) (w : V) :
    𝓕⁻ f w = ∫ v, phase (inner ℝ v w) * f v := by
  rw [Real.fourierInv_eq']
  simp only [smul_eq_mul, phase]

theorem fourier_real_phase (f : ℝ → ℂ) (w : ℝ) : 𝓕 f w = ∫ v, phase (-(v * w)) * f v := by
  rw [fourier_eq_phase]
  refine integral_congr_ae (.of_forall fun v => ?_)
  have h : inner ℝ v w = v * w := by simp [mul_comm]
  simp only [h]

theorem fourierInv_real_phase (f : ℝ → ℂ) (w : ℝ) : 𝓕⁻ f w = ∫ v, phase (v * w) * f v := by
  rw [fourierInv_eq_phase]
  refine integral_congr_ae (.of_forall fun v => ?_)
  have h : inner ℝ v w = v * w := by simp [mul_comm]
  simp only [h]

theorem wavePhase_eq_phase {n : ℕ} (u : ℝ) (ξ : Space n) : wavePhase u ξ = phase (-(u * ‖ξ‖)) := by
  have h : -2 * Real.pi * u * ‖ξ‖ = 2 * Real.pi * (-(u * ‖ξ‖)) := by ring
  rw [wavePhase, phase, h]

/-! ## The slices of a Schwartz function -/

/-- The Fourier transform in `x` of the slice `f(·, v)`. -/
noncomputable def sliceHat {n : ℕ} (f : Spacetime n → ℂ) (v : ℝ) (ξ : Space n) : ℂ :=
  𝓕 (fun x : Space n => f (joinTime x v)) ξ

theorem sliceHat_eq {n : ℕ} (f : Spacetime n → ℂ) (v : ℝ) (ξ : Space n) :
    sliceHat f v ξ = ∫ x : Space n, phase (-inner ℝ x ξ) * f (joinTime x v) :=
  fourier_eq_phase _ _

theorem stronglyMeasurable_sliceHat {n : ℕ} (f : 𝓢(Spacetime n, ℂ)) :
    StronglyMeasurable fun q : ℝ × Space n => sliceHat f q.1 q.2 := by
  simp only [sliceHat_eq]
  have h : Continuous fun z : (ℝ × Space n) × Space n =>
      phase (-inner ℝ z.2 z.1.2) * f (joinTime z.2 z.1.1) :=
    (continuous_phase.comp (by fun_prop)).mul
      (f.continuous.comp (continuous_joinTime.comp (by fun_prop :
        Continuous fun z : (ℝ × Space n) × Space n => (z.2, z.1.1))))
  exact h.stronglyMeasurable.integral_prod_right'

theorem slice_decay {n : ℕ} (f : 𝓢(Spacetime n, ℂ)) : ∃ D : ℝ, 0 ≤ D ∧ ∀ (x : Space n) (v : ℝ),
    ‖f (joinTime x v)‖ ≤ D * (1 + ‖x‖) ^ (-((n + 1 : ℕ) : ℝ)) * (1 + ‖v‖) ^ (-((2 : ℕ) : ℝ)) := by
  refine ⟨2 ^ (n + 3) * ((Finset.Iic (n + 3, 0)).sup fun m => SchwartzMap.seminorm ℝ m.1 m.2) f,
    by positivity, fun x v => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (n + 3, 0)) le_rfl le_rfl f
    (joinTime x v)
  rw [norm_iteratedFDeriv_zero] at h
  set D := 2 ^ (n + 3) * ((Finset.Iic (n + 3, 0)).sup fun m => SchwartzMap.seminorm ℝ m.1 m.2) f
    with hD
  have hx : 0 < 1 + ‖x‖ := by positivity
  have hv : 0 < 1 + ‖v‖ := by positivity
  rw [Real.rpow_neg hx.le, Real.rpow_neg hv.le, Real.rpow_natCast, Real.rpow_natCast,
    ← div_eq_mul_inv, ← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
  have h1 : (1 + ‖x‖) ^ (n + 1) * (1 + ‖v‖) ^ 2 ≤ (1 + ‖joinTime x v‖) ^ (n + 3) := by
    rw [show n + 3 = (n + 1) + 2 by ring, pow_add (1 + ‖joinTime x v‖)]
    gcongr
    · exact norm_le_joinTime x v
    · exact abs_le_joinTime x v
  calc ‖f (joinTime x v)‖ * ((1 + ‖x‖) ^ (n + 1) * (1 + ‖v‖) ^ 2)
      ≤ ‖f (joinTime x v)‖ * (1 + ‖joinTime x v‖) ^ (n + 3) := by gcongr
    _ = (1 + ‖joinTime x v‖) ^ (n + 3) * ‖f (joinTime x v)‖ := mul_comm _ _
    _ ≤ D := h

theorem exists_sliceHat_bound {n : ℕ} (f : 𝓢(Spacetime n, ℂ)) :
    ∃ b : ℝ → ℝ, Integrable b ∧ ∀ v ξ, ‖sliceHat f v ξ‖ ≤ b v := by
  obtain ⟨D, hD, h⟩ := slice_decay f
  have h1 : Integrable fun x : Space n => (1 + ‖x‖) ^ (-((n + 1 : ℕ) : ℝ)) :=
    integrable_one_add_norm (by simp [Space])
  have h2 : Integrable fun v : ℝ => (1 + ‖v‖) ^ (-((2 : ℕ) : ℝ)) :=
    integrable_one_add_norm (by simp)
  refine ⟨fun v => (∫ x : Space n, D * (1 + ‖x‖) ^ (-((n + 1 : ℕ) : ℝ))) *
    (1 + ‖v‖) ^ (-((2 : ℕ) : ℝ)), h2.const_mul _, fun v ξ => ?_⟩
  rw [sliceHat_eq]
  simp only
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le ((h1.const_mul D).mul_const _) (.of_forall fun x => ?_)
  rw [norm_mul, norm_phase, one_mul]
  exact h x v

theorem fourier_joinTime {n : ℕ} (f : 𝓢(Spacetime n, ℂ)) (ξ : Space n) (τ : ℝ) :
    𝓕 (f : Spacetime n → ℂ) (joinTime ξ τ) = ∫ v, phase (-(v * τ)) * sliceHat f v ξ := by
  rw [fourier_eq_phase]
  have hi : Integrable fun z : Spacetime n => phase (-inner ℝ z (joinTime ξ τ)) * f z := by
    refine f.integrable.mono ((continuous_phase.comp (by fun_prop)).mul
      f.continuous).aestronglyMeasurable (.of_forall fun z => ?_)
    rw [norm_mul, norm_phase, one_mul]
  have hj := integrable_joinTime hi
  rw [integral_joinTime, Measure.volume_eq_prod, integral_prod_symm _ hj]
  refine integral_congr_ae (.of_forall fun v => ?_)
  simp only
  rw [sliceHat_eq, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [inner_joinTime]
  rw [neg_add, phase_add]
  ring

/-- The half wave of the slice, as an integral. -/
theorem halfWave_eq {n : ℕ} {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (f : Spacetime n → ℂ) (g : 𝓢(Space n, ℂ)) (v : ℝ) (hg : ∀ x, g x = f (joinTime x v))
    (u : ℝ) (x : Space n) :
    halfWaveIntegral u (annularProject χ 1 g) x = ∫ ξ : Space n, phase (inner ℝ ξ x) *
      (phase (-(u * ‖ξ‖)) * (χ ((2 * Real.pi) • ξ) * sliceHat f v ξ)) := by
  rw [halfWaveIntegral_eq_fourierInv, fourierInv_eq_phase]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  have h := fourier_annularProject hχ hc one_pos g ξ
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, one_smul] at h
  have h2 : (g : Space n → ℂ) = fun x => f (joinTime x v) := funext hg
  simp only [h, h2, wavePhase_eq_phase, sliceHat]

end WaveRep

end ConeMultiplier
