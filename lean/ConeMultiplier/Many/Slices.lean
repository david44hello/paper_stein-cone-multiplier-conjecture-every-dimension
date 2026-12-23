/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Many.Defs
public import ConeMultiplier.Upper.JoinTime
public import ConeMultiplier.Upper.WavePointwise

/-!
# Multipliers in one of the variables `x` and `t`
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

/-! ## Fourier inversion in one of two variables -/

section Core

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W]

omit [InnerProductSpace ℝ W] [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W] in
/-- The Fourier transform in the first variable is continuous in the second one. -/
private theorem continuous_partHat {g : V → W → ℂ} (hg : Continuous fun q : V × W => g q.1 q.2)
    {a : V → ℝ} {b : W → ℝ} (ha : Integrable a) (ha0 : ∀ v, 0 ≤ a v) (hb1 : ∀ w, b w ≤ 1)
    (hab : ∀ v w, ‖g v w‖ ≤ a v * b w) (ξ : V) :
    Continuous fun w => 𝓕 (fun v => g v w) ξ := by
  simp only [WaveRep.fourier_eq_phase]
  refine continuous_of_dominated (bound := a) (fun w => ?_) (fun w => .of_forall fun v => ?_) ha
    (.of_forall fun v => ?_)
  · exact ((WaveRep.continuous_phase.comp (by fun_prop)).mul
      (hg.comp (by fun_prop : Continuous fun v : V => (v, w)))).aestronglyMeasurable
  · rw [norm_mul, WaveRep.norm_phase, one_mul]
    exact (hab v w).trans (mul_le_of_le_one_right (ha0 v) (hb1 w))
  · exact continuous_const.mul (hg.comp (by fun_prop : Continuous fun w : W => (v, w)))

/-- The Fourier transform in the first variable is integrable in the second one. -/
private theorem integrable_partHat {g : V → W → ℂ} (hg : Continuous fun q : V × W => g q.1 q.2)
    {a : V → ℝ} {b : W → ℝ} (ha : Integrable a) (hb : Integrable b) (ha0 : ∀ v, 0 ≤ a v)
    (hb1 : ∀ w, b w ≤ 1) (hab : ∀ v w, ‖g v w‖ ≤ a v * b w) (ξ : V) :
    Integrable fun w => 𝓕 (fun v => g v w) ξ := by
  refine (hb.const_mul (∫ v, a v)).mono'
    (continuous_partHat hg ha ha0 hb1 hab ξ).aestronglyMeasurable (.of_forall fun w => ?_)
  rw [WaveRep.fourier_eq_phase, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (ha.mul_const _) (.of_forall fun v => ?_)
  rw [norm_mul, WaveRep.norm_phase, one_mul]
  exact hab v w

/-- Inversion in the second variable: the multiplier in the first variable acts on the slices. -/
private theorem core_slice {g : V → W → ℂ} (hg : Continuous fun q : V × W => g q.1 q.2)
    {a : V → ℝ} {b : W → ℝ} (ha : Integrable a) (hb : Integrable b) (ha0 : ∀ v, 0 ≤ a v)
    (hb1 : ∀ w, b w ≤ 1) (hab : ∀ v w, ‖g v w‖ ≤ a v * b w) {F : V → W → ℂ}
    (hF : ∀ ξ τ, F ξ τ = 𝓕 (fun w => 𝓕 (fun v => g v w) ξ) τ) (hFi : ∀ ξ, Integrable (F ξ))
    (m : V → ℂ) (x : V) (t : W) :
    ∫ ξ, ∫ τ, WaveRep.phase (inner ℝ ξ x + inner ℝ τ t) * (m ξ * F ξ τ) =
      𝓕⁻ (fun ξ => m ξ * 𝓕 (fun v => g v t) ξ) x := by
  rw [WaveRep.fourierInv_eq_phase]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  have hFe : F ξ = 𝓕 (fun w => 𝓕 (fun v => g v w) ξ) := funext (hF ξ)
  have h := (integrable_partHat hg ha hb ha0 hb1 hab ξ).fourierInv_fourier_eq
    (hFe ▸ hFi ξ) (continuous_partHat hg ha ha0 hb1 hab ξ).continuousAt (v := t)
  rw [← hFe, WaveRep.fourierInv_eq_phase] at h
  simp only
  rw [← h, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun τ => ?_)
  simp only [WaveRep.phase_add]
  ring

end Core

/-! ## The two weights -/

private theorem weight_le_one {V : Type*} [NormedAddCommGroup V] (k : ℕ) (v : V) :
    (1 + ‖v‖) ^ (-(k : ℝ)) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg v]) (by simp)

private theorem weight_nonneg {V : Type*} [NormedAddCommGroup V] (k : ℕ) (v : V) :
    0 ≤ (1 + ‖v‖) ^ (-(k : ℝ)) := by positivity

private theorem integrable_weight_space (n : ℕ) :
    Integrable fun x : Space n => (1 + ‖x‖) ^ (-((n + 1 : ℕ) : ℝ)) :=
  integrable_one_add_norm (by simp [Space])

private theorem integrable_weight_time :
    Integrable fun v : ℝ => (1 + ‖v‖) ^ (-((2 : ℕ) : ℝ)) :=
  integrable_one_add_norm (by simp)

/-! ## The Fourier transform in the coordinates `(ξ, τ)` -/

private theorem continuous_join_left {n : ℕ} (t : ℝ) :
    Continuous fun x : Space n => joinTime x t :=
  WaveRep.continuous_joinTime.comp (by fun_prop : Continuous fun x : Space n => (x, t))

private theorem continuous_join_right {n : ℕ} (x : Space n) :
    Continuous fun t : ℝ => joinTime x t :=
  WaveRep.continuous_joinTime.comp (by fun_prop : Continuous fun t : ℝ => (x, t))

private theorem integrable_slice_time {n : ℕ} (f : 𝓢(Spacetime n, ℂ)) (x : Space n) :
    Integrable fun t : ℝ => f (joinTime x t) := by
  obtain ⟨D, _, h⟩ := WaveRep.slice_decay f
  exact (integrable_weight_time.const_mul _).mono'
    (f.continuous.comp (continuous_join_right x)).aestronglyMeasurable (.of_forall fun t => h x t)

private theorem integrable_slice_space {n : ℕ} (f : 𝓢(Spacetime n, ℂ)) (t : ℝ) :
    Integrable fun x : Space n => f (joinTime x t) := by
  obtain ⟨D, _, h⟩ := WaveRep.slice_decay f
  exact (((integrable_weight_space n).const_mul D).mul_const _).mono'
    (f.continuous.comp (continuous_join_left t)).aestronglyMeasurable (.of_forall fun x => h x t)

private theorem inner_real (s t : ℝ) : inner ℝ s t = s * t := by simp [mul_comm]

/-- First in `x`, then in `t`. -/
private theorem fourier_join_time {n : ℕ} (f : 𝓢(Spacetime n, ℂ)) (ξ : Space n) (τ : ℝ) :
    𝓕 (f : Spacetime n → ℂ) (joinTime ξ τ) =
      𝓕 (fun v : ℝ => 𝓕 (fun x : Space n => f (joinTime x v)) ξ) τ := by
  rw [WaveRep.fourier_joinTime, WaveRep.fourier_real_phase]
  rfl

/-- First in `t`, then in `x`. -/
private theorem fourier_join_space {n : ℕ} (f : 𝓢(Spacetime n, ℂ)) (ξ : Space n) (τ : ℝ) :
    𝓕 (f : Spacetime n → ℂ) (joinTime ξ τ) =
      𝓕 (fun x : Space n => 𝓕 (fun v : ℝ => f (joinTime x v)) τ) ξ := by
  have hi : Integrable fun z : Spacetime n => WaveRep.phase (-inner ℝ z (joinTime ξ τ)) * f z := by
    refine f.integrable.mono ((WaveRep.continuous_phase.comp (by fun_prop)).mul
      f.continuous).aestronglyMeasurable (.of_forall fun z => ?_)
    rw [norm_mul, WaveRep.norm_phase, one_mul]
  have hj := WaveRep.integrable_joinTime hi
  rw [WaveRep.fourier_eq_phase, WaveRep.integral_joinTime, Measure.volume_eq_prod,
    integral_prod _ hj, WaveRep.fourier_eq_phase]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only
  rw [WaveRep.fourier_real_phase, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun v => ?_)
  simp only [WaveRep.inner_joinTime]
  rw [neg_add, WaveRep.phase_add]
  ring

/-! ## The operators on the slices -/

private theorem spatial_joinTime {n : ℕ} (x : Space n) (t : ℝ) : spatial (joinTime x t) = x := by
  ext i
  simp [spatial]

/-- A bounded continuous symbol gives an integrable integrand. -/
private theorem integrable_symbol {n : ℕ} {M : Spacetime n → ℂ} (hM : Continuous M) {C : ℝ}
    (hC : ∀ w, ‖M w‖ ≤ C) (f : 𝓢(Spacetime n, ℂ)) (z : Spacetime n) :
    Integrable fun w => WaveRep.phase (inner ℝ w z) * (M w * 𝓕 (f : Spacetime n → ℂ) w) := by
  have hf : Integrable (𝓕 (f : Spacetime n → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 f).integrable
  have h1 : Integrable fun w => M w * 𝓕 (f : Spacetime n → ℂ) w :=
    hf.bdd_mul hM.aestronglyMeasurable (.of_forall hC)
  exact h1.bdd_mul (c := 1) (WaveRep.continuous_phase.comp (by fun_prop)).aestronglyMeasurable
    (.of_forall fun w => (WaveRep.norm_phase _).le)

private theorem symbolOp_eq_prod {n : ℕ} (M : Spacetime n → ℂ) (f : 𝓢(Spacetime n, ℂ))
    (x : Space n) (t : ℝ) :
    symbolOp M f (joinTime x t) = ∫ q : Space n × ℝ, WaveRep.phase (inner ℝ q.1 x + q.2 * t) *
      (M (joinTime q.1 q.2) * 𝓕 (f : Spacetime n → ℂ) (joinTime q.1 q.2)) := by
  rw [symbolOp, WaveRep.fourierInv_eq_phase, WaveRep.integral_joinTime]
  simp only [WaveRep.inner_joinTime]

private theorem integrable_prod {n : ℕ} {M : Spacetime n → ℂ} (hM : Continuous M) {C : ℝ}
    (hC : ∀ w, ‖M w‖ ≤ C) (f : 𝓢(Spacetime n, ℂ)) (x : Space n) (t : ℝ) :
    Integrable (fun q : Space n × ℝ => WaveRep.phase (inner ℝ q.1 x + q.2 * t) *
      (M (joinTime q.1 q.2) * 𝓕 (f : Spacetime n → ℂ) (joinTime q.1 q.2)))
      ((volume : Measure (Space n)).prod (volume : Measure ℝ)) := by
  have h := WaveRep.integrable_joinTime (integrable_symbol hM hC f (joinTime x t))
  simp only [WaveRep.inner_joinTime] at h
  exact h

private theorem continuous_spatial {n : ℕ} : Continuous (spatial (n := n)) := by
  unfold spatial
  fun_prop

private theorem continuous_temporal {n : ℕ} : Continuous (temporal (n := n)) := by
  unfold temporal
  fun_prop

/-- **A multiplier in `x` acts on the slices `f(·, t)`.** -/
theorem symbolOp_spatial_joinTime {n : ℕ} {m : Space n → ℂ} (hm : Continuous m)
    (hc : HasCompactSupport m) (f : 𝓢(Spacetime n, ℂ)) (x : Space n) (t : ℝ) :
    symbolOp (fun w => m (spatial w)) f (joinTime x t) =
      symbolOp m (fun y => f (joinTime y t)) x := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hm
  obtain ⟨D, hD, hd⟩ := WaveRep.slice_decay f
  have h := core_slice (g := fun (y : Space n) (v : ℝ) => f (joinTime y v))
    (f.continuous.comp WaveRep.continuous_joinTime) ((integrable_weight_space n).const_mul D)
    integrable_weight_time (fun v => mul_nonneg hD (weight_nonneg _ v)) (weight_le_one 2)
    (fun y v => hd y v)
    (F := fun ξ τ => 𝓕 (f : Spacetime n → ℂ) (joinTime ξ τ)) (fun ξ τ => fourier_join_time f ξ τ)
    (fun ξ => by
      simp only [← SchwartzMap.fourier_coe]
      exact integrable_slice_time (𝓕 f) ξ) m x t
  refine Eq.trans ?_ h
  rw [symbolOp_eq_prod, Measure.volume_eq_prod,
    integral_prod _ (integrable_prod (M := fun w => m (spatial w)) (hm.comp continuous_spatial)
      (fun w => hC _) f x t)]
  simp only [spatial_joinTime, inner_real]

/-- **A multiplier in `t` acts on the slices `f(x, ·)`.** -/
theorem symbolOp_temporal_joinTime {n : ℕ} {m : ℝ → ℂ} (hm : Continuous m)
    (hc : HasCompactSupport m) (f : 𝓢(Spacetime n, ℂ)) (x : Space n) (t : ℝ) :
    symbolOp (fun w => m (temporal w)) f (joinTime x t) =
      𝓕⁻ (fun τ : ℝ => m τ * 𝓕 (fun v : ℝ => f (joinTime x v)) τ) t := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hm
  obtain ⟨D, hD, hd⟩ := WaveRep.slice_decay f
  have h := core_slice (g := fun (v : ℝ) (y : Space n) => f (joinTime y v))
    (f.continuous.comp (WaveRep.continuous_joinTime.comp continuous_swap))
    (integrable_weight_time.const_mul D)
    (integrable_weight_space n) (fun v => mul_nonneg hD (weight_nonneg _ v)) (weight_le_one (n + 1))
    (fun v y => (hd y v).trans_eq (by ring))
    (F := fun τ ξ => 𝓕 (f : Spacetime n → ℂ) (joinTime ξ τ)) (fun τ ξ => fourier_join_space f ξ τ)
    (fun τ => by
      simp only [← SchwartzMap.fourier_coe]
      exact integrable_slice_space (𝓕 f) τ) m t x
  rw [← h, symbolOp_eq_prod, Measure.volume_eq_prod,
    integral_prod_symm _ (integrable_prod (M := fun w => m (temporal w))
      (hm.comp continuous_temporal) (fun w => hC _) f x t)]
  simp only [WaveRep.temporal_joinTime, inner_real, add_comm]

/-! ## The slice in `t` as a Schwartz function on the space of dimension one -/

/-- The isometry `v ↦ v 0`. -/
private noncomputable def lineIso : Space 1 ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).trans (LinearEquiv.funUnique (Fin 1) ℝ ℝ)
  norm_map' v := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]

private theorem lineIso_apply (v : Space 1) : lineIso v = v 0 := rfl

/-- The isometry `t ↦ (0, t)`. -/
private noncomputable def zeroJoin (n : ℕ) : ℝ →ₗᵢ[ℝ] Spacetime n where
  toFun t := joinTime 0 t
  map_add' s t := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp
  map_smul' c t := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp
  norm_map' t := by
    have h := WaveRep.norm_sq_joinTime (0 : Space n) t
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at h
    rw [← sq_abs t] at h
    exact (pow_left_inj₀ (norm_nonneg _) (abs_nonneg _) two_ne_zero).1 h

private theorem joinTime_eq_sub {n : ℕ} (x : Space n) (t : ℝ) :
    joinTime x t = joinTime 0 t - joinTime (-x) 0 := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simp

private theorem exists_lineSlice {n : ℕ} (f : 𝓢(Spacetime n, ℂ)) (x : Space n) :
    ∃ g : 𝓢(Space 1, ℂ), ∀ v, g v = f (joinTime x (lineIso v)) := by
  refine ⟨SchwartzMap.compCLMOfAntilipschitz ℝ
    (((zeroJoin n).comp lineIso.toLinearIsometry).toContinuousLinearMap.hasTemperateGrowth)
    ((zeroJoin n).comp lineIso.toLinearIsometry).antilipschitzWith
    (f.compSubConstCLM ℝ (joinTime (-x) 0)), fun v => ?_⟩
  rw [joinTime_eq_sub x]
  rfl

/-- The multiplier on the space of dimension one and the multiplier on `ℝ`. -/
private theorem symbolOp_line (m : ℝ → ℂ) (h : ℝ → ℂ) (v : Space 1) :
    symbolOp (fun v : Space 1 => m (v 0)) (fun v => h (lineIso v)) v =
      𝓕⁻ (fun τ : ℝ => m τ * 𝓕 h τ) (lineIso v) := by
  rw [symbolOp, ← Real.fourierInv_comp_linearIsometry lineIso]
  refine congrFun (congrArg _ (funext fun w => ?_)) v
  have h1 : 𝓕 (fun v => h (lineIso v)) w = 𝓕 h (lineIso w) :=
    Real.fourier_comp_linearIsometry lineIso h w
  simp only [Function.comp_apply, h1]
  rfl

private theorem lintegral_line (F : ℝ → ℝ≥0∞) : ∫⁻ v : Space 1, F (lineIso v) = ∫⁻ t, F t :=
  lineIso.measurePreserving.lintegral_comp_emb lineIso.toHomeomorph.measurableEmbedding F

/-! ## The norms -/

/-- An `L^p` bound as a bound for the integrals. -/
private theorem lintegral_bound {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ} (hp : 0 < p)
    {u g : X → ℂ} (hu : AEStronglyMeasurable u μ) (hg : AEStronglyMeasurable g μ) {B : ℝ≥0∞}
    (h : eLpNorm u (ENNReal.ofReal p) μ ≤ B * eLpNorm g (ENNReal.ofReal p) μ) :
    ∫⁻ x, ‖u x‖ₑ ^ p ∂μ ≤ B ^ p * ∫⁻ x, ‖g x‖ₑ ^ p ∂μ := by
  rw [← eLpNorm_ofReal_rpow hp hu, ← eLpNorm_ofReal_rpow hp hg, ← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  exact ENNReal.rpow_le_rpow h hp.le

private theorem eLpNorm_bound {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ} (hp : 0 < p)
    {u g : X → ℂ} (hu : AEStronglyMeasurable u μ) (hg : AEStronglyMeasurable g μ) {B : ℝ≥0∞}
    (h : ∫⁻ x, ‖u x‖ₑ ^ p ∂μ ≤ B ^ p * ∫⁻ x, ‖g x‖ₑ ^ p ∂μ) :
    eLpNorm u (ENNReal.ofReal p) μ ≤ B * eLpNorm g (ENNReal.ofReal p) μ := by
  rw [← eLpNorm_ofReal_rpow hp hu, ← eLpNorm_ofReal_rpow hp hg,
    ← ENNReal.mul_rpow_of_nonneg _ _ hp.le] at h
  exact (ENNReal.rpow_le_rpow_iff hp).1 h

private theorem measurable_powNorm {n : ℕ} {p : ℝ} {u : Spacetime n → ℂ} (hu : Continuous u) :
    Measurable fun w => ‖u w‖ₑ ^ p :=
  hu.measurable.enorm.pow_const p

private theorem measurable_powNorm_join {n : ℕ} {p : ℝ} {u : Spacetime n → ℂ} (hu : Continuous u) :
    Measurable fun q : Space n × ℝ => ‖u (joinTime q.1 q.2)‖ₑ ^ p :=
  (measurable_powNorm hu).comp WaveRep.continuous_joinTime.measurable

/-- Bounds on the slices `x ↦ u(x, t)` give a bound for the norms. -/
private theorem bound_of_slices_space {n : ℕ} {p : ℝ} (hp : 0 < p) {u g : Spacetime n → ℂ}
    (hu : Continuous u) (hg : Continuous g) {B : ℝ≥0∞}
    (h : ∀ t : ℝ, ∫⁻ x : Space n, ‖u (joinTime x t)‖ₑ ^ p ≤
      B ^ p * ∫⁻ x : Space n, ‖g (joinTime x t)‖ₑ ^ p) :
    eLpNorm u (ENNReal.ofReal p) volume ≤ B * eLpNorm g (ENNReal.ofReal p) volume := by
  refine eLpNorm_bound hp hu.aestronglyMeasurable hg.aestronglyMeasurable ?_
  have h1 := lintegral_lintegral_swap (μ := volume) (ν := volume)
    (f := fun (x : Space n) (t : ℝ) => ‖u (joinTime x t)‖ₑ ^ p)
    (measurable_powNorm_join hu).aemeasurable
  have h2 := lintegral_lintegral_swap (μ := volume) (ν := volume)
    (f := fun (x : Space n) (t : ℝ) => ‖g (joinTime x t)‖ₑ ^ p)
    (measurable_powNorm_join hg).aemeasurable
  rw [lintegral_joinTime (measurable_powNorm hu), lintegral_joinTime (measurable_powNorm hg), h1, h2,
    ← lintegral_const_mul _ (measurable_powNorm_join hg).lintegral_prod_left']
  exact lintegral_mono h

/-- Bounds on the slices `t ↦ u(x, t)` give a bound for the norms. -/
private theorem bound_of_slices_time {n : ℕ} {p : ℝ} (hp : 0 < p) {u g : Spacetime n → ℂ}
    (hu : Continuous u) (hg : Continuous g) {B : ℝ≥0∞}
    (h : ∀ x : Space n, ∫⁻ t : ℝ, ‖u (joinTime x t)‖ₑ ^ p ≤
      B ^ p * ∫⁻ t : ℝ, ‖g (joinTime x t)‖ₑ ^ p) :
    eLpNorm u (ENNReal.ofReal p) volume ≤ B * eLpNorm g (ENNReal.ofReal p) volume := by
  refine eLpNorm_bound hp hu.aestronglyMeasurable hg.aestronglyMeasurable ?_
  rw [lintegral_joinTime (measurable_powNorm hu), lintegral_joinTime (measurable_powNorm hg),
    ← lintegral_const_mul _ (measurable_powNorm_join hg).lintegral_prod_right']
  exact lintegral_mono h

/-- An `L^p` bound for a multiplier in `x` alone. -/
theorem symbolOp_spatial_bound {n : ℕ} {p : ℝ} (hp : 1 ≤ p) {m : Space n → ℂ} (hm : ContDiff ℝ ∞ m)
    (hc : HasCompactSupport m) {B : ℝ≥0∞}
    (h : ∀ g : 𝓢(Space n, ℂ), eLpNorm (symbolOp m g) (ENNReal.ofReal p) volume ≤
      B * eLpNorm g (ENNReal.ofReal p) volume) (f : 𝓢(Spacetime n, ℂ)) :
    eLpNorm (symbolOp (fun w => m (spatial w)) f) (ENNReal.ofReal p) volume ≤
      B * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  refine bound_of_slices_space hp0 (continuous_symbolOp _ _) f.continuous fun t => ?_
  obtain ⟨g, hg⟩ := exists_timeSlice f t
  simp only [symbolOp_spatial_joinTime hm.continuous hc f _ t, ← hg]
  exact lintegral_bound hp0 (continuous_symbolOp _ _).aestronglyMeasurable
    g.continuous.aestronglyMeasurable (h g)

/-- An `L^p` bound for a multiplier in `t` alone, from the space of dimension one. -/
theorem symbolOp_temporal_bound {n : ℕ} {p : ℝ} (hp : 1 ≤ p) {m : ℝ → ℂ} (hm : ContDiff ℝ ∞ m)
    (hc : HasCompactSupport m) {B : ℝ≥0∞}
    (h : ∀ g : 𝓢(Space 1, ℂ), eLpNorm (symbolOp (fun v : Space 1 => m (v 0)) g)
      (ENNReal.ofReal p) volume ≤ B * eLpNorm g (ENNReal.ofReal p) volume)
    (f : 𝓢(Spacetime n, ℂ)) :
    eLpNorm (symbolOp (fun w => m (temporal w)) f) (ENNReal.ofReal p) volume ≤
      B * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  refine bound_of_slices_time hp0 (continuous_symbolOp _ _) f.continuous fun x => ?_
  obtain ⟨g, hg⟩ := exists_lineSlice f x
  have hg' : (g : Space 1 → ℂ) = fun v => f (joinTime x (lineIso v)) := funext hg
  have h1 := lintegral_bound hp0 (continuous_symbolOp _ _).aestronglyMeasurable
    g.continuous.aestronglyMeasurable (h g)
  rw [hg'] at h1
  simp only [symbolOp_line m fun v => f (joinTime x v)] at h1
  rw [lintegral_line fun t => ‖𝓕⁻ (fun τ : ℝ => m τ * 𝓕 (fun v : ℝ => f (joinTime x v)) τ) t‖ₑ ^ p,
    lintegral_line fun t => ‖f (joinTime x t)‖ₑ ^ p] at h1
  simp only [symbolOp_temporal_joinTime hm.continuous hc f x]
  exact h1

/-! ## The slice in `t` as a Schwartz function on `ℝ`, and its frequencies -/

theorem exists_timeLine {n : ℕ} (f : 𝓢(Spacetime n, ℂ)) (x : Space n) :
    ∃ g : 𝓢(ℝ, ℂ), ∀ t, g t = f (joinTime x t) := by
  refine ⟨SchwartzMap.compCLMOfAntilipschitz ℝ (zeroJoin n).toContinuousLinearMap.hasTemperateGrowth
    (zeroJoin n).antilipschitzWith (f.compSubConstCLM ℝ (joinTime (-x) 0)), fun t => ?_⟩
  rw [joinTime_eq_sub x]
  rfl

/-- If `f` has no frequencies `(ξ, τ)` for one `τ`, then the slices of `f` do not have the frequency
`τ`. -/
theorem fourier_slice_eq_zero {n : ℕ} (f : 𝓢(Spacetime n, ℂ)) {τ : ℝ}
    (h : ∀ ξ : Space n, 𝓕 (f : Spacetime n → ℂ) (joinTime ξ τ) = 0) (x : Space n) :
    𝓕 (fun v : ℝ => f (joinTime x v)) τ = 0 := by
  obtain ⟨D, hD, hd⟩ := WaveRep.slice_decay f
  have hg : Continuous fun q : ℝ × Space n => f (joinTime q.2 q.1) :=
    f.continuous.comp (WaveRep.continuous_joinTime.comp continuous_swap)
  have ha : Integrable fun v : ℝ => D * (1 + ‖v‖) ^ (-((2 : ℕ) : ℝ)) :=
    integrable_weight_time.const_mul D
  have h1 := continuous_partHat (g := fun (v : ℝ) (y : Space n) => f (joinTime y v)) hg ha
    (fun v => mul_nonneg hD (weight_nonneg _ v)) (weight_le_one (n + 1))
    (fun v y => (hd y v).trans_eq (by ring)) τ
  have h2 := integrable_partHat (g := fun (v : ℝ) (y : Space n) => f (joinTime y v)) hg ha
    (integrable_weight_space n) (fun v => mul_nonneg hD (weight_nonneg _ v)) (weight_le_one (n + 1))
    (fun v y => (hd y v).trans_eq (by ring)) τ
  have h3 : 𝓕 (fun y : Space n => 𝓕 (fun v : ℝ => f (joinTime y v)) τ) = fun _ => 0 :=
    funext fun ξ => (fourier_join_space f ξ τ).symm.trans (h ξ)
  have h4 := h2.fourierInv_fourier_eq (by rw [h3]; exact integrable_zero _ _ _) h1.continuousAt
    (v := x)
  rw [h3] at h4
  rw [← h4, Real.fourierInv_eq]
  simp

end ConeMultiplier
