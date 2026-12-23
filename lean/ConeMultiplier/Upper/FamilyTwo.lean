/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Div.FourierL2
public import ConeMultiplier.Upper.Family
public import OAI.Analysis.Fourier.SquareFunction.VectorConvolution

/-!
# The `L²` bound for a maximal function over an interval of apertures, with a sum over all scales
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

/-! ### Plancherel on `L¹ ∩ L²` -/

private theorem eLpNorm_two_sq {X E : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup E] {f : X → E} (hf : AEStronglyMeasurable f ν) :
    eLpNorm f 2 ν ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf
  simpa using h

private theorem lintegral_fourierInv {d : ℕ} {g : Space d → ℂ} (h1 : Integrable g)
    (h2 : MemLp g 2) : ∫⁻ x, ‖𝓕⁻ g x‖ₑ ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 := by
  obtain ⟨h, hF⟩ := memLp_fourierInv h1 h2
  have h3 : eLpNorm (𝓕⁻ g) 2 volume = eLpNorm g 2 volume := by
    have h4 : ‖h.toLp (𝓕⁻ g)‖ = ‖h2.toLp g‖ := by rw [← Lp.norm_fourier_eq, hF]
    rw [Lp.norm_toLp, Lp.norm_toLp] at h4
    exact (ENNReal.toReal_eq_toReal_iff' h.eLpNorm_ne_top h2.eLpNorm_ne_top).1 h4
  rw [← eLpNorm_two_sq h.aestronglyMeasurable, ← eLpNorm_two_sq h2.aestronglyMeasurable, h3]

private theorem lintegral_fourier {d : ℕ} {g : Space d → ℂ} (h1 : Integrable g)
    (h2 : MemLp g 2) : ∫⁻ x, ‖𝓕 g x‖ₑ ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 := by
  rw [← lintegral_fourierInv h1 h2, ← lintegral_neg_eq_self (fun x => ‖𝓕 g x‖ₑ ^ 2)]
  simp only [Real.fourierInv_eq_fourier_neg]

private theorem continuous_fourier_of_integrable {d : ℕ} {g : Space d → ℂ} (h1 : Integrable g) :
    Continuous (𝓕 g) := by
  rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr h1)]
  exact (Real.Lp.fourierTransform _).continuous

/-! ### Continuous families of symbols in an annulus -/

private structure ContFamily {d : ℕ} (N : ℕ) (μ : ℝ → Space d → ℂ) : Prop where
  cont : Continuous fun q : ℝ × Space d => μ q.1 q.2
  annulus : ∀ b w, μ b w ≠ 0 → (2 : ℝ) ^ (-(N : ℤ)) ≤ ‖w‖ ∧ ‖w‖ ≤ (2 : ℝ) ^ (N : ℤ)

private theorem contFamily_self {d N : ℕ} {m : ℝ → Space d → ℂ} (hm : SymbolFamily N m) :
    ContFamily N m := ⟨hm.smooth.continuous, hm.annulus⟩

private theorem hasDerivAt_family {d N : ℕ} {m : ℝ → Space d → ℂ} (hm : SymbolFamily N m)
    (b : ℝ) (w : Space d) :
    HasDerivAt (fun b => m b w) (fderiv ℝ (fun q : ℝ × Space d => m q.1 q.2) (b, w) (1, 0)) b := by
  have h1 := ((hm.smooth.differentiable (by simp)) (b, w)).hasFDerivAt
  exact h1.comp_hasDerivAt b ((hasDerivAt_id b).prodMk (hasDerivAt_const b w))

private theorem contFamily_deriv {d N : ℕ} {m : ℝ → Space d → ℂ} (hm : SymbolFamily N m) :
    ContFamily N fun b w => deriv (fun b => m b w) b := by
  constructor
  · simp only [fun q : ℝ × Space d => (hasDerivAt_family hm q.1 q.2).deriv]
    exact (hm.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  · intro b w h
    by_contra hcon
    refine h ?_
    have h0 : (fun b => m b w) = fun _ => 0 := by
      funext c
      by_contra hc
      exact hcon (hm.annulus c w hc)
    rw [h0, deriv_const]

/-- `∑_{k ∈ s} μ_b(2^{-k} w) G_k(w)`. -/
private noncomputable def symSum {d : ℕ} (μ : ℝ → Space d → ℂ) (s : Finset ℤ)
    (G : ℤ → Space d → ℂ) (b : ℝ) (w : Space d) : ℂ :=
  ∑ k ∈ s, dilateSymbol (μ b) k w * G k w

private theorem continuous_symSum {d N : ℕ} {μ : ℝ → Space d → ℂ} (hμ : ContFamily N μ)
    (s : Finset ℤ) {G : ℤ → Space d → ℂ} (hG : ∀ k, Continuous (G k)) :
    Continuous fun q : ℝ × Space d => symSum μ s G q.1 q.2 := by
  refine continuous_finsetSum s fun k _ => Continuous.mul ?_ ((hG k).comp continuous_snd)
  exact hμ.cont.comp (continuous_fst.prodMk (continuous_snd.const_smul ((2 : ℝ) ^ (-k))))

private theorem dilate_eq_zero {d N : ℕ} {μ : ℝ → Space d → ℂ} (hμ : ContFamily N μ) (b : ℝ)
    (k : ℤ) (w : Space d) (hw : (2 : ℝ) ^ (N : ℤ) * 2 ^ k < ‖w‖) :
    dilateSymbol (μ b) k w = 0 := by
  by_contra h
  have h1 := (hμ.annulus b _ h).2
  rw [norm_smul, Real.norm_of_nonneg (by positivity), zpow_neg, inv_mul_le_iff₀ (by positivity),
    mul_comm] at h1
  exact absurd h1 (not_le.2 hw)

private theorem continuous_dilate {d N : ℕ} {μ : ℝ → Space d → ℂ} (hμ : ContFamily N μ) (b : ℝ)
    (k : ℤ) : Continuous (dilateSymbol (μ b) k) :=
  hμ.cont.comp (continuous_const.prodMk (continuous_id.const_smul ((2 : ℝ) ^ (-k))))

private theorem compact_dilate {d N : ℕ} {μ : ℝ → Space d → ℂ} (hμ : ContFamily N μ) (b : ℝ)
    (k : ℤ) : HasCompactSupport (dilateSymbol (μ b) k) :=
  HasCompactSupport.intro (isCompact_closedBall 0 ((2 : ℝ) ^ (N : ℤ) * 2 ^ k)) fun w hw =>
    dilate_eq_zero hμ b k w (by simpa using hw)

private theorem symSum_eq_zero {d N : ℕ} {μ : ℝ → Space d → ℂ} (hμ : ContFamily N μ)
    (s : Finset ℤ) (G : ℤ → Space d → ℂ) (b : ℝ) (w : Space d)
    (hw : ∑ k ∈ s, (2 : ℝ) ^ (N : ℤ) * 2 ^ k < ‖w‖) : symSum μ s G b w = 0 :=
  Finset.sum_eq_zero fun k hk => by
    rw [dilate_eq_zero hμ b k w ((Finset.single_le_sum
      (f := fun k : ℤ => (2 : ℝ) ^ (N : ℤ) * 2 ^ k) (fun _ _ => by positivity) hk).trans_lt hw),
      zero_mul]

/-! ### At most `2 N + 1` scales meet one frequency -/

private theorem card_scales {d : ℕ} (N : ℕ) (s : Finset ℤ) (w : Space d) :
    (s.filter fun k : ℤ => (2 : ℝ) ^ (-(N : ℤ)) ≤ ‖(2 : ℝ) ^ (-k) • w‖ ∧
      ‖(2 : ℝ) ^ (-k) • w‖ ≤ (2 : ℝ) ^ (N : ℤ)).card ≤ 2 * N + 1 := by
  set T := s.filter fun k : ℤ => (2 : ℝ) ^ (-(N : ℤ)) ≤ ‖(2 : ℝ) ^ (-k) • w‖ ∧
      ‖(2 : ℝ) ^ (-k) • w‖ ≤ (2 : ℝ) ^ (N : ℤ) with hT
  have key : ∀ k ∈ T, (2 : ℝ) ^ (k - N) ≤ ‖w‖ ∧ ‖w‖ ≤ (2 : ℝ) ^ (N + k) := by
    intro k hk
    have h := (Finset.mem_filter.1 hk).2
    rw [norm_smul, Real.norm_of_nonneg (by positivity), zpow_neg (2 : ℝ) k,
      inv_mul_le_iff₀ (by positivity), le_inv_mul_iff₀ (by positivity)] at h
    rw [sub_eq_add_neg, zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero, mul_comm (_ ^ (N : ℤ))]
    exact h
  rcases T.eq_empty_or_nonempty with h0 | h0
  · simp [h0]
  have hsub : T ⊆ Finset.Icc (T.min' h0) (T.min' h0 + 2 * N) := by
    intro k hk
    have h1 := (key k hk).1.trans (key _ (T.min'_mem h0)).2
    rw [zpow_le_zpow_iff_right₀ (by norm_num)] at h1
    exact Finset.mem_Icc.2 ⟨T.min'_le k hk, by omega⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Int.card_Icc]
  omega

private theorem norm_sq_symSum_le {d N : ℕ} {μ : ℝ → Space d → ℂ} (hμ : ContFamily N μ)
    (s : Finset ℤ) (G : ℤ → Space d → ℂ) (b : ℝ) (w : Space d) :
    ‖symSum μ s G b w‖ ^ 2 ≤
      (2 * N + 1) * ∑ k ∈ s, ‖dilateSymbol (μ b) k w‖ ^ 2 * ‖G k w‖ ^ 2 := by
  set T := s.filter fun k : ℤ => (2 : ℝ) ^ (-(N : ℤ)) ≤ ‖(2 : ℝ) ^ (-k) • w‖ ∧
      ‖(2 : ℝ) ^ (-k) • w‖ ≤ (2 : ℝ) ^ (N : ℤ) with hT
  have h1 : symSum μ s G b w = ∑ k ∈ T, dilateSymbol (μ b) k w * G k w := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun k hk hkT => ?_).symm
    by_contra h
    exact hkT (Finset.mem_filter.2 ⟨hk, hμ.annulus b _ (left_ne_zero_of_mul h)⟩)
  have hcard : (T.card : ℝ) ≤ 2 * N + 1 := by
    have h2 := card_scales N s w
    rw [← hT] at h2
    exact_mod_cast h2
  calc ‖symSum μ s G b w‖ ^ 2
      ≤ (∑ k ∈ T, ‖dilateSymbol (μ b) k w * G k w‖) ^ 2 := by
        rw [h1]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ T.card * ∑ k ∈ T, ‖dilateSymbol (μ b) k w * G k w‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (2 * N + 1) * ∑ k ∈ s, ‖dilateSymbol (μ b) k w‖ ^ 2 * ‖G k w‖ ^ 2 := by
        refine mul_le_mul hcard ?_ (by positivity) (by positivity)
        simp only [norm_mul, mul_pow]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => by positivity

/-! ### The inverse Fourier transform of a continuous family with compact support -/

private theorem continuous_phase {d : ℕ} :
    Continuous fun q : Space d × Space d => spatialPhase q.1 q.2 := by
  unfold spatialPhase
  fun_prop

private theorem continuous_fourierInv_family {d : ℕ} {Φ : ℝ → Space d → ℂ}
    (hc : Continuous fun q : ℝ × Space d => Φ q.1 q.2) {R : ℝ}
    (hs : ∀ b w, R < ‖w‖ → Φ b w = 0) :
    Continuous fun q : ℝ × Space d => 𝓕⁻ (Φ q.1) q.2 := by
  have h1 : (fun q : ℝ × Space d => 𝓕⁻ (Φ q.1) q.2) =
      fun q => ∫ w in Metric.closedBall 0 R, spatialPhase q.2 w • Φ q.1 w := by
    funext q
    rw [fourierInv_eq_spatialPhase_smul]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_).symm
    rw [hs q.1 w (by simpa using hw), smul_zero]
  rw [h1]
  refine continuous_parametric_integral_of_continuous
    (f := fun (q : ℝ × Space d) (w : Space d) => spatialPhase q.2 w • Φ q.1 w) ?_
    (isCompact_closedBall 0 R)
  exact (continuous_phase.comp (continuous_fst.snd.prodMk continuous_snd)).smul
    (hc.comp (continuous_fst.fst.prodMk continuous_snd))

private theorem continuous_slice {d : ℕ} {Φ : ℝ → Space d → ℂ}
    (hc : Continuous fun q : ℝ × Space d => Φ q.1 q.2) (b : ℝ) : Continuous (Φ b) :=
  hc.comp (Continuous.prodMk_right b)

private theorem compact_slice {d : ℕ} {Φ : ℝ → Space d → ℂ} {R : ℝ}
    (hs : ∀ b w, R < ‖w‖ → Φ b w = 0) (b : ℝ) : HasCompactSupport (Φ b) :=
  HasCompactSupport.intro (isCompact_closedBall 0 R) fun w hw => hs b w (by simpa using hw)

private theorem hasDerivAt_fourierInv_family {d : ℕ} {Φ Φ' : ℝ → Space d → ℂ}
    (hc : Continuous fun q : ℝ × Space d => Φ q.1 q.2)
    (hc' : Continuous fun q : ℝ × Space d => Φ' q.1 q.2) {R : ℝ}
    (hs : ∀ b w, R < ‖w‖ → Φ b w = 0) (hs' : ∀ b w, R < ‖w‖ → Φ' b w = 0)
    (hd : ∀ b w, HasDerivAt (fun b => Φ b w) (Φ' b w) b) (b : ℝ) (x : Space d) :
    HasDerivAt (fun b => 𝓕⁻ (Φ b) x) (𝓕⁻ (Φ' b) x) b := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall b 1).prod
    (isCompact_closedBall (0 : Space d) R)).exists_bound_of_continuousOn hc'.continuousOn
  have hphase (w : Space d) (z : ℂ) : ‖spatialPhase x w • z‖ = ‖z‖ := by
    rw [norm_smul, norm_spatialPhase, one_mul]
  simp only [fourierInv_eq_spatialPhase_smul]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun b w => spatialPhase x w • Φ b w) (F' := fun b w => spatialPhase x w • Φ' b w)
    (bound := (Metric.closedBall (0 : Space d) R).indicator fun _ => C)
    (Metric.closedBall_mem_nhds b one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun c =>
      ((continuous_spatialPhase x).smul (continuous_slice hc c)).aestronglyMeasurable
  · exact integrable_spatialPhase_smul x
      ((continuous_slice hc b).integrable_of_hasCompactSupport (compact_slice hs b))
  · exact ((continuous_spatialPhase x).smul (continuous_slice hc' b)).aestronglyMeasurable
  · refine Eventually.of_forall fun w c hcb => ?_
    rw [hphase]
    by_cases hw : w ∈ Metric.closedBall (0 : Space d) R
    · rw [indicator_of_mem hw]
      exact hC (c, w) ⟨hcb, hw⟩
    · rw [indicator_of_notMem hw, hs' c w (by simpa using hw), norm_zero]
  · exact (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  · exact Eventually.of_forall fun w c _ => (hd c w).const_smul (spatialPhase x w)

/-! ### The pointwise bound -/

private theorem norm_sq_le_of_hasDerivAt {u u' : ℝ → ℂ} (hu : ∀ b, HasDerivAt u (u' b) b)
    (hc : Continuous u') {a : ℝ} (ha : a ∈ Icc (1 : ℝ) 2) :
    ‖u a‖ ^ 2 ≤ ‖u 1‖ ^ 2 + 2 * ∫ b in (1 : ℝ)..2, ‖u b‖ * ‖u' b‖ := by
  have hcu : Continuous u := continuous_iff_continuousAt.2 fun b => (hu b).continuousAt
  have h1 : ∫ b in (1 : ℝ)..a, 2 * inner ℝ (u b) (u' b) = ‖u a‖ ^ 2 - ‖u 1‖ ^ 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun b => ‖u b‖ ^ 2)
      (fun b _ => (hu b).norm_sq) (Continuous.intervalIntegrable (by fun_prop) _ _)
  have h2 : ∫ b in (1 : ℝ)..a, 2 * inner ℝ (u b) (u' b) ≤
      ∫ b in (1 : ℝ)..a, 2 * (‖u b‖ * ‖u' b‖) :=
    intervalIntegral.integral_mono ha.1 (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun b =>
        mul_le_mul_of_nonneg_left (real_inner_le_norm (u b) (u' b)) zero_le_two
  have h3 : ∫ b in (1 : ℝ)..a, 2 * (‖u b‖ * ‖u' b‖) ≤
      ∫ b in (1 : ℝ)..2, 2 * (‖u b‖ * ‖u' b‖) :=
    intervalIntegral.integral_mono_interval le_rfl ha.1 ha.2
      (Eventually.of_forall fun b => by simp only [Pi.zero_apply]; positivity)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  have h4 : ∫ b in (1 : ℝ)..2, 2 * (‖u b‖ * ‖u' b‖) = 2 * ∫ b in (1 : ℝ)..2, ‖u b‖ * ‖u' b‖ :=
    intervalIntegral.integral_const_mul _ _
  linarith

private theorem enorm_sq_le_of_hasDerivAt {u u' : ℝ → ℂ} (hu : ∀ b, HasDerivAt u (u' b) b)
    (hc : Continuous u') {a : ℝ} (ha : a ∈ Icc (1 : ℝ) 2) :
    ‖u a‖ₑ ^ 2 ≤ ‖u 1‖ₑ ^ 2 + 2 * ∫⁻ b in Ioc (1 : ℝ) 2, ‖u b‖ₑ * ‖u' b‖ₑ := by
  have hcu : Continuous u := continuous_iff_continuousAt.2 fun b => (hu b).continuousAt
  have h := ENNReal.ofReal_le_ofReal (norm_sq_le_of_hasDerivAt hu hc ha)
  have h0 : 0 ≤ ∫ b in (1 : ℝ)..2, ‖u b‖ * ‖u' b‖ :=
    intervalIntegral.integral_nonneg one_le_two fun _ _ => by positivity
  have hcc : Continuous fun b => ‖u b‖ * ‖u' b‖ := hcu.norm.mul hc.norm
  have h1 : ENNReal.ofReal (∫ b in (1 : ℝ)..2, ‖u b‖ * ‖u' b‖) =
      ∫⁻ b in Ioc (1 : ℝ) 2, ‖u b‖ₑ * ‖u' b‖ₑ := by
    rw [intervalIntegral.integral_of_le one_le_two,
      ofReal_integral_eq_lintegral_ofReal hcc.integrableOn_Ioc
        (Eventually.of_forall fun b => by simp only [Pi.zero_apply]; positivity)]
    simp only [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
  rwa [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul zero_le_two, h1,
    ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    ofReal_norm, ENNReal.ofReal_ofNat] at h

private theorem enorm_sq_pi_le {ι : Type*} [Fintype ι] {v : ι → ℂ} {B : ℝ≥0∞}
    (h : ∀ i, ‖v i‖ₑ ^ 2 ≤ B) : ‖v‖ₑ ^ 2 ≤ B := by
  induction B with
  | top => exact le_top
  | coe b =>
    have h1 : ‖v‖ ≤ √b := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
      refine Real.le_sqrt_of_sq_le ?_
      have h3 := h i
      rw [enorm_eq_nnnorm] at h3
      exact_mod_cast h3
    have h2 : ‖v‖ ^ 2 ≤ b :=
      (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Real.sq_sqrt b.2).le
    rw [enorm_eq_nnnorm]
    exact_mod_cast h2

/-! ### The energies -/

private theorem sum_enorm_sq {d : ℕ} (s : Finset ℤ) (G : ℤ → Space d → ℂ) (w : Space d) :
    ∑ k ∈ s, ‖G k w‖ₑ ^ 2 = ENNReal.ofReal (∑ k ∈ s, ‖G k w‖ ^ 2) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  exact Finset.sum_congr rfl fun k _ => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem enorm_sq_symSum_le {d N : ℕ} {μ : ℝ → Space d → ℂ} (hμ : ContFamily N μ)
    (s : Finset ℤ) (G : ℤ → Space d → ℂ) (b : ℝ) (w : Space d) :
    ‖symSum μ s G b w‖ₑ ^ 2 ≤ ENNReal.ofReal
      ((2 * N + 1) * ∑ k ∈ s, ‖dilateSymbol (μ b) k w‖ ^ 2 * ‖G k w‖ ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_sq_symSum_le hμ s G b w)

private theorem lintegral_symSum_slice {d N : ℕ} {μ : ℝ → Space d → ℂ} (hμ : ContFamily N μ)
    {V : ℝ} (hV0 : 0 ≤ V) (hV : ∀ w, ∫ b in (1 : ℝ)..2, ‖μ b w‖ ^ 2 ≤ V) (s : Finset ℤ)
    (G : ℤ → Space d → ℂ) (w : Space d) :
    ∫⁻ b in Ioc (1 : ℝ) 2, ‖symSum μ s G b w‖ₑ ^ 2 ≤
      ENNReal.ofReal ((2 * N + 1) * V) * ∑ k ∈ s, ‖G k w‖ₑ ^ 2 := by
  have hcb (k : ℤ) : Continuous fun b => ‖dilateSymbol (μ b) k w‖ ^ 2 :=
    (hμ.cont.comp (Continuous.prodMk_left ((2 : ℝ) ^ (-k) • w))).norm.pow 2
  have hcs (k : ℤ) : Continuous fun b => ‖dilateSymbol (μ b) k w‖ ^ 2 * ‖G k w‖ ^ 2 :=
    (hcb k).mul continuous_const
  have hc : Continuous fun b => (2 * N + 1 : ℝ) *
      ∑ k ∈ s, ‖dilateSymbol (μ b) k w‖ ^ 2 * ‖G k w‖ ^ 2 :=
    continuous_const.mul (continuous_finsetSum s fun k _ => hcs k)
  refine (lintegral_mono fun b => enorm_sq_symSum_le hμ s G b w).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Ioc
    (Eventually.of_forall fun b => by simp only [Pi.zero_apply]; positivity),
    ← intervalIntegral.integral_of_le one_le_two, sum_enorm_sq,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum fun k _ => (hcs k).intervalIntegrable _ _, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [intervalIntegral.integral_mul_const]
  exact mul_le_mul_of_nonneg_right (hV _) (by positivity)

private theorem enorm_sq_symSum_le_const {d N : ℕ} {μ : ℝ → Space d → ℂ} (hμ : ContFamily N μ)
    {V b : ℝ} (hV0 : 0 ≤ V) (hV : ∀ w, ‖μ b w‖ ^ 2 ≤ V) (s : Finset ℤ)
    (G : ℤ → Space d → ℂ) (w : Space d) :
    ‖symSum μ s G b w‖ₑ ^ 2 ≤ ENNReal.ofReal ((2 * N + 1) * V) * ∑ k ∈ s, ‖G k w‖ₑ ^ 2 := by
  refine (enorm_sq_symSum_le hμ s G b w).trans ?_
  rw [sum_enorm_sq, ← ENNReal.ofReal_mul (by positivity), mul_assoc]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hV _) (by positivity)

private theorem plancherel_symSum {d N : ℕ} {μ : ℝ → Space d → ℂ} (hμ : ContFamily N μ)
    (s : Finset ℤ) {G : ℤ → Space d → ℂ} (hG : ∀ k, Continuous (G k)) (b : ℝ) :
    ∫⁻ x, ‖𝓕⁻ (symSum μ s G b) x‖ₑ ^ 2 = ∫⁻ w, ‖symSum μ s G b w‖ₑ ^ 2 :=
  have hc := continuous_slice (continuous_symSum hμ s hG) b
  have hs := compact_slice (symSum_eq_zero hμ s G) b
  lintegral_fourierInv (hc.integrable_of_hasCompactSupport hs) (hc.memLp_of_hasCompactSupport hs)

private theorem lintegral_sum_const {d : ℕ} (s : Finset ℤ) {G : ℤ → Space d → ℂ}
    (hG : ∀ k, Continuous (G k)) (C : ℝ≥0∞) :
    ∫⁻ w, C * ∑ k ∈ s, ‖G k w‖ₑ ^ 2 = C * ∑ k ∈ s, ∫⁻ w, ‖G k w‖ₑ ^ 2 := by
  have h (k : ℤ) : Measurable fun w => ‖G k w‖ₑ ^ 2 := (hG k).measurable.enorm.pow_const 2
  rw [lintegral_const_mul _ (Finset.measurable_fun_sum s fun k _ => h k),
    lintegral_finsetSum s fun k _ => h k]

private theorem energy_one {d N : ℕ} {μ : ℝ → Space d → ℂ} (hμ : ContFamily N μ)
    {V b : ℝ} (hV0 : 0 ≤ V) (hV : ∀ w, ‖μ b w‖ ^ 2 ≤ V) (s : Finset ℤ)
    {G : ℤ → Space d → ℂ} (hG : ∀ k, Continuous (G k)) :
    ∫⁻ x, ‖𝓕⁻ (symSum μ s G b) x‖ₑ ^ 2 ≤
      ENNReal.ofReal ((2 * N + 1) * V) * ∑ k ∈ s, ∫⁻ w, ‖G k w‖ₑ ^ 2 := by
  rw [plancherel_symSum hμ s hG, ← lintegral_sum_const s hG]
  exact lintegral_mono fun w => enorm_sq_symSum_le_const hμ hV0 hV s G w

private theorem energy_family {d N : ℕ} {μ : ℝ → Space d → ℂ} (hμ : ContFamily N μ)
    {V : ℝ} (hV0 : 0 ≤ V) (hV : ∀ w, ∫ b in (1 : ℝ)..2, ‖μ b w‖ ^ 2 ≤ V) (s : Finset ℤ)
    {G : ℤ → Space d → ℂ} (hG : ∀ k, Continuous (G k)) :
    ∫⁻ x, ∫⁻ b in Ioc (1 : ℝ) 2, ‖𝓕⁻ (symSum μ s G b) x‖ₑ ^ 2 ≤
      ENNReal.ofReal ((2 * N + 1) * V) * ∑ k ∈ s, ∫⁻ w, ‖G k w‖ₑ ^ 2 := by
  have hc := continuous_symSum hμ s hG
  have hF := continuous_fourierInv_family hc (symSum_eq_zero hμ s G)
  rw [lintegral_lintegral_swap
    ((hF.comp continuous_swap).measurable.enorm.pow_const 2).aemeasurable]
  simp only [plancherel_symSum hμ s hG]
  rw [lintegral_lintegral_swap (hc.measurable.enorm.pow_const 2).aemeasurable,
    ← lintegral_sum_const s hG]
  exact lintegral_mono fun w => lintegral_symSum_slice hμ hV0 hV s G w

private theorem cauchy_schwarz {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {ρ : Measure Y} [SFinite ρ] {f h : X → Y → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) (hh : Measurable (Function.uncurry h)) :
    ∫⁻ x, ∫⁻ y, f x y * h x y ∂ρ ∂ν ≤
      (∫⁻ x, ∫⁻ y, f x y ^ 2 ∂ρ ∂ν) ^ (1 / 2 : ℝ) *
        (∫⁻ x, ∫⁻ y, h x y ^ 2 ∂ρ ∂ν) ^ (1 / 2 : ℝ) := by
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (ν.prod ρ) Real.HolderConjugate.two_two
    hf.aemeasurable hh.aemeasurable
  simp only [ENNReal.rpow_two] at h1
  rw [lintegral_prod _ (hf.mul hh).aemeasurable, lintegral_prod _ (hf.pow_const 2).aemeasurable,
    lintegral_prod _ (hh.pow_const 2).aemeasurable] at h1
  exact h1

private theorem constants_le {M V₀ V₁ V₂ : ℝ} (hM : 0 ≤ M) (h₀ : 0 ≤ V₀) (h₁ : 0 ≤ V₁)
    (h₂ : 0 ≤ V₂) (S : ℝ≥0∞) :
    ENNReal.ofReal (M * V₂) * S + 2 * ((ENNReal.ofReal (M * V₀) * S) ^ (1 / 2 : ℝ) *
      (ENNReal.ofReal (M * V₁) * S) ^ (1 / 2 : ℝ)) =
      ENNReal.ofReal (M * (V₂ + 2 * √(V₀ * V₁))) * S := by
  have h3 : ENNReal.ofReal (M * V₀) * S * (ENNReal.ofReal (M * V₁) * S) =
      (ENNReal.ofReal (M * √(V₀ * V₁)) * S) ^ (2 : ℝ) := by
    rw [ENNReal.rpow_two, mul_pow, ← ENNReal.ofReal_pow (by positivity), mul_pow,
      Real.sq_sqrt (by positivity), mul_mul_mul_comm, ← ENNReal.ofReal_mul (by positivity), ← sq]
    congr 2
    ring
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), h3, ← ENNReal.rpow_mul]
  norm_num
  rw [← mul_assoc, ← add_mul, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  ring

/-! ### The value at one aperture -/

private theorem convolve_apply {d N : ℕ} {m : ℝ → Space d → ℂ} (hm : SymbolFamily N m)
    (A : Finset ℝ) (k : ℤ) {f : Space d → ℂ} (hf : Integrable f) (x : Space d) (a : A) :
    convolveKernel (familyKernel m A k) f x a =
      𝓕⁻ (fun w => 𝓕 f w • dilateSymbol (m a) k w) x := by
  have hi (b : A) := inverseFourier_smul_eq_convolve
    ((continuous_dilate (contFamily_self hm) b k).integrable_of_hasCompactSupport
      (compact_dilate (contFamily_self hm) b k)) hf x
  rw [(hi a).2]
  exact eval_integral (f := fun y => f y • familyKernel m A k (x - y)) (fun b => (hi b).1) a

private theorem sum_convolve_apply {d N : ℕ} {m : ℝ → Space d → ℂ} (hm : SymbolFamily N m)
    (A : Finset ℝ) (s : Finset ℤ) {g : ℤ → Space d → ℂ} (hgi : ∀ k, Integrable (g k))
    (x : Space d) (a : A) :
    (∑ k ∈ s, convolveKernel (familyKernel m A k) (g k) x) a =
      𝓕⁻ (symSum m s (fun k => 𝓕 (g k)) a) x := by
  rw [Finset.sum_apply]
  simp only [convolve_apply hm A _ (hgi _), fourierInv_eq_spatialPhase_smul]
  rw [← integral_finsetSum s fun k _ => integrable_spatialPhase_smul x ?_]
  · refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [symSum, Finset.mul_sum, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  · exact ((continuous_fourier_of_integrable (hgi k)).smul
      (continuous_dilate (contFamily_self hm) a k)).integrable_of_hasCompactSupport
      (compact_dilate (contFamily_self hm) a k).smul_left

private theorem hasDerivAt_symSum {d N : ℕ} {m : ℝ → Space d → ℂ} (hm : SymbolFamily N m)
    (s : Finset ℤ) (G : ℤ → Space d → ℂ) (b : ℝ) (w : Space d) :
    HasDerivAt (fun b => symSum m s G b w)
      (symSum (fun b w => deriv (fun b => m b w) b) s G b w) b :=
  HasDerivAt.fun_sum fun k _ =>
    ((hasDerivAt_family hm b ((2 : ℝ) ^ (-k) • w)).differentiableAt.hasDerivAt).mul_const _

private theorem lintegral_sqSum {d : ℕ} (s : Finset ℤ) {g : ℤ → Space d → ℂ}
    (hgm : ∀ k, Measurable (g k)) :
    eLpNorm (sqSum s g) 2 volume ^ 2 = ∑ k ∈ s, ∫⁻ x, ‖g k x‖ₑ ^ 2 := by
  rw [eLpNorm_two_sq (measurable_sqSum s hgm).aestronglyMeasurable,
    ← lintegral_finsetSum s fun k _ => (hgm k).enorm.pow_const 2]
  refine lintegral_congr fun x => ?_
  rw [sum_enorm_sq, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    Real.norm_of_nonneg (sqSum_nonneg s g x), sqSum, Real.sq_sqrt (by positivity)]

private theorem le_of_sq_le {x y : ℝ≥0∞} (h : x ^ 2 ≤ y ^ 2) : x ≤ y :=
  (ENNReal.rpow_le_rpow_iff (z := 2) two_pos).1 (by simpa only [ENNReal.rpow_two] using h)

/-! ### The maximal function of a differentiable family -/

private theorem maximal_le {d : ℕ} {A : Finset ℝ} (hA : ∀ a ∈ A, a ∈ Icc (1 : ℝ) 2)
    {H : Space d → A → ℂ} {F F' : ℝ → Space d → ℂ}
    (hF : Continuous fun q : ℝ × Space d => F q.1 q.2)
    (hF' : Continuous fun q : ℝ × Space d => F' q.1 q.2)
    (hd : ∀ b x, HasDerivAt (fun b => F b x) (F' b x) b) (hHF : ∀ x (a : A), H x a = F a x)
    {E₀ E₁ E₂ : ℝ≥0∞} (e₀ : ∫⁻ x, ∫⁻ b in Ioc (1 : ℝ) 2, ‖F b x‖ₑ ^ 2 ≤ E₀)
    (e₁ : ∫⁻ x, ∫⁻ b in Ioc (1 : ℝ) 2, ‖F' b x‖ₑ ^ 2 ≤ E₁) (e₂ : ∫⁻ x, ‖F 1 x‖ₑ ^ 2 ≤ E₂) :
    eLpNorm H 2 volume ^ 2 ≤ E₂ + 2 * (E₀ ^ (1 / 2 : ℝ) * E₁ ^ (1 / 2 : ℝ)) := by
  have hH : Continuous H := by
    refine continuous_pi fun a => ?_
    simp only [hHF]
    exact hF.comp (Continuous.prodMk_right (a : ℝ))
  have hpt (x : Space d) : ‖H x‖ₑ ^ 2 ≤
      ‖F 1 x‖ₑ ^ 2 + 2 * ∫⁻ b in Ioc (1 : ℝ) 2, ‖F b x‖ₑ * ‖F' b x‖ₑ := by
    refine enorm_sq_pi_le fun a => ?_
    rw [hHF]
    exact enorm_sq_le_of_hasDerivAt (fun b => hd b x) (hF'.comp (Continuous.prodMk_left x))
      (hA a a.2)
  have hm1 : Measurable fun x => ‖F 1 x‖ₑ ^ 2 :=
    (hF.comp (Continuous.prodMk_right (1 : ℝ))).measurable.enorm.pow_const 2
  have hcs := cauchy_schwarz (ν := (volume : Measure (Space d)))
    (ρ := volume.restrict (Ioc (1 : ℝ) 2)) (f := fun x b => ‖F b x‖ₑ) (h := fun x b => ‖F' b x‖ₑ)
    (hF.comp continuous_swap).measurable.enorm (hF'.comp continuous_swap).measurable.enorm
  rw [eLpNorm_two_sq hH.aestronglyMeasurable]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left hm1, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  gcongr
  refine hcs.trans ?_
  gcongr

/-- The supremum over the apertures in `[1, 2]` of a sum over the scales is bounded on `L²`, with
the constant `V₂ + 2 √(V₀ V₁)`, where `V₀` and `V₁` bound the integrals over `b` of `|m_b|²` and
`|∂_b m_b|²`. -/
theorem family_two {d N : ℕ} {m : ℝ → Space d → ℂ} (hm : SymbolFamily N m) {V₀ V₁ V₂ : ℝ}
    (hV₀ : ∀ w, ∫ b in (1 : ℝ)..2, ‖m b w‖ ^ 2 ≤ V₀)
    (hV₁ : ∀ w, ∫ b in (1 : ℝ)..2, ‖deriv (fun b => m b w) b‖ ^ 2 ≤ V₁)
    (hV₂ : ∀ w, ‖m 1 w‖ ^ 2 ≤ V₂) {A : Finset ℝ} (hA : ∀ a ∈ A, a ∈ Icc (1 : ℝ) 2) (s : Finset ℤ)
    {g : ℤ → Space d → ℂ} (hgm : ∀ k, Measurable (g k)) (hgi : ∀ k, Integrable (g k))
    (hg2 : ∀ k, MemLp (g k) 2) :
    eLpNorm (fun x => ∑ k ∈ s, convolveKernel (familyKernel m A k) (g k) x) 2 volume ≤
      ENNReal.ofReal √((2 * N + 1) * (V₂ + 2 * √(V₀ * V₁))) * eLpNorm (sqSum s g) 2 volume := by
  have hG (k : ℤ) : Continuous (𝓕 (g k)) := continuous_fourier_of_integrable (hgi k)
  have hμ := contFamily_self hm
  have hμ' := contFamily_deriv hm
  have h₀ : 0 ≤ V₀ :=
    (intervalIntegral.integral_nonneg one_le_two fun _ _ => by positivity).trans (hV₀ 0)
  have h₁ : 0 ≤ V₁ :=
    (intervalIntegral.integral_nonneg one_le_two fun _ _ => by positivity).trans (hV₁ 0)
  have h₂ : 0 ≤ V₂ := (sq_nonneg _).trans (hV₂ 0)
  have hc := continuous_symSum hμ s hG
  have hc' := continuous_symSum hμ' s hG
  have hz := symSum_eq_zero hμ s fun k => 𝓕 (g k)
  have hz' := symSum_eq_zero hμ' s fun k => 𝓕 (g k)
  have hS (k : ℤ) : ∫⁻ w, ‖𝓕 (g k) w‖ₑ ^ 2 = ∫⁻ x, ‖g k x‖ₑ ^ 2 :=
    lintegral_fourier (hgi k) (hg2 k)
  have e₀ := energy_family hμ h₀ hV₀ s hG
  have e₁ := energy_family hμ' h₁ hV₁ s hG
  have e₂ := energy_one hμ h₂ hV₂ s hG
  have total := maximal_le hA (continuous_fourierInv_family hc hz)
    (continuous_fourierInv_family hc' hz')
    (hasDerivAt_fourierInv_family hc hc' hz hz' (hasDerivAt_symSum hm s _))
    (sum_convolve_apply hm A s hgi) e₀ e₁ e₂
  rw [constants_le (by positivity) h₀ h₁ h₂] at total
  simp only [hS, ← lintegral_sqSum s hgm] at total
  refine le_of_sq_le (total.trans_eq ?_)
  rw [mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]

end ConeMultiplier
