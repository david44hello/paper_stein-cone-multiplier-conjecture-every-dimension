/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Many.Finite
public import ConeMultiplier.Div.WeakLower

/-!
# Theorem 1.2, the aperture-entropy law
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open OAI.Analysis.Fourier.LocalSmoothing
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

variable {n : ℕ}

/-- The profile `y_+^λ` of the whole symbol. -/
private noncomputable def posPower (lam y : ℝ) : ℝ := (max y 0) ^ lam

private theorem measurable_posPower (lam : ℝ) : Measurable (posPower lam) :=
  (measurable_id.max measurable_const).pow_const lam

private theorem norm_posPower_le {lam : ℝ} (hlam : 0 < lam) (b : ℝ) (w : Spacetime n) :
    ‖heightSymbol (posPower lam) b w‖ ≤ 1 := by
  have h0 : 0 ≤ max (coneHeight b w) 0 := le_max_right _ _
  rw [heightSymbol, Complex.norm_real, posPower, Real.norm_of_nonneg (Real.rpow_nonneg h0 _)]
  exact Real.rpow_le_one h0 (max_le (Octave.coneHeight_le_one b w) zero_le_one) hlam.le

private theorem coneOp_eq_posPower {lam : ℝ} (hlam : 0 < lam) {b : ℝ} (hb : 0 < b)
    (f : 𝓢(Spacetime n, ℂ)) (z : Spacetime n) :
    coneOp lam b f z = symbolOp (heightSymbol (posPower lam) b) f z := by
  rw [symbolOp, coneOp, Real.fourierInv_eq, Real.fourierInv_eq]
  refine integral_congr_ae ?_
  filter_upwards [Octave.ae_temporal_ne_zero n] with w hw
  rw [heightSymbol, Octave.coneSymbol_eq hlam hb hw, posPower, SchwartzMap.fourier_coe]

/-- For a Schwartz function and a point the aperture enters continuously. -/
theorem continuousOn_coneOp_aperture {n : ℕ} {lam : ℝ} (hlam : 0 < lam) (f : 𝓢(Spacetime n, ℂ))
    (z : Spacetime n) : ContinuousOn (fun a : ℝ => coneOp lam a f z) (Ioi 0) := by
  intro a ha
  have ha0 : (0 : ℝ) < a := ha
  have h : Tendsto (fun b : ℝ => symbolOp (heightSymbol (posPower lam) b) f z) (𝓝 a)
      (𝓝 (symbolOp (heightSymbol (posPower lam) a) f z)) := by
    refine Octave.tendsto_symbolOp (M := 1)
      (fun b => ManyShells.measurable_heightSymbol (measurable_posPower lam) b)
      (fun b w => norm_posPower_le hlam b w) ?_ f z
    filter_upwards [Octave.ae_temporal_ne_zero n] with w hw
    have h1 : ContinuousAt (fun b : ℝ => coneHeight b w) a := by
      unfold coneHeight
      refine continuousAt_const.sub (continuousAt_const.div ((continuousAt_id.mul
        continuousAt_const).pow 2) ?_)
      exact pow_ne_zero 2 (mul_ne_zero ha0.ne' hw)
    have h2 : ContinuousAt (fun b : ℝ => posPower lam (coneHeight b w)) a :=
      (h1.max continuousAt_const).rpow_const (Or.inr hlam.le)
    exact (Complex.continuous_ofReal.tendsto _).comp h2
  have h3 : Tendsto (fun b : ℝ => coneOp lam b f z) (𝓝[Ioi 0] a) (𝓝 (coneOp lam a f z)) := by
    rw [coneOp_eq_posPower hlam ha0]
    refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact (coneOp_eq_posPower hlam hb f z).symm
  exact h3

theorem continuous_coneOp_any (lam a : ℝ) (f : 𝓢(Spacetime n, ℂ)) : Continuous (coneOp lam a f) :=
  continuous_fourierInv_any _

theorem measurable_maxOp (lam : ℝ) (E : Set ℝ) (f : 𝓢(Spacetime n, ℂ)) :
    Measurable (maxOp lam E f) :=
  (lowerSemicontinuous_iSup fun a => lowerSemicontinuous_iSup fun _ =>
    (continuous_coneOp_any lam a f).enorm.lowerSemicontinuous).measurable

/-- The weak norm is dominated by the strong one. -/
theorem weakNorm_le_strongNorm {p : ℝ} (hp : 0 < p) {g : Spacetime n → ℝ≥0∞} (hg : Measurable g) :
    weakNorm p g ≤ strongNorm p g := by
  refine iSup_le fun α => ?_
  rw [strongNorm]
  have h1 : (α : ℝ≥0∞) ^ p * volume {z | (α : ℝ≥0∞) < g z} ≤ ∫⁻ z, g z ^ p := by
    refine le_trans ?_ (mul_meas_ge_le_lintegral (hg.pow_const p) ((α : ℝ≥0∞) ^ p))
    exact mul_le_mul_right (measure_mono fun z hz => ENNReal.rpow_le_rpow (le_of_lt hz) hp.le) _
  have h2 := ENNReal.rpow_le_rpow h1 (by positivity : 0 ≤ 1 / p)
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne',
    ENNReal.rpow_one] at h2

theorem maxNormWeak_le_maxNorm {p : ℝ} (hp : 0 < p) (lam : ℝ) (E : Set ℝ) :
    maxNormWeak n p lam E ≤ maxNorm n p lam E :=
  sInf_le_sInf fun _ hC f => (weakNorm_le_strongNorm hp (measurable_maxOp lam E f)).trans (hC f)

/-- A bound for all finite sets of apertures is a bound for all apertures. -/
theorem strongNorm_le_of_finite {p : ℝ} (hp : 0 < p) {lam : ℝ} (hlam : 0 < lam) {E : Set ℝ}
    (hne : E.Nonempty) (hE : E ⊆ Ioi 0) (f : 𝓢(Spacetime n, ℂ)) {K : ℝ≥0∞}
    (h : ∀ B : Finset ℝ, (∀ b ∈ B, b ∈ E) →
      lpNorm p (fun z => ⨆ b ∈ B, ‖coneOp lam b f z‖ₑ) volume ≤ K) :
    strongNorm p (maxOp lam E f) ≤ K := by
  classical
  have : Nonempty E := hne.to_subtype
  set d : ℕ → E := TopologicalSpace.denseSeq E with hd
  set B : ℕ → Finset ℝ := fun N => (Finset.range N).image fun i => (d i : ℝ) with hB
  have hBE : ∀ N, ∀ b ∈ B N, b ∈ E := fun N b hb => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb
    exact (d i).2
  set G : ℕ → Spacetime n → ℝ≥0∞ := fun N z => ⨆ b ∈ B N, ‖coneOp lam b f z‖ₑ with hG
  have hGm : ∀ N, Measurable (G N) := fun N =>
    measurable_finsetSup (B N) fun b => (continuous_coneOp_any lam b f).measurable.enorm
  have hGmono : Monotone G := fun N M hNM z =>
    biSup_mono fun b hb => Finset.image_subset_image (Finset.range_mono hNM) hb
  have hsup : ∀ z, maxOp lam E f z ≤ ⨆ N, G N z := fun z => by
    refine iSup₂_le fun a ha => ?_
    have hcont : Continuous fun x : E => ‖coneOp lam x f z‖ₑ :=
      ((continuousOn_coneOp_aperture hlam f z).mono hE).domRestrict.enorm
    refine (TopologicalSpace.denseRange_denseSeq E).induction_on
      (p := fun x : E => ‖coneOp lam x f z‖ₑ ≤ ⨆ N, G N z) (⟨a, ha⟩ : E)
      (isClosed_le hcont continuous_const) fun i => ?_
    refine le_trans ?_ (le_iSup (fun N => G N z) (i + 1))
    exact le_iSup₂ (f := fun (b : ℝ) (_ : b ∈ B (i + 1)) => ‖coneOp lam b f z‖ₑ) (d i : ℝ)
      (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_self i), rfl⟩)
  have h1 : ∫⁻ z, maxOp lam E f z ^ p ≤ K ^ p := by
    calc ∫⁻ z, maxOp lam E f z ^ p ≤ ∫⁻ z, ⨆ N, G N z ^ p := by
          refine lintegral_mono fun z => (ENNReal.rpow_le_rpow (hsup z) hp.le).trans (le_of_eq ?_)
          exact (ENNReal.orderIsoRpow p hp).map_iSup fun N => G N z
      _ = ⨆ N, ∫⁻ z, G N z ^ p := lintegral_iSup (fun N => (hGm N).pow_const p)
          fun N M hNM z => ENNReal.rpow_le_rpow (hGmono hNM z) hp.le
      _ ≤ K ^ p := iSup_le fun N => by
          rw [← lpNorm_rpow hp]
          exact ENNReal.rpow_le_rpow (h (B N) (hBE N)) hp.le
  exact lpNorm_le_of_rpow hp h1

private theorem rootLog_le {N : ℕ} (hN : 1 ≤ N) : rootLog N ≤ 2 * √(Real.log (1 + N)) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : Real.log (2 + N) ≤ 4 * Real.log (1 + N) := by
    have h2 : Real.log (2 + N) ≤ Real.log ((1 + N) ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_pow] at h2
    have h3 : 0 ≤ Real.log (1 + N) := Real.log_nonneg (by linarith)
    push_cast at h2
    linarith
  calc rootLog N ≤ √(4 * Real.log (1 + N)) := Real.sqrt_le_sqrt h1
    _ = 2 * √(Real.log (1 + N)) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]

theorem lamMax_nonneg (n : ℕ) {p : ℝ} (hp : 0 < p) : 0 ≤ lamMax n p := by
  rw [lamMax]
  split_ifs with h
  · exact le_max_left _ _
  · have : 1 / 2 ≤ 1 / p := one_div_le_one_div_of_le hp (not_le.1 h).le
    exact mul_nonneg (by positivity) (by linarith)

/-- **Theorem 1.2**, the upper bound. -/
theorem maxNorm_le_entropyGrowth (hls : EuclideanLocalSmoothing) {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (hp : 1 < p) {lam : ℝ} (hlam : lamMax n p < lam) :
    ∃ C : ℝ≥0, ∀ E : Set ℝ, E.Nonempty → E ⊆ Ioi 0 →
      maxNorm n p lam E ≤ C * entropyGrowth (octaveCount E) := by
  classical
  have hp0 : 0 < p := by linarith
  have hlam0 : 0 < lam := (lamMax_nonneg n hp0).trans_lt hlam
  obtain ⟨C, hC, h⟩ := finite_upper_bound hls hn hp hlam
  refine ⟨(2 * C + 1).toNNReal, fun E hne hE => ?_⟩
  have hCpos : ((2 * C + 1).toNNReal : ℝ≥0∞) ≠ 0 := by
    simp only [ne_eq, ENNReal.coe_eq_zero, Real.toNNReal_eq_zero, not_le]
    linarith
  by_cases hD : octaveCount E = ⊤
  · rw [entropyGrowth, ite_eq_left hD, ENNReal.mul_top hCpos]
    exact le_top
  -- the octaves that `E` meets
  have hfin : {j : ℤ | (E ∩ Ico ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1))).Nonempty}.Finite :=
    Set.encard_ne_top_iff.1 hD
  set J := hfin.toFinset with hJ
  have hcard : (octaveCount E).toNat = J.card := by
    rw [octaveCount, hfin.encard_eq_coe_toFinset_card]
    rfl
  have hoct : ∀ a ∈ E, ∃ j ∈ J, a ∈ Ico ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1)) := fun a ha => by
    obtain ⟨j, hj⟩ := exists_mem_Ico_zpow (hE ha : (0 : ℝ) < a) one_lt_two
    exact ⟨j, hfin.mem_toFinset.2 ⟨a, ha, hj⟩, hj⟩
  have hJ1 : 1 ≤ J.card := by
    obtain ⟨a, ha⟩ := hne
    obtain ⟨j, hj, -⟩ := hoct a ha
    exact Finset.card_pos.2 ⟨j, hj⟩
  refine sInf_le fun f => ?_
  refine strongNorm_le_of_finite hp0 hlam0 hne hE f fun B hB => ?_
  -- the apertures of `B` in the form `2^j a`
  choose! o hoJ ho using hoct
  set A : Finset ℝ := B.image fun b => b / (2 : ℝ) ^ o b with hA
  have hA2 : ∀ a ∈ A, a ∈ Icc (1 : ℝ) 2 := fun a ha => by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
    have h1 := ho b (hB b hb)
    have h2 : (0 : ℝ) < 2 ^ o b := by positivity
    rw [mem_Ico, zpow_add_one₀ two_ne_zero] at h1
    exact ⟨(one_le_div h2).2 h1.1, (div_le_iff₀ h2).2 (by linarith [h1.2])⟩
  refine (lpNorm_mono hp0.le fun z => ?_).trans ((h J A hA2 f).trans (mul_le_mul_left ?_ _))
  · refine iSup₂_le fun b hb => ?_
    have h3 : b = (2 : ℝ) ^ o b * (b / (2 : ℝ) ^ o b) := by field_simp
    have h4 : b / (2 : ℝ) ^ o b ∈ A := Finset.mem_image.2 ⟨b, hb, rfl⟩
    calc ‖coneOp lam b f z‖ₑ = ‖coneOp lam ((2 : ℝ) ^ o b * (b / (2 : ℝ) ^ o b)) f z‖ₑ := by rw [← h3]
      _ ≤ ⨆ a ∈ A, ‖coneOp lam ((2 : ℝ) ^ o b * a) f z‖ₑ :=
        le_iSup₂ (f := fun (a : ℝ) (_ : a ∈ A) => ‖coneOp lam ((2 : ℝ) ^ o b * a) f z‖ₑ) _ h4
      _ ≤ _ := le_iSup₂ (f := fun (j : ℤ) (_ : j ∈ J) =>
        ⨆ a ∈ A, ‖coneOp lam ((2 : ℝ) ^ j * a) f z‖ₑ) (o b) (hoJ b (hB b hb))
  · rw [entropyGrowth, ite_eq_right hD, hcard, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by linarith),
      ← ENNReal.ofReal_mul (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 := rootLog_le hJ1
    have h6 : 0 ≤ √(Real.log (1 + J.card)) := Real.sqrt_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h5 hC]

/-- **Theorem 1.2**, the law, from local smoothing. -/
theorem theorem_1_2_law_proof (hls : EuclideanLocalSmoothing) {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (hp : 1 < p) {lam : ℝ} (hlam : lamMax n p < lam) :
    ∃ c C : ℝ≥0, 0 < c ∧ ∀ E : Set ℝ, E.Nonempty → E ⊆ Ioi 0 →
      c * entropyGrowth (octaveCount E) ≤ maxNormWeak n p lam E ∧
      maxNormWeak n p lam E ≤ maxNorm n p lam E ∧
      maxNorm n p lam E ≤ C * entropyGrowth (octaveCount E) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨c, hc, h1⟩ := weak_lower_bound (n := n) (by omega) hp.le
    ((lamMax_nonneg n hp0).trans_lt hlam)
  obtain ⟨C, h2⟩ := maxNorm_le_entropyGrowth hls hn hp hlam
  exact ⟨c, C, hc, fun E hne hE => ⟨h1 E hne hE, maxNormWeak_le_maxNorm hp0 lam E, h2 E hne hE⟩⟩

end ConeMultiplier
