/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Slab.GeTwo
public import ConeMultiplier.Slab.LtTwo
public import ConeMultiplier.Many.Theorem12
public import OAI.Analysis.Fourier.WavePackets.Young

/-!
# Theorem 1.3, the maximal bound on a slab of temporal frequencies
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.LocalSmoothing OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave
open OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

variable {n : ℕ}

/-- The threshold below the square-integrable exponent. -/
private theorem slab_bound_lamMax_lt_two (n : ℕ) {p : ℝ}
    (_ : 1 < p) (hp2 : p < 2) :
    lamMax n p = ((n : ℝ) + 1) * (1 / p - 1 / 2) := by
  simp [lamMax, not_le.mpr hp2]

/-- Every positive aperture belongs to a dyadic octave. -/
private theorem slab_bound_exists_dyadic {b : ℝ} (hb : 0 < b) :
    ∃ j : ℤ, ∃ a : ℝ, a ∈ Icc (1 : ℝ) 2 ∧ b = (2 : ℝ) ^ j * a := by
  obtain ⟨j, hjlo, hjhi⟩ := exists_mem_Ico_zpow hb one_lt_two
  have hjpos : 0 < (2 : ℝ) ^ j := zpow_pos (by norm_num) _
  refine ⟨j, b / (2 : ℝ) ^ j, ⟨?_, ?_⟩, ?_⟩
  · apply (le_div_iff₀ hjpos).2
    simpa using hjlo
  · apply (div_le_iff₀ hjpos).2
    calc
      b ≤ (2 : ℝ) ^ (j + 1) := hjhi.le
      _ = 2 * (2 : ℝ) ^ j := by
        rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
        ring
  · field_simp [ne_of_gt hjpos]

/-- Combine the finite estimates on the two sides of `p = 2`. -/
private theorem slab_bound_finite (hls : EuclideanLocalSmoothing) (hn : 2 ≤ n)
    {p : ℝ} (hp : 1 < p) {lam : ℝ} (hlam : lamMax n p < lam)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (J : Finset ℤ) (A : Finset ℝ), (∀ a ∈ A, a ∈ Icc (1 : ℝ) 2) →
        ∀ g : 𝓢(Spacetime n, ℂ),
          (∀ w, 𝓕 g w ≠ 0 → |temporal w| ∈ Icc c₁ c₂) →
          lpNorm p (fun z => ⨆ j ∈ J, ⨆ a ∈ A,
            ‖coneOp lam ((2 : ℝ) ^ j * a) g z‖ₑ) volume ≤
              ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) volume := by
  by_cases hp2 : 2 ≤ p
  · exact slab_finite_ge_two hls hn hp2 hlam hc₁
  · have hp2' : p < 2 := lt_of_not_ge hp2
    have hthreshold :
        ((n : ℝ) + 1) * (1 / p - 1 / 2) < lam := by
      rw [slab_bound_lamMax_lt_two n hp hp2'] at hlam
      exact hlam
    exact slab_finite_lt_two (by omega) hp hp2' hthreshold hc₁

/-- A uniform bound over finite dyadic rectangles controls every positive aperture. -/
private theorem slab_bound_all_of_finite {p : ℝ} (hp : 0 < p)
    {lam : ℝ} (hlam : 0 < lam) (g : 𝓢(Spacetime n, ℂ)) {K : ℝ≥0∞}
    (h : ∀ (J : Finset ℤ) (A : Finset ℝ),
      (∀ a ∈ A, a ∈ Icc (1 : ℝ) 2) →
      lpNorm p (fun z => ⨆ j ∈ J, ⨆ a ∈ A,
        ‖coneOp lam ((2 : ℝ) ^ j * a) g z‖ₑ) volume ≤ K) :
    strongNorm p (maxOp lam (Ioi 0) g) ≤ K := by
  classical
  refine strongNorm_le_of_finite hp hlam
    (show (Ioi (0 : ℝ)).Nonempty from ⟨1, by norm_num⟩)
    (fun _ hb => hb) g ?_
  intro B hB
  have hdec : ∀ b : B, ∃ j : ℤ, ∃ a : ℝ,
      a ∈ Icc (1 : ℝ) 2 ∧ (b : ℝ) = (2 : ℝ) ^ j * a := by
    intro b
    exact slab_bound_exists_dyadic (hB (b : ℝ) b.property)
  choose j a ha hba using hdec
  let J : Finset ℤ := Finset.univ.image j
  let A : Finset ℝ := Finset.univ.image a
  have hA : ∀ a' ∈ A, a' ∈ Icc (1 : ℝ) 2 := by
    intro a' ha'
    change a' ∈ Finset.univ.image a at ha'
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha'
    exact ha b
  calc
    lpNorm p (fun z => ⨆ b ∈ B, ‖coneOp lam b g z‖ₑ) volume ≤
        lpNorm p (fun z => ⨆ j ∈ J, ⨆ a ∈ A,
          ‖coneOp lam ((2 : ℝ) ^ j * a) g z‖ₑ) volume := by
      apply lpNorm_mono hp.le
      intro z
      refine iSup_le fun b => iSup_le fun hb => ?_
      let b' : B := ⟨b, hb⟩
      have hjb : j b' ∈ J := by
        change j b' ∈ Finset.univ.image j
        exact Finset.mem_image.mpr ⟨b', Finset.mem_univ _, rfl⟩
      have hab : a b' ∈ A := by
        change a b' ∈ Finset.univ.image a
        exact Finset.mem_image.mpr ⟨b', Finset.mem_univ _, rfl⟩
      have hb_eq : b = (2 : ℝ) ^ j b' * a b' := hba b'
      rw [hb_eq]
      exact le_iSup_of_le (j b') (le_iSup_of_le hjb
        (le_iSup_of_le (a b') (le_iSup_of_le hab le_rfl)))
    _ ≤ K := h J A hA

/-- The slab estimate with no restriction on the set of positive apertures. -/
private theorem slab_bound_all (hls : EuclideanLocalSmoothing) (hn : 2 ≤ n)
    {p : ℝ} (hp : 1 < p) {lam : ℝ} (hlam : lamMax n p < lam)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : 𝓢(Spacetime n, ℂ),
      (∀ w, 𝓕 g w ≠ 0 → |temporal w| ∈ Icc c₁ c₂) →
      strongNorm p (maxOp lam (Ioi 0) g) ≤
        ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, hfinite⟩ := slab_bound_finite hls hn hp hlam hc₁
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hlam0 : 0 < lam := (lamMax_nonneg n hp0).trans_lt hlam
  refine ⟨C, hC, ?_⟩
  intro g hg
  exact slab_bound_all_of_finite hp0 hlam0 g
    (fun J A hA => hfinite J A hA g hg)

/-- Weighted Hölder and translation invariance for integration along a fixed vector. -/
private theorem slab_bound_temporal_integral_rpow {p : ℝ} (hp : 1 < p)
    {k : ℝ → ℂ} (hk : Measurable k) (v : Spacetime n)
    (f g : 𝓢(Spacetime n, ℂ))
    (hrep : ∀ z, g z = ∫ s : ℝ, k s * f (z - s • v)) :
    (∫⁻ z, ‖g z‖ₑ ^ p) ≤
      (∫⁻ s : ℝ, ‖k s‖ₑ) ^ p * ∫⁻ z, ‖f z‖ₑ ^ p := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hf : Measurable (f : Spacetime n → ℂ) := f.continuous.measurable
  calc
    (∫⁻ z, ‖g z‖ₑ ^ p) ≤
        ∫⁻ z, (∫⁻ s : ℝ, ‖k s‖ₑ * ‖f (z - s • v)‖ₑ) ^ p := by
      apply lintegral_mono
      intro z
      apply ENNReal.rpow_le_rpow ?_ hp0.le
      rw [hrep z]
      simpa only [enorm_mul] using
        enorm_integral_le_lintegral_enorm
          (fun s : ℝ => k s * f (z - s • v))
    _ ≤ ∫⁻ z, (∫⁻ s : ℝ, ‖k s‖ₑ) ^ (p - 1) *
        (∫⁻ s : ℝ, ‖k s‖ₑ * ‖f (z - s • v)‖ₑ ^ p) := by
      apply lintegral_mono
      intro z
      exact OAI.Analysis.Fourier.WavePackets.lintegral_weighted_rpow_le
        hk.enorm (by fun_prop) hp.le
    _ = (∫⁻ s : ℝ, ‖k s‖ₑ) ^ (p - 1) *
        (∫⁻ z, ∫⁻ s : ℝ, ‖k s‖ₑ * ‖f (z - s • v)‖ₑ ^ p) := by
      apply lintegral_const_mul''
      fun_prop
    _ = (∫⁻ s : ℝ, ‖k s‖ₑ) ^ (p - 1) *
        (∫⁻ s : ℝ, ∫⁻ z, ‖k s‖ₑ * ‖f (z - s • v)‖ₑ ^ p) := by
      rw [lintegral_lintegral_swap (by fun_prop)]
    _ = (∫⁻ s : ℝ, ‖k s‖ₑ) ^ (p - 1) *
        ((∫⁻ s : ℝ, ‖k s‖ₑ) * ∫⁻ z, ‖f z‖ₑ ^ p) := by
      congr 1
      have hid (s : ℝ) :
          (∫⁻ z, ‖k s‖ₑ * ‖f (z - s • v)‖ₑ ^ p) =
            ‖k s‖ₑ * ∫⁻ z, ‖f z‖ₑ ^ p := by
        have hm : AEMeasurable
            (fun z : Spacetime n => ‖f (z - s • v)‖ₑ ^ p) volume := by
          fun_prop
        rw [lintegral_const_mul'' (‖k s‖ₑ) hm,
          lintegral_sub_right_eq_self
            (fun z : Spacetime n => ‖f z‖ₑ ^ p) (s • v)]
      simp_rw [hid]
      exact lintegral_mul_const'' _ hk.enorm.aemeasurable
    _ = (∫⁻ s : ℝ, ‖k s‖ₑ) ^ p * ∫⁻ z, ‖f z‖ₑ ^ p := by
      rw [← mul_assoc]
      congr 1
      calc
        _ = (∫⁻ s : ℝ, ‖k s‖ₑ) ^ (p - 1) *
            (∫⁻ s : ℝ, ‖k s‖ₑ) ^ (1 : ℝ) := by
          rw [ENNReal.rpow_one]
        _ = (∫⁻ s : ℝ, ‖k s‖ₑ) ^ (p - 1 + 1) :=
          (ENNReal.rpow_add_of_nonneg _ _
            (sub_nonneg.mpr hp.le) zero_le_one).symm
        _ = _ := by
          congr 1
          ring

/-- Young's norm bound once the integral representation is known. -/
private theorem slab_bound_temporal_kernel_norm {p : ℝ} (hp : 1 < p)
    {k : ℝ → ℂ} (hk : Measurable k) (v : Spacetime n)
    (f g : 𝓢(Spacetime n, ℂ))
    (hrep : ∀ z, g z = ∫ s : ℝ, k s * f (z - s • v)) :
    eLpNorm g (ENNReal.ofReal p) volume ≤
      eLpNorm k 1 * eLpNorm f (ENNReal.ofReal p) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hpq0 : ENNReal.ofReal p ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr hp0)
  have hpqt : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have he := slab_bound_temporal_integral_rpow hp hk v f g hrep
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpq0 hpqt
      g.continuous.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_enorm hk.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hpq0 hpqt
      f.continuous.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofReal hp0.le]
  have hb := ENNReal.rpow_le_rpow he (show 0 ≤ 1 / p by positivity)
  simpa only [
    ENNReal.mul_rpow_of_nonneg _ _ (show 0 ≤ 1 / p by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] using hb

/-- Pairing with the temporal unit vector selects the temporal frequency. -/
private theorem slab_bound_axis_inner (w : Spacetime n) :
    inner ℝ w (joinTime (0 : Space n) 1) = temporal w := by
  simp [PiLp.inner_apply, joinTime, temporal, Fin.sum_univ_castSucc]

/-- The Fourier integral of the inverse transform of `ψ` is `ψ`. -/
private theorem slab_bound_inverse_fourier_integral
    (ψ : 𝓢(ℝ, ℂ)) (τ : ℝ) :
    (∫ s : ℝ, Real.fourierChar (-(s * τ)) • (𝓕⁻ ψ) s) = ψ τ := by
  have h : 𝓕 ((𝓕⁻ ψ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) τ = ψ τ := by
    change (𝓕 (𝓕⁻ ψ) : 𝓢(ℝ, ℂ)) τ = ψ τ
    rw [FourierTransform.fourier_fourierInv_eq]
  rw [Real.fourier_eq] at h
  have hreal (s : ℝ) : inner ℝ s τ = s * τ := by
    simp [mul_comm]
  simpa only [hreal] using h

/-- The double integral used for temporal convolution is absolutely integrable. -/
private theorem slab_bound_mixed_integrable
    (k : 𝓢(ℝ, ℂ)) (f : 𝓢(Spacetime n, ℂ)) (v z : Spacetime n) :
    Integrable (fun q : ℝ × Spacetime n =>
      k q.1 * (Real.fourierChar (inner ℝ q.2 (z - q.1 • v)) • 𝓕 f q.2))
      (volume.prod volume) := by
  have hchar : Continuous fun q : ℝ × Spacetime n =>
      (Real.fourierChar (inner ℝ q.2 (z - q.1 • v)) : ℂ) := by
    have := Real.continuous_fourierChar
    fun_prop
  have hcont : Continuous fun q : ℝ × Spacetime n =>
      k q.1 * (Real.fourierChar (inner ℝ q.2 (z - q.1 • v)) • 𝓕 f q.2) := by
    exact (k.continuous.comp continuous_fst).mul
        (hchar.mul ((𝓕 f).continuous.comp continuous_snd))
  have hbound : Integrable
      (fun q : ℝ × Spacetime n => ‖k q.1‖ * ‖𝓕 f q.2‖)
      (volume.prod volume) := by
    exact (k.integrable (μ := volume)).norm.mul_prod ((𝓕 f).integrable (μ := volume)).norm
  refine hbound.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [] with q
  simp only [norm_mul, Circle.norm_smul]
  exact le_rfl

/-- The temporal multiplier is convolution along the temporal axis. -/
private theorem slab_bound_temporal_representation
    (ψ : 𝓢(ℝ, ℂ)) (f g : 𝓢(Spacetime n, ℂ))
    (hfg : ∀ w, 𝓕 g w = ψ (temporal w) * 𝓕 f w) :
    ∃ k : 𝓢(ℝ, ℂ),
      (k : ℝ → ℂ) = 𝓕⁻ (ψ : ℝ → ℂ) ∧
      ∀ z, g z = ∫ s : ℝ,
        k s * f (z - s • joinTime (0 : Space n) 1) := by
  let k : 𝓢(ℝ, ℂ) := 𝓕⁻ ψ
  refine ⟨k, SchwartzMap.fourierInv_coe ψ, ?_⟩
  intro z
  let v : Spacetime n := joinTime (0 : Space n) 1
  have haxis (w : Spacetime n) : inner ℝ w v = temporal w :=
    slab_bound_axis_inner w
  have hphase (s : ℝ) (w : Spacetime n) :
      Real.fourierChar (inner ℝ w (z - s • v)) =
        Real.fourierChar (inner ℝ w z) *
          Real.fourierChar (-(s * temporal w)) := by
    rw [inner_sub_right, real_inner_smul_right, haxis, sub_eq_add_neg]
    exact Real.fourierChar.map_add_eq_mul _ _
  have hinner (w : Spacetime n) :
      (∫ s : ℝ, k s *
        (Real.fourierChar (inner ℝ w (z - s • v)) • 𝓕 f w)) =
        Real.fourierChar (inner ℝ w z) •
          (ψ (temporal w) * 𝓕 f w) := by
    calc
      _ = ∫ s : ℝ,
          ((Real.fourierChar (inner ℝ w z) : ℂ) *
            (Real.fourierChar (-(s * temporal w)) • k s)) * 𝓕 f w := by
        apply integral_congr_ae
        filter_upwards [] with s
        rw [hphase s w, mul_smul]
        simp only [Circle.smul_def, smul_eq_mul]
        ring
      _ = ((Real.fourierChar (inner ℝ w z) : ℂ) *
          (∫ s : ℝ, Real.fourierChar (-(s * temporal w)) • k s)) *
          𝓕 f w := by
        rw [integral_mul_const, integral_const_mul]
      _ = _ := by
        rw [show (∫ s : ℝ, Real.fourierChar (-(s * temporal w)) • k s) =
            ψ (temporal w) from
          slab_bound_inverse_fourier_integral ψ (temporal w)]
        simp only [Circle.smul_def, smul_eq_mul, mul_assoc]
  calc
    g z = ∫ w : Spacetime n, Real.fourierChar (inner ℝ w z) •
        (ψ (temporal w) * 𝓕 f w) := by
      rw [schwartz_apply_eq g z]
      apply integral_congr_ae
      filter_upwards [] with w
      rw [hfg w]
    _ = ∫ w : Spacetime n, ∫ s : ℝ, k s *
        (Real.fourierChar (inner ℝ w (z - s • v)) • 𝓕 f w) := by
      apply integral_congr_ae
      filter_upwards [] with w
      exact (hinner w).symm
    _ = ∫ s : ℝ, ∫ w : Spacetime n, k s *
        (Real.fourierChar (inner ℝ w (z - s • v)) • 𝓕 f w) :=
      (integral_integral_swap (slab_bound_mixed_integrable k f v z)).symm
    _ = ∫ s : ℝ, k s * f (z - s • v) := by
      apply integral_congr_ae
      filter_upwards [] with s
      rw [integral_const_mul, ← schwartz_apply_eq f (z - s • v)]

/-- Young's inequality for a multiplier acting only in the temporal variable. -/
theorem slab_bound_temporal_young {p : ℝ} (hp : 1 < p)
    (ψ : 𝓢(ℝ, ℂ)) (f g : 𝓢(Spacetime n, ℂ))
    (hfg : ∀ w, 𝓕 g w = ψ (temporal w) * 𝓕 f w) :
    eLpNorm g (ENNReal.ofReal p) volume ≤
      eLpNorm (𝓕⁻ (ψ : ℝ → ℂ)) 1 * eLpNorm f (ENNReal.ofReal p) := by
  obtain ⟨k, hk, hrep⟩ := slab_bound_temporal_representation ψ f g hfg
  have h := slab_bound_temporal_kernel_norm hp k.continuous.measurable
    (joinTime (0 : Space n) 1) f g hrep
  simpa only [hk] using h

/-- **Theorem 1.3**, the maximal bound. `ψ` is the symbol of `P_slab`, and `g = P_slab f`. The constant
does not depend on `ψ` and `f`. -/
theorem theorem_1_3_bound_proof (hls : EuclideanLocalSmoothing) (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p) {lam : ℝ}
    (hlam : lamMax n p < lam) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (_hc : c₁ < c₂) :
    ∃ C : ℝ≥0, ∀ ψ : 𝓢(ℝ, ℂ), (∀ τ, ψ τ ≠ 0 → |τ| ∈ Icc c₁ c₂) → ∀ f g : 𝓢(Spacetime n, ℂ),
      (∀ w, 𝓕 g w = ψ (temporal w) * 𝓕 f w) →
      strongNorm p (maxOp lam (Ioi 0) g) ≤
        C * eLpNorm (𝓕⁻ (ψ : ℝ → ℂ)) 1 * eLpNorm f (ENNReal.ofReal p) := by
  obtain ⟨C, hC, hbound⟩ := slab_bound_all hls hn hp hlam hc₁
  let Cnn : ℝ≥0 := ⟨C, hC⟩
  refine ⟨Cnn, ?_⟩
  intro ψ hψ f g hfg
  have hg : ∀ w, 𝓕 g w ≠ 0 → |temporal w| ∈ Icc c₁ c₂ := by
    intro w hw
    apply hψ (temporal w)
    intro hzero
    apply hw
    rw [hfg w, hzero, zero_mul]
  have hyoung := slab_bound_temporal_young hp ψ f g hfg
  have hCcoe : ENNReal.ofReal C = (Cnn : ℝ≥0∞) := by
    change ENNReal.ofReal (Cnn : ℝ) = (Cnn : ℝ≥0∞)
    exact ENNReal.ofReal_coe_nnreal
  have hmain := (hbound g hg).trans
    (mul_le_mul_of_nonneg_left hyoung
      (show 0 ≤ ENNReal.ofReal C from bot_le))
  simpa only [hCcoe, mul_assoc] using hmain

end ConeMultiplier
