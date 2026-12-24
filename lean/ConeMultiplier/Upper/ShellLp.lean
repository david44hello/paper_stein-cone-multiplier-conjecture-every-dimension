/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Upper.WavePointwise
public import ConeMultiplier.Upper.ConeKernel
public import ConeMultiplier.Upper.JoinTime
public import OAI.Analysis.Fourier.BochnerRiesz.Cutoff
public import OAI.Analysis.Fourier.WavePackets.Young
public import OAI.Analysis.Fourier.SquareFunction.VectorConvolution

/-!
# The maximal function of one shell at one scale, `p ≥ 2`, and the interior
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open OAI.Analysis.Fourier.LocalSmoothing
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

variable {n : ℕ}

private theorem shell_constants {p C₁ C₂ C₃ A₄ s ε R : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) (hR : 1 ≤ R)
    (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂) (h3 : 0 ≤ C₃) (h4 : 0 ≤ A₄) :
    (C₂ * R⁻¹) ^ p * (C₃ * R ^ (p - 1) * (1 + Real.log (1 + R))) *
        (C₁ * R ^ (1 / p) * (1 / R) ^ (-(s + ε / 2)) * A₄) ^ p ≤
      (C₁ * C₂ * A₄ * (C₃ * (1 + 2 ^ (p * ε / 2) / (p * ε / 2))) ^ (1 / p) * R ^ (s + ε)) ^ p := by
  have hp0 : 0 < p := by linarith
  have hR0 : 0 < R := by linarith
  set δ := p * ε / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  set K := 1 + 2 ^ δ / δ with hK
  have hK0 : 0 < K := by positivity
  have hlog : 1 + Real.log (1 + R) ≤ K * R ^ δ := by
    have h5 := Real.log_le_rpow_div (x := 1 + R) (by linarith) hδ0
    have h6 : (1 + R) ^ δ ≤ 2 ^ δ * R ^ δ := by
      rw [← Real.mul_rpow (by norm_num) hR0.le]
      exact Real.rpow_le_rpow (by linarith) (by linarith) hδ0.le
    have h7 : 1 ≤ R ^ δ := Real.one_le_rpow hR hδ0.le
    have h8 : (1 + R) ^ δ / δ ≤ 2 ^ δ / δ * R ^ δ := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h6 hδ0.le
    calc 1 + Real.log (1 + R) ≤ R ^ δ + 2 ^ δ / δ * R ^ δ := by linarith
      _ = _ := by rw [hK]; ring
  have hinv : (1 / R) ^ (-(s + ε / 2)) = R ^ (s + ε / 2) := by
    rw [one_div, Real.inv_rpow hR0.le, Real.rpow_neg hR0.le, inv_inv]
  have hr1 : (R⁻¹) ^ p = R ^ (-p) := by rw [Real.inv_rpow hR0.le, Real.rpow_neg hR0.le]
  have hpow : ∀ x : ℝ, (R ^ x) ^ p = R ^ (x * p) := fun x => (Real.rpow_mul hR0.le x p).symm
  rw [hinv, Real.mul_rpow h2 (by positivity), hr1,
    Real.mul_rpow (by positivity) h4, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow h1 (by positivity), hpow, hpow, one_div_mul_cancel hp0.ne', Real.rpow_one,
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) h4, Real.mul_rpow h1 h2, hpow,
    ← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hexp : R ^ (-p) * R ^ (p - 1) * R * R ^ ((s + ε / 2) * p) * R ^ δ = R ^ ((s + ε) * p) := by
    rw [← Real.rpow_add hR0, ← Real.rpow_add_one hR0.ne', ← Real.rpow_add hR0, ← Real.rpow_add hR0]
    congr 1
    rw [hδ]; ring
  calc C₂ ^ p * R ^ (-p) * (C₃ * R ^ (p - 1) * (1 + Real.log (1 + R))) *
        (C₁ ^ p * R * R ^ ((s + ε / 2) * p) * A₄ ^ p)
      ≤ C₂ ^ p * R ^ (-p) * (C₃ * R ^ (p - 1) * (K * R ^ δ)) *
        (C₁ ^ p * R * R ^ ((s + ε / 2) * p) * A₄ ^ p) := by gcongr
    _ = C₁ ^ p * C₂ ^ p * A₄ ^ p * (C₃ * K) *
        (R ^ (-p) * R ^ (p - 1) * R * R ^ ((s + ε / 2) * p) * R ^ δ) := by ring
    _ = _ := by rw [hexp]

/-- One half wave, all times, with the weight of `waveInput`. -/
private theorem slice_energy (hls : EuclideanLocalSmoothing) (hn : 2 ≤ n) {p : ℝ} (hp : 2 ≤ p)
    {ε : ℝ} (hε : 0 < ε) {χ ψ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) (hzero : (0 : Space n) ∉ tsupport ψ)
    (hcut : ∀ ξ, χ ξ ≠ 0 → ψ ξ = 1) {m : ℕ} (hm : 1 / p + (smoothingOrder n p + ε) < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ g : 𝓢(Space n, ℂ),
      ∫⁻ x : Space n, ∫⁻ u : ℝ, (decay m (u / R) * ‖halfWaveIntegral u (annularProject χ 1 g) x‖ₑ) ^ p ≤
        (ENNReal.ofReal (C * R ^ (1 / p) * (1 / R) ^ (-(smoothingOrder n p + ε))) *
          eLpNorm (annularProject χ 1 g) (ENNReal.ofReal p) volume) ^ p := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC, hb⟩ := localSmoothing_weighted_time_scale hls hn hψ hcψ hzero hp hε hm
  refine ⟨C, hC, fun R hR g => ?_⟩
  have h := (hb 1 R one_pos hR (annularProject χ 1 g)
    (annularProject_support_cutoff hχ hc one_pos g hcut)).2
  set F : Space n × ℝ → ℂ := scaledWeightedTimeFunction m R
    (fun z : Space n × ℝ => halfWaveIntegral z.2 (annularProject χ 1 g) z.1) with hF
  have hFc : Continuous F := continuous_scaledWeightedTimeFunction _ _ (continuous_halfWaveIntegral _)
  have h2 := ENNReal.rpow_le_rpow h hp0.le
  rw [eLpNorm_ofReal_rpow hp0 hFc.aestronglyMeasurable,
    lintegral_prod _ ((hFc.enorm.measurable.pow_const p).aemeasurable)] at h2
  refine le_trans (le_of_eq ?_) h2
  refine lintegral_congr fun x => lintegral_congr fun u => ?_
  congr 1
  rw [hF, scaledWeightedTimeFunction, enorm_smul, decay, Real.enorm_of_nonneg
    (Real.rpow_nonneg (by positivity) _), Real.rpow_neg (by positivity), Real.rpow_natCast]

/-- The integral over `t` of one shell at a fixed point `x` of the space. -/
private theorem time_step {p : ℝ} (hp0 : 0 < p) {R : ℝ} {A : Finset ℝ} {c₂ c₃ : ℝ≥0∞}
    {S : ℝ → ℝ → ℝ≥0∞} {G : ℝ × ℝ → ℝ≥0∞} (hG : Measurable G)
    (hS : ∀ a ∈ A, ∀ t, S a t ≤ c₂ * lineAverage R a G t)
    (hpl : ∫⁻ t, (⨆ a ∈ A, lineAverage R a G t) ^ p ≤ c₃ * ∫⁻ z, G z ^ p ∂planarMeasure R) :
    ∫⁻ t : ℝ, (⨆ a ∈ A, S a t) ^ p ≤ c₂ ^ p * c₃ * ∫⁻ z, G z ^ p := by
  calc _ ≤ ∫⁻ t : ℝ, c₂ ^ p * (⨆ a ∈ A, lineAverage R a G t) ^ p := by
        refine lintegral_mono fun t => ?_
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        refine ENNReal.rpow_le_rpow (iSup₂_le fun a ha => ?_) hp0.le
        refine (hS a ha t).trans (mul_le_mul_right ?_ _)
        exact le_iSup₂ (f := fun a (_ : a ∈ A) => lineAverage R a G t) a ha
    _ = c₂ ^ p * ∫⁻ t : ℝ, (⨆ a ∈ A, lineAverage R a G t) ^ p :=
        lintegral_const_mul _ ((measurable_finsetSup A fun a =>
          measurable_lineAverage R a hG).pow_const p)
    _ ≤ c₂ ^ p * (c₃ * ∫⁻ z, G z ^ p ∂planarMeasure R) := mul_le_mul_right hpl _
    _ ≤ c₂ ^ p * (c₃ * ∫⁻ z, G z ^ p) := by
        refine mul_le_mul_right (mul_le_mul_right ?_ _) _
        rw [lintegral_planarMeasure R (hG.pow_const p)]
        exact lintegral_mono fun z => mul_le_of_le_one_left' (decay_le_one _ _)
    _ = _ := by rw [mul_assoc]

/-- The integral over `x`, slice by slice. -/
private theorem space_step {p : ℝ} (hp0 : 0 < p) {G : Space n → ℝ × ℝ → ℝ≥0∞}
    (hG : Measurable fun q : Space n × (ℝ × ℝ) => G q.1 q.2) {k : ℝ≥0∞} (f : 𝓢(Spacetime n, ℂ))
    (hv : ∀ v : ℝ, ∫⁻ x : Space n, ∫⁻ u : ℝ, G x (u, v) ^ p ≤
      k ^ p * ∫⁻ x : Space n, ‖f (joinTime x v)‖ₑ ^ p) :
    ∫⁻ x : Space n, ∫⁻ z, G x z ^ p ≤ (k * eLpNorm f (ENNReal.ofReal p) volume) ^ p := by
  have hGx : ∀ x, Measurable (G x) := fun x => hG.comp measurable_prodMk_left
  have hGp : Measurable fun q : Space n × (ℝ × ℝ) => G q.1 q.2 ^ p := hG.pow_const p
  have hsw : ∀ x : Space n, ∫⁻ z, G x z ^ p = ∫⁻ v : ℝ, ∫⁻ u : ℝ, G x (u, v) ^ p := fun x => by
    rw [Measure.volume_eq_prod]
    exact lintegral_prod_symm _ ((hGx x).pow_const p).aemeasurable
  simp only [hsw]
  have hm2 : Measurable fun q : Space n × ℝ => ∫⁻ u : ℝ, G q.1 (u, q.2) ^ p :=
    Measurable.lintegral_prod_right' (f := fun r : (Space n × ℝ) × ℝ => G r.1.1 (r.2, r.1.2) ^ p)
      (hGp.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd)))
  rw [lintegral_lintegral_swap hm2.aemeasurable]
  have hfm : Measurable fun q : Space n × ℝ => ‖f (joinTime q.1 q.2)‖ₑ ^ p :=
    (f.continuous.enorm.measurable.pow_const p).comp measurePreserving_joinTime.measurable
  refine (lintegral_mono hv).trans (le_of_eq ?_)
  rw [lintegral_const_mul _ (Measurable.lintegral_prod_left' hfm),
    ← lintegral_lintegral_swap (f := fun (x : Space n) (v : ℝ) => ‖f (joinTime x v)‖ₑ ^ p)
      hfm.aemeasurable,
    ← lintegral_joinTime (f.continuous.enorm.measurable.pow_const p),
    ← eLpNorm_ofReal_rpow hp0 f.continuous.aestronglyMeasurable,
    ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]

private theorem measurable_slice {G : Space n → ℝ × ℝ → ℝ≥0∞}
    (hG : Measurable fun q : Space n × (ℝ × ℝ) => G q.1 q.2) (x : Space n) : Measurable (G x) :=
  hG.comp measurable_prodMk_left

/-- The two steps together, with constants as real numbers. -/
private theorem half_core {p : ℝ} (hp0 : 0 < p) {R c₂ c₃ k K : ℝ} (h2 : 0 ≤ c₂) (h3 : 0 ≤ c₃)
    (hk : 0 ≤ k) (hK : 0 ≤ K) (hconst : c₂ ^ p * c₃ * k ^ p ≤ K ^ p) {A : Finset ℝ}
    {S : ℝ → Spacetime n → ℝ≥0∞} (hSm : ∀ a, Measurable (S a)) {G : Space n → ℝ × ℝ → ℝ≥0∞}
    (hG : Measurable fun q : Space n × (ℝ × ℝ) => G q.1 q.2) (f : 𝓢(Spacetime n, ℂ))
    (hS : ∀ a ∈ A, ∀ x t, S a (joinTime x t) ≤ ENNReal.ofReal c₂ * lineAverage R a (G x) t)
    (hpl : ∀ x, ∫⁻ t, (⨆ a ∈ A, lineAverage R a (G x) t) ^ p ≤
      ENNReal.ofReal c₃ * ∫⁻ z, G x z ^ p ∂planarMeasure R)
    (hv : ∀ v : ℝ, ∫⁻ x : Space n, ∫⁻ u : ℝ, G x (u, v) ^ p ≤
      ENNReal.ofReal k ^ p * ∫⁻ x : Space n, ‖f (joinTime x v)‖ₑ ^ p) :
    ∫⁻ z, (⨆ a ∈ A, S a z) ^ p ≤ (ENNReal.ofReal K * eLpNorm f (ENNReal.ofReal p) volume) ^ p := by
  have hGx : ∀ x, Measurable (G x) := fun x => hG.comp measurable_prodMk_left
  rw [lintegral_joinTime ((measurable_finsetSup A hSm).pow_const p)]
  have hc2m : Measurable fun x : Space n => ∫⁻ z, G x z ^ p :=
    Measurable.lintegral_prod_right' (hG.pow_const p)
  calc _ ≤ ∫⁻ x : Space n, ENNReal.ofReal c₂ ^ p * ENNReal.ofReal c₃ * ∫⁻ z, G x z ^ p :=
        lintegral_mono fun x => time_step hp0 (hGx x) (S := fun a t => S a (joinTime x t))
          (fun a ha t => hS a ha x t) (hpl x)
    _ = ENNReal.ofReal c₂ ^ p * ENNReal.ofReal c₃ * ∫⁻ x : Space n, ∫⁻ z, G x z ^ p :=
        lintegral_const_mul _ hc2m
    _ ≤ ENNReal.ofReal c₂ ^ p * ENNReal.ofReal c₃ *
          (ENNReal.ofReal k * eLpNorm f (ENNReal.ofReal p) volume) ^ p :=
        mul_le_mul_right (space_step hp0 hG f hv) _
    _ = ENNReal.ofReal c₂ ^ p * ENNReal.ofReal c₃ * ENNReal.ofReal k ^ p *
          eLpNorm f (ENNReal.ofReal p) volume ^ p := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← mul_assoc]
    _ ≤ _ := by
        rw [ENNReal.mul_rpow_of_nonneg (ENNReal.ofReal _) _ hp0.le]
        refine mul_le_mul_left ?_ _
        rw [ENNReal.ofReal_rpow_of_nonneg h2 hp0.le, ENNReal.ofReal_rpow_of_nonneg hk hp0.le,
          ENNReal.ofReal_rpow_of_nonneg hK hp0.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg h2 _),
          ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h2 _) h3)]
        exact ENNReal.ofReal_le_ofReal hconst

private theorem half_lp (hls : EuclideanLocalSmoothing) (hn : 2 ≤ n) {p : ℝ} (hp : 2 ≤ p)
    {ε : ℝ} (hε : 0 < ε) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : ∀ y, φ y ≠ 0 → 1 / 2 < y ∧ y < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 4 ≤ R → ∀ A : Finset ℝ, (∀ a ∈ A, a ∈ Icc (1 : ℝ) 2) →
      ∀ f : 𝓢(Spacetime n, ℂ),
        ∫⁻ z, (⨆ a ∈ A, ‖symbolOp (halfFamily (shellProfile φ R) a) f z‖ₑ) ^ p ≤
          (ENNReal.ofReal (C * R ^ (smoothingOrder n p + ε)) *
            eLpNorm f (ENNReal.ofReal p) volume) ^ p := by
  have hp0 : 0 < p := by linarith
  have hpi := Real.pi_pos
  obtain ⟨χ, hχ, hc, -, h1, hband⟩ := exists_annular_cutoff (n := n) (a := Real.pi / 8)
    (b := 2 * Real.pi / 8) (c := 2 * Real.pi * 8) (d := 4 * Real.pi * 8) (by positivity)
    (by linarith) (by linarith) (by linarith)
  obtain ⟨ψ, hψ, hcψ, hzero, h1ψ, -⟩ := exists_annular_cutoff (n := n) (a := Real.pi / 16)
    (b := Real.pi / 8) (c := 4 * Real.pi * 8) (d := 8 * Real.pi * 8) (by positivity)
    (by linarith) (by linarith) (by linarith)
  have hcut : ∀ ξ, χ ξ ≠ 0 → ψ ξ = 1 := fun ξ hξ => h1ψ ξ (hband ξ hξ).1.le (hband ξ hξ).2.le
  have hχ1 : ∀ ξ : Space n, 1 / 8 ≤ ‖ξ‖ → ‖ξ‖ ≤ 8 → χ ((2 * Real.pi) • ξ) = 1 := by
    intro ξ h8 h8'
    have h9 : ‖(2 * Real.pi) • ξ‖ = 2 * Real.pi * ‖ξ‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine h1 _ ?_ ?_ <;> rw [h9]
    · have := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ 2 * Real.pi); linarith
    · exact mul_le_mul_of_nonneg_left h8' (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / p + (smoothingOrder n p + ε / 2))
  obtain ⟨C₁, hC₁, hslice⟩ := slice_energy hls hn hp (half_pos hε) hχ hc hψ hcψ hzero hcut hm
  obtain ⟨C₂, hC₂, hwave⟩ := wave_pointwise hφ hs hχ hc hχ1 m
  obtain ⟨C₃, hC₃, hplanar⟩ := planar_estimate hp
  obtain ⟨A₄, hA₄, hproj⟩ := annularProject_uniform_bound hχ hc
  have hK : 0 ≤ C₁ * C₂ * A₄ * (C₃ * (1 + 2 ^ (p * ε / 2) / (p * ε / 2))) ^ (1 / p) := by positivity
  refine ⟨_, hK, fun R hR A hA f => ?_⟩
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hlog : 0 ≤ Real.log (1 + R) := Real.log_nonneg (by linarith)
  have hlog1 : 0 ≤ 1 + Real.log (1 + R) := by linarith
  have e2 : 0 ≤ C₁ * R ^ (1 / p) * (1 / R) ^ (-(smoothingOrder n p + ε / 2)) := by positivity
  have hGm := measurable_waveInput m hχ hc R f
  have hv : ∀ v : ℝ, ∫⁻ x : Space n, ∫⁻ u : ℝ, waveInput m χ R f x (u, v) ^ p ≤
      ENNReal.ofReal (C₁ * R ^ (1 / p) * (1 / R) ^ (-(smoothingOrder n p + ε / 2)) * A₄) ^ p *
        ∫⁻ x : Space n, ‖f (joinTime x v)‖ₑ ^ p := by
    intro v
    have h5 := hproj 1 one_pos (timeSlice f v) (ENNReal.ofReal p)
      (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith))
      ENNReal.ofReal_ne_top
    have h6 := (hslice R hR1 (timeSlice f v)).trans
      (ENNReal.rpow_le_rpow (mul_le_mul_right h5 _) hp0.le)
    have h7 : ∀ x : Space n, timeSlice f v x = f (joinTime x v) := fun x => by
      rw [timeSlice, (exists_timeSlice f v).choose_spec x]
    rw [← mul_assoc, ← ENNReal.ofReal_mul e2, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      eLpNorm_ofReal_rpow hp0 (timeSlice f v).continuous.aestronglyMeasurable] at h6
    simp only [h7] at h6
    exact h6
  have hSS : ∀ a ∈ A, ∀ (x : Space n) (t : ℝ),
      ‖symbolOp (halfFamily (shellProfile φ R) a) f (joinTime x t)‖ₑ ≤
        ENNReal.ofReal (C₂ * R⁻¹) * lineAverage R a (waveInput m χ R f x) t :=
    fun a ha x t => hwave R hR a (hA a ha) f x t
  have hpl : ∀ x : Space n, ∫⁻ t, (⨆ a ∈ A, lineAverage R a (waveInput m χ R f x) t) ^ p ≤
      ENNReal.ofReal (C₃ * R ^ (p - 1) * (1 + Real.log (1 + R))) *
        ∫⁻ z, waveInput m χ R f x z ^ p ∂planarMeasure R :=
    fun x => hplanar R hR1 A hA (waveInput m χ R f x) (measurable_slice (G := waveInput m χ R f) hGm x)
  have e1 : 0 ≤ C₂ * R⁻¹ := by positivity
  have e3 : 0 ≤ C₃ * R ^ (p - 1) := by positivity
  have e4 : 0 ≤ R ^ (smoothingOrder n p + ε) := by positivity
  have hcon := shell_constants (s := smoothingOrder n p) hp hε hR1 hC₁.le hC₂ hC₃.le hA₄.le
  have hmS : ∀ a : ℝ, Measurable fun z : Spacetime n =>
      ‖symbolOp (halfFamily (shellProfile φ R) a) f z‖ₑ :=
    fun a => (continuous_symbolOp _ _).enorm.measurable
  have hcore := half_core (R := R) (A := A)
    (S := fun a => fun z => ‖symbolOp (halfFamily (shellProfile φ R) a) f z‖ₑ)
    (G := waveInput m χ R f) hp0 e1 (mul_nonneg e3 hlog1) (mul_nonneg e2 hA₄.le)
    (mul_nonneg hK e4) hcon hmS hGm f
  exact hcore hSS hpl hv

/-- The symbol of a shell is bounded and measurable, so it may be multiplied with `𝓕 f`. -/
private theorem half_integrable {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : ∀ y, φ y ≠ 0 → 1 / 2 < y ∧ y < 2) {R : ℝ} (_ : 0 < R) (a : ℝ) (f : 𝓢(Spacetime n, ℂ)) :
    Integrable fun w => halfFamily (n := n) (shellProfile φ R) a w * 𝓕 (f : Spacetime n → ℂ) w := by
  have hc : HasCompactSupport φ := HasCompactSupport.intro (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 2))
    fun y hy => by_contra fun h => hy ⟨(hs y h).1.le, (hs y h).2.le⟩
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hφ.continuous
  obtain ⟨T, hT⟩ := (hasCompactSupport_positiveDyadicPower 0).exists_bound_of_continuous
    (contDiff_positiveDyadicPower 0).continuous
  have hf : Integrable (𝓕 (f : Spacetime n → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 f).integrable
  have htm : Measurable (temporal : Spacetime n → ℝ) := by unfold temporal; fun_prop
  have hsm : Measurable (spatialNorm : Spacetime n → ℝ) := by unfold spatialNorm; fun_prop
  have hm : Measurable (halfFamily (n := n) (shellProfile φ R) a) := by
    unfold halfFamily coneHeight shellProfile timeCut
    refine Complex.measurable_ofReal.comp ((measurable_const.mul
      ((contDiff_positiveDyadicPower 0).continuous.measurable.comp htm)).mul
      (hφ.continuous.measurable.comp (measurable_const.mul (measurable_const.sub
        ((hsm.pow_const 2).div ((measurable_const.mul htm).pow_const 2))))))
  refine hf.bdd_mul (c := T * M) hm.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  rw [halfFamily, Complex.norm_real, norm_mul, norm_mul]
  have h1 : ‖apertureCut a‖ ≤ 1 := by
    rw [Real.norm_of_nonneg apertureCut.nonneg]; exact apertureCut.le_one
  have h2 : ‖timeCut (temporal w)‖ ≤ T := hT _
  have h3 : ‖shellProfile φ R (coneHeight a w)‖ ≤ M := hM _
  have hT0 : 0 ≤ T := (norm_nonneg _).trans h2
  calc _ ≤ 1 * T * M := by
        exact mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one) h3 (norm_nonneg _)
          (by rw [one_mul]; exact hT0)
    _ = _ := by rw [one_mul]

private theorem half_integrable_refl {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : ∀ y, φ y ≠ 0 → 1 / 2 < y ∧ y < 2) {R : ℝ} (hR : 0 < R) (a : ℝ) (f : 𝓢(Spacetime n, ℂ)) :
    Integrable fun w => halfFamily (n := n) (shellProfile φ R) a (timeRefl n w) *
      𝓕 (f : Spacetime n → ℂ) w := by
  have h := ((timeRefl n).measurePreserving.integrable_comp_of_integrable
    (half_integrable hφ hs hR a (reflect f)))
  refine h.congr (Eventually.of_forall fun w => ?_)
  have h1 := Real.fourier_comp_linearIsometry (timeRefl n) (f : Spacetime n → ℂ) (timeRefl n w)
  rw [timeRefl_timeRefl] at h1
  simp only [Function.comp_apply]
  rw [← h1]
  rfl

/-- From the wave representation, the planar averaging estimate and local smoothing: the maximal
function over the apertures in `[1, 2]` of the shell of width `1/R` has norm `O(R^{s + ε})` on
`L^p`, where `s = max(0, (n-1)/2 - n/p)`. -/
theorem shell_lp (hls : EuclideanLocalSmoothing) {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 2 ≤ p)
    {ε : ℝ} (hε : 0 < ε) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : ∀ y, φ y ≠ 0 → 1 / 2 < y ∧ y < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 4 ≤ R → ∀ A : Finset ℝ, (∀ a ∈ A, a ∈ Icc (1 : ℝ) 2) →
      ∀ f : 𝓢(Spacetime n, ℂ),
        lpNorm p (fun z => ⨆ a ∈ A, ‖symbolOp (coneFamily (shellProfile φ R) a) f z‖ₑ) volume ≤
          ENNReal.ofReal (C * R ^ (smoothingOrder n p + ε)) *
            eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC, h⟩ := half_lp hls hn hp hε hφ hs
  refine ⟨2 * C, by positivity, fun R hR A hA f => ?_⟩
  have hR0 : 0 < R := by linarith
  set G : 𝓢(Spacetime n, ℂ) → Spacetime n → ℝ≥0∞ := fun f z =>
    ⨆ a ∈ A, ‖symbolOp (halfFamily (shellProfile φ R) a) f z‖ₑ with hG
  have hGm : ∀ f, Measurable (G f) := fun f =>
    measurable_finsetSup A fun a => (continuous_symbolOp _ _).enorm.measurable
  have hbound : ∀ z, (⨆ a ∈ A, ‖symbolOp (coneFamily (shellProfile φ R) a) f z‖ₑ) ≤
      G f z + G (reflect f) (timeRefl n z) := by
    intro z
    refine iSup₂_le fun a ha => ?_
    have hint : ∀ g : 𝓢(Spacetime n, ℂ),
        Integrable fun w => halfFamily (n := n) (shellProfile φ R) a w * 𝓕 (g : Spacetime n → ℂ) w :=
      fun g => half_integrable hφ hs hR0 a g
    have hadd : symbolOp (coneFamily (shellProfile φ R) a) f z =
        symbolOp (halfFamily (shellProfile φ R) a) f z +
          symbolOp (halfFamily (shellProfile φ R) a) (reflect f) (timeRefl n z) := by
      rw [← symbolOp_timeRefl, symbolOp, symbolOp, symbolOp, ← fourierInv_add_of_integrable (hint f)
        (half_integrable_refl hφ hs hR0 a f)]
      refine congrFun (congrArg _ (funext fun w => ?_)) z
      rw [coneFamily_eq_add, add_mul]
    rw [hadd]
    refine (enorm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact le_iSup₂ (f := fun a (_ : a ∈ A) =>
        ‖symbolOp (halfFamily (shellProfile φ R) a) f z‖ₑ) a ha
    · exact le_iSup₂ (f := fun a (_ : a ∈ A) =>
        ‖symbolOp (halfFamily (shellProfile φ R) a) (reflect f) (timeRefl n z)‖ₑ) a ha
  set B := ENNReal.ofReal (C * R ^ (smoothingOrder n p + ε)) * eLpNorm f (ENNReal.ofReal p) volume
  have h1 : lpNorm p (G f) volume ≤ B := lpNorm_le_of_rpow hp0 (h R hR A hA f)
  have h2 : lpNorm p (fun z => G (reflect f) (timeRefl n z)) volume ≤ B := by
    refine lpNorm_le_of_rpow hp0 ?_
    rw [(timeRefl n).measurePreserving.lintegral_comp ((hGm _).pow_const p)]
    refine (h R hR A hA (reflect f)).trans (le_of_eq ?_)
    rw [eLpNorm_reflect]
  calc _ ≤ lpNorm p (G f + fun z => G (reflect f) (timeRefl n z)) volume := by
        refine ENNReal.rpow_le_rpow (lintegral_mono fun z => ?_) (by positivity)
        exact ENNReal.rpow_le_rpow (hbound z) hp0.le
    _ ≤ lpNorm p (G f) volume + lpNorm p (fun z => G (reflect f) (timeRefl n z)) volume :=
        ENNReal.lintegral_Lp_add_le (hGm f).aemeasurable
          ((hGm _).comp (timeRefl n).continuous.measurable).aemeasurable (by linarith)
    _ ≤ B + B := add_le_add h1 h2
    _ = _ := by
        have h3 : ENNReal.ofReal (2 * C * R ^ (smoothingOrder n p + ε)) =
            2 * ENNReal.ofReal (C * R ^ (smoothingOrder n p + ε)) := by
          rw [mul_assoc, ENNReal.ofReal_mul (by norm_num)]
          norm_num
        rw [h3, ← two_mul, mul_assoc]

/-- The same for a fixed profile, from the decay of the kernels. -/
theorem interior_lp (n : ℕ) {p : ℝ} (hp : 1 ≤ p) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : ∀ y, y ≤ 0 → φ y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Finset ℝ, (∀ a ∈ A, a ∈ Icc (1 : ℝ) 2) → ∀ f : 𝓢(Spacetime n, ℂ),
      lpNorm p (fun z => ⨆ a ∈ A, ‖symbolOp (coneFamily φ a) f z‖ₑ) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C, e, hC, hb⟩ := coneFamily_kernel_bound n hφ hc hs
  have hφ1 : shellProfile φ 1 = φ := funext fun y => by rw [shellProfile, one_mul]
  set q : ℝ := ((n + 1 : ℕ) : ℝ) + 2 with hq
  have hmass : polynomialKernelMass (n + 1) q ≠ ⊤ := (polynomialKernelMass_lt_top (by rw [hq]; linarith)).ne
  set M := polynomialKernelMass (n + 1) q with hM
  refine ⟨C * M.toReal, by positivity, fun A hA f => lpNorm_le_of_rpow hp0 ?_⟩
  set k : Spacetime n → ℝ≥0∞ := fun z => ENNReal.ofReal (C * (‖z‖ + 1) ^ (-q)) with hk
  have hkm : Measurable k := ((continuous_norm.measurable.add_const 1).pow_const _ |>.const_mul C).ennreal_ofReal
  have hkint : ∫⁻ z, k z = ENNReal.ofReal C * M := by
    rw [hM, polynomialKernelMass, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun z => ENNReal.ofReal_mul hC
  have hpt : ∀ z, (⨆ a ∈ A, ‖symbolOp (coneFamily φ a) f z‖ₑ) ≤
      ∫⁻ y, k y * ‖f (z - y)‖ₑ := by
    intro z
    refine iSup₂_le fun a ha => ?_
    have hfam := symbolFamily_coneFamily (n := n) hφ hs
    have hcont : Continuous (coneFamily (n := n) φ a) :=
      hfam.smooth.continuous.comp (continuous_const.prodMk continuous_id)
    have hcomp : HasCompactSupport (coneFamily (n := n) φ a) := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : Spacetime n) ((2 : ℝ) ^ ((3 : ℕ) : ℤ))) ?_
      intro w hw
      by_contra h
      exact hw (by simpa using (hfam.annulus a w h).2)
    have hi : Integrable (coneFamily (n := n) φ a) volume := hcont.integrable_of_hasCompactSupport hcomp
    have h2 := (inverseFourier_smul_eq_convolve hi f.integrable z).2
    have h3 : symbolOp (coneFamily φ a) f z = convolveKernel (𝓕⁻ (coneFamily (n := n) φ a)) f z := by
      rw [← h2, symbolOp]
      refine congrFun (congrArg _ (funext fun w => ?_)) z
      rw [smul_eq_mul, mul_comm]
    rw [h3, convolveKernel]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← lintegral_sub_left_eq_self (fun y => k y * ‖f (z - y)‖ₑ) z]
    refine lintegral_mono fun y => ?_
    rw [enorm_smul, sub_sub_cancel, mul_comm]
    refine mul_le_mul_left ?_ _
    have h4 := (hb 1 le_rfl a (hA a ha) (z - y)).1
    rw [hφ1, one_pow, mul_one] at h4
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal h4
  calc _ ≤ ∫⁻ z, (∫⁻ y, k y * ‖f (z - y)‖ₑ) ^ p :=
        lintegral_mono fun z => ENNReal.rpow_le_rpow (hpt z) hp0.le
    _ ≤ (∫⁻ y, k y) ^ p * ∫⁻ z, ‖f z‖ₑ ^ p :=
        OAI.Analysis.Fourier.WavePackets.lintegral_convolution_rpow_le hkm
          f.continuous.enorm.measurable hp
    _ = _ := by
        rw [hkint, ← eLpNorm_ofReal_rpow hp0 f.continuous.aestronglyMeasurable,
          ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal hmass]

end ConeMultiplier
