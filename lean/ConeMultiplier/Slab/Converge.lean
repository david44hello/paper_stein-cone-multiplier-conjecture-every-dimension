/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Slab.Family
public import ConeMultiplier.Slab.Bound
public import ConeMultiplier.Slab.Projection
public import ConeMultiplier.Slab.ConvergeSpectrum
public import ConeMultiplier.Slab.ConvergeSymbol

/-!
# Theorem 1.3, convergence almost everywhere for spectra in a slab
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.LocalSmoothing OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave
open OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform

variable {n : ℕ}

/-- The three-term argument, with approximation uniform over positive apertures. -/
private theorem tendsto_of_uniform_approximation
    {u : ℝ → ℂ} {v : ℕ → ℝ → ℂ} {g : ℕ → ℂ} {x : ℂ}
    (hv : ∀ m, Tendsto (v m) atTop (𝓝 (g m)))
    (hg : Tendsto g atTop (𝓝 x))
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
      ∀ a : ℝ, 0 < a → dist (u a) (v m a) < ε) :
    Tendsto u atTop (𝓝 x) := by
  refine Metric.tendsto_nhds.2 ?_
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨m, hum, hgm⟩ :=
    ((hu (ε / 3) hε3).and
      ((Metric.tendsto_nhds.1 hg) (ε / 3) hε3)).exists
  filter_upwards
    [(Metric.tendsto_nhds.1 (hv m)) (ε / 3) hε3,
      eventually_ge_atTop (1 : ℝ)] with a hva ha1
  have hua := hum a (lt_of_lt_of_le zero_lt_one ha1)
  calc
    dist (u a) x ≤ dist (u a) (v m a) + dist (v m a) x :=
      dist_triangle _ _ _
    _ ≤ dist (u a) (v m a) +
        (dist (v m a) (g m) + dist (g m) x) :=
      add_le_add le_rfl (dist_triangle (v m a) (g m) x)
    _ < ε := by linarith

/-! ### Norms of the projections -/

private theorem converge_eLpNorm_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p < ∞) (g : 𝓢(Spacetime n, ℂ)) :
    eLpNorm g (ENNReal.ofReal p.toReal) volume = ‖g.toLp p volume‖ₑ := by
  rw [ENNReal.ofReal_toReal hp.ne, Lp.enorm_def, eLpNorm_congr_ae (g.coeFn_toLp p volume)]

private theorem converge_toLp_sub (p : ℝ≥0∞) [Fact (1 ≤ p)] (g h : 𝓢(Spacetime n, ℂ)) :
    (g - h).toLp p volume = g.toLp p volume - h.toLp p volume :=
  map_sub (SchwartzMap.toLpCLM ℂ ℂ p volume) g h

/-- The projection of a difference. -/
private theorem converge_projection_sub {ψ : 𝓢(ℝ, ℂ)} {g g' h h' : 𝓢(Spacetime n, ℂ)}
    (hg : ∀ w, 𝓕 g w = ψ (temporal w) * 𝓕 h w) (hg' : ∀ w, 𝓕 g' w = ψ (temporal w) * 𝓕 h' w)
    (w : Spacetime n) : 𝓕 (g - g') w = ψ (temporal w) * 𝓕 (h - h') w := by
  have h1 : ∀ u v : 𝓢(Spacetime n, ℂ), 𝓕 (u - v) = 𝓕 u - 𝓕 v := fun u v =>
    map_sub (FourierTransform.fourierCLM ℂ 𝓢(Spacetime n, ℂ)) u v
  rw [h1, h1, _root_.sub_apply, _root_.sub_apply, hg, hg', mul_sub]

private theorem converge_kernel_ne_top (ψ : 𝓢(ℝ, ℂ)) : eLpNorm (𝓕⁻ (ψ : ℝ → ℂ)) 1 ≠ ⊤ := by
  rw [← SchwartzMap.fourierInv_coe]
  exact ((𝓕⁻ ψ : 𝓢(ℝ, ℂ)).memLp 1 volume).eLpNorm_ne_top

/-- Successive terms of a rapidly convergent sequence. -/
private theorem converge_increment {X : Type*} [NormedAddCommGroup X] {g : ℕ → X} {f : X}
    (hg : ∀ m, ‖g m - f‖ ≤ (1 / 8 : ℝ) ^ m) (m : ℕ) : ‖g (m + 1) - g m‖ ≤ 2 * (1 / 8 : ℝ) ^ m := by
  have h1 := hg (m + 1)
  have h2 : 0 ≤ (1 / 8 : ℝ) ^ m := by positivity
  rw [pow_succ] at h1
  calc ‖g (m + 1) - g m‖ = ‖(g (m + 1) - f) - (g m - f)‖ := by rw [sub_sub_sub_cancel_right]
    _ ≤ ‖g (m + 1) - f‖ + ‖g m - f‖ := norm_sub_le _ _
    _ ≤ _ := by linarith [hg m]

private theorem converge_tendsto {X : Type*} [NormedAddCommGroup X] {g : ℕ → X} {f : X}
    (hg : ∀ m, ‖g m - f‖ ≤ (1 / 8 : ℝ) ^ m) : Tendsto g atTop (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) hg
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

private theorem converge_ofReal (m : ℕ) :
    ENNReal.ofReal (2 * (1 / 8 : ℝ) ^ m) = 2 * (1 / 8) ^ m := by
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]

private theorem converge_enorm_increment {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p < ∞)
    {h : ℕ → 𝓢(Spacetime n, ℂ)} {f : Lp ℂ p (volume : Measure (Spacetime n))}
    (hh : ∀ m, ‖(h m).toLp p volume - f‖ ≤ (1 / 8 : ℝ) ^ m) (m : ℕ) :
    eLpNorm (h (m + 1) - h m : 𝓢(Spacetime n, ℂ)) (ENNReal.ofReal p.toReal) volume ≤ 2 * (1 / 8) ^ m := by
  rw [converge_eLpNorm_eq hp, converge_toLp_sub, ← ofReal_norm, ← converge_ofReal]
  exact ENNReal.ofReal_le_ofReal (converge_increment (g := fun m => (h m).toLp p volume) hh m)

/-- The projections form a Cauchy sequence. -/
private theorem converge_cauchySeq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p < ∞) (hq : 1 < p.toReal)
    {ψ : 𝓢(ℝ, ℂ)} {g h : ℕ → 𝓢(Spacetime n, ℂ)} {f : Lp ℂ p (volume : Measure (Spacetime n))}
    (hh : ∀ m, ‖(h m).toLp p volume - f‖ ≤ (1 / 8 : ℝ) ^ m)
    (hg : ∀ m w, 𝓕 (g m) w = ψ (temporal w) * 𝓕 (h m) w) :
    CauchySeq fun m => (g m).toLp p (volume : Measure (Spacetime n)) := by
  set A := eLpNorm (𝓕⁻ (ψ : ℝ → ℂ)) 1 with hA
  have hAt : A ≠ ⊤ := converge_kernel_ne_top ψ
  refine cauchySeq_of_le_geometric (1 / 8) (A.toReal * 2) (by norm_num) fun m => ?_
  have h1 := slab_bound_temporal_young hq ψ _ _ (converge_projection_sub (hg (m + 1)) (hg m))
  have h2 := h1.trans (mul_le_mul_right (converge_enorm_increment hp hh m) _)
  rw [converge_eLpNorm_eq hp, converge_toLp_sub, ← hA, ← converge_ofReal, ← ENNReal.ofReal_toReal hAt,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ofReal_norm,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  rw [dist_comm, dist_eq_norm, mul_assoc]
  exact h2

/-- The maximal functions of the increments decrease rapidly. -/
private theorem converge_strongNorm (hls : EuclideanLocalSmoothing) (hn : 2 ≤ n) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p < ∞) (hq : 1 < p.toReal) {lam : ℝ} (hlam : lamMax n p.toReal < lam) {b₁ b₂ : ℝ} (hb₁ : 0 < b₁)
    (hb : b₁ < b₂) {ψ : 𝓢(ℝ, ℂ)} (hψ : ∀ τ, ψ τ ≠ 0 → |τ| ∈ Icc b₁ b₂)
    {g h : ℕ → 𝓢(Spacetime n, ℂ)} {f : Lp ℂ p (volume : Measure (Spacetime n))}
    (hh : ∀ m, ‖(h m).toLp p volume - f‖ ≤ (1 / 8 : ℝ) ^ m)
    (hg : ∀ m w, 𝓕 (g m) w = ψ (temporal w) * 𝓕 (h m) w) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧
      ∀ m, strongNorm p.toReal (maxOp lam (Ioi 0) (g (m + 1) - g m)) ≤ K * (1 / 8) ^ m := by
  obtain ⟨C, hC⟩ := theorem_1_3_bound_proof hls hn hq hlam hb₁ hb
  refine ⟨C * eLpNorm (𝓕⁻ (ψ : ℝ → ℂ)) 1 * 2, ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (converge_kernel_ne_top ψ)) (by simp), fun m => ?_⟩
  have h1 := hC ψ hψ _ _ (converge_projection_sub (hg (m + 1)) (hg m))
  rw [mul_assoc _ 2]
  exact h1.trans (mul_le_mul_right (converge_enorm_increment hp hh m) _)

/-! ### The limit of `T_a^λ g_m` is the canonical family -/

private theorem converge_canonical {p : ℝ≥0∞} [Fact (1 ≤ p)] {lam : ℝ} (hlam : 0 < lam)
    {f : Lp ℂ p (volume : Measure (Spacetime n))}
    (hT : ∀ a : ℝ, 0 < a → ∃ T : Lp ℂ p (volume : Measure (Spacetime n)) →L[ℂ]
      Lp ℂ p (volume : Measure (Spacetime n)), IsConeExtension p lam a T)
    {g : ℕ → 𝓢(Spacetime n, ℂ)} (hlim : Tendsto (fun m => (g m).toLp p volume) atTop (𝓝 f))
    {V : ℝ → Spacetime n → ℂ}
    (hV : ∀ᵐ z, TendstoUniformlyOn (fun m a => coneOp lam a (g m) z) (fun a => V a z) atTop (Ioi 0)) :
    IsCanonicalFamily p lam f V := by
  refine ⟨?_, fun a ha => ?_⟩
  · filter_upwards [hV] with z hz
    exact hz.continuousOn (Frequently.of_forall fun m => continuousOn_coneOp_aperture hlam (g m) z)
  · obtain ⟨T, hTa⟩ := hT a ha
    refine ⟨T, hTa, ?_⟩
    have h1 : Tendsto (fun m => T ((g m).toLp p volume)) atTop (𝓝 (T f)) :=
      (T.continuous.tendsto f).comp hlim
    obtain ⟨ns, hns, h2⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
    filter_upwards [hV, h2, ae_all_iff.2 fun m => hTa (g m)] with z h3 h4 h5
    simp only [h5] at h4
    exact tendsto_nhds_unique ((h3.tendsto_at ha).comp hns.tendsto_atTop) h4

/-- The conclusion for a sequence of Schwartz functions with a uniform limit. -/
private theorem converge_of_uniform {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p < ∞) {lam : ℝ} (hlam : 0 < lam)
    {f : Lp ℂ p (volume : Measure (Spacetime n))} {U V : ℝ → Spacetime n → ℂ}
    (hU : IsCanonicalFamily p lam f U) {g : ℕ → 𝓢(Spacetime n, ℂ)}
    (hlim : Tendsto (fun m => (g m).toLp p volume) atTop (𝓝 f))
    (hV : ∀ᵐ z, TendstoUniformlyOn (fun m a => coneOp lam a (g m) z) (fun a => V a z) atTop (Ioi 0)) :
    ∀ᵐ z, Tendsto (fun a => U a z) atTop (𝓝 (f z)) := by
  have hVc := converge_canonical hlam (fun a ha => (hU.extension a ha).imp fun _ h => h.1) hlim hV
  obtain ⟨ns, hns, h2⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  filter_upwards [hV, hU.ae_eq hp hVc, h2, ae_all_iff.2 fun m => (g m).coeFn_toLp p volume]
    with z h3 h4 h5 h6
  simp only [h6] at h5
  refine tendsto_of_uniform_approximation (v := fun m a => coneOp lam a (g (ns m)) z)
    (g := fun m => g (ns m) z) (fun m => tendsto_coneOp_atTop hlam (g (ns m)) z) h5 fun ε hε => ?_
  filter_upwards [hns.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.1 h3 ε hε)] with m hm a ha
  rw [h4 a ha]
  exact hm a ha

/-- **Theorem 1.3**, convergence. -/
theorem theorem_1_3_convergence_proof (hls : EuclideanLocalSmoothing) (hn : 2 ≤ n) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp : p < ∞) {lam : ℝ} (hlam : lamMax n p.toReal < lam) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hc : c₁ < c₂) (f : Lp ℂ p (volume : Measure (Spacetime n))) (hf : HasSlabSpectrum c₁ c₂ f)
    {U : ℝ → Spacetime n → ℂ} (hU : IsCanonicalFamily p lam f U) :
    ∀ᵐ z, Tendsto (fun a => U a z) atTop (𝓝 (f z)) := by
  have hq : 1 < p.toReal := by
    have h := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp.ne).2 hp1
    rwa [ENNReal.toReal_one] at h
  have hq0 : 0 < p.toReal := zero_lt_one.trans hq
  have hlam0 : 0 < lam := (lamMax_nonneg n hq0).trans_lt hlam
  obtain ⟨ψ, hψ1, hψ⟩ := exists_temporalCutoff hc₁ hc
  obtain ⟨h, hh⟩ := family_schwartz_approx hp f
  choose g hg using fun m => (slabProjection_existsUnique ψ (h m)).exists
  have hlim : Tendsto (fun m => (g m).toLp p volume) atTop (𝓝 f) :=
    tendsto_slabProjection (by linarith) (by linarith) hψ1 hf hg (converge_tendsto hh)
      (converge_cauchySeq hp hq hh hg)
  obtain ⟨K, hK, hstep⟩ := converge_strongNorm hls hn hp hq hlam (by linarith : 0 < c₁ / 2)
    (by linarith : c₁ / 2 < 2 * c₂) hψ hh hg
  exact converge_of_uniform hp hlam0 hU hlim (ae_tendstoUniformlyOn_coneOp hq0 hlam0.le g hK hstep)

end ConeMultiplier
