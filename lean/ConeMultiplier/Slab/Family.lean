/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Upper.Theorem11
public import ConeMultiplier.Slab.Limit
public import ConeMultiplier.Many.Theorem12

/-!
# Theorem 1.2 on `L^p`: the canonical family, and the maximal bounds for finitely many octaves
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.LocalSmoothing OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave
open OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform

variable {n : ℕ}

/-- Bounded extensions are determined by their values on Schwartz functions. -/
private theorem family_coneExtension_unique {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p < ∞) {lam a : ℝ}
    {T S : Lp ℂ p (volume : Measure (Spacetime n)) →L[ℂ]
      Lp ℂ p (volume : Measure (Spacetime n))}
    (hT : IsConeExtension p lam a T) (hS : IsConeExtension p lam a S) :
    T = S := by
  have hd :
      DenseRange (fun g : 𝓢(Spacetime n, ℂ) => g.toLp p volume) := by
    exact SchwartzMap.denseRange_toLpCLM
      (E := Spacetime n) (F := ℂ) (μ := volume) (ne_of_lt hp)
  have hSchwartz : ∀ g : 𝓢(Spacetime n, ℂ),
      T (g.toLp p volume) = S (g.toLp p volume) := by
    intro g
    apply Lp.ext
    exact (hT g).trans (hS g).symm
  have hsub :
      Set.range (fun g : 𝓢(Spacetime n, ℂ) => g.toLp p volume) ⊆
        {x | T x = S x} := by
    rintro x ⟨g, rfl⟩
    exact hSchwartz g
  have hclosure :
      closure (Set.range (fun g : 𝓢(Spacetime n, ℂ) => g.toLp p volume)) ⊆
        {x | T x = S x} :=
    closure_minimal hsub (isClosed_eq T.continuous S.continuous)
  apply ContinuousLinearMap.ext
  intro x
  exact hclosure (hd x)

/-- On the positive half-line, rational values determine a continuous function. -/
private theorem family_eq_of_rat {u v : ℝ → ℂ}
    (hu : ContinuousOn u (Ioi 0)) (hv : ContinuousOn v (Ioi 0))
    (hrat : ∀ r : ℚ, 0 < (r : ℝ) → u (r : ℝ) = v (r : ℝ)) :
    ∀ a, 0 < a → u a = v a := by
  intro a ha
  by_contra hne
  have hd : 0 < dist (u a) (v a) := dist_pos.mpr hne
  have hua : ContinuousAt u a :=
    (hu a ha).continuousAt (isOpen_Ioi.mem_nhds ha)
  have hva : ContinuousAt v a :=
    (hv a ha).continuousAt (isOpen_Ioi.mem_nhds ha)
  obtain ⟨δu, hδu, hdu⟩ :=
    Metric.continuousAt_iff.mp hua (dist (u a) (v a) / 3) (by linarith)
  obtain ⟨δv, hδv, hdv⟩ :=
    Metric.continuousAt_iff.mp hva (dist (u a) (v a) / 3) (by linarith)
  have hmin : 0 < min δu δv := lt_min hδu hδv
  obtain ⟨r, har, hra⟩ :=
    exists_rat_btwn (show a < a + min δu δv by linarith)
  have hrpos : 0 < (r : ℝ) := lt_trans ha har
  have hrclose : dist (r : ℝ) a < min δu δv := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr har)]
    linarith
  have hur : dist (u (r : ℝ)) (u a) < dist (u a) (v a) / 3 :=
    hdu (lt_of_lt_of_le hrclose (min_le_left _ _))
  have hvr : dist (v (r : ℝ)) (v a) < dist (u a) (v a) / 3 :=
    hdv (lt_of_lt_of_le hrclose (min_le_right _ _))
  have hr : u (r : ℝ) = v (r : ℝ) := hrat r hrpos
  have htriangle :
      dist (u a) (v a) ≤
        dist (u (r : ℝ)) (u a) + dist (v (r : ℝ)) (v a) := by
    calc
      dist (u a) (v a) ≤
          dist (u a) (u (r : ℝ)) + dist (u (r : ℝ)) (v a) :=
        dist_triangle _ _ _
      _ = dist (u (r : ℝ)) (u a) + dist (v (r : ℝ)) (v a) := by
        rw [dist_comm (u a) (u (r : ℝ)), hr]
  linarith

/-- Two canonical families of the same function agree at almost every point for all apertures. -/
theorem IsCanonicalFamily.ae_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p < ∞) {lam : ℝ}
    {f : Lp ℂ p (volume : Measure (Spacetime n))} {U V : ℝ → Spacetime n → ℂ}
    (hU : IsCanonicalFamily p lam f U) (hV : IsCanonicalFamily p lam f V) :
    ∀ᵐ z, ∀ a, 0 < a → U a z = V a z := by
  have hfixed : ∀ a, 0 < a → U a =ᵐ[volume] V a := by
    intro a ha
    obtain ⟨T, hT, hUT⟩ := hU.extension a ha
    obtain ⟨S, hS, hVS⟩ := hV.extension a ha
    have hTS : T = S := family_coneExtension_unique hp hT hS
    rw [hTS] at hUT
    exact hUT.trans hVS.symm
  have hrat_each : ∀ r : ℚ,
      ∀ᵐ z, 0 < (r : ℝ) → U (r : ℝ) z = V (r : ℝ) z := by
    intro r
    by_cases hr : 0 < (r : ℝ)
    · filter_upwards [hfixed (r : ℝ) hr] with z hz
      exact fun _ => hz
    · exact Filter.Eventually.of_forall fun _ h => (hr h).elim
  have hrat :
      ∀ᵐ z, ∀ r : ℚ, 0 < (r : ℝ) → U (r : ℝ) z = V (r : ℝ) z :=
    ae_all_iff.mpr hrat_each
  filter_upwards [hU.continuous, hV.continuous, hrat] with z hUz hVz hz
  exact family_eq_of_rat hUz hVz hz

/-- The maximal threshold dominates the threshold for an individual multiplier. -/
private theorem family_lamSt_le_lamMax {q : ℝ} (hq : 0 < q) :
    lamSt n q ≤ lamMax n q := by
  by_cases hq2 : 2 ≤ q
  · have hrec : 1 / q ≤ (1 / 2 : ℝ) := by
      apply (div_le_iff₀ hq).2
      linarith
    have hid :
        (n : ℝ) * |1 / q - 1 / 2| - 1 / 2 =
          ((n : ℝ) - 1) / 2 - n / q := by
      rw [abs_of_nonpos (sub_nonpos.mpr hrec)]
      ring
    simp only [lamSt, lamMax, hq2, ite_true, hid, le_refl]
  · have hrec : (1 / 2 : ℝ) ≤ 1 / q := by
      apply (le_div_iff₀ hq).2
      have hq_lt : q < 2 := lt_of_not_ge hq2
      linarith
    have hx : 0 ≤ 1 / q - 1 / 2 := sub_nonneg.mpr hrec
    simp only [lamSt, lamMax, hq2, ite_false, abs_of_nonneg hx]
    apply max_le
    · exact mul_nonneg (by positivity) hx
    · nlinarith

/-- Multiplication by a finite number preserves an infimum over a nonempty set.
The nonemptiness here follows from the finiteness of its infimum. -/
private theorem family_bound_at_sInf {s : Set ℝ≥0∞} (hs : sInf s ≠ ⊤)
    {x b : ℝ≥0∞} (hb : b ≠ ⊤) (h : ∀ c ∈ s, x ≤ c * b) :
    x ≤ sInf s * b := by
  have hsne : s.Nonempty := by
    by_contra hempty
    have heq : s = ∅ := Set.not_nonempty_iff_eq_empty.mp hempty
    exact hs (by simp [heq])
  obtain ⟨c, hc⟩ := hsne
  have : Nonempty s := ⟨⟨c, hc⟩⟩
  have hrepr : sInf s = ⨅ c : s, (c : ℝ≥0∞) := by
    apply le_antisymm
    · exact le_iInf fun c => sInf_le c.property
    · exact le_sInf fun c hc =>
        iInf_le (fun c : s => (c : ℝ≥0∞)) ⟨c, hc⟩
  have hmul :
      (⨅ c : s, (c : ℝ≥0∞)) * b =
        ⨅ c : s, (c : ℝ≥0∞) * b := by
    exact ENNReal.iInf_mul (fun htop _ => (hb htop).elim)
  rw [hrepr, hmul]
  exact le_iInf fun c => h c c.property

/-- Schwartz functions have finite extended `L^p` norm. -/
private theorem family_schwartz_eLpNorm_ne_top (p : ℝ≥0∞)
    (g : 𝓢(Spacetime n, ℂ)) :
    eLpNorm g p volume ≠ ⊤ := by
  exact (g.memLp p volume).eLpNorm_ne_top

/-- The infimum defining the strong maximal norm gives the sharp bound on each
Schwartz function whenever that operator norm is finite. -/
private theorem family_strong_schwartz_bound {q lam : ℝ} {E : Set ℝ}
    (hE : maxNorm n q lam E ≠ ⊤) (g : 𝓢(Spacetime n, ℂ)) :
    strongNorm q (maxOp lam E g) ≤
      maxNorm n q lam E * eLpNorm g (ENNReal.ofReal q) volume := by
  apply family_bound_at_sInf
    (s := {C : ℝ≥0∞ | ∀ f : 𝓢(Spacetime n, ℂ),
      strongNorm q (maxOp lam E f) ≤ C * eLpNorm f (ENNReal.ofReal q) volume})
    hE (family_schwartz_eLpNorm_ne_top _ g)
  intro C hC
  exact hC g

/-- The corresponding sharp weak bound on Schwartz functions. -/
private theorem family_weak_schwartz_bound {q lam : ℝ} {E : Set ℝ}
    (hE : maxNormWeak n q lam E ≠ ⊤) (g : 𝓢(Spacetime n, ℂ)) :
    weakNorm q (maxOp lam E g) ≤
      maxNormWeak n q lam E * eLpNorm g (ENNReal.ofReal q) volume := by
  apply family_bound_at_sInf
    (s := {C : ℝ≥0∞ | ∀ f : 𝓢(Spacetime n, ℂ),
      weakNorm q (maxOp lam E f) ≤ C * eLpNorm f (ENNReal.ofReal q) volume})
    hE (family_schwartz_eLpNorm_ne_top _ g)
  intro C hC
  exact hC g

/-- The entropy upper bound is finite for a set meeting finitely many octaves. -/
private theorem family_maxNorm_lt_top (hls : EuclideanLocalSmoothing) (hn : 2 ≤ n)
    {q lam : ℝ} (hq : 1 < q) (hlam : lamMax n q < lam)
    {E : Set ℝ} (hne : E.Nonempty) (hE : E ⊆ Ioi 0)
    (hfin : octaveCount E ≠ ⊤) :
    maxNorm n q lam E < ⊤ := by
  obtain ⟨C, hC⟩ := maxNorm_le_entropyGrowth hls hn hq hlam
  have hent : entropyGrowth (octaveCount E) < ⊤ := by
    simp [entropyGrowth, hfin]
  have hCfin : (C : ℝ≥0∞) < ⊤ := by simp
  exact lt_of_le_of_lt (hC E hne hE) (ENNReal.mul_lt_top hCfin hent)

/-- Density provides Schwartz approximations with a prescribed geometric error. -/
theorem family_schwartz_approx {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p < ∞) (f : Lp ℂ p (volume : Measure (Spacetime n))) :
    ∃ g : ℕ → 𝓢(Spacetime n, ℂ),
      ∀ m, ‖(g m).toLp p volume - f‖ ≤ (1 / 8 : ℝ) ^ m := by
  classical
  have hd :
      DenseRange (fun g : 𝓢(Spacetime n, ℂ) => g.toLp p volume) := by
    exact SchwartzMap.denseRange_toLpCLM
      (E := Spacetime n) (F := ℂ) (μ := volume) (ne_of_lt hp)
  have happrox : ∀ m : ℕ, ∃ g : 𝓢(Spacetime n, ℂ),
      ‖g.toLp p volume - f‖ ≤ (1 / 8 : ℝ) ^ m := by
    intro m
    obtain ⟨y, hy, hdist⟩ :=
      Metric.mem_closure_iff.mp (hd f) ((1 / 8 : ℝ) ^ m) (by positivity)
    obtain ⟨g, rfl⟩ := hy
    refine ⟨g, ?_⟩
    rw [dist_comm] at hdist
    simpa only [dist_eq_norm] using hdist.le
  choose g hg using happrox
  exact ⟨g, hg⟩

/-- Consecutive terms of the approximation have summable norm bounds. -/
private theorem family_approx_increment {X : Type*} [NormedAddCommGroup X]
    {g : ℕ → X} {f : X}
    (hg : ∀ m, ‖g m - f‖ ≤ (1 / 8 : ℝ) ^ m) :
    ∀ m, ‖g (m + 1) - g m‖ ≤ 2 * (1 / 8 : ℝ) ^ m := by
  intro m
  calc
    ‖g (m + 1) - g m‖ = ‖(g (m + 1) - f) - (g m - f)‖ := by
      congr 1
      abel
    _ ≤ ‖g (m + 1) - f‖ + ‖g m - f‖ := norm_sub_le _ _
    _ ≤ (1 / 8 : ℝ) ^ (m + 1) + (1 / 8 : ℝ) ^ m :=
      add_le_add (hg (m + 1)) (hg m)
    _ ≤ 2 * (1 / 8 : ℝ) ^ m := by
      rw [pow_succ]
      have hnonneg : 0 ≤ (1 / 8 : ℝ) ^ m := by positivity
      nlinarith

/-- The compact intervals `[2^{-N}, 2^N]` of apertures. -/
private def window (N : ℕ) : Set ℝ := Icc ((2 : ℝ) ^ (-(N : ℤ))) (2 ^ (N : ℤ))

private theorem window_subset (N : ℕ) : window N ⊆ Ioi 0 := fun _ hx =>
  (zpow_pos two_pos _).trans_le hx.1

private theorem window_nonempty (N : ℕ) : (window N).Nonempty :=
  ⟨1, by rw [zpow_neg]; exact inv_le_one_of_one_le₀ (one_le_zpow₀ one_le_two (by positivity)),
    one_le_zpow₀ one_le_two (by positivity)⟩

private theorem octaveCount_window (N : ℕ) : octaveCount (window N) ≠ ⊤ := by
  have h : {j : ℤ | (window N ∩ Ico ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1))).Nonempty} ⊆
      Icc (-(N : ℤ) - 1) N := by
    rintro j ⟨x, hx, hj⟩
    have h1 : (2 : ℝ) ^ j ≤ 2 ^ (N : ℤ) := hj.1.trans hx.2
    have h2 : (2 : ℝ) ^ (-(N : ℤ)) < 2 ^ (j + 1) := hx.1.trans_lt hj.2
    rw [zpow_le_zpow_iff_right₀ one_lt_two] at h1
    rw [zpow_lt_zpow_iff_right₀ one_lt_two] at h2
    exact ⟨by omega, h1⟩
  exact ((Set.finite_Icc _ _).subset h).encard_lt_top.ne

private theorem exists_window {a : ℝ} (ha : 0 < a) : ∃ N, window N ∈ 𝓝 a := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt a one_lt_two
  obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt a⁻¹ one_lt_two
  refine ⟨max k l, Icc_mem_nhds ?_ ?_⟩
  · rw [zpow_neg, zpow_natCast]
    refine inv_lt_of_inv_lt₀ ha (hl.trans_le (pow_le_pow_right₀ one_le_two (le_max_right _ _)))
  · rw [zpow_natCast]
    exact hk.trans_le (pow_le_pow_right₀ one_le_two (le_max_left _ _))

private theorem eLpNorm_schwartz_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p < ∞) (g : 𝓢(Spacetime n, ℂ)) :
    eLpNorm g (ENNReal.ofReal p.toReal) volume = ‖g.toLp p volume‖ₑ := by
  rw [ENNReal.ofReal_toReal hp.ne, Lp.enorm_def, eLpNorm_congr_ae (g.coeFn_toLp p volume)]

/-- The limit of `T_a^λ g_m` for Schwartz functions `g_m` that tend to `f` rapidly. -/
private theorem family_of_approximation {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p < ∞) (hq0 : 0 < p.toReal)
    {lam : ℝ} (hlam0 : 0 < lam) {f : Lp ℂ p (volume : Measure (Spacetime n))}
    (hT : ∀ a : ℝ, 0 < a → ∃ T : Lp ℂ p (volume : Measure (Spacetime n)) →L[ℂ]
      Lp ℂ p (volume : Measure (Spacetime n)), IsConeExtension p lam a T)
    {g : ℕ → 𝓢(Spacetime n, ℂ)} (hg : ∀ m, ‖(g m).toLp p volume - f‖ ≤ (1 / 8 : ℝ) ^ m)
    (hinc : ∀ m, ‖(g (m + 1)).toLp p volume - (g m).toLp p volume‖ ≤ 2 * (1 / 8 : ℝ) ^ m)
    (hfinite : ∀ E : Set ℝ, E.Nonempty → E ⊆ Ioi 0 → octaveCount E ≠ ⊤ →
      maxNorm n p.toReal lam E < ⊤ ∧ maxNormWeak n p.toReal lam E < ⊤)
    (hsharp : ∀ E : Set ℝ, E.Nonempty → E ⊆ Ioi 0 → octaveCount E ≠ ⊤ → ∀ F : 𝓢(Spacetime n, ℂ),
      strongNorm p.toReal (maxOp lam E F) ≤
          maxNorm n p.toReal lam E * eLpNorm F (ENNReal.ofReal p.toReal) volume ∧
      weakNorm p.toReal (maxOp lam E F) ≤
          maxNormWeak n p.toReal lam E * eLpNorm F (ENNReal.ofReal p.toReal) volume) :
    ∃ U : ℝ → Spacetime n → ℂ, IsCanonicalFamily p lam f U ∧
      ∀ E : Set ℝ, E.Nonempty → E ⊆ Ioi 0 → octaveCount E ≠ ⊤ →
        strongNorm p.toReal (fun z => ⨆ a ∈ E, ‖U a z‖ₑ) ≤ maxNorm n p.toReal lam E * ‖f‖ₑ ∧
        weakNorm p.toReal (fun z => ⨆ a ∈ E, ‖U a z‖ₑ) ≤ maxNormWeak n p.toReal lam E * ‖f‖ₑ := by
  have hlim : Tendsto (fun m => (g m).toLp p volume) atTop (𝓝 f) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) hg
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hstep : ∀ N m, strongNorm p.toReal (maxOp lam (window N) (g (m + 1) - g m)) ≤
      maxNorm n p.toReal lam (window N) * 2 * (1 / 8) ^ m := by
    intro N m
    refine (hsharp _ (window_nonempty N) (window_subset N) (octaveCount_window N) _).1.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [eLpNorm_schwartz_eq hp, ← ofReal_norm]
    have h1 : (g (m + 1) - g m).toLp p volume = (g (m + 1)).toLp p volume - (g m).toLp p volume :=
      map_sub (SchwartzMap.toLpCLM ℂ ℂ p volume) (g (m + 1)) (g m)
    rw [h1]
    refine (ENNReal.ofReal_le_ofReal (hinc m)).trans_eq ?_
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  have hunif := ae_all_iff.2 fun N => ae_tendstoUniformlyOn_coneOp hq0 hlam0.le g
    (ENNReal.mul_ne_top (hfinite _ (window_nonempty N) (window_subset N) (octaveCount_window N)).1.ne
      (by simp : (2 : ℝ≥0∞) ≠ ⊤)) (hstep N)
  set U : ℝ → Spacetime n → ℂ := fun a z => limUnder atTop fun m => coneOp lam a (g m) z with hUdef
  have hpt : ∀ᵐ z, ∀ a, 0 < a → Tendsto (fun m => coneOp lam a (g m) z) atTop (𝓝 (U a z)) := by
    filter_upwards [hunif] with z hz a ha
    obtain ⟨N, hN⟩ := exists_window ha
    exact (hz N).tendsto_at (mem_of_mem_nhds hN)
  refine ⟨U, ⟨?_, fun a ha => ?_⟩, fun E hne hE hfin => ⟨?_, ?_⟩⟩
  · filter_upwards [hunif] with z hz a ha
    obtain ⟨N, hN⟩ := exists_window ha
    have h1 := (hz N).continuousOn (Frequently.of_forall fun m =>
      (continuousOn_coneOp_aperture hlam0 (g m) z).mono (window_subset N))
    exact (h1.continuousAt hN).continuousWithinAt
  · obtain ⟨T, hTa⟩ := hT a ha
    refine ⟨T, hTa, ?_⟩
    have h1 : Tendsto (fun m => T ((g m).toLp p volume)) atTop (𝓝 (T f)) := (T.continuous.tendsto f).comp hlim
    obtain ⟨ns, hns, h2⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
    filter_upwards [hpt, h2, ae_all_iff.2 fun m => hTa (g m)] with z h3 h4 h5
    simp only [h5] at h4
    exact tendsto_nhds_unique ((h3 a ha).comp hns.tendsto_atTop) h4
  · refine strongNorm_iSup_le_of_tendsto hq0 (F := fun m a z => coneOp lam a (g m) z)
      (fun m => measurable_maxOp lam E (g m)) (hpt.mono fun z hz a ha => hz a (hE ha))
      (R := fun m => maxNorm n p.toReal lam E * ‖(g m).toLp p volume‖ₑ)
      (ENNReal.Tendsto.const_mul hlim.enorm (Or.inr (hfinite E hne hE hfin).1.ne)) fun m => ?_
    rw [← eLpNorm_schwartz_eq hp]
    exact (hsharp E hne hE hfin (g m)).1
  · refine weakNorm_iSup_le_of_tendsto hq0 (F := fun m a z => coneOp lam a (g m) z)
      (hpt.mono fun z hz a ha => hz a (hE ha))
      (R := fun m => maxNormWeak n p.toReal lam E * ‖(g m).toLp p volume‖ₑ)
      (ENNReal.Tendsto.const_mul hlim.enorm (Or.inr (hfinite E hne hE hfin).2.ne)) fun m => ?_
    rw [← eLpNorm_schwartz_eq hp]
    exact (hsharp E hne hE hfin (g m)).2

/-- The supremum of a canonical family over any set of apertures is measurable. -/
theorem IsCanonicalFamily.aemeasurable_iSup {p : ℝ≥0∞} [Fact (1 ≤ p)] {lam : ℝ}
    {f : Lp ℂ p (volume : Measure (Spacetime n))} {U : ℝ → Spacetime n → ℂ}
    (hU : IsCanonicalFamily p lam f U) {E : Set ℝ} (hE : E ⊆ Ioi 0) :
    AEMeasurable fun z => ⨆ a ∈ E, ‖U a z‖ₑ := by
  rcases E.eq_empty_or_nonempty with rfl | hne
  · simp
  have : Nonempty E := hne.to_subtype
  have h1 : ∀ a, 0 < a → AEMeasurable fun z => ‖U a z‖ₑ := fun a ha => by
    obtain ⟨T, -, hT⟩ := hU.extension a ha
    exact ((Lp.aestronglyMeasurable (T f)).congr hT.symm).enorm
  refine (AEMeasurable.iSup fun i : ℕ => h1 (TopologicalSpace.denseSeq E i) (hE (Subtype.coe_prop _))).congr ?_
  filter_upwards [hU.continuous] with z hz
  have h2 : Continuous fun b : E => ‖U b z‖ₑ :=
    (continuousOn_iff_continuous_domRestrict.1 (hz.mono hE)).enorm
  refine le_antisymm (iSup_le fun i => le_iSup₂ (f := fun b (_ : b ∈ E) => ‖U b z‖ₑ) _ (Subtype.coe_prop _))
    (iSup₂_le fun a ha => ?_)
  exact (TopologicalSpace.denseRange_denseSeq E).induction_on
    (p := fun b : E => ‖U b z‖ₑ ≤ ⨆ i, ‖U (TopologicalSpace.denseSeq E i) z‖ₑ) ⟨a, ha⟩
    (isClosed_le h2 continuous_const) fun i => le_iSup (fun i => ‖U (TopologicalSpace.denseSeq E i) z‖ₑ) i

/-- **Theorem 1.2**, the norms extend from Schwartz functions to `L^p` for sets of apertures in finitely
many octaves. -/
theorem theorem_1_2_extension_proof (hls : EuclideanLocalSmoothing) (hn : 2 ≤ n) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp : p < ∞) {lam : ℝ} (hlam : lamMax n p.toReal < lam)
    (f : Lp ℂ p (volume : Measure (Spacetime n))) :
    ∃ U : ℝ → Spacetime n → ℂ, IsCanonicalFamily p lam f U ∧
      ∀ E : Set ℝ, E.Nonempty → E ⊆ Ioi 0 → octaveCount E ≠ ⊤ →
        strongNorm p.toReal (fun z => ⨆ a ∈ E, ‖U a z‖ₑ) ≤ maxNorm n p.toReal lam E * ‖f‖ₑ ∧
        weakNorm p.toReal (fun z => ⨆ a ∈ E, ‖U a z‖ₑ) ≤ maxNormWeak n p.toReal lam E * ‖f‖ₑ := by
  have hp0 : p ≠ 0 :=
    ne_of_gt (lt_trans (by norm_num : (0 : ℝ≥0∞) < 1) hp1)
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp0 (ne_of_lt hp)
  have hq1 : 1 < p.toReal := by
    have h : (1 : ℝ≥0∞).toReal < p.toReal :=
      (ENNReal.toReal_lt_toReal (by norm_num) (ne_of_lt hp)).2 hp1
    simpa using h
  have hlam0 : 0 < lam :=
    lt_of_le_of_lt (lamMax_nonneg n hq0) hlam
  have hst : lamSt n p.toReal < lam :=
    lt_of_le_of_lt (family_lamSt_le_lamMax hq0) hlam
  obtain ⟨C, hT⟩ := theorem_1_1_sufficiency_proof hls hn p hp1 hp hst
  obtain ⟨g, hg⟩ := family_schwartz_approx hp f
  have hinc : ∀ m,
      ‖(g (m + 1)).toLp p volume - (g m).toLp p volume‖ ≤
        2 * (1 / 8 : ℝ) ^ m :=
    family_approx_increment hg
  have hfinite : ∀ E : Set ℝ, E.Nonempty → E ⊆ Ioi 0 →
      octaveCount E ≠ ⊤ →
        maxNorm n p.toReal lam E < ⊤ ∧ maxNormWeak n p.toReal lam E < ⊤ := by
    intro E hne hE hfin
    have hs := family_maxNorm_lt_top hls hn hq1 hlam hne hE hfin
    exact ⟨hs, lt_of_le_of_lt (maxNormWeak_le_maxNorm hq0 lam E) hs⟩
  have hsharp : ∀ E : Set ℝ, E.Nonempty → E ⊆ Ioi 0 →
      octaveCount E ≠ ⊤ → ∀ F : 𝓢(Spacetime n, ℂ),
        strongNorm p.toReal (maxOp lam E F) ≤
            maxNorm n p.toReal lam E * eLpNorm F (ENNReal.ofReal p.toReal) volume ∧
        weakNorm p.toReal (maxOp lam E F) ≤
            maxNormWeak n p.toReal lam E * eLpNorm F (ENNReal.ofReal p.toReal) volume := by
    intro E hne hE hfin F
    obtain ⟨hs, hw⟩ := hfinite E hne hE hfin
    exact ⟨family_strong_schwartz_bound (ne_of_lt hs) F,
      family_weak_schwartz_bound (ne_of_lt hw) F⟩
  have hT : ∀ a : ℝ, 0 < a → ∃ T : Lp ℂ p (volume : Measure (Spacetime n)) →L[ℂ]
      Lp ℂ p (volume : Measure (Spacetime n)), IsConeExtension p lam a T := fun a ha =>
    (hT a ha).imp fun _ h => h.1
  exact family_of_approximation hp hq0 hlam0 hT hg hinc hfinite hsharp


end ConeMultiplier
