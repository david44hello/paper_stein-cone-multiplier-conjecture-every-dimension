/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Upper.Octave
public import ConeMultiplier.Upper.OctaveParts

/-!
# One octave of apertures at `p = 2`
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

/-! ### All scales from the energy of the family -/

/-- A smooth cutoff that is `1` on the annulus of the family, in the angular frequency. -/
private theorem exists_band_cutoff (d N : ℕ) :
    ∃ χ : Space d → ℂ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ ξ, 2 * Real.pi * 2 ^ (-(N : ℤ)) ≤ ‖ξ‖ → ‖ξ‖ ≤ 2 * Real.pi * 2 ^ (N : ℤ) → χ ξ = 1) ∧
      ∀ ξ, χ ξ ≠ 0 →
        (2 : ℝ) ^ (-((N + 4 : ℕ) : ℤ)) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ ((N + 4 : ℕ) : ℤ) := by
  have h2N : 0 < (2 : ℝ) ^ (-(N : ℤ)) := by positivity
  have h2N' : 0 < (2 : ℝ) ^ (N : ℤ) := by positivity
  have hle : (2 : ℝ) ^ (-(N : ℤ)) ≤ (2 : ℝ) ^ (N : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hpi := Real.pi_pos
  obtain ⟨χ, hχ, hc, -, h1, hband⟩ := exists_annular_cutoff (n := d)
    (a := Real.pi * 2 ^ (-(N : ℤ))) (b := 2 * Real.pi * 2 ^ (-(N : ℤ)))
    (c := 2 * Real.pi * 2 ^ (N : ℤ)) (d := 4 * Real.pi * 2 ^ (N : ℤ)) (by positivity)
    (by nlinarith) (by gcongr) (by nlinarith)
  refine ⟨χ, hχ, hc, h1, fun ξ hξ => ?_⟩
  obtain ⟨ha, hb⟩ := hband ξ hξ
  have h3 := Real.pi_gt_three
  have h4 := Real.pi_le_four
  constructor
  · refine le_trans ?_ ha.le
    have : (2 : ℝ) ^ (-((N + 4 : ℕ) : ℤ)) = 2 ^ (-(N : ℤ)) * (1 / 16) := by
      rw [show (-((N + 4 : ℕ) : ℤ)) = -(N : ℤ) + (-4) by push_cast; ring,
        zpow_add₀ two_ne_zero]
      norm_num
    rw [this]
    nlinarith
  · refine hb.le.trans ?_
    have : (2 : ℝ) ^ ((N + 4 : ℕ) : ℤ) = 2 ^ (N : ℤ) * 16 := by
      rw [show ((N + 4 : ℕ) : ℤ) = (N : ℤ) + 4 by push_cast; ring, zpow_add₀ two_ne_zero]
      norm_num
    rw [this]
    nlinarith

/-- The kernels of one scale are Schwartz functions. -/
private theorem dilate_schwartz {d N : ℕ} {m : ℝ → Space d → ℂ} (hm : SymbolFamily N m) (k : ℤ)
    (b : ℝ) : ∃ g : 𝓢(Space d, ℂ), (g : Space d → ℂ) = 𝓕⁻ (dilateSymbol (m b) k) := by
  have hsm : ContDiff ℝ ∞ (dilateSymbol (m b) k) :=
    (slice_smooth hm b).comp (contDiff_const_smul _)
  refine ⟨𝓕⁻ ((dilate_family hm k b).2.toSchwartzMap hsm), ?_⟩
  rw [SchwartzMap.fourierInv_coe]
  rfl

private theorem continuous_familyKernel {d N : ℕ} {m : ℝ → Space d → ℂ} (hm : SymbolFamily N m)
    (A : Finset ℝ) (k : ℤ) : Continuous (familyKernel m A k) := by
  refine continuous_pi fun a => ?_
  obtain ⟨g, hg⟩ := dilate_schwartz hm k a
  change Continuous (𝓕⁻ (dilateSymbol (m a) k))
  rw [← hg]
  exact g.continuous

private theorem bdd_familyKernel {d N : ℕ} {m : ℝ → Space d → ℂ} (hm : SymbolFamily N m)
    (A : Finset ℝ) (k : ℤ) : BddAbove (range fun u => ‖familyKernel m A k u‖) := by
  have h : ∀ a : A, ∃ M : ℝ, ∀ u, ‖𝓕⁻ (dilateSymbol (m a) k) u‖ ≤ M := fun a => by
    obtain ⟨g, hg⟩ := dilate_schwartz hm k a
    obtain ⟨M, hM⟩ := g.decay 0 0
    refine ⟨M, fun u => ?_⟩
    rw [← hg]
    simpa using hM.2 u
  choose M hM using h
  refine ⟨∑ a, |M a|, ?_⟩
  rintro _ ⟨u, rfl⟩
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun a _ => abs_nonneg _)).2 fun a => ?_
  exact ((hM a u).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun a => |M a|) (fun a _ => abs_nonneg _) (Finset.mem_univ a))

/-- The convolution with the kernel of one scale, for a Schwartz function. -/
private theorem convolve_familyKernel {d N : ℕ} {m : ℝ → Space d → ℂ} (hm : SymbolFamily N m)
    (A : Finset ℝ) (k : ℤ) (g : 𝓢(Space d, ℂ)) (x : Space d) :
    convolveKernel (familyKernel m A k) g x = fun a : A => symbolOp (dilateSymbol (m a) k) g x := by
  funext a
  rw [convolve_apply (integrable_convolveKernel_integrand g.integrable
    (continuous_familyKernel hm A k) (bdd_familyKernel hm A k) x) a, symbolOp_eq_convolve hm]
  rfl

/-- The projection to the annulus does not change the pieces. -/
private theorem symbolOp_annularProject {d N : ℕ} {m : ℝ → Space d → ℂ} (hm : SymbolFamily N m)
    {χ : Space d → ℂ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (h1 : ∀ ξ, 2 * Real.pi * 2 ^ (-(N : ℤ)) ≤ ‖ξ‖ → ‖ξ‖ ≤ 2 * Real.pi * 2 ^ (N : ℤ) → χ ξ = 1)
    (k : ℤ) (a : ℝ) (f : 𝓢(Space d, ℂ)) (x : Space d) :
    symbolOp (dilateSymbol (m a) k) (annularProject χ ((2 : ℝ) ^ (-k)) f) x =
      symbolOp (dilateSymbol (m a) k) f x := by
  have hpi := Real.pi_pos
  rw [symbolOp, symbolOp]
  refine congrFun (congrArg _ (funext fun w => ?_)) x
  by_cases hz : dilateSymbol (m a) k w = 0
  · rw [hz, zero_mul, zero_mul]
  · have hw := hm.annulus a _ hz
    have h3 : 𝓕 (annularProject χ ((2 : ℝ) ^ (-k)) f : Space d → ℂ) w =
        χ ((2 : ℝ) ^ (-k) • ((2 * Real.pi) • w)) * 𝓕 (f : Space d → ℂ) w := by
      have := fourier_annularProject hχ hc (by positivity : 0 < (2 : ℝ) ^ (-k)) f w
      rwa [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe] at this
    have h4 : ‖(2 : ℝ) ^ (-k) • ((2 * Real.pi) • w)‖ = 2 * Real.pi * ‖(2 : ℝ) ^ (-k) • w‖ := by
      rw [smul_comm, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [h3, h1 _ (by rw [h4]; exact mul_le_mul_of_nonneg_left hw.1 (by positivity))
      (by rw [h4]; exact mul_le_mul_of_nonneg_left hw.2 (by positivity)), one_mul]

/-- The norm of the kernel sum is the norm of the supremum of the operators. -/
private theorem lpNorm_sup_eq {d N : ℕ} {m : ℝ → Space d → ℂ} (hm : SymbolFamily N m)
    (A : Finset ℝ) (s : Finset ℤ) (F : ℤ → 𝓢(Space d, ℂ)) :
    lpNorm 2 (fun z => ⨆ a ∈ A, ‖∑ k ∈ s, symbolOp (dilateSymbol (m a) k) (F k) z‖ₑ) volume =
      eLpNorm (fun x => ∑ k ∈ s, convolveKernel (familyKernel m A k) (F k) x) 2 volume := by
  have hsum : Continuous fun x => ∑ k ∈ s, convolveKernel (familyKernel m A k) (F k) x :=
    continuous_finsetSum _ fun k _ => continuous_convolveKernel (F k).integrable
      (continuous_familyKernel hm A k) (bdd_familyKernel hm A k)
  have h := eLpNorm_eq_lpNorm two_pos hsum.aestronglyMeasurable
  rw [ENNReal.ofReal_ofNat] at h
  rw [h]
  congr 1
  funext z
  have h1 : (∑ k ∈ s, convolveKernel (familyKernel m A k) (F k) z) =
      fun a : A => (fun a : ℝ => ∑ k ∈ s, symbolOp (dilateSymbol (m a) k) (F k) z) a := by
    funext a
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [convolve_familyKernel hm A k (F k) z]
  rw [h1]
  exact (enorm_pi fun a : ℝ => ∑ k ∈ s, symbolOp (dilateSymbol (m a) k) (F k) z).symm

/-- On `L²` the energy of the family bounds the maximal function for any finite set of scales. -/
private theorem scales_two (d N : ℕ) [NeZero d] :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (m : ℝ → Space d → ℂ), SymbolFamily N m → ∀ V₀ V₁ V₂ : ℝ,
      (∀ w, ∫ b in (1 : ℝ)..2, ‖m b w‖ ^ 2 ≤ V₀) →
      (∀ w, ∫ b in (1 : ℝ)..2, ‖deriv (fun b => m b w) b‖ ^ 2 ≤ V₁) →
      (∀ w, ‖m 1 w‖ ^ 2 ≤ V₂) →
      ∀ A : Finset ℝ, (∀ a ∈ A, a ∈ Icc (1 : ℝ) 2) → ∀ (s : Finset ℤ) (f : 𝓢(Space d, ℂ)),
        lpNorm 2 (fun z => ⨆ a ∈ A, ‖∑ k ∈ s, symbolOp (dilateSymbol (m a) k) f z‖ₑ) volume ≤
          ENNReal.ofReal (√((2 * N + 1) * (V₂ + 2 * √(V₀ * V₁))) * D) * eLpNorm f 2 volume := by
  obtain ⟨χ, hχ, hc, h1, hband⟩ := exists_band_cutoff d N
  obtain ⟨D, hD, hLP⟩ := littlewoodPaley_annular_projection_ge_two hχ hc hband (le_refl (2 : ℝ))
  refine ⟨D, hD.le, fun m hm V₀ V₁ V₂ h₀ h₁ h₂ A hA s f => ?_⟩
  set F : ℤ → 𝓢(Space d, ℂ) := fun k => annularProject χ ((2 : ℝ) ^ (-k)) f with hF
  have hsq : (sqSum s fun k => F k) = fun x => vectorNorm (fun i : s =>
      annularProject χ ((2 : ℝ) ^ (-i.val)) f x) := by
    funext x
    rw [sqSum, vectorNorm_eq_sqrt, ← Finset.sum_coe_sort s fun k => ‖F k x‖ ^ 2]
  have hl := lpNorm_sup_eq hm A s F
  simp only [hF, symbolOp_annularProject hm hχ hc h1] at hl
  rw [hl]
  refine (family_two hm h₀ h₁ h₂ hA s (g := fun k => F k) (fun k => (F k).continuous.measurable)
    (fun k => (F k).integrable) fun k => (F k).memLp 2 volume).trans ?_
  rw [hsq, ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_assoc]
  have h := hLP s f
  rw [ENNReal.ofReal_ofNat] at h
  exact mul_le_mul_right h _

/-! ### One shell, uniformly in its width -/

/-- The shells of all widths `1/R` satisfy one bound on `L²`. -/
private theorem shell_two (n : ℕ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : ∀ y, φ y ≠ 0 → 1 / 8 < y ∧ y < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ A : Finset ℝ, (∀ a ∈ A, a ∈ Icc (1 : ℝ) 2) →
      ∀ f : 𝓢(Spacetime n, ℂ),
        lpNorm 2 (fun z => ⨆ a ∈ A,
            ‖symbolOp (fun w => ((φ (R * coneHeight a w) : ℝ) : ℂ)) f z‖ₑ) volume ≤
          ENNReal.ofReal C * eLpNorm f 2 volume := by
  have hφ0 : ∀ y, y ≤ 0 → φ y = 0 := fun y hy => by
    by_contra h
    linarith [(hs y h).1]
  have hφc : HasCompactSupport φ := HasCompactSupport.intro (isCompact_Icc (a := (1 / 8 : ℝ)) (b := 2))
    fun y hy => by_contra fun h => hy ⟨(hs y h).1.le, (hs y h).2.le⟩
  obtain ⟨M, hM⟩ := hφc.exists_bound_of_continuous hφ.continuous
  obtain ⟨C, hC, hen⟩ := coneFamily_energy n hφ hs
  obtain ⟨D, hD, hscale⟩ := scales_two (n + 1) 3
  refine ⟨√((2 * (3 : ℕ) + 1) * (C + 2 * √(C * C))) * D, by positivity, fun R hR A hA f => ?_⟩
  have hR0 : 0 < R := by linarith
  have hφR : ContDiff ℝ ∞ (shellProfile φ R) := hφ.comp (contDiff_const.mul contDiff_id)
  have hfam : SymbolFamily 3 (coneFamily (n := n) (shellProfile φ R)) :=
    symbolFamily_coneFamily hφR fun y hy => hφ0 _ (mul_nonpos_of_nonneg_of_nonpos hR0.le hy)
  have h := hscale _ hfam (C / R) (C * R) C (fun w => (hen R hR w).1) (fun w => (hen R hR w).2.1)
    (fun w => (hen R hR w).2.2) A hA
  rw [show C / R * (C * R) = C * C by field_simp] at h
  exact Octave.all_scales two_pos hφR.continuous.measurable (fun y => hM _)
    (fun a ha w hw => hasSum_dilate_coneFamily _ ha hw) hA f fun s => h s f

/-! ### The sum over the shells -/

/-- The operators of the partial sums converge to the cone multiplier. -/
private theorem tendsto_partial {n : ℕ} {lam : ℝ} (hlam : 0 < lam) {a : ℝ} (ha : a ∈ Icc (1 : ℝ) 2)
    (f : 𝓢(Spacetime n, ℂ)) (z : Spacetime n) :
    Tendsto (fun N : ℕ => symbolOp (fun w => ((interiorProfile lam (coneHeight a w) +
        ∑ j ∈ Finset.range N, ((2 : ℝ) ^ (j + 2)) ^ (-lam) *
          positiveDyadicPower lam ((2 : ℝ) ^ (j + 2) * coneHeight a w) : ℝ) : ℂ)) f z)
      atTop (𝓝 (coneOp lam a f z)) := by
  have hh := Octave.measurable_coneHeight (n := n) a
  have hφ := (contDiff_positiveDyadicPower lam).continuous.measurable
  have hψ := (Octave.contDiff_interiorProfile lam).continuous.measurable
  refine Octave.tendsto_symbolOp (M := 1) (m₀ := fun w => (coneSymbol lam a w : ℂ))
    (fun N => Complex.measurable_ofReal.comp ((hψ.comp hh).add (Finset.measurable_sum _ fun j _ =>
      measurable_const.mul (hφ.comp (measurable_const.mul hh))))) (fun N w => ?_) ?_ f z
  · have h := Octave.abs_partial_sum_le hlam (Octave.coneHeight_le_one a w) N
    rw [← Real.norm_eq_abs, ← Complex.norm_real] at h
    exact h
  · filter_upwards [Octave.ae_temporal_ne_zero n] with w hw
    have h := (hasSum_coneSymbol hlam ha hw).tendsto_sum_nat.const_add
      (interiorProfile lam (coneHeight a w))
    rw [add_sub_cancel] at h
    exact (Complex.continuous_ofReal.tendsto _).comp h

/-- The operator of a partial sum is the sum of the operators. -/
private theorem symbolOp_partial {n : ℕ} (lam a : ℝ) (f : 𝓢(Spacetime n, ℂ)) (N : ℕ)
    (z : Spacetime n) :
    symbolOp (fun w => ((interiorProfile lam (coneHeight a w) +
        ∑ j ∈ Finset.range N, ((2 : ℝ) ^ (j + 2)) ^ (-lam) *
          positiveDyadicPower lam ((2 : ℝ) ^ (j + 2) * coneHeight a w) : ℝ) : ℂ)) f z =
      symbolOp (fun w => ((interiorProfile lam (coneHeight a w) : ℝ) : ℂ)) f z +
        ∑ j ∈ Finset.range N, ((((2 : ℝ) ^ (j + 2)) ^ (-lam) : ℝ) : ℂ) * symbolOp (fun w =>
          ((positiveDyadicPower lam ((2 : ℝ) ^ (j + 2) * coneHeight a w) : ℝ) : ℂ)) f z := by
  have hh := Octave.measurable_coneHeight (n := n) a
  have hφ := contDiff_positiveDyadicPower lam
  have hψ := Octave.contDiff_interiorProfile lam
  obtain ⟨M, hM⟩ := (hasCompactSupport_positiveDyadicPower lam).exists_bound_of_continuous
    hφ.continuous
  have hψc : HasCompactSupport (interiorProfile lam) :=
    HasCompactSupport.intro (isCompact_Icc (a := (1 / 8 : ℝ)) (b := 2)) fun y hy =>
      by_contra fun h => hy ⟨(Octave.interiorProfile_support h).1.le,
        (Octave.interiorProfile_support h).2.le⟩
  obtain ⟨M', hM'⟩ := hψc.exists_bound_of_continuous hψ.continuous
  have hm2 : ∀ j : ℕ, Measurable fun w : Spacetime n => ((((2 : ℝ) ^ (j + 2)) ^ (-lam) : ℝ) : ℂ) *
      ((positiveDyadicPower lam ((2 : ℝ) ^ (j + 2) * coneHeight a w) : ℝ) : ℂ) := fun j =>
    measurable_const.mul (Complex.measurable_ofReal.comp
      (hφ.continuous.measurable.comp (measurable_const.mul hh)))
  have hb2 : ∀ (j : ℕ) (w : Spacetime n), ‖(((((2 : ℝ) ^ (j + 2)) ^ (-lam) : ℝ) : ℂ) *
      ((positiveDyadicPower lam ((2 : ℝ) ^ (j + 2) * coneHeight a w) : ℝ) : ℂ))‖ ≤
        ‖((2 : ℝ) ^ (j + 2)) ^ (-lam)‖ * M := fun j w => by
    rw [norm_mul, Complex.norm_real, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  have h1 := Octave.integrable_symbol (Complex.measurable_ofReal.comp
    (hψ.continuous.measurable.comp hh)) (M := M')
    (fun w => by rw [Function.comp_apply, Complex.norm_real]; exact hM' _) f
  have h2 := Octave.integrable_symbol (Finset.measurable_sum (Finset.range N) fun j _ => hm2 j)
    (M := ∑ j ∈ Finset.range N, ‖((2 : ℝ) ^ (j + 2)) ^ (-lam)‖ * M)
    (fun w => norm_sum_le_of_le _ fun j _ => hb2 j w) f
  simp only [← Octave.symbolOp_const_mul]
  rw [← Octave.symbolOp_sum _ (fun j _ => hm2 j) (fun j _ => ⟨_, hb2 j⟩), symbolOp, symbolOp, symbolOp]
  refine Eq.trans ?_ (fourierInv_add_of_integrable h1 h2 z)
  refine congrFun (congrArg _ (funext fun w => ?_)) z
  rw [Function.comp_apply, Function.comp_apply, ← add_mul]
  push_cast
  rfl

/-- The geometric series of the shells. -/
private theorem summable_shell_weights {lam : ℝ} (hlam : 0 < lam) :
    Summable fun j : ℕ => ((2 : ℝ) ^ (j + 2)) ^ (-lam) := by
  have h : ∀ j : ℕ, ((2 : ℝ) ^ (j + 2)) ^ (-lam) = ((2 : ℝ) ^ (-lam)) ^ j * ((2 : ℝ) ^ (-lam)) ^ 2 :=
    fun j => by
      rw [← pow_add, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_mul zero_le_two, mul_comm]
  simp only [h]
  exact (summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))).mul_right _

/-- One octave at `p = 2`: here every order `λ > 0` is allowed. -/
theorem octave_bound_two {n : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Finset ℝ, (∀ a ∈ A, a ∈ Icc (1 : ℝ) 2) → ∀ f : 𝓢(Spacetime n, ℂ),
      lpNorm 2 (fun z => ⨆ a ∈ A, ‖coneOp lam a f z‖ₑ) volume ≤
        ENNReal.ofReal C * eLpNorm f 2 volume := by
  obtain ⟨C₅, hC₅, h5⟩ := shell_two n (Octave.contDiff_interiorProfile lam)
    fun y hy => Octave.interiorProfile_support hy
  obtain ⟨C₄, hC₄, h4⟩ := shell_two n (contDiff_positiveDyadicPower lam) fun y hy => by
    have := positiveDyadicPower_support hy
    constructor <;> linarith
  have hsum := summable_shell_weights hlam
  have hnn : ∀ j : ℕ, 0 ≤ ((2 : ℝ) ^ (j + 2)) ^ (-lam) := fun j => by positivity
  have hS0 : 0 ≤ ∑' j : ℕ, ((2 : ℝ) ^ (j + 2)) ^ (-lam) := tsum_nonneg hnn
  refine ⟨C₅ + C₄ * ∑' j : ℕ, ((2 : ℝ) ^ (j + 2)) ^ (-lam), by positivity, fun A hA f => ?_⟩
  refine Octave.lpNorm_sup_le_of_tendsto two_pos (l := atTop) A
    (F := fun (N : ℕ) a z => symbolOp (fun w => ((interiorProfile lam (coneHeight a w) +
      ∑ j ∈ Finset.range N, ((2 : ℝ) ^ (j + 2)) ^ (-lam) *
        positiveDyadicPower lam ((2 : ℝ) ^ (j + 2) * coneHeight a w) : ℝ) : ℂ)) f z)
    (fun N a => (continuous_symbolOp _ _).measurable)
    (fun a ha z => tendsto_partial hlam (hA a ha) f z) (fun N => ?_)
  simp only [symbolOp_partial]
  refine (Octave.lpNorm_sup_sum_le one_le_two A (fun a => (continuous_symbolOp _ _).measurable)
    (fun j a => measurable_const.mul (continuous_symbolOp _ _).measurable) N).trans ?_
  have h5' := h5 1 le_rfl A hA f
  simp only [one_mul] at h5'
  have hj : ∀ j : ℕ, lpNorm 2 (fun z => ⨆ a ∈ A, ‖((((2 : ℝ) ^ (j + 2)) ^ (-lam) : ℝ) : ℂ) *
      symbolOp (fun w => ((positiveDyadicPower lam ((2 : ℝ) ^ (j + 2) * coneHeight a w) : ℝ) : ℂ))
        f z‖ₑ) volume ≤ ENNReal.ofReal (C₄ * ((2 : ℝ) ^ (j + 2)) ^ (-lam)) *
          eLpNorm f 2 volume := fun j => by
    rw [Octave.lpNorm_sup_const_mul two_pos]
    refine (mul_le_mul_right (h4 _ (one_le_pow₀ one_le_two) A hA f) _).trans (le_of_eq ?_)
    rw [← mul_assoc, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hnn j),
      ← ENNReal.ofReal_mul (hnn j), mul_comm C₄]
  calc _ ≤ ENNReal.ofReal C₅ * eLpNorm f 2 volume +
        ∑ j ∈ Finset.range N, ENNReal.ofReal (C₄ * ((2 : ℝ) ^ (j + 2)) ^ (-lam)) *
          eLpNorm f 2 volume := add_le_add h5' (Finset.sum_le_sum fun j _ => hj j)
    _ = ENNReal.ofReal (C₅ + C₄ * ∑ j ∈ Finset.range N, ((2 : ℝ) ^ (j + 2)) ^ (-lam)) *
          eLpNorm f 2 volume := by
        rw [← Finset.sum_mul, ← add_mul, ← ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg hC₄ (hnn j),
          ← Finset.mul_sum, ← ENNReal.ofReal_add hC₅ (mul_nonneg hC₄ (Finset.sum_nonneg fun j _ => hnn j))]
    _ ≤ _ := by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have := hsum.sum_le_tsum (Finset.range N) fun j _ => hnn j
        gcongr

end ConeMultiplier
