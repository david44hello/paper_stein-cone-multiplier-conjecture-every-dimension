/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Upper.FamilyTwo
public import ConeMultiplier.Upper.FamilySharp
public import ConeMultiplier.Upper.ConeEnergy
public import ConeMultiplier.Upper.ShellLp
public import ConeMultiplier.Upper.OctaveScales

/-!
# The maximal cone multiplier over one octave of apertures, `p > 2`
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open OAI.Analysis.Fourier.LocalSmoothing
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

/-- The symbol of the cone multiplier is the sum of the interior part and of the shells. -/
theorem hasSum_coneSymbol {n : ℕ} {lam : ℝ} (hlam : 0 < lam) {a : ℝ} (ha : a ∈ Icc (1 : ℝ) 2)
    {w : Spacetime n} (hw : temporal w ≠ 0) :
    HasSum (fun j : ℕ => ((2 : ℝ) ^ (j + 2)) ^ (-lam) *
        positiveDyadicPower lam ((2 : ℝ) ^ (j + 2) * coneHeight a w))
      (coneSymbol lam a w - interiorProfile lam (coneHeight a w)) := by
  have h := hasSum_dyadicPower hlam (coneHeight a w) 2
  simp only [add_comm 2] at h
  rw [Octave.coneSymbol_eq hlam (by linarith [ha.1]) hw,
    Octave.interiorProfile_eq hlam (Octave.coneHeight_le_one a w), mul_sub, mul_one, sub_sub_cancel]
  exact h

/-- The partition of unity in `|τ|`: the symbol of one part is the sum of its dyadic pieces. -/
theorem hasSum_dilate_coneFamily {n : ℕ} (Φ : ℝ → ℝ) {a : ℝ} (ha : a ∈ Icc (1 : ℝ) 2)
    {w : Spacetime n} (hw : temporal w ≠ 0) :
    HasSum (fun k : ℤ => dilateSymbol (coneFamily Φ a) k w) ((Φ (coneHeight a w) : ℝ) : ℂ) := by
  simp only [Octave.dilate_coneFamily_eq Φ ha]
  have h := (Octave.hasSum_timeCut (abs_pos.2 hw)).mul_right (Φ (coneHeight a w))
  rw [one_mul] at h
  exact Complex.hasSum_ofReal.2 h

/-! ### The shells and the interior, all scales -/

private theorem lamMax_eq {n : ℕ} {p : ℝ} (hp : 2 < p) : lamMax n p = smoothingOrder n p := by
  rw [lamMax, ite_eq_left hp.le, smoothingOrder]

private theorem exists_bound {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : ∀ y, φ y ≠ 0 → 1 / 8 < y ∧ y < 2) : HasCompactSupport φ ∧ ∃ M, ∀ y, |φ y| ≤ M := by
  have hc : HasCompactSupport φ := HasCompactSupport.intro (isCompact_Icc (a := (1 / 8 : ℝ)) (b := 2))
    fun y hy => by_contra fun h => hy ⟨(hs y h).1.le, (hs y h).2.le⟩
  exact ⟨hc, hc.exists_bound_of_continuous hφ.continuous⟩

/-- All shells, with all scales. -/
private theorem shell_all (hls : EuclideanLocalSmoothing) {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 2 < p)
    (lam : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (A : Finset ℝ), (∀ a ∈ A, a ∈ Icc (1 : ℝ) 2) →
      ∀ f : 𝓢(Spacetime n, ℂ),
        lpNorm p (fun z => ⨆ a ∈ A, ‖symbolOp (fun w =>
            ((positiveDyadicPower lam ((2 : ℝ) ^ (j + 2) * coneHeight a w) : ℝ) : ℂ)) f z‖ₑ) volume ≤
          ENNReal.ofReal (C * ((2 : ℝ) ^ (j + 2)) ^ (smoothingOrder n p + ε + ε)) *
            eLpNorm f (ENNReal.ofReal p) volume := by
  have hφ := contDiff_positiveDyadicPower lam
  have hs : ∀ y, positiveDyadicPower lam y ≠ 0 → 1 / 8 < y ∧ y < 2 := fun y hy => by
    have := positiveDyadicPower_support hy
    constructor <;> linarith
  obtain ⟨-, M, hM⟩ := exists_bound hφ hs
  obtain ⟨C₃, hC₃, h3⟩ := shell_lp hls hn hp.le hε hφ fun y hy => positiveDyadicPower_support hy
  have hσ : 0 ≤ smoothingOrder n p := le_max_left _ _
  obtain ⟨C₄, hC₄, h4⟩ := Octave.finite_scales n hp hφ hs hC₃ (by linarith : 0 ≤ smoothingOrder n p + ε) hε
  refine ⟨C₄, hC₄, fun j A hA f => ?_⟩
  have hR : (4 : ℝ) ≤ 2 ^ (j + 2) := by
    rw [pow_add]
    have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
    linarith
  have hm : Measurable (shellProfile (positiveDyadicPower lam) (2 ^ (j + 2))) :=
    hφ.continuous.measurable.comp (measurable_const.mul measurable_id)
  exact Octave.all_scales (by linarith) hm (fun y => hM _)
    (fun a ha w hw => hasSum_dilate_coneFamily _ ha hw) hA f
    fun t => h4 (j + 2) A hA (h3 _ hR A hA) t f

/-- The interior, with all scales. -/
private theorem interior_all (n : ℕ) {p : ℝ} (hp : 2 < p) (lam : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Finset ℝ, (∀ a ∈ A, a ∈ Icc (1 : ℝ) 2) → ∀ f : 𝓢(Spacetime n, ℂ),
      lpNorm p (fun z => ⨆ a ∈ A, ‖symbolOp (fun w =>
          ((interiorProfile lam (coneHeight a w) : ℝ) : ℂ)) f z‖ₑ) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  have hφ := Octave.contDiff_interiorProfile lam
  have hs : ∀ y, interiorProfile lam y ≠ 0 → 1 / 8 < y ∧ y < 2 := fun y hy =>
    Octave.interiorProfile_support hy
  obtain ⟨hc, M, hM⟩ := exists_bound hφ hs
  obtain ⟨C₃, hC₃, h3⟩ := interior_lp n (by linarith : 1 ≤ p) hφ hc fun y hy =>
    by_contra fun h => by linarith [(hs y h).1]
  obtain ⟨C₄, hC₄, h4⟩ := Octave.finite_scales n hp hφ hs hC₃ le_rfl one_pos
  have h1 : shellProfile (interiorProfile lam) 1 = interiorProfile lam :=
    funext fun y => by rw [shellProfile, one_mul]
  refine ⟨C₄, hC₄, fun A hA f => ?_⟩
  have h5 := h4 0 A hA
  simp only [h1, pow_zero, Real.one_rpow, mul_one] at h5
  exact Octave.all_scales (by linarith) hφ.continuous.measurable hM
    (fun a ha w hw => hasSum_dilate_coneFamily _ ha hw) hA f (h5 (h3 A hA) · f)

/-! ### The sum over the shells -/

/-- The partial sums of the operators converge to the cone multiplier. -/
private theorem tendsto_coneOp {n : ℕ} {lam : ℝ} (hlam : 0 < lam) {a : ℝ} (ha : a ∈ Icc (1 : ℝ) 2)
    (f : 𝓢(Spacetime n, ℂ)) (z : Spacetime n) :
    Tendsto (fun N : ℕ => symbolOp (fun w => ((interiorProfile lam (coneHeight a w) : ℝ) : ℂ)) f z +
        ∑ j ∈ Finset.range N, ((((2 : ℝ) ^ (j + 2)) ^ (-lam) : ℝ) : ℂ) * symbolOp (fun w =>
          ((positiveDyadicPower lam ((2 : ℝ) ^ (j + 2) * coneHeight a w) : ℝ) : ℂ)) f z)
      atTop (𝓝 (coneOp lam a f z)) := by
  have hh := Octave.measurable_coneHeight (n := n) a
  have hφ := contDiff_positiveDyadicPower lam
  obtain ⟨M, hM⟩ := (hasCompactSupport_positiveDyadicPower lam).exists_bound_of_continuous hφ.continuous
  obtain ⟨-, M', hM'⟩ := exists_bound (Octave.contDiff_interiorProfile lam)
    fun y hy => Octave.interiorProfile_support hy
  have hm1 : Measurable fun w : Spacetime n => ((interiorProfile lam (coneHeight a w) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp
      ((Octave.contDiff_interiorProfile lam).continuous.measurable.comp hh)
  have hm2 : ∀ j : ℕ, Measurable fun w : Spacetime n => ((((2 : ℝ) ^ (j + 2)) ^ (-lam) : ℝ) : ℂ) *
      ((positiveDyadicPower lam ((2 : ℝ) ^ (j + 2) * coneHeight a w) : ℝ) : ℂ) := fun j =>
    measurable_const.mul (Complex.measurable_ofReal.comp
      (hφ.continuous.measurable.comp (measurable_const.mul hh)))
  have hb1 : ∀ w : Spacetime n, ‖((interiorProfile lam (coneHeight a w) : ℝ) : ℂ)‖ ≤ M' := fun w => by
    rw [Complex.norm_real]; exact hM' _
  have hb2 : ∀ (j : ℕ) (w : Spacetime n), ‖(((((2 : ℝ) ^ (j + 2)) ^ (-lam) : ℝ) : ℂ) *
      ((positiveDyadicPower lam ((2 : ℝ) ^ (j + 2) * coneHeight a w) : ℝ) : ℂ))‖ ≤
        ‖((2 : ℝ) ^ (j + 2)) ^ (-lam)‖ * M := fun j w => by
    rw [norm_mul, Complex.norm_real, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  set S : ℕ → Spacetime n → ℂ := fun N w => ((interiorProfile lam (coneHeight a w) : ℝ) : ℂ) +
    ∑ j ∈ Finset.range N, ((((2 : ℝ) ^ (j + 2)) ^ (-lam) : ℝ) : ℂ) *
      ((positiveDyadicPower lam ((2 : ℝ) ^ (j + 2) * coneHeight a w) : ℝ) : ℂ) with hS
  have hSr : ∀ N w, S N w = ((interiorProfile lam (coneHeight a w) + ∑ j ∈ Finset.range N,
      ((2 : ℝ) ^ (j + 2)) ^ (-lam) *
        positiveDyadicPower lam ((2 : ℝ) ^ (j + 2) * coneHeight a w) : ℝ) : ℂ) := fun N w => by
    rw [hS]; push_cast; rfl
  have hSop : ∀ N, symbolOp (S N) f z =
      symbolOp (fun w => ((interiorProfile lam (coneHeight a w) : ℝ) : ℂ)) f z +
        ∑ j ∈ Finset.range N, ((((2 : ℝ) ^ (j + 2)) ^ (-lam) : ℝ) : ℂ) * symbolOp (fun w =>
          ((positiveDyadicPower lam ((2 : ℝ) ^ (j + 2) * coneHeight a w) : ℝ) : ℂ)) f z := fun N => by
    simp only [← Octave.symbolOp_const_mul]
    rw [← Octave.symbolOp_sum _ (fun j _ => hm2 j) (fun j _ => ⟨_, hb2 j⟩), symbolOp, symbolOp, symbolOp,
      ← fourierInv_add_of_integrable (Octave.integrable_symbol hm1 hb1 f)
        (Octave.integrable_symbol (Finset.measurable_sum _ fun j _ => hm2 j)
          (M := ∑ j ∈ Finset.range N, ‖((2 : ℝ) ^ (j + 2)) ^ (-lam)‖ * M)
          (fun w => norm_sum_le_of_le _ fun j _ => hb2 j w) f)]
    refine congrFun (congrArg _ (funext fun w => ?_)) z
    rw [← add_mul]
  simp only [← hSop]
  have hlim : ∀ᵐ w : Spacetime n, Tendsto (fun N => S N w) atTop (𝓝 ((coneSymbol lam a w : ℝ) : ℂ)) := by
    filter_upwards [Octave.ae_temporal_ne_zero n] with w hw
    simp only [hSr]
    have h := (hasSum_coneSymbol hlam ha hw).tendsto_sum_nat.const_add
      (interiorProfile lam (coneHeight a w))
    rw [add_sub_cancel] at h
    exact (Complex.continuous_ofReal.tendsto _).comp h
  have hbound : ∀ N w, ‖S N w‖ ≤ 1 := fun N w => by
    rw [hSr, Complex.norm_real]
    exact Octave.abs_partial_sum_le hlam (Octave.coneHeight_le_one a w) N
  exact Octave.tendsto_symbolOp (fun N => hm1.add (Finset.measurable_sum _ fun j _ => hm2 j)) hbound
    hlim f z

/-- The geometric series of the shells. -/
private theorem summable_shells {δ : ℝ} (hδ : 0 < δ) :
    Summable fun j : ℕ => ((2 : ℝ) ^ (j + 2)) ^ (-δ) := by
  have h : ∀ j : ℕ, ((2 : ℝ) ^ (j + 2)) ^ (-δ) = ((2 : ℝ) ^ (-δ)) ^ j * ((2 : ℝ) ^ (-δ)) ^ 2 := fun j => by
    rw [← pow_add, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_mul zero_le_two, mul_comm]
  simp only [h]
  exact (summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))).mul_right _

/-- **One octave**: for `p > 2` and `λ` above the threshold the maximal function over any finite
set of apertures in `[1, 2]` is bounded on `L^p`, uniformly in the set. -/
theorem octave_bound (hls : EuclideanLocalSmoothing) {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 2 < p)
    {lam : ℝ} (hlam : lamMax n p < lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Finset ℝ, (∀ a ∈ A, a ∈ Icc (1 : ℝ) 2) → ∀ f : 𝓢(Spacetime n, ℂ),
      lpNorm p (fun z => ⨆ a ∈ A, ‖coneOp lam a f z‖ₑ) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  rw [lamMax_eq hp] at hlam
  set σ := smoothingOrder n p with hσ
  have hσ0 : 0 ≤ σ := le_max_left _ _
  have hlam0 : 0 < lam := by linarith
  have hp0 : 0 < p := by linarith
  set ε := (lam - σ) / 4 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨C₄, hC₄, h4⟩ := shell_all hls hn hp lam hε0
  obtain ⟨C₅, hC₅, h5⟩ := interior_all n hp lam
  have hsum := summable_shells (by linarith : 0 < 2 * ε)
  have hnn : ∀ j : ℕ, 0 ≤ ((2 : ℝ) ^ (j + 2)) ^ (-(2 * ε)) := fun j => by positivity
  have hS0 : 0 ≤ ∑' j : ℕ, ((2 : ℝ) ^ (j + 2)) ^ (-(2 * ε)) := tsum_nonneg hnn
  refine ⟨C₅ + C₄ * ∑' j : ℕ, ((2 : ℝ) ^ (j + 2)) ^ (-(2 * ε)), by positivity, fun A hA f => ?_⟩
  refine Octave.lpNorm_sup_le_of_tendsto hp0 (l := atTop) A
    (F := fun (N : ℕ) a z => symbolOp (fun w => ((interiorProfile lam (coneHeight a w) : ℝ) : ℂ)) f z +
        ∑ j ∈ Finset.range N, ((((2 : ℝ) ^ (j + 2)) ^ (-lam) : ℝ) : ℂ) * symbolOp (fun w =>
          ((positiveDyadicPower lam ((2 : ℝ) ^ (j + 2) * coneHeight a w) : ℝ) : ℂ)) f z)
    (fun N a => (continuous_symbolOp _ _).measurable.add (Finset.measurable_sum _ fun j _ =>
      measurable_const.mul (continuous_symbolOp _ _).measurable))
    (fun a ha z => tendsto_coneOp hlam0 (hA a ha) f z) (fun N => ?_)
  refine (Octave.lpNorm_sup_sum_le (by linarith) A (fun a => (continuous_symbolOp _ _).measurable)
    (fun j a => measurable_const.mul (continuous_symbolOp _ _).measurable) N).trans ?_
  have hj : ∀ j : ℕ, lpNorm p (fun z => ⨆ a ∈ A, ‖((((2 : ℝ) ^ (j + 2)) ^ (-lam) : ℝ) : ℂ) *
      symbolOp (fun w => ((positiveDyadicPower lam ((2 : ℝ) ^ (j + 2) * coneHeight a w) : ℝ) : ℂ))
        f z‖ₑ) volume ≤ ENNReal.ofReal (C₄ * ((2 : ℝ) ^ (j + 2)) ^ (-(2 * ε))) *
          eLpNorm f (ENNReal.ofReal p) volume := fun j => by
    have hR : (0 : ℝ) < 2 ^ (j + 2) := by positivity
    rw [Octave.lpNorm_sup_const_mul hp0]
    refine (mul_le_mul_right (h4 j A hA f) _).trans (le_of_eq ?_)
    rw [← mul_assoc, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ← ENNReal.ofReal_mul (by positivity), mul_left_comm, ← Real.rpow_add hR]
    congr 4
    rw [hε]; ring
  calc _ ≤ ENNReal.ofReal C₅ * eLpNorm f (ENNReal.ofReal p) volume +
        ∑ j ∈ Finset.range N, ENNReal.ofReal (C₄ * ((2 : ℝ) ^ (j + 2)) ^ (-(2 * ε))) *
          eLpNorm f (ENNReal.ofReal p) volume :=
        add_le_add (h5 A hA f) (Finset.sum_le_sum fun j _ => hj j)
    _ = ENNReal.ofReal (C₅ + C₄ * ∑ j ∈ Finset.range N, ((2 : ℝ) ^ (j + 2)) ^ (-(2 * ε))) *
          eLpNorm f (ENNReal.ofReal p) volume := by
        rw [← Finset.sum_mul, ← add_mul, ← ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg hC₄ (hnn j),
          ← Finset.mul_sum, ← ENNReal.ofReal_add hC₅ (mul_nonneg hC₄ (Finset.sum_nonneg fun j _ => hnn j))]
    _ ≤ _ := by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have := hsum.sum_le_tsum (Finset.range N) fun j _ => hnn j
        gcongr

end ConeMultiplier
