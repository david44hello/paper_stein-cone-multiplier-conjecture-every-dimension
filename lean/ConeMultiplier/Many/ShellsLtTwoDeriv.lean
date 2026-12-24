/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Many.ShellsLtTwoRect

/-!
# The derivative in the aperture of the operators of one shell
-/

@[expose] public section

namespace ConeMultiplier.ShellsLt

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

/-! ### The derivative of the profile -/

/-- The derivative of a profile with support in `(1/2, 2)` has its support there. -/
theorem deriv_support {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : ∀ y, φ y ≠ 0 → 1 / 2 < y ∧ y < 2) :
    ∀ y, deriv φ y ≠ 0 → 1 / 2 < y ∧ y < 2 := by
  intro y hy
  have hd : HasDerivAt φ (deriv φ y) y := (hφ.differentiable (by simp) y).hasDerivAt
  have hz : ∀ y, y ≤ 1 / 2 ∨ 2 ≤ y → φ y = 0 := fun y h => by
    by_contra h0
    have := hs y h0
    rcases h with h | h <;> linarith
  constructor
  · by_contra h
    refine hy ((uniqueDiffWithinAt_Iic y).eq_deriv _ hd.hasDerivWithinAt ?_)
    exact (hasDerivWithinAt_const y (Iic y) (0 : ℝ)).congr
      (fun x hx => hz x (.inl (le_trans hx (not_lt.1 h)))) (hz y (.inl (not_lt.1 h)))
  · by_contra h
    refine hy ((uniqueDiffWithinAt_Ici y).eq_deriv _ hd.hasDerivWithinAt ?_)
    exact (hasDerivWithinAt_const y (Ici y) (0 : ℝ)).congr
      (fun x hx => hz x (.inr (le_trans (not_lt.1 h) hx))) (hz y (.inr (not_lt.1 h)))

theorem contDiff_deriv {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (deriv φ) :=
  (contDiff_infty_iff_deriv.1 hφ).2

theorem profile_bound {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : ∀ y, φ y ≠ 0 → 1 / 2 < y ∧ y < 2) :
    ∃ M : ℝ, ∀ y, |φ y| ≤ M := by
  have hc : HasCompactSupport φ := HasCompactSupport.intro (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 2))
    fun y hy => by_contra fun h => hy ⟨(hs y h).1.le, (hs y h).2.le⟩
  exact hc.exists_bound_of_continuous hφ.continuous

/-! ### The symbol of a rectangle for all apertures -/

/-- The symbol of a rectangle without the cutoff in the aperture. -/
noncomputable def cutSym {n : ℕ} (Φ : ℝ → ℝ) (j k : ℤ) (b : ℝ) (w : Spacetime n) : ℂ :=
  ((timeCut |temporal (rectPoint j k w)| * Φ (coneHeight b (rectPoint j k w)) : ℝ) : ℂ)

theorem rectSymbol_eq_cutSym {n : ℕ} (Φ : ℝ → ℝ) (j k : ℤ) {a : ℝ} (ha : a ∈ Icc (1 : ℝ) 2) :
    rectSymbol (coneFamily (n := n) Φ a) j k = cutSym Φ j k a := by
  funext w
  rw [rectSymbol, coneFamily, WaveRep.apertureCut_eq_one ha, one_mul, Octave.timeCut_add_neg, cutSym]

theorem norm_cutSym_le {n : ℕ} {Φ : ℝ → ℝ} {M : ℝ} (hM : ∀ y, |Φ y| ≤ M) (j k : ℤ) (b : ℝ)
    (w : Spacetime n) : ‖cutSym Φ j k b w‖ ≤ M := by
  rw [cutSym, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (abs_timeCut_le _) (hM _) (abs_nonneg _) zero_le_one).trans_eq (one_mul M)

theorem measurable_cutSym {n : ℕ} {Φ : ℝ → ℝ} (hΦ : Measurable Φ) (j k : ℤ) :
    Measurable fun q : ℝ × Spacetime n => cutSym Φ j k q.1 q.2 := by
  have htm : Measurable (temporal : Spacetime n → ℝ) := by unfold temporal; fun_prop
  have hsm : Measurable (spatialNorm : Spacetime n → ℝ) := by unfold spatialNorm; fun_prop
  have hr : Measurable fun q : ℝ × Spacetime n => rectPoint j k q.2 :=
    (contDiff_rectPoint j k).continuous.measurable.comp measurable_snd
  have h1 : Measurable timeCut := (contDiff_positiveDyadicPower 0).continuous.measurable
  have h2 : Measurable fun q : ℝ × Spacetime n => coneHeight q.1 (rectPoint j k q.2) := by
    unfold coneHeight
    exact measurable_const.sub (((hsm.comp hr).pow_const 2).div
      ((measurable_fst.mul (htm.comp hr)).pow_const 2))
  exact Complex.measurable_ofReal.comp ((h1.comp (htm.comp hr).abs).mul (hΦ.comp h2))

theorem measurable_cutSym_slice {n : ℕ} {Φ : ℝ → ℝ} (hΦ : Measurable Φ) (j k : ℤ) (b : ℝ) :
    Measurable fun w : Spacetime n => cutSym Φ j k b w := by
  have htm : Measurable (temporal : Spacetime n → ℝ) := by unfold temporal; fun_prop
  have hr : Measurable (rectPoint (n := n) j k) := (contDiff_rectPoint j k).continuous.measurable
  have h1 : Measurable timeCut := (contDiff_positiveDyadicPower 0).continuous.measurable
  have h2 : Measurable fun w : Spacetime n => coneHeight b (rectPoint j k w) :=
    (Octave.measurable_coneHeight b).comp hr
  unfold cutSym
  exact Complex.measurable_ofReal.comp ((h1.comp (htm.comp hr).abs).mul (hΦ.comp h2))

/-- The operators depend measurably on the aperture and the point. -/
theorem measurable_family {n : ℕ} {Φ : ℝ → ℝ} (hΦ : Measurable Φ) (j k : ℤ)
    (f : 𝓢(Spacetime n, ℂ)) :
    Measurable fun q : ℝ × Spacetime n => symbolOp (cutSym Φ j k q.1) f q.2 := by
  simp only [symbolOp, WaveRep.fourierInv_eq_phase]
  have hf : Measurable (𝓕 (f : Spacetime n → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 f).continuous.measurable
  have h1 : Measurable fun r : (ℝ × Spacetime n) × Spacetime n =>
      WaveRep.phase (inner ℝ r.2 r.1.2) := (WaveRep.continuous_phase.comp (by fun_prop)).measurable
  have h2 : Measurable fun r : (ℝ × Spacetime n) × Spacetime n =>
      WaveRep.phase (inner ℝ r.2 r.1.2) * (cutSym Φ j k r.1.1 r.2 * 𝓕 (f : Spacetime n → ℂ) r.2) :=
    h1.mul (((measurable_cutSym hΦ j k).comp
      (measurable_fst.fst.prodMk measurable_snd)).mul (hf.comp measurable_snd))
  exact (h2.stronglyMeasurable.integral_prod_right').measurable

/-! ### The derivative of the symbol -/

theorem hasDerivAt_coneHeight {n : ℕ} (w : Spacetime n) {b : ℝ} (hb : b ≠ 0) :
    HasDerivAt (fun b => coneHeight b w) (2 / b * (1 - coneHeight b w)) b := by
  have h1 : (fun b => coneHeight b w) = fun b =>
      1 - spatialNorm w ^ 2 / temporal w ^ 2 * (b ^ 2)⁻¹ := by
    funext c
    rw [coneHeight, mul_pow, div_mul_eq_div_div_swap, div_eq_mul_inv (_ / _)]
  have h2 := (((hasDerivAt_pow 2 b).inv (pow_ne_zero 2 hb)).const_mul
    (spatialNorm w ^ 2 / temporal w ^ 2)).const_sub 1
  rw [congrFun h1 b, h1]
  refine h2.congr_deriv ?_
  generalize spatialNorm w ^ 2 / temporal w ^ 2 = q
  field_simp
  push_cast
  ring

/-- The derivative in the aperture of the symbol of a shell. -/
theorem hasDerivAt_cutSym {n : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (R : ℝ) (j k : ℤ)
    (w : Spacetime n) {b : ℝ} (hb : b ≠ 0) :
    HasDerivAt (fun b => cutSym (shellProfile φ R) j k b w)
      (((2 / b : ℝ) : ℂ) * ((R : ℂ) * cutSym (shellProfile (deriv φ) R) j k b w -
        cutSym (shellProfile (fun y => y * deriv φ y) R) j k b w)) b := by
  have h1 := hasDerivAt_coneHeight (rectPoint j k w) hb
  have h2 : HasDerivAt φ (deriv φ (R * coneHeight b (rectPoint j k w)))
      (R * coneHeight b (rectPoint j k w)) := (hφ.differentiable (by simp) _).hasDerivAt
  have h3 := ((h2.comp b (h1.const_mul R)).const_mul
    (timeCut |temporal (rectPoint j k w)|)).ofReal_comp
  refine h3.congr_deriv ?_
  simp only [cutSym, shellProfile]
  push_cast
  ring

/-! ### The derivative of the operator -/

theorem symbolOp_linear {d : ℕ} {m₁ m₂ : Space d → ℂ} (h₁ : Measurable m₁) (h₂ : Measurable m₂)
    {M₁ M₂ : ℝ} (b₁ : ∀ w, ‖m₁ w‖ ≤ M₁) (b₂ : ∀ w, ‖m₂ w‖ ≤ M₂) (c r : ℂ) (f : 𝓢(Space d, ℂ))
    (z : Space d) : symbolOp (fun w => c * (r * m₁ w - m₂ w)) f z =
      c * (r * symbolOp m₁ f z - symbolOp m₂ f z) := by
  have h3 : (fun w => r * m₁ w - m₂ w) = fun w => r * m₁ w + (-1) * m₂ w := funext fun w => by ring
  have h4 : symbolOp (fun w => r * m₁ w + (-1) * m₂ w) f z =
      symbolOp (fun w => r * m₁ w) f z + symbolOp (fun w => (-1) * m₂ w) f z := by
    have i₁ := Octave.integrable_symbol (h₁.const_mul r) (M := ‖r‖ * M₁) (fun w => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (b₁ w) (norm_nonneg _)) f
    have i₂ := Octave.integrable_symbol (h₂.const_mul (-1)) (M := M₂) (fun w => by
      rw [norm_mul, norm_neg, norm_one, one_mul]; exact b₂ w) f
    rw [symbolOp, symbolOp, symbolOp, ← fourierInv_add_of_integrable i₁ i₂]
    refine congrFun (congrArg _ (funext fun w => ?_)) z
    rw [add_mul]
  rw [Octave.symbolOp_const_mul c (fun w => r * m₁ w - m₂ w), h3, h4, Octave.symbolOp_const_mul,
    Octave.symbolOp_const_mul]
  ring

/-- The derivative in the aperture of the operator of a shell. -/
theorem hasDerivAt_symbolOp {n : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : ∀ y, φ y ≠ 0 → 1 / 2 < y ∧ y < 2) (R : ℝ) (j k : ℤ) (f : 𝓢(Spacetime n, ℂ))
    (z : Spacetime n) {b : ℝ} (hb : 0 < b) :
    HasDerivAt (fun b => symbolOp (cutSym (shellProfile φ R) j k b) f z)
      (((2 / b : ℝ) : ℂ) * ((R : ℂ) * symbolOp (cutSym (shellProfile (deriv φ) R) j k b) f z -
        symbolOp (cutSym (shellProfile (fun y => y * deriv φ y) R) j k b) f z)) b := by
  have hφ₁ := contDiff_deriv hφ
  have hs₁ := deriv_support hφ hs
  have hφ₂ : ContDiff ℝ ∞ fun y => y * deriv φ y := contDiff_id.mul hφ₁
  have hs₂ : ∀ y, y * deriv φ y ≠ 0 → 1 / 2 < y ∧ y < 2 := fun y hy => hs₁ y (right_ne_zero_of_mul hy)
  obtain ⟨M₀, hM₀⟩ := profile_bound hφ hs
  obtain ⟨M₁, hM₁⟩ := profile_bound hφ₁ hs₁
  obtain ⟨M₂, hM₂⟩ := profile_bound hφ₂ hs₂
  have hmR : Measurable fun y : ℝ => R * y := measurable_const.mul measurable_id
  have m₀ : Measurable (shellProfile φ R) := hφ.continuous.measurable.comp hmR
  have m₁ : Measurable (shellProfile (deriv φ) R) := hφ₁.continuous.measurable.comp hmR
  have m₂ : Measurable (shellProfile (fun y => y * deriv φ y) R) := hφ₂.continuous.measurable.comp hmR
  have b₁ := fun b => norm_cutSym_le (n := n) (Φ := shellProfile (deriv φ) R) (fun y => hM₁ (R * y)) j k b
  have b₂ := fun b => norm_cutSym_le (n := n) (Φ := shellProfile (fun y => y * deriv φ y) R)
    (fun y => hM₂ (R * y)) j k b
  rw [← symbolOp_linear (measurable_cutSym_slice m₁ j k b) (measurable_cutSym_slice m₂ j k b)
    (b₁ b) (b₂ b)]
  have hf := Octave.integrable_fourier f
  have hph : Continuous fun w : Spacetime n => WaveRep.phase (inner ℝ w z) :=
    WaveRep.continuous_phase.comp (by fun_prop)
  have hmF : ∀ b, AEStronglyMeasurable (fun w : Spacetime n => WaveRep.phase (inner ℝ w z) *
      (cutSym (shellProfile φ R) j k b w * 𝓕 (f : Spacetime n → ℂ) w)) volume := fun b =>
    hph.aestronglyMeasurable.mul ((measurable_cutSym_slice m₀ j k b).aestronglyMeasurable.mul
      hf.aestronglyMeasurable)
  simp only [symbolOp, WaveRep.fourierInv_eq_phase]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun b w => WaveRep.phase (inner ℝ w z) *
      (cutSym (shellProfile φ R) j k b w * 𝓕 (f : Spacetime n → ℂ) w))
    (F' := fun b w => WaveRep.phase (inner ℝ w z) *
      (((2 / b : ℝ) : ℂ) * ((R : ℂ) * cutSym (shellProfile (deriv φ) R) j k b w -
        cutSym (shellProfile (fun y => y * deriv φ y) R) j k b w) * 𝓕 (f : Spacetime n → ℂ) w))
    (bound := fun w => 4 / b * (|R| * M₁ + M₂) * ‖𝓕 (f : Spacetime n → ℂ) w‖)
    (Ioi_mem_nhds (by linarith : b / 2 < b)) (Eventually.of_forall hmF) ?_ ?_ ?_
    (hf.norm.const_mul _) ?_).2
  · refine ((hf.norm.const_mul M₀).mono' (hmF b) (Eventually.of_forall fun w => ?_))
    rw [norm_mul, WaveRep.norm_phase, one_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_cutSym_le (fun y => hM₀ (R * y)) j k b w) (norm_nonneg _)
  · exact hph.aestronglyMeasurable.mul ((((measurable_cutSym_slice m₁ j k b).const_mul _).sub
      (measurable_cutSym_slice m₂ j k b)).const_mul _ |>.aestronglyMeasurable.mul
        hf.aestronglyMeasurable)
  · refine Eventually.of_forall fun w c hc => ?_
    have hc0 : 0 < c := by linarith [mem_Ioi.1 hc]
    rw [norm_mul, WaveRep.norm_phase, one_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
      (norm_nonneg _)
    · rw [div_le_div_iff₀ hc0 hb]
      linarith [mem_Ioi.1 hc]
    · refine (norm_sub_le _ _).trans (add_le_add ?_ (b₂ c w))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (b₁ c w) (abs_nonneg _)
  · refine Eventually.of_forall fun w c hc => ?_
    have hc0 : 0 < c := by linarith [mem_Ioi.1 hc]
    exact ((hasDerivAt_cutSym hφ R j k w hc0.ne').mul_const _).const_mul _

/-! ### Finitely many scales -/

/-- The operator of finitely many rectangles with the same ratio. -/
noncomputable def rectOp {n : ℕ} (φ : ℝ → ℝ) (R : ℝ) (s : Finset ℤ) (f : 𝓢(Spacetime n, ℂ)) (j : ℤ)
    (b : ℝ) (z : Spacetime n) : ℂ :=
  ∑ k ∈ s, symbolOp (cutSym (shellProfile φ R) j k b) f z

/-- The derivative of `rectOp` in the aperture. -/
noncomputable def rectDeriv {n : ℕ} (φ : ℝ → ℝ) (R : ℝ) (s : Finset ℤ) (f : 𝓢(Spacetime n, ℂ)) (j : ℤ)
    (b : ℝ) (z : Spacetime n) : ℂ :=
  ((2 / b : ℝ) : ℂ) * ((R : ℂ) * rectOp (deriv φ) R s f j b z -
    rectOp (fun y => y * deriv φ y) R s f j b z)

theorem hasDerivAt_rectOp {n : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : ∀ y, φ y ≠ 0 → 1 / 2 < y ∧ y < 2) (R : ℝ) (s : Finset ℤ) (f : 𝓢(Spacetime n, ℂ)) (j : ℤ)
    (z : Spacetime n) {b : ℝ} (hb : 0 < b) :
    HasDerivAt (fun b => rectOp φ R s f j b z) (rectDeriv φ R s f j b z) b := by
  refine (HasDerivAt.fun_sum fun k _ => hasDerivAt_symbolOp hφ hs R j k f z hb).congr_deriv ?_
  simp only [rectDeriv, rectOp, Finset.mul_sum, ← Finset.sum_sub_distrib]

theorem continuousOn_rectDeriv {n : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : ∀ y, φ y ≠ 0 → 1 / 2 < y ∧ y < 2) (R : ℝ) (s : Finset ℤ) (f : 𝓢(Spacetime n, ℂ)) (j : ℤ)
    (z : Spacetime n) : ContinuousOn (fun b => rectDeriv φ R s f j b z) (Ioi 0) := by
  have hφ₁ := contDiff_deriv hφ
  have hs₁ := deriv_support hφ hs
  intro b hb
  have hb0 : b ≠ 0 := (mem_Ioi.1 hb).ne'
  have h1 := (hasDerivAt_rectOp hφ₁ hs₁ R s f j z hb).continuousAt
  have h2 := (hasDerivAt_rectOp (contDiff_id.mul hφ₁)
    (fun y hy => hs₁ y (right_ne_zero_of_mul hy)) R s f j z hb).continuousAt
  have h3 : ContinuousAt (fun b : ℝ => ((2 / b : ℝ) : ℂ)) b :=
    Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.div continuousAt_id hb0)
  exact (h3.mul ((continuousAt_const.mul h1).sub h2)).continuousWithinAt

theorem measurable_rectOp {n : ℕ} {φ : ℝ → ℝ} (hφ : Measurable φ) (R : ℝ) (s : Finset ℤ)
    (f : 𝓢(Spacetime n, ℂ)) (j : ℤ) :
    Measurable fun q : ℝ × Spacetime n => rectOp φ R s f j q.1 q.2 :=
  Finset.measurable_fun_sum s fun k _ =>
    measurable_family (hφ.comp (measurable_const.mul measurable_id)) j k f

theorem measurable_rectDeriv {n : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (R : ℝ) (s : Finset ℤ)
    (f : 𝓢(Spacetime n, ℂ)) (j : ℤ) :
    Measurable fun q : ℝ × Spacetime n => rectDeriv φ R s f j q.1 q.2 := by
  have hφ₁ := (contDiff_deriv hφ).continuous.measurable
  have h1 := measurable_rectOp (n := n) hφ₁ R s f j
  have h2 := measurable_rectOp (n := n) (measurable_id.mul hφ₁) R s f j
  exact (Complex.measurable_ofReal.comp (measurable_const.div measurable_fst)).mul
    ((measurable_const.mul h1).sub h2)

/-! ### From a grid to all apertures -/

/-- The fundamental theorem of calculus and Hölder's inequality on a short interval. -/
theorem enorm_le_of_hasDerivAt {p : ℝ} (hp : 1 < p) {G G' : ℝ → ℂ}
    (hd : ∀ b, 0 < b → HasDerivAt G (G' b) b) (hc : ContinuousOn G' (Ioi 0)) {x y δ : ℝ} (hx : 1 ≤ x)
    (hxy : x ≤ y) (hy : y ≤ 2) (hδ : y - x ≤ δ) :
    ‖G y‖ₑ ≤ ‖G x‖ₑ + ENNReal.ofReal δ ^ (1 - 1 / p) *
      (∫⁻ b in Ioc (1 : ℝ) 2, ‖G' b‖ₑ ^ p) ^ (1 / p) := by
  have hsub : Icc x y ⊆ Ioi 0 := fun b hb => lt_of_lt_of_le (by linarith) hb.1
  have hcc : ContinuousOn G' (Icc x y) := hc.mono hsub
  have h1 : ∫ b in x..y, G' b = G y - G x := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun b hb => hd b ?_) ?_
    · rw [uIcc_of_le hxy] at hb
      exact hsub hb
    · exact ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hxy])
  have hq : p.HolderConjugate (Real.conjExponent p) := Real.HolderConjugate.conjExponent hp
  have hm : AEMeasurable (fun b => ‖G' b‖ₑ) (volume.restrict (Ioc x y)) :=
    ((hcc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).enorm
  have h2 : ∫⁻ b in Ioc x y, ‖G' b‖ₑ ≤ (∫⁻ b in Ioc x y, ‖G' b‖ₑ ^ p) ^ (1 / p) *
      ENNReal.ofReal (y - x) ^ (1 - 1 / p) := by
    have h3 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioc x y)) hq hm
      (aemeasurable_const (b := (1 : ℝ≥0∞)))
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul,
      Measure.restrict_apply_univ, Real.volume_Ioc] at h3
    have h4 : 1 / Real.conjExponent p = 1 - 1 / p := by
      have := hq.inv_add_inv_eq_one
      rw [one_div, one_div]
      linarith
    rwa [h4] at h3
  have h5 : ‖G y - G x‖ₑ ≤ ENNReal.ofReal δ ^ (1 - 1 / p) *
      (∫⁻ b in Ioc (1 : ℝ) 2, ‖G' b‖ₑ ^ p) ^ (1 / p) := by
    rw [← h1, intervalIntegral.integral_of_le hxy, mul_comm]
    refine (enorm_integral_le_lintegral_enorm _).trans (h2.trans ?_)
    have h6 : 0 ≤ 1 - 1 / p := by
      rw [sub_nonneg, div_le_one (by linarith)]
      exact hp.le
    gcongr
  calc ‖G y‖ₑ = ‖G x + (G y - G x)‖ₑ := by rw [add_sub_cancel]
    _ ≤ ‖G x‖ₑ + ‖G y - G x‖ₑ := enorm_add_le _ _
    _ ≤ _ := by gcongr

end ConeMultiplier.ShellsLt
