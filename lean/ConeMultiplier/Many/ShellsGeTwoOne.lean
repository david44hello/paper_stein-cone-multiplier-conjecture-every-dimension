/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Many.Interior
public import ConeMultiplier.Upper.Octave
public import ConeMultiplier.Upper.OctaveParts
public import ConeMultiplier.Upper.Theorem11Scale

/-!
# The sum of all shells in one octave of apertures

The sum of the shells has the profile `y_+^λ ζ(4y)`. Its maximal function over one octave is
bounded, with the same constant for every octave, by the dilation `(x, t) ↦ (x, 2^j t)`.
-/

@[expose] public section

namespace ConeMultiplier.ManyShells

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff RealInnerProductSpace

/-! ### The profile of the sum of the shells -/

/-- The profile `y_+^λ ζ(4y)` of the sum of all shells. -/
noncomputable def shellSum (lam y : ℝ) : ℝ := (max y 0) ^ lam * radialPartitionCutoff (2 ^ 2 * y)

theorem measurable_shellSum (lam : ℝ) : Measurable (shellSum lam) := by
  unfold shellSum
  exact ((measurable_id.max measurable_const).pow_const lam).mul
    (radialPartitionCutoff.continuous.measurable.comp (measurable_const.mul measurable_id))

theorem abs_shellSum_le {lam : ℝ} (hlam : 0 < lam) {y : ℝ} (hy : y ≤ 1) : |shellSum lam y| ≤ 1 := by
  have h1 : 0 ≤ (max y 0) ^ lam := Real.rpow_nonneg (le_max_right _ _) _
  have h2 : (max y 0) ^ lam ≤ 1 := Real.rpow_le_one (le_max_right _ _) (max_le hy zero_le_one) hlam.le
  have h3 : 0 ≤ radialPartitionCutoff (2 ^ 2 * y) := radialPartitionCutoff.nonneg
  have h4 : radialPartitionCutoff (2 ^ 2 * y) ≤ 1 := radialPartitionCutoff.le_one
  rw [shellSum, abs_of_nonneg (mul_nonneg h1 h3)]
  exact (mul_le_mul h2 h4 h3 zero_le_one).trans_eq (one_mul 1)

theorem shellSum_support {lam : ℝ} (hlam : 0 < lam) {y : ℝ} (h : shellSum lam y ≠ 0) :
    0 < y ∧ y < 1 / 2 := by
  have hy : 0 < y := by
    by_contra h0
    exact h (by rw [shellSum, max_eq_right (not_lt.1 h0), Real.zero_rpow hlam.ne', zero_mul])
  refine ⟨hy, ?_⟩
  by_contra h0
  refine h ?_
  rw [shellSum, Octave.cutoff_eq_zero (by rw [abs_of_pos (by positivity)]; linarith), mul_zero]

/-! ### Homogeneous symbols -/

theorem measurable_heightSymbol {n : ℕ} {Φ : ℝ → ℝ} (hΦ : Measurable Φ) (b : ℝ) :
    Measurable (heightSymbol (n := n) Φ b) :=
  Complex.measurable_ofReal.comp (hΦ.comp (Octave.measurable_coneHeight b))

theorem norm_shell_le {n : ℕ} {lam : ℝ} (hlam : 0 < lam) (b : ℝ) (w : Spacetime n) :
    ‖heightSymbol (shellSum lam) b w‖ ≤ 1 := by
  rw [heightSymbol, Complex.norm_real]
  exact abs_shellSum_le hlam (Octave.coneHeight_le_one b w)

theorem exists_interior_bound (lam : ℝ) :
    HasCompactSupport (interiorProfile lam) ∧ ∃ M, ∀ y, ‖interiorProfile lam y‖ ≤ M := by
  have hc : HasCompactSupport (interiorProfile lam) :=
    HasCompactSupport.intro (isCompact_Icc (a := (1 / 8 : ℝ)) (b := 2)) fun y hy =>
      by_contra fun h => hy ⟨(Octave.interiorProfile_support h).1.le,
        (Octave.interiorProfile_support h).2.le⟩
  exact ⟨hc, hc.exists_bound_of_continuous (Octave.contDiff_interiorProfile lam).continuous⟩

/-- The cone multiplier without its interior part is the sum of the shells. -/
theorem coneOp_sub_interior {n : ℕ} {lam : ℝ} (hlam : 0 < lam) {b : ℝ} (hb : 0 < b)
    (f : 𝓢(Spacetime n, ℂ)) (z : Spacetime n) :
    coneOp lam b f z - symbolOp (heightSymbol (interiorProfile lam) b) f z =
      symbolOp (heightSymbol (shellSum lam) b) f z := by
  obtain ⟨-, M, hM⟩ := exists_interior_bound lam
  have h1 := Octave.integrable_symbol (measurable_heightSymbol (n := n)
    (Octave.contDiff_interiorProfile lam).continuous.measurable b) (M := M)
    (fun w => by rw [heightSymbol, Complex.norm_real]; exact hM _) f
  have h2 := Octave.integrable_symbol (measurable_heightSymbol (n := n) (measurable_shellSum lam) b)
    (norm_shell_le hlam b) f
  rw [sub_eq_iff_eq_add, add_comm, symbolOp, symbolOp, ← fourierInv_add_of_integrable h1 h2 z, coneOp,
    Real.fourierInv_eq, Real.fourierInv_eq]
  refine integral_congr_ae ?_
  filter_upwards [Octave.ae_temporal_ne_zero n] with w hw
  have h3 : (coneSymbol lam b w : ℂ) =
      heightSymbol (interiorProfile lam) b w + heightSymbol (shellSum lam) b w := by
    rw [heightSymbol, heightSymbol, ← Complex.ofReal_add, Octave.coneSymbol_eq hlam hb hw,
      Octave.interiorProfile_eq hlam (Octave.coneHeight_le_one b w), shellSum]
    congr 1
    ring
  rw [h3, SchwartzMap.fourier_coe, add_mul]

/-! ### The dilation in time -/

theorem heightSymbol_timeDil {n : ℕ} (Φ : ℝ → ℝ) (b : ℝ) {c : ℝ} (hc : c ≠ 0) (w : Spacetime n) :
    heightSymbol Φ b (timeDil n c hc w) = heightSymbol Φ (b * c) w := by
  rw [heightSymbol, heightSymbol, coneHeight, coneHeight, spatialNorm_timeDil, temporal_timeDil,
    mul_assoc]

theorem symbolOp_timeDil {n : ℕ} (Φ : ℝ → ℝ) (b : ℝ) {c : ℝ} (hc : c ≠ 0) (f : 𝓢(Spacetime n, ℂ))
    (z : Spacetime n) :
    symbolOp (heightSymbol Φ (b * c)) f (timeDil n c hc z) =
      symbolOp (heightSymbol Φ b) (dilateTime c hc f) z := by
  obtain ⟨κ, h0, ht, hκ⟩ := exists_map_volume_eq (timeDil n c hc)
  have hr : κ.toReal ≠ 0 := (ENNReal.toReal_pos h0 ht).ne'
  have hF : ∀ w, 𝓕 (dilateTime c hc f : Spacetime n → ℂ) (timeDil n c hc w) =
      κ.toReal • 𝓕 (f : Spacetime n → ℂ) w := fun w =>
    fourier_comp_equiv _ (inner_timeDil hc) hκ f w
  refine smul_right_injective ℂ hr ?_
  change κ.toReal • symbolOp (heightSymbol Φ (b * c)) f (timeDil n c hc z) =
    κ.toReal • symbolOp (heightSymbol Φ b) (dilateTime c hc f) z
  have h1 := integral_comp_equiv _ hκ fun v => Real.fourierChar ⟪v, z⟫ •
    (heightSymbol Φ b v * 𝓕 (dilateTime c hc f : Spacetime n → ℂ) v)
  rw [symbolOp, symbolOp, Real.fourierInv_eq, Real.fourierInv_eq, ← h1, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [hF, heightSymbol_timeDil, inner_timeDil, Circle.smul_def, smul_eq_mul,
    Complex.real_smul]
  ring

theorem lpNorm_comp_equiv {n : ℕ} (D : Spacetime n ≃L[ℝ] Spacetime n) {κ : ℝ≥0∞}
    (hκ : Measure.map D (volume : Measure (Spacetime n)) = κ • volume) {g : Spacetime n → ℝ≥0∞}
    (hg : Measurable g) {p : ℝ} (hp : 0 < p) :
    lpNorm p (fun x => g (D x)) volume = κ ^ (1 / p) * lpNorm p g volume := by
  have h := lintegral_map (μ := (volume : Measure (Spacetime n))) (hg.pow_const p)
    D.continuous.measurable
  rw [hκ, lintegral_smul_measure, smul_eq_mul] at h
  rw [lpNorm, ← h, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), lpNorm]

/-- A bound for the octave `[1, 2]` gives the same bound for the octave `[c, 2c]`. -/
theorem octave_dilate {n : ℕ} {Φ : ℝ → ℝ} {p : ℝ} (hp : 0 < p) {K : ℝ≥0∞} {A : Finset ℝ}
    (h : ∀ f : 𝓢(Spacetime n, ℂ), lpNorm p (fun z => ⨆ a ∈ A, ‖symbolOp (heightSymbol Φ a) f z‖ₑ)
      volume ≤ K * eLpNorm f (ENNReal.ofReal p) volume) {c : ℝ} (hc : c ≠ 0)
    (f : 𝓢(Spacetime n, ℂ)) :
    lpNorm p (fun z => ⨆ a ∈ A, ‖symbolOp (heightSymbol Φ (c * a)) f z‖ₑ) volume ≤
      K * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨κ, h0, ht, hκ⟩ := exists_map_volume_eq (timeDil n c hc)
  have hm : Measurable fun z => ⨆ a ∈ A, ‖symbolOp (heightSymbol Φ (c * a)) f z‖ₑ :=
    measurable_finsetSup A fun a => (continuous_symbolOp _ _).measurable.enorm
  have h1 := lpNorm_comp_equiv (timeDil n c hc) hκ hm hp
  simp only [mul_comm c, symbolOp_timeDil] at h1
  have h2 := h (dilateTime c hc f)
  have h3 : eLpNorm (dilateTime c hc f) (ENNReal.ofReal p) volume =
      κ ^ (1 / p) * eLpNorm f (ENNReal.ofReal p) volume := by
    have h4 := eLpNorm_comp_equiv (timeDil n c hc) h0 hκ f.continuous (ENNReal.ofReal p)
    rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le, ← one_div] at h4
    exact h4
  have hκ0 : κ ^ (1 / p) ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, h0, ht]
  have hκt : κ ^ (1 / p) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ht
  rw [h1, h3, mul_left_comm] at h2
  simp only [mul_comm c]
  exact (ENNReal.mul_le_mul_iff_right hκ0 hκt).1 h2

/-! ### One octave -/

/-- The maximal function of the sum of the shells over any octave of apertures, with one constant
for all octaves. -/
theorem shells_one_octave {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 < p) {lam : ℝ} (hlam : 0 < lam)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Finset ℝ, (∀ a ∈ A, a ∈ Icc (1 : ℝ) 2) → ∀ f : 𝓢(Spacetime n, ℂ),
      lpNorm p (fun z => ⨆ a ∈ A, ‖coneOp lam a f z‖ₑ) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℤ) (A : Finset ℝ), (∀ a ∈ A, a ∈ Icc (1 : ℝ) 2) →
      ∀ f : 𝓢(Spacetime n, ℂ),
      lpNorm p (fun z => ⨆ a ∈ A, ‖symbolOp (heightSymbol (shellSum lam) ((2 : ℝ) ^ j * a)) f z‖ₑ)
        volume ≤ ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C₁, hC₁, h1⟩ := h
  obtain ⟨C₂, hC₂, h2⟩ := interior_max hn hp (Octave.contDiff_interiorProfile lam)
    (exists_interior_bound lam).1 fun y hy => by rw [interiorProfile, ite_eq_right (not_lt.2 hy)]
  have hr : 0 ≤ rootLog 1 := Real.sqrt_nonneg _
  refine ⟨C₁ + C₂ * rootLog 1, by positivity, fun j A hA f => ?_⟩
  refine octave_dilate (by linarith) (fun f => ?_) (by positivity) f
  have h3 := h2 {0} A hA f
  simp only [Finset.mem_singleton, iSup_iSup_eq_left, zpow_zero, one_mul, Finset.card_singleton] at h3
  have hm1 : Measurable fun z => ⨆ a ∈ A, ‖coneOp lam a f z‖ₑ :=
    measurable_finsetSup A fun a => (continuous_fourierInv_any _).measurable.enorm
  have hm2 : Measurable fun z => ⨆ a ∈ A, ‖symbolOp (heightSymbol (interiorProfile lam) a) f z‖ₑ :=
    measurable_finsetSup A fun a => (continuous_symbolOp _ _).measurable.enorm
  calc _ ≤ lpNorm p (fun z => (⨆ a ∈ A, ‖coneOp lam a f z‖ₑ) +
        ⨆ a ∈ A, ‖symbolOp (heightSymbol (interiorProfile lam) a) f z‖ₑ) volume := by
        refine lpNorm_mono (by linarith) fun z => iSup₂_le fun a ha => ?_
        rw [← coneOp_sub_interior hlam (by linarith [(hA a ha).1])]
        refine enorm_sub_le.trans (add_le_add ?_ ?_)
        · exact le_iSup₂ (f := fun a (_ : a ∈ A) => ‖coneOp lam a f z‖ₑ) a ha
        · exact le_iSup₂ (f := fun a (_ : a ∈ A) =>
            ‖symbolOp (heightSymbol (interiorProfile lam) a) f z‖ₑ) a ha
    _ ≤ _ := lpNorm_add_le hp.le hm1.aemeasurable hm2.aemeasurable
    _ ≤ _ := add_le_add (h1 A hA f) h3
    _ = _ := by rw [← add_mul, ← ENNReal.ofReal_add hC₁ (by positivity)]

end ConeMultiplier.ManyShells
