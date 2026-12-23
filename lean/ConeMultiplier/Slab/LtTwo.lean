/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Many.Finite

/-!
# Inputs with temporal frequencies in a slab, `1 < p < 2`: all octaves of apertures at once
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.LocalSmoothing OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave
open OAI.Analysis.Fourier.BochnerRiesz
open ManyShells (exists_interior_bound measurable_heightSymbol coneOp_sub_interior)
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

variable {n : ℕ}

/-! ### The time scales of the slab -/

/-- Only finitely many time scales meet the slab. -/
private theorem exists_scales {c₁ : ℝ} (c₂ : ℝ) (hc₁ : 0 < c₁) : ∃ S : Finset ℤ, ∀ t ∈ Icc c₁ c₂,
    ∀ k : ℤ, 1 / 2 ≤ (2 : ℝ) ^ (-k) * t → (2 : ℝ) ^ (-k) * t ≤ 2 → k ∈ S := by
  obtain ⟨m, hm, -⟩ := exists_mem_Ico_zpow (half_pos hc₁) (one_lt_two (α := ℝ))
  obtain ⟨M, -, hM⟩ := exists_mem_Ico_zpow (by positivity : (0 : ℝ) < 2 * |c₂| + 1)
    (one_lt_two (α := ℝ))
  refine ⟨Finset.Icc m (M + 1), fun t ht k h1 h2 => ?_⟩
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  rw [zpow_neg, le_inv_mul_iff₀ hk] at h1
  rw [zpow_neg, inv_mul_le_iff₀ hk] at h2
  refine Finset.mem_Icc.2 ⟨(zpow_le_zpow_iff_right₀ (one_lt_two (α := ℝ))).1 ?_,
    (zpow_le_zpow_iff_right₀ (one_lt_two (α := ℝ))).1 ?_⟩
  · linarith [ht.1]
  · linarith [ht.2, le_abs_self c₂]

/-- On the slab a homogeneous symbol is a finite sum of symbols of rectangles. -/
private theorem slab_sum {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) {S : Finset ℤ}
    (hS : ∀ t ∈ Icc c₁ c₂, ∀ k : ℤ, 1 / 2 ≤ (2 : ℝ) ^ (-k) * t → (2 : ℝ) ^ (-k) * t ≤ 2 → k ∈ S)
    {Φ : ℝ → ℝ} (hΦ : Measurable Φ) {M : ℝ} (hM : ∀ y, |Φ y| ≤ M) {b : ℝ} (hb : b ∈ Icc (1 : ℝ) 2)
    (j : ℤ) {g : 𝓢(Spacetime n, ℂ)}
    (hg : ∀ w, 𝓕 (g : Spacetime n → ℂ) w ≠ 0 → |temporal w| ∈ Icc c₁ c₂) (z : Spacetime n) :
    symbolOp (heightSymbol Φ ((2 : ℝ) ^ j * b)) g z =
      ∑ k ∈ S, symbolOp (rectSymbol (coneFamily Φ b) j k) g z := by
  rw [← Octave.symbolOp_sum S (fun k _ => Interior.measurable_rectSymbol hΦ hb j k)
    (fun k _ => ⟨M, fun w => by simpa using Interior.norm_sum_rectSymbol_le hM hb j {k} w⟩) g z,
    symbolOp, symbolOp]
  refine congrFun (congrArg _ (funext fun w => ?_)) z
  by_cases hw : 𝓕 (g : Spacetime n → ℂ) w = 0
  · rw [hw, mul_zero, mul_zero]
  · have ht := hg w hw
    have h0 : temporal w ≠ 0 := abs_pos.1 (hc₁.trans_le ht.1)
    congr 1
    refine (Interior.hasSum_rectSymbol Φ hb j h0).unique (hasSum_sum_of_ne_finset_zero fun k hk => ?_)
    by_contra h
    obtain ⟨h1, h2⟩ := Interior.temporal_of_rectSymbol_ne_zero hb h
    exact hk (hS _ ht k h1 h2)

/-! ### The interior -/

/-- The mixed maximal function of one function. -/
private theorem maxSpace_lp (hn : 1 ≤ n) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : 𝓢(Spacetime n, ℂ),
      lpNorm p (maxSpace (maxTime fun y => ‖g y‖ₑ)) volume ≤
        ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) volume := by
  have : NeZero n := ⟨by omega⟩
  have hp0 : 0 < p := by linarith
  obtain ⟨C, h⟩ := vector_maximal_mixed n hp one_lt_two
  refine ⟨(C : ℝ) ^ (1 / p), by positivity, fun g => lpNorm_le_of_rpow hp0 ?_⟩
  have h1 := h Unit {()} (fun _ y => ‖g y‖ₑ) fun _ => g.continuous.measurable.enorm
  have h2 : ∀ x : ℝ≥0∞, (x ^ (2 : ℝ)) ^ (p / 2) = x ^ p := fun x => by
    rw [← ENNReal.rpow_mul]
    congr 1
    ring
  simp only [Finset.sum_singleton, h2] at h1
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
    eLpNorm_ofReal_rpow hp0 g.continuous.aestronglyMeasurable,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le, ← Real.rpow_mul (NNReal.coe_nonneg C),
    one_div_mul_cancel hp0.ne', Real.rpow_one, ENNReal.ofReal_coe_nnreal]
  exact h1

/-- The smooth interior on the slab. -/
private theorem interior_slab (hn : 1 ≤ n) {p : ℝ} (hp : 1 < p) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hc : HasCompactSupport Φ) (hs : ∀ y, y ≤ 0 → Φ y = 0) {c₁ : ℝ} (c₂ : ℝ) (hc₁ : 0 < c₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : Finset ℤ) (A : Finset ℝ), (∀ a ∈ A, a ∈ Icc (1 : ℝ) 2) →
      ∀ g : 𝓢(Spacetime n, ℂ),
      (∀ w, 𝓕 (g : Spacetime n → ℂ) w ≠ 0 → |temporal w| ∈ Icc c₁ c₂) →
      lpNorm p (fun z => ⨆ j ∈ J, ⨆ a ∈ A, ‖symbolOp (heightSymbol Φ ((2 : ℝ) ^ j * a)) g z‖ₑ) volume ≤
        ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  obtain ⟨S, hS⟩ := exists_scales c₂ hc₁
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hΦ.continuous
  obtain ⟨C₁, hC₁, h1⟩ := Interior.rect_pointwise n hΦ hc hs
  obtain ⟨C₂, hC₂, h2⟩ := maxSpace_lp hn hp
  refine ⟨S.card * C₁ * C₂, by positivity, fun J A hA g hg => ?_⟩
  have hpt : ∀ z, (⨆ j ∈ J, ⨆ a ∈ A, ‖symbolOp (heightSymbol Φ ((2 : ℝ) ^ j * a)) g z‖ₑ) ≤
      ENNReal.ofReal (S.card * C₁) * maxSpace (maxTime fun y => ‖g y‖ₑ) z := fun z => by
    refine iSup₂_le fun j _ => iSup₂_le fun a ha => ?_
    rw [slab_sum hc₁ hS hΦ.continuous.measurable hM (hA a ha) j hg]
    refine (enorm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ =>
      h1 a (hA a ha) j k g z).trans_eq ?_)
    rw [nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc]
  refine (lpNorm_mono hp0.le hpt).trans ?_
  rw [Octave.lpNorm_const_mul hp0 ENNReal.ofReal_ne_top,
    ENNReal.ofReal_mul (p := S.card * C₁) (by positivity), mul_assoc]
  exact mul_le_mul_right (h2 g) _

/-! ### One shell -/

/-- One term of the square function. -/
private theorem le_rectSquare (φ : ℝ → ℝ) (R : ℝ) {A : Finset ℝ} {T : Finset (ℤ × ℤ)}
    (g : ℤ × ℤ → Spacetime n → ℂ) {q : ℤ × ℤ} (hq : q ∈ T) {a : ℝ} (ha : a ∈ A) (z : Spacetime n) :
    ‖convolveKernel (rectKernel (shellKernel n φ R a) q.1 q.2) (g q) z‖ₑ ≤ rectSquare φ R A T g z := by
  set y : ℤ × ℤ → ℝ≥0∞ := fun q =>
    ⨆ a ∈ A, ‖convolveKernel (rectKernel (shellKernel n φ R a) q.1 q.2) (g q) z‖ₑ with hy
  have h1 : ‖convolveKernel (rectKernel (shellKernel n φ R a) q.1 q.2) (g q) z‖ₑ ≤ y q :=
    le_iSup₂ (f := fun a (_ : a ∈ A) =>
      ‖convolveKernel (rectKernel (shellKernel n φ R a) q.1 q.2) (g q) z‖ₑ) a ha
  refine h1.trans ?_
  calc y q = (y q ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by rw [← ENNReal.rpow_mul]; norm_num
    _ ≤ _ := ENNReal.rpow_le_rpow (Finset.single_le_sum (f := fun q => y q ^ (2 : ℝ))
        (fun _ _ => zero_le) hq) (by norm_num)

/-- The square function of the pieces of a Schwartz function. -/
private theorem square_lp (hn : 1 ≤ n) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : ∀ y, φ y ≠ 0 → 1 / 2 < y ∧ y < 2) {p ε : ℝ} (hp : 1 < p) (hp2 : p < 2) (hε : 0 < ε)
    {χ₁ : Space n → ℂ} {χ₂ : ℝ → ℂ} (h₁ : IsAnnular 3 χ₁) (h₂ : IsAnnular 3 χ₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 4 ≤ R → ∀ A : Finset ℝ, (∀ a ∈ A, a ∈ Icc (1 : ℝ) 2) →
      ∀ (T : Finset (ℤ × ℤ)) (f : 𝓢(Spacetime n, ℂ)),
      lpNorm p (rectSquare φ R A T fun q =>
        (ShellsLt.piece (ShellsLt.smooth_rectSymbol (ShellsLt.smooth_band h₁ h₂) q.1 q.2)
          (ShellsLt.compact_rectSymbol (ShellsLt.compact_band h₁ h₂) q.1 q.2) f : Spacetime n → ℂ))
          volume ≤
        ENNReal.ofReal (C * R ^ (((n : ℝ) + 1) * (1 / p - 1 / 2) + ε)) *
          eLpNorm f (ENNReal.ofReal p) volume := by
  have : NeZero n := ⟨by omega⟩
  have hp0 : 0 < p := by linarith
  obtain ⟨C₂, hC₂, b₂⟩ := rectSquare_bound hn hφ hs hp hp2 hε
  obtain ⟨C₃, hC₃, b₃⟩ := product_littlewoodPaley (n := n) h₁ h₂ hp
  refine ⟨C₂ * C₃ ^ (1 / p), by positivity, fun R hR A hA T f => lpNorm_le_of_rpow hp0 ?_⟩
  have hR0 : 0 < R := by linarith
  set P := R ^ (((n : ℝ) + 1) * (1 / p - 1 / 2) + ε) with hP
  have hP0 : 0 < P := by positivity
  set G : ℤ × ℤ → 𝓢(Spacetime n, ℂ) := fun q =>
    ShellsLt.piece (ShellsLt.smooth_rectSymbol (ShellsLt.smooth_band h₁ h₂) q.1 q.2)
      (ShellsLt.compact_rectSymbol (ShellsLt.compact_band h₁ h₂) q.1 q.2) f with hG
  have t₂ := b₂ R hR A hA T (fun q => G q) (fun q => (G q).continuous.measurable)
    (fun q => (G q).integrable) fun q => by
      obtain ⟨M, hM⟩ := (G q).decay 0 0
      exact ⟨M, fun z => by simpa using hM.2 z⟩
  have t₃ := b₃ T f
  have e3 : ∀ z, ∑ q ∈ T, ‖G q z‖ₑ ^ (2 : ℝ) = ∑ q ∈ T,
      ‖symbolOp (rectSymbol (bandSymbol χ₁ χ₂) q.1 q.2) f z‖ₑ ^ (2 : ℝ) := fun z => by
    simp only [hG, ShellsLt.piece_apply]
  simp only [e3] at t₂
  have hC : ENNReal.ofReal (C₂ * C₃ ^ (1 / p) * P) ^ p =
      ENNReal.ofReal (C₂ * P) ^ p * ENNReal.ofReal C₃ := by
    rw [show C₂ * C₃ ^ (1 / p) * P = C₂ * P * C₃ ^ (1 / p) by ring,
      ENNReal.ofReal_mul (p := C₂ * P) (by positivity), ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ENNReal.ofReal_rpow_of_nonneg (p := p) (x := C₃ ^ (1 / p)) (by positivity) hp0.le,
      ← Real.rpow_mul hC₃, one_div_mul_cancel hp0.ne', Real.rpow_one]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, hC,
    eLpNorm_ofReal_rpow hp0 f.continuous.aestronglyMeasurable, mul_assoc]
  exact t₂.trans (mul_le_mul_right t₃ _)

/-- One shell on the slab. -/
private theorem shell_slab (hn : 1 ≤ n) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : ∀ y, φ y ≠ 0 → 1 / 2 < y ∧ y < 2) {p ε : ℝ} (hp : 1 < p) (hp2 : p < 2) (hε : 0 < ε)
    {c₁ : ℝ} (c₂ : ℝ) (hc₁ : 0 < c₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 4 ≤ R → ∀ (J : Finset ℤ) (A : Finset ℝ),
      (∀ a ∈ A, a ∈ Icc (1 : ℝ) 2) → ∀ g : 𝓢(Spacetime n, ℂ),
      (∀ w, 𝓕 (g : Spacetime n → ℂ) w ≠ 0 → |temporal w| ∈ Icc c₁ c₂) →
      lpNorm p (fun z => ⨆ j ∈ J, ⨆ a ∈ A,
        ‖symbolOp (heightSymbol (shellProfile φ R) ((2 : ℝ) ^ j * a)) g z‖ₑ) volume ≤
          ENNReal.ofReal (C * R ^ (((n : ℝ) + 1) * (1 / p - 1 / 2) + ε)) *
            eLpNorm g (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  obtain ⟨S, hS⟩ := exists_scales c₂ hc₁
  obtain ⟨M, hM⟩ := ShellsLt.profile_bound hφ hs
  obtain ⟨χ₁, h₁, e₁⟩ := ShellsLt.exists_annular (Space n)
  obtain ⟨χ₂, h₂, e₂⟩ := ShellsLt.exists_annular ℝ
  obtain ⟨C, hC, h⟩ := square_lp hn hφ hs hp hp2 hε h₁ h₂
  refine ⟨S.card * C, by positivity, fun R hR J A hA g hg => ?_⟩
  have hm : Measurable (shellProfile φ R) :=
    hφ.continuous.measurable.comp (measurable_const.mul measurable_id)
  set G : ℤ × ℤ → Spacetime n → ℂ := fun q =>
    (ShellsLt.piece (ShellsLt.smooth_rectSymbol (ShellsLt.smooth_band h₁ h₂) q.1 q.2)
      (ShellsLt.compact_rectSymbol (ShellsLt.compact_band h₁ h₂) q.1 q.2) g : Spacetime n → ℂ) with hG
  have hpt : ∀ z, (⨆ j ∈ J, ⨆ a ∈ A,
      ‖symbolOp (heightSymbol (shellProfile φ R) ((2 : ℝ) ^ j * a)) g z‖ₑ) ≤
        ENNReal.ofReal S.card * rectSquare φ R A (J ×ˢ S) G z := fun z => by
    refine iSup₂_le fun j hj => iSup₂_le fun a ha => ?_
    rw [slab_sum hc₁ hS hm (fun y => hM _) (hA a ha) j hg]
    refine (enorm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
      (rectSquare φ R A (J ×ˢ S) G z) fun k hk => ?_).trans_eq ?_)
    · rw [ShellsLt.shell_piece hφ hs hR (hA a ha) h₁ h₂ e₁ e₂]
      exact le_rectSquare φ R G (q := (j, k)) (Finset.mem_product.2 ⟨hj, hk⟩) ha z
    · rw [nsmul_eq_mul, ENNReal.ofReal_natCast]
  refine (lpNorm_mono hp0.le hpt).trans ?_
  rw [Octave.lpNorm_const_mul hp0 ENNReal.ofReal_ne_top, mul_assoc (S.card : ℝ),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]
  exact mul_le_mul_right (h R hR A hA (J ×ˢ S) g) _

/-! ### All shells -/

private theorem measurable_sup₂ (J : Finset ℤ) (A : Finset ℝ) {u : ℤ → ℝ → Spacetime n → ℂ}
    (hu : ∀ j a, Measurable (u j a)) : Measurable fun z => ⨆ j ∈ J, ⨆ a ∈ A, ‖u j a z‖ₑ :=
  Measurable.biSup (J : Set ℤ) J.countable_toSet fun j _ =>
    Measurable.biSup (A : Set ℝ) A.countable_toSet fun a _ => (hu j a).enorm

private theorem le_sup₂ {J : Finset ℤ} {A : Finset ℝ} (F : ℤ → ℝ → ℝ≥0∞) {j : ℤ} (hj : j ∈ J)
    {a : ℝ} (ha : a ∈ A) : F j a ≤ ⨆ j ∈ J, ⨆ a ∈ A, F j a :=
  (le_iSup₂ (f := fun a (_ : a ∈ A) => F j a) a ha).trans
    (le_iSup₂ (f := fun j (_ : j ∈ J) => ⨆ a ∈ A, F j a) j hj)

/-- The pairs of an octave and an aperture as one index. -/
private theorem sup_pairs (J : Finset ℤ) (A : Finset ℝ) (G : ℤ → ℝ → ℝ≥0∞) :
    (⨆ q ∈ J ×ˢ A, G q.1 q.2) = ⨆ j ∈ J, ⨆ a ∈ A, G j a := by
  refine le_antisymm (iSup₂_le fun q hq => ?_) (iSup₂_le fun j hj => iSup₂_le fun a ha => ?_)
  · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hq
    exact le_sup₂ G h1 h2
  · exact le_iSup₂ (f := fun (q : ℤ × ℝ) (_ : q ∈ J ×ˢ A) => G q.1 q.2) (j, a)
      (Finset.mem_product.2 ⟨hj, ha⟩)

/-- The maximal function is bounded by the ones of the shells and of the interior. -/
private theorem split_interior {p : ℝ} (hp : 1 ≤ p) (J : Finset ℤ) (A : Finset ℝ)
    {u v : ℤ → ℝ → Spacetime n → ℂ} (hu : ∀ j a, Measurable (u j a)) (hv : ∀ j a, Measurable (v j a)) :
    lpNorm p (fun z => ⨆ j ∈ J, ⨆ a ∈ A, ‖u j a z‖ₑ) volume ≤
      lpNorm p (fun z => ⨆ j ∈ J, ⨆ a ∈ A, ‖u j a z - v j a z‖ₑ) volume +
        lpNorm p (fun z => ⨆ j ∈ J, ⨆ a ∈ A, ‖v j a z‖ₑ) volume := by
  refine (lpNorm_mono (by linarith) fun z => ?_).trans (lpNorm_add_le hp
    (measurable_sup₂ J A fun j a => (hu j a).sub (hv j a)).aemeasurable
    (measurable_sup₂ J A hv).aemeasurable)
  refine iSup₂_le fun j hj => iSup₂_le fun a ha => ?_
  calc ‖u j a z‖ₑ = ‖u j a z - v j a z + v j a z‖ₑ := by rw [sub_add_cancel]
    _ ≤ ‖u j a z - v j a z‖ₑ + ‖v j a z‖ₑ := enorm_add_le _ _
    _ ≤ _ := add_le_add (le_sup₂ (fun j a => ‖u j a z - v j a z‖ₑ) hj ha)
        (le_sup₂ (fun j a => ‖v j a z‖ₑ) hj ha)

/-- The geometric series of the shells. -/
private theorem summable_shell_powers {δ : ℝ} (hδ : 0 < δ) :
    Summable fun j : ℕ => ((2 : ℝ) ^ (j + 2)) ^ (-δ) := by
  have h : ∀ j : ℕ, ((2 : ℝ) ^ (j + 2)) ^ (-δ) = ((2 : ℝ) ^ (-δ)) ^ j * ((2 : ℝ) ^ (-δ)) ^ 2 := fun j => by
    rw [← pow_add, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_mul zero_le_two, mul_comm]
  simp only [h]
  exact (summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))).mul_right _

/-- The partial sums of the shells converge to the cone multiplier without its interior part. -/
private theorem tendsto_shells {lam : ℝ} (hlam : 0 < lam) {b : ℝ} (hb : 0 < b)
    (f : 𝓢(Spacetime n, ℂ)) (z : Spacetime n) :
    Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, ((((2 : ℝ) ^ (i + 2)) ^ (-lam) : ℝ) : ℂ) *
        symbolOp (heightSymbol (shellProfile (positiveDyadicPower lam) (2 ^ (i + 2))) b) f z)
      atTop (𝓝 (coneOp lam b f z - symbolOp (heightSymbol (interiorProfile lam) b) f z)) := by
  have hφ := contDiff_positiveDyadicPower lam
  obtain ⟨M, hM⟩ := (hasCompactSupport_positiveDyadicPower lam).exists_bound_of_continuous hφ.continuous
  obtain ⟨-, M', hM'⟩ := exists_interior_bound lam
  have hm : ∀ i : ℕ, Measurable (heightSymbol (n := n)
      (shellProfile (positiveDyadicPower lam) (2 ^ (i + 2))) b) := fun i =>
    measurable_heightSymbol (hφ.continuous.measurable.comp (measurable_const.mul measurable_id)) b
  have hB : ∀ (i : ℕ) (w : Spacetime n),
      ‖heightSymbol (shellProfile (positiveDyadicPower lam) (2 ^ (i + 2))) b w‖ ≤ M := fun i w => by
    rw [heightSymbol, Complex.norm_real]
    exact hM _
  set S : ℕ → Spacetime n → ℂ := fun N w => ∑ i ∈ Finset.range N,
    ((((2 : ℝ) ^ (i + 2)) ^ (-lam) : ℝ) : ℂ) *
      heightSymbol (shellProfile (positiveDyadicPower lam) (2 ^ (i + 2))) b w with hS
  have hSop : ∀ N, symbolOp (S N) f z = ∑ i ∈ Finset.range N,
      ((((2 : ℝ) ^ (i + 2)) ^ (-lam) : ℝ) : ℂ) *
        symbolOp (heightSymbol (shellProfile (positiveDyadicPower lam) (2 ^ (i + 2))) b) f z := fun N =>
    symbolOp_sum _ _ (fun i _ => (hm i).aestronglyMeasurable) (fun i _ => ⟨M, hB i⟩) f z
  have hSr : ∀ N w, S N w = ((∑ i ∈ Finset.range N, ((2 : ℝ) ^ (i + 2)) ^ (-lam) *
      positiveDyadicPower lam ((2 : ℝ) ^ (i + 2) * coneHeight b w) : ℝ) : ℂ) := fun N w => by
    rw [hS]
    push_cast
    rfl
  have hSm : ∀ N, Measurable (S N) := fun N =>
    Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (hm i)
  simp only [← hSop]
  rw [coneOp_sub_interior hlam hb]
  refine tendsto_symbolOp (B := 1 + M') (fun N => (hSm N).aestronglyMeasurable) (fun N w => ?_)
    (Eventually.of_forall fun w => ?_) f z
  · rw [hSr, Complex.norm_real, Real.norm_eq_abs]
    have h1 := Octave.abs_partial_sum_le hlam (Octave.coneHeight_le_one b w) N
    have h2 := hM' (coneHeight b w)
    rw [Real.norm_eq_abs] at h2
    have h3 := abs_sub (interiorProfile lam (coneHeight b w) + ∑ i ∈ Finset.range N,
      ((2 : ℝ) ^ (i + 2)) ^ (-lam) * positiveDyadicPower lam ((2 : ℝ) ^ (i + 2) * coneHeight b w))
      (interiorProfile lam (coneHeight b w))
    rw [add_sub_cancel_left] at h3
    linarith
  · simp only [hSr]
    have h1 := hasSum_dyadicPower hlam (coneHeight b w) 2
    simp only [add_comm 2] at h1
    exact (Complex.continuous_ofReal.tendsto _).comp h1.tendsto_sum_nat

/-- All shells on the slab. -/
private theorem shells_slab (hn : 1 ≤ n) {p : ℝ} (hp : 1 < p) (hp2 : p < 2) {lam : ℝ}
    (hlam : ((n : ℝ) + 1) * (1 / p - 1 / 2) < lam) {c₁ : ℝ} (c₂ : ℝ) (hc₁ : 0 < c₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : Finset ℤ) (A : Finset ℝ), (∀ a ∈ A, a ∈ Icc (1 : ℝ) 2) →
      ∀ g : 𝓢(Spacetime n, ℂ),
      (∀ w, 𝓕 (g : Spacetime n → ℂ) w ≠ 0 → |temporal w| ∈ Icc c₁ c₂) →
      lpNorm p (fun z => ⨆ j ∈ J, ⨆ a ∈ A, ‖coneOp lam ((2 : ℝ) ^ j * a) g z -
        symbolOp (heightSymbol (interiorProfile lam) ((2 : ℝ) ^ j * a)) g z‖ₑ) volume ≤
          ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  set γ := ((n : ℝ) + 1) * (1 / p - 1 / 2) with hγ
  have hγ0 : 0 ≤ γ := by
    have : 1 / 2 ≤ 1 / p := one_div_le_one_div_of_le hp0 hp2.le
    exact mul_nonneg (by positivity) (by linarith)
  have hlam0 : 0 < lam := by linarith
  set ε := (lam - γ) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨C, hC, h⟩ := shell_slab hn (contDiff_positiveDyadicPower lam)
    (fun y hy => positiveDyadicPower_support hy) hp hp2 hε0 c₂ hc₁
  have hsum := summable_shell_powers hε0
  have hnn : ∀ i : ℕ, 0 ≤ ((2 : ℝ) ^ (i + 2)) ^ (-ε) := fun i => by positivity
  refine ⟨C * ∑' i : ℕ, ((2 : ℝ) ^ (i + 2)) ^ (-ε), mul_nonneg hC (tsum_nonneg hnn),
    fun J A hA f hf => ?_⟩
  set F := eLpNorm f (ENNReal.ofReal p) volume with hF
  set U : ℕ → ℤ × ℝ → Spacetime n → ℂ := fun i q => fun z =>
    ((((2 : ℝ) ^ (i + 2)) ^ (-lam) : ℝ) : ℂ) * symbolOp (heightSymbol
      (shellProfile (positiveDyadicPower lam) (2 ^ (i + 2))) ((2 : ℝ) ^ q.1 * q.2)) f z with hU
  have hUm : ∀ i q, Measurable (U i q) := fun i q =>
    measurable_const.mul (continuous_symbolOp _ _).measurable
  have hUi : ∀ i, lpNorm p (fun z => ⨆ q ∈ J ×ˢ A, ‖U i q z‖ₑ) volume ≤
      ENNReal.ofReal (C * ((2 : ℝ) ^ (i + 2)) ^ (-ε)) * F := fun i => by
    have hR : (0 : ℝ) < 2 ^ (i + 2) := by positivity
    have hR4 : (4 : ℝ) ≤ 2 ^ (i + 2) := by
      rw [pow_add]
      have : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ one_le_two
      linarith
    have h1 := h (2 ^ (i + 2)) hR4 J A hA f hf
    have h2 : ∀ z, (⨆ q ∈ J ×ˢ A, ‖U i q z‖ₑ) = ENNReal.ofReal (((2 : ℝ) ^ (i + 2)) ^ (-lam)) *
        ⨆ j ∈ J, ⨆ a ∈ A, ‖symbolOp (heightSymbol
          (shellProfile (positiveDyadicPower lam) (2 ^ (i + 2))) ((2 : ℝ) ^ j * a)) f z‖ₑ := fun z => by
      rw [sup_pairs J A fun j a => ‖U i (j, a) z‖ₑ]
      simp only [hU, enorm_mul, ENNReal.mul_iSup]
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simp_rw [h2]
    rw [Octave.lpNorm_const_mul hp0 ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right h1 _).trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [mul_left_comm, ← Real.rpow_add hR]
    congr 2
    rw [hε]
    ring
  have hlim := lpNorm_iSup_le_of_tendsto (μ := (volume : Measure (Spacetime n))) hp0
    (F := fun N q z => ∑ i ∈ Finset.range N, U i q z)
    (F₀ := fun q z => coneOp lam ((2 : ℝ) ^ q.1 * q.2) f z -
      symbolOp (heightSymbol (interiorProfile lam) ((2 : ℝ) ^ q.1 * q.2)) f z) (J ×ˢ A)
    (fun N q _ => Finset.measurable_fun_sum _ fun i _ => hUm i q)
    (fun q hq z => tendsto_shells hlam0
      (mul_pos (by positivity) (by linarith [(hA q.2 (Finset.mem_product.1 hq).2).1])) f z)
    (K := ENNReal.ofReal (C * ∑' i : ℕ, ((2 : ℝ) ^ (i + 2)) ^ (-ε)) * F) fun N => ?_
  · refine le_trans (le_of_eq ?_) hlim
    congr 1
    funext z
    exact (sup_pairs J A fun j a => ‖coneOp lam ((2 : ℝ) ^ j * a) f z -
      symbolOp (heightSymbol (interiorProfile lam) ((2 : ℝ) ^ j * a)) f z‖ₑ).symm
  · calc lpNorm p (fun z => ⨆ q ∈ J ×ˢ A, ‖∑ i ∈ Finset.range N, U i q z‖ₑ) volume
        ≤ lpNorm p (fun z => ∑ i ∈ Finset.range N, ⨆ q ∈ J ×ˢ A, ‖U i q z‖ₑ) volume := by
          refine lpNorm_mono hp0.le fun z => iSup₂_le fun q hq => (enorm_sum_le _ _).trans ?_
          exact Finset.sum_le_sum fun i _ =>
            le_iSup₂ (f := fun (q : ℤ × ℝ) (_ : q ∈ J ×ˢ A) => ‖U i q z‖ₑ) q hq
      _ ≤ ∑ i ∈ Finset.range N, lpNorm p (fun z => ⨆ q ∈ J ×ˢ A, ‖U i q z‖ₑ) volume :=
          lpNorm_sum_le hp.le _ fun i _ => (Measurable.biSup _ (J ×ˢ A).countable_toSet
            fun q _ => (hUm i q).enorm).aemeasurable
      _ ≤ ∑ i ∈ Finset.range N, ENNReal.ofReal (C * ((2 : ℝ) ^ (i + 2)) ^ (-ε)) * F :=
          Finset.sum_le_sum fun i _ => hUi i
      _ = ENNReal.ofReal (C * ∑ i ∈ Finset.range N, ((2 : ℝ) ^ (i + 2)) ^ (-ε)) * F := by
          rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg hC (hnn i),
            ← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (hsum.sum_le_tsum (Finset.range N) fun i _ => hnn i) hC)) _

theorem slab_finite_lt_two (hn : 1 ≤ n) {p : ℝ} (hp : 1 < p) (hp2 : p < 2) {lam : ℝ}
    (hlam : ((n : ℝ) + 1) * (1 / p - 1 / 2) < lam) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : Finset ℤ) (A : Finset ℝ), (∀ a ∈ A, a ∈ Icc (1 : ℝ) 2) →
      ∀ g : 𝓢(Spacetime n, ℂ), (∀ w, 𝓕 g w ≠ 0 → |temporal w| ∈ Icc c₁ c₂) →
      lpNorm p (fun z => ⨆ j ∈ J, ⨆ a ∈ A, ‖coneOp lam ((2 : ℝ) ^ j * a) g z‖ₑ) volume ≤
        ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) volume := by
  obtain ⟨hc, -⟩ := exists_interior_bound lam
  obtain ⟨C₁, hC₁, h₁⟩ := interior_slab hn hp (Octave.contDiff_interiorProfile lam) hc
    (fun y hy => by_contra fun h => by linarith [(Octave.interiorProfile_support h).1]) c₂ hc₁
  obtain ⟨C₂, hC₂, h₂⟩ := shells_slab hn hp hp2 hlam c₂ hc₁
  refine ⟨C₂ + C₁, by positivity, fun J A hA g hg => ?_⟩
  have hg' : ∀ w, 𝓕 (g : Spacetime n → ℂ) w ≠ 0 → |temporal w| ∈ Icc c₁ c₂ := fun w hw =>
    hg w (by rwa [← SchwartzMap.fourier_coe] at hw)
  refine (split_interior hp.le J A (v := fun j a => symbolOp (heightSymbol (interiorProfile lam)
    ((2 : ℝ) ^ j * a)) g) (fun j a => (continuous_fourierInv_any _).measurable)
    fun j a => (continuous_symbolOp _ _).measurable).trans ?_
  refine (add_le_add (h₂ J A hA g hg') (h₁ J A hA g hg')).trans (le_of_eq ?_)
  rw [← add_mul, ← ENNReal.ofReal_add hC₂ hC₁]

end ConeMultiplier
