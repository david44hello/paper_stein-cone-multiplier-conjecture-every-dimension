/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Many.RectShell
public import ConeMultiplier.Many.TemporalMax
public import ConeMultiplier.Many.ProductLP
public import ConeMultiplier.Many.ShellsLtTwoRect

/-!
# One shell at finitely many apertures: the loss is the logarithm of their number
-/

@[expose] public section

namespace ConeMultiplier.ShellsLt

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

theorem symbolFamily_shell (n : ℕ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : ∀ y, φ y ≠ 0 → 1 / 2 < y ∧ y < 2) {R : ℝ} (hR : 4 ≤ R) :
    SymbolFamily 3 (coneFamily (n := n) (shellProfile φ R)) := by
  refine symbolFamily_coneFamily (hφ.comp (contDiff_const.mul contDiff_id)) fun y hy => ?_
  by_contra h
  have h1 : R * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hy
  linarith [(hs _ h).1]

/-- The operator with the symbol of a shell in a rectangle, applied to `f`, is the convolution of the
kernel with the piece of `f` in the rectangle. -/
theorem shell_piece {n : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : ∀ y, φ y ≠ 0 → 1 / 2 < y ∧ y < 2) {R : ℝ} (hR : 4 ≤ R) {a : ℝ} (ha : a ∈ Icc (1 : ℝ) 2)
    {χ₁ : Space n → ℂ} {χ₂ : ℝ → ℂ} (h₁ : IsAnnular 3 χ₁) (h₂ : IsAnnular 3 χ₂)
    (e₁ : ∀ v, 1 / 4 ≤ ‖v‖ → ‖v‖ ≤ 4 → χ₁ v = 1) (e₂ : ∀ v, 1 / 4 ≤ ‖v‖ → ‖v‖ ≤ 4 → χ₂ v = 1)
    (j k : ℤ) (f : 𝓢(Spacetime n, ℂ)) (z : Spacetime n) :
    symbolOp (rectSymbol (coneFamily (shellProfile φ R) a) j k) f z =
      convolveKernel (rectKernel (shellKernel n φ R a) j k)
        (piece (smooth_rectSymbol (smooth_band h₁ h₂) j k) (compact_rectSymbol (compact_band h₁ h₂) j k)
          f) z := by
  have hfam := symbolFamily_shell n hφ hs hR
  rw [shellKernel, ← symbolOp_rect_eq_convolve (slice_smooth hfam a).continuous (slice_compact hfam a),
    symbolOp, symbolOp]
  refine congrFun (congrArg _ (funext fun w => ?_)) z
  rw [fourier_piece, ← mul_assoc]
  by_cases h0 : coneFamily (shellProfile φ R) a (rectPoint j k w) = 0
  · simp only [rectSymbol, h0, zero_mul]
  · obtain ⟨⟨h3, h4⟩, h5, h6⟩ := shell_support hs hR ha h0
    have h7 : rectSymbol (bandSymbol χ₁ χ₂) j k w = 1 := by
      rw [rectSymbol, bandSymbol, e₁ _ h3 h4, e₂ _ (by rw [Real.norm_eq_abs]; linarith)
        (by rw [Real.norm_eq_abs]; linarith), one_mul]
    rw [h7, mul_one]

/-- The temporal frequencies of a shell in a rectangle. -/
theorem temporal_support {n : ℕ} {φ : ℝ → ℝ} (hs : ∀ y, φ y ≠ 0 → 1 / 2 < y ∧ y < 2) {R : ℝ}
    (hR : 4 ≤ R) {a : ℝ} (ha : a ∈ Icc (1 : ℝ) 2) {j k : ℤ} {w : Spacetime n}
    (hw : rectSymbol (coneFamily (shellProfile φ R) a) j k w ≠ 0) :
    (2 : ℝ) ^ (k - ((1 : ℕ) : ℤ)) ≤ |temporal w| ∧ |temporal w| ≤ (2 : ℝ) ^ (k + ((1 : ℕ) : ℤ)) := by
  have h := (shell_support hs hR ha hw).2
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  rw [temporal_rectPoint, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-k)), zpow_neg,
    le_inv_mul_iff₀ hk, inv_mul_le_iff₀ hk] at h
  rw [zpow_sub₀ two_ne_zero, zpow_add₀ two_ne_zero]
  norm_num at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- The supremum over the pairs `(j, a)` against the sum over `j`. -/
theorem sq_iSup_le {J : Finset ℤ} {A : Finset ℝ} {x : ↥(J ×ˢ A) → ℝ≥0∞} {y : ℤ → ℝ → ℝ≥0∞}
    (hxy : ∀ i, x i ≤ y i.1.1 i.1.2) :
    (⨆ i, x i) ^ (2 : ℝ) ≤ ∑ j ∈ J, (⨆ a ∈ A, y j a) ^ (2 : ℝ) := by
  have h1 : (⨆ i, x i) ≤ (∑ j ∈ J, (⨆ a ∈ A, y j a) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    refine iSup_le fun i => (hxy i).trans ?_
    obtain ⟨hj, ha⟩ := Finset.mem_product.1 i.2
    have h2 : y i.1.1 i.1.2 ≤ ⨆ a ∈ A, y i.1.1 a := le_iSup₂ (f := fun a (_ : a ∈ A) => y i.1.1 a) _ ha
    refine h2.trans ?_
    calc (⨆ a ∈ A, y i.1.1 a) = ((⨆ a ∈ A, y i.1.1 a) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [← ENNReal.rpow_mul]; norm_num
      _ ≤ _ := ENNReal.rpow_le_rpow (Finset.single_le_sum
          (f := fun j => (⨆ a ∈ A, y j a) ^ (2 : ℝ)) (fun _ _ => zero_le) hj) (by norm_num)
  refine (ENNReal.rpow_le_rpow h1 zero_le_two).trans_eq ?_
  rw [← ENNReal.rpow_mul]
  norm_num

theorem ofReal_rpow_mul {x y c p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c) (hp : 0 < p) :
    ENNReal.ofReal x ^ p * (ENNReal.ofReal y ^ p * ENNReal.ofReal c) =
      ENNReal.ofReal (x * (y * c ^ (1 / p))) ^ p := by
  have h : ENNReal.ofReal c = ENNReal.ofReal (c ^ (1 / p)) ^ p := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le, ← Real.rpow_mul hc,
      one_div_mul_cancel hp.ne', Real.rpow_one]
  rw [h, ← ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    ← ENNReal.ofReal_mul hy, ← ENNReal.ofReal_mul hx]

/-- Finitely many apertures and finitely many scales. -/
theorem grid_bound {n : ℕ} (hn : 1 ≤ n) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : ∀ y, φ y ≠ 0 → 1 / 2 < y ∧ y < 2) {p ε : ℝ} (hp : 1 < p) (hp2 : p < 2) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 4 ≤ R → ∀ (J : Finset ℤ) (A : Finset ℝ),
      (∀ a ∈ A, a ∈ Icc (1 : ℝ) 2) → ∀ (s : Finset ℤ) (f : 𝓢(Spacetime n, ℂ)),
      ∫⁻ z, (⨆ q ∈ J ×ˢ A,
          ‖∑ k ∈ s, symbolOp (rectSymbol (coneFamily (shellProfile φ R) q.2) q.1 k) f z‖ₑ) ^ p ≤
        ENNReal.ofReal (C * rootLog (J.card * A.card) *
          R ^ (((n : ℝ) + 1) * (1 / p - 1 / 2) + ε)) ^ p * ∫⁻ z, ‖f z‖ₑ ^ p := by
  have : NeZero n := ⟨by omega⟩
  have hp0 : 0 < p := by linarith
  obtain ⟨χ₁, h₁, e₁⟩ := exists_annular (Space n)
  obtain ⟨χ₂, h₂, e₂⟩ := exists_annular ℝ
  obtain ⟨C₁, hC₁, b₁⟩ := temporal_max n hp 1
  obtain ⟨C₂, hC₂, b₂⟩ := rectSquare_bound hn hφ hs hp hp2 hε
  obtain ⟨C₃, hC₃, b₃⟩ := product_littlewoodPaley (n := n) h₁ h₂ hp
  refine ⟨C₁ * (C₂ * C₃ ^ (1 / p)), by positivity, fun R hR J A hA s f => ?_⟩
  have hR0 : 0 < R := by linarith
  have hfam := symbolFamily_shell n hφ hs hR
  set g : ℤ × ℤ → 𝓢(Spacetime n, ℂ) := fun q =>
    piece (smooth_rectSymbol (smooth_band h₁ h₂) q.1 q.2)
      (compact_rectSymbol (compact_band h₁ h₂) q.1 q.2) f with hg
  set h : ℤ → ↥(J ×ˢ A) → 𝓢(Spacetime n, ℂ) := fun k i =>
    piece (smooth_rectSymbol (slice_smooth hfam i.1.2) i.1.1 k)
      (compact_rectSymbol (slice_compact hfam i.1.2) i.1.1 k) f with hh
  have hiA : ∀ i : ↥(J ×ˢ A), i.1.2 ∈ Icc (1 : ℝ) 2 := fun i => hA _ (Finset.mem_product.1 i.2).2
  have t₁ := b₁ ↥(J ×ˢ A) s h fun k _ i w hw => by
    rw [hh, fourier_piece] at hw
    exact temporal_support hs hR (hiA i) (left_ne_zero_of_mul hw)
  have t₂ := b₂ R hR A hA (J ×ˢ s) (fun q => g q) (fun q => (g q).continuous.measurable)
    (fun q => (g q).integrable) fun q => by
      obtain ⟨M, hM⟩ := (g q).decay 0 0
      exact ⟨M, fun z => by simpa using hM.2 z⟩
  have t₃ := b₃ (J ×ˢ s) f
  have e3 : ∀ z, ∑ q ∈ J ×ˢ s, ‖g q z‖ₑ ^ (2 : ℝ) = ∑ q ∈ J ×ˢ s,
      ‖symbolOp (rectSymbol (bandSymbol χ₁ χ₂) q.1 q.2) f z‖ₑ ^ (2 : ℝ) := fun z => by
    simp only [hg, piece_apply]
  simp only [e3] at t₂
  have hpt : ∀ z, (∑ k ∈ s, (⨆ i, ‖h k i z‖ₑ) ^ (2 : ℝ)) ^ (p / 2) ≤
      rectSquare φ R A (J ×ˢ s) (fun q => g q) z ^ p := by
    intro z
    rw [rectSquare, ← ENNReal.rpow_mul, one_div_mul_eq_div, Finset.sum_product_right]
    refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun k _ => ?_) (by positivity)
    refine sq_iSup_le (y := fun j a =>
      ‖convolveKernel (rectKernel (shellKernel n φ R a) j k) (g (j, k)) z‖ₑ) fun i => ?_
    rw [hh, piece_apply, shell_piece hφ hs hR (hiA i) h₁ h₂ e₁ e₂]
  have e0 : ∀ z, (⨆ q ∈ J ×ˢ A,
      ‖∑ k ∈ s, symbolOp (rectSymbol (coneFamily (shellProfile φ R) q.2) q.1 k) f z‖ₑ) =
        ⨆ i, ‖∑ k ∈ s, h k i z‖ₑ := fun z => by
    simp only [hh, piece_apply]
    rw [iSup_subtype]
  have hL : 0 ≤ rootLog (J.card * A.card) := Real.sqrt_nonneg _
  rw [Fintype.card_coe, Finset.card_product] at t₁
  simp only [e0]
  calc _ ≤ _ := t₁
    _ ≤ ENNReal.ofReal (C₁ * rootLog (J.card * A.card)) ^ p *
        (ENNReal.ofReal (C₂ * R ^ (((n : ℝ) + 1) * (1 / p - 1 / 2) + ε)) ^ p *
          (ENNReal.ofReal C₃ * ∫⁻ z, ‖f z‖ₑ ^ p)) := by
        gcongr
        exact (lintegral_mono hpt).trans (t₂.trans (mul_le_mul_right t₃ _))
    _ = _ := by
        rw [← mul_assoc (ENNReal.ofReal _ ^ p) (ENNReal.ofReal C₃), ← mul_assoc,
          ofReal_rpow_mul (by positivity) (by positivity) hC₃ hp0]
        congr 3
        ring

end ConeMultiplier.ShellsLt
