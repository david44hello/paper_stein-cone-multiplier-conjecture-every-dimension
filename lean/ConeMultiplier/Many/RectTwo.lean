/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Many.RectDilate
public import ConeMultiplier.Upper.ConeKernel
public import ConeMultiplier.Upper.ConeEnergy
public import ConeMultiplier.Upper.FamilyTwo
public import ConeMultiplier.Upper.FamilySharp

/-!
# The shells in all rectangles, `p = 2`
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

variable {n : ℕ}

private theorem family_schwartz {d N : ℕ} {m : ℝ → Space d → ℂ} (hm : SymbolFamily N m) (b : ℝ) :
    ∃ g : 𝓢(Space d, ℂ), (g : Space d → ℂ) = 𝓕⁻ (dilateSymbol (m b) 0) := by
  have hsm : ContDiff ℝ ∞ (dilateSymbol (m b) 0) :=
    (slice_smooth hm b).comp (contDiff_const_smul _)
  refine ⟨𝓕⁻ ((dilate_family hm 0 b).2.toSchwartzMap hsm), ?_⟩
  rw [SchwartzMap.fourierInv_coe]
  rfl

private theorem continuous_kernel {d N : ℕ} {m : ℝ → Space d → ℂ} (hm : SymbolFamily N m)
    (A : Finset ℝ) : Continuous (familyKernel m A 0) := by
  refine continuous_pi fun a => ?_
  obtain ⟨g, hg⟩ := family_schwartz hm a
  change Continuous (𝓕⁻ (dilateSymbol (m a) 0))
  rw [← hg]
  exact g.continuous

private theorem bdd_kernel {d N : ℕ} {m : ℝ → Space d → ℂ} (hm : SymbolFamily N m)
    (A : Finset ℝ) : BddAbove (range fun u => ‖familyKernel m A 0 u‖) := by
  have h : ∀ a : A, ∃ M : ℝ, ∀ u, ‖𝓕⁻ (dilateSymbol (m a) 0) u‖ ≤ M := fun a => by
    obtain ⟨g, hg⟩ := family_schwartz hm a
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

private theorem kernel_apply {d : ℕ} (m : ℝ → Space d → ℂ) (A : Finset ℝ) (a : A) :
    (fun z => familyKernel m A 0 z a) = 𝓕⁻ (m a) := by
  have h : dilateSymbol (m a) 0 = m a := by
    funext w
    simp [dilateSymbol]
  funext z
  rw [familyKernel, h]

private theorem lintegral_sq {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] {f : X → E} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ = eLpNorm f 2 μ ^ (2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf, ENNReal.toReal_ofNat,
    ← ENNReal.rpow_mul]
  norm_num

private theorem memLp_two {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ}
    (hm : Measurable f) (hi : Integrable f μ) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) : MemLp f 2 μ := by
  have h : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ < ⊤ := by
    calc ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ ≤ ∫⁻ x, ENNReal.ofReal B * ‖f x‖ₑ ∂μ := by
          refine lintegral_mono fun x => ?_
          rw [ENNReal.rpow_two, sq]
          refine mul_le_mul_left ?_ _
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hB x)
      _ = ENNReal.ofReal B * ∫⁻ x, ‖f x‖ₑ ∂μ := lintegral_const_mul _ hm.enorm
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hi.hasFiniteIntegral
  rw [lintegral_sq hm.aestronglyMeasurable] at h
  exact lt_of_not_ge fun h2 => by
    rw [top_le_iff.mp h2] at h
    simp at h

/-- One rectangle, in the coordinates of the unit rectangle. -/
private theorem unit_bound {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : ∀ y, φ y ≠ 0 → 1 / 2 < y ∧ y < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ A : Finset ℝ, (∀ a ∈ A, a ∈ Icc (1 : ℝ) 2) →
      ∀ g : Spacetime n → ℂ, Measurable g → Integrable g → (∃ B : ℝ, ∀ z, ‖g z‖ ≤ B) →
      (Measurable fun z => ⨆ a ∈ A, ‖convolveKernel (shellKernel n φ R a) g z‖ₑ) ∧
      ∫⁻ z, (⨆ a ∈ A, ‖convolveKernel (shellKernel n φ R a) g z‖ₑ) ^ (2 : ℝ) ≤
        ENNReal.ofReal C * ∫⁻ z, ‖g z‖ₑ ^ (2 : ℝ) := by
  have hφ0 : ∀ y, y ≤ 0 → φ y = 0 := fun y hy => by
    by_contra h
    linarith [(hs y h).1]
  obtain ⟨C, hC, hen⟩ := coneFamily_energy n hφ fun y hy => ⟨by linarith [(hs y hy).1], (hs y hy).2⟩
  refine ⟨(2 * (3 : ℕ) + 1) * (C + 2 * √(C * C)), by positivity, fun R hR A hA g hgm hgi hgb => ?_⟩
  obtain ⟨B, hB⟩ := hgb
  have hR0 : 0 < R := by linarith
  have hφR : ContDiff ℝ ∞ (shellProfile φ R) := hφ.comp (contDiff_const.mul contDiff_id)
  have hfam : SymbolFamily 3 (coneFamily (n := n) (shellProfile φ R)) :=
    symbolFamily_coneFamily hφR fun y hy => hφ0 _ (mul_nonpos_of_nonneg_of_nonpos hR0.le hy)
  have hcont := continuous_convolveKernel hgi (continuous_kernel hfam A) (bdd_kernel hfam A)
  have hsup : ∀ z, (⨆ a ∈ A, ‖convolveKernel (shellKernel n φ R a) g z‖ₑ) =
      ‖convolveKernel (familyKernel (coneFamily (n := n) (shellProfile φ R)) A 0) g z‖ₑ := fun z => by
    rw [← enorm_pi fun a => convolveKernel (shellKernel n φ R a) g z]
    congr 1
    funext a
    rw [convolve_apply (integrable_convolveKernel_integrand hgi (continuous_kernel hfam A)
      (bdd_kernel hfam A) z) a, kernel_apply]
    rfl
  simp_rw [hsup]
  refine ⟨hcont.measurable.enorm, ?_⟩
  have h := family_two hfam (V₀ := C / R) (V₁ := C * R) (V₂ := C) (fun w => (hen R hR w).1)
    (fun w => (hen R hR w).2.1) (fun w => (hen R hR w).2.2) hA {0} (g := fun _ => g)
    (fun _ => hgm) (fun _ => hgi) fun _ => memLp_two hgm hgi hB
  rw [show C / R * (C * R) = C * C by field_simp] at h
  simp only [Finset.sum_singleton] at h
  have hsq : sqSum {0} (fun _ => g) = fun x => ‖g x‖ := by
    funext x
    rw [sqSum, Finset.sum_singleton, Real.sqrt_sq (norm_nonneg _)]
  rw [hsq, eLpNorm_norm g hgm.aestronglyMeasurable] at h
  rw [lintegral_sq hcont.aestronglyMeasurable, lintegral_sq hgm.aestronglyMeasurable]
  refine (ENNReal.rpow_le_rpow h (by norm_num)).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by positivity)
    (by norm_num), Real.rpow_two, Real.sq_sqrt (by positivity)]

/-- At `p = 2` there is no loss. -/
theorem rectSquare_two (n : ℕ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : ∀ y, φ y ≠ 0 → 1 / 2 < y ∧ y < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 4 ≤ R → ∀ A : Finset ℝ, (∀ a ∈ A, a ∈ Icc (1 : ℝ) 2) →
      ∀ (S : Finset (ℤ × ℤ)) (g : ℤ × ℤ → Spacetime n → ℂ), (∀ q, Measurable (g q)) →
      (∀ q, Integrable (g q)) → (∀ q, ∃ B : ℝ, ∀ z, ‖g q z‖ ≤ B) →
      ∫⁻ z, rectSquare φ R A S g z ^ (2 : ℝ) ≤
        ENNReal.ofReal C * ∫⁻ z, ∑ q ∈ S, ‖g q z‖ₑ ^ (2 : ℝ) := by
  obtain ⟨C, hC, h⟩ := unit_bound (n := n) hφ hs
  refine ⟨C, hC, fun R hR A hA S g hgm hgi hgb => ?_⟩
  -- the input in the coordinates of the unit rectangle
  set G : ℤ × ℤ → Spacetime n → ℂ := fun q y => g q ((rectDil n q.1 q.2).symm y) with hG
  have hGm : ∀ q, Measurable (G q) := fun q =>
    (hgm q).comp (rectDil n q.1 q.2).symm.continuous.measurable
  have hvol : ∀ q : ℤ × ℤ, ENNReal.ofReal (rectVol n q.1 q.2) * ∫⁻ z, ‖G q z‖ₑ ^ (2 : ℝ) =
      ∫⁻ z, ‖g q z‖ₑ ^ (2 : ℝ) := fun q => by
    rw [← lintegral_comp_rectDil q.1 q.2 fun z => ‖G q z‖ₑ ^ (2 : ℝ)]
    simp only [hG, ContinuousLinearEquiv.symm_apply_apply]
  have hGi : ∀ q, Integrable (G q) := fun q => by
    refine ⟨(hGm q).aestronglyMeasurable, ?_⟩
    have h1 := lintegral_comp_rectDil q.1 q.2 fun z => ‖G q z‖ₑ
    simp only [hG, ContinuousLinearEquiv.symm_apply_apply] at h1
    have h2 : ENNReal.ofReal (rectVol n q.1 q.2) * ∫⁻ z, ‖G q z‖ₑ ≠ ⊤ := by
      rw [← h1]
      exact (hgi q).hasFiniteIntegral.ne
    exact ENNReal.lt_top_of_mul_ne_top_right h2
      (ENNReal.ofReal_pos.2 (rectVol_pos n q.1 q.2)).ne'
  have hGb : ∀ q, ∃ B : ℝ, ∀ z, ‖G q z‖ ≤ B := fun q => by
    obtain ⟨B, hB⟩ := hgb q
    exact ⟨B, fun z => hB _⟩
  have hU := fun q => h R (by linarith) A hA (G q) (hGm q) (hGi q) (hGb q)
  have hsq : ∀ z, rectSquare φ R A S g z ^ (2 : ℝ) = ∑ q ∈ S,
      (⨆ a ∈ A, ‖convolveKernel (shellKernel n φ R a) (G q) (rectDil n q.1 q.2 z)‖ₑ) ^ (2 : ℝ) := by
    intro z
    rw [rectSquare, ← ENNReal.rpow_mul]
    norm_num
    simp only [convolveKernel_rectKernel, hG]
  simp_rw [hsq]
  have hUm : ∀ q ∈ S, Measurable fun z =>
      (⨆ a ∈ A, ‖convolveKernel (shellKernel n φ R a) (G q) (rectDil n q.1 q.2 z)‖ₑ) ^ (2 : ℝ) :=
    fun q _ => ((hU q).1.comp (rectDil n q.1 q.2).continuous.measurable).pow_const _
  rw [lintegral_finsetSum _ hUm, lintegral_finsetSum _ fun q _ => (hgm q).enorm.pow_const _, Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [lintegral_comp_rectDil q.1 q.2 fun z =>
    (⨆ a ∈ A, ‖convolveKernel (shellKernel n φ R a) (G q) z‖ₑ) ^ (2 : ℝ), ← hvol q, mul_left_comm]
  exact mul_le_mul_right (hU q).2 _

end ConeMultiplier
