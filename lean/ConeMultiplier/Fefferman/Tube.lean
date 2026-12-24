/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Fefferman.Defs

/-!
# The multiplier of a half space acts on a sheared product in one variable only
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.Wave
open scoped ENNReal NNReal SchwartzMap FourierTransform RealInnerProductSpace

/-! ### Products -/

private theorem fourierInv_prod {k : ℕ} (m : Fin k → ℝ → ℂ) (x : Space k) :
    𝓕⁻ (fun η : Space k => ∏ i, m i (η i)) x = ∏ i, 𝓕⁻ (m i) (x i) := by
  simp only [Real.fourierInv_eq']
  rw [← integral_fintype_prod_volume_eq_prod,
    ← (PiLp.volume_preserving_ofLp (Fin k)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm.measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  simp only [smul_eq_mul, Finset.prod_mul_distrib, ← Complex.exp_sum]
  congr 2
  rw [← Finset.sum_mul, PiLp.inner_apply]
  push_cast
  rw [Finset.mul_sum]

private theorem fourier_prod {k : ℕ} (m : Fin k → ℝ → ℂ) (x : Space k) :
    𝓕 (fun η : Space k => ∏ i, m i (η i)) x = ∏ i, 𝓕 (m i) (x i) := by
  have h := fourierInv_prod m (-x)
  rw [Real.fourierInv_eq_fourier_neg, neg_neg] at h
  rw [h]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.fourierInv_eq_fourier_neg, PiLp.neg_apply, neg_neg]

/-! ### The shear -/

/-- `x ↦ x + c x_i e_j`. -/
private noncomputable def shear {k : ℕ} {i j : Fin k} (hij : i ≠ j) (c : ℝ) :
    Space k ≃ₗ[ℝ] Space k :=
  LinearEquiv.transvection (f := c • (EuclideanSpace.proj i : Space k →L[ℝ] ℝ).toLinearMap)
    (v := EuclideanSpace.single j (1 : ℝ)) (by simp [hij])

private theorem shear_apply {k : ℕ} {i j : Fin k} (hij : i ≠ j) (c : ℝ) (x : Space k) :
    shear hij c x = x + (c * x i) • EuclideanSpace.single j (1 : ℝ) := by
  simp [shear, LinearMap.transvection.apply]

private theorem shear_apply_target {k : ℕ} {i j : Fin k} (hij : i ≠ j) (c : ℝ) (x : Space k) :
    shear hij c x j = x j + c * x i := by
  simp [shear_apply]

private theorem shear_apply_of_ne {k : ℕ} {i j : Fin k} (hij : i ≠ j) (c : ℝ) (x : Space k)
    {l : Fin k} (hl : l ≠ j) : shear hij c x l = x l := by
  simp [shear_apply, hl]

private theorem shear_neg_shear {k : ℕ} {i j : Fin k} (hij : i ≠ j) (c : ℝ) (x : Space k) :
    shear hij (-c) (shear hij c x) = x := by
  ext l
  by_cases hl : l = j
  · subst hl
    rw [shear_apply_target, shear_apply_target, shear_apply_of_ne hij c x hij]
    ring
  · rw [shear_apply_of_ne _ _ _ hl, shear_apply_of_ne _ _ _ hl]

private theorem inner_shear {k : ℕ} {i j : Fin k} (hij : i ≠ j) (c : ℝ) (x ξ : Space k) :
    ⟪shear hij c x, ξ⟫ = ⟪x, shear hij.symm c ξ⟫ := by
  rw [shear_apply, shear_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
  simp
  ring

private theorem measurePreserving_shear {k : ℕ} {i j : Fin k} (hij : i ≠ j) (c : ℝ) :
    MeasurePreserving (shear hij c) volume volume := by
  refine ⟨(shear hij c).toContinuousLinearEquiv.continuous.measurable, ?_⟩
  have hdet : LinearMap.det (shear hij c : Space k →ₗ[ℝ] Space k) = 1 := by
    rw [← LinearEquiv.coe_det, shear, LinearEquiv.transvection.det_eq_one, Units.val_one]
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Space k))
    (f := (shear hij c : Space k →ₗ[ℝ] Space k)) (by rw [hdet]; exact one_ne_zero)
  rw [hdet] at h
  simpa using h

private theorem fourierInv_comp_shear {k : ℕ} {i j : Fin k} (hij : i ≠ j) (c : ℝ) (g : Space k → ℂ)
    (ξ : Space k) :
    𝓕⁻ (fun x => g (shear hij c x)) ξ = 𝓕⁻ g (shear hij.symm (-c) ξ) := by
  rw [Real.fourierInv_eq', Real.fourierInv_eq']
  refine Eq.trans ?_ ((measurePreserving_shear hij c).integral_comp
    (shear hij c).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding fun y =>
      Complex.exp (↑(2 * Real.pi * ⟪y, shear hij.symm (-c) ξ⟫) * Complex.I) • g y)
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [← inner_shear hij, shear_neg_shear]

private theorem fourier_comp_shear {k : ℕ} {i j : Fin k} (hij : i ≠ j) (c : ℝ) (g : Space k → ℂ)
    (ξ : Space k) :
    𝓕 (fun x => g (shear hij c x)) ξ = 𝓕 g (shear hij.symm (-c) ξ) := by
  have h := fourierInv_comp_shear hij c g (-ξ)
  rwa [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg, neg_neg, map_neg,
    neg_neg] at h

/-! ### Schwartz functions with compact support -/

private theorem hasCompactSupport_prod {k : ℕ} {m : Fin k → ℝ → ℂ}
    (hm : ∀ i, HasCompactSupport (m i)) :
    HasCompactSupport fun x : Space k => ∏ i, m i (x i) := by
  have hK : IsCompact ((WithLp.toLp 2 : (Fin k → ℝ) → Space k) ''
      Set.pi univ fun i => tsupport (m i)) :=
    (isCompact_univ_pi fun i => hm i).image (PiLp.continuous_toLp 2 _)
  refine HasCompactSupport.intro hK fun x hx => ?_
  by_contra h
  refine hx ⟨WithLp.ofLp x, fun i _ => subset_tsupport _ ?_, rfl⟩
  exact fun h0 => h (Finset.prod_eq_zero (Finset.mem_univ i) h0)

/-- The product of Schwartz functions with compact support, after a shear. -/
private theorem exists_shear_prod {k : ℕ} {i j : Fin k} (hij : i ≠ j) (c : ℝ) (m : Fin k → 𝓢(ℝ, ℂ))
    (hm : ∀ i, HasCompactSupport (m i)) :
    ∃ f : 𝓢(Space k, ℂ), ∀ x, f x = ∏ l, m l (shear hij c x l) := by
  have h1 : HasCompactSupport fun x : Space k => ∏ l, m l (shear hij c x l) :=
    (hasCompactSupport_prod hm).comp_homeomorph
      (shear hij c).toContinuousLinearEquiv.toHomeomorph
  have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : Space k => ∏ l, m l (shear hij c x l) := by
    refine contDiff_prod fun l _ => ((m l).smooth ⊤).comp ?_
    exact ((EuclideanSpace.proj l : Space k →L[ℝ] ℝ).comp
      ((shear hij c).toContinuousLinearEquiv : Space k →L[ℝ] Space k)).contDiff
  exact ⟨h1.toSchwartzMap h2, fun x => rfl⟩

/-- `χ(M(y + b))` as a Schwartz function. -/
private theorem exists_affine {χ : 𝓢(ℝ, ℂ)} (hχ : HasCompactSupport χ) {M : ℝ} (hM : 0 < M) (b : ℝ) :
    ∃ χ₁ : 𝓢(ℝ, ℂ), HasCompactSupport χ₁ ∧ ∀ y, χ₁ y = χ (M * (y + b)) := by
  have h1 : HasCompactSupport fun y : ℝ => χ (M * (y + b)) :=
    hχ.comp_homeomorph ((Homeomorph.addRight b).trans (Homeomorph.mulLeft₀ M hM.ne'))
  have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun y : ℝ => χ (M * (y + b)) :=
    (χ.smooth ⊤).comp (by fun_prop)
  exact ⟨h1.toSchwartzMap h2, h1, fun y => rfl⟩

private theorem fourierInv_fourier_schwartz (f : 𝓢(ℝ, ℂ)) (y : ℝ) :
    𝓕⁻ (𝓕 (f : ℝ → ℂ)) y = f y := by
  rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]

/-! ### The half space -/

/-- The multiplier `0 < η 0` acts on a product in the first factor only. -/
private theorem fourierInv_half_prod {k : ℕ} (m : Fin (k + 1) → 𝓢(ℝ, ℂ)) (x : Space (k + 1)) :
    𝓕⁻ (fun η : Space (k + 1) => if 0 < η 0 then 𝓕 (fun y : Space (k + 1) => ∏ l, m l (y l)) η
      else 0) x = halfLine (m 0) (x 0) * ∏ l : Fin k, m l.succ (x l.succ) := by
  have h1 : (fun η : Space (k + 1) => if 0 < η 0 then
      𝓕 (fun y : Space (k + 1) => ∏ l, m l (y l)) η else 0) = fun η : Space (k + 1) =>
      ∏ l, (Fin.cons (fun t : ℝ => if 0 < t then 𝓕 (m 0) t else 0)
        (fun l : Fin k => 𝓕 (m l.succ : ℝ → ℂ)) : Fin (k + 1) → ℝ → ℂ) l (η l) := by
    funext η
    rw [fourier_prod (fun l => (m l : ℝ → ℂ)), Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    split_ifs
    · rfl
    · rw [zero_mul]
  rw [h1, fourierInv_prod, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, fourierInv_fourier_schwartz]
  rfl

private theorem halfSpaceOp_shear {k : ℕ} {j : Fin (k + 1)} (hj : 0 ≠ j) (s : ℝ)
    (m : Fin (k + 1) → 𝓢(ℝ, ℂ)) {f : 𝓢(Space (k + 1), ℂ)}
    (hf : ∀ x, f x = ∏ l, m l (shear hj (-s) x l)) {v : Space (k + 1)} {r : ℝ} (hr : 0 < r)
    (hv : ∀ ξ : Space (k + 1), ⟪v, ξ⟫ = r * (ξ 0 + s * ξ j)) (x : Space (k + 1)) :
    halfSpaceOp v f x = halfLine (m 0) (shear hj (-s) x 0) *
      ∏ l : Fin k, m l.succ (shear hj (-s) x l.succ) := by
  have h1 : (f : Space (k + 1) → ℂ) =
      fun x => (fun y : Space (k + 1) => ∏ l, m l (y l)) (shear hj (-s) x) := funext hf
  have h2 : (fun ξ : Space (k + 1) => if 0 < ⟪v, ξ⟫ then 𝓕 (f : Space (k + 1) → ℂ) ξ else 0) =
      fun ξ => (fun η : Space (k + 1) => if 0 < η 0 then
        𝓕 (fun y : Space (k + 1) => ∏ l, m l (y l)) η else 0) (shear hj.symm s ξ) := by
    funext ξ
    have h3 : 0 < ⟪v, ξ⟫ ↔ 0 < shear hj.symm s ξ 0 := by
      rw [hv, shear_apply_target, mul_pos_iff_of_pos_left hr]
    rw [h1, fourier_comp_shear hj (-s) (fun y : Space (k + 1) => ∏ l, m l (y l)), neg_neg]
    simp only [h3]
  rw [halfSpaceOp, SchwartzMap.fourier_coe, h2, fourierInv_comp_shear hj.symm s
    (fun η : Space (k + 1) => if 0 < η 0 then 𝓕 (fun y : Space (k + 1) => ∏ l, m l (y l)) η else 0),
    fourierInv_half_prod]

/-- `v` is a positive multiple of `(1, s, 0, …, 0)`. The function `f` is a product after the shear
`x₁ ↦ x₁ - s x₀`, and the half space `⟪v, ξ⟫ > 0` acts on the factor in `x₀`. -/
theorem exists_tube {d : ℕ} {φ χ θ : 𝓢(ℝ, ℂ)} (hφ : HasCompactSupport φ) (hχ : HasCompactSupport χ)
    (hθ : HasCompactSupport θ) {M : ℝ} (hM : 0 < M) (s b : ℝ) {v : Space (d + 2)} {r : ℝ} (hr : 0 < r)
    (hv : ∀ ξ : Space (d + 2), ⟪v, ξ⟫ = r * (ξ 0 + s * ξ 1)) :
    ∃ f : 𝓢(Space (d + 2), ℂ),
      (∀ x, f x = φ (x 0) * χ (M * (x 1 - s * x 0 + b)) * ∏ i : Fin d, θ (x i.succ.succ)) ∧
      ∀ x, halfSpaceOp v f x =
        halfLine φ (x 0) * χ (M * (x 1 - s * x 0 + b)) * ∏ i : Fin d, θ (x i.succ.succ) := by
  obtain ⟨χ₁, hχ₁, hχe⟩ := exists_affine hχ hM b
  have h01 : (0 : Fin (d + 2)) ≠ 1 := by simp
  let m : Fin (d + 2) → 𝓢(ℝ, ℂ) := Fin.cons φ (Fin.cons χ₁ fun _ => θ)
  have hm : ∀ i, HasCompactSupport (m i) := by
    refine Fin.cases hφ (Fin.cases hχ₁ fun _ => hθ)
  obtain ⟨f, hf⟩ := exists_shear_prod h01 (-s) m hm
  have hS0 : ∀ x : Space (d + 2), shear h01 (-s) x 0 = x 0 := fun x =>
    shear_apply_of_ne h01 (-s) x h01
  have hS1 : ∀ x : Space (d + 2), shear h01 (-s) x (Fin.succ 0) = x 1 - s * x 0 := fun x => by
    rw [Fin.succ_zero_eq_one, shear_apply_target]
    ring
  have hS2 : ∀ (x : Space (d + 2)) (i : Fin d), shear h01 (-s) x i.succ.succ = x i.succ.succ :=
    fun x i => shear_apply_of_ne h01 (-s) x (by
      rw [← Fin.succ_zero_eq_one]
      exact fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h))
  have hm0 : m 0 = φ := rfl
  have hm1 : m (Fin.succ 0) = χ₁ := rfl
  have hm2 : ∀ i : Fin d, m i.succ.succ = θ := fun _ => rfl
  refine ⟨f, fun x => ?_, fun x => ?_⟩
  · rw [hf, Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [hS0, hS1, hS2, hm0, hm1, hm2, hχe, mul_assoc]
  · rw [halfSpaceOp_shear h01 s m hf hr hv, Fin.prod_univ_succ]
    simp only [hS0, hS1, hS2, hm0, hm1, hm2, hχe, mul_assoc]

end ConeMultiplier
