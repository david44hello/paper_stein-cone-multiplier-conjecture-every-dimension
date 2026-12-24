/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Defs

/-!
# Compactly supported Schwartz functions determine a continuous functional
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open scoped NNReal SchwartzMap FourierTransform ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smooth cutoff, equal to `1` on the unit ball. -/
private noncomputable def unitCut (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : ContDiffBump (0 : E) where
  rIn := 1
  rOut := 2
  rIn_pos := one_pos
  rIn_lt_rOut := one_lt_two

private noncomputable def scaledCut (c : ℝ) (x : E) : ℂ := ((unitCut E (c • x) : ℝ) : ℂ)

private theorem contDiff_scaledCut (c : ℝ) : ContDiff ℝ ∞ (scaledCut (E := E) c) :=
  Complex.ofRealCLM.contDiff.comp ((unitCut E).contDiff.comp (contDiff_const_smul c))

private theorem hasCompactSupport_scaledCut {c : ℝ} (hc : c ≠ 0) :
    HasCompactSupport (scaledCut (E := E) c) :=
  ((unitCut E).hasCompactSupport.comp_smul hc).comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero

private theorem scaledCut_eq_one {c : ℝ} {x : E} (h : ‖c • x‖ ≤ 1) : scaledCut c x = 1 := by
  rw [scaledCut, (unitCut E).one_of_mem_closedBall (by simpa [unitCut] using h), Complex.ofReal_one]

private noncomputable def scaledCutMap (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : 𝓢(E, ℂ) :=
  (hasCompactSupport_scaledCut (E := E) one_ne_zero).toSchwartzMap (contDiff_scaledCut 1)

private theorem scaledCut_eq (c : ℝ) :
    scaledCut (E := E) c = fun x => scaledCut (E := E) 1 (c • x) := by
  funext x
  simp [scaledCut]

/-- The derivatives of the cutoffs are bounded uniformly in the scale. -/
private theorem norm_iteratedFDeriv_scaledCut_le {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (i : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ i (scaledCut (E := E) c) x‖ ≤ SchwartzMap.seminorm ℝ 0 i (scaledCutMap E) := by
  rw [scaledCut_eq, iteratedFDeriv_comp_const_smul c ((contDiff_scaledCut 1).of_le (by exact_mod_cast le_top)),
    norm_smul, norm_pow, Real.norm_of_nonneg hc0]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hc0 hc1)).trans
    (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ (scaledCutMap E) i (c • x))

private noncomputable def cutProduct (c : ℝ) (φ : 𝓢(E, ℂ)) (hc : c ≠ 0) : 𝓢(E, ℂ) :=
  (show HasCompactSupport (fun x => scaledCut c x • φ x) from
    (hasCompactSupport_scaledCut hc).smul_right).toSchwartzMap ((contDiff_scaledCut c).smul (φ.smooth ⊤))

private theorem cutProduct_apply {c : ℝ} (hc : c ≠ 0) (φ : 𝓢(E, ℂ)) (x : E) :
    cutProduct c φ hc x = scaledCut c x • φ x := rfl

private theorem hasCompactSupport_cutProduct {c : ℝ} (hc : c ≠ 0) (φ : 𝓢(E, ℂ)) :
    HasCompactSupport (cutProduct c φ hc) :=
  show HasCompactSupport (fun x => scaledCut c x • φ x) from (hasCompactSupport_scaledCut hc).smul_right

/-- Near a point of the ball of radius `1/c` nothing is cut off. -/
private theorem iteratedFDeriv_sub_eq_zero {c : ℝ} (hc : 0 < c) (φ : 𝓢(E, ℂ)) (l : ℕ) {x : E}
    (hx : c * ‖x‖ < 1) : iteratedFDeriv ℝ l (cutProduct c φ hc.ne' - φ) x = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun h => ?_
  refine (notMem_tsupport_iff_eventuallyEq.2 ?_) (tsupport_iteratedFDeriv_subset l h)
  have h1 : ∀ᶠ y in 𝓝 x, c * ‖y‖ < 1 :=
    (continuous_const.mul continuous_norm).continuousAt.eventually_lt continuousAt_const hx
  filter_upwards [h1] with y hy
  have h2 : cutProduct c φ hc.ne' y = φ y := by
    rw [cutProduct_apply, scaledCut_eq_one (by rw [norm_smul, Real.norm_of_nonneg hc.le]; exact hy.le),
      one_smul]
  change (cutProduct c φ hc.ne' - φ) y = 0
  rw [_root_.sub_apply, h2, sub_self]

/-- The constant in the estimate of the part that is cut off. -/
private noncomputable def cutConst (k l : ℕ) (φ : 𝓢(E, ℂ)) : ℝ :=
  (∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i (scaledCutMap E) *
    SchwartzMap.seminorm ℝ (k + 1) (l - i) φ) + SchwartzMap.seminorm ℝ (k + 1) l φ

private theorem cutConst_nonneg (k l : ℕ) (φ : 𝓢(E, ℂ)) : 0 ≤ cutConst k l φ :=
  add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by positivity) (apply_nonneg _ _))
    (apply_nonneg _ _)) (apply_nonneg _ _)

private theorem weighted_cutProduct_le {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (k l : ℕ) (φ : 𝓢(E, ℂ)) (x : E) :
    ‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ l (cutProduct c φ hc.ne' - φ) x‖ ≤ cutConst k l φ := by
  have h0 : iteratedFDeriv ℝ l (cutProduct c φ hc.ne' - φ) x =
      iteratedFDeriv ℝ l (fun y => scaledCut c y • φ y) x - iteratedFDeriv ℝ l φ x :=
    iteratedFDeriv_sub_apply (((contDiff_scaledCut c).smul (φ.smooth ⊤)).of_le
      (by exact_mod_cast le_top)).contDiffAt ((φ.smooth ⊤).of_le (by exact_mod_cast le_top)).contDiffAt
  rw [h0]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (SchwartzMap.le_seminorm ℝ (k + 1) l φ x)
  refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_smul_le (contDiff_scaledCut c) (φ.smooth ⊤) x
    (n := l) (by exact_mod_cast le_top)) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  calc ‖x‖ ^ (k + 1) * ((l.choose i : ℝ) * ‖iteratedFDeriv ℝ i (scaledCut c) x‖ *
        ‖iteratedFDeriv ℝ (l - i) φ x‖) =
      ((l.choose i : ℝ) * ‖iteratedFDeriv ℝ i (scaledCut c) x‖) *
        (‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (l - i) φ x‖) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_scaledCut_le hc.le hc1 i x)
        (by positivity)) (SchwartzMap.le_seminorm ℝ (k + 1) (l - i) φ x) (by positivity)
        (mul_nonneg (by positivity) (apply_nonneg _ _))

private theorem seminorm_cutProduct_sub_le {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (k l : ℕ) (φ : 𝓢(E, ℂ)) :
    SchwartzMap.seminorm ℝ k l (cutProduct c φ hc.ne' - φ) ≤ c * cutConst k l φ := by
  refine SchwartzMap.seminorm_le_bound ℝ k l _ (mul_nonneg hc.le (cutConst_nonneg k l φ)) fun x => ?_
  rcases lt_or_ge (c * ‖x‖) 1 with hx | hx
  · have h := iteratedFDeriv_sub_eq_zero hc φ l hx
    have h' : iteratedFDeriv ℝ l (⇑(cutProduct c φ hc.ne' - φ)) x = 0 := h
    rw [h', norm_zero, mul_zero]
    exact mul_nonneg hc.le (cutConst_nonneg k l φ)
  · have h1 : ‖x‖ ^ k ≤ c * ‖x‖ ^ (k + 1) := by
      calc ‖x‖ ^ k = 1 * ‖x‖ ^ k := (one_mul _).symm
        _ ≤ (c * ‖x‖) * ‖x‖ ^ k := mul_le_mul_of_nonneg_right hx (by positivity)
        _ = _ := by ring
    refine (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (weighted_cutProduct_le hc hc1 k l φ x) hc.le

private theorem scale_pos (N : ℕ) : 0 < ((N : ℝ) + 1)⁻¹ := by positivity

/-- The cutoffs of a Schwartz function converge to it. -/
private theorem tendsto_cutProduct (φ : 𝓢(E, ℂ)) :
    Tendsto (fun N : ℕ => cutProduct ((N : ℝ) + 1)⁻¹ φ (scale_pos N).ne') atTop (𝓝 φ) := by
  refine ((schwartz_withSeminorms ℝ E ℂ).tendsto_nhds _ _).2 ?_
  rintro ⟨k, l⟩ ε hε
  have h1 : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹ * cutConst k l φ) atTop (𝓝 0) := by
    have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (cutConst k l φ)
    simpa only [one_div, zero_mul] using h2
  filter_upwards [(tendsto_order.1 h1).2 ε hε] with N hN
  refine lt_of_le_of_lt ?_ hN
  exact seminorm_cutProduct_sub_le (scale_pos N) (inv_le_one_of_one_le₀ (by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith)) k l φ

/-- A continuous function on the Schwartz space that vanishes on the functions with compact support
vanishes. -/
theorem eq_zero_of_hasCompactSupport {T : 𝓢(E, ℂ) → ℂ} (hT : Continuous T)
    (h : ∀ φ : 𝓢(E, ℂ), HasCompactSupport φ → T φ = 0) (φ : 𝓢(E, ℂ)) : T φ = 0 := by
  have h1 := (hT.tendsto φ).comp (tendsto_cutProduct φ)
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun N => ?_)
  exact (h _ (hasCompactSupport_cutProduct (scale_pos N).ne' φ)).symm

end ConeMultiplier
