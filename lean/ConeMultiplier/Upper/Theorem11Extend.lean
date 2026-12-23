/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Div.ConeImage
public import ConeMultiplier.Upper.Theorem11Scale

/-!
# Theorem 1.1: the extension of the cone multiplier from Schwartz functions to `L^p`
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal SchwartzMap FourierTransform

variable {n : ℕ}

/-- A bound for one aperture gives the same bound for every other aperture. -/
theorem coneOp_bound_scale {lam : ℝ} (hlam : 0 ≤ lam) (p : ℝ≥0∞) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) {K : ℝ≥0∞}
    (h : ∀ f : 𝓢(Spacetime n, ℂ), eLpNorm (coneOp lam a f) p volume ≤ K * eLpNorm f p volume)
    (f : 𝓢(Spacetime n, ℂ)) : eLpNorm (coneOp lam b f) p volume ≤ K * eLpNorm f p volume := by
  have hc : 0 < b / a := div_pos hb ha
  have hab : a * (b / a) = b := mul_div_cancel₀ b ha.ne'
  obtain ⟨κ, h0, ht, hκ⟩ := exists_map_volume_eq (timeDil n (b / a) hc.ne')
  have hs0 : κ ^ (1 / p).toReal ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, h0, ht]
  have hst : κ ^ (1 / p).toReal ≠ ⊤ := by simp [ENNReal.rpow_eq_top_iff, h0, ht]
  have h1 := h (dilateTime (b / a) hc.ne' f)
  have e1 : (coneOp lam a (dilateTime (b / a) hc.ne' f)) =
      fun z => coneOp lam b f (timeDil n (b / a) hc.ne' z) := by
    funext z
    rw [← coneOp_timeDil lam a hc, hab]
  have e2 : (dilateTime (b / a) hc.ne' f : Spacetime n → ℂ) =
      fun z => f (timeDil n (b / a) hc.ne' z) := rfl
  rw [e1, e2, eLpNorm_comp_equiv _ h0 hκ (continuous_coneOp hlam b f),
    eLpNorm_comp_equiv _ h0 hκ f.continuous, mul_left_comm] at h1
  exact (ENNReal.mul_le_mul_iff_right hs0 hst).1 h1

theorem coneOp_add {lam : ℝ} (hlam : 0 ≤ lam) (a : ℝ) (f g : 𝓢(Spacetime n, ℂ)) :
    coneOp lam a (f + g) = coneOp lam a f + coneOp lam a g := by
  funext z
  have h := coneOp_sum hlam a (Finset.univ : Finset (Fin 2)) (fun _ => (1 : ℂ)) ![f, g] z
  simpa [Fin.sum_univ_two] using h

theorem coneOp_smul {lam : ℝ} (hlam : 0 ≤ lam) (a : ℝ) (c : ℂ) (f : 𝓢(Spacetime n, ℂ)) :
    coneOp lam a (c • f) = c • coneOp lam a f := by
  funext z
  have h := coneOp_sum hlam a (Finset.univ : Finset (Fin 1)) (fun _ => c) ![f] z
  simpa using h

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem ofReal_norm_Lp_eq {u : Lp ℂ p (volume : Measure (Spacetime n))} {g : Spacetime n → ℂ}
    (h : u =ᵐ[volume] g) : ENNReal.ofReal ‖u‖ = eLpNorm g p volume := by
  rw [ofReal_norm, Lp.enorm_def, eLpNorm_congr_ae h]

/-- The norm of an extension is at most the bound on Schwartz functions. -/
theorem opNorm_coneExtension_le (hp : p ≠ ⊤) {lam a K : ℝ} (hK : 0 ≤ K)
    (h : ∀ f : 𝓢(Spacetime n, ℂ),
      eLpNorm (coneOp lam a f) p volume ≤ ENNReal.ofReal K * eLpNorm f p volume)
    {T : Lp ℂ p (volume : Measure (Spacetime n)) →L[ℂ] Lp ℂ p (volume : Measure (Spacetime n))}
    (hT : ∀ f : 𝓢(Spacetime n, ℂ), T (f.toLp p volume) =ᵐ[volume] coneOp lam a f) : ‖T‖ ≤ K := by
  refine T.opNorm_le_bound hK fun u => ?_
  refine (SchwartzMap.denseRange_toLpCLM (E := Spacetime n) (F := ℂ) (μ := volume) hp).induction_on
    u (isClosed_le (by fun_prop) (by fun_prop)) fun f => ?_
  change ‖T (f.toLp p volume)‖ ≤ K * ‖f.toLp p volume‖
  refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK (norm_nonneg _))).1 ?_
  rw [ENNReal.ofReal_mul hK, ofReal_norm_Lp_eq (hT f), ofReal_norm_Lp_eq (f.coeFn_toLp p volume)]
  exact h f

/-- An extension bounds the cone multiplier on Schwartz functions by its norm. -/
theorem coneOp_bound_of_extension {lam a : ℝ}
    {T : Lp ℂ p (volume : Measure (Spacetime n)) →L[ℂ] Lp ℂ p (volume : Measure (Spacetime n))}
    (hT : ∀ f : 𝓢(Spacetime n, ℂ), T (f.toLp p volume) =ᵐ[volume] coneOp lam a f)
    (f : 𝓢(Spacetime n, ℂ)) :
    eLpNorm (coneOp lam a f) p volume ≤ ENNReal.ofReal ‖T‖ * eLpNorm f p volume := by
  have h := ENNReal.ofReal_le_ofReal (T.le_opNorm (f.toLp p volume))
  rwa [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm_Lp_eq (hT f),
    ofReal_norm_Lp_eq (f.coeFn_toLp p volume)] at h

/-- A bound on Schwartz functions gives a bounded operator on `L^p`. -/
theorem exists_coneExtension (hp : p ≠ ⊤) {lam : ℝ} (hlam : 0 ≤ lam) {a K : ℝ}
    (h : ∀ f : 𝓢(Spacetime n, ℂ),
      eLpNorm (coneOp lam a f) p volume ≤ ENNReal.ofReal K * eLpNorm f p volume) :
    ∃ T : Lp ℂ p (volume : Measure (Spacetime n)) →L[ℂ] Lp ℂ p (volume : Measure (Spacetime n)),
      ∀ f : 𝓢(Spacetime n, ℂ), T (f.toLp p volume) =ᵐ[volume] coneOp lam a f := by
  have hm : ∀ f : 𝓢(Spacetime n, ℂ), MemLp (coneOp lam a f) p volume := fun f =>
    (h f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp p volume).eLpNorm_lt_top)
  let S : 𝓢(Spacetime n, ℂ) →ₗ[ℂ] Lp ℂ p (volume : Measure (Spacetime n)) :=
    { toFun := fun f => (hm f).toLp (coneOp lam a f)
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun z => by rw [coneOp_add hlam])
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun z => by rw [coneOp_smul hlam]) }
  let e : 𝓢(Spacetime n, ℂ) →ₗ[ℂ] Lp ℂ p (volume : Measure (Spacetime n)) :=
    (SchwartzMap.toLpCLM ℂ ℂ p volume).toLinearMap
  have hd : DenseRange e :=
    SchwartzMap.denseRange_toLpCLM (E := Spacetime n) (F := ℂ) (μ := volume) hp
  have hb : ∀ f, ‖S f‖ ≤ max K 0 * ‖e f‖ := by
    intro f
    change ‖(hm f).toLp (coneOp lam a f)‖ ≤ max K 0 * ‖f.toLp p volume‖
    refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (le_max_right _ _) (norm_nonneg _))).1 ?_
    rw [ENNReal.ofReal_mul (le_max_right _ _), ofReal_norm_Lp_eq (hm f).coeFn_toLp,
      ofReal_norm_Lp_eq (f.coeFn_toLp p volume)]
    exact (h f).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)
  refine ⟨S.extendOfNorm e, fun f => ?_⟩
  have h1 : S.extendOfNorm e (f.toLp p volume) = (hm f).toLp (coneOp lam a f) :=
    LinearMap.extendOfNorm_eq hd ⟨_, hb⟩ f
  rw [h1]
  exact (hm f).coeFn_toLp

end ConeMultiplier
