/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Div.Theorem14
public import ConeMultiplier.Div.WeakLower

/-!
# Conjecture 1 of Chen, He, Li and Yan is false

Both parts of the conjecture fail for every order `λ > 0`: the convergence `T_a^λ f → f` almost
everywhere as `a → ∞`, and the bound for the maximal operator over all apertures.
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal SchwartzMap FourierTransform

variable {n : ℕ}

/-- The image under the cone multiplier of `L²` is unique up to equality almost everywhere. -/
theorem IsConeImage.ae_eq {lam a : ℝ} {f u v : Spacetime n → ℂ} (hu : IsConeImage lam a f u)
    (hv : IsConeImage lam a f v) : u =ᵐ[volume] v := by
  obtain ⟨hf, hu2, hu3⟩ := hu
  obtain ⟨_, hv2, hv3⟩ := hv
  have h1 : (𝓕 (hu2.toLp u) : Lp ℂ 2 (volume : Measure (Spacetime n))) = 𝓕 (hv2.toLp v) :=
    Lp.ext (hu3.trans hv3.symm)
  have h2 : hu2.toLp u = hv2.toLp v :=
    (Lp.fourierTransformₗᵢ (Spacetime n) ℂ).injective h1
  exact (MemLp.toLp_eq_toLp_iff hu2 hv2).1 h2

theorem octaveCount_Ioi : octaveCount (Ioi 0) = ⊤ := by
  have h1 : {j : ℤ | (Ioi (0 : ℝ) ∩ Ico ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1))).Nonempty} = univ :=
    eq_univ_of_forall fun j => ⟨(2 : ℝ) ^ j, zpow_pos two_pos j, le_rfl,
      zpow_lt_zpow_right₀ one_lt_two (lt_add_one j)⟩
  rw [octaveCount, h1, Set.encard_univ, ENat.card_eq_top_of_infinite]

/-- There is one continuous real function `f`, which lies in every `L^p`, such that for every order
`λ > 0` the functions `T_a^λ f` do not converge to `f` as `a → ∞` at almost every point. Here
`v a` is an arbitrary choice of the function `T_a^λ f ∈ L²` for each `a`. -/
theorem no_ae_convergence (hn : 1 ≤ n) :
    ∃ f : Spacetime n → ℝ, Continuous f ∧
      (∀ p : ℝ≥0∞, MemLp (fun z => (f z : ℂ)) p) ∧
      ∀ lam : ℝ, 0 < lam → ∀ v : ℝ → Spacetime n → ℂ,
        (∀ a, 0 < a → IsConeImage lam a (fun z => (f z : ℂ)) (v a)) →
        ∀ᵐ z, ¬ Tendsto (fun a => v a z) atTop (𝓝 (f z : ℂ)) := by
  have hlim : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  obtain ⟨η, -, hη⟩ := universal_divergence hn
  obtain ⟨f, hfc, hfe, u, hu, hdiv⟩ :=
    hη (fun k : ℕ => (k : ℝ) + 1) (fun k => by positivity) (Or.inl hlim)
  refine ⟨f, hfc, fun p => ?_, fun lam hlam v hv => ?_⟩
  · refine (η.memLp p volume).of_le
      (Complex.continuous_ofReal.comp hfc).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hfe z
  · have h1 : ∀ᵐ z, ∀ k : ℕ, v ((k : ℝ) + 1) z = (u ((k : ℝ) + 1) lam z : ℂ) :=
      ae_all_iff.2 fun k => (hv _ (by positivity)).ae_eq (hu _ lam (by positivity) hlam).2
    filter_upwards [h1, hdiv] with z h2 h3 h4
    have h5 := (h4.comp hlim).norm
    have h6 := h5.eventually (gt_mem_nhds (lt_add_one ‖(f z : ℂ)‖))
    obtain ⟨k, h7, h8⟩ := ((h3.2 lam hlam (‖(f z : ℂ)‖ + 1)).and_eventually h6).exists
    simp only [Function.comp_apply, h2, Complex.norm_real, Real.norm_eq_abs] at h7 h8
    exact lt_asymm h7 h8

/-- The maximal operator over all apertures is not bounded from `L^p` to weak `L^p`. -/
theorem maxNormWeak_Ioi (hn : 1 ≤ n) {p : ℝ} (hp : 1 ≤ p) {lam : ℝ} (hlam : 0 < lam) :
    maxNormWeak n p lam (Ioi 0) = ⊤ := by
  obtain ⟨c, hc, h⟩ := weak_lower_bound hn hp hlam
  have h1 := h (Ioi 0) nonempty_Ioi le_rfl
  rw [octaveCount_Ioi, entropyGrowth, ite_eq_left rfl,
    ENNReal.mul_top (ENNReal.coe_ne_zero.2 hc.ne')] at h1
  exact top_le_iff.1 h1

end ConeMultiplier
