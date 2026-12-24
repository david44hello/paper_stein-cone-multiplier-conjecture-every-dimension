/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Many.ShellsGeTwo
public import ConeMultiplier.Many.ShellsLtTwo

/-!
# The maximal function over finitely many apertures in `D` octaves
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open OAI.Analysis.Fourier.LocalSmoothing
open ManyShells (exists_interior_bound measurable_heightSymbol coneOp_sub_interior)
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

variable {n : ℕ}

private theorem measurable_sup₂ (J : Finset ℤ) (A : Finset ℝ) {u : ℤ → ℝ → Spacetime n → ℂ}
    (hu : ∀ j a, Measurable (u j a)) : Measurable fun z => ⨆ j ∈ J, ⨆ a ∈ A, ‖u j a z‖ₑ :=
  Measurable.biSup (J : Set ℤ) J.countable_toSet fun j _ =>
    Measurable.biSup (A : Set ℝ) A.countable_toSet fun a _ => (hu j a).enorm

private theorem le_sup₂ {J : Finset ℤ} {A : Finset ℝ} (F : ℤ → ℝ → ℝ≥0∞) {j : ℤ} (hj : j ∈ J)
    {a : ℝ} (ha : a ∈ A) : F j a ≤ ⨆ j ∈ J, ⨆ a ∈ A, F j a :=
  (le_iSup₂ (f := fun a (_ : a ∈ A) => F j a) a ha).trans
    (le_iSup₂ (f := fun j (_ : j ∈ J) => ⨆ a ∈ A, F j a) j hj)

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
  calc ‖u j a z‖ₑ = ‖(u j a z - v j a z) + v j a z‖ₑ := by rw [sub_add_cancel]
    _ ≤ _ := (enorm_add_le _ _).trans (add_le_add
        (le_sup₂ (fun j a => ‖u j a z - v j a z‖ₑ) hj ha) (le_sup₂ (fun j a => ‖v j a z‖ₑ) hj ha))

private theorem half_le_rootLog (N : ℕ) : 1 / 2 ≤ rootLog N := by
  rw [rootLog]
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : Real.log 2 ≤ Real.log (2 + N) :=
    Real.log_le_log two_pos (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  linarith [Real.log_two_gt_d9]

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

/-- All shells together, `p < 2`. -/
private theorem shells_lt_two (hn : 1 ≤ n) {p : ℝ} (hp : 1 < p) (hp2 : p < 2) {lam : ℝ}
    (hlam : ((n : ℝ) + 1) * (1 / p - 1 / 2) < lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : Finset ℤ) (A : Finset ℝ), (∀ a ∈ A, a ∈ Icc (1 : ℝ) 2) →
      ∀ f : 𝓢(Spacetime n, ℂ),
      lpNorm p (fun z => ⨆ j ∈ J, ⨆ a ∈ A, ‖coneOp lam ((2 : ℝ) ^ j * a) f z -
        symbolOp (heightSymbol (interiorProfile lam) ((2 : ℝ) ^ j * a)) f z‖ₑ) volume ≤
          ENNReal.ofReal (C * rootLog J.card) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  set γ := ((n : ℝ) + 1) * (1 / p - 1 / 2) with hγ
  have hγ0 : 0 ≤ γ := by
    have : 1 / 2 ≤ 1 / p := one_div_le_one_div_of_le hp0 hp2.le
    exact mul_nonneg (by positivity) (by linarith)
  have hlam0 : 0 < lam := by linarith
  set ε := (lam - γ) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨C, hC, h⟩ := shell_lt_two hn (contDiff_positiveDyadicPower lam)
    (fun y hy => positiveDyadicPower_support hy) hp hp2 hε0
  have hsum := summable_shell_powers hε0
  have hnn : ∀ i : ℕ, 0 ≤ ((2 : ℝ) ^ (i + 2)) ^ (-ε) := fun i => by positivity
  refine ⟨C * ∑' i : ℕ, ((2 : ℝ) ^ (i + 2)) ^ (-ε), mul_nonneg hC (tsum_nonneg hnn),
    fun J A hA f => ?_⟩
  set F := eLpNorm f (ENNReal.ofReal p) volume with hF
  set L := rootLog J.card with hL
  have hL0 : 0 ≤ L := Real.sqrt_nonneg _
  -- the pairs of an octave and an aperture as one index
  have hpair : ∀ G : ℤ → ℝ → ℝ≥0∞, (⨆ q ∈ J ×ˢ A, G q.1 q.2) = ⨆ j ∈ J, ⨆ a ∈ A, G j a := fun G => by
    refine le_antisymm (iSup₂_le fun q hq => ?_) (iSup₂_le fun j hj => iSup₂_le fun a ha => ?_)
    · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hq
      exact le_sup₂ G h1 h2
    · exact le_iSup₂ (f := fun (q : ℤ × ℝ) (_ : q ∈ J ×ˢ A) => G q.1 q.2) (j, a)
        (Finset.mem_product.2 ⟨hj, ha⟩)
  set U : ℕ → ℤ × ℝ → Spacetime n → ℂ := fun i q => fun z =>
    ((((2 : ℝ) ^ (i + 2)) ^ (-lam) : ℝ) : ℂ) * symbolOp (heightSymbol
      (shellProfile (positiveDyadicPower lam) (2 ^ (i + 2))) ((2 : ℝ) ^ q.1 * q.2)) f z with hU
  have hUm : ∀ i q, Measurable (U i q) := fun i q =>
    measurable_const.mul (continuous_symbolOp _ _).measurable
  have hUi : ∀ i, lpNorm p (fun z => ⨆ q ∈ J ×ˢ A, ‖U i q z‖ₑ) volume ≤
      ENNReal.ofReal (C * L * ((2 : ℝ) ^ (i + 2)) ^ (-ε)) * F := fun i => by
    have hR : (0 : ℝ) < 2 ^ (i + 2) := by positivity
    have hR4 : (4 : ℝ) ≤ 2 ^ (i + 2) := by
      rw [pow_add]
      have : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ one_le_two
      linarith
    have h1 := h (2 ^ (i + 2)) hR4 J A hA f
    have h2 : ∀ z, (⨆ q ∈ J ×ˢ A, ‖U i q z‖ₑ) = ENNReal.ofReal (((2 : ℝ) ^ (i + 2)) ^ (-lam)) *
        ⨆ j ∈ J, ⨆ a ∈ A, ‖symbolOp (heightSymbol
          (shellProfile (positiveDyadicPower lam) (2 ^ (i + 2))) ((2 : ℝ) ^ j * a)) f z‖ₑ := fun z => by
      rw [hpair fun j a => ‖U i (j, a) z‖ₑ]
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
    (K := ENNReal.ofReal (C * (∑' i : ℕ, ((2 : ℝ) ^ (i + 2)) ^ (-ε)) * L) * F) fun N => ?_
  · refine le_trans (le_of_eq ?_) hlim
    congr 1
    funext z
    exact (hpair fun j a => ‖coneOp lam ((2 : ℝ) ^ j * a) f z -
      symbolOp (heightSymbol (interiorProfile lam) ((2 : ℝ) ^ j * a)) f z‖ₑ).symm
  · calc lpNorm p (fun z => ⨆ q ∈ J ×ˢ A, ‖∑ i ∈ Finset.range N, U i q z‖ₑ) volume
        ≤ lpNorm p (fun z => ∑ i ∈ Finset.range N, ⨆ q ∈ J ×ˢ A, ‖U i q z‖ₑ) volume := by
          refine lpNorm_mono hp0.le fun z => iSup₂_le fun q hq => (enorm_sum_le _ _).trans ?_
          exact Finset.sum_le_sum fun i _ =>
            le_iSup₂ (f := fun (q : ℤ × ℝ) (_ : q ∈ J ×ˢ A) => ‖U i q z‖ₑ) q hq
      _ ≤ ∑ i ∈ Finset.range N, lpNorm p (fun z => ⨆ q ∈ J ×ˢ A, ‖U i q z‖ₑ) volume :=
          lpNorm_sum_le hp.le _ fun i _ => (Measurable.biSup _ (J ×ˢ A).countable_toSet
            fun q _ => (hUm i q).enorm).aemeasurable
      _ ≤ ∑ i ∈ Finset.range N, ENNReal.ofReal (C * L * ((2 : ℝ) ^ (i + 2)) ^ (-ε)) * F :=
          Finset.sum_le_sum fun i _ => hUi i
      _ = ENNReal.ofReal (C * L * ∑ i ∈ Finset.range N, ((2 : ℝ) ^ (i + 2)) ^ (-ε)) * F := by
          rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ =>
            mul_nonneg (mul_nonneg hC hL0) (hnn i), ← Finset.mul_sum]
      _ ≤ _ := by
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          have h3 := hsum.sum_le_tsum (Finset.range N) fun i _ => hnn i
          calc C * L * ∑ i ∈ Finset.range N, ((2 : ℝ) ^ (i + 2)) ^ (-ε)
              ≤ C * L * ∑' i : ℕ, ((2 : ℝ) ^ (i + 2)) ^ (-ε) :=
                mul_le_mul_of_nonneg_left h3 (mul_nonneg hC hL0)
            _ = _ := by ring

/-- The upper bound in Theorem 1.2 for finitely many apertures. -/
theorem finite_upper_bound (hls : EuclideanLocalSmoothing) {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p)
    {lam : ℝ} (hlam : lamMax n p < lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : Finset ℤ) (A : Finset ℝ), (∀ a ∈ A, a ∈ Icc (1 : ℝ) 2) →
      ∀ f : 𝓢(Spacetime n, ℂ),
      lpNorm p (fun z => ⨆ j ∈ J, ⨆ a ∈ A, ‖coneOp lam ((2 : ℝ) ^ j * a) f z‖ₑ) volume ≤
        ENNReal.ofReal (C * rootLog J.card) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  obtain ⟨hc, -⟩ := exists_interior_bound lam
  obtain ⟨C₁, hC₁, h₁⟩ := interior_max (by omega : 1 ≤ n) hp (Octave.contDiff_interiorProfile lam) hc
    fun y hy => by_contra fun h => by linarith [(Octave.interiorProfile_support h).1]
  -- the shells
  have hshell : ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : Finset ℤ) (A : Finset ℝ), (∀ a ∈ A, a ∈ Icc (1 : ℝ) 2) →
      ∀ f : 𝓢(Spacetime n, ℂ),
      lpNorm p (fun z => ⨆ j ∈ J, ⨆ a ∈ A, ‖coneOp lam ((2 : ℝ) ^ j * a) f z -
        symbolOp (heightSymbol (interiorProfile lam) ((2 : ℝ) ^ j * a)) f z‖ₑ) volume ≤
          ENNReal.ofReal (C * rootLog J.card) * eLpNorm f (ENNReal.ofReal p) volume := by
    rcases lt_or_ge p 2 with h2 | h2
    · refine shells_lt_two (by omega) hp h2 ?_
      rwa [lamMax, ite_eq_right (not_le.2 h2)] at hlam
    · have hlam0 : 0 < lam := by
        rw [lamMax, ite_eq_left h2] at hlam
        exact (le_max_left _ _).trans_lt hlam
      have hoct : ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Finset ℝ, (∀ a ∈ A, a ∈ Icc (1 : ℝ) 2) →
          ∀ f : 𝓢(Spacetime n, ℂ), lpNorm p (fun z => ⨆ a ∈ A, ‖coneOp lam a f z‖ₑ) volume ≤
            ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
        rcases h2.eq_or_lt with rfl | h3
        · obtain ⟨C, hC, h⟩ := octave_bound_two (n := n) hlam0
          exact ⟨C, hC, fun A hA f => by rw [ENNReal.ofReal_ofNat]; exact h A hA f⟩
        · exact octave_bound hls hn h3 hlam
      obtain ⟨C, hC, h⟩ := shells_ge_two (by omega : 1 ≤ n) h2 hlam0 hoct
      refine ⟨2 * C, by positivity, fun J A hA f => (h J A hA f).trans ?_⟩
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      nlinarith [half_le_rootLog J.card]
  obtain ⟨C₂, hC₂, h₂⟩ := hshell
  refine ⟨C₂ + C₁, by positivity, fun J A hA f => ?_⟩
  have hL0 : 0 ≤ rootLog J.card := Real.sqrt_nonneg _
  refine (split_interior hp.le J A (v := fun j a => symbolOp (heightSymbol (interiorProfile lam)
    ((2 : ℝ) ^ j * a)) f) (fun j a => (continuous_fourierInv_any _).measurable)
    fun j a => (continuous_symbolOp _ _).measurable).trans ?_
  refine (add_le_add (h₂ J A hA f) (h₁ J A hA f)).trans (le_of_eq ?_)
  rw [← add_mul, ← ENNReal.ofReal_add (mul_nonneg hC₂ hL0) (mul_nonneg hC₁ hL0), ← add_mul]

end ConeMultiplier
