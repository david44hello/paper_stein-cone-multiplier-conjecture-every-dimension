/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Core
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chang--Wilson--Wolff Sub-Gaussian Supermartingale & `L^p` Absorption Engine (§3.2, Lemma 3.2)

Unconditional pure-Mathlib `v4.35.0` proofs for:
1. `cww_subgaussian_supermartingale_good_lambda`: `cosh x ≤ exp(x²/2)` and the exact one-sided
   and two-sided discrete binary-tree exponential supermartingale good-`λ` bounds (`≤ 2 exp(-1/(8 ε²)) · 2^n`).
2. `cww_lp_absorption_and_haar_decay`: exact `L^p` good-`λ` absorption, explicit `√(log(2 + H₀))`
   choice of `ε`, and exponential-decay discrete scale kernel sum `≤ 2 / (1 - 2^{-η})`.
-/

@[expose] public section

namespace ConeMultiplier

open scoped BigOperators Classical

/-! ### Private Helpers for Sub-Gaussianity and Discrete Binary-Tree Supermartingale -/

private lemma cosh_le_exp_half_sq_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  have hcosh_pos : ∀ t : ℝ, 0 < Real.cosh t := Real.cosh_pos
  let g : ℝ → ℝ := fun t => t - Real.sinh t / Real.cosh t
  let f : ℝ → ℝ := fun t => t ^ 2 / 2 - Real.log (Real.cosh t)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (1 - 1 / Real.cosh t ^ 2) t := by
    intro t
    have hsc : HasDerivAt (fun s => Real.sinh s / Real.cosh s)
        ((Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t) / Real.cosh t ^ 2) t :=
      (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (ne_of_gt (hcosh_pos t))
    have hnum : Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t = 1 := by
      have h := Real.cosh_sq_sub_sinh_sq t
      linarith [sq (Real.cosh t), sq (Real.sinh t)]
    rw [hnum] at hsc
    exact (hasDerivAt_id t).sub hsc
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr fun t => (hg_deriv t).continuousAt).continuousOn
    · exact fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hg_deriv t).deriv]
      have h1 : 1 ≤ Real.cosh t := Real.one_le_cosh t
      have h2 : 1 ≤ Real.cosh t ^ 2 := by nlinarith
      have hdiv : 1 / Real.cosh t ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr h2
      linarith
  have hg_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ g t := by
    intro t ht
    have h0 : g 0 = 0 := by simp [g]
    rw [← h0]
    exact hg_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (g t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      have h := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      simpa using h
    have h2 : HasDerivAt (fun s : ℝ => Real.log (Real.cosh s)) (Real.sinh t / Real.cosh t) t :=
      (Real.hasDerivAt_cosh t).log (ne_of_gt (hcosh_pos t))
    exact h1.sub h2
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr fun t => (hf_deriv t).continuousAt).continuousOn
    · exact fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hf_deriv t).deriv]
      exact hg_nonneg t (le_of_lt (by simpa [interior_Ici] using ht))
  have hf_nonneg : 0 ≤ f x := by
    have h0 : f 0 = 0 := by simp [f]
    rw [← h0]
    exact hf_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  have hlog : Real.log (Real.cosh x) ≤ x ^ 2 / 2 := by
    dsimp [f] at hf_nonneg
    linarith
  have hexp := Real.exp_le_exp.mpr hlog
  rwa [Real.exp_log (hcosh_pos x)] at hexp

private lemma cosh_le_exp_half_sq (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  by_cases hx : 0 ≤ x
  · exact cosh_le_exp_half_sq_nonneg hx
  · have hnx : 0 ≤ -x := by linarith
    have h := cosh_le_exp_half_sq_nonneg hnx
    simpa [Real.cosh_neg] using h

private def hitBefore {n : ℕ} (u : (k : Fin n) → (Fin k → Bool) → ℝ) (α : ℝ)
    (j : ℕ) (ω : Fin n → Bool) : Prop :=
  ∃ i : ℕ, i ≤ j ∧ α / 2 ≤ martM u ω i

private noncomputable def expSuperMart {n : ℕ} (u : (k : Fin n) → (Fin k → Bool) → ℝ)
    (α θ : ℝ) : ℕ → (Fin n → Bool) → ℝ
  | 0, _ => 1
  | j + 1, ω =>
    if h : j < n then
      if hitBefore u α j ω then expSuperMart u α θ j ω
      else expSuperMart u α θ j ω *
        Real.exp (θ * boolSignR (ω ⟨j, h⟩) * u ⟨j, h⟩ (prefixFin ⟨j, h⟩ ω) -
          θ ^ 2 / 2 * (u ⟨j, h⟩ (prefixFin ⟨j, h⟩ ω)) ^ 2)
    else expSuperMart u α θ j ω

private lemma expSuperMart_nonneg {n : ℕ} (u : (k : Fin n) → (Fin k → Bool) → ℝ) (α θ : ℝ) :
    ∀ j ω, 0 ≤ expSuperMart u α θ j ω := by
  intro j
  induction j with
  | zero => intro _; simp [expSuperMart]
  | succ j ih =>
    intro ω
    dsimp only [expSuperMart]
    split_ifs
    · exact ih ω
    · exact mul_nonneg (ih ω) (le_of_lt (Real.exp_pos _))
    · exact ih ω

private lemma prefixFin_update_of_le {n : ℕ} (k j : Fin n) (h : (k : ℕ) ≤ (j : ℕ))
    (ω : Fin n → Bool) (b : Bool) :
    prefixFin k (Function.update ω j b) = prefixFin k ω := by
  funext i
  simp only [prefixFin]
  have hne : (⟨i.1, Nat.lt_trans i.2 k.2⟩ : Fin n) ≠ j := by
    intro heq
    have := congrArg Fin.val heq
    dsimp at this
    omega
  exact Function.update_of_ne hne b ω

private lemma martM_update_of_le {n : ℕ} (u : (k : Fin n) → (Fin k → Bool) → ℝ)
    (i : ℕ) (j : Fin n) (hij : i ≤ (j : ℕ)) (ω : Fin n → Bool) (b : Bool) :
    martM u (Function.update ω j b) i = martM u ω i := by
  simp only [martM]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  by_cases hki : (k : ℕ) < i
  · have hkj : k ≠ j := by
      intro heq; subst heq; omega
    have hkle : (k : ℕ) ≤ (j : ℕ) := by omega
    simp only [hki, ↓reduceIte, Function.update_of_ne hkj, prefixFin_update_of_le k j hkle]
  · simp only [hki, ↓reduceIte]

private lemma hitBefore_update_of_le {n : ℕ} (u : (k : Fin n) → (Fin k → Bool) → ℝ) (α : ℝ)
    (m : ℕ) (j : Fin n) (hmj : m ≤ (j : ℕ)) (ω : Fin n → Bool) (b : Bool) :
    hitBefore u α m (Function.update ω j b) ↔ hitBefore u α m ω := by
  simp only [hitBefore]
  constructor <;> rintro ⟨i, him, hi⟩ <;> refine ⟨i, him, ?_⟩
  · rwa [martM_update_of_le u i j (le_trans him hmj)] at hi
  · rwa [martM_update_of_le u i j (le_trans him hmj)]

private lemma expSuperMart_update_of_le {n : ℕ} (u : (k : Fin n) → (Fin k → Bool) → ℝ) (α θ : ℝ) :
    ∀ (m : ℕ) (j : Fin n), m ≤ (j : ℕ) → ∀ (ω : Fin n → Bool) (b : Bool),
      expSuperMart u α θ m (Function.update ω j b) = expSuperMart u α θ m ω := by
  intro m
  induction m with
  | zero => intro _ _ _ _; rfl
  | succ m ih =>
    intro j hmj ω b
    dsimp only [expSuperMart]
    by_cases h1 : m < n
    · simp only [h1, ↓reduceDIte, hitBefore_update_of_le u α m j (by omega) ω b]
      by_cases hhit : hitBefore u α m ω
      · simp only [hhit, ↓reduceIte]
        exact ih j (by omega) ω b
      · simp only [hhit, ↓reduceIte]
        have hne : (⟨m, h1⟩ : Fin n) ≠ j := by
          intro heq; have := congrArg Fin.val heq; dsimp at this; omega
        rw [ih j (by omega) ω b, Function.update_of_ne hne,
          prefixFin_update_of_le ⟨m, h1⟩ j (by dsimp; omega)]
    · simp only [h1, ↓reduceDIte]
      exact ih j (by omega) ω b

private lemma expSuperMart_sum_step {n : ℕ} (u : (k : Fin n) → (Fin k → Bool) → ℝ)
    (α θ : ℝ) (j : ℕ) :
    (∑ ω : Fin n → Bool, expSuperMart u α θ (j + 1) ω) ≤
      ∑ ω : Fin n → Bool, expSuperMart u α θ j ω := by
  by_cases hj : j < n
  · let jFin : Fin n := ⟨j, hj⟩
    let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun ω => Function.update ω jFin (!ω jFin)
        invFun := fun ω => Function.update ω jFin (!ω jFin)
        left_inv := fun ω => by
          funext i
          by_cases hi : i = jFin
          · subst hi; simp
          · simp [Function.update_of_ne hi]
        right_inv := fun ω => by
          funext i
          by_cases hi : i = jFin
          · subst hi; simp
          · simp [Function.update_of_ne hi] }
    have hsum_flip : ∀ g : (Fin n → Bool) → ℝ,
        ∑ ω : Fin n → Bool, g (flip ω) = ∑ ω : Fin n → Bool, g ω :=
      fun g => Equiv.sum_comp flip g
    have hpair : ∀ ω : Fin n → Bool,
        expSuperMart u α θ (j + 1) ω + expSuperMart u α θ (j + 1) (flip ω) ≤
          expSuperMart u α θ j ω + expSuperMart u α θ j (flip ω) := by
      intro ω
      have hYeq : expSuperMart u α θ j (flip ω) = expSuperMart u α θ j ω :=
        expSuperMart_update_of_le u α θ j jFin le_rfl ω (!ω jFin)
      have hhit : hitBefore u α j (flip ω) ↔ hitBefore u α j ω :=
        hitBefore_update_of_le u α j jFin le_rfl ω (!ω jFin)
      have hpref : prefixFin ⟨j, hj⟩ (flip ω) = prefixFin ⟨j, hj⟩ ω :=
        prefixFin_update_of_le jFin jFin le_rfl ω (!ω jFin)
      have hflip_val : (flip ω) ⟨j, hj⟩ = !(ω ⟨j, hj⟩) := by simp [flip, jFin]
      dsimp only [expSuperMart]
      simp only [hj, ↓reduceDIte, hhit, hYeq, hpref, hflip_val]
      by_cases h : hitBefore u α j ω
      · simp only [h, ↓reduceIte, le_refl]
      · simp only [h, ↓reduceIte]
        set y := expSuperMart u α θ j ω
        set v := u ⟨j, hj⟩ (prefixFin ⟨j, hj⟩ ω)
        have hy : 0 ≤ y := expSuperMart_nonneg u α θ j ω
        have hstep_sum :
            Real.exp (θ * boolSignR (ω ⟨j, hj⟩) * v - θ ^ 2 / 2 * v ^ 2) +
            Real.exp (θ * boolSignR (!(ω ⟨j, hj⟩)) * v - θ ^ 2 / 2 * v ^ 2) ≤ 2 := by
          have hcosh_eq :
              Real.exp (θ * boolSignR (ω ⟨j, hj⟩) * v - θ ^ 2 / 2 * v ^ 2) +
              Real.exp (θ * boolSignR (!(ω ⟨j, hj⟩)) * v - θ ^ 2 / 2 * v ^ 2) =
              2 * Real.cosh (θ * v) * Real.exp (-(θ * v) ^ 2 / 2) := by
            cases ω ⟨j, hj⟩ <;> simp only [boolSignR, Bool.not_false, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte, Real.cosh_eq]
            · rw [sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add]
              have h1 : -(θ ^ 2 / 2 * v ^ 2) = -(θ * v) ^ 2 / 2 := by ring
              have h2 : θ * (-1) * v = -(θ * v) := by ring
              have h3 : θ * 1 * v = θ * v := by ring
              rw [h1, h2, h3]; ring
            · rw [sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add]
              have h1 : -(θ ^ 2 / 2 * v ^ 2) = -(θ * v) ^ 2 / 2 := by ring
              have h2 : θ * (-1) * v = -(θ * v) := by ring
              have h3 : θ * 1 * v = θ * v := by ring
              rw [h1, h2, h3]; ring
          rw [hcosh_eq]
          have hsub : Real.cosh (θ * v) ≤ Real.exp ((θ * v) ^ 2 / 2) :=
            cosh_le_exp_half_sq (θ * v)
          have hmul : Real.cosh (θ * v) * Real.exp (-(θ * v) ^ 2 / 2) ≤ 1 := by
            calc
              Real.cosh (θ * v) * Real.exp (-(θ * v) ^ 2 / 2)
                  ≤ Real.exp ((θ * v) ^ 2 / 2) * Real.exp (-(θ * v) ^ 2 / 2) :=
                    mul_le_mul_of_nonneg_right hsub (le_of_lt (Real.exp_pos _))
              _ = Real.exp ((θ * v) ^ 2 / 2 + -(θ * v) ^ 2 / 2) := (Real.exp_add _ _).symm
              _ = 1 := by ring_nf; exact Real.exp_zero
          linarith
        calc
          y * Real.exp (θ * boolSignR (ω ⟨j, hj⟩) * v - θ ^ 2 / 2 * v ^ 2) +
              y * Real.exp (θ * boolSignR (!(ω ⟨j, hj⟩)) * v - θ ^ 2 / 2 * v ^ 2)
              = y * (Real.exp (θ * boolSignR (ω ⟨j, hj⟩) * v - θ ^ 2 / 2 * v ^ 2) +
                  Real.exp (θ * boolSignR (!(ω ⟨j, hj⟩)) * v - θ ^ 2 / 2 * v ^ 2)) := by ring
          _ ≤ y * 2 := mul_le_mul_of_nonneg_left hstep_sum hy
          _ = y + y := by ring
    have htot := Finset.sum_le_sum (s := Finset.univ) (fun ω _ => hpair ω)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_flip, hsum_flip] at htot
    linarith
  · refine le_of_eq (Finset.sum_congr rfl fun ω _ => ?_)
    simp [expSuperMart, hj]

private lemma expSuperMart_sum_le {n : ℕ} (u : (k : Fin n) → (Fin k → Bool) → ℝ)
    (α θ : ℝ) (j : ℕ) :
    (∑ ω : Fin n → Bool, expSuperMart u α θ j ω) ≤ (2 : ℝ) ^ n := by
  induction j with
  | zero =>
    simp [expSuperMart, Fintype.card_bool, Fintype.card_fin]
  | succ j ih =>
    exact le_trans (expSuperMart_sum_step u α θ j) ih

private lemma martM_succ {n : ℕ} (u : (k : Fin n) → (Fin k → Bool) → ℝ)
    (ω : Fin n → Bool) (j : ℕ) (hj : j < n) :
    martM u ω (j + 1) = martM u ω j + boolSignR (ω ⟨j, hj⟩) * u ⟨j, hj⟩ (prefixFin ⟨j, hj⟩ ω) := by
  simp only [martM]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin n))]
  have hlt : (⟨j, hj⟩ : Fin n).1 < j + 1 := Nat.lt_succ_self j
  simp only [hlt, ↓reduceIte]
  rw [add_comm]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin n))]
  simp only [lt_irrefl, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hne : k.1 ≠ j := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
  have hiff : (k.1 < j + 1) ↔ (k.1 < j) := by omega
  simp only [hiff]

private lemma quadV_succ {n : ℕ} (u : (k : Fin n) → (Fin k → Bool) → ℝ)
    (ω : Fin n → Bool) (j : ℕ) (hj : j < n) :
    quadV u ω (j + 1) = quadV u ω j + (u ⟨j, hj⟩ (prefixFin ⟨j, hj⟩ ω)) ^ 2 := by
  simp only [quadV]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin n))]
  have hlt : (⟨j, hj⟩ : Fin n).1 < j + 1 := Nat.lt_succ_self j
  simp only [hlt, ↓reduceIte]
  rw [add_comm]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin n))]
  simp only [lt_irrefl, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hne : k.1 ≠ j := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
  have hiff : (k.1 < j + 1) ↔ (k.1 < j) := by omega
  simp only [hiff]

private lemma quadV_mono {n : ℕ} (u : (k : Fin n) → (Fin k → Bool) → ℝ)
    (ω : Fin n → Bool) {j1 j2 : ℕ} (h : j1 ≤ j2) :
    quadV u ω j1 ≤ quadV u ω j2 := by
  simp only [quadV]
  refine Finset.sum_le_sum (fun k _ => ?_)
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · exact sq_nonneg _
  · exact le_rfl

private lemma expSuperMart_eq_exp_of_not_hit {n : ℕ} (u : (k : Fin n) → (Fin k → Bool) → ℝ)
    (α θ : ℝ) (ω : Fin n → Bool) :
    ∀ j : ℕ, j ≤ n → (∀ i : ℕ, i < j → ¬ α / 2 ≤ martM u ω i) →
      expSuperMart u α θ j ω = Real.exp (θ * martM u ω j - θ ^ 2 / 2 * quadV u ω j) := by
  intro j
  induction j with
  | zero =>
    intro _ _
    simp [expSuperMart, martM, quadV]
  | succ j ih =>
    intro hj hnot
    have hlt : j < n := Nat.lt_of_succ_le hj
    have hnhit : ¬ hitBefore u α j ω := by
      rintro ⟨i, hij, hi⟩
      exact hnot i (Nat.lt_succ_of_le hij) hi
    have hprev : expSuperMart u α θ j ω = Real.exp (θ * martM u ω j - θ ^ 2 / 2 * quadV u ω j) :=
      ih (Nat.le_of_succ_le hj) (fun i hi => hnot i (Nat.lt_succ_of_lt hi))
    simp only [expSuperMart, hlt, ↓reduceDIte, hnhit, ↓reduceIte, hprev, ← Real.exp_add,
      martM_succ u ω j hlt, quadV_succ u ω j hlt]
    congr 1
    ring

private lemma expSuperMart_const_after_hit {n : ℕ} (u : (k : Fin n) → (Fin k → Bool) → ℝ)
    (α θ : ℝ) (ω : Fin n → Bool) {j0 : ℕ} (hhit : hitBefore u α j0 ω) :
    ∀ j : ℕ, j0 ≤ j → expSuperMart u α θ j ω = expSuperMart u α θ j0 ω := by
  intro j hle
  induction j with
  | zero =>
    have h0 : j0 = 0 := Nat.eq_zero_of_le_zero hle
    rw [h0]
  | succ j ih =>
    by_cases heq : j0 = j + 1
    · rw [heq]
    · have hle' : j0 ≤ j := by omega
      have hhitj : hitBefore u α j ω := by
        rcases hhit with ⟨i, hi0, hi⟩
        exact ⟨i, le_trans hi0 hle', hi⟩
      have hstep : expSuperMart u α θ (j + 1) ω = expSuperMart u α θ j ω := by
        dsimp only [expSuperMart]
        by_cases h1 : j < n
        · simp only [h1, ↓reduceDIte, hhitj, ↓reduceIte]
        · simp only [h1, ↓reduceDIte]
      rw [hstep, ih hle']

private lemma one_sided_good_lambda (n : ℕ) (u : (k : Fin n) → (Fin k → Bool) → ℝ)
    (α ε : ℝ) (hα : 0 < α) (hε : 0 < ε) :
    ((Finset.univ.filter fun ω : Fin n → Bool =>
      (∃ j : Fin (n + 1), α / 2 ≤ martM u ω j) ∧ quadV u ω n ≤ (ε * α) ^ 2).card : ℝ) ≤
      Real.exp (-(1 / (8 * ε ^ 2))) * ((2 : ℝ) ^ n) := by
  set θ : ℝ := 1 / (2 * ε ^ 2 * α)
  have hθ : 0 < θ := by positivity
  let E : Finset (Fin n → Bool) :=
    Finset.univ.filter fun ω : Fin n → Bool =>
      (∃ j : Fin (n + 1), α / 2 ≤ martM u ω j) ∧ quadV u ω n ≤ (ε * α) ^ 2
  have hlow : ∀ ω ∈ E, Real.exp (1 / (8 * ε ^ 2)) ≤ expSuperMart u α θ n ω := by
    intro ω hω
    rcases (Finset.mem_filter.mp hω).2 with ⟨⟨j, hj⟩, hV⟩
    have hex : ∃ k : ℕ, α / 2 ≤ martM u ω k := ⟨j.1, hj⟩
    let j0 : ℕ := Nat.find hex
    have hj0_ge : α / 2 ≤ martM u ω j0 := Nat.find_spec hex
    have hj0_le : j0 ≤ j.1 := Nat.find_min' hex hj
    have hj0_len : j0 ≤ n := le_trans hj0_le (Nat.le_of_lt_succ j.2)
    have hnot : ∀ i : ℕ, i < j0 → ¬ α / 2 ≤ martM u ω i := fun i hi => Nat.find_min hex hi
    have hhit : hitBefore u α j0 ω := ⟨j0, le_rfl, hj0_ge⟩
    have hval : expSuperMart u α θ n ω =
        Real.exp (θ * martM u ω j0 - θ ^ 2 / 2 * quadV u ω j0) := by
      rw [expSuperMart_const_after_hit u α θ ω hhit n hj0_len,
        expSuperMart_eq_exp_of_not_hit u α θ ω j0 hj0_len hnot]
    rw [hval]
    apply Real.exp_le_exp.mpr
    have hVj0 : quadV u ω j0 ≤ (ε * α) ^ 2 := le_trans (quadV_mono u ω hj0_len) hV
    have h1 : θ * (α / 2) ≤ θ * martM u ω j0 := mul_le_mul_of_nonneg_left hj0_ge (le_of_lt hθ)
    have h2 : θ ^ 2 / 2 * quadV u ω j0 ≤ θ ^ 2 / 2 * (ε * α) ^ 2 :=
      mul_le_mul_of_nonneg_left hVj0 (by positivity)
    have hcalc : θ * (α / 2) - θ ^ 2 / 2 * (ε * α) ^ 2 = 1 / (8 * ε ^ 2) := by
      dsimp [θ]
      field_simp [ne_of_gt hα, ne_of_gt hε]
      ring
    linarith
  have hsum_le : (E.card : ℝ) * Real.exp (1 / (8 * ε ^ 2)) ≤ (2 : ℝ) ^ n := by
    calc
      (E.card : ℝ) * Real.exp (1 / (8 * ε ^ 2))
          = ∑ _ω ∈ E, Real.exp (1 / (8 * ε ^ 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ω ∈ E, expSuperMart u α θ n ω := Finset.sum_le_sum (fun ω hω => hlow ω hω)
      _ ≤ ∑ ω : Fin n → Bool, expSuperMart u α θ n ω :=
        Finset.sum_le_univ_sum_of_nonneg (fun ω => expSuperMart_nonneg u α θ n ω)
      _ ≤ (2 : ℝ) ^ n := expSuperMart_sum_le u α θ n
  have hexp_pos : 0 < Real.exp (1 / (8 * ε ^ 2)) := Real.exp_pos _
  have h1 := mul_le_mul_of_nonneg_left hsum_le (le_of_lt (Real.exp_pos (-(1 / (8 * ε ^ 2)))))
  have hcancel : Real.exp (-(1 / (8 * ε ^ 2))) * ((E.card : ℝ) * Real.exp (1 / (8 * ε ^ 2))) =
      (E.card : ℝ) := by
    rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rwa [hcancel] at h1

/-! ### Public Theorems (Verbatim `Challenge.lean` Signatures) -/

/-- Section 3.2, Lemma 3.2 core (Chang--Wilson--Wolff Sub-Gaussian Supermartingale & Good-`λ` Bound). -/
theorem cww_subgaussian_supermartingale_good_lambda :
    (∀ x : ℝ, Real.cosh x ≤ Real.exp (x ^ 2 / 2)) ∧
    (∀ (n : ℕ) (u : (k : Fin n) → (Fin k → Bool) → ℝ) (α ε : ℝ), 0 < α → 0 < ε →
      ((Finset.univ.filter fun ω : Fin n → Bool =>
        (∃ j : Fin (n + 1), α / 2 ≤ martM u ω j) ∧ quadV u ω n ≤ (ε * α) ^ 2).card : ℝ) ≤
        Real.exp (-(1 / (8 * ε ^ 2))) * ((2 : ℝ) ^ n)) ∧
    (∀ (n : ℕ) (u : (k : Fin n) → (Fin k → Bool) → ℝ) (α ε : ℝ), 0 < α → 0 < ε →
      ((Finset.univ.filter fun ω : Fin n → Bool =>
        (∃ j : Fin (n + 1), α / 2 ≤ |martM u ω j|) ∧ quadV u ω n ≤ (ε * α) ^ 2).card : ℝ) ≤
        2 * Real.exp (-(1 / (8 * ε ^ 2))) * ((2 : ℝ) ^ n)) := by
  refine ⟨cosh_le_exp_half_sq, one_sided_good_lambda, ?_⟩
  intro n u α ε hα hε
  let negU : (k : Fin n) → (Fin k → Bool) → ℝ := fun k p => -u k p
  have hmart_neg : ∀ ω j, martM negU ω j = -martM u ω j := by
    intro ω j
    simp only [martM, negU, mul_neg, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    split_ifs <;> ring
  have hquad_neg : ∀ ω j, quadV negU ω j = quadV u ω j := by
    intro ω j
    simp only [quadV, negU, neg_sq]
  let E := Finset.univ.filter fun ω : Fin n → Bool =>
    (∃ j : Fin (n + 1), α / 2 ≤ |martM u ω j|) ∧ quadV u ω n ≤ (ε * α) ^ 2
  let E1 := Finset.univ.filter fun ω : Fin n → Bool =>
    (∃ j : Fin (n + 1), α / 2 ≤ martM u ω j) ∧ quadV u ω n ≤ (ε * α) ^ 2
  let E2 := Finset.univ.filter fun ω : Fin n → Bool =>
    (∃ j : Fin (n + 1), α / 2 ≤ martM negU ω j) ∧ quadV negU ω n ≤ (ε * α) ^ 2
  have hsub : E ⊆ E1 ∪ E2 := by
    intro ω hω
    rcases (Finset.mem_filter.mp hω).2 with ⟨⟨j, hj⟩, hV⟩
    rw [Finset.mem_union]
    rcases le_abs.mp hj with hpos | hneg
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, ⟨j, hpos⟩, hV⟩)
    · refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, ?_, ?_⟩)
      · exact ⟨j, by rw [hmart_neg]; exact hneg⟩
      · rwa [hquad_neg]
  have hcard : (E.card : ℝ) ≤ (E1.card : ℝ) + (E2.card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le E1 E2)
  have hb1 := one_sided_good_lambda n u α ε hα hε
  have hb2 := one_sided_good_lambda n negU α ε hα hε
  linarith

/-- Section 3.2, Lemma 3.2 (`L^p` Good-`λ` Absorption & Exponential-Decay Scale Convolution). -/
theorem cww_lp_absorption_and_haar_decay :
    (∀ (p H0 IA IB ε : ℝ), 1 < p → 1 ≤ H0 → 0 ≤ IA → 0 ≤ IB → 0 < ε →
      IA ≤ ε ^ (-p) * IB + (2 * H0 * (2 : ℝ) ^ p * Real.exp (-(1 / (8 * ε ^ 2)))) * IA →
      2 * H0 * (2 : ℝ) ^ p * Real.exp (-(1 / (8 * ε ^ 2))) ≤ 1 / 2 →
      IA ^ (1 / p) ≤ (2 : ℝ) ^ (1 / p) * ε⁻¹ * IB ^ (1 / p)) ∧
    (∀ (p H0 : ℝ), 1 < p → 1 ≤ H0 →
      let ε := (Real.sqrt (8 * (Real.log (4 * (2 : ℝ) ^ p) + Real.log (2 + H0))))⁻¹
      0 < ε ∧
      2 * H0 * (2 : ℝ) ^ p * Real.exp (-(1 / (8 * ε ^ 2))) ≤ 1 / 2 ∧
      ε⁻¹ ≤ Real.sqrt (8 * (Real.log (4 * (2 : ℝ) ^ p) + 1)) * Real.sqrt (Real.log (2 + H0))) ∧
    (∀ (η : ℝ) (m : ℤ), 0 < η →
      (∑' k : ℤ, (2 : ℝ) ^ (-η * (|(m - k : ℤ)| : ℝ))) ≤ 2 / (1 - (2 : ℝ) ^ (-η))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p H0 IA IB ε hp _ hIA hIB hε hmain hsmall
    have hppos : 0 < p := by linarith
    have hhalf : (2 * H0 * (2 : ℝ) ^ p * Real.exp (-(1 / (8 * ε ^ 2)))) * IA ≤ (1 / 2) * IA :=
      mul_le_mul_of_nonneg_right hsmall hIA
    have hIA_le : IA ≤ 2 * (ε ^ (-p) * IB) := by linarith
    have hrpow := Real.rpow_le_rpow hIA hIA_le (by positivity : 0 ≤ 1 / p)
    have hεp_nn : 0 ≤ ε ^ (-p) := le_of_lt (Real.rpow_pos_of_pos hε (-p))
    rw [Real.mul_rpow (by norm_num) (mul_nonneg hεp_nn hIB),
      Real.mul_rpow hεp_nn hIB, ← Real.rpow_mul (le_of_lt hε)] at hrpow
    have hexp : (-p) * (1 / p) = -1 := by field_simp [ne_of_gt hppos]
    rw [hexp, Real.rpow_neg_one, ← mul_assoc] at hrpow
    exact hrpow
  · intro p H0 hp hH0
    dsimp only
    have h2p_pos : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
    have h42p_gt1 : 1 < 4 * (2 : ℝ) ^ p := by
      have h2p_gt1 : (1 : ℝ) < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) (by linarith)
      linarith
    have hlog1_pos : 0 < Real.log (4 * (2 : ℝ) ^ p) := Real.log_pos h42p_gt1
    have h3le : (3 : ℝ) ≤ 2 + H0 := by linarith
    have he_lt_3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlog2_ge1 : 1 ≤ Real.log (2 + H0) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (le_trans (le_of_lt he_lt_3) h3le)
    have hlog2_pos : 0 < Real.log (2 + H0) := by linarith
    set S : ℝ := 8 * (Real.log (4 * (2 : ℝ) ^ p) + Real.log (2 + H0))
    have hS_pos : 0 < S := by positivity
    have hsqrt_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS_pos
    have hε_pos : 0 < (Real.sqrt S)⁻¹ := inv_pos.mpr hsqrt_pos
    refine ⟨hε_pos, ?_, ?_⟩
    · have hsq : 8 * ((Real.sqrt S)⁻¹) ^ 2 = (Real.log (4 * (2 : ℝ) ^ p) + Real.log (2 + H0))⁻¹ := by
        rw [inv_pow, Real.sq_sqrt (le_of_lt hS_pos)]
        dsimp [S]
        field_simp [ne_of_gt (add_pos hlog1_pos hlog2_pos)]
      have harg : -(1 / (8 * ((Real.sqrt S)⁻¹) ^ 2)) =
          -(Real.log (4 * (2 : ℝ) ^ p * (2 + H0))) := by
        rw [hsq, one_div, inv_inv, ← Real.log_mul (by positivity) (by linarith)]
      rw [harg, Real.exp_neg, Real.exp_log (by positivity)]
      have hcalc : 2 * H0 * (2 : ℝ) ^ p * (4 * (2 : ℝ) ^ p * (2 + H0))⁻¹ = H0 / (2 * (2 + H0)) := by
        field_simp [ne_of_gt h2p_pos, (by linarith : 2 + H0 ≠ 0)]
        ring
      rw [hcalc, div_le_iff₀ (by linarith)]
      linarith
    · rw [inv_inv, ← Real.sqrt_mul (by positivity)]
      apply Real.sqrt_le_sqrt
      have hle : Real.log (4 * (2 : ℝ) ^ p) + Real.log (2 + H0) ≤
          (Real.log (4 * (2 : ℝ) ^ p) + 1) * Real.log (2 + H0) := by
        nlinarith
      linarith
  · intro η m hη
    set q : ℝ := (2 : ℝ) ^ (-η)
    have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) (-η)
    have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hshift : (∑' k : ℤ, (2 : ℝ) ^ (-η * (|(m - k : ℤ)| : ℝ))) =
        ∑' j : ℤ, q ^ j.natAbs := by
      rw [← Equiv.tsum_eq (Equiv.subLeft m)]
      refine tsum_congr (fun j => ?_)
      have hnat : (|j| : ℝ) = (j.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      dsimp [Equiv.subLeft, q]
      rw [show m - (m - j) = j by ring, hnat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [hshift]
    have hs_pos : Summable (fun n : ℕ => q ^ n) :=
      summable_geometric_of_lt_one (le_of_lt hq_pos) hq_lt1
    have hs_neg : Summable (fun n : ℕ => q ^ (n + 1)) := by
      simpa only [pow_succ] using hs_pos.mul_right q
    have hsplit : (∑' j : ℤ, q ^ j.natAbs) =
        (∑' n : ℕ, q ^ n) + (∑' n : ℕ, q ^ (n + 1)) := by
      have hna' : ∀ n : ℕ, (-(↑n + (1 : ℤ))).natAbs = n + 1 := fun n => by omega
      rw [tsum_of_nat_of_neg_add_one (f := fun j : ℤ => q ^ j.natAbs)]
      · simp only [Int.natAbs_natCast, hna']
      · simpa only [Int.natAbs_natCast] using hs_pos
      · simpa only [hna'] using hs_neg
    rw [hsplit, tsum_geometric_of_lt_one (le_of_lt hq_pos) hq_lt1]
    have hneg_val : (∑' n : ℕ, q ^ (n + 1)) = q * (1 - q)⁻¹ := by
      simp_rw [pow_succ']
      rw [tsum_mul_left, tsum_geometric_of_lt_one (le_of_lt hq_pos) hq_lt1]
    rw [hneg_val]
    have hden : 0 < 1 - q := by linarith
    rw [div_eq_mul_inv]
    nlinarith [inv_pos.mpr hden]

end ConeMultiplier
