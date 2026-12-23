/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.CWWSupermartingale
public import OAI.Analysis.Fourier.SquareFunction.GoodLambda

/-!
# A maximum of `N` martingales on a finite binary tree against their square functions

The good-`λ` inequality is proved by induction over the depth of the tree, and integrated.
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

private noncomputable def dyadicMaxConstant (p : ℝ) : ℝ≥0 :=
  ⟨max 1
      (2 * (2 : ℝ) ^ (1 / p) *
        Real.sqrt (8 * (Real.log (4 * (2 : ℝ) ^ p) + 1))),
    le_trans zero_le_one (le_max_left _ _)⟩

private lemma dyadicMaxConstant_pos (p : ℝ) :
    0 < (dyadicMaxConstant p : ℝ) :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

private lemma dyadicMax_epsilon {p H : ℝ} (hp : 1 < p) (hH : 1 ≤ H) :
    ∃ ε : ℝ, 0 < ε ∧
      2 * H * (2 : ℝ) ^ p * Real.exp (-(1 / (8 * ε ^ 2))) ≤ 1 / 2 ∧
      2 * (2 : ℝ) ^ (1 / p) * ε⁻¹ ≤
        (dyadicMaxConstant p : ℝ) * Real.sqrt (Real.log (2 + H)) := by
  let ε : ℝ :=
    (Real.sqrt (8 * (Real.log (4 * (2 : ℝ) ^ p) + Real.log (2 + H))))⁻¹
  have hchoice :
      0 < ε ∧
        2 * H * (2 : ℝ) ^ p * Real.exp (-(1 / (8 * ε ^ 2))) ≤ 1 / 2 ∧
        ε⁻¹ ≤
          Real.sqrt (8 * (Real.log (4 * (2 : ℝ) ^ p) + 1)) *
            Real.sqrt (Real.log (2 + H)) :=
    cww_lp_absorption_and_haar_decay.2.1 p H hp hH
  refine ⟨ε, hchoice.1, hchoice.2.1, ?_⟩
  calc
    2 * (2 : ℝ) ^ (1 / p) * ε⁻¹ ≤
        (2 * (2 : ℝ) ^ (1 / p)) *
          (Real.sqrt (8 * (Real.log (4 * (2 : ℝ) ^ p) + 1)) *
            Real.sqrt (Real.log (2 + H))) :=
      mul_le_mul_of_nonneg_left hchoice.2.2
        (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _))
    _ =
        (2 * (2 : ℝ) ^ (1 / p) *
          Real.sqrt (8 * (Real.log (4 * (2 : ℝ) ^ p) + 1))) *
            Real.sqrt (Real.log (2 + H)) := by
      simp only [mul_assoc]
    _ ≤ (dyadicMaxConstant p : ℝ) * Real.sqrt (Real.log (2 + H)) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)

/-! Elementary finite-tree identities and the deterministic stopping step. -/

private lemma dyadicTree_sum_succ {n : ℕ} (f : Fin n → ℝ)
    (j : ℕ) (hj : j < n) :
    (∑ k : Fin n, if (k : ℕ) < j + 1 then f k else 0) =
      (∑ k : Fin n, if (k : ℕ) < j then f k else 0) + f ⟨j, hj⟩ := by
  classical
  calc
    (∑ k : Fin n, if (k : ℕ) < j + 1 then f k else 0) =
        ∑ k : Fin n,
          ((if (k : ℕ) < j then f k else 0) +
            (if k = ⟨j, hj⟩ then f k else 0)) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : (k : ℕ) < j
      · have hne : k ≠ ⟨j, hj⟩ := by
          intro heq
          exact (Nat.ne_of_lt hk) (congrArg Fin.val heq)
        simp [hk, Nat.lt_succ_of_lt hk, hne]
      · by_cases heq : k = ⟨j, hj⟩
        · subst k
          simp
        · have hnot : ¬ (k : ℕ) < j + 1 := by
            intro hlt
            have hval : (k : ℕ) = j :=
              Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) (le_of_not_gt hk)
            exact heq (Fin.ext hval)
          simp [hk, heq, hnot]
    _ = (∑ k : Fin n, if (k : ℕ) < j then f k else 0) + f ⟨j, hj⟩ := by
      rw [Finset.sum_add_distrib]
      simp

private lemma dyadicTree_martM_succ {n : ℕ}
    (u : (k : Fin n) → (Fin k → Bool) → ℝ) (ω : Fin n → Bool)
    (j : ℕ) (hj : j < n) :
    martM u ω (j + 1) =
      martM u ω j +
        boolSignR (ω ⟨j, hj⟩) * u ⟨j, hj⟩ (prefixFin ⟨j, hj⟩ ω) := by
  simpa only [martM] using
    dyadicTree_sum_succ
      (fun k : Fin n => boolSignR (ω k) * u k (prefixFin k ω)) j hj

private lemma dyadicTree_quadV_succ {n : ℕ}
    (u : (k : Fin n) → (Fin k → Bool) → ℝ) (ω : Fin n → Bool)
    (j : ℕ) (hj : j < n) :
    quadV u ω (j + 1) =
      quadV u ω j + (u ⟨j, hj⟩ (prefixFin ⟨j, hj⟩ ω)) ^ 2 := by
  simpa only [quadV] using
    dyadicTree_sum_succ
      (fun k : Fin n => (u k (prefixFin k ω)) ^ 2) j hj

private lemma dyadicTree_martM_eq_of_agree {n : ℕ}
    (u : (k : Fin n) → (Fin k → Bool) → ℝ)
    (ω ω' : Fin n → Bool) (j : ℕ)
    (h : ∀ k : Fin n, (k : ℕ) < j → ω k = ω' k) :
    martM u ω j = martM u ω' j := by
  classical
  unfold martM
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : (k : ℕ) < j
  · have hp : prefixFin k ω = prefixFin k ω' := by
      funext l
      exact h ⟨l.1, Nat.lt_trans l.2 k.2⟩ (Nat.lt_trans l.2 hk)
    simp only [ite_eq_left hk, h k hk, hp]
  · simp only [ite_eq_right hk]

private lemma dyadicTree_increment_sq_le {n : ℕ}
    (u : (k : Fin n) → (Fin k → Bool) → ℝ) (ω : Fin n → Bool)
    (k : Fin n) :
    (boolSignR (ω k) * u k (prefixFin k ω)) ^ 2 ≤ quadV u ω n := by
  have hsign : (boolSignR (ω k)) ^ 2 = 1 := by
    cases ω k <;> simp [boolSignR]
  have hquad :
      quadV u ω n = ∑ l : Fin n, (u l (prefixFin l ω)) ^ 2 := by
    unfold quadV
    apply Finset.sum_congr rfl
    intro l _
    exact ite_eq_left l.isLt
  rw [mul_pow, hsign, one_mul, hquad]
  exact Finset.single_le_sum
    (fun l _ => sq_nonneg (u l (prefixFin l ω))) (Finset.mem_univ k)

private lemma dyadicTree_increment_abs_le {n : ℕ}
    (u : (k : Fin n) → (Fin k → Bool) → ℝ) (ω : Fin n → Bool)
    (k : Fin n) {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 ≤ ε)
    (hV : quadV u ω n ≤ (ε * α) ^ 2) :
    |boolSignR (ω k) * u k (prefixFin k ω)| ≤ ε * α := by
  have hsq :
      |boolSignR (ω k) * u k (prefixFin k ω)| ^ 2 ≤ (ε * α) ^ 2 := by
    simpa only [sq_abs] using
      (dyadicTree_increment_sq_le u ω k).trans hV
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hε hα)).mp hsq

/-- The imported two-sided tree estimate, summed over a finite family.
This is the estimate to apply inside each stopping subtree. -/
private lemma dyadicTree_family_good_lambda
    (ι : Type) [Fintype ι] (n : ℕ)
    (u : ι → (k : Fin n) → (Fin k → Bool) → ℝ)
    (α ε : ℝ) (hα : 0 < α) (hε : 0 < ε) :
    ((Finset.univ.filter fun ω : Fin n → Bool =>
      (∃ i : ι, ∃ j : Fin (n + 1), α / 2 ≤ |martM (u i) ω j|) ∧
        ∀ i : ι, quadV (u i) ω n ≤ (ε * α) ^ 2).card : ℝ) ≤
      2 * (Fintype.card ι : ℝ) *
        Real.exp (-(1 / (8 * ε ^ 2))) * ((2 : ℝ) ^ n) := by
  classical
  let E : ι → Finset (Fin n → Bool) := fun i =>
    Finset.univ.filter fun ω =>
      (∃ j : Fin (n + 1), α / 2 ≤ |martM (u i) ω j|) ∧
        quadV (u i) ω n ≤ (ε * α) ^ 2
  let A : Finset (Fin n → Bool) :=
    Finset.univ.filter fun ω =>
      (∃ i : ι, ∃ j : Fin (n + 1), α / 2 ≤ |martM (u i) ω j|) ∧
        ∀ i : ι, quadV (u i) ω n ≤ (ε * α) ^ 2
  have hsub : A ⊆ Finset.univ.biUnion E := by
    intro ω hω
    obtain ⟨⟨i, j, hj⟩, hV⟩ := (Finset.mem_filter.mp hω).2
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ ω, ⟨⟨j, hj⟩, hV i⟩⟩
  have hnat : A.card ≤ ∑ i : ι, (E i).card := by
    calc
      A.card ≤ (Finset.univ.biUnion E).card := Finset.card_le_card hsub
      _ ≤ ∑ i : ι, (E i).card := by
        apply Finset.card_biUnion_le
  have hreal : (A.card : ℝ) ≤ ∑ i : ι, ((E i).card : ℝ) := by
    simpa only [Nat.cast_sum] using
      (show (A.card : ℝ) ≤ ((∑ i : ι, (E i).card : ℕ) : ℝ) from
        Nat.cast_le.mpr hnat)
  change (A.card : ℝ) ≤ _
  calc
    (A.card : ℝ) ≤ ∑ i : ι, ((E i).card : ℝ) := hreal
    _ ≤ ∑ _i : ι,
        2 * Real.exp (-(1 / (8 * ε ^ 2))) * ((2 : ℝ) ^ n) := by
      apply Finset.sum_le_sum
      intro i _
      exact cww_subgaussian_supermartingale_good_lambda.2.2
        n (u i) α ε hα hε
    _ =
        2 * (Fintype.card ι : ℝ) *
          Real.exp (-(1 / (8 * ε ^ 2))) * ((2 : ℝ) ^ n) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ac_rfl

/-! Restricting increments to a subtree with a fixed initial path. -/

private def dyadicTree_append {j d : ℕ}
    (a : Fin j → Bool) (ω : Fin d → Bool) : Fin (j + d) → Bool :=
  fun k =>
    if h : (k : ℕ) < j then
      a ⟨(k : ℕ), h⟩
    else
      ω ⟨(k : ℕ) - j, by omega⟩

private lemma dyadicTree_append_tail {j d : ℕ}
    (a : Fin j → Bool) (ω : Fin d → Bool) (k : Fin d) :
    dyadicTree_append a ω ⟨j + (k : ℕ), by omega⟩ = ω k := by
  have hk : ¬ j + (k : ℕ) < j := by omega
  simp [dyadicTree_append, hk]

private lemma dyadicTree_prefix_tail {j d : ℕ}
    (a : Fin j → Bool) (ω : Fin d → Bool) (k : Fin d) :
    prefixFin ⟨j + (k : ℕ), by omega⟩ (dyadicTree_append a ω) =
      dyadicTree_append a (prefixFin k ω) := by
  funext l
  by_cases hl : (l : ℕ) < j
  · simp [prefixFin, dyadicTree_append, hl]
  · simp [prefixFin, dyadicTree_append, hl]

private def dyadicTree_tail {j d : ℕ}
    (u : (k : Fin (j + d)) → (Fin k → Bool) → ℝ)
    (a : Fin j → Bool) : (k : Fin d) → (Fin k → Bool) → ℝ :=
  fun k b => u ⟨j + (k : ℕ), by omega⟩ (dyadicTree_append a b)

private lemma dyadicTree_martM_append {j d : ℕ}
    (u : (k : Fin (j + d)) → (Fin k → Bool) → ℝ)
    (a : Fin j → Bool) (ω : Fin d → Bool) :
    ∀ r : ℕ, r ≤ d →
      martM u (dyadicTree_append a ω) (j + r) =
        martM u (dyadicTree_append a ω) j +
          martM (dyadicTree_tail u a) ω r := by
  intro r
  induction r with
  | zero =>
      intro _
      simp [martM]
  | succ r ih =>
      intro hr
      have hrd : r < d := by omega
      have hjrd : j + r < j + d := by omega
      calc
        martM u (dyadicTree_append a ω) (j + (r + 1)) =
            martM u (dyadicTree_append a ω) (j + r) +
              boolSignR (dyadicTree_append a ω ⟨j + r, hjrd⟩) *
                u ⟨j + r, hjrd⟩
                  (prefixFin ⟨j + r, hjrd⟩ (dyadicTree_append a ω)) := by
          simpa only [Nat.add_assoc] using
            dyadicTree_martM_succ u (dyadicTree_append a ω) (j + r) hjrd
        _ =
            martM u (dyadicTree_append a ω) j +
              (martM (dyadicTree_tail u a) ω r +
                boolSignR (ω ⟨r, hrd⟩) *
                  dyadicTree_tail u a ⟨r, hrd⟩
                    (prefixFin ⟨r, hrd⟩ ω)) := by
          rw [ih (Nat.le_of_lt hrd),
            dyadicTree_append_tail a ω ⟨r, hrd⟩,
            dyadicTree_prefix_tail a ω ⟨r, hrd⟩]
          simp only [dyadicTree_tail, add_assoc]
        _ =
            martM u (dyadicTree_append a ω) j +
              martM (dyadicTree_tail u a) ω (r + 1) := by
          rw [dyadicTree_martM_succ (dyadicTree_tail u a) ω r hrd]

private lemma dyadicTree_martM_subtree {j d : ℕ}
    (u : (k : Fin (j + d)) → (Fin k → Bool) → ℝ)
    (a : Fin j → Bool) (ω : Fin d → Bool) (r : ℕ) (hr : r ≤ d) :
    martM u (dyadicTree_append a ω) (j + r) -
        martM u (dyadicTree_append a ω) j =
      martM (dyadicTree_tail u a) ω r := by
  have hsum := dyadicTree_martM_append u a ω r hr
  linarith

private lemma dyadicTree_quadV_append {j d : ℕ}
    (u : (k : Fin (j + d)) → (Fin k → Bool) → ℝ)
    (a : Fin j → Bool) (ω : Fin d → Bool) :
    ∀ r : ℕ, r ≤ d →
      quadV u (dyadicTree_append a ω) (j + r) =
        quadV u (dyadicTree_append a ω) j +
          quadV (dyadicTree_tail u a) ω r := by
  intro r
  induction r with
  | zero =>
      intro _
      simp [quadV]
  | succ r ih =>
      intro hr
      have hrd : r < d := by omega
      have hjrd : j + r < j + d := by omega
      calc
        quadV u (dyadicTree_append a ω) (j + (r + 1)) =
            quadV u (dyadicTree_append a ω) (j + r) +
              (u ⟨j + r, hjrd⟩
                (prefixFin ⟨j + r, hjrd⟩ (dyadicTree_append a ω))) ^ 2 := by
          simpa only [Nat.add_assoc] using
            dyadicTree_quadV_succ u (dyadicTree_append a ω) (j + r) hjrd
        _ =
            quadV u (dyadicTree_append a ω) j +
              (quadV (dyadicTree_tail u a) ω r +
                (dyadicTree_tail u a ⟨r, hrd⟩
                  (prefixFin ⟨r, hrd⟩ ω)) ^ 2) := by
          rw [ih (Nat.le_of_lt hrd),
            dyadicTree_prefix_tail a ω ⟨r, hrd⟩]
          simp only [dyadicTree_tail, add_assoc]
        _ =
            quadV u (dyadicTree_append a ω) j +
              quadV (dyadicTree_tail u a) ω (r + 1) := by
          rw [dyadicTree_quadV_succ (dyadicTree_tail u a) ω r hrd]

private lemma dyadicTree_quadV_nonneg {n : ℕ}
    (u : (k : Fin n) → (Fin k → Bool) → ℝ)
    (ω : Fin n → Bool) (r : ℕ) :
    0 ≤ quadV u ω r := by
  unfold quadV
  apply Finset.sum_nonneg
  intro k _
  split_ifs
  · exact sq_nonneg _
  · exact le_refl 0

private lemma dyadicTree_quadV_tail_le {j d : ℕ}
    (u : (k : Fin (j + d)) → (Fin k → Bool) → ℝ)
    (a : Fin j → Bool) (ω : Fin d → Bool) :
    quadV (dyadicTree_tail u a) ω d ≤
      quadV u (dyadicTree_append a ω) (j + d) := by
  have hsum := dyadicTree_quadV_append u a ω d (le_refl d)
  have hnonneg := dyadicTree_quadV_nonneg u (dyadicTree_append a ω) j
  linarith

/-- The family estimate on the continuations of one fixed prefix.
The displacement is measured from the value at that prefix. -/
private lemma dyadicTree_subtree_good_lambda
    (ι : Type) [Fintype ι] (j d : ℕ)
    (u : ι → (k : Fin (j + d)) → (Fin k → Bool) → ℝ)
    (a : Fin j → Bool) (α ε : ℝ) (hα : 0 < α) (hε : 0 < ε) :
    ((Finset.univ.filter fun ω : Fin d → Bool =>
      (∃ i : ι, ∃ k : Fin (d + 1),
        α / 2 ≤
          |martM (u i) (dyadicTree_append a ω) (j + (k : ℕ)) -
            martM (u i) (dyadicTree_append a ω) j|) ∧
      ∀ i : ι,
        quadV (u i) (dyadicTree_append a ω) (j + d) ≤
          (ε * α) ^ 2).card : ℝ) ≤
      2 * (Fintype.card ι : ℝ) *
        Real.exp (-(1 / (8 * ε ^ 2))) * ((2 : ℝ) ^ d) := by
  classical
  let A : Finset (Fin d → Bool) :=
    Finset.univ.filter fun ω =>
      (∃ i : ι, ∃ k : Fin (d + 1),
        α / 2 ≤
          |martM (u i) (dyadicTree_append a ω) (j + (k : ℕ)) -
            martM (u i) (dyadicTree_append a ω) j|) ∧
      ∀ i : ι,
        quadV (u i) (dyadicTree_append a ω) (j + d) ≤
          (ε * α) ^ 2
  let B : Finset (Fin d → Bool) :=
    Finset.univ.filter fun ω =>
      (∃ i : ι, ∃ k : Fin (d + 1),
        α / 2 ≤ |martM (dyadicTree_tail (u i) a) ω k|) ∧
      ∀ i : ι, quadV (dyadicTree_tail (u i) a) ω d ≤ (ε * α) ^ 2
  have hsub : A ⊆ B := by
    intro ω hω
    obtain ⟨⟨i, k, hk⟩, hV⟩ := (Finset.mem_filter.mp hω).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ ω, ?_⟩
    constructor
    · refine ⟨i, k, ?_⟩
      rw [dyadicTree_martM_subtree (u i) a ω k
        (Nat.le_of_lt_succ k.isLt)] at hk
      exact hk
    · intro i
      exact (dyadicTree_quadV_tail_le (u i) a ω).trans (hV i)
  change (A.card : ℝ) ≤ _
  calc
    (A.card : ℝ) ≤ (B.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ ≤
        2 * (Fintype.card ι : ℝ) *
          Real.exp (-(1 / (8 * ε ^ 2))) * ((2 : ℝ) ^ d) :=
      dyadicTree_family_good_lambda ι d
        (fun i => dyadicTree_tail (u i) a) α ε hα hε

/-- The largest absolute value of all martingales up to the depth `n`. -/
noncomputable def treeMax {ι : Type} {n : ℕ} (u : ι → (k : Fin n) → (Fin k → Bool) → ℝ)
    (ω : Fin n → Bool) : ℝ := ⨆ i, ⨆ j : Fin (n + 1), |martM (u i) ω j|

/-- The largest square function. -/
noncomputable def treeSquare {ι : Type} {n : ℕ} (u : ι → (k : Fin n) → (Fin k → Bool) → ℝ)
    (ω : Fin n → Bool) : ℝ := ⨆ i, √(quadV (u i) ω n)

private lemma append_eq {j d : ℕ} (a : Fin j → Bool) (ω : Fin d → Bool) :
    dyadicTree_append a ω = Fin.append a ω := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · simp [dyadicTree_append]
  · simp [dyadicTree_append]

private lemma card_split (d : ℕ) (P : (Fin (1 + d) → Bool) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      ∑ a : Fin 1 → Bool, (Finset.univ.filter fun ω : Fin d → Bool => P (dyadicTree_append a ω)).card := by
  classical
  simp only [Finset.card_filter]
  rw [← Fintype.sum_prod_type', ← (Fin.appendEquiv 1 d).sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [append_eq]
  exact if_congr Iff.rfl rfl rfl

private lemma martM_zero {n : ℕ} (u : (k : Fin n) → (Fin k → Bool) → ℝ) (ω : Fin n → Bool) :
    martM u ω 0 = 0 := by simp [martM]

/-- The good-`λ` inequality with a starting value `x i` for each martingale, none beyond `α`. -/
private lemma tree_good_lambda (ι : Type) [Fintype ι] {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) (n : ℕ) :
    ∀ (u : ι → (k : Fin n) → (Fin k → Bool) → ℝ) (x : ι → ℝ), (∀ i, |x i| ≤ α) →
    ((Finset.univ.filter fun ω : Fin n → Bool =>
      (∃ i, ∃ j ≤ n, 2 * α < |x i + martM (u i) ω j|) ∧
        ∀ i, quadV (u i) ω n ≤ (ε * α) ^ 2).card : ℝ) ≤
      2 * (Fintype.card ι : ℝ) * Real.exp (-(1 / (8 * ε ^ 2))) *
        ((Finset.univ.filter fun ω : Fin n → Bool =>
          ∃ i, ∃ j ≤ n, α < |x i + martM (u i) ω j|).card : ℝ) := by
  classical
  induction n with
  | zero =>
    intro u x hx
    have h0 : (Finset.univ.filter fun ω : Fin 0 → Bool =>
        (∃ i, ∃ j ≤ 0, 2 * α < |x i + martM (u i) ω j|) ∧
          ∀ i, quadV (u i) ω 0 ≤ (ε * α) ^ 2) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun ω _ h => ?_
      obtain ⟨⟨i, j, hj, h⟩, -⟩ := h
      obtain rfl : j = 0 := by omega
      rw [martM_zero, add_zero] at h
      linarith [hx i]
    rw [h0]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  | succ d ih =>
    rw [Nat.add_comm d 1]
    intro u x hx
    rw [card_split, card_split]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    -- the value after the first step does not depend on the later signs
    set y : ι → ℝ := fun i => x i + martM (u i) (dyadicTree_append a fun _ => false) 1 with hy
    have hstep : ∀ i (ω : Fin d → Bool), x i + martM (u i) (dyadicTree_append a ω) 1 = y i := by
      intro i ω
      rw [hy]
      refine congrArg (x i + ·) (dyadicTree_martM_eq_of_agree (u i) _ _ 1 fun k hk => ?_)
      simp [dyadicTree_append, hk]
    have hlater : ∀ i (ω : Fin d → Bool) (r : ℕ), r ≤ d →
        x i + martM (u i) (dyadicTree_append a ω) (1 + r) =
          y i + martM (dyadicTree_tail (u i) a) ω r := by
      intro i ω r hr
      rw [dyadicTree_martM_append (u i) a ω r hr, ← hstep i ω]
      ring
    by_cases hcross : ∀ i, |y i| ≤ α
    · refine le_trans ?_ ((ih (fun i => dyadicTree_tail (u i) a) y hcross).trans ?_)
      · refine Nat.cast_le.mpr (Finset.card_le_card fun ω hω => ?_)
        obtain ⟨⟨i, j, hj, h⟩, hV⟩ := (Finset.mem_filter.mp hω).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, ?_⟩, fun i =>
          (dyadicTree_quadV_tail_le (u i) a ω).trans (hV i)⟩
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · rw [martM_zero, add_zero] at h
          linarith [hx i]
        · obtain ⟨r, rfl⟩ : ∃ r, j = 1 + r := ⟨j - 1, by omega⟩
          exact ⟨r, by omega, by rwa [← hlater i ω r (by omega)]⟩
      · refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card fun ω hω => ?_))
          (by positivity)
        obtain ⟨i, r, hr, h⟩ := (Finset.mem_filter.mp hω).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, 1 + r, by omega, by rwa [hlater i ω r hr]⟩
    · push Not at hcross
      obtain ⟨i₀, hi₀⟩ := hcross
      have hall : (Finset.univ.filter fun ω : Fin d → Bool =>
          ∃ i, ∃ j ≤ 1 + d, α < |x i + martM (u i) (dyadicTree_append a ω) j|) = Finset.univ :=
        Finset.filter_true_of_mem fun ω _ => ⟨i₀, 1, by omega, by rwa [hstep]⟩
      rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      push_cast
      refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun ω hω => ?_))
        (dyadicTree_subtree_good_lambda ι 1 d u a α ε hα hε)
      obtain ⟨⟨i, j, hj, h⟩, hV⟩ := (Finset.mem_filter.mp hω).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, ?_⟩, hV⟩
      have hfirst : |martM (u i) (dyadicTree_append a ω) 1| ≤ ε * α := by
        have h1 := dyadicTree_martM_succ (u i) (dyadicTree_append a ω) 0 (by omega)
        rw [martM_zero, zero_add (boolSignR _ * _), zero_add] at h1
        rw [h1]
        exact dyadicTree_increment_abs_le (u i) _ _ hα.le hε.le (hV i)
      have hεα : ε * α ≤ α / 2 := by nlinarith
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [martM_zero, add_zero] at h
        linarith [hx i]
      · obtain ⟨r, rfl⟩ : ∃ r, j = 1 + r := ⟨j - 1, by omega⟩
        refine ⟨⟨r, by omega⟩, ?_⟩
        have h2 : |x i + martM (u i) (dyadicTree_append a ω) (1 + r)| ≤
            |martM (u i) (dyadicTree_append a ω) (1 + r) - martM (u i) (dyadicTree_append a ω) 1| +
              |x i| + |martM (u i) (dyadicTree_append a ω) 1| := by
          have := abs_add_three (martM (u i) (dyadicTree_append a ω) (1 + r) -
            martM (u i) (dyadicTree_append a ω) 1) (x i) (martM (u i) (dyadicTree_append a ω) 1)
          refine le_trans (le_of_eq ?_) this
          congr 1
          ring
        show α / 2 ≤ |martM (u i) (dyadicTree_append a ω) (1 + r) - martM (u i) (dyadicTree_append a ω) 1|
        linarith [hx i]

private lemma lt_treeMax_iff {ι : Type} [Fintype ι] [Nonempty ι] {n : ℕ}
    (u : ι → (k : Fin n) → (Fin k → Bool) → ℝ) (ω : Fin n → Bool) (s : ℝ) :
    s < treeMax u ω ↔ ∃ i, ∃ j ≤ n, s < |martM (u i) ω j| := by
  unfold treeMax
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup h
    obtain ⟨j, hj⟩ := exists_lt_of_lt_ciSup hi
    exact ⟨i, j, Nat.lt_succ_iff.mp j.2, hj⟩
  · rintro ⟨i, j, hj, h⟩
    refine h.trans_le (le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove i))
    exact le_ciSup (f := fun j : Fin (n + 1) => |martM (u i) ω j|) (Set.finite_range _).bddAbove
      ⟨j, Nat.lt_succ_iff.mpr hj⟩

theorem abs_martM_le_treeMax {ι : Type} [Fintype ι] {n : ℕ}
    (u : ι → (k : Fin n) → (Fin k → Bool) → ℝ) (ω : Fin n → Bool) (i : ι) :
    |martM (u i) ω n| ≤ treeMax u ω := by
  refine le_trans ?_ (le_ciSup (f := fun i => ⨆ j : Fin (n + 1), |martM (u i) ω j|)
    (Set.finite_range _).bddAbove i)
  exact le_ciSup (f := fun j : Fin (n + 1) => |martM (u i) ω j|) (Set.finite_range _).bddAbove
    (Fin.last n)

private lemma quadV_le_of_treeSquare_le {ι : Type} [Fintype ι] {n : ℕ}
    (u : ι → (k : Fin n) → (Fin k → Bool) → ℝ) (ω : Fin n → Bool) {s : ℝ} (hs : 0 ≤ s)
    (h : treeSquare u ω ≤ s) (i : ι) : quadV (u i) ω n ≤ s ^ 2 := by
  have h1 : √(quadV (u i) ω n) ≤ s :=
    (le_ciSup (f := fun i => √(quadV (u i) ω n)) (Set.finite_range _).bddAbove i).trans h
  exact (Real.sqrt_le_left hs).mp h1

private lemma treeMax_nonneg {ι : Type} {n : ℕ}
    (u : ι → (k : Fin n) → (Fin k → Bool) → ℝ) (ω : Fin n → Bool) : 0 ≤ treeMax u ω :=
  Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => abs_nonneg _

private lemma treeSquare_nonneg {ι : Type} {n : ℕ}
    (u : ι → (k : Fin n) → (Fin k → Bool) → ℝ) (ω : Fin n → Bool) : 0 ≤ treeSquare u ω :=
  Real.iSup_nonneg fun _ => Real.sqrt_nonneg _

private lemma count_filter {n : ℕ} (P : (Fin n → Bool) → Prop) [DecidablePred P] :
    Measure.count {ω | P ω} = ENNReal.ofReal ((Finset.univ.filter P).card : ℝ) := by
  have h : {ω | P ω} = ((Finset.univ.filter P : Finset (Fin n → Bool)) : Set (Fin n → Bool)) := by
    ext ω
    simp
  rw [h, Measure.count_apply_finset, ENNReal.ofReal_natCast]

/-- The maximal function against the square function on the tree. -/
theorem treeMax_le {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ (ι : Type) [Fintype ι] [Nonempty ι] (n : ℕ)
      (u : ι → (k : Fin n) → (Fin k → Bool) → ℝ),
      ∑ ω, ENNReal.ofReal (treeMax u ω) ^ p ≤
        ENNReal.ofReal (C * √(Real.log (2 + Fintype.card ι))) ^ p *
          ∑ ω, ENNReal.ofReal (treeSquare u ω) ^ p := by
  classical
  have hp0 : 0 < p := by linarith
  refine ⟨dyadicMaxConstant p, fun ι _ _ n u => ?_⟩
  have hH : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  obtain ⟨ε, hε, hsmall, hbound⟩ := dyadicMax_epsilon hp hH
  set η : ℝ := 2 * (Fintype.card ι : ℝ) * Real.exp (-(1 / (8 * ε ^ 2))) with hη
  have hη0 : 0 ≤ η := by positivity
  have hsmall' : η * 2 ^ p ≤ 1 / 2 := by rw [hη]; linarith
  have h2p : (2 : ℝ) ≤ 2 ^ p := by
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ 2 ^ p := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp.le
  -- `ε` is small because `2 exp(-1/(8ε²)) ≤ 1/4`
  have hε2 : ε ≤ 1 / 2 := by
    by_contra hcon
    push Not at hcon
    have h1 : 1 / (8 * ε ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h2 : Real.exp (-(1 / 2)) ≤ Real.exp (-(1 / (8 * ε ^ 2))) := Real.exp_le_exp.mpr (by linarith)
    have h3 : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2)) := by
      have := Real.add_one_le_exp (-(1 / 2) : ℝ)
      linarith
    have h4 : (1 : ℝ) ≤ η := by
      rw [hη]
      nlinarith [Real.exp_pos (-(1 / (8 * ε ^ 2)))]
    nlinarith
  have hmain := OAI.Analysis.Fourier.SquareFunction.power_moment_le_of_good_lambda
    (Measure.count : Measure (Fin n → Bool)) (u := treeMax u) (v := fun ω => 2 / ε * treeSquare u ω)
    (measurable_of_countable _) (measurable_of_countable _) (treeMax_nonneg u)
    (fun ω => mul_nonneg (by positivity) (treeSquare_nonneg u ω)) hp0 (by norm_num : (0 : ℝ) ≤ 2) hη0
    (by linarith) ?_ ?_
  · rw [lintegral_count, lintegral_count, tsum_fintype, tsum_fintype] at hmain
    refine hmain.trans ?_
    have h1 : ENNReal.ofReal (1 / (1 - η * 2 ^ p)) ≤ 2 := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h2 : ∀ ω, ENNReal.ofReal (2 / ε * treeSquare u ω) ^ p =
        ENNReal.ofReal (2 / ε) ^ p * ENNReal.ofReal (treeSquare u ω) ^ p := fun ω => by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    simp_rw [h2]
    rw [← Finset.mul_sum, ← mul_assoc]
    refine mul_le_mul_left ((mul_le_mul_left h1 _).trans ?_) _
    have h3 : (2 : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ (1 / p)) ^ p := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le, ← Real.rpow_mul (by norm_num),
        one_div_mul_cancel hp0.ne', Real.rpow_one]
      simp
    rw [h3, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) hbound)) hp0.le
    ring
  · rw [lintegral_count, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun ω _ => ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
  · intro t ht
    have hsub : {ω | t < treeMax u ω} ⊆ {ω | t < 2 / ε * treeSquare u ω} ∪
        {ω | (∃ i, ∃ j ≤ n, 2 * (t / 2) < |(0 : ℝ) + martM (u i) ω j|) ∧
          ∀ i, quadV (u i) ω n ≤ (ε * (t / 2)) ^ 2} := by
      intro ω hω
      by_cases hS : t < 2 / ε * treeSquare u ω
      · exact Or.inl hS
      · refine Or.inr ⟨?_, quadV_le_of_treeSquare_le u ω (by positivity) ?_⟩
        · obtain ⟨i, j, hj, h⟩ := (lt_treeMax_iff u ω t).mp hω
          exact ⟨i, j, hj, by rw [zero_add]; linarith⟩
        · push Not at hS
          rw [div_mul_eq_mul_div, div_le_iff₀ hε] at hS
          linarith
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
    have hset : {ω | t < 2 * treeMax u ω} =
        {ω | ∃ i, ∃ j ≤ n, t / 2 < |(0 : ℝ) + martM (u i) ω j|} := by
      ext ω
      simp only [mem_ofPred_eq, zero_add]
      rw [← lt_treeMax_iff]
      constructor <;> intro h <;> linarith
    rw [hset, count_filter, count_filter, ← ENNReal.ofReal_mul hη0]
    exact ENNReal.ofReal_le_ofReal (tree_good_lambda ι (by positivity) hε hε2 n u (fun _ => 0)
      fun i => by simp only [abs_zero]; positivity)

end ConeMultiplier
