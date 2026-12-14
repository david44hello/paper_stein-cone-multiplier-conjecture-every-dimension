/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Core
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

/-!
# Stopped Inorder Binary-Tree Polynomials, Kolmogorov Stopping, and Aperture Pigeonhole (§5)

Standalone, completely unconditional pure-Mathlib formalization of the wave-independent
core mechanism of Lemma 5.1 and Proposition 5.2 (§§5.1--5.2):
1. `stopped_binary_tree_uniform_bound_and_inorder_peak`:
   - Full rooted binary tree `T_m` (`2^m - 1` vertices, `Nodup`, inorder bijection onto `{1..2^m - 1}`);
   - Strict left/right subtree inorder inequalities;
   - Uniform stopped-walk pointwise bound `|∑_{p ∈ T_m} h_p(s)| ≤ B` on `[-1, 1]^N` via exact
     convex-combination induction on depth;
   - Deterministic unstopped inorder prefix peak `∃ j, |∑_{inorder p ≤ j} h_p(ε)| ≥ m / 3`.
2. `kolmogorov_stopping_bound_and_aperture_pigeonhole`:
   - Exact discrete Kolmogorov maximal inequality `card(hitsBarrier B) * B² ≤ m * 2^m`;
   - Mean-value smoothness bound `|1 - (1 - u)^λ| ≤ λ max(1, (3/4)^{λ-1}) u` on `[0, 1/4]`;
   - Exact geometric multiplier tail `∑' k, (1/4) * (64⁻¹)^k = 16 / 63`;
   - Mod-`4` dyadic aperture pigeonhole producing `8`-separated apertures of size `≥ ⌈D / 4⌉`.
-/

@[expose] public section

namespace ConeMultiplier

open scoped BigOperators

/-! ### Part 1: Full Binary Tree Structure and Inorder Bijection -/

private lemma mem_treeNodes_iff (m : ℕ) (p : List Bool) :
    p ∈ treeNodes m ↔ p.length < m := by
  induction m generalizing p with
  | zero => simp [treeNodes]
  | succ m ih =>
    cases p with
    | nil => simp [treeNodes]
    | cons b bs =>
      cases b <;> simp [treeNodes, ih]

private lemma treeNodes_length (m : ℕ) : (treeNodes m).length = 2 ^ m - 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [treeNodes, List.length_cons, List.length_append, List.length_map, ih]
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    omega

private lemma treeNodes_nodup (m : ℕ) : (treeNodes m).Nodup := by
  induction m with
  | zero => simp [treeNodes]
  | succ m ih =>
    simp only [treeNodes, List.nodup_cons, List.mem_append, List.mem_map, not_or]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨x, _, hx⟩; cases hx
    · rintro ⟨x, _, hx⟩; cases hx
    · rw [List.nodup_append]
      refine ⟨ih.map (List.cons_injective), ih.map (List.cons_injective), ?_⟩
      intro a ha b hb hab
      rcases List.mem_map.mp ha with ⟨x, _, rfl⟩
      rcases List.mem_map.mp hb with ⟨y, _, rfl⟩
      cases hab

private lemma inorder_bounds (m : ℕ) (p : List Bool) (hp : p.length < m) :
    1 ≤ inorder m p ∧ inorder m p ≤ 2 ^ m - 1 := by
  induction m generalizing p with
  | zero => omega
  | succ m ih =>
    cases p with
    | nil =>
      simp only [inorder]
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      omega
    | cons b bs =>
      have hbs : bs.length < m := by simpa using hp
      have ⟨hlo, hhi⟩ := ih bs hbs
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      cases b <;> simp only [inorder] <;> omega

private lemma inorder_inj (m : ℕ) (p q : List Bool) (hp : p.length < m) (hq : q.length < m)
    (heq : inorder m p = inorder m q) : p = q := by
  induction m generalizing p q with
  | zero => omega
  | succ m ih =>
    cases p with
    | nil =>
      cases q with
      | nil => rfl
      | cons b bs =>
        have hbs : bs.length < m := by simpa using hq
        have ⟨hlo, hhi⟩ := inorder_bounds m bs hbs
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
        cases b <;> simp only [inorder] at heq <;> omega
    | cons bp ps =>
      have hps : ps.length < m := by simpa using hp
      have ⟨hplo, hphi⟩ := inorder_bounds m ps hps
      cases q with
      | nil =>
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
        cases bp <;> simp only [inorder] at heq <;> omega
      | cons bq qs =>
        have hqs : qs.length < m := by simpa using hq
        have ⟨hqlo, hqhi⟩ := inorder_bounds m qs hqs
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
        cases bp <;> cases bq <;> simp only [inorder] at heq
        · exact congrArg (false :: ·) (ih ps qs hps hqs heq)
        · omega
        · omega
        · exact congrArg (true :: ·) (ih ps qs hps hqs (by omega))

private lemma inorder_left_lt (m : ℕ) (p q : List Bool) (h : (p ++ false :: q).length < m) :
    inorder m (p ++ false :: q) < inorder m p := by
  induction p generalizing m with
  | nil =>
    cases m with
    | zero => simp at h
    | succ m =>
      have hq : q.length < m := by simpa using h
      have ⟨_, hhi⟩ := inorder_bounds m q hq
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      simp only [List.nil_append, inorder]
      omega
  | cons b ps ih =>
    cases m with
    | zero => simp at h
    | succ m =>
      have h' : (ps ++ false :: q).length < m := by simpa using h
      have hlt := ih m h'
      cases b <;> simp only [List.cons_append, inorder] <;> omega

private lemma inorder_right_gt (m : ℕ) (p q : List Bool) (h : (p ++ true :: q).length < m) :
    inorder m p < inorder m (p ++ true :: q) := by
  induction p generalizing m with
  | nil =>
    cases m with
    | zero => simp at h
    | succ m =>
      have hq : q.length < m := by simpa using h
      have ⟨hlo, _⟩ := inorder_bounds m q hq
      simp only [List.nil_append, inorder]
      omega
  | cons b ps ih =>
    cases m with
    | zero => simp at h
    | succ m =>
      have h' : (ps ++ true :: q).length < m := by simpa using h
      have hlt := ih m h'
      cases b <;> simp only [List.cons_append, inorder] <;> omega

/-! ### Part 2: Uniform Stopped-Walk Envelope `|∑ h_p(s)| ≤ B` on `[-1, 1]^N` -/

private lemma branchWeight_shift (s : List Bool → ℝ) (pref p : List Bool) (b : Bool) :
    branchWeight s (b :: pref) p = branchWeight (fun q => s (b :: q)) pref p := by
  induction p generalizing pref with
  | nil => rfl
  | cons c cs ih =>
    simp only [branchWeight, List.cons_append]
    rw [ih]

private lemma branchWeight_cons (s : List Bool → ℝ) (b : Bool) (p : List Bool) :
    branchWeight s [] (b :: p) =
      ((1 + boolSignR b * s []) / 2) * branchWeight (fun q => s (b :: q)) [] p := by
  simp only [branchWeight, List.nil_append]
  rw [branchWeight_shift]

private noncomputable def subtreeSum (B : ℕ) (s0 : ℤ) (m : ℕ) (s : List Bool → ℝ) : ℝ :=
  ((treeNodes m).map fun p => if pathLiveFrom B s0 p then s p * branchWeight s [] p else 0).sum

private lemma subtreeSum_dead (B : ℕ) (s0 : ℤ) (m : ℕ) (s : List Bool → ℝ)
    (hdead : ¬ s0.natAbs < B) :
    subtreeSum B s0 m s = 0 := by
  unfold subtreeSum
  apply List.sum_eq_zero
  intro x hx
  rcases List.mem_map.mp hx with ⟨p, _, rfl⟩
  cases p <;> simp [pathLiveFrom, hdead]

private lemma subtreeSum_succ_live (B : ℕ) (s0 : ℤ) (m : ℕ) (s : List Bool → ℝ)
    (hlive : s0.natAbs < B) :
    subtreeSum B s0 (m + 1) s =
      s [] +
      ((1 - s []) / 2) * subtreeSum B (s0 - 1) m (fun q => s (false :: q)) +
      ((1 + s []) / 2) * subtreeSum B (s0 + 1) m (fun q => s (true :: q)) := by
  unfold subtreeSum
  simp only [treeNodes, List.map_cons, List.map_append, List.map_map, List.sum_cons,
    List.sum_append, pathLiveFrom, hlive, decide_true, ↓reduceIte,
    branchWeight, mul_one]
  have hL : (List.map ((fun p => if pathLiveFrom B s0 p then s p * branchWeight s [] p else 0) ∘
        (false :: ·)) (treeNodes m)).sum =
      ((1 - s []) / 2) *
        (List.map (fun p => if pathLiveFrom B (s0 - 1) p then
          s (false :: p) * branchWeight (fun q => s (false :: q)) [] p else 0) (treeNodes m)).sum := by
    rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_apply, pathLiveFrom, hlive, decide_true, Bool.true_and,
      boolSign, Bool.false_eq_true, ↓reduceIte, ← sub_eq_add_neg]
    split_ifs
    · rw [branchWeight_cons]
      simp only [boolSignR, Bool.false_eq_true, ↓reduceIte]
      ring
    · ring
  have hR : (List.map ((fun p => if pathLiveFrom B s0 p then s p * branchWeight s [] p else 0) ∘
        (true :: ·)) (treeNodes m)).sum =
      ((1 + s []) / 2) *
        (List.map (fun p => if pathLiveFrom B (s0 + 1) p then
          s (true :: p) * branchWeight (fun q => s (true :: q)) [] p else 0) (treeNodes m)).sum := by
    rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_apply, pathLiveFrom, hlive, decide_true, Bool.true_and,
      boolSign, ↓reduceIte]
    split_ifs
    · rw [branchWeight_cons]
      simp only [boolSignR, ↓reduceIte]
      ring
    · ring
  rw [hL, hR]
  ring

private lemma abs_add_subtreeSum_le (B : ℕ) (m : ℕ) (s0 : ℤ) (s : List Bool → ℝ)
    (hs0 : s0.natAbs ≤ B) (hs : ∀ p, |s p| ≤ 1) :
    |(s0 : ℝ) + subtreeSum B s0 m s| ≤ (B : ℝ) := by
  induction m generalizing s0 s with
  | zero =>
    simp only [subtreeSum, treeNodes, List.map_nil, List.sum_nil, add_zero]
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast hs0
  | succ m ih =>
    by_cases hlive : s0.natAbs < B
    · rw [subtreeSum_succ_live B s0 m s hlive]
      have hs0L : (s0 - 1).natAbs ≤ B := by omega
      have hs0R : (s0 + 1).natAbs ≤ B := by omega
      have hL := ih (s0 - 1) (fun q => s (false :: q)) hs0L (fun q => hs (false :: q))
      have hR := ih (s0 + 1) (fun q => s (true :: q)) hs0R (fun q => hs (true :: q))
      have hroot : |s []| ≤ 1 := hs []
      have hwL : 0 ≤ (1 - s []) / 2 := by
        have := (abs_le.mp hroot).2; linarith
      have hwR : 0 ≤ (1 + s []) / 2 := by
        have := (abs_le.mp hroot).1; linarith
      have hconv : (s0 : ℝ) + (s [] +
            ((1 - s []) / 2) * subtreeSum B (s0 - 1) m (fun q => s (false :: q)) +
            ((1 + s []) / 2) * subtreeSum B (s0 + 1) m (fun q => s (true :: q))) =
          ((1 - s []) / 2) * (((s0 - 1 : ℤ) : ℝ) + subtreeSum B (s0 - 1) m (fun q => s (false :: q))) +
          ((1 + s []) / 2) * (((s0 + 1 : ℤ) : ℝ) + subtreeSum B (s0 + 1) m (fun q => s (true :: q))) := by
        push_cast; ring
      rw [hconv]
      calc |((1 - s []) / 2) * _ + ((1 + s []) / 2) * _|
          ≤ |((1 - s []) / 2) * _| + |((1 + s []) / 2) * _| := abs_add_le _ _
        _ = ((1 - s []) / 2) * |((s0 - 1 : ℤ) : ℝ) + subtreeSum B (s0 - 1) m (fun q => s (false :: q))| +
            ((1 + s []) / 2) * |((s0 + 1 : ℤ) : ℝ) + subtreeSum B (s0 + 1) m (fun q => s (true :: q))| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hwL, abs_of_nonneg hwR]
        _ ≤ ((1 - s []) / 2) * (B : ℝ) + ((1 + s []) / 2) * (B : ℝ) := by
            gcongr
        _ = (B : ℝ) := by ring
    · rw [subtreeSum_dead B s0 (m + 1) s hlive, add_zero]
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast hs0

private lemma tree_uniform_envelope (m B : ℕ) (s : List Bool → ℝ)
    (_hB : 1 ≤ B) (hs : ∀ p, |s p| ≤ 1) :
    |((treeNodes m).map (treeH B s)).sum| ≤ (B : ℝ) := by
  have h := abs_add_subtreeSum_le B m 0 s (by simp) hs
  have heq : subtreeSum B 0 m s = ((treeNodes m).map (treeH B s)).sum := rfl
  rw [Int.cast_zero, zero_add, heq] at h
  exact h

/-! ### Part 3: Deterministic Unstopped Inorder Prefix Peak `≥ m / 3` -/

private lemma activePath_length (ε : List Bool → Bool) (k : ℕ) :
    (activePath ε k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [activePath, ih]

private lemma activePath_append_of_lt (ε : List Bool → Bool) {k l : ℕ} (h : k < l) :
    ∃ q : List Bool, activePath ε l = activePath ε k ++ ε (activePath ε k) :: q := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases hkl : k = l
    · subst hkl
      exact ⟨[], by simp [activePath]⟩
    · have hlt : k < l := by omega
      rcases ih hlt with ⟨q, hq⟩
      refine ⟨q ++ [ε (activePath ε l)], ?_⟩
      simp only [activePath, hq, List.append_assoc, List.cons_append]

private lemma pathLiveFrom_prefix (B : ℕ) (s0 : ℤ) (p q : List Bool)
    (h : pathLiveFrom B s0 (p ++ q) = true) :
    pathLiveFrom B s0 p = true := by
  induction p generalizing s0 with
  | nil =>
    cases q with
    | nil => simpa using h
    | cons b bs =>
      simp only [List.nil_append, pathLiveFrom, Bool.and_eq_true] at h
      simp [pathLiveFrom, h.1]
  | cons b bs ih =>
    simp only [List.cons_append, pathLiveFrom, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih (s0 + boolSign b) h.2⟩

private lemma branchWeight_append (s : List Bool → ℝ) (pref p q : List Bool) :
    branchWeight s pref (p ++ q) = branchWeight s pref p * branchWeight s (pref ++ p) q := by
  induction p generalizing pref with
  | nil => simp [branchWeight]
  | cons b bs ih =>
    simp only [List.cons_append, branchWeight, ih, List.append_assoc, List.nil_append]
    ring

private lemma branchWeight_sign_eq (ε : List Bool → Bool) (p : List Bool) :
    branchWeight (fun q => boolSignR (ε q)) [] p =
      if p = activePath ε p.length then 1 else 0 := by
  induction p using List.reverseRecOn with
  | nil => simp [branchWeight, activePath]
  | append_singleton p b ih =>
    rw [branchWeight_append, List.nil_append, ih]
    simp only [List.length_append, List.length_singleton, activePath, branchWeight, mul_one]
    by_cases hp : p = activePath ε p.length
    · rw [ite_eq_left_iff.mpr (fun h => absurd hp h)]
      by_cases hb : b = ε (activePath ε p.length)
      · subst hb
        have heq : p ++ [ε (activePath ε p.length)] = activePath ε p.length ++ [ε (activePath ε p.length)] :=
          congrArg (· ++ _) hp
        rw [ite_eq_left_iff.mpr (fun h => absurd heq h), ← hp]
        cases ε p <;> simp [boolSignR]
      · have hne : p ++ [b] ≠ activePath ε p.length ++ [ε (activePath ε p.length)] := by
          intro h
          have := List.append_inj_right' h rfl
          exact hb (List.singleton_injective this)
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
        rw [← hp] at hb
        cases h1 : b <;> cases h2 : ε p <;> rw [h1, h2] at hb
        · exact absurd rfl hb
        · norm_num [boolSignR]
        · norm_num [boolSignR]
        · exact absurd rfl hb
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hp), zero_mul]
      have hne : p ++ [b] ≠ activePath ε p.length ++ [ε (activePath ε p.length)] := by
        intro h
        exact hp (List.append_inj_left' h rfl)
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]

private lemma treeH_sign_eval (B m : ℕ) (ε : List Bool → Bool)
    (hlive : pathLiveFrom B 0 (activePath ε (m - 1)) = true)
    (p : List Bool) (hp : p.length < m) :
    treeH B (fun q => boolSignR (ε q)) p =
      if p = activePath ε p.length then boolSignR (ε p) else 0 := by
  unfold treeH
  rw [branchWeight_sign_eq]
  by_cases h2 : p = activePath ε p.length
  · have hlive_p : pathLiveFrom B 0 p = true := by
      rw [h2]
      by_cases heq : p.length = m - 1
      · rwa [heq]
      · rcases activePath_append_of_lt ε (show p.length < m - 1 by omega) with ⟨q, hq⟩
        rw [hq] at hlive
        exact pathLiveFrom_prefix B 0 (activePath ε p.length) _ hlive
    rw [ite_eq_left_iff.mpr (fun h => absurd hlive_p h),
        ite_eq_left_iff.mpr (fun h => absurd h2 h), mul_one]
    exact (ite_eq_left_iff.mpr (fun h => absurd h2 h)).symm
  · rw [ite_eq_right_iff.mpr (fun h => absurd h h2), mul_zero, ite_self]
    exact (ite_eq_right_iff.mpr (fun h => absurd h h2)).symm

private lemma activePath_inj (ε : List Bool → Bool) : Function.Injective (activePath ε) := by
  intro k l h
  have := congrArg List.length h
  simpa [activePath_length] using this

private lemma filter_treeNodes_sum_eq (B m : ℕ) (ε : List Bool → Bool)
    (hlive : pathLiveFrom B 0 (activePath ε (m - 1)) = true) (j : ℕ) :
    (((treeNodes m).filter fun p => decide (inorder m p ≤ j)).map
      (treeH B (fun q => boolSignR (ε q)))).sum =
    ∑ k : Fin m, if inorder m (activePath ε k) ≤ j then boolSignR (ε (activePath ε k)) else 0 := by
  have hnodup : ((treeNodes m).filter fun p => decide (inorder m p ≤ j)).Nodup :=
    (treeNodes_nodup m).filter _
  rw [← List.sum_toFinset _ hnodup]
  set F : Finset (List Bool) :=
    ((treeNodes m).filter fun p => decide (inorder m p ≤ j)).toFinset
  set img : Finset (List Bool) := Finset.univ.image fun k : Fin m => activePath ε k
  have hsub : img.filter (fun p => inorder m p ≤ j) ⊆ F := by
    intro p hp
    simp only [Finset.mem_filter, img, Finset.mem_image, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨⟨k, rfl⟩, hle⟩
    simp only [F, List.mem_toFinset, List.mem_filter, mem_treeNodes_iff, activePath_length,
      decide_eq_true_eq]
    exact ⟨k.2, hle⟩
  have hzero : ∀ p ∈ F, p ∉ img.filter (fun p => inorder m p ≤ j) →
      treeH B (fun q => boolSignR (ε q)) p = 0 := by
    intro p hp hnot
    simp only [F, List.mem_toFinset, List.mem_filter, mem_treeNodes_iff, decide_eq_true_eq] at hp
    rw [treeH_sign_eval B m ε hlive p hp.1]
    split_ifs with heq
    · exfalso
      apply hnot
      simp only [Finset.mem_filter, img, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨⟨⟨p.length, hp.1⟩, heq.symm⟩, hp.2⟩
    · rfl
  rw [← Finset.sum_subset hsub hzero, Finset.sum_filter,
      Finset.sum_image (fun k1 _ k2 _ h => Fin.ext (activePath_inj ε h))]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hle
  · rw [treeH_sign_eval B m ε hlive (activePath ε k) (by rw [activePath_length]; exact k.2)]
    simp [activePath_length]
  · rfl

private lemma tree_prefix_peak (m B : ℕ) (ε : List Bool → Bool) (hm : 1 ≤ m) (_hB : 1 ≤ B)
    (hlive : pathLiveFrom B 0 (activePath ε (m - 1)) = true) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 2 ^ m - 1 ∧
      (m : ℝ) / 3 ≤
        |(((treeNodes m).filter fun p => decide (inorder m p ≤ j)).map
            (treeH B (fun q => boolSignR (ε q)))).sum| := by
  have hsum : ∀ j : ℕ,
      (((treeNodes m).filter fun p => decide (inorder m p ≤ j)).map
        (treeH B (fun q => boolSignR (ε q)))).sum =
      ∑ k : Fin m, if inorder m (activePath ε k) ≤ j then boolSignR (ε (activePath ε k)) else 0 :=
    filter_treeNodes_sum_eq B m ε hlive
  set Pos : Finset (Fin m) := Finset.univ.filter fun k => ε (activePath ε k) = true
  set P : ℕ := Pos.card
  have hP_le : P ≤ m := by
    calc P = Pos.card := rfl
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
      _ = m := Fintype.card_fin m
  have h2m_ge1 : 1 ≤ 2 ^ m - 1 := by
    have : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
    omega
  have hsep : ∀ (l k : Fin m), ε (activePath ε l) = true → ε (activePath ε k) = false →
      inorder m (activePath ε l) < inorder m (activePath ε k) := by
    intro l k hl hk
    rcases lt_trichotomy (l : ℕ) (k : ℕ) with hlt | heq | hgt
    · rcases activePath_append_of_lt ε hlt with ⟨q, hq⟩
      rw [hl] at hq
      have hlen : (activePath ε l ++ true :: q).length < m := by
        rw [← hq, activePath_length]; exact k.2
      rw [hq]
      exact inorder_right_gt m (activePath ε l) q hlen
    · have : l = k := Fin.ext heq
      subst this
      rw [hl] at hk; cases hk
    · rcases activePath_append_of_lt ε hgt with ⟨q, hq⟩
      rw [hk] at hq
      have hlen : (activePath ε k ++ false :: q).length < m := by
        rw [← hq, activePath_length]; exact l.2
      rw [hq]
      exact inorder_left_lt m (activePath ε k) q hlen
  have hfull : ∑ k : Fin m,
      (if inorder m (activePath ε k) ≤ 2 ^ m - 1 then boolSignR (ε (activePath ε k)) else 0) =
      2 * (P : ℝ) - (m : ℝ) := by
    have hall : ∀ k : Fin m, inorder m (activePath ε k) ≤ 2 ^ m - 1 := fun k =>
      (inorder_bounds m (activePath ε k) (by rw [activePath_length]; exact k.2)).2
    have h1 : ∑ k : Fin m,
        (if inorder m (activePath ε k) ≤ 2 ^ m - 1 then boolSignR (ε (activePath ε k)) else 0) =
        ∑ k : Fin m, boolSignR (ε (activePath ε k)) :=
      Finset.sum_congr rfl fun k _ => ite_eq_left_iff.mpr fun h => absurd (hall k) h
    rw [h1]
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
      (fun k => ε (activePath ε k) = true) (fun k => boolSignR (ε (activePath ε k)))).symm
    rw [hsplit]
    have hpos_sum : ∑ k ∈ Pos, boolSignR (ε (activePath ε k)) = (P : ℝ) := by
      have : ∑ k ∈ Pos, boolSignR (ε (activePath ε k)) = ∑ _k ∈ Pos, (1 : ℝ) :=
        Finset.sum_congr rfl fun k hk => by
          have := (Finset.mem_filter.mp hk).2
          simp [boolSignR, this]
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hneg_card : (Finset.univ.filter fun k : Fin m => ¬ ε (activePath ε k) = true).card = m - P := by
      have hc := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin m))) (p := fun k => ε (activePath ε k) = true)
      have hP_def : P = (Finset.univ.filter fun k : Fin m => ε (activePath ε k) = true).card := rfl
      rw [Finset.card_univ, Fintype.card_fin] at hc
      omega
    have hneg_sum : ∑ k ∈ Finset.univ.filter (fun k : Fin m => ¬ ε (activePath ε k) = true),
        boolSignR (ε (activePath ε k)) = -((m - P : ℕ) : ℝ) := by
      have : ∑ k ∈ Finset.univ.filter (fun k : Fin m => ¬ ε (activePath ε k) = true),
          boolSignR (ε (activePath ε k)) =
          ∑ _k ∈ Finset.univ.filter (fun k : Fin m => ¬ ε (activePath ε k) = true), (-1 : ℝ) :=
        Finset.sum_congr rfl fun k hk => by
          have hfalse : ε (activePath ε k) = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hk).2
          simp [boolSignR, hfalse]
      rw [this, Finset.sum_const, nsmul_eq_mul, hneg_card]; ring
    rw [hpos_sum, hneg_sum, Nat.cast_sub hP_le]
    ring
  by_cases hP_ge : (m : ℝ) / 3 ≤ (P : ℝ)
  · have hP_pos : 0 < P := by
      have : (0 : ℝ) < (P : ℝ) := by
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      exact_mod_cast this
    have hPos_ne : Pos.Nonempty := Finset.card_pos.mp hP_pos
    rcases Finset.exists_max_image Pos (fun l => inorder m (activePath ε l)) hPos_ne with
      ⟨lmax, hlmax_mem, hlmax_ge⟩
    set j : ℕ := inorder m (activePath ε lmax)
    have hj_bd := inorder_bounds m (activePath ε lmax) (by rw [activePath_length]; exact lmax.2)
    refine ⟨j, hj_bd.1, hj_bd.2, ?_⟩
    rw [hsum j]
    have hval : ∑ k : Fin m,
        (if inorder m (activePath ε k) ≤ j then boolSignR (ε (activePath ε k)) else 0) = (P : ℝ) := by
      have hiff : ∀ k : Fin m, inorder m (activePath ε k) ≤ j ↔ k ∈ Pos := by
        intro k
        constructor
        · intro hle
          by_contra hk_not
          have hk_false : ε (activePath ε k) = false := by
            simp only [Pos, Finset.mem_filter, Finset.mem_univ, true_and] at hk_not
            exact Bool.eq_false_iff.mpr hk_not
          have hlmax_true : ε (activePath ε lmax) = true := (Finset.mem_filter.mp hlmax_mem).2
          have hlt := hsep lmax k hlmax_true hk_false
          omega
        · intro hk_in
          exact hlmax_ge k hk_in
      calc ∑ k : Fin m, (if inorder m (activePath ε k) ≤ j then boolSignR (ε (activePath ε k)) else 0)
          = ∑ k : Fin m, if k ∈ Pos then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hk : k ∈ Pos
            · have hk1 := (hiff k).mpr hk
              simp [hk, hk1, boolSignR, (Finset.mem_filter.mp hk).2]
            · have hk0 : ¬ inorder m (activePath ε k) ≤ j := fun h => hk ((hiff k).mp h)
              simp [hk, hk0]
        _ = (P : ℝ) := by rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hval, abs_of_nonneg (Nat.cast_nonneg P)]
    exact hP_ge
  · refine ⟨2 ^ m - 1, h2m_ge1, le_rfl, ?_⟩
    rw [hsum (2 ^ m - 1), hfull]
    have hlt : (P : ℝ) < (m : ℝ) / 3 := not_le.mp hP_ge
    rw [abs_of_neg (by linarith)]
    linarith

/-! ### Part 4: Discrete Kolmogorov Stopping, Mean-Value `16/63` Constant, and Aperture Pigeonhole -/

private lemma walkSum_last (m : ℕ) (ω : Fin (m + 1) → Bool) :
    walkSum ω (m + 1) = walkSum (fun i : Fin m => ω i.castSucc) m + boolSign (ω (Fin.last m)) := by
  unfold walkSum
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [Nat.lt_succ_of_lt i.2, i.2]
  · simp

private lemma sum_walkSum_sq (m : ℕ) :
    ∑ ω : Fin m → Bool, (walkSum ω m) ^ 2 = (m : ℤ) * 2 ^ m := by
  induction m with
  | zero => simp [walkSum]
  | succ m ih =>
    let e : (Fin (m + 1) → Bool) ≃ (Fin m → Bool) × Bool :=
      { toFun := fun ω => (fun i => ω i.castSucc, ω (Fin.last m))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun ω => by
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [Fin.snoc_last]
          · simp [Fin.snoc_castSucc]
        right_inv := fun ⟨f, b⟩ => by
          ext i
          · simp [Fin.snoc_castSucc]
          · simp [Fin.snoc_last] }
    rw [← Equiv.sum_comp e.symm]
    rw [Fintype.sum_prod_type]
    have hstep : ∀ f : Fin m → Bool,
        ∑ b : Bool, (walkSum (e.symm (f, b)) (m + 1)) ^ 2 =
          2 * (walkSum f m) ^ 2 + 2 := by
      intro f
      rw [Fintype.sum_bool]
      have hT : walkSum (e.symm (f, true)) (m + 1) = walkSum f m + 1 := by
        rw [walkSum_last]
        simp [e, Fin.snoc_last, Fin.snoc_castSucc, boolSign]
      have hF : walkSum (e.symm (f, false)) (m + 1) = walkSum f m - 1 := by
        rw [walkSum_last]
        simp [e, Fin.snoc_last, Fin.snoc_castSucc, boolSign, sub_eq_add_neg]
      rw [hT, hF]
      ring
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, ih, Finset.sum_const,
      Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

private def flipTail {m : ℕ} (k : ℕ) (ω : Fin m → Bool) : Fin m → Bool :=
  fun i => if (i : ℕ) < k then ω i else !(ω i)

private lemma flipTail_invol {m : ℕ} (k : ℕ) (ω : Fin m → Bool) :
    flipTail k (flipTail k ω) = ω := by
  ext i
  simp only [flipTail]
  split_ifs <;> simp

private lemma walkSum_flipTail_le {m : ℕ} (k j : ℕ) (hjk : j ≤ k) (ω : Fin m → Bool) :
    walkSum (flipTail k ω) j = walkSum ω j := by
  unfold walkSum
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hij : (i : ℕ) < j
  · have hik : (i : ℕ) < k := Nat.lt_of_lt_of_le hij hjk
    simp [flipTail, hij, hik]
  · simp [hij]

private lemma walkSum_flipTail_tail {m : ℕ} (k : ℕ) (ω : Fin m → Bool) :
    walkSum (flipTail k ω) m - walkSum (flipTail k ω) k = -(walkSum ω m - walkSum ω k) := by
  have hdiff : ∀ ω' : Fin m → Bool,
      walkSum ω' m - walkSum ω' k = ∑ i : Fin m, if k ≤ (i : ℕ) then boolSign (ω' i) else 0 := by
    intro ω'
    unfold walkSum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hik : (i : ℕ) < k
    · have hnot : ¬ k ≤ (i : ℕ) := not_le.mpr hik
      simp [i.2, hik, hnot]
    · have hle : k ≤ (i : ℕ) := not_lt.mp hik
      simp [i.2, hik, hle]
  rw [hdiff, hdiff, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hik : k ≤ (i : ℕ)
  · simp only [hik, ↓reduceIte, flipTail, not_lt.mpr hik]
    cases ω i <;> decide
  · simp [hik]

private lemma discrete_kolmogorov (m B : ℕ) :
    (Finset.univ.filter (hitsBarrier B (m := m))).card * B ^ 2 ≤ m * 2 ^ m := by
  let firstHit : Fin (m + 1) → Finset (Fin m → Bool) := fun k =>
    Finset.univ.filter fun ω =>
      B ≤ (walkSum ω k).natAbs ∧ ∀ j : Fin (m + 1), j < k → (walkSum ω j).natAbs < B
  have hdisj : ((Finset.univ : Finset (Fin (m + 1))) : Set (Fin (m + 1))).PairwiseDisjoint firstHit := by
    intro k1 _ k2 _ hne
    change Disjoint (firstHit k1) (firstHit k2)
    rw [Finset.disjoint_left]
    intro ω h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    rcases lt_trichotomy k1 k2 with hlt | heq | hgt
    · have := h2'.2 k1 hlt; omega
    · exact hne heq
    · have := h1'.2 k2 hgt; omega
  have hunion : Finset.univ.filter (hitsBarrier B (m := m)) =
      Finset.univ.biUnion firstHit := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, firstHit,
      hitsBarrier]
    constructor
    · intro ⟨k, hk⟩
      have hex : ∃ n : ℕ, ∃ _hn : n < m + 1, B ≤ (walkSum ω n).natAbs := ⟨k.1, k.2, hk⟩
      classical
      let n0 := Nat.find hex
      have hn0_spec := Nat.find_spec hex
      rcases hn0_spec with ⟨hn0_lt, hn0_ge⟩
      refine ⟨⟨n0, hn0_lt⟩, hn0_ge, fun j hj => ?_⟩
      by_contra hge
      have hle : B ≤ (walkSum ω j.1).natAbs := Nat.le_of_not_lt hge
      have hmin := Nat.find_min hex (show j.1 < n0 from hj)
      exact hmin ⟨j.2, hle⟩
    · rintro ⟨k, hk, _⟩
      exact ⟨k, hk⟩
  have hpart : ∀ k : Fin (m + 1),
      ((firstHit k).card : ℤ) * (B : ℤ) ^ 2 ≤ ∑ ω ∈ firstHit k, (walkSum ω m) ^ 2 := by
    intro k
    have hcross : ∑ ω ∈ firstHit k, walkSum ω k * (walkSum ω m - walkSum ω k) = 0 := by
      let e : Equiv.Perm (Fin m → Bool) :=
        { toFun := flipTail k.1
          invFun := flipTail k.1
          left_inv := flipTail_invol k.1
          right_inv := flipTail_invol k.1 }
      have hmem : ∀ ω, ω ∈ firstHit k ↔ e ω ∈ firstHit k := fun ω => by
        simp only [firstHit, Finset.mem_filter, Finset.mem_univ, true_and, e, Equiv.coe_fn_mk]
        rw [walkSum_flipTail_le k.1 k.1 le_rfl]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, fun j hj => ?_⟩
          rw [walkSum_flipTail_le k.1 j.1 (Nat.le_of_lt hj)]
          exact h2 j hj
        · rintro ⟨h1, h2⟩
          refine ⟨h1, fun j hj => ?_⟩
          have := h2 j hj
          rwa [walkSum_flipTail_le k.1 j.1 (Nat.le_of_lt hj)] at this
      have hneg : ∑ ω ∈ firstHit k, walkSum ω k * (walkSum ω m - walkSum ω k) =
          -(∑ ω ∈ firstHit k, walkSum ω k * (walkSum ω m - walkSum ω k)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_nbij e (fun ω hω => (hmem ω).mp hω) (fun _ _ _ _ h => e.injective h)
          (fun ω hω => ⟨e ω, (hmem (e ω)).mpr (by simpa [e, flipTail_invol] using Finset.mem_coe.mp hω),
            by simp [e, flipTail_invol]⟩) (fun ω _ => ?_)
        simp only [e, Equiv.coe_fn_mk]
        rw [walkSum_flipTail_tail k.1, walkSum_flipTail_le k.1 k.1 le_rfl]
        ring
      omega
    have hsq_ge : ∑ ω ∈ firstHit k, (walkSum ω k) ^ 2 ≤ ∑ ω ∈ firstHit k, (walkSum ω m) ^ 2 := by
      have hexp : ∀ ω : Fin m → Bool, (walkSum ω m) ^ 2 =
          (walkSum ω k) ^ 2 + 2 * (walkSum ω k * (walkSum ω m - walkSum ω k)) +
            (walkSum ω m - walkSum ω k) ^ 2 := fun ω => by ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero]
      have hnn : 0 ≤ ∑ ω ∈ firstHit k, (walkSum ω m - walkSum ω k) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hB_le : ((firstHit k).card : ℤ) * (B : ℤ) ^ 2 ≤ ∑ ω ∈ firstHit k, (walkSum ω k) ^ 2 := by
      calc ((firstHit k).card : ℤ) * (B : ℤ) ^ 2
          = ∑ _ω ∈ firstHit k, (B : ℤ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ ω ∈ firstHit k, (walkSum ω k) ^ 2 := by
            refine Finset.sum_le_sum fun ω hω => ?_
            have hge : B ≤ (walkSum ω k).natAbs := (Finset.mem_filter.mp hω).2.1
            have hgeZ : |(B : ℤ)| ≤ |(walkSum ω k)| := by
              rw [abs_of_nonneg (Nat.cast_nonneg B), ← Int.natCast_natAbs]
              exact_mod_cast hge
            exact sq_le_sq.mpr hgeZ
    exact le_trans hB_le hsq_ge
  have htot : ((Finset.univ.filter (hitsBarrier B (m := m))).card : ℤ) * (B : ℤ) ^ 2 ≤
      (m : ℤ) * 2 ^ m := by
    rw [hunion, Finset.card_biUnion hdisj, Nat.cast_sum, Finset.sum_mul]
    calc ∑ k : Fin (m + 1), ((firstHit k).card : ℤ) * (B : ℤ) ^ 2
        ≤ ∑ k : Fin (m + 1), ∑ ω ∈ firstHit k, (walkSum ω m) ^ 2 :=
          Finset.sum_le_sum fun k _ => hpart k
      _ = ∑ ω ∈ Finset.univ.biUnion firstHit, (walkSum ω m) ^ 2 :=
          (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ ω : Fin m → Bool, (walkSum ω m) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ = (m : ℤ) * 2 ^ m := sum_walkSum_sq m
  exact_mod_cast htot

private lemma bernoulli_rpow_ge_one (t p : ℝ) (ht : 0 ≤ t) (hp : 1 ≤ p) :
    1 + p * (t - 1) ≤ t ^ p := by
  have hp0 : 0 < p := by linarith
  have hw1 : 0 ≤ 1 / p := by positivity
  have hw2 : 0 ≤ 1 - 1 / p := by
    have : 1 / p ≤ 1 := (div_le_one hp0).mpr hp
    linarith
  have hsum : 1 / p + (1 - 1 / p) = 1 := by ring
  have hy := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 (Real.rpow_nonneg ht p) zero_le_one hsum
  rw [← Real.rpow_mul ht, mul_one_div_cancel (ne_of_gt hp0), Real.rpow_one,
      Real.one_rpow, mul_one, mul_one] at hy
  have hmul := mul_le_mul_of_nonneg_left hy (le_of_lt hp0)
  have hrew : p * (1 / p * t ^ p + (1 - 1 / p)) = t ^ p + p - 1 := by
    field_simp
    ring
  rw [hrew] at hmul
  linarith

private lemma mean_value_one_sub_rpow (lam u : ℝ) (hlam : 0 < lam) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4) :
    |1 - (1 - u) ^ lam| ≤ lam * max 1 ((3 / 4 : ℝ) ^ (lam - 1)) * u := by
  have h1u_pos : 0 < 1 - u := by linarith
  have h1u_le1 : (1 - u) ^ lam ≤ 1 := by
    calc (1 - u) ^ lam ≤ (1 : ℝ) ^ lam := Real.rpow_le_rpow (le_of_lt h1u_pos) (by linarith) (le_of_lt hlam)
      _ = 1 := Real.one_rpow lam
  rw [abs_of_nonneg (by linarith)]
  by_cases hl1 : 1 ≤ lam
  · have hbern := bernoulli_rpow_ge_one (1 - u) lam (le_of_lt h1u_pos) hl1
    have h1 : 1 - (1 - u) ^ lam ≤ lam * u := by linarith
    have hmax : (1 : ℝ) ≤ max 1 ((3 / 4 : ℝ) ^ (lam - 1)) := le_max_left _ _
    have : lam * u ≤ lam * max 1 ((3 / 4 : ℝ) ^ (lam - 1)) * u := by
      have := mul_le_mul_of_nonneg_left hmax (le_of_lt hlam)
      nlinarith
    linarith
  · have hl_lt1 : lam < 1 := not_le.mp hl1
    have hinv_ge1 : 1 ≤ 1 / lam := (one_le_div hlam).mpr (le_of_lt hl_lt1)
    set x : ℝ := u / (1 - u)
    have hx0 : 0 ≤ x := div_nonneg hu0 (le_of_lt h1u_pos)
    have hbern := bernoulli_rpow_ge_one (1 + lam * x) (1 / lam) (by positivity) hinv_ge1
    have hlx : 1 + x ≤ (1 + lam * x) ^ (1 / lam) := by
      have : 1 + 1 / lam * (1 + lam * x - 1) = 1 + x := by field_simp; ring
      rwa [this] at hbern
    have hrpow : (1 + x) ^ lam ≤ 1 + lam * x := by
      calc (1 + x) ^ lam
          ≤ ((1 + lam * x) ^ (1 / lam)) ^ lam :=
            Real.rpow_le_rpow (by linarith) hlx (le_of_lt hlam)
        _ = (1 + lam * x) ^ ((1 / lam) * lam) := (Real.rpow_mul (by positivity) _ _).symm
        _ = 1 + lam * x := by
            have : (1 / lam) * lam = 1 := one_div_mul_cancel (ne_of_gt hlam)
            rw [this, Real.rpow_one]
    have h1x : 1 + x = (1 - u)⁻¹ := by
      simp only [x]
      field_simp
      ring
    rw [h1x, Real.inv_rpow (le_of_lt h1u_pos)] at hrpow
    have hmul := mul_le_mul_of_nonneg_left hrpow (le_of_lt (Real.rpow_pos_of_pos h1u_pos lam))
    have hcancel : (1 - u) ^ lam * ((1 - u) ^ lam)⁻¹ = 1 :=
      mul_inv_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos h1u_pos lam))
    rw [hcancel] at hmul
    have hterm : (1 - u) ^ lam * (lam * x) = lam * (1 - u) ^ (lam - 1) * u := by
      simp only [x]
      have hpow : (1 - u) ^ lam * (1 - u)⁻¹ = (1 - u) ^ (lam - 1) := by
        rw [Real.rpow_sub h1u_pos, Real.rpow_one, div_eq_mul_inv]
      calc (1 - u) ^ lam * (lam * (u / (1 - u)))
          = lam * ((1 - u) ^ lam * (1 - u)⁻¹) * u := by ring
        _ = lam * (1 - u) ^ (lam - 1) * u := by rw [hpow]
    have hbound : 1 - (1 - u) ^ lam ≤ lam * (1 - u) ^ (lam - 1) * u := by
      rw [mul_add, mul_one, hterm] at hmul
      linarith
    have hmono : (1 - u) ^ (lam - 1) ≤ (3 / 4 : ℝ) ^ (lam - 1) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by linarith)
    have hmax : (3 / 4 : ℝ) ^ (lam - 1) ≤ max 1 ((3 / 4 : ℝ) ^ (lam - 1)) := le_max_right _ _
    have hle : (1 - u) ^ (lam - 1) ≤ max 1 ((3 / 4 : ℝ) ^ (lam - 1)) := le_trans hmono hmax
    have : lam * (1 - u) ^ (lam - 1) * u ≤ lam * max 1 ((3 / 4 : ℝ) ^ (lam - 1)) * u :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (le_of_lt hlam)) hu0
    linarith

private lemma geometric_tail_16_63 :
    (∑' k : ℕ, ((1 / 4 : ℝ) * ((64 : ℝ)⁻¹) ^ k)) = 16 / 63 := by
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private lemma mod4_pigeonhole (S : Finset ℤ) :
    ∃ T : Finset ℤ, T ⊆ S ∧ S.card ≤ 4 * T.card ∧
      ∀ j1 ∈ T, ∀ j2 ∈ T, j1 < j2 → j1 + 4 ≤ j2 := by
  let R : Finset ℤ := {0, 1, 2, 3}
  let bucket : ℤ → Finset ℤ := fun r => S.filter fun j => j % 4 = r
  have hsum : ∑ r ∈ R, (bucket r).card = S.card := by
    have hdisj : (R : Set ℤ).PairwiseDisjoint bucket := by
      intro r1 _ r2 _ hne
      change Disjoint (bucket r1) (bucket r2)
      rw [Finset.disjoint_left]
      intro j h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      exact hne (e1.symm.trans e2)
    rw [← Finset.card_biUnion hdisj]
    congr 1
    ext j
    simp only [Finset.mem_biUnion, bucket, Finset.mem_filter, R, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨_, _, hj, _⟩; exact hj
    · intro hj
      refine ⟨j % 4, ?_, hj, rfl⟩
      omega
  have hR_ne : R.Nonempty := ⟨0, by simp [R]⟩
  rcases Finset.exists_max_image R (fun r => (bucket r).card) hR_ne with ⟨r0, _hr0, hmax⟩
  refine ⟨bucket r0, Finset.filter_subset _ S, ?_, ?_⟩
  · calc S.card = ∑ r ∈ R, (bucket r).card := hsum.symm
      _ ≤ ∑ _r ∈ R, (bucket r0).card := Finset.sum_le_sum hmax
      _ = R.card * (bucket r0).card := by rw [Finset.sum_const, smul_eq_mul]
      _ = 4 * (bucket r0).card := by rfl
  · intro j1 h1 j2 h2 hlt
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    omega

private lemma aperture_sep_eight (j1 j2 : ℤ) (a1 a2 : ℝ) (hj : j1 + 4 ≤ j2)
    (_h1 : (2 : ℝ) ^ j1 ≤ a1) (h1' : a1 < (2 : ℝ) ^ (j1 + 1)) (h2 : (2 : ℝ) ^ j2 ≤ a2) :
    8 * a1 ≤ a2 := by
  have hpow : (8 : ℝ) * (2 : ℝ) ^ (j1 + 1) ≤ (2 : ℝ) ^ j2 := by
    have h8 : (8 : ℝ) * (2 : ℝ) ^ (j1 + 1) = (2 : ℝ) ^ (j1 + 4) := by
      have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℤ) := by norm_num
      rw [this, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; ring
    rw [h8]
    exact zpow_le_zpow_right₀ (by norm_num) hj
  linarith

theorem stopped_binary_tree_uniform_bound_and_inorder_peak :
    (∀ m : ℕ, (treeNodes m).length = 2 ^ m - 1 ∧ (treeNodes m).Nodup ∧
      ∀ p ∈ treeNodes m, p.length < m ∧ 1 ≤ inorder m p ∧ inorder m p ≤ 2 ^ m - 1) ∧
    (∀ m : ℕ, ∀ p ∈ treeNodes m, ∀ q ∈ treeNodes m, inorder m p = inorder m q → p = q) ∧
    (∀ (m : ℕ) (p q : List Bool), (p ++ false :: q).length < m →
      inorder m (p ++ false :: q) < inorder m p) ∧
    (∀ (m : ℕ) (p q : List Bool), (p ++ true :: q).length < m →
      inorder m p < inorder m (p ++ true :: q)) ∧
    (∀ (m B : ℕ) (s : List Bool → ℝ), 1 ≤ B → (∀ p, |s p| ≤ 1) →
      |((treeNodes m).map (treeH B s)).sum| ≤ (B : ℝ)) ∧
    (∀ (m B : ℕ) (ε : List Bool → Bool), 1 ≤ m → 1 ≤ B →
      pathLiveFrom B 0 (activePath ε (m - 1)) = true →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ 2 ^ m - 1 ∧
        (m : ℝ) / 3 ≤
          |(((treeNodes m).filter fun p => decide (inorder m p ≤ j)).map
              (treeH B (fun p => boolSignR (ε p)))).sum|) :=
  ⟨fun m => ⟨treeNodes_length m, treeNodes_nodup m, fun p hp =>
      let hlen := (mem_treeNodes_iff m p).mp hp
      ⟨hlen, inorder_bounds m p hlen⟩⟩,
   fun m p hp q hq heq =>
      inorder_inj m p q ((mem_treeNodes_iff m p).mp hp) ((mem_treeNodes_iff m q).mp hq) heq,
   inorder_left_lt,
   inorder_right_gt,
   tree_uniform_envelope,
   tree_prefix_peak⟩

theorem kolmogorov_stopping_bound_and_aperture_pigeonhole :
    (∀ (m B : ℕ), (Finset.univ.filter (hitsBarrier B (m := m))).card * B ^ 2 ≤ m * 2 ^ m) ∧
    (∀ (lam u : ℝ), 0 < lam → 0 ≤ u → u ≤ 1 / 4 →
      |1 - (1 - u) ^ lam| ≤ lam * max 1 ((3 / 4 : ℝ) ^ (lam - 1)) * u) ∧
    (∑' k : ℕ, ((1 / 4 : ℝ) * ((64 : ℝ)⁻¹) ^ k)) = 16 / 63 ∧
    (∀ (S : Finset ℤ), ∃ T : Finset ℤ, T ⊆ S ∧ S.card ≤ 4 * T.card ∧
      ∀ j1 ∈ T, ∀ j2 ∈ T, j1 < j2 → j1 + 4 ≤ j2) ∧
    (∀ (j1 j2 : ℤ) (a1 a2 : ℝ), j1 + 4 ≤ j2 →
      (2 : ℝ) ^ j1 ≤ a1 → a1 < (2 : ℝ) ^ (j1 + 1) →
      (2 : ℝ) ^ j2 ≤ a2 → 8 * a1 ≤ a2) :=
  ⟨discrete_kolmogorov, mean_value_one_sub_rpow, geometric_tail_16_63,
   mod4_pigeonhole, aperture_sep_eight⟩

end ConeMultiplier
