/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.StoppedBinaryTree
public import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Tactic

/-!
# Zero-Custom-Definition `MvPolynomial` Realization of the Stopped Inorder Binary-Tree Engine (§5.1)

Lifts `stopped_binary_tree_uniform_bound_and_inorder_peak` and the discrete Kolmogorov stopping
inequality in `kolmogorov_stopping_bound_and_aperture_pigeonhole` to an existential family of
`N = 2^m - 1` multilinear polynomials `h : Fin N → MvPolynomial (Fin N) ℝ` with an ancestor-first
bijection `ord : Fin N ≃ Fin N` and the exact `2^{N-m}`-to-1 fiber lift of the stopping bound
`bad.card * B^2 ≤ m * 2^N` over all `2^N` fair sign vectors `ε : Fin N → Bool`.
-/

@[expose] public section

namespace ConeMultiplier

open scoped BigOperators Classical

private lemma mem_treeNodes_iff_len (m : ℕ) (p : List Bool) :
    p ∈ treeNodes m ↔ p.length < m := by
  induction m generalizing p with
  | zero => simp [treeNodes]
  | succ m ih =>
    cases p with
    | nil => simp [treeNodes]
    | cons b bs =>
      cases b <;> simp [treeNodes, ih]

private lemma idxOf_prefix_le :
    ∀ (m : ℕ) (u v : List Bool), u <+: v → v.length < m →
      (treeNodes m).idxOf u ≤ (treeNodes m).idxOf v
  | 0, _, _, _, hv => by omega
  | m + 1, u, v, hpre, hv => by
    cases u with
    | nil =>
      simp [treeNodes]
    | cons bu us =>
      cases v with
      | nil =>
        rcases hpre with ⟨t, ht⟩
        cases ht
      | cons bv vs =>
        rcases hpre with ⟨t, ht⟩
        simp only [List.cons_append, List.cons.injEq] at ht
        rcases ht with ⟨rfl, ht'⟩
        have hpre' : us <+: vs := ⟨t, ht'⟩
        have hvs : vs.length < m := by simpa using hv
        have hus : us.length < m := lt_of_le_of_lt hpre'.length_le hvs
        have ih := idxOf_prefix_le m us vs hpre' hvs
        have hu_mem : us ∈ treeNodes m := (mem_treeNodes_iff_len m us).mpr hus
        have hv_mem : vs ∈ treeNodes m := (mem_treeNodes_iff_len m vs).mpr hvs
        have hmap_idx : ∀ (b : Bool) (w : List Bool) (L : List (List Bool)),
            (L.map (b :: ·)).idxOf (b :: w) = L.idxOf w := by
          intro b w L
          induction L with
          | nil => rfl
          | cons x xs ihL =>
            simp only [List.map_cons, List.idxOf_cons]
            by_cases hxw : x = w
            · subst hxw; simp
            · have hne : (b :: x == b :: w) = false := by simp [hxw]
              have hne2 : (x == w) = false := by simp [hxw]
              simp [hne, hne2, ihL]
        cases bu
        · have h1 : (treeNodes (m + 1)).idxOf (false :: us) = 1 + (treeNodes m).idxOf us := by
            simp only [treeNodes, List.idxOf_cons, show ([] == false :: us) = false by rfl,
              Bool.false_eq_true, ↓reduceIte]
            rw [List.idxOf_append_of_mem (List.mem_map_of_mem hu_mem), hmap_idx]
            omega
          have h2 : (treeNodes (m + 1)).idxOf (false :: vs) = 1 + (treeNodes m).idxOf vs := by
            simp only [treeNodes, List.idxOf_cons, show ([] == false :: vs) = false by rfl,
              Bool.false_eq_true, ↓reduceIte]
            rw [List.idxOf_append_of_mem (List.mem_map_of_mem hv_mem), hmap_idx]
            omega
          omega
        · have hnot_u : true :: us ∉ (treeNodes m).map (false :: ·) := by
            simp
          have hnot_v : true :: vs ∉ (treeNodes m).map (false :: ·) := by
            simp
          have h1 : (treeNodes (m + 1)).idxOf (true :: us) =
              1 + ((treeNodes m).map (false :: ·)).length + (treeNodes m).idxOf us := by
            simp only [treeNodes, List.idxOf_cons, show ([] == true :: us) = false by rfl,
              Bool.false_eq_true, ↓reduceIte]
            rw [List.idxOf_append_of_notMem hnot_u, hmap_idx]
            omega
          have h2 : (treeNodes (m + 1)).idxOf (true :: vs) =
              1 + ((treeNodes m).map (false :: ·)).length + (treeNodes m).idxOf vs := by
            simp only [treeNodes, List.idxOf_cons, show ([] == true :: vs) = false by rfl,
              Bool.false_eq_true, ↓reduceIte]
            rw [List.idxOf_append_of_notMem hnot_v, hmap_idx]
            omega
          omega

private lemma branchWeight_abs_le_one (s : List Bool → ℝ) (hs : ∀ p, |s p| ≤ 1) :
    ∀ (pref rest : List Bool), 0 ≤ branchWeight s pref rest ∧ branchWeight s pref rest ≤ 1
  | _, [] => by simp [branchWeight]
  | pref, b :: bs => by
    have ⟨hlo, hhi⟩ := branchWeight_abs_le_one s hs (pref ++ [b]) bs
    have hsp := abs_le.mp (hs pref)
    have hf_lo : 0 ≤ (1 + boolSignR b * s pref) / 2 := by
      cases b <;> simp [boolSignR] <;> linarith
    have hf_hi : (1 + boolSignR b * s pref) / 2 ≤ 1 := by
      cases b <;> simp [boolSignR] <;> linarith
    simp only [branchWeight]
    exact ⟨mul_nonneg hf_lo hlo, by nlinarith⟩

private lemma branchPoly_aux {m : ℕ} (inordEquiv : {p : List Bool // p ∈ treeNodes m} ≃ Fin (2 ^ m - 1)) :
    ∀ (pref rest : List Bool), pref.length + rest.length < m →
      ∃ P : MvPolynomial (Fin (2 ^ m - 1)) ℝ,
        (∀ d ∈ P.support,
          (∀ i, d i ≤ 1) ∧
          (∀ i, d i ≠ 0 → ∃ k : ℕ, k < rest.length ∧ (inordEquiv.symm i).1 = pref ++ rest.take k)) ∧
        (∀ s : Fin (2 ^ m - 1) → ℝ,
          MvPolynomial.eval s P =
            branchWeight (fun p => if hp : p ∈ treeNodes m then s (inordEquiv ⟨p, hp⟩) else 0) pref rest)
  | pref, [], _ =>
    ⟨1,
      ⟨fun d hd => by
          have hd0 : d = 0 := by
            by_contra hne
            exact (MvPolynomial.mem_support_iff.mp hd) (by simp [MvPolynomial.coeff_one, Ne.symm hne])
          subst hd0
          exact ⟨fun _ => by simp, fun _ h => absurd rfl h⟩,
       fun _ => by simp [branchWeight]⟩⟩
  | pref, b :: bs, hlen => by
    have hpref_mem : pref ∈ treeNodes m := (mem_treeNodes_iff_len m pref).mpr (by simp at hlen; omega)
    let v : Fin (2 ^ m - 1) := inordEquiv ⟨pref, hpref_mem⟩
    have hv_path : (inordEquiv.symm v).1 = pref := by simp [v]
    have hnext : (pref ++ [b]).length + bs.length < m := by simp at hlen ⊢; omega
    rcases branchPoly_aux inordEquiv (pref ++ [b]) bs hnext with ⟨Q, hQ_supp, hQ_eval⟩
    let F : MvPolynomial (Fin (2 ^ m - 1)) ℝ :=
      MvPolynomial.C ((1 : ℝ) / 2) + MvPolynomial.C (boolSignR b / 2) * MvPolynomial.X v
    refine ⟨F * Q, ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_add.mp (MvPolynomial.support_mul F Q hd) with ⟨d1, hd1, d2, hd2, rfl⟩
      have hd1_cases : d1 = 0 ∨ d1 = Finsupp.single v 1 := by
        have h1 := MvPolynomial.support_add hd1
        rcases Finset.mem_union.mp h1 with hL | hR
        · left
          by_contra hne
          exact (MvPolynomial.mem_support_iff.mp hL) (by simp [MvPolynomial.coeff_C, Ne.symm hne])
        · right
          by_contra hne
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] at hR
          exact hR (by simp [Ne.symm hne])
      have ⟨hQ1, hQ2⟩ := hQ_supp d2 hd2
      have hd2_v : d2 v = 0 := by
        by_contra hne
        rcases hQ2 v hne with ⟨k, _, hk⟩
        have hlen_eq := congrArg List.length hk
        rw [hv_path] at hlen_eq
        simp at hlen_eq
      refine ⟨fun i => ?_, fun i hi => ?_⟩
      · rcases hd1_cases with rfl | rfl
        · simpa using hQ1 i
        · by_cases hiv : i = v
          · subst hiv; simp [hd2_v]
          · simp [Finsupp.single_eq_of_ne hiv]; exact hQ1 i
      · rcases hd1_cases with rfl | rfl
        · simp only [zero_add] at hi
          rcases hQ2 i hi with ⟨k, hk_lt, hk_eq⟩
          refine ⟨k + 1, by simp; omega, ?_⟩
          simpa [List.take_succ_cons, List.append_assoc] using hk_eq
        · by_cases hiv : i = v
          · subst hiv
            exact ⟨0, by simp, by simp [hv_path]⟩
          · have hi2 : d2 i ≠ 0 := by
              simpa [Finsupp.add_apply, Finsupp.single_eq_of_ne hiv] using hi
            rcases hQ2 i hi2 with ⟨k, hk_lt, hk_eq⟩
            refine ⟨k + 1, by simp; omega, ?_⟩
            simpa [List.take_succ_cons, List.append_assoc] using hk_eq
    · intro s
      rw [map_mul, hQ_eval s]
      simp only [F, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, branchWeight,
        dite_eq_left, hpref_mem, v]
      ring

private lemma activePath_len (ε : List Bool → Bool) : ∀ k : ℕ, (activePath ε k).length = k
  | 0 => rfl
  | k + 1 => by simp [activePath, activePath_len ε k]

private lemma pathLiveFrom_iff_prefix_sums (B : ℕ) :
    ∀ (s0 : ℤ) (p : List Bool),
      pathLiveFrom B s0 p = true ↔
        ∀ (i : ℕ) (_hi : i ≤ p.length),
          (s0 + ((p.take i).map boolSign).sum).natAbs < B
  | s0, [] => by
    simp [pathLiveFrom]
  | s0, b :: bs => by
    simp only [pathLiveFrom, Bool.and_eq_true, decide_eq_true_eq, pathLiveFrom_iff_prefix_sums B]
    constructor
    · rintro ⟨h0, hrest⟩ i hi
      cases i with
      | zero => simpa using h0
      | succ j =>
        have hj : j ≤ bs.length := by simpa using hi
        have := hrest j hj
        simpa [List.take_succ_cons, add_assoc] using this
    · intro hall
      refine ⟨by simpa using hall 0 (Nat.zero_le _), fun j hj => ?_⟩
      have := hall (j + 1) (by simp; omega)
      simpa [List.take_succ_cons, add_assoc] using this

private lemma list_sum_map_boolSign_ofFn {m : ℕ} (ω : Fin m → Bool) :
    ∀ (k : ℕ) (hk : k ≤ m),
      ((List.ofFn (fun i : Fin k => ω ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)).map boolSign).sum =
        walkSum ω k
  | 0, _ => by
    simp [walkSum]
  | k + 1, hk => by
    have ih := list_sum_map_boolSign_ofFn ω k (by omega)
    rw [List.ofFn_succ', List.concat_eq_append, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton]
    have hleft :
        (List.ofFn (fun i : Fin k => ω ⟨(i.castSucc : Fin (k + 1)).1,
            Nat.lt_of_lt_of_le (i.castSucc : Fin (k + 1)).2 hk⟩)).map boolSign =
          (List.ofFn (fun i : Fin k => ω ⟨i.1, Nat.lt_of_lt_of_le i.2 (by omega)⟩)).map boolSign := by
      rfl
    rw [hleft, ih]
    unfold walkSum
    have hsplit : ∀ j : Fin m,
        (if (j : ℕ) < k + 1 then boolSign (ω j) else 0) =
          (if (j : ℕ) < k then boolSign (ω j) else 0) +
            (if j = ⟨k, by omega⟩ then boolSign (ω j) else 0) := by
      intro j
      by_cases h1 : (j : ℕ) < k
      · have hne : j ≠ ⟨k, by omega⟩ := fun h => by
          have hv : (j : ℕ) = k := congrArg Fin.val h
          omega
        have h2 : (j : ℕ) < k + 1 := by omega
        simp [h1, h2, hne]
      · by_cases h2 : (j : ℕ) = k
        · have hj : j = ⟨k, by omega⟩ := Fin.ext h2
          simp [hj]
        · have hne : j ≠ ⟨k, by omega⟩ := fun h => h2 (congrArg Fin.val h)
          have h3 : ¬ (j : ℕ) < k + 1 := by omega
          simp [h1, hne, h3]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl

private lemma activePath_eq_ofFn_trace (m : ℕ) (ε : List Bool → Bool) :
    ∀ (k : ℕ) (_hk : k ≤ m),
      activePath ε k =
        List.ofFn (fun i : Fin k => ε (activePath ε i.1))
  | 0, _ => by simp [activePath]
  | k + 1, hk => by
    simp only [activePath, List.ofFn_succ', List.concat_eq_append]
    congr 1
    exact activePath_eq_ofFn_trace m ε k (by omega)

private lemma m_le_two_pow_sub_one : ∀ m : ℕ, 1 ≤ m → m ≤ 2 ^ m - 1
  | 0, hm => by omega
  | 1, _ => by decide
  | m + 2, _ => by
    have ih := m_le_two_pow_sub_one (m + 1) (by omega)
    have h2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
    have hp : 2 ≤ 2 ^ (m + 1) := Nat.le_self_pow (by omega) 2
    omega

/-- Zero-custom-definition `MvPolynomial` realization of Lemma 5.1 & Proposition 5.2:
stopped inorder binary-tree multilinear polynomials with ancestor-first triangularity,
uniform `[-1, 1]^N` envelope `≤ B`, and exact `2^{N-m}` fiber-lifted Kolmogorov stopping bound. -/
theorem stopped_binary_tree_mvpolynomial_and_kolmogorov :
    ∀ (m B : ℕ), 1 ≤ m → 1 ≤ B →
      let N : ℕ := 2 ^ m - 1
      ∃ (h : Fin N → MvPolynomial (Fin N) ℝ) (ord : Fin N ≃ Fin N),
        (∀ (j : Fin N) (d : Fin N →₀ ℕ), d ∈ (h j).support →
          (∀ i : Fin N, d i ≤ 1) ∧ d j = 1 ∧ (∀ i : Fin N, d i ≠ 0 → ord i ≤ ord j)) ∧
        (∀ s : Fin N → ℝ, (∀ i : Fin N, |s i| ≤ 1) →
          (∀ j : Fin N, |MvPolynomial.eval s (h j)| ≤ 1) ∧
          |∑ j : Fin N, MvPolynomial.eval s (h j)| ≤ (B : ℝ)) ∧
        (Finset.univ.filter fun ε : Fin N → Bool =>
          ¬ ∃ k : Fin N, (m : ℝ) / 3 ≤
            |∑ j : Fin N, if j ≤ k then
              MvPolynomial.eval (fun i => if ε i then (1 : ℝ) else -1) (h j) else 0|).card
          * B ^ 2 ≤ m * 2 ^ N := by
  intro m B hm hB
  dsimp only
  set N : ℕ := 2 ^ m - 1
  have hMain := stopped_binary_tree_uniform_bound_and_inorder_peak
  have hLen : (treeNodes m).length = N := (hMain.1 m).1
  have hNodup : (treeNodes m).Nodup := (hMain.1 m).2.1
  have hBds : ∀ p ∈ treeNodes m, p.length < m ∧ 1 ≤ inorder m p ∧ inorder m p ≤ N := (hMain.1 m).2.2
  have hInj : ∀ p ∈ treeNodes m, ∀ q ∈ treeNodes m, inorder m p = inorder m q → p = q := hMain.2.1 m
  -- Build inorder equivalence `inordEquiv : {p // p ∈ treeNodes m} ≃ Fin N`
  have : Fintype {p : List Bool // p ∈ treeNodes m} :=
    Fintype.ofList ((treeNodes m).attach) (fun x => List.mem_attach _ x)
  have hCardNodes : Fintype.card {p : List Bool // p ∈ treeNodes m} = N := by
    rw [Fintype.card_of_subtype (treeNodes m).toFinset (fun x => by simp)]
    rw [List.toFinset_card_of_nodup hNodup, hLen]
  let toInord : {p : List Bool // p ∈ treeNodes m} → Fin N :=
    fun p => ⟨inorder m p.1 - 1, by
      have ⟨_, h1, h2⟩ := hBds p.1 p.2
      omega⟩
  have htoInord_inj : Function.Injective toInord := by
    intro p q hpq
    have hval : inorder m p.1 - 1 = inorder m q.1 - 1 := congrArg Fin.val hpq
    have hp1 := (hBds p.1 p.2).2.1
    have hq1 := (hBds q.1 q.2).2.1
    exact Subtype.ext (hInj p.1 p.2 q.1 q.2 (by omega))
  let inordEquiv : {p : List Bool // p ∈ treeNodes m} ≃ Fin N :=
    Equiv.ofBijective toInord
      ((Fintype.bijective_iff_injective_and_card toInord).mpr ⟨htoInord_inj, by simp [hCardNodes]⟩)
  -- Build pre-order equivalence `preEquiv : {p // p ∈ treeNodes m} ≃ Fin N` via `idxOf`
  let toPre : {p : List Bool // p ∈ treeNodes m} → Fin N :=
    fun p => ⟨(treeNodes m).idxOf p.1, by rw [← hLen]; exact List.idxOf_lt_length_of_mem p.2⟩
  have htoPre_inj : Function.Injective toPre := by
    intro p q hpq
    have hval : (treeNodes m).idxOf p.1 = (treeNodes m).idxOf q.1 := congrArg Fin.val hpq
    have hp_lt : (treeNodes m).idxOf p.1 < (treeNodes m).length := List.idxOf_lt_length_of_mem p.2
    have hq_lt : (treeNodes m).idxOf q.1 < (treeNodes m).length := List.idxOf_lt_length_of_mem q.2
    have hget : (treeNodes m)[(treeNodes m).idxOf p.1]'hp_lt = (treeNodes m)[(treeNodes m).idxOf q.1]'hq_lt := by
      simp [hval]
    rw [List.getElem_idxOf, List.getElem_idxOf] at hget
    exact Subtype.ext hget
  let preEquiv : {p : List Bool // p ∈ treeNodes m} ≃ Fin N :=
    Equiv.ofBijective toPre
      ((Fintype.bijective_iff_injective_and_card toPre).mpr ⟨htoPre_inj, by simp [hCardNodes]⟩)
  let ord : Fin N ≃ Fin N := inordEquiv.symm.trans preEquiv
  -- Build branch polynomials for every `j : Fin N`
  have hBP : ∀ j : Fin N,
      ∃ P : MvPolynomial (Fin N) ℝ,
        (∀ d ∈ P.support,
          (∀ i, d i ≤ 1) ∧
          (∀ i, d i ≠ 0 → ∃ k : ℕ, k < (inordEquiv.symm j).1.length ∧
            (inordEquiv.symm i).1 = (inordEquiv.symm j).1.take k)) ∧
        (∀ s : Fin N → ℝ,
          MvPolynomial.eval s P =
            branchWeight (fun p => if hp : p ∈ treeNodes m then s (inordEquiv ⟨p, hp⟩) else 0)
              [] (inordEquiv.symm j).1) := by
    intro j
    have hj_len : ([] : List Bool).length + (inordEquiv.symm j).1.length < m := by
      simpa using (hBds _ (inordEquiv.symm j).2).1
    simpa using branchPoly_aux inordEquiv [] (inordEquiv.symm j).1 hj_len
  choose BP hBP_supp hBP_eval using hBP
  let h : Fin N → MvPolynomial (Fin N) ℝ :=
    fun j => if pathLiveFrom B 0 (inordEquiv.symm j).1 then MvPolynomial.X j * BP j else 0
  have hEval : ∀ (s : Fin N → ℝ) (j : Fin N),
      MvPolynomial.eval s (h j) =
        treeH B (fun p => if hp : p ∈ treeNodes m then s (inordEquiv ⟨p, hp⟩) else 0)
          (inordEquiv.symm j).1 := by
    intro s j
    simp only [h, treeH]
    by_cases hlive : pathLiveFrom B 0 (inordEquiv.symm j).1 = true
    · simp only [hlive, ↓reduceIte, map_mul, MvPolynomial.eval_X, hBP_eval j s,
        (inordEquiv.symm j).2, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
    · simp [hlive]
  refine ⟨h, ord, ?_, ?_, ?_⟩
  -- (1) Support multilinearity, carrier linearity, and ancestor-first triangularity
  · intro j d hd
    simp only [h] at hd
    split_ifs at hd with hlive
    · rcases Finset.mem_add.mp (MvPolynomial.support_mul (MvPolynomial.X j) (BP j) hd) with
        ⟨d1, hd1, d2, hd2, rfl⟩
      have hd1_eq : d1 = Finsupp.single j 1 := by
        simpa [MvPolynomial.support_X] using hd1
      subst hd1_eq
      have ⟨hBP1, hBP2⟩ := hBP_supp j d2 hd2
      have hd2_j : d2 j = 0 := by
        by_contra hne
        rcases hBP2 j hne with ⟨k, hk_lt, hk_eq⟩
        have := congrArg List.length hk_eq
        simp at this
        omega
      refine ⟨fun i => ?_, by simp [hd2_j], fun i hi => ?_⟩
      · by_cases hij : i = j
        · subst hij; simp [hd2_j]
        · simp [Finsupp.single_eq_of_ne hij]; exact hBP1 i
      · by_cases hij : i = j
        · subst hij; exact le_rfl
        · have hi2 : d2 i ≠ 0 := by
            simpa [Finsupp.add_apply, Finsupp.single_eq_of_ne hij] using hi
          rcases hBP2 i hi2 with ⟨k, _, hk_eq⟩
          have hpre : (inordEquiv.symm i).1 <+: (inordEquiv.symm j).1 := by
            rw [hk_eq]
            exact List.take_prefix k _
          have hj_len : (inordEquiv.symm j).1.length < m := (hBds _ (inordEquiv.symm j).2).1
          exact idxOf_prefix_le m (inordEquiv.symm i).1 (inordEquiv.symm j).1 hpre hj_len
    · simp at hd
  -- (2) Individual |h_j(s)| ≤ 1 and uniform stopped-walk bound |∑_j h_j(s)| ≤ B
  · intro s hs
    let sList : List Bool → ℝ := fun p => if hp : p ∈ treeNodes m then s (inordEquiv ⟨p, hp⟩) else 0
    have hsList : ∀ p, |sList p| ≤ 1 := by
      intro p
      simp only [sList]
      split_ifs with hp
      · exact hs _
      · norm_num
    refine ⟨fun j => ?_, ?_⟩
    · rw [hEval s j]
      change |treeH B sList (inordEquiv.symm j).1| ≤ 1
      simp only [treeH]
      split_ifs with hlive
      · have ⟨hlo, hhi⟩ := branchWeight_abs_le_one sList hsList [] (inordEquiv.symm j).1
        rw [abs_mul, abs_of_nonneg hlo]
        have hmul := mul_le_mul (hsList (inordEquiv.symm j).1) hhi hlo (by norm_num)
        linarith
      · norm_num
    · have hsum_eq :
          ∑ j : Fin N, MvPolynomial.eval s (h j) = ((treeNodes m).map (treeH B sList)).sum := by
        simp_rw [hEval s]
        rw [← List.sum_toFinset _ hNodup]
        refine Finset.sum_bij (fun j _ => (inordEquiv.symm j).1) ?_ ?_ ?_ ?_
        · intro j _; exact List.mem_toFinset.mpr (inordEquiv.symm j).2
        · intro j1 _ j2 _ heq
          exact inordEquiv.symm.injective (Subtype.ext heq)
        · intro p hp
          have hp' : p ∈ treeNodes m := List.mem_toFinset.mp hp
          exact ⟨inordEquiv ⟨p, hp'⟩, Finset.mem_univ _, by simp⟩
        · intro _ _; rfl
      rw [hsum_eq]
      exact hMain.2.2.2.2.1 m B sList hB hsList
  -- (3) Exact 2^{N-m}-to-1 fiber lift of Kolmogorov's maximal inequality
  · let toSign : (Fin N → Bool) → (Fin N → ℝ) := fun ε i => if ε i then 1 else -1
    let badN : Finset (Fin N → Bool) :=
      Finset.univ.filter fun ε : Fin N → Bool =>
        ¬ ∃ k : Fin N, (m : ℝ) / 3 ≤
          |∑ j : Fin N, if j ≤ k then MvPolynomial.eval (toSign ε) (h j) else 0|
    let traceWalk : (Fin N → Bool) → (Fin m → Bool) := fun ε =>
      let εList : List Bool → Bool := fun p => if hp : p ∈ treeNodes m then ε (inordEquiv ⟨p, hp⟩) else false
      fun k => εList (activePath εList k.1)
    let hitN : Finset (Fin N → Bool) :=
      Finset.univ.filter fun ε : Fin N → Bool => hitsBarrier B (traceWalk ε)
    -- Step 3a: badN ⊆ hitN
    have hsub : badN ⊆ hitN := by
      intro ε hε
      simp only [badN, Finset.mem_filter, Finset.mem_univ, true_and] at hε
      simp only [hitN, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hnotHit
      apply hε
      let εList : List Bool → Bool := fun p => if hp : p ∈ treeNodes m then ε (inordEquiv ⟨p, hp⟩) else false
      have hlive : pathLiveFrom B 0 (activePath εList (m - 1)) = true := by
        rw [pathLiveFrom_iff_prefix_sums B]
        intro i hi
        rw [activePath_len] at hi
        have hEq := activePath_eq_ofFn_trace m εList (m - 1) (by omega)
        have htake : (activePath εList (m - 1)).take i =
            List.ofFn (fun r : Fin i => traceWalk ε ⟨r.1, by omega⟩) := by
          rw [hEq]
          apply List.ext_getElem
          · simp; omega
          · intro idx h1 h2
            simp [traceWalk, εList]
        rw [htake, zero_add, list_sum_map_boolSign_ofFn (traceWalk ε) i (by omega)]
        by_contra hge
        push Not at hge
        exact hnotHit ⟨⟨i, by omega⟩, hge⟩
      rcases hMain.2.2.2.2.2 m B εList hm hB hlive with ⟨j0, hj0_lo, hj0_hi, hpeak⟩
      refine ⟨⟨j0 - 1, by omega⟩, ?_⟩
      have hsum_eq :
          (((treeNodes m).filter fun p => decide (inorder m p ≤ j0)).map
              (treeH B (fun p => boolSignR (εList p)))).sum =
            ∑ j : Fin N, if j ≤ ⟨j0 - 1, by omega⟩ then MvPolynomial.eval (toSign ε) (h j) else 0 := by
        have hfnodup : ((treeNodes m).filter fun p => decide (inorder m p ≤ j0)).Nodup :=
          hNodup.filter _
        rw [← List.sum_toFinset _ hfnodup, ← Finset.sum_filter]
        refine Finset.sum_bij (fun p hp => inordEquiv ⟨p, (List.mem_filter.mp (List.mem_toFinset.mp hp)).1⟩)
          ?_ ?_ ?_ ?_
        · intro p hp
          have hp' := List.mem_filter.mp (List.mem_toFinset.mp hp)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have h1 : inorder m p ≤ j0 := decide_eq_true_eq.mp hp'.2
          have hp1 : 1 ≤ inorder m p := (hBds p hp'.1).2.1
          change inorder m p - 1 ≤ j0 - 1
          omega
        · intro p1 hp1 p2 hp2 heq
          have := inordEquiv.injective heq
          exact congrArg Subtype.val this
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨(inordEquiv.symm j).1, ?_, by simp⟩
          rw [List.mem_toFinset, List.mem_filter]
          refine ⟨(inordEquiv.symm j).2, decide_eq_true_eq.mpr ?_⟩
          have hj_inord : (inordEquiv ⟨(inordEquiv.symm j).1, (inordEquiv.symm j).2⟩).1 = j.1 := by
            simp
          have hlo : 1 ≤ inorder m (inordEquiv.symm j).1 := (hBds _ (inordEquiv.symm j).2).2.1
          change inorder m (inordEquiv.symm j).1 - 1 = j.1 at hj_inord
          have hjle : j.1 ≤ j0 - 1 := hj
          omega
        · intro p hp
          have hp_mem : p ∈ treeNodes m := (List.mem_filter.mp (List.mem_toFinset.mp hp)).1
          rw [hEval (toSign ε) (inordEquiv ⟨p, hp_mem⟩)]
          simp only [Equiv.symm_apply_apply]
          have hbw : ∀ (pref rest : List Bool), pref.length + rest.length < m →
              branchWeight (fun q => boolSignR (εList q)) pref rest =
                branchWeight (fun q => if hq : q ∈ treeNodes m then toSign ε (inordEquiv ⟨q, hq⟩) else 0) pref rest := by
            intro pref rest
            induction rest generalizing pref with
            | nil => intro _; simp [branchWeight]
            | cons b bs ih =>
              intro hlt
              have hpm : pref ∈ treeNodes m := (mem_treeNodes_iff_len m pref).mpr (by simp at hlt; omega)
              simp only [branchWeight, ih (pref ++ [b]) (by simp at hlt ⊢; omega)]
              congr 1
              simp only [εList, hpm, ↓reduceDIte, boolSignR, toSign]
          simp only [treeH]
          split_ifs with hl
          · rw [hbw [] p (by simpa using (hBds p hp_mem).1)]
            simp only [εList, hp_mem, ↓reduceDIte, boolSignR, toSign]
          · rfl
      simpa [hsum_eq] using hpeak
    -- Step 3b: Every fiber of `traceWalk` has exact cardinality `2 ^ (N - m)`
    have hfiber : ∀ ω : Fin m → Bool,
        (Finset.univ.filter fun ε : Fin N → Bool => traceWalk ε = ω).card = 2 ^ (N - m) := by
      intro ω
      let nodeAt : Fin m → Fin N := fun k =>
        inordEquiv ⟨List.ofFn (fun i : Fin k.1 => ω ⟨i.1, Nat.lt_trans i.2 k.2⟩),
          (mem_treeNodes_iff_len m _).mpr (by simp)⟩
      have hnodeAt_inj : Function.Injective nodeAt := by
        intro k1 k2 heq
        have hsub := congrArg (fun x => (inordEquiv.symm x).1.length) heq
        simp [nodeAt] at hsub
        exact Fin.ext hsub
      have hiff : ∀ ε : Fin N → Bool, traceWalk ε = ω ↔ ∀ k : Fin m, ε (nodeAt k) = ω k := by
        intro ε
        let εList : List Bool → Bool := fun p => if hp : p ∈ treeNodes m then ε (inordEquiv ⟨p, hp⟩) else false
        constructor
        · intro htr k
          have hpath : activePath εList k.1 = List.ofFn (fun i : Fin k.1 => ω ⟨i.1, Nat.lt_trans i.2 k.2⟩) := by
            rw [activePath_eq_ofFn_trace m εList k.1 (le_of_lt k.2)]
            apply List.ext_getElem
            · simp
            · intro r hr1 hr2
              have htr_r := congrFun htr ⟨r, by simp at hr1; omega⟩
              simpa [traceWalk, εList] using htr_r
          have htr_k := congrFun htr k
          simp only [traceWalk] at htr_k
          rw [hpath] at htr_k
          have hmem : List.ofFn (fun i : Fin k.1 => ω ⟨i.1, Nat.lt_trans i.2 k.2⟩) ∈ treeNodes m :=
            (mem_treeNodes_iff_len m _).mpr (by simp)
          simpa [nodeAt, hmem] using htr_k
        · intro hall
          have hpath : ∀ (k : ℕ) (hk : k ≤ m),
              activePath εList k = List.ofFn (fun i : Fin k => ω ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩) := by
            intro k
            induction k with
            | zero => intro _; simp [activePath]
            | succ k ih =>
              intro hk
              simp only [activePath, List.ofFn_succ', List.concat_eq_append]
              rw [ih (by omega)]
              congr 1
              have hmem : List.ofFn (fun i : Fin k => ω ⟨i.1, Nat.lt_of_lt_of_le i.2 (by omega)⟩) ∈ treeNodes m :=
                (mem_treeNodes_iff_len m _).mpr (by simp; omega)
              have hk' := hall ⟨k, hk⟩
              simpa [εList, nodeAt, hmem] using hk'
          funext k
          simp only [traceWalk]
          rw [hpath k.1 (le_of_lt k.2)]
          have hmem : List.ofFn (fun i : Fin k.1 => ω ⟨i.1, Nat.lt_trans i.2 k.2⟩) ∈ treeNodes m :=
            (mem_treeNodes_iff_len m _).mpr (by simp)
          simpa [nodeAt, hmem] using hall k
      let S : Finset (Fin N) := Finset.univ.image nodeAt
      have hScard : S.card = m := by
        rw [Finset.card_image_of_injective _ hnodeAt_inj, Finset.card_univ, Fintype.card_fin]
      have hComplCard : Sᶜ.card = N - m := by
        rw [Finset.card_compl, Fintype.card_fin, hScard]
      -- Biject `{ε | traceWalk ε = ω}` with `(Sᶜ → Bool)`
      have hbij : (Finset.univ.filter fun ε : Fin N → Bool => traceWalk ε = ω).card =
          Fintype.card ({j : Fin N // j ∈ Sᶜ} → Bool) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij (fun ε _ (j : {j : Fin N // j ∈ Sᶜ}) => ε j.1) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro ε1 h1 ε2 h2 heq
          have h1' := (hiff ε1).mp (Finset.mem_filter.mp h1).2
          have h2' := (hiff ε2).mp (Finset.mem_filter.mp h2).2
          funext j
          by_cases hj : j ∈ S
          · rcases Finset.mem_image.mp hj with ⟨k, _, rfl⟩
            rw [h1' k, h2' k]
          · have hjc : j ∈ Sᶜ := Finset.mem_compl.mpr hj
            exact congrFun heq ⟨j, hjc⟩
        · intro g _
          let ε0 : Fin N → Bool := fun j =>
            if hj : j ∈ S then ω (Finset.mem_image.mp hj).choose
            else g ⟨j, Finset.mem_compl.mpr hj⟩
          refine ⟨ε0, ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, (hiff ε0).mpr fun k => ?_⟩
            have hmem : nodeAt k ∈ S := Finset.mem_image_of_mem nodeAt (Finset.mem_univ k)
            simp only [ε0, hmem, ↓reduceDIte]
            have hch := (Finset.mem_image.mp hmem).choose_spec.2
            rw [hnodeAt_inj hch]
          · funext ⟨j, hjc⟩
            have hnot : j ∉ S := Finset.mem_compl.mp hjc
            simp [ε0, hnot]
      rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hComplCard]
    -- Step 3c: Sum fiber cardinalities over `hitsBarrier B` and apply Kolmogorov's maximal inequality
    have hhit_card : hitN.card = (Finset.univ.filter (hitsBarrier B (m := m))).card * 2 ^ (N - m) := by
      have hpart : hitN.card =
          ∑ ω ∈ Finset.univ.filter (hitsBarrier B (m := m)),
            (Finset.univ.filter fun ε : Fin N → Bool => traceWalk ε = ω).card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := traceWalk)
          (t := Finset.univ.filter (hitsBarrier B (m := m)))]
        · refine Finset.sum_congr rfl fun ω hω => ?_
          rw [Finset.sum_const, smul_eq_mul, mul_one]
          congr 1
          ext ε
          simp only [hitN, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
          constructor
          · intro ⟨_, heq⟩; exact heq
          · intro heq; exact ⟨by rwa [heq], heq⟩
        · intro ε hε
          simp only [hitN, Finset.mem_filter, Finset.mem_univ, true_and] at hε ⊢
          exact hε
      rw [hpart]
      simp_rw [hfiber, Finset.sum_const, smul_eq_mul]
    have hkolm := kolmogorov_stopping_bound_and_aperture_pigeonhole.1 m B
    have hm_le_N : m ≤ N := m_le_two_pow_sub_one m hm
    calc badN.card * B ^ 2
        ≤ hitN.card * B ^ 2 := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
      _ = ((Finset.univ.filter (hitsBarrier B (m := m))).card * B ^ 2) * 2 ^ (N - m) := by
          rw [hhit_card]; ring
      _ ≤ (m * 2 ^ m) * 2 ^ (N - m) := Nat.mul_le_mul_right _ hkolm
      _ = m * (2 ^ m * 2 ^ (N - m)) := by ring
      _ = m * 2 ^ (m + (N - m)) := by rw [← pow_add]
      _ = m * 2 ^ N := by rw [Nat.add_sub_cancel' hm_le_N]

end ConeMultiplier
