/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Defs

/-!
# Choice of the constants and of the apertures of the blocks
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

/-- Constants `m, B, ε` of a block: the exceptional measure is small and the gain is large. -/
theorem exists_blockConstants (V : ℝ≥0) (β : ℕ) : ∃ (m B : ℕ) (ε : ℝ), 1 ≤ m ∧ 1 ≤ B ∧ 0 < ε ∧
    ((m : ℝ) / B ^ 2 + ε) * V ≤ (1 / 2) ^ β ∧
    (β : ℝ) * (2 ^ (β + 1) * B) ≤ (m : ℝ) / 3 - 1 - max 1 ((β : ℝ) + 1) := by
  obtain ⟨κ, hκ, hκV⟩ : ∃ κ : ℝ, 0 < κ ∧ 2 * κ * V ≤ (1 / 2) ^ β := by
    refine ⟨(1 / 2) ^ β / (2 * (V + 1)), by positivity, ?_⟩
    have hV : (0 : ℝ) ≤ V := V.2
    rw [show 2 * ((1 / 2 : ℝ) ^ β / (2 * (V + 1))) * V = (1 / 2) ^ β * (V / (V + 1)) by
      field_simp]
    exact mul_le_of_le_one_right (by positivity) (by rw [div_le_one (by positivity)]; linarith)
  set c₀ : ℕ := 3 * β * 2 ^ (β + 1) + 3 * (β + 3) with hc₀
  obtain ⟨B, hB⟩ := exists_nat_ge ((c₀ : ℝ) / κ + 1)
  have hB1 : (1 : ℝ) ≤ B := le_trans (by have : (0 : ℝ) ≤ c₀ / κ := by positivity
                                         linarith) hB
  have hB0 : (0 : ℝ) < B := by linarith
  refine ⟨3 * β * 2 ^ (β + 1) * B + 3 * (β + 3), B, κ, by omega, by exact_mod_cast hB1, hκ, ?_, ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ V.2) hκV
    have h1 : ((3 * β * 2 ^ (β + 1) * B + 3 * (β + 3) : ℕ) : ℝ) ≤ c₀ * B := by
      rw [hc₀]
      push_cast
      nlinarith [show (0 : ℝ) ≤ 3 * (β + 3) by positivity]
    have h2 : ((3 * β * 2 ^ (β + 1) * B + 3 * (β + 3) : ℕ) : ℝ) / B ^ 2 ≤ κ := by
      rw [div_le_iff₀ (by positivity)]
      have h3 : (c₀ : ℝ) ≤ κ * B := by
        have : (c₀ : ℝ) / κ ≤ B := by linarith
        rwa [div_le_iff₀ hκ, mul_comm] at this
      nlinarith
    linarith
  · rw [max_eq_right (by have : (0 : ℝ) ≤ β := Nat.cast_nonneg β
                         linarith)]
    push_cast
    nlinarith

theorem exists_dependent_seq {R : ℕ → ℕ → ℕ → Prop} (h : ∀ i K, ∃ k, K < k ∧ R i K k) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ i, R (i + 1) (k i) (k (i + 1)) ∧ R 0 0 (k 0) := by
  choose g hg hR using h
  let k : ℕ → ℕ := fun i => Nat.rec (g 0 0) (fun i x => g (i + 1) x) i
  exact ⟨k, strictMono_nat_of_lt_succ fun i => hg (i + 1) (k i), fun i => ⟨hR (i + 1) (k i), hR 0 0⟩⟩

/-- A subsequence of `a → ∞` with prescribed growth. -/
theorem exists_fast_atTop {a : ℕ → ℝ} (hlim : Tendsto a atTop atTop)
    (Y : ℕ → ℝ) : ∃ k : ℕ → ℕ, StrictMono k ∧ (∀ i, Y i ≤ a (k i)) ∧
      ∀ i i', i < i' → Y i' * a (k i) ≤ a (k i') := by
  obtain ⟨k, hk, h⟩ := exists_dependent_seq
    (R := fun i K k => Y i ≤ a k ∧ ∀ l ≤ K, Y i * a l ≤ a k) fun i K => by
      have h1 : ∀ᶠ k in atTop, K < k ∧ Y i ≤ a k ∧ ∀ l ∈ Finset.range (K + 1), Y i * a l ≤ a k :=
        (eventually_gt_atTop K).and ((hlim.eventually_ge_atTop _).and
          ((Finset.eventually_all _).2 fun l _ => hlim.eventually_ge_atTop _))
      obtain ⟨k, h2, h3, h4⟩ := h1.exists
      exact ⟨k, h2, h3, fun l hl => h4 l (Finset.mem_range.2 (by omega))⟩
  refine ⟨k, hk, fun i => ?_, fun i i' hi => ?_⟩
  · cases i with
    | zero => exact (h 0).2.1
    | succ i => exact (h i).1.1
  · cases i' with
    | zero => omega
    | succ i' => exact (h i').1.2 _ (hk.monotone (by omega))

/-- A subsequence of `a → 0` with prescribed decay. -/
theorem exists_fast_zero {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (hlim : Tendsto a atTop (𝓝 0))
    (Y : ℕ → ℝ) : ∃ k : ℕ → ℕ, StrictMono k ∧ (∀ i, Y i * a (k i) ≤ 1) ∧
      ∀ i i', i < i' → Y i' * a (k i') ≤ a (k i) := by
  have hev : ∀ (y : ℝ) {c : ℝ}, 0 < c → ∀ᶠ k in atTop, y * a k ≤ c := fun y c hc => by
    have h1 : Tendsto (fun k => y * a k) atTop (𝓝 0) := by simpa using hlim.const_mul y
    exact h1.eventually_le_const hc
  obtain ⟨k, hk, h⟩ := exists_dependent_seq
    (R := fun i K k => Y i * a k ≤ 1 ∧ ∀ l ≤ K, Y i * a k ≤ a l) fun i K => by
      have h1 : ∀ᶠ k in atTop, K < k ∧ Y i * a k ≤ 1 ∧
          ∀ l ∈ Finset.range (K + 1), Y i * a k ≤ a l :=
        (eventually_gt_atTop K).and ((hev _ one_pos).and
          ((Finset.eventually_all _).2 fun l _ => hev _ (ha l)))
      obtain ⟨k, h2, h3, h4⟩ := h1.exists
      exact ⟨k, h2, h3, fun l hl => h4 l (Finset.mem_range.2 (by omega))⟩
  refine ⟨k, hk, fun i => ?_, fun i i' hi => ?_⟩
  · cases i with
    | zero => exact (h 0).2.1
    | succ i => exact (h i).1.1
  · cases i' with
    | zero => omega
    | succ i' => exact (h i').1.2 _ (hk.monotone (by omega))

/-- The apertures of all blocks, for both kinds of sequences. Block `β` has `N β` apertures
`a (κ β j)`, increasing in `j` with ratios at least `8`. The indices of a later block are larger.
Seen from an aperture of one block, the apertures of another block are all larger by a factor `3`
or all smaller by a factor `X`; the same holds for the late blocks, seen from a fixed `b > 0`. -/
theorem exists_blocks {a : ℕ → ℝ} (ha : ∀ k, 0 < a k)
    (hlim : Tendsto a atTop atTop ∨ Tendsto a atTop (𝓝 0)) (N : ℕ → ℕ) (hN : ∀ β, 1 ≤ N β)
    {X : ℕ → ℝ} (hX1 : ∀ β, 1 ≤ X β) (hXm : Monotone X) :
    ∃ κ : (β : ℕ) → Fin (N β) → ℕ,
      (∀ β i j, i < j → 8 * a (κ β i) ≤ a (κ β j)) ∧
      (∀ β γ i j, β < γ → κ β i < κ γ j) ∧
      (∀ β γ, β ≠ γ → ∀ j, (∀ i, 3 * a (κ β j) ≤ a (κ γ i)) ∨
        ∀ i, X (max β γ) * a (κ γ i) ≤ a (κ β j)) ∧
      ∀ b : ℝ, 0 < b → ∀ᶠ γ in atTop, (∀ i, 3 * b ≤ a (κ γ i)) ∨
        ∀ i, X γ * a (κ γ i) ≤ b := by
  set s : ℕ → ℕ := fun β => ∑ γ ∈ Finset.range β, N γ with hs
  have hs1 : ∀ β, s (β + 1) = s β + N β := fun β => Finset.sum_range_succ _ _
  have hsm : Monotone s := monotone_nat_of_le_succ fun β => by rw [hs1]; omega
  have hsβ : ∀ β, β ≤ s β := fun β => by
    induction β with
    | zero => omega
    | succ β ih => rw [hs1]; have := hN β; omega
  have hsep : ∀ β γ, β < γ → s β + N β ≤ s γ := fun β γ h => by
    rw [← hs1]
    exact hsm h
  set Y : ℕ → ℝ := fun i => ((i : ℝ) + 1) * X i + 8 with hY
  have hYX : ∀ β i, β ≤ i → X β ≤ Y i := fun β i h => by
    have h1 := hXm h
    have h2 := hX1 i
    have h3 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    rw [hY]
    nlinarith
  have hY8 : ∀ i, 8 ≤ Y i := fun i => by
    have h2 := hX1 i
    have h3 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    rw [hY]
    nlinarith
  rcases hlim with hlim | hlim
  · obtain ⟨k, hk, hk1, hk2⟩ := exists_fast_atTop hlim Y
    refine ⟨fun β j => k (s β + j), fun β i j hij => ?_, fun β γ i j h => hk ?_,
      fun β γ hne j => ?_, fun b hb => ?_⟩
    · have h1 := hk2 (s β + i) (s β + j) (by have := Fin.lt_def.1 hij; omega)
      exact (mul_le_mul_of_nonneg_right (hY8 _) (ha _).le).trans h1
    · have := hsep β γ h
      omega
    · rcases lt_or_gt_of_ne hne with h | h
      · left
        intro i
        have h1 := hk2 (s β + j) (s γ + i) (by have := hsep β γ h; omega)
        refine le_trans (mul_le_mul_of_nonneg_right ?_ (ha _).le) h1
        linarith [hY8 (s γ + i)]
      · right
        intro i
        have h1 := hk2 (s γ + i) (s β + j) (by have := hsep γ β h; omega)
        rw [max_eq_left h.le]
        exact (mul_le_mul_of_nonneg_right (hYX β _ ((hsβ β).trans (by omega))) (ha _).le).trans h1
    · obtain ⟨M, hM⟩ := exists_nat_ge (3 * b)
      filter_upwards [eventually_ge_atTop M] with γ hγ
      left
      intro i
      refine hM.trans (le_trans ?_ (hk1 (s γ + i)))
      have h2 := hX1 (s γ + i)
      have h3 : (M : ℝ) ≤ ((s γ + i : ℕ) : ℝ) := by
        exact_mod_cast (hγ.trans (hsβ γ)).trans (by omega)
      have h4 : (0 : ℝ) ≤ ((s γ + i : ℕ) : ℝ) := Nat.cast_nonneg _
      simp only [hY]
      nlinarith
  · obtain ⟨k, hk, hk1, hk2⟩ := exists_fast_zero ha hlim Y
    refine ⟨fun β j => k (s β + (N β - 1 - j)), fun β i j hij => ?_, fun β γ i j h => hk ?_,
      fun β γ hne j => ?_, fun b hb => ?_⟩
    · have h1 := hk2 (s β + (N β - 1 - j)) (s β + (N β - 1 - i))
        (by have := Fin.lt_def.1 hij; omega)
      exact (mul_le_mul_of_nonneg_right (hY8 _) (ha _).le).trans h1
    · have := hsep β γ h
      omega
    · rcases lt_or_gt_of_ne hne with h | h
      · right
        intro i
        have h1 := hk2 (s β + (N β - 1 - j)) (s γ + (N γ - 1 - i))
          (by have := hsep β γ h; omega)
        rw [max_eq_right h.le]
        exact (mul_le_mul_of_nonneg_right (hYX γ _ ((hsβ γ).trans (by omega))) (ha _).le).trans h1
      · left
        intro i
        have h1 := hk2 (s γ + (N γ - 1 - i)) (s β + (N β - 1 - j))
          (by have := hsep γ β h; omega)
        refine le_trans (mul_le_mul_of_nonneg_right ?_ (ha _).le) h1
        linarith [hY8 (s β + (N β - 1 - j))]
    · obtain ⟨M, hM⟩ := exists_nat_ge (1 / b)
      filter_upwards [eventually_ge_atTop M] with γ hγ
      right
      intro i
      have h1 := hk1 (s γ + (N γ - 1 - i))
      set l := s γ + (N γ - 1 - i) with hl
      have h2 : X γ ≤ X l := hXm ((hsβ γ).trans (by omega))
      have h3 : 1 / b ≤ (l : ℝ) := hM.trans (by exact_mod_cast (hγ.trans (hsβ γ)).trans (by omega))
      have h4 : 1 ≤ b * l := by rwa [div_le_iff₀ hb, mul_comm] at h3
      have h5 := ha (k l)
      have h6 := hX1 l
      have h7 : (l : ℝ) * (X l * a (k l)) ≤ 1 := by
        refine le_trans ?_ h1
        rw [hY]
        have : 0 < X l * a (k l) := by positivity
        nlinarith
      have h8 : X l * a (k l) ≤ b := by
        have h9 : 0 < X l * a (k l) := by positivity
        nlinarith
      exact (mul_le_mul_of_nonneg_right h2 h5.le).trans h8

end ConeMultiplier
