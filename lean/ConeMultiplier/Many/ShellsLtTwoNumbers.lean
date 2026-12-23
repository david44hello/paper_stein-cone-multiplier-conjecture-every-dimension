/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Many.Defs

/-!
# The size of the grid of apertures
-/

@[expose] public section

namespace ConeMultiplier.ShellsLt

open Set

/-- The number of the points of the grid. -/
noncomputable def gridSize (N c : ℕ) (R : ℝ) : ℕ := ((2 + c) * ⌈R⌉₊) ^ N

theorem four_le_ceil {R : ℝ} (hR : 4 ≤ R) : 4 ≤ ⌈R⌉₊ := by
  have h : (4 : ℝ) ≤ (⌈R⌉₊ : ℝ) := hR.trans (Nat.le_ceil R)
  exact_mod_cast h

theorem gridSize_pos (N c : ℕ) {R : ℝ} (hR : 4 ≤ R) : 0 < gridSize N c R :=
  pow_pos (Nat.mul_pos (by omega) (by linarith [four_le_ceil hR])) N

/-- The error between the points of the grid is small. -/
theorem grid_error {p : ℝ} (hp : 1 < p) {N : ℕ} (hN : 1 ≤ N * (1 - 1 / p)) (c : ℕ) {R : ℝ}
    (hR : 4 ≤ R) :
    (1 / (gridSize N c R : ℝ)) ^ (1 - 1 / p) * (c : ℝ) ^ (1 / p) * R ≤ 1 := by
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hr := Nat.le_ceil R
  set u : ℝ := (2 + c) * (⌈R⌉₊ : ℝ) with hu
  have hu1 : 1 ≤ u := by nlinarith
  have hu0 : 0 < u := by linarith
  have hH : (gridSize N c R : ℝ) = u ^ N := by
    rw [gridSize, hu]
    push_cast
    rfl
  have h1 : u ≤ (u ^ N) ^ (1 - 1 / p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
    exact (Real.rpow_one u).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hu1 hN)
  have h2 : (c : ℝ) ^ (1 / p) ≤ 2 + c := by
    have h3 : (1 / p : ℝ) ≤ 1 := (div_le_one (by linarith)).2 hp.le
    calc (c : ℝ) ^ (1 / p) ≤ (2 + c : ℝ) ^ (1 / p) :=
          Real.rpow_le_rpow hc (by linarith) (by positivity)
      _ ≤ (2 + c : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) h3
      _ = _ := Real.rpow_one _
  have hw : 0 < (u ^ N) ^ (1 - 1 / p) := by positivity
  rw [hH, Real.div_rpow zero_le_one (by positivity), Real.one_rpow, mul_assoc, div_mul_eq_mul_div,
    one_mul, div_le_one hw]
  refine le_trans ?_ h1
  exact mul_le_mul h2 hr (by linarith) (by linarith)

theorem rootLog_pos (c : ℕ) : 0 < rootLog c := by
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  exact Real.sqrt_pos.2 (Real.log_pos (by linarith))

theorem rootLog_mono {c c' : ℕ} (h : c ≤ c') : rootLog c ≤ rootLog c' := by
  have h1 : (c : ℝ) ≤ c' := by exact_mod_cast h
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  exact Real.sqrt_le_sqrt (Real.log_le_log (by linarith) (by linarith))

/-- The logarithm of the size of the grid. -/
theorem rootLog_grid (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ℕ) (R : ℝ), 4 ≤ R →
      rootLog (c * (gridSize N c R + 1)) ≤ C * rootLog c * R ^ δ := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K : ℝ := 1 + (2 : ℝ) ^ (2 * δ) / (2 * δ) / Real.log 2 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨√((N + 2) * K), by positivity, fun c R hR => ?_⟩
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hR0 : 0 < R := by linarith
  have hr := Nat.le_ceil R
  have hr2 : (⌈R⌉₊ : ℝ) ≤ 2 * R := by linarith [Nat.ceil_lt_add_one hR0.le]
  set r : ℝ := (⌈R⌉₊ : ℝ) with hrdef
  set u : ℝ := (2 + c) * r with hu
  have hu2 : 2 + c ≤ u := by nlinarith
  have hu4 : 4 ≤ u := by nlinarith
  have hH : (gridSize N c R : ℝ) = u ^ N := by
    rw [gridSize, hu]
    push_cast
    rfl
  have hH1 : 1 ≤ u ^ N := one_le_pow₀ (by linarith)
  have h1 : 2 + ((c * (gridSize N c R + 1) : ℕ) : ℝ) ≤ u ^ (N + 2) := by
    push_cast
    rw [hH, pow_add]
    have h2 : 2 + c * (u ^ N + 1) ≤ (2 + c) * (2 * u ^ N) := by nlinarith
    have h3 : (2 + c) * (2 * u ^ N) ≤ u * (u * u ^ N) :=
      mul_le_mul hu2 (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
        (by linarith)
    calc _ ≤ _ := h2.trans h3
      _ = _ := by ring
  have hRδ : 1 ≤ R ^ (2 * δ) := Real.one_le_rpow (by linarith) (by positivity)
  have hLc : Real.log 2 ≤ Real.log (2 + c) := Real.log_le_log two_pos (by linarith)
  have hLc0 : 0 < Real.log (2 + c) := by linarith
  have h4 : Real.log r ≤ (2 : ℝ) ^ (2 * δ) / (2 * δ) * R ^ (2 * δ) := by
    calc Real.log r ≤ Real.log (2 * R) := Real.log_le_log (by linarith) hr2
      _ ≤ (2 * R) ^ (2 * δ) / (2 * δ) := Real.log_le_rpow_div (by linarith) (by positivity)
      _ = _ := by rw [Real.mul_rpow zero_le_two hR0.le]; ring
  have h5 : Real.log u ≤ K * Real.log (2 + c) * R ^ (2 * δ) := by
    rw [hu, Real.log_mul (by linarith) (by linarith)]
    have h6 : Real.log (2 + c) ≤ Real.log (2 + c) * R ^ (2 * δ) := le_mul_of_one_le_right hLc0.le hRδ
    set q := (2 : ℝ) ^ (2 * δ) / (2 * δ) with hq
    have hq0 : 0 ≤ q := by positivity
    have h7 : q ≤ q / Real.log 2 * Real.log (2 + c) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
      exact mul_le_mul_of_nonneg_left hLc hq0
    have h8 := h4.trans (mul_le_mul_of_nonneg_right h7 (by positivity : 0 ≤ R ^ (2 * δ)))
    calc _ ≤ _ := add_le_add h6 h8
      _ = _ := by rw [hK]; ring
  have h9 : Real.log (2 + ((c * (gridSize N c R + 1) : ℕ) : ℝ)) ≤
      (N + 2) * K * Real.log (2 + c) * R ^ (2 * δ) := by
    have h0 : (0 : ℝ) < 2 + ((c * (gridSize N c R + 1) : ℕ) : ℝ) := by positivity
    calc _ ≤ Real.log (u ^ (N + 2)) := Real.log_le_log h0 h1
      _ = (N + 2) * Real.log u := by rw [Real.log_pow]; push_cast; ring
      _ ≤ (N + 2) * (K * Real.log (2 + c) * R ^ (2 * δ)) := by gcongr
      _ = _ := by ring
  have h10 : √(R ^ (2 * δ)) = R ^ δ := by
    rw [mul_comm, Real.rpow_mul hR0.le, Real.rpow_two, Real.sqrt_sq (by positivity)]
  calc rootLog (c * (gridSize N c R + 1)) ≤ √((N + 2) * K * Real.log (2 + c) * R ^ (2 * δ)) :=
        Real.sqrt_le_sqrt h9
    _ = _ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), h10, rootLog]

end ConeMultiplier.ShellsLt
