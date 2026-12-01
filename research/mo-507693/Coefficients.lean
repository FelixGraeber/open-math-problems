import Mathlib

namespace RamanujanHarmonic

noncomputable def a (n : ℕ) : ℝ :=
  (Nat.centralBinom n : ℝ) ^ 3 / 64 ^ n

noncomputable def b (n : ℕ) : ℝ :=
  6 * ((harmonic (2 * n) : ℝ) - (harmonic n : ℝ)) * a n

theorem a_zero : a 0 = 1 := by norm_num [a]

theorem b_zero : b 0 = 0 := by norm_num [b]

theorem a_recurrence (n : ℕ) :
    ((n : ℝ) + 1) ^ 3 * a (n + 1) = ((n : ℝ) + 1 / 2) ^ 3 * a n := by
  have hc : ((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ) =
      2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  simp only [a, pow_succ (64 : ℝ)]
  field_simp
  linear_combination (norm := ring1) 8 * congrArg (fun x : ℝ => x^3) hc

theorem harmonic_increment (n : ℕ) :
    6 * (((harmonic (2 * (n + 1)) : ℝ) - (harmonic (n + 1) : ℝ)) -
      ((harmonic (2 * n) : ℝ) - (harmonic n : ℝ))) =
        3 * (1 / ((n : ℝ) + 1 / 2) - 1 / ((n : ℝ) + 1)) := by
  rw [show 2 * (n+1) = (2*n+1)+1 by omega]
  simp only [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
  push_cast
  field_simp
  ring

theorem b_recurrence (n : ℕ) :
    ((n : ℝ) + 1) ^ 3 * b (n + 1) - ((n : ℝ) + 1 / 2) ^ 3 * b n =
      3 * (((n : ℝ) + 1 / 2) ^ 2 * a n -
        ((n : ℝ) + 1) ^ 2 * a (n + 1)) := by
  let u : ℝ := (n : ℝ) + 1
  let v : ℝ := (n : ℝ) + 1 / 2
  have hu : u ≠ 0 := by dsimp [u]; positivity
  have hv : v ≠ 0 := by dsimp [v]; positivity
  let h (k : ℕ) : ℝ := (harmonic (2*k) : ℝ) - (harmonic k : ℝ)
  have ha : u ^ 3 * a (n + 1) = v ^ 3 * a n := a_recurrence n
  have hh : 6 * (h (n + 1) - h n) = 3 * (1/v - 1/u) := harmonic_increment n
  change u^3 * (6 * h (n+1) * a (n+1)) - v^3 * (6 * h n * a n) =
    3 * (v^2 * a n - u^2 * a (n+1))
  calc
    _ = (6 * (h (n+1) - h n)) * (v^3 * a n) := by linear_combination (6 * h (n+1)) * ha
    _ = 3 * (v ^ 3 * a n / v - u ^ 3 * a (n+1) / u) := by rw [hh, ha]; ring
    _ = _ := by field_simp

theorem harmonic_diff_bounds (n : ℕ) :
    0 ≤ harmonic (2*n) - harmonic n ∧ harmonic (2*n) - harmonic n ≤ 1 := by
  rw [two_mul, harmonic, Finset.sum_range_add]
  simp only [harmonic, add_sub_cancel_left]
  refine ⟨Finset.sum_nonneg (fun i hi => by positivity), ?_⟩
  calc
    _ ≤ ∑ _i ∈ Finset.range n, ((n : ℚ)+1)⁻¹ := by
      gcongr with i hi
      push_cast
      linarith
    _ = n / ((n : ℚ)+1) := by simp [div_eq_mul_inv]
    _ ≤ 1 := (div_le_one (by positivity)).2 (by linarith)

theorem scalar_bound (n : ℕ) :
    ((Nat.choose (2*n) n : ℝ)^3 / 256^n) ≤ (1 / 4 : ℝ)^n := by
  have hc : (Nat.centralBinom n : ℝ) ≤ 4^n := by exact_mod_cast Nat.centralBinom_le_four_pow n
  change (Nat.centralBinom n : ℝ)^3 / 256^n ≤ _
  calc
    _ ≤ ((4 : ℝ)^n)^3 / 256^n := by gcongr
    _ = _ := by rw [← pow_mul, mul_comm n 3, pow_mul, ← div_pow]; norm_num

theorem summable_original : Summable (fun k : ℕ =>
    ((harmonic (2*k) : ℝ) - (harmonic k : ℝ)) *
      ((Nat.choose (2*k) k : ℝ)^3 / 256^k)) := by
  have hb (i : ℕ) : 0 ≤ (harmonic (2*i) : ℝ) - (harmonic i : ℝ) ∧
      (harmonic (2*i) : ℝ) - (harmonic i : ℝ) ≤ 1 := by exact_mod_cast harmonic_diff_bounds i
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (hb i).1 (by positivity)) (fun i => ?_)
    (summable_geometric_of_lt_one (r := 1/4) (by norm_num) (by norm_num))
  exact (mul_le_of_le_one_left (by positivity) (hb i).2).trans (scalar_bound i)

/-- At the argument of the problem the smaller root of z = 4m(1-m)
is the classical singular parameter. -/
theorem singular_parameter :
    (1 - Real.sqrt (1 - (1 / 4 : ℝ))) / 2 = (2 - Real.sqrt 3) / 4 ∧
    4 * ((2 - Real.sqrt 3) / 4) * (1 - (2 - Real.sqrt 3) / 4) = (1/4 : ℝ) := by
  have h : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have h' : Real.sqrt (1 - (1 / 4 : ℝ)) = Real.sqrt 3 / 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
    nlinarith
  constructor
  · rw [h']; ring
  · nlinarith

theorem log_at_quarter :
    Real.log (64 * Real.exp (-Real.pi * Real.sqrt 3) / (1 / 4)) =
      Real.log 256 - Real.sqrt 3 * Real.pi := by
  rw [show (64 : ℝ) * Real.exp (-Real.pi * Real.sqrt 3) / (1 / 4) =
      256 * Real.exp (-Real.pi * Real.sqrt 3) by ring,
      Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp]
  ring

end RamanujanHarmonic
