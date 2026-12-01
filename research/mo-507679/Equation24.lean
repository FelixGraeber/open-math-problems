import Mathlib

/-! Equation (24) in MathOverflow 507679 has a positive zeroth term
which exceeds the sum of the absolute values of the remaining terms. -/
namespace VanishingHarmonic

private noncomputable def c24 : ℝ := (Real.sqrt 11 * Real.pi - 5 * Real.log 2) / 3

private theorem c24_bounds : 4/3 < c24 ∧ c24 < 6 := by
  have hroot := Real.sq_sqrt (show (0 : ℝ) ≤ 11 by norm_num)
  have hr0 := Real.sqrt_nonneg (11 : ℝ)
  have hr3 : 3 < Real.sqrt 11 := by nlinarith
  have hr4 : Real.sqrt 11 < 4 := by nlinarith
  have hl := Real.log_lt_sub_one_of_pos (x := 2) (by norm_num) (by norm_num)
  have hl0 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  unfold c24
  constructor
  · nlinarith [mul_pos (sub_pos.mpr hr3) Real.pi_pos, Real.pi_gt_three]
  · nlinarith [mul_pos (sub_pos.mpr hr4) Real.pi_pos, Real.pi_lt_four]

private theorem harmonicNatBound (n : ℕ) : harmonic n ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ, Nat.cast_succ]
    have h : (1 : ℚ) ≤ ↑(n + 1) := by exact_mod_cast Nat.succ_pos n
    have h' : (↑(n + 1) : ℚ)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).mpr h
    push_cast at h'
    linarith

private theorem hmono : Monotone harmonic :=
  monotone_nat_of_le_succ fun n => by
    rw [harmonic_succ]; exact le_add_of_nonneg_right (by positivity)

private noncomputable def bracket (k : ℕ) : ℝ :=
  2*(harmonic (6*k):ℝ) - (harmonic (3*k):ℝ) - (harmonic k:ℝ) + c24

private theorem bracket_bounds (k : ℕ) : 0 ≤ bracket k ∧ bracket k ≤ 12*k+6 := by
  have h3 : (harmonic (3*k):ℝ) ≤ harmonic (6*k) := by
    exact_mod_cast hmono (show 3*k ≤ 6*k by omega)
  have h1 : (harmonic k:ℝ) ≤ harmonic (6*k) := by
    exact_mod_cast hmono (show k ≤ 6*k by omega)
  have h0 (l : ℕ) : (0:ℝ) ≤ harmonic l := by
    have t := hmono (Nat.zero_le l)
    simpa using (show ((harmonic 0):ℝ) ≤ harmonic l by exact_mod_cast t)
  have h6 : (harmonic (6*k):ℝ) ≤ 6*k := by exact_mod_cast harmonicNatBound (6*k)
  unfold bracket
  constructor <;> linarith [c24_bounds.1, c24_bounds.2, h0 (3*k), h0 k]

private noncomputable def absWeight (k : ℕ) : ℝ :=
  ((Nat.choose (2*k) k : ℝ) * Nat.choose (3*k) k * Nat.choose (6*k) (3*k)) / 32768^k

private theorem weight_le (k : ℕ) : absWeight k ≤ (1/16:ℝ)^k := by
  have cb (n m : ℕ) : (n.choose m : ℝ) ≤ (2:ℝ)^n := by exact_mod_cast Nat.choose_le_two_pow n m
  unfold absWeight
  calc
    _ ≤ (2:ℝ)^(2*k) * 2^(3*k) * 2^(6*k) / 32768^k := by
      gcongr <;> apply cb
    _ = _ := by rw [pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow, ← div_pow]; norm_num

noncomputable def printed24 (k : ℕ) : ℝ :=
  ((Nat.choose (2*k) k : ℝ) * Nat.choose (3*k) k * Nat.choose (6*k) (3*k)) /
    (-(2:ℝ)^15)^k * bracket k

private theorem term_abs (k : ℕ) : |printed24 k| ≤ (1/16:ℝ)^k * (12*k+6) := by
  unfold printed24
  rw [abs_mul, abs_div, abs_pow, abs_neg, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^15),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ (Nat.choose (2*k) k : ℝ) * Nat.choose (3*k) k * Nat.choose (6*k) (3*k)),
    abs_of_nonneg (bracket_bounds k).1]
  rw [show (2:ℝ)^15 = 32768 by norm_num]
  change absWeight k * bracket k ≤ _
  exact mul_le_mul (weight_le _) (bracket_bounds k).2 (bracket_bounds k).1 (by positivity)

theorem printed24_ne_zero : ¬ HasSum printed24 0 := by
  intro h
  have ht : HasSum (fun j => printed24 (j+1)) (-c24) := by
    simpa [printed24, bracket] using (hasSum_nat_add_iff' 1).mpr h
  have bound (j : ℕ) : -printed24 (j+1) ≤ 18/16*(1/8:ℝ)^j := by
    have hpow : ((j+1:ℕ):ℝ) ≤ (2:ℝ)^j := by exact_mod_cast (show j + 1 ≤ 2 ^ j from Nat.lt_two_pow_self)
    have hp : (1:ℝ) ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    calc
      -printed24 (j+1) ≤ |printed24 (j+1)| := neg_le_abs _
      _ ≤ (1/16:ℝ)^(j+1)*(12*((j+1:ℕ):ℝ)+6) := term_abs _
      _ ≤ (1/16:ℝ)^(j+1)*(18*2^j) := by gcongr; linarith
      _ = _ := by rw [pow_succ, show (1/8:ℝ) = (1/16)*2 by norm_num, mul_pow]; ring
  have hg := (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/8 by norm_num)
    (show (1:ℝ)/8 < 1 by norm_num)).mul_left (18/16:ℝ)
  have top := hasSum_le bound ht.neg hg
  norm_num at top
  linarith [c24_bounds.1]

end VanishingHarmonic
