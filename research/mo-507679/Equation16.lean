import Mathlib

/-! The expression in equation (16) as printed on MathOverflow 507679
cannot sum to zero. The source only introduces ordinary harmonic numbers. -/

namespace VanishingHarmonic

private theorem harmonicMono : Monotone harmonic :=
  monotone_nat_of_le_succ fun n => by rw [harmonic_succ]; exact le_add_of_nonneg_right (by positivity)

private theorem constant_pos :
    0 < (2 * Real.sqrt 6 * Real.pi - 3 * Real.log 6) / 3 := by
  have hlog : Real.log 6 < 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_lt_sub_one_of_pos (x := 2) (by norm_num) (by norm_num),
      Real.log_lt_sub_one_of_pos (x := 3) (by norm_num) (by norm_num)]
  have hroot : (2 : ℝ) < Real.sqrt 6 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num), Real.sqrt_nonneg (6 : ℝ)]
  nlinarith [Real.pi_gt_three, mul_pos (sub_pos.mpr hroot) Real.pi_pos]

noncomputable def printed16 (k : ℕ) : ℝ :=
  ((Nat.choose (2*k) k : ℝ)^2 * Nat.choose (3*k) k) / (216:ℝ)^k *
    (3 * (harmonic (3*k) : ℝ) + 2 * (harmonic (2*k) : ℝ) - 5 * (harmonic k : ℝ)
      + (2 * Real.sqrt 6 * Real.pi - 3 * Real.log 6) / 3)

theorem printed16_ne_zero : ¬ HasSum printed16 0 := by
  intro h
  have hw (k : ℕ) : 0 ≤ printed16 k := by
    have h2 : (harmonic k : ℝ) ≤ harmonic (2*k) := by
      exact_mod_cast harmonicMono (show k ≤ 2*k by omega)
    have h3 : (harmonic k : ℝ) ≤ harmonic (3*k) := by
      exact_mod_cast harmonicMono (show k ≤ 3*k by omega)
    unfold printed16
    exact mul_nonneg (by positivity) (by linarith [constant_pos])
  have upper := le_hasSum h 0 (fun j _ => hw j)
  simp [printed16] at upper
  exact (not_le.mpr constant_pos) upper

end VanishingHarmonic
