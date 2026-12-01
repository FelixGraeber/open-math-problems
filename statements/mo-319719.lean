import Mathlib

/-!
# The integer that minimizes the harmonic crossover error

Source: https://mathoverflow.net/questions/319719
The question's author clarifies in a comment that the intended output is an integer
minimizing the difference between the two performance measures. We take the
absolute difference, include the standard value H₀ = 0, and allow a positive
real parameter. Consecutive rational thresholds give an exact membership
test for every minimizer, including both minimizers at a tie.

The first conjunct retains the original exact-equality result stated by Genbox.
The optimization criterion and its Lean proof were supplied by FelixGraeber
with AI assistance in the original statement discussion, PR 97889.
-/

namespace OMA.S_mo_319719

noncomputable def discrepancy (c : ℝ) (n : ℕ) : ℝ :=
  (harmonic n : ℝ) - c / (n + 1)

noncomputable def threshold (n : ℕ) : ℝ :=
  ((harmonic n : ℝ) + harmonic (n + 1)) * (n + 1) * (n + 2) / (2 * n + 3)

theorem main :
    (StrictMono (fun k : ℕ => ((k : ℚ) + 1) * harmonic k) ∧
      ∀ (c : ℚ) (n m : ℕ), harmonic n = c / ((n : ℚ) + 1) →
        harmonic m = c / ((m : ℚ) + 1) → n = m) ∧
    StrictMono threshold ∧
    ∀ c : ℝ, 0 < c →
      (∃ n : ℕ, c ≤ threshold n) ∧
      ∀ k : ℕ, (∀ m, |discrepancy c k| ≤ |discrepancy c m|) ↔
        c ≤ threshold k ∧ ∀ j : ℕ, j + 1 = k → threshold j ≤ c := by
  sorry

end OMA.S_mo_319719
