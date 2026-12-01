import Mathlib

/-!
# Diagonal return probabilities for a walk with exponentially decaying drift

Source: https://mathoverflow.net/questions/233210/most-visited-vertex-in-a-random-walk-with-place-dependent-drift
Credit: Snoop Catt (original problem), Felix Graeber (elementary proof and
quantitative answer). Earlier project statements were proposed by
Aryan-Poonacha (#121177, full comparison) and Genbox (#157137, time two).

At every nonzero integer x the chance of moving one site to the right is
1/2 + exp(-|x|); at zero it is 1/2. The remaining probability moves left.
The question compares the time-t return probabilities at zero and at every
integer uniformly in t and the starting point, including odd and zero times.
The answer is affirmative. The even-time return probabilities in fact have
uniform order 1/sqrt(n). This also follows from Delmotte's classical
two-sided Gaussian estimates applied to the two-step chains (1999,
doi:10.4171/RMI/254).
-/

namespace OMA.S_mo_233210

noncomputable def up (x : ℤ) : ℝ :=
  1/2 + (if x=0 then 0 else Real.exp (-|(x:ℝ)|))

noncomputable def transition : ℕ → ℤ → ℤ → ℝ
  | 0, x, y => if x=y then 1 else 0
  | n+1, x, y => up x*transition n (x+1) y + (1-up x)*transition n (x-1) y

/-- Both the uniform even-time estimate and the original all-time comparison. -/
theorem main :
    (∃ l u : ℝ, 0<l ∧ 0<u ∧ ∀ (z : ℤ) (n : ℕ), 0<n →
        l / Real.sqrt n ≤ transition (2*n) z z ∧ transition (2*n) z z ≤ u / Real.sqrt n) ∧
    (∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ (z : ℤ) (t : ℕ),
      c*transition t z z ≤ transition t 0 0 ∧ transition t 0 0 ≤ C*transition t z z) := by
  sorry

end OMA.S_mo_233210
