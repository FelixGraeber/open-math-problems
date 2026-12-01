import Mathlib

/-!
# Conditional binomial mean given a binomial–Poisson sum

Source: https://mathoverflow.net/questions/359065
Formalization: Felix Graeber with Codex.

The source asks whether the normalized conditional expectation equals
`1-q + O(|s_n-1|) + O(ε_n)`. The nonnegative integer sequence `t`
represents the conditioning totals `n*s_n`. The finite sums compute the
conditional expectation using independence. The common Poisson factor
`exp(-n*(q+ε_n))` cancels from numerator and denominator.
-/

namespace OMA.S_mo_359065

/-- Unnormalized mass at X=k conditional on X+Y=t, for k≤min(n,t). -/
noncomputable def weight (n t k : ℕ) (q ε : ℝ) : ℝ :=
  n.choose k * (1-q)^k * q^(n-k) * ((n:ℝ)*(q+ε))^(t-k) / (t-k).factorial

noncomputable def conditionalMean (n t : ℕ) (q ε : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (min n t + 1), (k:ℝ) * weight n t k q ε) /
    ∑ k ∈ Finset.range (min n t + 1), weight n t k q ε

/-- The uniform-in-n big-O assertion in the question, with constants
allowed to depend on q and the two sequences. -/
theorem main : ∀ (q : ℝ) (ε : ℕ → ℝ) (t : ℕ → ℕ),
    q ∈ Set.Ioo 0 1 → (∀ n, 0 ≤ q + ε n) →
    Filter.Tendsto ε Filter.atTop (nhds 0) →
    Filter.Tendsto (fun n : ℕ => (t n : ℝ) / n) Filter.atTop (nhds 1) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      |conditionalMean n (t n) q (ε n) / n - (1-q)| ≤
        C * (|(t n : ℝ) / n - 1| + |ε n|) := by
  sorry

end OMA.S_mo_359065
