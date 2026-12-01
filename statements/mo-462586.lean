import Mathlib

/-!
# Square roots of cyclic Zipf probability measures

Source: https://mathoverflow.net/questions/462586 (dohmatob).
This statement isolates the asker's explicit Zipf question on the finite
cyclic group, with a positive answer for every positive real exponent
(including the source's requested exponent greater than one). The
general Fourier characterization is credited to earlier contributors
and is formalized separately in upstream PRs #127263 and #127304.
-/
namespace OMA.S_mo_462586

theorem main : ∀ (p : ℕ) [NeZero p], 2 ≤ p → ∀ β : ℝ, 0 < β →
    ∃ d : ZMod p → ℝ, (∀ x, 0 ≤ d x) ∧ (∑ x, d x) = 1 ∧
      ∀ k, ∑ x, d x * d (k-x) =
        (1 / ((k.val:ℝ)+1))^β / (∑ j : ZMod p, (1 / ((j.val:ℝ)+1))^β) := by
  sorry

end OMA.S_mo_462586
