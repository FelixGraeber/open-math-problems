import Mathlib

/-!
# Comparison of covariance and mean for powers in uniform binary words

Source: https://mathoverflow.net/questions/166303, by Bjørn Kjos-Hanssen.
Anthony Quas suggested controlling dependence between overlapping occurrences.
The earlier statement and proof by @zarnab222-dev (PRs 134396 and 134413)
verify the three covariance matrices in the question for n = 2, 3 and 4.

This statement addresses the general question. For every fixed pair of
exponents k,l at least 2, their covariance grows linearly with word length n.
Relative to a single mean it is bounded above and bounded away from zero;
relative to the product of both means it is O(1/n). The constants may depend
on the two exponents, and each assertion holds for all sufficiently large n.

An occurrence consists of a starting position i and a positive period p.
Every position t after the initial p letters of the window must agree with
the position i + ((t-i) % p) in the first block. The alphabet ZMod 2 has
exactly two elements. Words receive equal weight, including for k or l
larger than the length. The property that periods are primitive is not required.
-/
namespace OMA.S_mo_166303
open Finset
open scoped Classical

abbrev BinaryWord (n : ℕ) := Fin n → ZMod 2

def letter {n : ℕ} (w : BinaryWord n) (i : ℕ) : ZMod 2 :=
  if h : i < n then w ⟨i,h⟩ else 0

def repeats {n : ℕ} (w : BinaryWord n) (k : ℕ) (u : ℕ × ℕ) : Prop :=
  ∀ t : Fin n, u.1+u.2 ≤ t.val → t.val < u.1 + k*u.2 →
    w t = letter w (u.1+(t.val-u.1)%u.2)

noncomputable def occurrences {n : ℕ} (w : BinaryWord n) (k : ℕ) : ℝ :=
  ∑ u ∈ ((range n) ×ˢ (Icc 1 n)), if u.1+k*u.2 ≤ n ∧ repeats w k u then 1 else 0

noncomputable def expectation (n k : ℕ) : ℝ :=
  (∑ w : BinaryWord n, occurrences w k)/2^n

noncomputable def cov (n k l : ℕ) : ℝ :=
  (∑ w : BinaryWord n, occurrences w k * occurrences w l)/2^n -
    expectation n k * expectation n l

theorem main : ∀ k l : ℕ, 2 ≤ k → 2 ≤ l →
    ∃ A B D : ℝ, 0<A ∧ 0<B ∧ 0<D ∧ ∀ᶠ n : ℕ in Filter.atTop,
      A*(n:ℝ) ≤ cov n k l ∧ cov n k l ≤ B*(n:ℝ) ∧
      A*expectation n k ≤ cov n k l ∧ cov n k l ≤ B*expectation n k ∧
      cov n k l * n ≤ D*(expectation n k * expectation n l) := by
  sorry

end OMA.S_mo_166303
