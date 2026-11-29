import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# A recurrence for the sum of factorial products over partitions

Source: https://mathoverflow.net/questions/238039

The question asks for a tractable computation of the sum over partitions of n
into exactly k positive parts of the product of the factorials of those parts.
A partition with largest allowed part m is encoded by the multiplicities of
m, m-1, ..., 1 in that order. Each multiplicity in a k-part partition is at
most k. The unrestricted sum on the left enumerates these vectors; the table
on the right uses only smaller subproblems and integer arithmetic. With n
layers and indices of remaining weight and length at most n and k, it uses
O(n²(k+1)²) arithmetic operations when each table entry is computed once.
The recurrence is also the finite coefficient computation for the generating
function proposed in the MathOverflow discussion.
-/

namespace OMA.S_mo_238039

/-- All length-m multiplicity vectors with each entry between 0 and bound. -/
def vectors (bound : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | m+1 => (List.range (bound+1)).flatMap fun j => (vectors bound m).map (j :: ·)

/-- Integer represented by a multiplicity vector read from its highest part. -/
def total : ℕ → List ℕ → ℕ
  | _, [] => 0
  | m, j :: tail => m * j + total (m-1) tail

/-- Product of the factorials of all parts, with multiplicities. -/
def weight : ℕ → List ℕ → ℕ
  | _, [] => 1
  | m, j :: tail => m.factorial ^ j * weight (m-1) tail

def partitionSum (bound m n k : ℕ) : ℕ :=
  ((vectors bound m).map fun v =>
    if total m v = n ∧ v.sum = k then weight m v else 0).sum

/-- Tabulation indexed by largest allowed part, remaining total and part count. -/
def table (bound : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, n, k => if n = 0 ∧ k = 0 then 1 else 0
  | m+1, n, k => ((List.range (bound+1)).map fun j =>
      if (m+1)*j ≤ n ∧ j ≤ k then
        (m+1).factorial ^ j * table bound m (n - (m+1)*j) (k-j)
      else 0).sum

theorem main : ∀ n k : ℕ, partitionSum k n n k = table k n n k := by
  sorry

end OMA.S_mo_238039
