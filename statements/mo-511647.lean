import Mathlib

/-!
# Characteristic polynomial and finite order of taobaozhe's matrices

Source: https://mathoverflow.net/questions/511647
Background: Ada Stelzer and Alexander Yong, RSK as a linear operator,
https://doi.org/10.1007/s00029-026-01191-5 (Proposition 4.3 and Lemma 5.2
treat the underlying smaller matrix). The earlier OMA statement #105889 and
proof #105941 by @zarnab222-dev verified the finite examples n=3,5,7.

Write n=m+1. The source specifies the blocks for n at least 3. Row and column
indices are unordered pairs with repetition of indices 0,...,m, in the order
of their larger index and then their smaller index. This gives n(n+1)/2
coordinates. For a row (i,j) and a column (p,q) with both coordinates sorted,
j<m selects the upper C-blocks, (i,j)=(m,m) the last p-blocks, and the other
branches select the diagonal D-blocks and strictly upper T-blocks. The
characteristic polynomial is determined for every odd size and finite order
is proved for every size n at least 3.
-/
open Matrix Polynomial
open scoped Polynomial Sym2
namespace OMA.S_mo_511647

abbrev Ix (m : ℕ) := Fin (m+1)

def indicator (P : Prop) [Decidable P] : ℤ := if P then 1 else 0

def blockEntry (m i j p q : ℕ) : ℤ :=
  if j < m then
    if j=0 then indicator (q≤1)
    else if q ≠ j+1 then 0
    else if i=0 then indicator (p≤1) else indicator (p=i+1)
  else if i=m then indicator (1≤p)
  else if i=0 then
    if q=0 then 0 else if q=1 then -1-indicator (p=1) else -indicator (p≤1)
  else if q < i+1 then 0
  else if q=i+1 then if p=0 then 0 else -1-indicator (p=q)
  else -indicator (p=i+1)

def blockMatrix (m : ℕ) : Matrix (Sym2 (Ix m)) (Sym2 (Ix m)) ℤ := fun r s =>
  blockEntry m r.inf.val r.sup.val s.inf.val s.sup.val

theorem main :
    (∀ m : ℕ, 2 ≤ m → (blockMatrix m) ^ (m+1) = 1) ∧
    (∀ l : ℕ, 1 ≤ l →
      (blockMatrix (2*l)).charpoly = (X ^ (2*l+1) - 1 : ℤ[X]) ^ (l+1)) := by
  sorry

end OMA.S_mo_511647
