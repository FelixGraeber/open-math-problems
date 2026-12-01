import Mathlib
/-!
# Permutation statistics in two rows

Source: https://mathoverflow.net/questions/302273
The source's update asks for a pairing of every odd table with a different even
table for every number of columns. The comparison statistic and enumeration
below are the original definitions formalized by Genbox. The all-size bound
and pairing are formalized for the same objects by FelixGraeber.
-/
namespace OMA.S_mo_302273
/-- Entry in row `r` (0 or 1), column `c` of the table read from the list `l` row by row. -/
def cell (N : ℕ) (l : List ℕ) (r c : ℕ) : ℕ := l.getD (r * N + c) 0

/-- Number of descents of the two-row table with `N` columns given by `l`: pairs of an entry in
column `i` and an entry in column `i + 1` (any row) where the first is larger. -/
def descents (N : ℕ) (l : List ℕ) : ℕ :=
  ∑ i ∈ Finset.range (N - 1), ∑ r ∈ Finset.range 2, ∑ r' ∈ Finset.range 2,
    if cell N l r' (i + 1) < cell N l r i then 1 else 0

/-- Tables with even minus tables with odd number of descents. -/
def signedSum (N : ℕ) : ℤ :=
  (((List.range (2 * N)).permutations').map (fun l => (-1 : ℤ) ^ descents N l)).sum

def tableWord {n : ℕ} (σ : Equiv.Perm (Fin n)) := List.ofFn (fun i => (σ i).val)
abbrev OddTables (n : ℕ) :=
  {σ : Equiv.Perm (Fin (2*n)) // Odd (descents n (tableWord σ))}
abbrev EvenTables (n : ℕ) :=
  {σ : Equiv.Perm (Fin (2*n)) // Even (descents n (tableWord σ))}

/-- A different even table can be assigned to each odd table; some even table
is left over. The signed excess is at least the fraction 4^(-2n) of all tables. -/
theorem main :
    (signedSum 1 = 2 ∧ signedSum 2 = 8 ∧ signedSum 3 = 144) ∧
    ∀ n : ℕ, 0 < signedSum n ∧
      (((2*n).factorial : ℤ) ≤ (4:ℤ)^(2*n)*signedSum n) ∧
      Nonempty (OddTables n ↪ EvenTables n) ∧
      Fintype.card (OddTables n) < Fintype.card (EvenTables n) := by
  sorry
end OMA.S_mo_302273
