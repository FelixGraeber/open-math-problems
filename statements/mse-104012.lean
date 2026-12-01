import Mathlib

/-!
# The minimum edit distance of a cube-net packing to a 12 × 12 square

Source: https://math.stackexchange.com/questions/104012/cube-nets-hexomino-tilings
Question by Roberto Schneier. Formalization with Codex for Felix Graeber.

A placement may use any of the eleven free cube nets, in any grid orientation
and at any integer translation. The pieces of a packing must be pairwise
disjoint. A cell of the square left empty and an occupied cell outside the
square each contribute one to the edit distance.
-/

namespace OMA.S_mse_104012

abbrev Cell := ℤ × ℤ

/-- One representative of each of the eleven free hexominoes folding to a cube. -/
def prototype : Fin 11 → Finset Cell := ![
  {(0,0), (0,1), (0,2), (1,1), (2,1), (3,1)},
  {(0,0), (0,1), (0,2), (1,2), (1,3), (1,4)},
  {(0,0), (0,1), (1,1), (1,2), (1,3), (2,1)},
  {(0,0), (0,1), (1,1), (1,2), (1,3), (2,2)},
  {(0,0), (0,1), (1,1), (1,2), (1,3), (2,3)},
  {(0,0), (0,1), (1,1), (1,2), (2,1), (3,1)},
  {(0,0), (0,1), (1,1), (1,2), (2,2), (2,3)},
  {(0,0), (0,1), (1,1), (2,1), (2,2), (3,1)},
  {(0,0), (0,1), (1,1), (2,1), (3,1), (3,2)},
  {(0,1), (1,0), (1,1), (1,2), (1,3), (2,1)},
  {(0,1), (1,0), (1,1), (1,2), (1,3), (2,2)}]

/-- All eight symmetries of the square lattice that fix the origin. -/
def orient (r : Fin 8) (p : Cell) : Cell :=
  ![(p.1, p.2), (-p.2, p.1), (-p.1, -p.2), (p.2, -p.1),
    (-p.1, p.2), (-p.2, -p.1), (p.1, -p.2), (p.2, p.1)] r

structure Placement where
  shape : Fin 11
  orientation : Fin 8
  shift : Cell
  deriving DecidableEq

def cells (p : Placement) : Finset Cell :=
  (prototype p.shape).image fun z => orient p.orientation z + p.shift

def Valid (P : Finset Placement) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (cells p) (cells q)

def board : Finset Cell :=
  ((Finset.range 12) ×ˢ (Finset.range 12)).image fun p => ((p.1 : ℤ), (p.2 : ℤ))

def distance (P : Finset Placement) : ℕ :=
  let U := P.biUnion cells
  (board \ U).card + (U \ board).card

theorem main : IsLeast {d : ℕ | ∃ P : Finset Placement, Valid P ∧ distance P = d} 4 := by
  sorry

end OMA.S_mse_104012
