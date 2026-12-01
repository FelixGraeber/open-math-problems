import Mathlib

/-!
# Simultaneous left-right scalar compression is NP-hard

[Ben's original problem](https://mathoverflow.net/questions/486106) asks for
a polynomial-time decision algorithm. The equivalence below gives an explicit
polynomial reduction from Independent Set, even on nonzero binary matrices.
There is one identity slice and one slot per ordered pair of vertices. An
ordered edge gives its matrix unit, and a nonedge repeats the identity.
One adjacency query and vertex equality tests determine each of the
(n² + 1)n² binary entries. Hence a polynomial-time Turing algorithm on
rational inputs for the original decision problem would imply P = NP.
Independent Set is NP-complete by complementation from Karp's Clique problem.

Independent vertices give coordinate selectors. Conversely, a compressed
edge unit is an outer product of rank at most one, so if r ≥ 2 it must
vanish whenever it is scalar. Only an identity slice can then supply Iᵣ.
Vertices appearing in both factors form an independent set, and factoring
Iᵣ through these coordinates proves there are at least r of them.

The factors range independently over complex matrices and the right factor
is transposed without complex conjugation. This addresses the specific variant
in the source. Karp, Reducibility Among Combinatorial Problems (1972).
Related graph-to-matrix constructions: Li, Qiao, Wigderson, Wigderson and
Zhang, Connections between graphs and matrix spaces, doi:10.1007/s11856-023-2515-7.
-/

open Matrix
open scoped BigOperators Matrix

noncomputable section
namespace OMA.S_mo_486106

/-- The matrices have rational 0/1 entries. The first slice is the identity.
Each ordered edge contributes its matrix unit. Nonedges repeat the identity. -/
def graphSlice {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Option (Fin n × Fin n) → Matrix (Fin n) (Fin n) ℂ
  | none => 1
  | some (i,j) => if G.Adj i j then Matrix.single i j (1 : ℂ) else 1

/-- The original decision predicate, using the ordinary transpose. -/
def compressible {ι : Type*} {n : ℕ} (r : ℕ) (A : ι → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ X Y : Matrix (Fin r) (Fin n) ℂ,
    (∀ k, ∃ c : ℂ, X * A k * Y.transpose = c • (1 : Matrix (Fin r) (Fin r) ℂ)) ∧
    ∃ k, X * A k * Y.transpose = 1

/-- An injection enumerating an independent set of the requested size. -/
def hasIndependent {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
  ∃ f : Fin r ↪ Fin n, ∀ a b, ¬G.Adj (f a) (f b)

/-- Bit of the explicit output encoding: one adjacency lookup and at most
two vertex equalities determine any entry. -/
def graphBit {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : Option (Fin n × Fin n)) (a b : Fin n) : Bool :=
  match k with
  | none => decide (a = b)
  | some (i,j) =>
      if G.Adj i j then decide (i = a ∧ j = b) else decide (a = b)

theorem main : ∀ (n r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hr : 2 ≤ r) (hrn : r ≤ n),
    (compressible r (graphSlice G) ↔ hasIndependent G r) ∧
    (∀ k, graphSlice G k ≠ 0) ∧
    (∀ k a b, graphSlice G k a b = if graphBit G k a b then 1 else 0) ∧
    Fintype.card (Option (Fin n × Fin n)) * n^2 = (1+n^2)*n^2 := by sorry

end OMA.S_mo_486106
