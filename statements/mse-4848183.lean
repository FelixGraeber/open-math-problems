import Mathlib

/-!
# Minimum size of a straight-segment tree covering the 27-point grid

Source: https://math.stackexchange.com/questions/4848183
Formalization: Felix Graeber with Codex.

Marco Ripà asks for the minimum size of a tree of straight segments whose union
contains all of {0,1,2}³. The endpoints may be arbitrary points of real
three-dimensional space. The upper bound is witnessed by a tree built by attaching
each new segment to the preceding union at exactly one point. The lower bound
applies to every connected covering by straight segments, allowing cycles,
overlaps and degenerate segments.
-/

namespace OMA.S_mse_4848183

abbrev Vertex := Fin 3 → ℝ

/-- The union of the segments covers the 27 specified points. -/
def CoversGrid {n : ℕ} (a b : Fin n → Vertex) : Prop :=
  ∀ x y z : Fin 3, ∃ i : Fin n,
    ![(x.val : ℝ), (y.val : ℝ), (z.val : ℝ)] ∈ segment ℝ (a i) (b i)

/-- Glue nondegenerate segments, each along a single point of the preceding union. -/
def IsSegmentTree {n : ℕ} (a b : Fin n → Vertex) : Prop :=
  0 < n ∧ (∀ i, a i ≠ b i) ∧
    ∀ i : Fin n, 0 < i.val → ∃! p : Vertex, p ∈ segment ℝ (a i) (b i) ∧
      ∃ j : Fin n, j < i ∧ p ∈ segment ℝ (a j) (b j)

theorem main :
    (∃ a b : Fin 11 → Vertex, IsSegmentTree a b ∧ CoversGrid a b) ∧
    (∀ n : ℕ, n ≤ 10 → ∀ a b : Fin n → Vertex,
      IsConnected (⋃ i, segment ℝ (a i) (b i)) → ¬ CoversGrid a b) := by
  sorry

end OMA.S_mse_4848183
