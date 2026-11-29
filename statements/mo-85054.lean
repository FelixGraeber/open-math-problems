import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Maximum number of four-colorings of connected planar graphs

Source: https://mathoverflow.net/questions/85054

The question leaves the class of planar graphs, size, and convention on
permuting colors open. Choose connected simple planar graphs on n+1 vertices,
counting the four colors as labeled. The upper bound holds for every connected
simple graph. The star achieves it and is planar (place its leaves around the
center and draw radial edges). Thus these two assertions give a sharp bound
for the chosen planar class as well. The tree count was observed in the
MathOverflow discussion.
-/

namespace OMA.S_mo_85054

/-- Assign one of four labeled colors to each vertex, respecting every edge. -/
def ProperColors {V : Type} (G : SimpleGraph V) :=
  {c : V → ZMod 4 // ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v}

theorem main : ∀ n : ℕ,
    (∀ G : SimpleGraph (Option (Fin n)), G.Connected →
      Nat.card (ProperColors G) ≤ 4 * 3 ^ n) ∧
    Nat.card (ProperColors (SimpleGraph.starGraph (none : Option (Fin n)))) = 4 * 3 ^ n := by
  sorry

end OMA.S_mo_85054
