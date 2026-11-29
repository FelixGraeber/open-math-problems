import OMAStatements.S_mo_85054
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi

/-!
Record a root color and a nonzero color difference along one edge toward
the root from each other vertex. The distance to the root shows the code is
injective. In a star every assignment of differences gives a proper coloring.
-/

namespace FourColors
open OMA.S_mo_85054

private abbrev Delta := {d : ZMod 4 // d ≠ 0}
private abbrev Code (n : ℕ) := ZMod 4 × (Fin n → Delta)

private theorem size_code (n : ℕ) : Nat.card (Code n) = 4 * 3 ^ n := by
  have h : Fintype.card Delta = 3 := by decide +kernel
  simp [Code, Nat.card_eq_fintype_card, h]

private theorem toward_root {n : ℕ} {G : SimpleGraph (Option (Fin n))}
    (hc : G.Connected) (i : Fin n) : ∃ v, G.Adj (some i) v ∧ G.dist v none < G.dist (some i) none := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist (some i) none
  cases p with
  | cons adj q =>
    refine ⟨_, adj, ?_⟩
    have h := G.dist_le q
    simp only [SimpleGraph.Walk.length_cons] at hp
    omega

private theorem upper {n : ℕ} (G : SimpleGraph (Option (Fin n))) (hc : G.Connected) :
    Nat.card (ProperColors G) ≤ 4 * 3 ^ n := by
  classical
  choose par adj smaller using toward_root hc
  let encode (c : ProperColors G) : Code n :=
    (c.1 none, fun i => ⟨c.1 (some i) - c.1 (par i), sub_ne_zero.mpr (c.2 (adj i))⟩)
  rw [← size_code n]
  apply Nat.card_le_card_of_injective encode
  intro c d he
  apply Subtype.ext
  funext v
  have root : c.1 none = d.1 none := congrArg Prod.fst he
  have colors (j : ℕ) (u : Option (Fin n)) (hj : G.dist u none = j) : c.1 u = d.1 u := by
    induction j using Nat.strong_induction_on generalizing u with
    | h j ih =>
      cases u with
      | none => exact root
      | some i =>
        have prev := ih (G.dist (par i) none) (hj ▸ smaller i) (par i) rfl
        have delta := congrArg (fun z : Code n => (z.2 i).val) he
        change c.val (some i) - c.val (par i) = d.val (some i) - d.val (par i) at delta
        rw [prev] at delta
        exact sub_left_inj.mp delta
  exact colors _ v rfl

private theorem lower (n : ℕ) :
    4 * 3 ^ n ≤ Nat.card (ProperColors (SimpleGraph.starGraph (none : Option (Fin n)))) := by
  classical
  let render (s : Code n) (v : Option (Fin n)) : ZMod 4 :=
    v.elim s.1 (fun i => s.1 + (s.2 i).val)
  have proper (s : Code n) : ∀ ⦃u v⦄, (SimpleGraph.starGraph (none : Option (Fin n))).Adj u v →
      render s u ≠ render s v := by
    intro u v h
    rw [SimpleGraph.starGraph_adj] at h
    rcases u with _ | i <;> rcases v with _ | j
    · exact (h.1 rfl).elim
    · simpa [render] using (s.2 j).property
    · simpa [render] using (s.2 i).property
    · simp at h
  have : Finite (ProperColors (SimpleGraph.starGraph (none : Option (Fin n)))) := by
    unfold ProperColors
    infer_instance
  let decode (s : Code n) : ProperColors (SimpleGraph.starGraph (none : Option (Fin n))) :=
    ⟨render s, proper s⟩
  rw [← size_code n]
  apply Nat.card_le_card_of_injective decode
  intro a b h
  have he := congrArg Subtype.val h
  have root : a.1 = b.1 := congrFun he none
  apply Prod.ext root
  funext i
  apply Subtype.ext
  have hi := congrFun he (some i)
  change a.1 + (a.2 i).val = b.1 + (b.2 i).val at hi
  rw [root] at hi
  exact add_left_cancel hi

end FourColors

theorem OMA.solution : type_of% @OMA.S_mo_85054.main := by
  intro n
  exact ⟨FourColors.upper, le_antisymm
    (FourColors.upper _ (SimpleGraph.connected_starGraph _)) (FourColors.lower n)⟩
