import Mathlib

/-!
# Computing McKay's labelled three-vertex census by balanced bisection

Source: https://mathoverflow.net/questions/194345
The existing formalization by @zarnab222-dev records McKay's complement identity.
Here the graph sum from the question is evaluated by a cross-edge recurrence. Each
point of the balanced binary partition is a distinct vertex. All bins of the
four-type induced-triple profile can be extracted by choosing polynomial markers.
-/

namespace OMA.S_mo_194345
open Classical

/-- A hierarchy of labelled vertex sets. Each leaf contributes a distinct vertex. -/
inductive Block where
  | empty
  | point
  | join (left right : Block)

def V : Block → Type
  | .empty => Empty
  | .point => Unit
  | .join l r => V l ⊕ V r

/-- Each unordered pair of distinct vertices, once, sorted by the leaf order. -/
def E : Block → Type
  | .empty | .point => Empty
  | .join l r => (V l × V r) ⊕ E l ⊕ E r

/-- Each unordered triple of distinct vertices, once, classified by its split. -/
def T : Block → Type
  | .empty | .point => Empty
  | .join l r => T l ⊕ T r ⊕ (E l × V r) ⊕ (E r × V l)

instance vFinite : (s : Block) → Fintype (V s)
  | .empty => inferInstanceAs (Fintype Empty)
  | .point => inferInstanceAs (Fintype Unit)
  | .join l r => letI := vFinite l; letI := vFinite r; inferInstanceAs (Fintype (V l ⊕ V r))

instance eFinite : (s : Block) → Fintype (E s)
  | .empty | .point => inferInstanceAs (Fintype Empty)
  | .join l r => letI := eFinite l; letI := eFinite r
                 inferInstanceAs (Fintype ((V l × V r) ⊕ E l ⊕ E r))

instance tFinite : (s : Block) → Fintype (T s)
  | .empty | .point => inferInstanceAs (Fintype Empty)
  | .join l r => letI := tFinite l; letI := tFinite r
                 inferInstanceAs (Fintype (T l ⊕ T r ⊕ (E l × V r) ⊕ (E r × V l)))

def ends : (s : Block) → E s → V s × V s
  | .empty, a | .point, a => nomatch a
  | .join _ _, .inl (a,b) => (.inl a,.inr b)
  | .join l _, .inr (.inl e) => ((ends l e).map Sum.inl Sum.inl)
  | .join _ r, .inr (.inr e) => ((ends r e).map Sum.inr Sum.inr)

def edgesIn : (s : Block) → (E s → Bool) → T s → ℕ
  | .empty, _, a | .point, _, a => nomatch a
  | .join l _, g, .inl t => edgesIn l (fun e => g (.inr (.inl e))) t
  | .join _ r, g, .inr (.inl t) => edgesIn r (fun e => g (.inr (.inr e))) t
  | .join l _, g, .inr (.inr (.inl (e,w))) =>
      (g (.inr (.inl e))).toNat + (g (.inl ((ends l e).1,w))).toNat +
      (g (.inl ((ends l e).2,w))).toNat
  | .join _ r, g, .inr (.inr (.inr (e,w))) =>
      (g (.inr (.inr e))).toNat + (g (.inl (w,(ends r e).1))).toNat +
      (g (.inl (w,(ends r e).2))).toNat

variable {R : Type*} [CommSemiring R]

noncomputable def weight (s : Block) (z : ℕ → R) (w : E s → Bool → R) (g : E s → Bool) : R :=
  (∏ e, w e (g e)) * ∏ t, z (edgesIn s g t)

noncomputable def F (s : Block) (z : ℕ → R) (w : E s → Bool → R) : R := by
  classical exact ∑ g, weight s z w g

noncomputable def wL (l r : Block) (z : ℕ → R) (w : E (.join l r) → Bool → R)
    (c : V l × V r → Bool) (e : E l) (b : Bool) : R :=
  w (.inr (.inl e)) b * ∏ j : V r, z (b.toNat + (c ((ends l e).1,j)).toNat +
    (c ((ends l e).2,j)).toNat)

noncomputable def wR (l r : Block) (z : ℕ → R) (w : E (.join l r) → Bool → R)
    (c : V l × V r → Bool) (e : E r) (b : Bool) : R :=
  w (.inr (.inr e)) b * ∏ j : V l, z (b.toNat + (c (j,(ends r e).1)).toNat +
    (c (j,(ends r e).2)).toNat)

def glue {l r : Block} (c : V l × V r → Bool) (a : E l → Bool) (b : E r → Bool) :
    E (.join l r) → Bool := Sum.elim c (Sum.elim a b)

/-- Order of the labels in the binary partition. -/
def before : (s : Block) → V s → V s → Prop
  | .empty, v, _ => nomatch v
  | .point, _, _ => False
  | .join l _, .inl u, .inl v => before l u v
  | .join _ r, .inr u, .inr v => before r u v
  | .join _ _, .inl _, .inr _ => True
  | .join _ _, .inr _, .inl _ => False

def orderedPair (s : Block) (p : V s × V s) := before s p.1 p.2
def orderedTriple (s : Block) (p : V s × V s × V s) := before s p.1 p.2.1 ∧ before s p.2.1 p.2.2

/-- Recursive elimination of all labelled graph assignments by summing only over each cut. -/
noncomputable def evaluate : (s : Block) → (ℕ → R) → (E s → Bool → R) → R
  | .empty, _, _ => 1
  | .point, _, _ => 1
  | .join l r, z, w =>
      ∑ c : V l × V r → Bool, (∏ uv, w (.inl uv) (c uv)) *
        evaluate l z (wL l r z w c) * evaluate r z (wR l r z w c)

def balanced : (n : ℕ) → Block
  | 0 => .empty
  | 1 => .point
  | n + 2 => .join (balanced ((n+2)/2)) (balanced ((n+2)-(n+2)/2))
termination_by n => n
decreasing_by all_goals omega

open Classical in
noncomputable def indicator {s : Block} (G : SimpleGraph (V s)) (u v : V s) : ℕ :=
  if G.Adj u v then 1 else 0

noncomputable def tripleSize {s : Block} (G : SimpleGraph (V s)) (p : V s × V s × V s) : ℕ :=
  indicator G p.1 p.2.1 + indicator G p.1 p.2.2 + indicator G p.2.1 p.2.2

open Classical in
noncomputable def size {s : Block} (G : SimpleGraph (V s)) : ℕ :=
  ∑ p : {p // orderedPair s p}, indicator G p.val.1 p.val.2

theorem main : (∀ n : ℕ, Fintype.card (V (balanced n)) = n) ∧
    ∀ (R : Type) [CommSemiring R] (n : ℕ) (x : R) (z : ℕ → R),
    evaluate (balanced n) z (fun _ b => x ^ b.toNat) =
      ∑ G : SimpleGraph (V (balanced n)), x ^ size G *
        ∏ p : {p // orderedTriple (balanced n) p}, z (tripleSize G p.val) := by
  sorry

end OMA.S_mo_194345
