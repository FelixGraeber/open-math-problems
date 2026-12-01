import OMAStatements.S_mo_194345

open OMA.S_mo_194345

namespace FelixCensus
variable {R : Type*} [CommSemiring R]

theorem split_weight (l r : Block) (z : ℕ → R) (w : E (.join l r) → Bool → R)
    (c : V l × V r → Bool) (a : E l → Bool) (b : E r → Bool) :
    weight (.join l r) z w (glue c a b) =
      (∏ uv, w (.inl uv) (c uv)) * weight l z (wL l r z w c) a * weight r z (wR l r z w c) b := by
  classical
  unfold weight
  change (∏ e : (V l × V r) ⊕ E l ⊕ E r, _) * (∏ t : T l ⊕ T r ⊕ (E l × V r) ⊕ (E r × V l), _) = _
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, edgesIn, glue, Sum.elim_inl,
    Sum.elim_inr, wL, wR, Finset.prod_mul_distrib]
  ac_rfl

open Classical in
private theorem sum_glue {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (f : (A ⊕ B ⊕ C → Bool) → R) :
    ∑ g, f g = ∑ c : A → Bool, ∑ a : B → Bool, ∑ b : C → Bool, f (Sum.elim c (Sum.elim a b)) := by
  classical
  let eqv := (Equiv.sumArrowEquivProdArrow A (B ⊕ C) Bool).trans
    ((Equiv.refl (A → Bool)).prodCongr (Equiv.sumArrowEquivProdArrow B C Bool))
  calc
    _ = ∑ p : (A → Bool) × (B → Bool) × (C → Bool), f (eqv.symm p) :=
      Fintype.sum_equiv eqv _ _ (by simp)
    _ = _ := by simp [Fintype.sum_prod_type, eqv, Equiv.sumArrowEquivProdArrow]

private theorem same_univ {α : Type*} (a b : Fintype α) :
    @Finset.univ α a = @Finset.univ α b := by rw [Subsingleton.elim a b]

open Classical in
set_option maxHeartbeats 1500000 in
theorem recurrence (l r : Block) (z : ℕ → R) (w : E (.join l r) → Bool → R) :
    F (.join l r) z w = ∑ c : V l × V r → Bool, (∏ uv, w (.inl uv) (c uv)) *
      F l z (wL l r z w c) * F r z (wR l r z w c) := by
  classical
  unfold F
  have hh := sum_glue (A := V l × V r) (B := E l) (C := E r) (weight (.join l r) z w)
  refine Eq.trans ?_ (hh.trans ?_)
  · exact Finset.sum_congr (same_univ _ _) (fun _ _ => rfl)
  refine Finset.sum_congr (same_univ _ _) ?_
  intro c _
  conv_rhs =>
    lhs
    rw [Finset.mul_sum]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr (same_univ _ _) fun a _ => ?_
  refine Finset.sum_congr (same_univ _ _) fun b _ => ?_
  exact split_weight l r z w c a b

end FelixCensus

namespace FelixCensus

def adjacent : (s : Block) → (E s → Bool) → V s → V s → Prop
  | .empty, _, v, _ => nomatch v
  | .point, _, _, _ => False
  | .join l _, g, .inl u, .inl v => adjacent l (fun e => g (.inr (.inl e))) u v
  | .join _ r, g, .inr u, .inr v => adjacent r (fun e => g (.inr (.inr e))) u v
  | .join _ _, g, .inl u, .inr v => g (.inl (u,v)) = true
  | .join _ _, g, .inr v, .inl u => g (.inl (u,v)) = true

private theorem adjacent_symm (s : Block) (g : E s → Bool) (u v : V s) :
    adjacent s g u v → adjacent s g v u := by
  induction s with
  | empty => exact nomatch u
  | point => exact id
  | join l r hl hr =>
    cases u <;> cases v <;> first | apply hl | apply hr | exact id

private theorem adjacent_irrefl (s : Block) (g : E s → Bool) (u : V s) : ¬ adjacent s g u u := by
  induction s with
  | empty => exact nomatch u
  | point => exact id
  | join l r hl hr =>
    cases u <;> first | apply hl | apply hr

def graph (s : Block) (g : E s → Bool) : SimpleGraph (V s) where
  Adj := adjacent s g
  symm := ⟨adjacent_symm s g⟩
  loopless := ⟨adjacent_irrefl s g⟩

private theorem adjacent_ends (s : Block) (g : E s → Bool) (e : E s) :
    adjacent s g (ends s e).1 (ends s e).2 ↔ g e = true := by
  induction s with
  | empty => exact nomatch e
  | point => exact nomatch e
  | join l r hl hr =>
    rcases e with ⟨x,y⟩ | e | e
    · rfl
    · apply hl
    · apply hr

/-- Restrict a symmetric loopless relation to the unordered edge coordinates. -/
noncomputable def bits (s : Block) (G : SimpleGraph (V s)) (e : E s) : Bool :=
  by classical exact decide (G.Adj (ends s e).1 (ends s e).2)

private theorem adjacent_bits (s : Block) (G : SimpleGraph (V s)) (u v : V s) :
    adjacent s (bits s G) u v ↔ G.Adj u v := by
  classical
  induction s with
  | empty => exact nomatch u
  | point =>
    have h : u = v := Subsingleton.elim (α := Unit) _ _
    subst v
    simp [adjacent]
  | join l r hl hr =>
    rcases u with u | u <;> rcases v with v | v
    · exact hl (G.comap Sum.inl) u v
    · exact decide_eq_true_iff
    · exact (decide_eq_true_iff).trans (G.adj_comm _ _)
    · exact hr (G.comap Sum.inr) u v

noncomputable def graphEquiv (s : Block) : (E s → Bool) ≃ SimpleGraph (V s) where
  toFun := graph s
  invFun := bits s
  left_inv g := by
    funext e
    apply Bool.eq_iff_iff.mpr
    simp [bits, graph, adjacent_ends]
  right_inv G := by
    ext u v
    exact adjacent_bits s G u v

end FelixCensus

namespace FelixCensus

private theorem ends_order (s : Block) (e : E s) : orderedPair s (ends s e) := by
  induction s with
  | empty => exact nomatch e
  | point => exact nomatch e
  | join l r hl hr =>
    rcases e with ⟨u,v⟩ | e | e
    · trivial
    · exact hl e
    · exact hr e

private def pickPair : (s : Block) → (u v : V s) → before s u v → E s
  | .empty, v, _, _ => nomatch v
  | .point, _, _, h => False.elim h
  | .join l _, .inl u, .inl v, h => .inr (.inl (pickPair l u v h))
  | .join _ r, .inr u, .inr v, h => .inr (.inr (pickPair r u v h))
  | .join _ _, .inl u, .inr v, _ => .inl (u,v)
  | .join _ _, .inr _, .inl _, h => False.elim h

private theorem pick_ends (s : Block) (e : E s) : pickPair s _ _ (ends_order s e) = e := by
  induction s with
  | empty => exact nomatch e
  | point => exact nomatch e
  | join l r hl hr =>
    rcases e with ⟨u,v⟩ | e | e
    · rfl
    · exact congrArg (Sum.inr ∘ Sum.inl) (hl e)
    · exact congrArg (Sum.inr ∘ Sum.inr) (hr e)

private theorem ends_pick (s : Block) (u v : V s) (h : before s u v) :
    ends s (pickPair s u v h) = (u,v) := by
  induction s with
  | empty => exact nomatch u
  | point => exact False.elim h
  | join l r hl hr =>
    rcases u with u | u <;> rcases v with v | v
    · exact congrArg (Prod.map Sum.inl Sum.inl) (hl u v h)
    · rfl
    · exact False.elim h
    · exact congrArg (Prod.map Sum.inr Sum.inr) (hr u v h)

def edgeEquiv (s : Block) : E s ≃ {p // orderedPair s p} where
  toFun e := ⟨ends s e, ends_order s e⟩
  invFun p := pickPair s p.1.1 p.1.2 p.2
  left_inv := pick_ends s
  right_inv p := Subtype.ext (ends_pick s _ _ p.2)

def corners : (s : Block) → T s → V s × V s × V s
  | .empty, p | .point, p => nomatch p
  | .join l _, .inl p =>
    let (u,v,w) := corners l p
    (.inl u,.inl v,.inl w)
  | .join _ r, .inr (.inl p) =>
    let (u,v,w) := corners r p
    (.inr u,.inr v,.inr w)
  | .join l _, .inr (.inr (.inl (e,w))) => (.inl (ends l e).1,.inl (ends l e).2,.inr w)
  | .join _ r, .inr (.inr (.inr (e,w))) => (.inl w,.inr (ends r e).1,.inr (ends r e).2)

private theorem corners_order (s : Block) (t : T s) : orderedTriple s (corners s t) := by
  induction s with
  | empty => exact nomatch t
  | point => exact nomatch t
  | join l r hl hr =>
    rcases t with t | t | ⟨e,w⟩ | ⟨e,w⟩
    · exact hl t
    · exact hr t
    · exact ⟨ends_order _ e, trivial⟩
    · exact ⟨trivial, ends_order _ e⟩

private def pickTriple : (s : Block) → (u v w : V s) → before s u v → before s v w → T s
  | .empty, v, _, _, _, _ => nomatch v
  | .point, _, _, _, h, _ => False.elim h
  | .join l _, .inl u, .inl v, .inl w, h, k => .inl (pickTriple l u v w h k)
  | .join _ r, .inr u, .inr v, .inr w, h, k => .inr (.inl (pickTriple r u v w h k))
  | .join l _, .inl u, .inl v, .inr w, h, _ => .inr (.inr (.inl (pickPair l u v h,w)))
  | .join _ r, .inl u, .inr v, .inr w, _, k => .inr (.inr (.inr (pickPair r v w k,u)))
  | .join _ _, .inr _, .inl _, _, h, _ => False.elim h
  | .join _ _, _, .inr _, .inl _, _, k => False.elim k

private theorem pick_corners (s : Block) (t : T s) :
    pickTriple s _ _ _ (corners_order s t).1 (corners_order s t).2 = t := by
  induction s with
  | empty => exact nomatch t
  | point => exact nomatch t
  | join l r hl hr =>
    rcases t with t | t | ⟨e,w⟩ | ⟨e,w⟩
    · exact congrArg Sum.inl (hl t)
    · exact congrArg (Sum.inr ∘ Sum.inl) (hr t)
    · exact congrArg (fun p => Sum.inr (Sum.inr (Sum.inl (p,w)))) (pick_ends _ e)
    · exact congrArg (fun p => Sum.inr (Sum.inr (Sum.inr (p,w)))) (pick_ends _ e)

private theorem corners_pick (s : Block) (u v w : V s) (h : before s u v) (k : before s v w) :
    corners s (pickTriple s u v w h k) = (u,v,w) := by
  induction s with
  | empty => exact nomatch u
  | point => exact False.elim h
  | join l r hl hr =>
    rcases u with u | u <;> rcases v with v | v <;> rcases w with w | w
    · exact congrArg (Prod.map Sum.inl (Prod.map Sum.inl Sum.inl)) (hl u v w h k)
    · exact congrArg (fun p : V l × V l => (Sum.inl p.1,Sum.inl p.2,Sum.inr w)) (ends_pick l u v h)
    · exact False.elim k
    · exact congrArg (fun p : V r × V r => (Sum.inl u,Sum.inr p.1,Sum.inr p.2)) (ends_pick r v w k)
    · exact False.elim h
    · exact False.elim h
    · exact False.elim k
    · exact congrArg (Prod.map Sum.inr (Prod.map Sum.inr Sum.inr)) (hr u v w h k)

def tripleEquiv (s : Block) : T s ≃ {p // orderedTriple s p} where
  toFun t := ⟨corners s t, corners_order s t⟩
  invFun t := pickTriple s t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2
  left_inv := pick_corners s
  right_inv t := Subtype.ext (corners_pick s _ _ _ t.2.1 t.2.2)

theorem before_trichotomy (s : Block) (u v : V s) : before s u v ∨ u = v ∨ before s v u := by
  induction s with
  | empty => exact nomatch u
  | point => exact Or.inr (Or.inl (Subsingleton.elim (α := Unit) _ _))
  | join l r hl hr =>
    rcases u with u | u <;> rcases v with v | v
    · exact (hl u v).imp id fun h => h.imp (congrArg Sum.inl) id
    · exact Or.inl trivial
    · exact Or.inr (Or.inr trivial)
    · exact (hr u v).imp id fun h => h.imp (congrArg Sum.inr) id

theorem before_asymm (s : Block) (u v : V s) : before s u v → ¬before s v u := by
  induction s with
  | empty => exact nomatch u
  | point => exact False.elim
  | join l r hl hr =>
    rcases u with u | u <;> rcases v with v | v <;>
      first | exact hl _ _ | exact hr _ _ | exact False.elim | exact fun _ => id

theorem before_trans (s : Block) (u v w : V s) : before s u v → before s v w → before s u w := by
  induction s with
  | empty => exact nomatch u
  | point => exact False.elim
  | join l r hl hr =>
    rcases u with u | u <;> rcases v with v | v <;> rcases w with w | w <;>
      first | exact hl _ _ _ | exact hr _ _ _ | exact False.elim | exact fun _ => False.elim |
        exact fun _ _ => trivial

open Classical in
noncomputable def valAt (s : Block) (g : E s → Bool) (u v : V s) : ℕ :=
  if adjacent s g u v then 1 else 0

private theorem ends_val (s : Block) (g : E s → Bool) (e : E s) :
    valAt s g (ends s e).1 (ends s e).2 = (g e).toNat := by
  have hh : g e = bits s (graph s g) e :=
    congrFun ((graphEquiv s).left_inv g).symm e
  classical
  rw [hh]
  simp [valAt, bits, graph]
  split <;> simp_all

theorem triple_edges (s : Block) (g : E s → Bool) (t : T s) :
    edgesIn s g t =
      valAt s g (corners s t).1 (corners s t).2.1 +
      valAt s g (corners s t).1 (corners s t).2.2 +
      valAt s g (corners s t).2.1 (corners s t).2.2 := by
  classical
  have hbit (b : Bool) : (bif b then (1 : ℕ) else 0) = (if b = true then 1 else 0) := by cases b <;> rfl
  induction s with
  | empty => exact nomatch t
  | point => exact nomatch t
  | join l r hl hr =>
    rcases t with t | t | ⟨e,w⟩ | ⟨e,w⟩
    · exact hl _ _
    · exact hr _ _
    · change _ = valAt l (fun e => g (.inr (.inl e))) _ _ + _ + _
      rw [ends_val]
      simp [edgesIn, corners, valAt, adjacent, Bool.toNat, hbit]
    · change _ = _ + _ + valAt r (fun e => g (.inr (.inr e))) _ _
      rw [ends_val]
      simp [edgesIn, corners, valAt, adjacent, Bool.toNat, hbit]
      omega

end FelixCensus

namespace FelixCensus
open Classical

variable {R : Type*} [CommSemiring R]

private theorem noedges (s : Block) [IsEmpty (E s)] [IsEmpty (T s)]
    (z : ℕ → R) (w : E s → Bool → R) : F s z w = 1 := by
  classical
  simp [F, weight]

theorem evaluate_eq (s : Block) (z : ℕ → R) (w : E s → Bool → R) : evaluate s z w = F s z w := by
  induction s with
  | empty =>
    let : IsEmpty (E .empty) := inferInstanceAs (IsEmpty Empty)
    let : IsEmpty (T .empty) := inferInstanceAs (IsEmpty Empty)
    exact (noedges _ _ _).symm
  | point =>
    let : IsEmpty (E .point) := inferInstanceAs (IsEmpty Empty)
    let : IsEmpty (T .point) := inferInstanceAs (IsEmpty Empty)
    exact (noedges _ _ _).symm
  | join l r hl hr =>
    rw [recurrence]
    simp only [evaluate, hl, hr]

/-- The computation counts each labelled simple graph exactly once. -/
theorem enumerate_graphs (s : Block) (z : ℕ → R) (w : E s → Bool → R) :
    evaluate s z w = ∑ G : SimpleGraph (V s), weight s z w (bits s G) := by
  rw [evaluate_eq]
  exact Fintype.sum_equiv (graphEquiv s) _ _ fun g =>
    congrArg (weight s z w) ((graphEquiv s).left_inv g).symm

end FelixCensus

namespace FelixCensus

theorem card_balanced (n : ℕ) : Fintype.card (V (balanced n)) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · rw [balanced]
      change Fintype.card Empty = 0
      simp
    · rw [balanced]
      change Fintype.card Unit = 1
      simp
    · rw [balanced]
      change Fintype.card (V (balanced ((n+2)/2)) ⊕ V (balanced ((n+2)-(n+2)/2))) = n+2
      rw [Fintype.card_sum, ih _ (by omega), ih _ (by omega)]
      omega

open Classical in
noncomputable def edgeCount (s : Block) (g : E s → Bool) : ℕ :=
  ∑ e : E s, (g e).toNat

open Classical in
theorem census_polynomial {R : Type*} [CommSemiring R] (n : ℕ) (x : R) (z : ℕ → R) :
    evaluate (balanced n) z (fun _ b => x ^ b.toNat) =
      ∑ G : SimpleGraph (V (balanced n)), x ^ edgeCount _ (bits _ G) *
        ∏ t : T (balanced n), z (edgesIn _ (bits _ G) t) := by
  rw [enumerate_graphs]
  simp only [weight, edgeCount, Finset.prod_pow_eq_pow_sum]

end FelixCensus

namespace FelixCensus

private theorem val_bits {s : Block} (G : SimpleGraph (V s)) (u v : V s) :
    valAt s (bits s G) u v = indicator G u v := by
  have h : graph s (bits s G) = G := (graphEquiv s).right_inv G
  have ha : adjacent s (bits s G) u v ↔ G.Adj u v := by
    change (graph s (bits s G)).Adj u v ↔ G.Adj u v
    rw [h]
  classical simp only [valAt, indicator, ha]

private theorem edgeCount_bits {s : Block} (G : SimpleGraph (V s)) :
    edgeCount s (bits s G) = size G := by
  classical
  unfold edgeCount size
  refine Fintype.sum_equiv (edgeEquiv s) _ _ fun e => ?_
  simp [edgeEquiv, bits, indicator, Bool.toNat]
  by_cases h : G.Adj (ends s e).1 (ends s e).2 <;> simp [h]

open Classical in
/-- Evaluate the generating function over all labelled simple graphs, with one factor for each
    ordered representative of a three-element vertex set and one power of x per edge. -/
theorem exact_census {R : Type*} [CommSemiring R] (n : ℕ) (x : R) (z : ℕ → R) :
    evaluate (balanced n) z (fun _ b => x ^ b.toNat) =
      ∑ G : SimpleGraph (V (balanced n)), x ^ size G *
        ∏ p : {p // orderedTriple (balanced n) p}, z (tripleSize G p.val) := by
  rw [census_polynomial]
  apply Finset.sum_congr rfl
  intro G _
  rw [edgeCount_bits]
  congr 1
  refine Fintype.prod_equiv (tripleEquiv _) _ _ fun t => ?_
  simp [tripleEquiv, tripleSize, triple_edges, val_bits]

end FelixCensus

theorem OMA.solution : type_of% @OMA.S_mo_194345.main := by
  exact ⟨FelixCensus.card_balanced, fun R _ n x z => FelixCensus.exact_census (R := R) n x z⟩
