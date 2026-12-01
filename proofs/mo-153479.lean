import OMAStatements.S_mo_153479
import Mathlib

/-!
A counterexample to MathOverflow 153479. Over the ring of all binary-valued
functions on the real plane, let I and J be the ideals of functions supported
in finitely many rows and columns, respectively. Both ideals are projective.
A splitting of addition onto I + J would label each grid point compatibly:
all but finitely many cells in each row have row label one, whereas all but
finitely many cells in each column have row label zero. Countably many rows
and one column outside all their exceptional sets give a contradiction.

In the free module of rank two, take the cyclic diagonal and the projective
submodule I × J. Their sum retracts onto I + J by coordinate subtraction.

The questioner mentioned products of fields in the comments. The elementary
grid obstruction is a special case of Theorem 2 in Paul Erdős, Some remarks
on set theory IV (1955), which credits the underlying result to Sierpiński.
-/

namespace SemihereditaryGrid

/-- The union of finitely many principal supports is represented by one idempotent. -/
private theorem fg_has_unit {R : Type*} [CommRing R] (idem : ∀ r : R, r * r = r)
    (I : Submodule R R) (hI : I.FG) : ∃ e ∈ I, ∀ x ∈ I, x * e = x := by
  induction I, hI using Submodule.fg_induction with
  | singleton x =>
    refine ⟨x, Submodule.subset_span (Set.mem_singleton x), ?_⟩
    intro z hz
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
    change (r * x) * x = r * x
    rw [mul_assoc, idem]
  | sup J K _ _ hj hk =>
    obtain ⟨e, he, hje⟩ := hj
    obtain ⟨f, hf, hkf⟩ := hk
    have je : e ∈ J ⊔ K := Submodule.mem_sup_left he
    have kf : f ∈ J ⊔ K := Submodule.mem_sup_right hf
    refine ⟨e + f - e * f, (J ⊔ K).sub_mem ((J ⊔ K).add_mem je kf) ((J ⊔ K).smul_mem e kf), ?_⟩
    intro z hz
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz
    have h₁ := hje u hu
    have h₂ := hkf v hv
    linear_combination (1 - f) * h₁ + (1 - e) * h₂

/-- Finitely generated ideals in a commutative Boolean ring split off the regular module. -/
theorem fg_projective {R : Type*} [CommRing R] (idem : ∀ r : R, r * r = r)
    (I : Submodule R R) (hI : I.FG) : Module.Projective R I := by
  obtain ⟨e, he, hfix⟩ := fg_has_unit idem I hI
  apply Module.Projective.of_split I.subtype ((LinearMap.id : R →ₗ[R] R).smulRight (⟨e, he⟩ : I))
  ext x
  exact hfix x x.property

private theorem binary_idem {Ω : Type*} (r : Ω → ZMod 2) : r * r = r := by
  funext t
  change r t * r t = r t
  exact (by decide : ∀ z : ZMod 2, z * z = z) (r t)

open scoped MulOpposite

private theorem opposite_idem {R : Type*} [CommRing R] (h : ∀ r : R, r * r = r)
    (r : Rᵐᵒᵖ) : r * r = r := MulOpposite.unop_injective (h r.unop)

theorem opposite_fg_projective {Ω : Type*}
    (I : Submodule (Ω → ZMod 2)ᵐᵒᵖ (Ω → ZMod 2)ᵐᵒᵖ) (hI : I.FG) :
    Module.Projective (Ω → ZMod 2)ᵐᵒᵖ I :=
  fg_projective (opposite_idem binary_idem) I hI

end SemihereditaryGrid

namespace FelixSemi

abbrev B (A : Type*) := A × A → ZMod 2

def stripIdeal {A : Type*} (coord : A × A → A) : Ideal (B A) where
  carrier := {f | ∃ s : Finset A, ∀ x : A × A, coord x ∉ s → f x = 0}
  zero_mem' := ⟨∅, fun _ _ => rfl⟩
  add_mem' := by
    classical
    rintro f g ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s ∪ t, fun x hx => ?_⟩
    simp only [Finset.mem_union, not_or] at hx
    change f x + g x = 0
    rw [hs _ hx.1, ht _ hx.2, add_zero]
  smul_mem' := by
    rintro f g ⟨s, hs⟩
    refine ⟨s, fun x hx => ?_⟩
    change f x * g x = 0
    rw [hs _ hx, mul_zero]

abbrev rowIdeal (A : Type*) : Ideal (B A) := stripIdeal Prod.fst
abbrev colIdeal (A : Type*) : Ideal (B A) := stripIdeal Prod.snd

theorem mem_rowIdeal {A : Type*} (f : B A) : f ∈ rowIdeal A ↔
    ∃ s : Finset A, ∀ x : A × A, x.1 ∉ s → f x = 0 := Iff.rfl

theorem mem_colIdeal {A : Type*} (f : B A) : f ∈ colIdeal A ↔
    ∃ s : Finset A, ∀ x : A × A, x.2 ∉ s → f x = 0 := Iff.rfl

noncomputable def stripSection {A : Type*} (coord : A × A → A) :
    stripIdeal coord →ₗ[B A] A →₀ B A := by
  classical
  let part (f : stripIdeal coord) (a : A) : B A :=
    fun x => if coord x = a then f.val x else 0
  have hfin (f : stripIdeal coord) : (Function.support (part f)).Finite := by
    obtain ⟨s, hs⟩ := f.property
    refine s.finite_toSet.subset ?_
    intro a ha
    by_contra h
    apply ha
    funext x
    by_cases hxa : coord x = a
    · simpa [part, hxa] using hs x (hxa ▸ h)
    · simp [part, hxa]
  refine { toFun := fun f => Finsupp.ofSupportFinite (part f) (hfin f)
           map_add' := ?_, map_smul' := ?_ }
  · intro f g
    ext a x
    change (if coord x = a then f.val x + g.val x else 0) =
      (if coord x = a then f.val x else 0) + (if coord x = a then g.val x else 0)
    split <;> simp_all
  · intro c f
    ext a x
    change (if coord x = a then c x * f.val x else 0) =
      c x * (if coord x = a then f.val x else 0)
    split <;> simp_all

def stripRetract {A : Type*} (coord : A × A → A) :
    (A →₀ B A) →ₗ[B A] stripIdeal coord where
  toFun f := ⟨fun x => f (coord x) x, f.support, fun x hx => by
    change f (coord x) x = 0
    rw [Finsupp.notMem_support_iff.mp hx]
    rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem stripIdeal_projective {A : Type*} (coord : A × A → A) :
    Module.Projective (B A) (stripIdeal coord) := by
  classical
  apply Module.Projective.of_split (stripSection coord) (stripRetract coord)
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext x
  change (if coord x = coord x then f.val x else 0) = f.val x
  simp

theorem rowIdeal_projective (A : Type*) : Module.Projective (B A) (rowIdeal A) :=
  stripIdeal_projective Prod.fst

theorem colIdeal_projective (A : Type*) : Module.Projective (B A) (colIdeal A) :=
  stripIdeal_projective Prod.snd

end FelixSemi

namespace FelixSemi

variable {B : Type*} [Ring B]

def diagonalFG (B : Type*) [Ring B] : Submodule B (B × B) :=
  Submodule.span B {((1 : B), (1 : B))}

theorem diagonalFG_fg : (diagonalFG B).FG :=
  Submodule.fg_span_singleton _

theorem mk_mem_diagonalFG (b : B) : (b,b) ∈ diagonalFG B := by
  exact Submodule.mem_span_singleton.mpr ⟨b, by simp [Prod.smul_mk]⟩

theorem prod_projective (I J : Submodule B B)
    [Module.Projective B I] [Module.Projective B J] :
    Module.Projective B (I.prod J) := by
  let e : (I × J) ≃ₗ[B] (I.prod J) :=
    { toFun := fun v => ⟨(v.1.1, v.2.1), v.1.2, v.2.2⟩
      invFun := fun v => (⟨v.1.1, v.2.1⟩, ⟨v.1.2, v.2.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Projective.of_equiv' e

theorem projective_sup_of_diagonal (I J : Submodule B B)
    (h : Module.Projective B ↥(diagonalFG B ⊔ I.prod J)) :
    Module.Projective B ↥(I ⊔ J) := by
  let := h
  let incl : ↥(I ⊔ J) →ₗ[B] ↥(diagonalFG B ⊔ I.prod J) :=
    { toFun := fun x => ⟨(x.1,0), by
        obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp x.2
        exact Submodule.mem_sup.mpr
          ⟨(v,v), mk_mem_diagonalFG v, (u,-v), ⟨hu, J.neg_mem hv⟩,
            Prod.ext (by simpa [add_comm] using huv) (by simp)⟩⟩
      map_add' := fun _ _ => Subtype.ext (Prod.ext rfl (by simp))
      map_smul' := fun _ _ => Subtype.ext (Prod.ext rfl (by simp)) }
  let diff : ↥(diagonalFG B ⊔ I.prod J) →ₗ[B] ↥(I ⊔ J) :=
    { toFun := fun w => ⟨w.1.1 - w.1.2, by
        obtain ⟨d, hd, t, ht, hdt⟩ := Submodule.mem_sup.mp w.2
        obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hd
        have ht' : t.1 - t.2 ∈ I ⊔ J := (I ⊔ J).sub_mem
          (Submodule.mem_sup_left ht.1) (Submodule.mem_sup_right ht.2)
        rw [← hdt, ← hs]
        simpa [Prod.smul_mk, add_sub_add_left_eq_sub] using ht'⟩
      map_add' := fun _ _ => Subtype.ext (by dsimp; abel)
      map_smul' := fun _ _ => Subtype.ext (by simp [mul_sub]) }
  exact Module.Projective.of_split incl diff (LinearMap.ext fun x =>
    Subtype.ext (sub_zero x.1))

end FelixSemi

namespace FelixSemi

private abbrev CellsRing := ℝ × ℝ → ZMod 2

/-- The coordinate idempotent forces a module map to respect values at that coordinate. -/
private theorem rowPart_congr {I J K : Submodule CellsRing CellsRing}
    (s : K →ₗ[CellsRing] I × J) (p : ℝ × ℝ) (v w : K) (h : v.val p = w.val p) :
    (s v).1.val p = (s w).1.val p := by
  classical
  let e : CellsRing := fun q => if q = p then 1 else 0
  have he : e • v = e • w := by
    apply Subtype.ext
    funext q
    change e q * v.val q = e q * w.val q
    by_cases hp : q = p
    · subst q
      rw [h]
    · simp [e, hp]
  have hmap : e • s v = e • s w := by simpa only [map_smul] using congrArg s he
  have hp := congrArg (fun z : I × J => z.1.val p) hmap
  change e p * (s v).1.val p = e p * (s w).1.val p at hp
  simpa [e] using hp

/-- Finite unions of rows and finite unions of columns generate a nonprojective ideal. -/
theorem grid_nonprojective (I J : Submodule CellsRing CellsRing)
    (hI : ∀ f : CellsRing, f ∈ I ↔ ∃ t : Finset ℝ, ∀ p : ℝ × ℝ, p.1 ∉ t → f p = 0)
    (hJ : ∀ f : CellsRing, f ∈ J ↔ ∃ t : Finset ℝ, ∀ p : ℝ × ℝ, p.2 ∉ t → f p = 0) :
    ¬ Module.Projective CellsRing ↥(I ⊔ J) := by
  classical
  intro hproj
  let K := I ⊔ J
  let sumMap : I × J →ₗ[CellsRing] K :=
    (Submodule.inclusion (show I ≤ K from le_sup_left)).coprod
      (Submodule.inclusion (show J ≤ K from le_sup_right))
  have honto : Function.Surjective sumMap := by
    rintro ⟨x, hx⟩
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hx
    exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), Subtype.ext huv⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property sumMap (LinearMap.id : K →ₗ[CellsRing] K) honto
  have hsval (v : K) (p : ℝ × ℝ) : (s v).1.val p + (s v).2.val p = v.val p :=
    congrArg (fun z : K => z.val p) (DFunLike.congr_fun hs v)
  let row (a : ℝ) : CellsRing := fun p => if p.1 = a then 1 else 0
  let col (b : ℝ) : CellsRing := fun p => if p.2 = b then 1 else 0
  have hr (a : ℝ) : row a ∈ I := (hI _).2 ⟨{a}, fun p hp => by simpa [row] using hp⟩
  have hc (b : ℝ) : col b ∈ J := (hJ _).2 ⟨{b}, fun p hp => by simpa [col] using hp⟩
  let R (n : ℕ) : K := ⟨row n, (show I ≤ K from le_sup_left) (hr n)⟩
  let C (b : ℝ) : K := ⟨col b, (show J ≤ K from le_sup_right) (hc b)⟩
  choose T hT using fun n : ℕ => (hJ _).mp (s (R n)).2.property
  have hcount : (⋃ n : ℕ, (T n : Set ℝ)).Countable :=
    Set.countable_iUnion fun n => (T n).finite_toSet.countable
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b ∉ ⋃ n : ℕ, (T n : Set ℝ) := by
    by_contra! h
    exact Set.not_countable_univ (hcount.mono fun x _ => h x)
  obtain ⟨U, hU⟩ := (hI _).mp (s (C b)).1.property
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ :=
    (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).exists_notMem_finset U
  have hncol : (s (R n)).2.val (n,b) = 0 := hT n (n,b) fun h => hb (Set.mem_iUnion.mpr ⟨n,h⟩)
  have hnrow : (s (C b)).1.val (n,b) = 0 := hU (n,b) hn
  have heq := rowPart_congr s ((n:ℝ),b) (R n) (C b) (by simp [R,C,row,col])
  have hsum := hsval (R n) (n,b)
  rw [hncol, add_zero, heq, hnrow] at hsum
  simp [R,row] at hsum

end FelixSemi

namespace FelixSemi

/-- The sum property for one scalar ring implies the same property after a scalar isomorphism. -/
theorem transport_sum_projective {R B : Type} [Ring R] [Ring B] (e : B ≃+* R)
    (h : ∀ (Q : Type) [AddCommGroup Q] [Module R Q] [Module.Projective R Q]
      (U V : Submodule R Q), U.FG → Module.Projective R V → Module.Projective R ↥(U ⊔ V))
    (P : Type) [AddCommGroup P] [Module B P] [Module.Projective B P]
    (F S : Submodule B P) (hF : F.FG) (hS : Module.Projective B S) :
    Module.Projective B ↥(F ⊔ S) := by
  let := RingHomInvPair.of_ringEquiv e
  let := RingHomInvPair.of_ringEquiv_symm e
  let : Module R P := Module.compHom P (e.symm : R →+* B)
  let E : P ≃ₛₗ[(e : B →+* R)] P :=
    { AddEquiv.refl _ with
      map_smul' := fun r v => by
        change r • v = e.symm (e r) • v
        rw [e.symm_apply_apply] }
  let : Module.Projective R P := Module.Projective.of_equiv E
  let : Module.Projective B S := hS
  have hS' : Module.Projective R (S.map E.toLinearMap) :=
    Module.Projective.of_equiv (E.submoduleMap S)
  have h' := h P (F.map E.toLinearMap) (S.map E.toLinearMap) (hF.map E.toLinearMap) hS'
  rw [← Submodule.map_sup] at h'
  let : Module.Projective R ↥((F ⊔ S).map E.toLinearMap) := h'
  exact Module.Projective.of_equiv (E.submoduleMap (F ⊔ S)).symm

end FelixSemi

open FelixSemi

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_153479.main) := by
  intro h
  let B₀ := B ℝ
  let I : Submodule B₀ B₀ := rowIdeal ℝ
  let J : Submodule B₀ B₀ := colIdeal ℝ
  have : Module.Projective B₀ I := rowIdeal_projective ℝ
  have : Module.Projective B₀ J := colIdeal_projective ℝ
  have hsum := transport_sum_projective (RingEquiv.toOpposite B₀)
    (h B₀ (fun K hK => SemihereditaryGrid.opposite_fg_projective K hK))
    (B₀ × B₀) (diagonalFG B₀) (I.prod J) diagonalFG_fg (prod_projective I J)
  exact grid_nonprojective I J mem_rowIdeal mem_colIdeal (projective_sup_of_diagonal I J hsum)
