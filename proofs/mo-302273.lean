import OMAStatements.S_mo_302273

/-! Parity of two-row tables of every size. The first three values were checked previously by Genbox. -/

section
namespace FelixDescent
open Finset
noncomputable section
variable {O E : Type*} [Fintype O] [Fintype E] [DecidableEq O] [DecidableEq E]

/-- The two copies of each right vertex have exactly the same left neighbors. -/
abbrev Slots (O E : Type*) := O ⊕ (E ⊕ E)

def comparison {q : ℕ} (x y : Fin q) : ℤ := if y < x then -1 else 1

def halfWeight {q : ℕ} (A : O → E → Bool) (a : O → Fin q) (b : E → Fin q) : ℤ :=
  ∏ e, ∏ o, if A o e then comparison (a o) (b e) else 1

def fullWeight {q : ℕ} (A : O → E → Bool) (f : Slots O E → Fin q) : ℤ :=
  halfWeight A (fun i => f (.inl i)) (fun i => f (.inr (.inl i))) *
  halfWeight A (fun i => f (.inl i)) (fun i => f (.inr (.inr i)))

theorem sum_squares (q : ℕ) (A : O → E → Bool) :
    (∑ f : Slots O E → Fin q, fullWeight A f) =
      ∑ a : O → Fin q, (∑ b : E → Fin q, halfWeight A a b)^2 := by
  classical
  let U := Equiv.sumArrowEquivProdArrow O (E ⊕ E) (Fin q)
  let V := Equiv.sumArrowEquivProdArrow E E (Fin q)
  let T := U.trans (Equiv.prodCongr (Equiv.refl _) V)
  rw [Fintype.sum_equiv T (fullWeight A) (fun x => halfWeight A x.1 x.2.1 * halfWeight A x.1 x.2.2) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type, pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]

def localWeight {q : ℕ} (A : O → E → Bool) (a : O → Fin q) (e : E) (y : Fin q) : ℤ :=
  ∏ o, if A o e then comparison (a o) y else 1

theorem half_sum {q : ℕ} (A : O → E → Bool) (a : O → Fin q) :
    (∑ b : E → Fin q, halfWeight A a b) = ∏ e, ∑ y, localWeight A a e y := by
  classical
  exact (Fintype.prod_sum (localWeight A a)).symm

theorem natAbs_local {q : ℕ} (A : O → E → Bool) (a : O → Fin q) (e : E) (y : Fin q) :
    |localWeight A a e y| = 1 := by
  unfold localWeight
  rw [Finset.abs_prod]
  exact Finset.prod_eq_one (fun i _ => by split <;> simp [comparison, apply_ite abs])

theorem natAbs_full {q : ℕ} (A : O → E → Bool) (x : Slots O E → Fin q) :
    |fullWeight A x| = 1 := by
  have h (a : O → Fin q) (b : E → Fin q) : |halfWeight A a b| = 1 := by
    change |∏ e, localWeight A a e (b e)| = 1
    rw [Finset.abs_prod]
    exact Finset.prod_eq_one (fun i _ => natAbs_local _ _ _ _)
  simp [fullWeight,abs_mul,h]

theorem local_at_top {m : ℕ} (A : O → E → Bool) (a : O → Fin (4*m))
    (ha : ∀ i, (a i).val < m) (e : E) (y : Fin (4*m)) (hy : m ≤ y.val) :
    localWeight A a e y = 1 := by
  apply Finset.prod_eq_one
  intro i _
  have h : ¬ y < a i := by have := ha i; change ¬ y.val < (a i).val; omega
  simp [comparison,h]

end
end FelixDescent
end

section
namespace FelixDescent
open Finset
noncomputable section
variable {O E : Type*} [Fintype O] [Fintype E] [DecidableEq O] [DecidableEq E]

theorem one_site_lower {m : ℕ} (A : O → E → Bool) (a : O → Fin (4*m))
    (ha : ∀ i, (a i).val < m) (e : E) : (m:ℤ) ≤ ∑ y, localWeight A a e y := by
  classical
  let W := localWeight A a e
  change _ ≤ ∑ y, W y
  rw [Fintype.sum_equiv finProdFinEquiv.symm W (fun (p : Fin 4 × Fin m) => W (finProdFinEquiv p))
    (fun x => congrArg W (finProdFinEquiv.apply_symm_apply x).symm), Fintype.sum_prod_type]
  have h1 (i : Fin 4) (hi : i ≠ 0) (j : Fin m) : W (finProdFinEquiv (i,j)) = 1 := by
    apply local_at_top A a ha
    change m ≤ j.val + m*i.val
    have hh : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr (fun h => hi (Fin.ext h))
    nlinarith
  have h0 : -(m:ℤ) ≤ ∑ j : Fin m, W (finProdFinEquiv ((0:Fin 4),j)) := by
    calc
      _ = ∑ _j : Fin m, (-1:ℤ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum; intro j _
        have h := neg_abs_le (W (finProdFinEquiv ((0:Fin 4),j)))
        rw [show |W (finProdFinEquiv ((0:Fin 4),j))|=1 from natAbs_local _ _ _ _] at h
        exact h
  simp only [Fin.sum_univ_succ, Fin.succ_ne_zero, ne_eq, not_false_eq_true, h1, Finset.sum_const,
    Finset.card_univ,Fintype.card_fin, nsmul_eq_mul, mul_one]
  omega

theorem lower_grid (m : ℕ) (A : O → E → Bool) :
    (m:ℤ) ^ Fintype.card (Slots O E) ≤ ∑ x, fullWeight (q := 4*m) A x := by
  classical
  rw [sum_squares]
  let emb : (O → Fin m) ↪ (O → Fin (4*m)) :=
    ⟨fun a i => (a i).castLE (by omega),fun _ _ h => funext (fun i => Fin.castLE_injective _ (congrFun h i))⟩
  let B (a : O → Fin (4*m)) := (∑ b : E → Fin (4*m), halfWeight A a b)^2
  change _ ≤ ∑ a, B a
  have h1 (a : O → Fin m) : ((m:ℤ)^Fintype.card E)^2 ≤ B (emb a) := by
    unfold B
    rw [half_sum]
    have hh : (m:ℤ)^Fintype.card E ≤ ∏ e, ∑ y, localWeight A (emb a) e y := by
      simpa only [Finset.prod_const,Finset.card_univ] using Finset.prod_le_prod (s:=Finset.univ) (f:=fun _ : E => (m:ℤ))
        (g:=fun e => ∑ y, localWeight A (emb a) e y)
        (fun i _ => by positivity) (fun i _ => one_site_lower A _ (fun j => (a j).isLt) i)
    exact pow_le_pow_left₀ (by positivity) hh _
  calc
    (m:ℤ)^Fintype.card (Slots O E) = ∑ _a : O → Fin m, ((m:ℤ)^Fintype.card E)^2 := by
      simp [Slots, pow_add,pow_two]
    _ ≤ ∑ a : O → Fin m, B (emb a) := Finset.sum_le_sum (fun a _ => h1 a)
    _ = ∑ a ∈ Finset.univ.map emb, B a := (Finset.sum_map _ _ _).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
end
end FelixDescent
end

section
namespace FelixDescent
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def badGrid (V : Type*) [Fintype V] [DecidableEq V] (q : ℕ) : Finset (V → Fin q) :=
  univ.filter (fun f => ¬ Function.Injective f)

private def repeated (q : ℕ) (ij : V × V) : Finset (V → Fin q) :=
  univ.filter (fun f => ij.1 ≠ ij.2 ∧ f ij.1 = f ij.2)

theorem pair_count (q : ℕ) (ij : V × V) :
    (repeated q ij).card ≤ q^(Fintype.card V-1) := by
  classical
  let i := ij.1
  let X := {v : V // v ≠ i}
  let restriction (f : V → Fin q) : X → Fin q := fun v => f v.val
  have h := Finset.card_le_card_of_injOn restriction
    (s:=repeated q ij) (t:=univ) (fun _ _ => mem_univ _ ) (by
      intro f hf g hg he
      have hf' : ij.1 ≠ ij.2 ∧ f ij.1 = f ij.2 := (mem_filter.mp hf).2
      have hg' : ij.1 ≠ ij.2 ∧ g ij.1 = g ij.2 := (mem_filter.mp hg).2
      funext v
      by_cases hv : v=i
      · subst v
        exact hf'.2.trans ((congrFun he ⟨ij.2,hf'.1.symm⟩).trans hg'.2.symm)
      · exact congrFun he ⟨v,hv⟩)
  have hc : Fintype.card X = Fintype.card V-1 := by
    rw [show Fintype.card X = Fintype.card {v : V // ¬v=i} by rfl, Fintype.card_subtype_compl]
    simp
  simpa [hc] using h

theorem bad_count (q : ℕ) : (badGrid V q).card ≤ (Fintype.card V)^2*q^(Fintype.card V-1) := by
  classical
  have sub : badGrid V q ⊆ univ.biUnion (repeated (V:=V) q) := by
    intro f hf
    have h := (mem_filter.mp hf).2
    simp only [Function.Injective, not_forall] at h
    obtain ⟨i,j,h⟩ := h
    have hij : f i = f j ∧ i ≠ j := by tauto
    exact mem_biUnion.mpr ⟨(i,j),mem_univ _,mem_filter.mpr ⟨mem_univ _,hij.2,hij.1⟩⟩
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ ∑ ij : V × V, (repeated q ij).card := card_biUnion_le
    _ ≤ ∑ _ij : V × V, q^(Fintype.card V-1) := sum_le_sum (fun ij _ => pair_count q ij)
    _ = _ := by simp [pow_two]

theorem injective_sum_pos (q : ℕ) (f : (V → Fin q) → ℤ)
    (hbound : ∀ x, f x ≤ 1)
    (hpos : (Fintype.card V : ℤ)^2*(q:ℤ)^(Fintype.card V-1) < ∑ x, f x) :
    0 < ∑ x : V → Fin q with Function.Injective x, f x := by
  classical
  have hbad : (∑ x ∈ badGrid V q, f x) ≤ (Fintype.card V : ℤ)^2*(q:ℤ)^(Fintype.card V-1) := by
    calc
      _ ≤ ∑ _x ∈ badGrid V q, (1:ℤ) := sum_le_sum (fun x _ => hbound x)
      _ = ((badGrid V q).card : ℤ) := by simp
      _ ≤ _ := by exact_mod_cast bad_count (V:=V) q
  have he := Finset.sum_filter_add_sum_filter_not (s := (univ : Finset (V → Fin q))) (fun x => Function.Injective x) f
  change _ + (∑ x ∈ badGrid V q, f x) = _ at he
  linarith
end
end FelixDescent
end

section
namespace FelixDescent

open Finset Function
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] {d q : ℕ}

private def ranked (u : Set.powersetCard (Fin q) d × (V ≃ Fin d)) :
    {f : V → Fin q // Injective f} :=
  ⟨fun i => u.1.val.orderEmbOfFin u.1.prop (u.2 i),
    (u.1.val.orderEmbOfFin u.1.prop).injective.comp u.2.injective⟩

omit [Fintype V] in
private theorem ranked_range (s : Set.powersetCard (Fin q) d) (σ : V ≃ Fin d) :
    Set.range (ranked (s,σ)).val = (s.val : Set (Fin q)) := by
  change Set.range ((s.val.orderEmbOfFin s.prop) ∘ σ) = _
  rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  exact s.val.range_orderEmbOfFin s.prop

omit [Fintype V] in
private theorem ranked_injective : Injective (ranked (V := V) (d := d) (q := q)) := by
  rintro ⟨s,σ⟩ ⟨t,τ⟩ h
  have hs := congrArg (fun f : {f : V → Fin q // Injective f} => Set.range f.val) h
  simp only [ranked_range] at hs
  have hst : s=t := Subtype.ext (Finset.coe_injective hs)
  subst t
  have hσ : σ=τ := by
    apply Equiv.ext
    intro i
    exact (s.val.orderEmbOfFin s.prop).injective (congrArg (fun f => (f :
      {f : V → Fin q // Injective f}).val i) h)
  subst τ
  rfl

private theorem ranked_surjective (hd : Fintype.card V = d) :
    Surjective (ranked (V := V) (d := d) (q := q)) := by
  classical
  rintro ⟨f,hf⟩
  let s := Finset.univ.image f
  have hs : s.card = d := (Finset.card_image_of_injective _ hf).trans hd
  let e := Equiv.ofInjective f hf
  have hs' : Set.range f = (s : Set (Fin q)) := by simp [s]
  let σ := (e.trans (Equiv.setCongr hs')).trans (s.orderIsoOfFin hs).symm.toEquiv
  refine ⟨(⟨s,hs⟩, σ), Subtype.ext ?_⟩
  funext i
  change (s.orderEmbOfFin hs) ((s.orderIsoOfFin hs).symm _) = f i
  rw [← s.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  rfl

/-- Splitting injective tables into their image and their rank permutation. -/
theorem rank_sum [DecidableEq V] (hd : Fintype.card V = d) (F : (V → Fin q) → ℤ) (G : (V ≃ Fin d) → ℤ)
    (h : ∀ (s : Finset (Fin q)) (hs : s.card = d) (σ : V ≃ Fin d),
      F (fun i => s.orderEmbOfFin hs (σ i)) = G σ) :
    (∑ f : {f : V → Fin q // Injective f}, F f.val) =
      (q.choose d : ℤ) * ∑ σ, G σ := by
  classical
  let E := Equiv.ofBijective (ranked (V := V) (d := d) (q := q))
    ⟨ranked_injective, ranked_surjective hd⟩
  have he := Fintype.sum_equiv E (fun p => G p.2) (fun f => F f.val)
    (fun p => (h p.1.val p.1.prop p.2).symm)
  have hc : Fintype.card (Set.powersetCard (Fin q) d) = q.choose d := by
    rw [← Nat.card_eq_fintype_card, Set.powersetCard.card]
    simp
  rw [← he, Fintype.sum_prod_type]
  simp [hc]

theorem rank_sum_filter [DecidableEq V] (hd : Fintype.card V = d)
    (F : (V → Fin q) → ℤ) (G : (V ≃ Fin d) → ℤ)
    (h : ∀ (s : Finset (Fin q)) (hs : s.card = d) (σ : V ≃ Fin d),
      F (fun i => s.orderEmbOfFin hs (σ i)) = G σ) :
    (∑ f : V → Fin q with Injective f, F f) =
      (q.choose d : ℤ) * ∑ σ, G σ := by
  exact (Finset.sum_subtype _ (fun _ => by simp) F).trans (rank_sum hd F G h)

end

end FelixDescent
end

section
namespace FelixDescent
open Finset
noncomputable section
variable {O E : Type*} [Fintype O] [Fintype E] [DecidableEq O] [DecidableEq E]

theorem relabel_full {q r : ℕ} (A : O → E → Bool) (f : Slots O E → Fin q)
    (g : Fin q ↪o Fin r) : fullWeight A (fun i => g (f i)) = fullWeight A f := by
  simp only [fullWeight,halfWeight,comparison,OrderEmbedding.lt_iff_lt]

private theorem big_grid (d : ℕ) : ∃ m : ℕ, d^2*(4*m)^(d-1) < m^d := by
  cases d with
  | zero => exact ⟨1,by decide⟩
  | succ k =>
    let m := (k+1)^2*4^k+1
    refine ⟨m,?_⟩
    rw [Nat.succ_sub_one,mul_pow,pow_succ m, ← Nat.mul_assoc, Nat.mul_comm (m^k) m]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos (show 0 < m by dsimp [m]; omega) _)

/-- Strict parity bias for every bipartite comparison graph whose right vertex
classes are doubled. Labels run over all bijections, with no ties. -/
theorem positive_sum (A : O → E → Bool) :
    0 < ∑ σ : Slots O E ≃ Fin (Fintype.card (Slots O E)), fullWeight A σ := by
  classical
  let d := Fintype.card (Slots O E)
  obtain ⟨m,hm⟩ := big_grid d
  have hpos : (d:ℤ)^2*((4*m:ℕ):ℤ)^(d-1) < ∑ x, fullWeight (q:=4*m) A x :=
    lt_of_lt_of_le (by exact_mod_cast hm) (lower_grid m A)
  have hi := injective_sum_pos (V:=Slots O E) (4*m) (fullWeight A)
    (fun x => (le_abs_self _).trans_eq (natAbs_full A x)) hpos
  have hr := rank_sum_filter (V:=Slots O E) (q:=4*m) (d:=d) rfl (fullWeight A) (fun σ => fullWeight A σ)
    (fun s h σ => relabel_full A σ (s.orderEmbOfFin h))
  have final := hi.trans_eq hr
  contrapose! final
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) final
end
end FelixDescent
end

section
namespace FelixDescent
open Finset
noncomputable section
variable {O E : Type*} [Fintype O] [Fintype E] [DecidableEq O] [DecidableEq E]

private theorem wide_grid (d : ℕ) :
    ∃ m : ℕ, d.factorial*d^2*(4*m)^(d-1) < m^d := by
  cases d with
  | zero => exact ⟨1,by decide⟩
  | succ k =>
    let m := (k+1).factorial*(k+1)^2*4^k+1
    refine ⟨m,?_⟩
    rw [Nat.succ_sub_one,mul_pow,pow_succ m, ← Nat.mul_assoc, Nat.mul_comm (m^k) m]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos (show 0 < m by dsimp [m]; omega) _)

/-- The signed excess of labelings is at least the fraction 4^(-d)
of all d! possible orderings. -/
theorem factorial_bound (A : O → E → Bool) :
    (Fintype.card (Slots O E)).factorial ≤
      (4:ℤ)^Fintype.card (Slots O E) *
        ∑ σ : Slots O E ≃ Fin (Fintype.card (Slots O E)), fullWeight A σ := by
  classical
  let d := Fintype.card (Slots O E)
  let S : ℤ := ∑ σ : Slots O E ≃ Fin d, fullWeight A σ
  change (d.factorial:ℤ) ≤ 4^d*S
  have hs : 0 ≤ S := (positive_sum A).le
  by_contra! h
  have hgap : 4^d*S+1 ≤ (d.factorial:ℤ) := by omega
  obtain ⟨m,hm⟩ := wide_grid d
  let q := 4*m
  let F : (Slots O E → Fin q) → ℤ := fullWeight A
  have hb : (∑ x ∈ badGrid (Slots O E) q, F x) ≤ (d:ℤ)^2*(q:ℤ)^(d-1) := by
    calc
      _ ≤ ∑ _x ∈ badGrid (Slots O E) q, (1:ℤ) := sum_le_sum (fun x _ =>
        (le_abs_self _).trans_eq (natAbs_full A x))
      _ = ((badGrid (Slots O E) q).card : ℤ) := by simp
      _ ≤ _ := by exact_mod_cast bad_count (V:=Slots O E) q
  have hr := rank_sum_filter (V:=Slots O E) (d:=d) (q:=q) rfl F (fun σ => fullWeight A σ)
    (fun s h σ => relabel_full A σ (s.orderEmbOfFin h))
  have ht := Finset.sum_filter_add_sum_filter_not (s := (univ : Finset (Slots O E → Fin q)))
    (fun x => Function.Injective x) F
  change (∑ x with Function.Injective x, F x) + (∑ x ∈ badGrid (Slots O E) q, F x) = _ at ht
  have hg : (m:ℤ)^d ≤ (q.choose d:ℤ)*S + (d:ℤ)^2*(q:ℤ)^(d-1) := by
    calc
      _ ≤ ∑ x, F x := lower_grid m A
      _ = _ := ht.symm
      _ ≤ _ := add_le_add hr.le hb
  have hq : (d.factorial:ℤ)*(q.choose d:ℤ) ≤ (q:ℤ)^d := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose q d ▸ Nat.descFactorial_le_pow q d :
      d.factorial * q.choose d ≤ q^d)
  have hh : (d.factorial:ℤ)*((d:ℤ)^2*(q:ℤ)^(d-1)) < (m:ℤ)^d := by
    rw [← mul_assoc]
    exact_mod_cast hm
  have hmul := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg d.factorial : 0 ≤ (d.factorial:ℤ))
  have hag := mul_le_mul_of_nonneg_right hgap (show 0 ≤ (m:ℤ)^d by positivity)
  have hsq := mul_le_mul_of_nonneg_right hq hs
  have hw : (q:ℤ)^d = (4:ℤ)^d*(m:ℤ)^d := by simp [q,mul_pow]
  rw [hw] at hsq
  nlinarith only [hmul,hag,hsq,hh]
end
end FelixDescent
end

section
namespace FelixDescent

open OMA.S_mo_302273

/-- The word listing the values of a permutation in row-major order. -/
def rankWord {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ :=
  List.ofFn (fun i => (σ i).val)

private theorem rankWord_injective (n : ℕ) : Function.Injective (@rankWord n) := by
  intro σ τ h
  apply Equiv.ext
  intro i
  exact Fin.ext (congrFun (List.ofFn_injective h) i)

private theorem rankWord_mem {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    rankWord σ ∈ (List.range n).permutations' := by
  apply List.mem_permutations'.mpr
  have h : List.ofFn (fun x : Fin n => x.val) = List.range n := by
    simp [List.ofFn_eq_map]
  simpa only [rankWord, ← h, Function.comp_def] using σ.ofFn_comp_perm (fun x => x.val)

/-- Every row-major permutation occurs exactly once. This identity is independent of
the choice of statistic on the words. -/
theorem sum_permutation_words {M : Type*} [AddCommMonoid M] (n : ℕ) (f : List ℕ → M) :
    (((List.range n).permutations').map f).sum =
      ∑ σ : Equiv.Perm (Fin n), f (rankWord σ) := by
  classical
  let e : Equiv.Perm (Fin n) ↪ List ℕ := ⟨rankWord, rankWord_injective n⟩
  have hp := List.permutations_perm_permutations' (List.range n)
  have hn := hp.nodup_iff.mp (List.nodup_permutations _ (List.nodup_range))
  have H : Finset.univ.map e = (List.range n).permutations'.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro l hl
      obtain ⟨σ, _, rfl⟩ := Finset.mem_map.mp hl
      exact List.mem_toFinset.mpr (rankWord_mem σ)
    · rw [List.toFinset_card_of_nodup hn, ← hp.length_eq, List.length_permutations,
        List.length_range, Finset.card_map, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← List.sum_toFinset f hn, ← H, Finset.sum_map]
  rfl

theorem signedSum_eq_permutations (n : ℕ) :
    signedSum n = ∑ σ : Equiv.Perm (Fin (2*n)), (-1 : ℤ)^descents n (rankWord σ) :=
  sum_permutation_words _ _

end FelixDescent
end

section
namespace FelixDescent
open Finset
noncomputable section
def gridWeight {n q : ℕ} (t : Fin n × Fin 2 → Fin q) : ℤ :=
  ∏ i : Fin (n-1), ∏ a : Fin 2, ∏ b : Fin 2,
    comparison (t (⟨i,by omega⟩,a)) (t (⟨i+1,by omega⟩,b))
end
end FelixDescent
end

section
namespace FelixDescent
open Finset
noncomputable section
abbrev Ev (n : ℕ) := {i : Fin n // i.val % 2 = 0}
abbrev Od (n : ℕ) := {i : Fin n // i.val % 2 = 1}
abbrev leftSlots (n : ℕ) := Ev n × Fin 2
def neighbors {n : ℕ} (p : Od n × Ev n) : Prop :=
  p.1.val.val + 1 = p.2.val.val ∨ p.2.val.val + 1 = p.1.val.val
instance {n} (p : Od n × Ev n) : Decidable (neighbors p) := by unfold neighbors; infer_instance
def gridAdj (n : ℕ) (o : leftSlots n) (e : Od n) : Bool := decide (neighbors (e,o.1))

def slotGrid (n : ℕ) : Slots (leftSlots n) (Od n) ≃ Fin n × Fin 2 where
  toFun
    | .inl (i,r) => (i.val,r)
    | .inr (.inl i) => (i.val,0)
    | .inr (.inr i) => (i.val,1)
  invFun p := if h : p.1.val % 2 = 0 then .inl (⟨p.1,h⟩,p.2)
    else if p.2 = 0 then .inr (.inl ⟨p.1,by omega⟩) else .inr (.inr ⟨p.1,by omega⟩)
  left_inv := by
    rintro (⟨⟨i,hi⟩,r⟩ | (⟨i,hi⟩ | ⟨i,hi⟩))
    · simp [hi]
    · simp [hi]
    · simp [hi]
  right_inv := by
    rintro ⟨i,r⟩
    by_cases h : i.val % 2 = 0
    · simp [h]
    · fin_cases r <;> simp [h]

private def edgeEquiv (n : ℕ) : Fin (n-1) ≃ {p : Od n × Ev n // neighbors p} where
  toFun i := if h : i.val % 2 = 0 then
      ⟨(⟨⟨i+1,by omega⟩,by simp; omega⟩,⟨⟨i,by omega⟩,h⟩),Or.inr rfl⟩
    else ⟨(⟨⟨i,by omega⟩,by simp; omega⟩, ⟨⟨i+1,by omega⟩,by simp; omega⟩),Or.inl rfl⟩
  invFun p := ⟨min p.val.1.val.val p.val.2.val.val, by
    obtain ⟨⟨⟨⟨i,hi⟩,_⟩,⟨⟨j,hj⟩,_⟩⟩,h⟩ := p
    change i+1=j ∨ j+1=i at h; simp; omega⟩
  left_inv := by intro i; by_cases h : i.val%2=0 <;> apply Fin.ext <;> simp [h]
  right_inv := by
    rintro ⟨⟨⟨⟨i,hi⟩,hip⟩,⟨⟨j,hj⟩,hjp⟩⟩,h⟩
    change i%2=1 at hip
    change j%2=0 at hjp
    change i+1=j ∨ j+1=i at h
    rcases h with rfl|rfl <;> simp [hip,hjp]

private def pairWeight {n q} (t : Fin n × Fin 2 → Fin q) (i j : Fin n) :=
  ∏ r : Fin 2, ∏ s : Fin 2, comparison (t (i,r)) (t (j,s))

private theorem pair_swap {n q} (t : Fin n × Fin 2 → Fin q) (ht : Function.Injective t)
    (i j : Fin n) (hij : i ≠ j) : pairWeight t i j = pairWeight t j i := by
  have h (r s : Fin 2) : comparison (t (j,s)) (t (i,r)) = -comparison (t (i,r)) (t (j,s)) := by
    have hn : t (i,r) ≠ t (j,s) := fun e => hij (congrArg Prod.fst (ht e))
    rcases lt_or_gt_of_ne hn with e|e <;> simp [comparison,e,not_lt_of_gt e]
  simp only [pairWeight,Fin.prod_univ_two,h]
  ring

theorem grid_eq_pairs {n q} (t : Fin n × Fin 2 → Fin q) (ht : Function.Injective t) :
    gridWeight t = ∏ p : {p : Od n × Ev n // neighbors p},
      pairWeight t p.val.2.val p.val.1.val := by
  change (∏ i : Fin (n-1), pairWeight t ⟨i,by omega⟩ ⟨i+1,by omega⟩) = _
  apply Fintype.prod_equiv (edgeEquiv n)
  intro i
  dsimp [edgeEquiv]
  split
  · rfl
  · apply pair_swap _ ht
    intro e
    have := congrArg Fin.val e
    simp at this

private theorem pairs_eq_full {n q} (t : Fin n × Fin 2 → Fin q) :
    (∏ p : {p : Od n × Ev n // neighbors p}, pairWeight t p.val.2.val p.val.1.val) =
      fullWeight (gridAdj n) (t ∘ slotGrid n) := by
  classical
  let v (p : Od n × Ev n) := pairWeight t p.2.val p.1.val
  rw [← Finset.prod_subtype (Finset.univ.filter neighbors) (by simp) v,
      Finset.prod_filter,Fintype.prod_prod_type]
  unfold fullWeight halfWeight
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  simp only [Fintype.prod_prod_type]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : neighbors (j,i)
  · simp [v,pairWeight,Fin.prod_univ_two,gridAdj,h,slotGrid]
    ring
  · simp [gridAdj,h]

theorem grid_eq_full {n q} (t : Fin n × Fin 2 → Fin q) (ht : Function.Injective t) :
    gridWeight t = fullWeight (gridAdj n) (t ∘ slotGrid n) :=
  (grid_eq_pairs t ht).trans (pairs_eq_full t)

/-- Relabeling the two-row path by its bipartite column classes preserves the sign. -/
theorem grid_sum_full (n q : ℕ) :
    (∑ t : (Fin n × Fin 2) ≃ Fin q, gridWeight t) =
      ∑ σ : Slots (leftSlots n) (Od n) ≃ Fin q, fullWeight (gridAdj n) σ := by
  classical
  apply Fintype.sum_equiv (Equiv.equivCongr (slotGrid n).symm (Equiv.refl _))
  intro t
  exact grid_eq_full t t.injective

theorem grid_card (n : ℕ) : Fintype.card (Slots (leftSlots n) (Od n)) = 2*n := by
  simpa [Fintype.card_prod,Nat.mul_comm] using Fintype.card_congr (slotGrid n)

end
end FelixDescent
end

section
namespace FelixDescent

open OMA.S_mo_302273

/-- Store the pair (column, row) at the row-major list index. -/
def rowMajor (n : ℕ) : Fin n × Fin 2 ≃ Fin (2*n) :=
  (Equiv.prodComm (Fin n) (Fin 2)).trans finProdFinEquiv

private theorem cell_rankWord (n : ℕ) (σ : Equiv.Perm (Fin (2*n))) (r : Fin 2) (c : Fin n) :
    cell n (rankWord σ) r.val c.val = (σ (rowMajor n (c,r))).val := by
  have he : r.val * n + c.val = (rowMajor n (c,r)).val := by
    change r.val * n + c.val = c.val + n*r.val
    ac_rfl
  unfold cell
  rw [he, List.getD_eq_getElem _ _ (by simp [rankWord])]
  simp [rankWord]

private theorem sign_rankWord (n : ℕ) (σ : Equiv.Perm (Fin (2*n))) :
    (-1:ℤ)^descents n (rankWord σ) = gridWeight ((rowMajor n).trans σ) := by
  simp only [descents, ← Fin.sum_univ_eq_sum_range, ← Finset.prod_pow_eq_pow_sum, gridWeight]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro a _
  apply Finset.prod_congr rfl
  intro b _
  let left : Fin n := ⟨i.val,by omega⟩
  let right : Fin n := ⟨i.val+1,by omega⟩
  rw [cell_rankWord n σ b right, cell_rankWord n σ a left]
  let x := σ (rowMajor n (left,a))
  let y := σ (rowMajor n (right,b))
  change (-1 : ℤ)^(if y < x then (1:ℕ) else 0) = (if y < x then -1 else 1)
  by_cases h : y < x <;> simp [h]

theorem signedSum_eq_grid (n : ℕ) :
    signedSum n = ∑ t : (Fin n × Fin 2) ≃ Fin (2*n), gridWeight t := by
  rw [signedSum_eq_permutations]
  apply Fintype.sum_equiv ((rowMajor n).symm.equivCongr (Equiv.refl _))
  intro σ
  exact sign_rankWord n σ

end FelixDescent
end

section
namespace FelixDescent

open OMA.S_mo_302273

abbrev OddTable (n : ℕ) :=
  {σ : Equiv.Perm (Fin (2*n)) // Odd (descents n (rankWord σ))}

abbrev EvenTable (n : ℕ) :=
  {σ : Equiv.Perm (Fin (2*n)) // Even (descents n (rankWord σ))}

/-- The sign convention in the original table enumeration gives even minus odd. -/
theorem signedSum_eq_card_sub (n : ℕ) :
    signedSum n = (Fintype.card (EvenTable n) : ℤ) - (Fintype.card (OddTable n) : ℤ) := by
  rw [signedSum_eq_permutations]
  have h (m : ℕ) :
      (-1 : ℤ)^m = (if Even m then 1 else 0) - (if Odd m then 1 else 0) := by
    rcases Nat.even_or_odd m with he | ho
    · simp [he.neg_one_pow, he, show ¬ Odd m by simpa using he]
    · simp [ho.neg_one_pow, ho, show ¬ Even m by simpa using ho]
  simp_rw [h]
  rw [Finset.sum_sub_distrib]
  simp [EvenTable, OddTable, Fintype.card_subtype]

/-- A surplus of even tables yields a pairing of every odd table with a distinct
even table, with at least one even table left over. -/
theorem odd_even_pairing {n : ℕ} (h : 0 < signedSum n) :
    Nonempty (OddTable n ↪ EvenTable n) ∧
      Fintype.card (OddTable n) < Fintype.card (EvenTable n) := by
  rw [signedSum_eq_card_sub, sub_pos] at h
  have hc : Fintype.card (OddTable n) < Fintype.card (EvenTable n) := by exact_mod_cast h
  exact ⟨Function.Embedding.nonempty_of_card_le hc.le, hc⟩

end FelixDescent
end

section
namespace FelixDescent
open OMA.S_mo_302273
open scoped Classical
private theorem bound_at {O E : Type*} [Fintype O] [Fintype E] [DecidableEq O] [DecidableEq E]
    (A : O → E → Bool) (q : ℕ) (hq : Fintype.card (Slots O E)=q) :
    (q.factorial:ℤ) ≤ (4:ℤ)^q * ∑ σ : Slots O E ≃ Fin q, fullWeight A σ := by
  subst q
  exact factorial_bound A

theorem source_bound (n : ℕ) :
    ((2*n).factorial:ℤ) ≤ (4:ℤ)^(2*n) * signedSum n := by
  rw [signedSum_eq_grid,grid_sum_full]
  exact bound_at _ _ (grid_card n)

theorem source_positive (n : ℕ) : 0 < signedSum n := by
  have h := source_bound n
  have hf : 0 < (((2*n).factorial:ℕ):ℤ) := by exact_mod_cast Nat.factorial_pos (2*n)
  exact pos_of_mul_pos_right (hf.trans_le h) (by positivity)
end FelixDescent
end

theorem OMA.solution : type_of% @OMA.S_mo_302273.main := by
  constructor
  · refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
  · intro n
    have h := FelixDescent.source_positive n
    exact ⟨h, FelixDescent.source_bound n, FelixDescent.odd_even_pairing h⟩
