import OMAStatements.S_oeis_a349296
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Option
import Mathlib.Analysis.SpecificLimits.Basic

/-! The six free-edge labelings are counted up to vertex permutations. Nearly regular
assignments give order n^5 labeled configurations. The ones with repeated edge
lengths use at most four lengths besides n, so there are only order n^4 of them.
Every other labeling belongs to an orbit of size 24. -/

namespace OMA.S_oeis_a349296
open scoped Matrix
private def edgeMatrix (x01 x02 x03 x12 x13 x23 : ℤ) : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 1, 1, 1, 1;
     1, 0, x01, x02, x03;
     1, x01, 0, x12, x13;
     1, x02, x12, 0, x23;
     1, x03, x13, x23, 0]

set_option maxHeartbeats 4000000 in
private theorem edgeMatrix_det (x01 x02 x03 x12 x13 x23 : ℤ) :
    (edgeMatrix x01 x02 x03 x12 x13 x23).det =
      0 - 2 * x01 * x01 * x23 - 2 * x01 * x02 * x12 + 2 * x01 * x02 * x13 + 2 * x01 * x02 * x23 + 2 * x01 * x03 * x12 - 2 * x01 * x03 * x13 + 2 * x01 * x03 * x23 + 2 * x01 * x12 * x23 + 2 * x01 * x13 * x23 - 2 * x01 * x23 * x23 - 2 * x02 * x02 * x13 + 2 * x02 * x03 * x12 + 2 * x02 * x03 * x13 - 2 * x02 * x03 * x23 + 2 * x02 * x12 * x13 - 2 * x02 * x13 * x13 + 2 * x02 * x13 * x23 - 2 * x03 * x03 * x12 - 2 * x03 * x12 * x12 + 2 * x03 * x12 * x13 + 2 * x03 * x12 * x23 - 2 * x12 * x13 * x23 := by
  simp [edgeMatrix, Matrix.det_succ_row_zero (n := 4), Matrix.det_succ_row_zero (n := 3),
    Fin.succAbove, Matrix.det_fin_three, Fin.sum_univ_succ, Matrix.submatrix_apply]
  <;> norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Fin.succ]
  <;> ring

private def Near (N x : ℤ) : Prop := 98*N ≤ 100*x ∧ x ≤ N

private theorem loprod {N x y z : ℤ} (hx : Near N x) (hy : Near N y) (hz : Near N z)
    (hN : 0 ≤ N) : 98^3 * N^3 ≤ 100^3 * (x*y*z) := by
  have x0 : 0 ≤ x := by have := hx.1; omega
  have y0 : 0 ≤ y := by have := hy.1; omega
  have z0 : 0 ≤ z := by have := hz.1; omega
  have b : (98*N)*(98*N)*(98*N) ≤ (100*x)*(100*y)*(100*z) := by
    have hx' := hx.1
    have hy' := hy.1
    have hz' := hz.1
    gcongr
  nlinarith only [b]
private theorem hiprod {N x y z : ℤ} (hx : Near N x) (hy : Near N y) (hz : Near N z)
    (hN : 0 ≤ N) : x*y*z ≤ N^3 := by
  have x0 : 0 ≤ x := by have := hx.1; omega
  have y0 : 0 ≤ y := by have := hy.1; omega
  have z0 : 0 ≤ z := by have := hz.1; omega
  have b : x*y*z ≤ N*N*N := by
    have hx' := hx.2
    have hy' := hy.2
    have hz' := hz.2
    gcongr
  nlinarith only [b]
private theorem nearDet {N x01 x02 x03 x12 x13 x23 : ℤ} (hN : 0 < N)
    (h01 : Near N x01)
    (h02 : Near N x02)
    (h03 : Near N x03)
    (h12 : Near N x12)
    (h13 : Near N x13)
    (h23 : Near N x23) :
    0 < (edgeMatrix x01 x02 x03 x12 x13 x23).det := by
  rw [edgeMatrix_det]
  have hcube : 0 < N^3 := by positivity
  nlinarith only [hcube,
    hiprod h01 h01 h23 hN.le,
    hiprod h01 h02 h12 hN.le,
    loprod h01 h02 h13 hN.le,
    loprod h01 h02 h23 hN.le,
    loprod h01 h03 h12 hN.le,
    hiprod h01 h03 h13 hN.le,
    loprod h01 h03 h23 hN.le,
    loprod h01 h12 h23 hN.le,
    loprod h01 h13 h23 hN.le,
    hiprod h01 h23 h23 hN.le,
    hiprod h02 h02 h13 hN.le,
    loprod h02 h03 h12 hN.le,
    loprod h02 h03 h13 hN.le,
    hiprod h02 h03 h23 hN.le,
    loprod h02 h12 h13 hN.le,
    hiprod h02 h13 h13 hN.le,
    loprod h02 h13 h23 hN.le,
    hiprod h03 h03 h12 hN.le,
    hiprod h03 h12 h12 hN.le,
    loprod h03 h12 h13 hN.le,
    loprod h03 h12 h23 hN.le,
    hiprod h12 h13 h23 hN.le]
private theorem tetra_of_near {n : ℕ} (hn : 0<n) (f : Sym2 (Fin 4) → ℕ)
    (diag : ∀ e : Sym2 (Fin 4), e.IsDiag → f e = 0)
    (bounds : ∀ e : Sym2 (Fin 4), ¬e.IsDiag → 99*n ≤ 100*f e ∧ f e ≤ n) : IsTetra f := by
  have nd (i j : Fin 4) (hij : i ≠ j) : Near ((n:ℤ)^2) ((f s(i,j):ℤ)^2) := by
    obtain ⟨hlo,hhi⟩ := bounds s(i,j) (by simpa using hij)
    have lower : (99:ℤ)*n ≤ 100*f s(i,j) := by exact_mod_cast hlo
    have upper : (f s(i,j):ℤ) ≤ n := by exact_mod_cast hhi
    have hsq := mul_self_le_mul_self (by positivity : (0:ℤ) ≤ 99*n) lower
    have hsu := mul_self_le_mul_self (by positivity : (0:ℤ) ≤ (f s(i,j):ℤ)) upper
    constructor <;> nlinarith [sq_nonneg (n : ℤ)]
  have d0 (i : Fin 4) : f s(i,i) = 0 := diag _ (by simp)
  have s10 : f s((1:Fin 4),(0:Fin 4)) = f s((0:Fin 4),(1:Fin 4)) := congrArg f Sym2.eq_swap
  have s20 : f s((2:Fin 4),(0:Fin 4)) = f s((0:Fin 4),(2:Fin 4)) := congrArg f Sym2.eq_swap
  have s30 : f s((3:Fin 4),(0:Fin 4)) = f s((0:Fin 4),(3:Fin 4)) := congrArg f Sym2.eq_swap
  have s21 : f s((2:Fin 4),(1:Fin 4)) = f s((1:Fin 4),(2:Fin 4)) := congrArg f Sym2.eq_swap
  have s31 : f s((3:Fin 4),(1:Fin 4)) = f s((1:Fin 4),(3:Fin 4)) := congrArg f Sym2.eq_swap
  have s32 : f s((3:Fin 4),(2:Fin 4)) = f s((2:Fin 4),(3:Fin 4)) := congrArg f Sym2.eq_swap
  let E := edgeMatrix ((f s((0:Fin 4),(1:Fin 4)):ℤ)^2) ((f s((0:Fin 4),(2:Fin 4)):ℤ)^2) ((f s((0:Fin 4),(3:Fin 4)):ℤ)^2) ((f s((1:Fin 4),(2:Fin 4)):ℤ)^2) ((f s((1:Fin 4),(3:Fin 4)):ℤ)^2) ((f s((2:Fin 4),(3:Fin 4)):ℤ)^2)
  have mat : Matrix.reindex (finSuccEquiv 4).symm (finSuccEquiv 4).symm (cm f) = E := by
    ext i j
    fin_cases i <;> fin_cases j <;> first
    | rfl
    | change (f s((0:Fin 4),(0:Fin 4)) : ℤ)^2 = 0; rw [d0]; norm_num
    | change (f s((1:Fin 4),(1:Fin 4)) : ℤ)^2 = 0; rw [d0]; norm_num
    | change (f s((2:Fin 4),(2:Fin 4)) : ℤ)^2 = 0; rw [d0]; norm_num
    | change (f s((3:Fin 4),(3:Fin 4)) : ℤ)^2 = 0; rw [d0]; norm_num
    | change (f s((1:Fin 4),(0:Fin 4)) : ℤ)^2 = (f s((0:Fin 4),(1:Fin 4)) : ℤ)^2; rw [s10]
    | change (f s((2:Fin 4),(0:Fin 4)) : ℤ)^2 = (f s((0:Fin 4),(2:Fin 4)) : ℤ)^2; rw [s20]
    | change (f s((3:Fin 4),(0:Fin 4)) : ℤ)^2 = (f s((0:Fin 4),(3:Fin 4)) : ℤ)^2; rw [s30]
    | change (f s((2:Fin 4),(1:Fin 4)) : ℤ)^2 = (f s((1:Fin 4),(2:Fin 4)) : ℤ)^2; rw [s21]
    | change (f s((3:Fin 4),(1:Fin 4)) : ℤ)^2 = (f s((1:Fin 4),(3:Fin 4)) : ℤ)^2; rw [s31]
    | change (f s((3:Fin 4),(2:Fin 4)) : ℤ)^2 = (f s((2:Fin 4),(3:Fin 4)) : ℤ)^2; rw [s32]
  unfold IsTetra
  rw [← Matrix.det_reindex_self (finSuccEquiv 4).symm (cm f), mat]
  apply nearDet (N := (n : ℤ)^2) (by positivity)
  all_goals exact nd _ _ (by decide)
end OMA.S_oeis_a349296

namespace OMA.S_oeis_a349296

abbrev Ed := {e : Sym2 (Fin 4) // ¬e.IsDiag}
abbrev Assignment := Sym2 (Fin 4) → ℕ

noncomputable def edgeIndex : Ed ≃ Fin 6 :=
  Fintype.equivFinOfCardEq (by decide +kernel)

noncomputable def readEdges (f : Assignment) (i : Fin 6) : ℕ :=
  f (edgeIndex.symm i).val

noncomputable def writeEdges (v : Fin 6 → ℕ) : Assignment := fun e =>
  if h : e.IsDiag then 0 else v (edgeIndex ⟨e,h⟩)

@[simp] lemma read_write (v : Fin 6 → ℕ) : readEdges (writeEdges v) = v := by
  funext i
  simp [readEdges, writeEdges, (edgeIndex.symm i).property]

lemma write_read {f : Assignment} (h : ∀ e, e.IsDiag → f e = 0) :
    writeEdges (readEdges f) = f := by
  funext e
  by_cases hd : e.IsDiag <;> simp [writeEdges, readEdges, hd, h e]

lemma write_injective : Function.Injective writeEdges := by
  intro x y h
  simpa using congrArg readEdges h

lemma finite_Tn (n : ℕ) : (Tn n).Finite := by
  let source (x : Fin 6 → Fin (n+1)) := writeEdges (fun i => (x i).val)
  apply (Set.finite_range source).subset
  intro f hf
  refine ⟨fun i => ⟨readEdges f i, ?_⟩, write_read hf.1⟩
  exact Nat.lt_succ_of_le (hf.2.1 _ (edgeIndex.symm i).property).2

noncomputable def nearValue (n : ℕ) (w : Fin 5 → Fin (n/100+1)) : Fin 6 → ℕ :=
  Fin.cons n (fun i => n - (w i).val)

lemma near_injective (n : ℕ) : Function.Injective (nearValue n) := by
  intro u v h
  funext i
  have hi := congrFun h i.succ
  simp only [nearValue, Fin.cons_succ] at hi
  apply Fin.ext
  have hu := (u i).isLt
  have hv := (v i).isLt
  omega

lemma lower_count {n : ℕ} (hn : 0 < n)
    (htetra : ∀ f : Assignment, (∀ e, e.IsDiag → f e = 0) →
       (∀ e, ¬e.IsDiag → 99*n ≤ 100*f e ∧ f e ≤ n) → IsTetra f) :
    (n/100+1)^5 ≤ a n := by
  let make := writeEdges ∘ nearValue n
  have hmem : Set.range make ⊆ Tn n := by
    rintro f ⟨w,rfl⟩
    have hdiag : ∀ e, e.IsDiag → make w e = 0 := by
      intro e he
      simp [make, Function.comp_def, writeEdges, he]
    have hb : ∀ e, ¬e.IsDiag → 99*n ≤ 100*make w e ∧ make w e ≤ n := by
      intro e he
      simp only [make, Function.comp_apply, writeEdges, dif_neg he]
      generalize edgeIndex ⟨e,he⟩ = j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp [nearValue, Fin.cons_zero]; omega
      · simp only [nearValue, Fin.cons_succ]
        have hi := (w i).isLt
        omega
    refine ⟨hdiag, fun e he => ⟨by have := (hb e he).1; omega, (hb e he).2⟩, ?_,
      htetra _ hdiag hb⟩
    refine ⟨(edgeIndex.symm 0).val, (edgeIndex.symm 0).property, ?_⟩
    change readEdges (writeEdges (nearValue n w)) 0 = n
    simp [nearValue]
  have hc := Set.ncard_le_ncard hmem (finite_Tn n)
  have hi : Function.Injective make := write_injective.comp (near_injective n)
  rw [Set.ncard_range_of_injective hi, Nat.card_fun, Nat.card_fin, Nat.card_fin] at hc
  exact hc

end OMA.S_oeis_a349296

namespace OMA.S_oeis_a349296

noncomputable def badSet (n : ℕ) : Set Assignment :=
  {f | f ∈ Tn n ∧ ¬ Function.Injective (readEdges f)}

private abbrev BadCode (n : ℕ) := (Fin 6 → Fin 5) × (Fin 4 → Fin (n+1))
private noncomputable def decodeBad (n : ℕ) (code : BadCode n) : Assignment :=
  writeEdges (fun i => Fin.cases n (fun j => (code.2 j).val) (code.1 i))

lemma bad_count (n : ℕ) : (badSet n).ncard ≤ 5^6 * (n+1)^4 := by
  classical
  have hcover : badSet n ⊆ Set.range (decodeBad n) := by
    intro f hf
    rcases hf with ⟨ht,hni⟩
    let v := readEdges f
    let values := Finset.univ.image v
    have hv (i : Fin 6) : v i ∈ values := Finset.mem_image_of_mem v (Finset.mem_univ i)
    have hvb (i : Fin 6) : v i ≤ n := (ht.2.1 _ (edgeIndex.symm i).property).2
    have hmax : n ∈ values := by
      obtain ⟨e,he,hn⟩ := ht.2.2.1
      simpa [v,readEdges, hn] using hv (edgeIndex ⟨e,he⟩)
    have hcard : values.card < 6 := by
      have hl : values.card ≤ 6 := by simpa [values] using (Finset.card_image_le (f := v) (s := Finset.univ))
      apply lt_of_le_of_ne hl
      intro he
      apply hni
      have h' := Finset.injOn_of_card_image_eq (s := Finset.univ) (f := v) (by simpa [values] using he)
      exact fun i j hij => h' (Finset.mem_univ i) (Finset.mem_univ j) hij
    let rem := values.erase n
    have hr : rem.card ≤ 4 := by rw [show rem.card = values.card - 1 from Finset.card_erase_of_mem hmax]; omega
    obtain ⟨index⟩ : Nonempty (↥rem ↪ Fin 4) := Function.Embedding.nonempty_iff_card_le.mpr (by simpa using hr)
    have small (x : ↥rem) : x.val ≤ n := by
      obtain ⟨i,hi,hx⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase x.property : x.val ∈ values)
      simpa [← hx] using hvb i
    let value (x : ↥rem) : Fin (n+1) := ⟨x.val, Nat.lt_succ_of_le (small x)⟩
    let table : Fin 4 → Fin (n+1) := Function.extend index value (fun _ => 0)
    let pick (i : Fin 6) : Fin 5 := if hi : v i = n then 0 else
      (index ⟨v i, Finset.mem_erase.mpr ⟨hi,hv i⟩⟩).succ
    refine ⟨(pick,table), ?_⟩
    rw [← write_read ht.1]
    apply congrArg writeEdges
    funext i
    change Fin.cases n (fun j => (table j).val) (pick i) = v i
    by_cases hi : v i = n
    · simp [pick,hi]
    · simp only [pick, dif_neg hi, Fin.cases_succ]
      change (Function.extend index value _ (index _)).val = _
      rw [index.injective.extend_apply]
  have hl := Set.ncard_le_ncard hcover (Set.finite_range _)
  have hh : (Set.range (decodeBad n)).ncard ≤ Nat.card (BadCode n) := by
    simpa only [Set.image_univ, Set.ncard_univ] using
      (Set.ncard_image_le (f := decodeBad n) (s := Set.univ) (Set.finite_univ))
  exact (hl.trans hh).trans_eq (by simp only [BadCode, Nat.card_prod, Nat.card_fun, Nat.card_fin])

end OMA.S_oeis_a349296

namespace OMA.S_oeis_a349296

abbrev VertexPerm := Equiv.Perm (Fin 4)
private def relabel (p : VertexPerm) (f : Assignment) : Assignment := fun e => f (e.map p)
private def orbit (f : Assignment) : Set Assignment := Set.range (fun p => relabel p f)
private lemma map_inverse (p : VertexPerm) (e : Sym2 (Fin 4)) : (e.map p).map p.symm = e := by
  induction e using Sym2.ind with | _ i j => simp
private lemma map_reverse (p : VertexPerm) (e : Sym2 (Fin 4)) : (e.map p.symm).map p = e := map_inverse p.symm e
private lemma relabel_refl (f : Assignment) : relabel (Equiv.refl _) f = f := by
  funext e
  induction e using Sym2.ind with | _ i j => rfl
private lemma relabel_trans (p q : VertexPerm) (f : Assignment) :
    relabel q (relabel p f) = relabel (q.trans p) f := by
  funext e
  induction e using Sym2.ind with | _ i j => rfl
private lemma relabel_inv (p : VertexPerm) (f : Assignment) : relabel p (relabel p.symm f) = f := by
  funext e
  simp only [relabel, map_inverse]
private lemma orbit_relabel (p : VertexPerm) (f : Assignment) : orbit (relabel p f) = orbit f := by
  ext g
  change (∃ q, relabel q (relabel p f) = g) ↔ ∃ q, relabel q f = g
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨q.trans p,(relabel_trans p q f).symm⟩
  · rintro ⟨q,rfl⟩
    exact ⟨q.trans p.symm, by rw [relabel_trans]; congr 1; ext; simp⟩
private lemma orbit_self (f : Assignment) : f ∈ orbit f := ⟨_,relabel_refl f⟩
private lemma orbit_eq_iff {f g : Assignment} : orbit g = orbit f ↔ g ∈ orbit f := by
  constructor
  · intro h
    exact h ▸ orbit_self g
  · rintro ⟨p,rfl⟩
    exact orbit_relabel p f
private lemma orbit_original (f : Assignment) :
    {g : Assignment | ∃ σ : VertexPerm, ∀ e, g (e.map σ) = f e} = orbit f := by
  ext g
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨p.symm, funext fun e => by simpa [relabel, map_inverse, map_reverse] using (hp (e.map p.symm)).symm⟩
  · rintro ⟨p,rfl⟩
    exact ⟨p.symm, fun e => by simp [relabel, map_reverse]⟩
private lemma relabel_tetra (p : VertexPerm) (f : Assignment) : IsTetra (relabel p f) ↔ IsTetra f := by
  have hm : cm (relabel p f) = (cm f).submatrix p.optionCongr p.optionCongr := by
    ext i j
    cases i <;> cases j <;> rfl
  unfold IsTetra
  rw [hm, Matrix.det_submatrix_equiv_self]
private lemma orbit_T {n : ℕ} {f : Assignment} (hf : f ∈ Tn n) : orbit f ⊆ Tn n := by
  rintro _ ⟨p,rfl⟩
  refine ⟨fun e he => hf.1 _ (he.map), fun e he => hf.2.1 _ (fun h => he ((Sym2.isDiag_map p.injective).mp h)), ?_,
    (relabel_tetra p f).mpr hf.2.2.2⟩
  obtain ⟨e,he,hn⟩ := hf.2.2.1
  refine ⟨e.map p.symm, fun h => he ((Sym2.isDiag_map p.symm.injective).mp h), ?_⟩
  simpa [relabel,map_reverse] using hn
private lemma card_perm_v : Nat.card VertexPerm = 24 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]; decide
private lemma orbit_le (f : Assignment) : (orbit f).ncard ≤ 24 := by
  rw [← card_perm_v]
  unfold orbit
  simpa only [Set.image_univ, Set.ncard_univ] using (Set.ncard_image_le (f := fun p : VertexPerm => relabel p f) (s := Set.univ) Set.finite_univ)
private lemma orbit_finite (f : Assignment) : (orbit f).Finite := Set.finite_range _

private lemma perm_edges_faithful (p q : VertexPerm)
    (h : ∀ e : Ed, e.val.map p = e.val.map q) : p = q := by
  have finiteLemma : ∀ (r : Fin 4 → Fin 4), Function.Injective r →
      (∀ i j, i ≠ j → s(r i,r j) = s(i,j)) → ∀ i, r i = i := by decide +kernel
  apply Equiv.ext
  intro i
  have hi := finiteLemma (fun j => q.symm (p j)) (q.symm.injective.comp p.injective) (fun j k hjk => by
    have hz := congrArg (Sym2.map q.symm) (h ⟨s(j,k),by simpa using hjk⟩)
    simpa using hz) i
  simpa using congrArg q hi

private lemma orbit_full {f : Assignment} (hi : Function.Injective (readEdges f)) : (orbit f).ncard = 24 := by
  rw [← card_perm_v]
  apply Set.ncard_range_of_injective
  intro p q h
  apply perm_edges_faithful
  intro e
  have eqv := congrFun h e.val
  let ep : Ed := ⟨e.val.map p, fun h => e.property ((Sym2.isDiag_map p.injective).mp h)⟩
  let eq : Ed := ⟨e.val.map q, fun h => e.property ((Sym2.isDiag_map q.injective).mp h)⟩
  have hh : readEdges f (edgeIndex ep) = readEdges f (edgeIndex eq) := by simpa [readEdges, ep,eq,relabel] using eqv
  exact congrArg Subtype.val (edgeIndex.injective (hi hh))


lemma orbit_bounds (n : ℕ) : a n ≤ 24*b n ∧ 24*b n ≤ a n + 24*(badSet n).ncard := by
  classical
  let S := (finite_Tn n).toFinset
  let good := S.filter (fun f => Function.Injective (readEdges f))
  let bad := S.filter (fun f => ¬ Function.Injective (readEdges f))
  have hA : a n = S.card := Set.ncard_eq_toFinset_card (Tn n) (finite_Tn n)
  have hB : b n = (S.image orbit).card := by
    unfold b
    simp only [orbit_original]
    rw [← Set.ncard_coe_finset]
    congr 1
    ext X
    simp [S]
  have hD : (badSet n).ncard = bad.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [badSet,bad,S]
  have fiber {f : Assignment} (hf : f ∈ S) :
      (S.filter (fun x => orbit x = orbit f)).card = (orbit f).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp only [Finset.mem_coe, Finset.mem_filter, orbit_eq_iff]
    refine ⟨And.right, fun hx => ⟨?_,hx⟩⟩
    simpa [S] using orbit_T (by simpa [S] using hf) hx
  rw [hA,hB,hD]
  constructor
  · apply Finset.card_le_mul_card_image
    intro Y hY
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hY
    rw [fiber hf]; exact orbit_le f
  · have goalGood : 24*(good.image orbit).card ≤ S.card := calc
      _ = ∑ _ ∈ good.image orbit, (24:ℕ) := by simp [mul_comm]
      _ ≤ ∑ y ∈ good.image orbit, (S.filter (fun x => orbit x = y)).card := by
        apply Finset.sum_le_sum
        intro Y hY
        obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hY
        obtain ⟨hs,hi⟩ := Finset.mem_filter.mp hf
        rw [fiber hs, orbit_full hi]
      _ = (S.filter (fun x => orbit x ∈ good.image orbit)).card :=
        Finset.sum_card_fiberwise_eq_card_filter _ _ _
      _ ≤ _ := Finset.card_filter_le _ _
    have hsub : S.image orbit ⊆ good.image orbit ∪ bad.image orbit := by
      intro Y hY
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hY
      by_cases hd : Function.Injective (readEdges f)
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hf,hd⟩))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hf,hd⟩))
    have hu := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hb : (bad.image orbit).card ≤ bad.card := Finset.card_image_le
    omega

end OMA.S_oeis_a349296

namespace OMA.S_oeis_a349296

lemma limit_of_lower (hlower : ∀ n : ℕ, 0 < n → (n/100+1)^5 ≤ a n) :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (b n : ℝ)) Filter.atTop (nhds 24) := by
  apply Metric.tendsto_atTop.mpr
  intro eps heps
  let C : ℝ := 6000000
  let K : ℝ := 240000000000
  obtain ⟨m,hm⟩ := exists_nat_gt (C*K/eps)
  refine ⟨m+1,fun n hn => ?_⟩
  have hn0 : 0 < n := by omega
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn0
  have hKN : n^5 ≤ 240000000000 * b n := calc
    n^5 ≤ (100*(n/100+1))^5 := Nat.pow_le_pow_left (by omega) _
    _ = 100^5*(n/100+1)^5 := Nat.mul_pow ..
    _ ≤ 100^5*(a n) := Nat.mul_le_mul_left _ (hlower n hn0)
    _ ≤ 100^5*(24*b n) := Nat.mul_le_mul_left _ (orbit_bounds n).1
    _ = _ := by ring
  have hK : (n:ℝ)^5 ≤ K * (b n:ℝ) := by dsimp [K]; exact_mod_cast hKN
  have hbN : 0 < b n := by by_contra! h; have hn5 := Nat.pow_pos hn0 (n:=5); omega
  have hb : 0 < (b n:ℝ) := by exact_mod_cast hbN
  have hCN : 24*b n ≤ a n + 6000000*n^4 := calc
    _ ≤ a n + 24*(badSet n).ncard := (orbit_bounds n).2
    _ ≤ a n + 24*(5^6*(n+1)^4) := by gcongr; exact bad_count n
    _ ≤ a n + 24*(5^6*(2*n)^4) := by gcongr; omega
    _ = _ := by ring
  have hC : 24*(b n:ℝ) ≤ (a n:ℝ) + C*(n:ℝ)^4 := by dsimp [C]; exact_mod_cast hCN
  have hN : C*K < (n:ℝ)*eps := by
    apply (div_lt_iff₀ heps).mp
    exact hm.trans_le (by exact_mod_cast (show m ≤ n by omega))
  have hlt : C*(n:ℝ)^4 < eps * (b n:ℝ) := by
    have h1 := mul_lt_mul_of_pos_right hN (pow_pos hnR 4)
    have h2 := mul_le_mul_of_nonneg_left hK heps.le
    apply (mul_lt_mul_iff_right₀ (show 0 < K by norm_num [K])).mp
    calc
      K*(C*(n:ℝ)^4) = (C*K)*(n:ℝ)^4 := by ring
      _ < ((n:ℝ)*eps)*(n:ℝ)^4 := h1
      _ = eps*(n:ℝ)^5 := by ring
      _ ≤ eps*(K*(b n:ℝ)) := h2
      _ = K*(eps*(b n:ℝ)) := by ring
  have hu : (a n:ℝ) / (b n:ℝ) ≤ 24 := (div_le_iff₀ hb).mpr (by exact_mod_cast (orbit_bounds n).1)
  change dist ((a n:ℝ)/(b n:ℝ)) 24 < eps
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu)]
  have hl : 24-eps < (a n:ℝ)/(b n:ℝ) := by
    apply (lt_div_iff₀ hb).mpr
    linarith
  linarith

end OMA.S_oeis_a349296

open OMA.S_oeis_a349296 in
theorem OMA.solution : type_of% @OMA.S_oeis_a349296.main := by
  apply limit_of_lower
  intro n hn
  exact lower_count hn (tetra_of_near hn)
