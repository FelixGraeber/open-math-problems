import OMAStatements.S_mo_447673

section
namespace FelixRadical
open Set

private theorem normalized_deriv (a b p k z : ℝ) (ha : a < z) (hb : b < z) :
    HasDerivAt (fun x : ℝ => k * (x-b)^p * (x-a)^(-p))
      ((p * (z-a)^(-p-1)) * (k * (b-a) * (z-b)^(p-1))) z := by
  have hv (u d : ℝ) (hu : u < z) : HasDerivAt (fun x : ℝ => (x-u)^d)
      (d*(z-u)^(d-1)) z := by
    convert! (((hasDerivAt_id z).sub_const u).rpow_const (p := d) (Or.inl (sub_ne_zero.mpr hu.ne'))) using 1
    simp
  convert! (((hv b p hb).const_mul k).mul (hv a (-p) ha)) using 1
  have eqp (u d : ℝ) (hu : u < z) : (z-u)^d = (z-u)^(d-1)*(z-u) := by
    conv_lhs => rw [← sub_add_cancel d 1, Real.rpow_add (sub_pos.mpr hu), Real.rpow_one]
  rw [eqp a (-p) ha, eqp b p hb]
  ring

private theorem power_zero_aux (n : ℕ) (p : ℝ) (hp : ∀ m : ℕ, p ≠ (m:ℝ))
    (a x k : Fin n → ℝ) (ha : StrictMono a) (hx : StrictMono x)
    (hax : ∀ j i, a j ≤ x i)
    (hside : (∀ j i, a j < x i) ∨ (0 ≤ p ∧ 2 ≤ n))
    (hz : ∀ i, ∑ j, k j * (x i-a j)^p = 0) : ∀ j, k j = 0 := by
  induction n generalizing p with
  | zero => exact fun j => Fin.elim0 j
  | succ n ih =>
    have hfirst : a 0 < x 0 := by
      rcases hside with h|h
      · exact h 0 0
      · have hn : n ≠ 0 := by omega
        exact (ha (show (0 : Fin (n+1)) < Fin.last n by change 0 < n; omega)).trans_le (hax _ _)
    let f := fun z : ℝ => ∑ j, k j * (z-a j)^p * (z-a 0)^(-p)
    let g := fun z : ℝ => (p*(z-a 0)^(-p-1)) *
      ∑ j : Fin n, (k j.succ*(a j.succ-a 0))*(z-a j.succ)^(p-1)
    have hf (i) : f (x i) = 0 := by simp [f, ← Finset.sum_mul, hz]
    have hR (i : Fin n) : ∃ z ∈ Ioo (x i.castSucc) (x i.succ), g z = 0 := by
      refine exists_hasDerivAt_eq_zero (f := f) (hx Fin.castSucc_lt_succ) ?_ ((hf _).trans (hf _).symm) ?_
      · apply continuousOn_finsetSum Finset.univ
        intro j _ z hz'
        apply ContinuousAt.continuousWithinAt
        have hbase : a 0 < z := hfirst.trans_le ((hx.monotone (Fin.zero_le _)).trans hz'.1)
        have hsafe : z - a j ≠ 0 ∨ 0 ≤ p := by
          rcases hside with h|h
          · exact Or.inl (sub_ne_zero.mpr ((h j i.castSucc).trans_le hz'.1).ne')
          · exact Or.inr h.1
        exact ((continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).rpow_const hsafe)).mul
          ((continuousAt_id.sub continuousAt_const).rpow_const (Or.inl (sub_ne_zero.mpr hbase.ne'))))
      · intro z hz'
        have hab (j) : a j < z := (hax j i.castSucc).trans_lt hz'.1
        have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => normalized_deriv (a 0) (a j) p (k j) z (hab 0) (hab j))
        convert! hsum using 1
        simp [g, ← Finset.mul_sum, Fin.sum_univ_succ]
    choose y hy hy0 using hR
    have hm : StrictMono y := by
      intro i j hij
      have hj : i.succ ≤ j.castSucc := by exact Nat.succ_le_of_lt hij
      exact (hy i).2.trans_le ((hx.monotone hj).trans (hy j).1.le)
    have htail := ih (p-1) (fun m e => hp (m+1) (by push_cast; linarith))
      (fun j => a j.succ) y (fun j => k j.succ*(a j.succ-a 0))
      (ha.comp Fin.strictMono_succ) hm (fun j i => ((hax j.succ i.castSucc).trans_lt (hy i).1).le)
      (Or.inl (fun j i => (hax j.succ i.castSucc).trans_lt (hy i).1)) (by
        intro i
        have hg := hy0 i
        dsimp only [g] at hg
        apply (mul_eq_zero.mp hg).resolve_left
        apply mul_ne_zero (by simpa using hp 0)
        exact (Real.rpow_pos_of_pos (sub_pos.mpr ((hax 0 i.castSucc).trans_lt (hy i).1)) _).ne')
    have hkill (j : Fin n) : k j.succ = 0 :=
      (mul_eq_zero.mp (htail j)).resolve_right (sub_ne_zero.mpr (ha (Fin.succ_pos j)).ne')
    intro j
    refine Fin.cases ?_ hkill j
    have h := hz 0
    rw [Fin.sum_univ_succ] at h
    simp only [hkill,zero_mul,Finset.sum_const_zero,add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (Real.rpow_pos_of_pos (sub_pos.mpr hfirst) p).ne'

theorem power_half_zero {n : ℕ} (hn : 2 ≤ n) (a x k : Fin n → ℝ) (ha : StrictMono a)
    (hx : StrictMono x) (hax : ∀ j i, a j ≤ x i)
    (hzero : ∀ i, ∑ j, k j * (x i - a j) ^ (1/2 : ℝ) = 0) : ∀ j, k j = 0 := by
  apply power_zero_aux n (1/2) _ a x k ha hx hax (Or.inr ⟨by norm_num,hn⟩) hzero
  intro m h
  rcases m with _|m <;> push_cast at h <;> linarith

theorem power_neg_half_zero {n : ℕ} (a x k : Fin n → ℝ) (ha : StrictMono a)
    (hx : StrictMono x) (hax : ∀ j i, a j < x i)
    (hzero : ∀ i, ∑ j, k j * (x i-a j) ^ (-1/2 : ℝ) = 0) : ∀ j, k j = 0 := by
  apply power_zero_aux n (-1/2) _ a x k ha hx (fun j i => (hax j i).le) (Or.inl hax) hzero
  intro m
  linarith [Nat.cast_nonneg (α := ℝ) m]

end FelixRadical
end

section
namespace FelixRadical
open Finset Real Set Matrix

/-- Every underdetermined evaluation system has a nonzero coefficient vector. -/
theorem sharp_system {m n : ℕ} (hmn : m < n) (A : Fin m → Fin n → ℝ) :
    ∃ k : Fin n → ℝ, k≠0 ∧ ∀i, ∑j,k j*A i j=0 := by
  classical
  let M : Matrix (Fin m) (Fin n) ℝ := A
  let f := M.mulVecLin
  have h : ¬ Function.Injective f := by
    intro hi
    have hle := LinearMap.finrank_le_finrank_of_injective hi
    simp at hle
    omega
  obtain ⟨v,w,hvw,hne⟩ : ∃ v w, f v = f w ∧ v≠w := by
    simpa [Function.Injective] using h
  refine ⟨v-w,sub_ne_zero.mpr hne,?_⟩
  have Hz : f (v-w)=0 := by rw [map_sub,hvw,sub_self]
  intro i
  have H := congrFun Hz i
  change (∑j,A i j*(v-w) j)=0 at H
  simpa only [mul_comm] using H

theorem pair_zero_of {n : ℕ}
    (neg_half : ∀ (a x k : Fin n → ℝ), StrictMono a → StrictMono x →
      (∀j i,a j < x i) → (∀i, ∑j,k j*(x i-a j)^(-1/2:ℝ)=0) → ∀j,k j=0)
    (a b x k : Fin n → ℝ) (hab : ∀j,a j < b j) (hsep : ∀j l,j < l → b j≤a l)
    (hx : StrictMono x) (hdom : ∀j i,b j≤x i)
    (hz : ∀ i, ∑ j,k j*(√(x i-a j)-√(x i-b j))=0) : ∀j,k j=0 := by
  classical
  let M : Matrix (Fin n) (Fin n) ℝ := fun i j => √(x i-a j)-√(x i-b j)
  by_contra hn
  have hne : k≠0 := fun h => hn (fun i => congrFun h i)
  have hzero : M.mulVec k=0 := by
    ext i
    change (∑j,(√(x i-a j)-√(x i-b j))*k j)=0
    simpa only [mul_comm] using hz i
  have det := Matrix.exists_mulVec_eq_zero_iff.mp ⟨k,hne,hzero⟩
  obtain ⟨d,hd,hdM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr det
  let H (t : ℝ) := ∑ i,d i*√(x i-t)
  have HH : Continuous H := by dsimp [H];fun_prop
  have Heq (j) : H (a j)=H (b j) := by
    have Hz := congrFun hdM j
    change (∑i,d i*(√(x i-a j)-√(x i-b j)))=0 at Hz
    simp_rw [mul_sub] at Hz
    rw [sum_sub_distrib] at Hz
    exact sub_eq_zero.mp Hz
  let D (t : ℝ) := ∑i,d i * (x i-t)^(-1/2:ℝ)
  have derivH (j) (t : ℝ) (ht : t∈Ioo (a j) (b j)) : HasDerivAt H (-(D t)/2) t := by
    have hder (i : Fin n) : HasDerivAt (fun s : ℝ => d i*√(x i-s)) (-(d i*(x i-t)^(-1/2:ℝ))/2) t := by
      have hp : 0 < x i-t := sub_pos.mpr (ht.2.trans_le (hdom j i))
      have hsub : HasDerivAt (fun s : ℝ => x i-s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (x i)
      have hh := (hsub.rpow_const (p:=(1/2:ℝ)) (Or.inl hp.ne')).const_mul (d i)
      simp only [sqrt_eq_rpow]
      convert! hh using 1
      norm_num
      ring
    have hsum := HasDerivAt.fun_sum (u:=univ) (fun i _ => hder i)
    simpa only [H,D,←sum_div,sum_neg_distrib] using hsum
  have chosen (j) : ∃t∈Ioo (a j) (b j), D t=0 := by
    obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_zero (hab j) HH.continuousOn (Heq j) (derivH j)
    exact ⟨t,ht,by linarith⟩
  choose t ht hzero using chosen
  have htmono : StrictMono t := fun i j hij => (ht i).2.trans_le ((hsep i j hij).trans (ht j).1.le)
  let A (i : Fin n) := -x i.rev
  let X (i : Fin n) := -t i.rev
  let K (i : Fin n) := d i.rev
  have hA : StrictMono A := fun i j h => neg_lt_neg (hx (Fin.rev_lt_rev.mpr h))
  have hX : StrictMono X := fun i j h => neg_lt_neg (htmono (Fin.rev_lt_rev.mpr h))
  have hAX (j i) : A j < X i := neg_lt_neg ((ht i.rev).2.trans_le (hdom i.rev j.rev))
  have hK (i : Fin n) : ∑j,K j*(X i-A j)^(-1/2:ℝ)=0 := by
    have hr := Equiv.sum_comp (Fin.revPerm (n:=n)) (fun j => d j*(x j-t i.rev)^(-1/2:ℝ))
    simpa only [K,X,A,neg_sub_neg,Fin.revPerm_apply] using hr.trans (hzero i.rev)
  have Kzero := neg_half A X K hA hX hAX hK
  apply hd
  funext i
  simpa only [K, Fin.rev_rev,Pi.zero_apply] using Kzero i.rev

/-- Sharp uniqueness for the radical differences on the closed real domain.
The right endpoint may be the first node. The intermediate Rolle nodes are
strictly to its left, so inverse powers are only evaluated on positive bases. -/
theorem pair_zero {n : ℕ} (a b x k : Fin n → ℝ) (hab : ∀j,a j < b j)
    (hsep : ∀j l,j < l → b j≤a l) (hx : StrictMono x) (hdom : ∀j i,b j≤x i)
    (hz : ∀i, ∑j,k j*(√(x i-a j)-√(x i-b j))=0) : ∀j,k j=0 :=
  pair_zero_of power_neg_half_zero a b x k hab hsep hx hdom hz

end FelixRadical
end

section
namespace FelixRadical
noncomputable section
open Set

/-- Evaluations of the n column functions at a point x. -/
def eval {n : ℕ} (A : ℝ → Fin n → ℝ) (k : Fin n → ℝ) (x : ℝ) := ∑ j, k j * A x j

/-- A zero set restricted to the ray specified by the question. -/
def zeros {n : ℕ} (D : ℝ → Prop) (A : ℝ → Fin n → ℝ) (k : Fin n → ℝ) :=
  {x | D x ∧ eval A k x = 0}

def nonsingular {n : ℕ} (D : ℝ → Prop) (A : ℝ → Fin n → ℝ) : Prop :=
  ∀ x : Fin n → ℝ, StrictMono x → (∀ i, D (x i)) → ∀ k,
    (∀ i, eval A k (x i) = 0) → ∀ j, k j = 0

theorem bound {n : ℕ} {D : ℝ → Prop} {A : ℝ → Fin n → ℝ} (h : nonsingular D A)
    (k : Fin n → ℝ) (hk : k ≠ 0) (s : Finset ℝ) (hs : (↑s : Set ℝ) ⊆ zeros D A k) :
    s.card < n := by
  classical
  by_contra! hh
  obtain ⟨t,ht,hcard⟩ := Finset.exists_subset_card_eq hh
  let x := t.orderEmbOfFin hcard
  have hroot (i : Fin n) := hs (ht (t.orderEmbOfFin_mem hcard i))
  have hz := h x x.strictMono (fun i => (hroot i).1) k (fun i => (hroot i).2)
  exact hk (funext hz)

theorem prescribed {n : ℕ} {D : ℝ → Prop} {A : ℝ → Fin n → ℝ} (h : nonsingular D A)
    (s : Finset ℝ) (hn : s.card+1=n) (hs : ∀ x ∈ s, D x) :
    ∃ k : Fin n → ℝ, k ≠ 0 ∧ zeros D A k = (s : Set ℝ) := by
  classical
  let x := s.orderEmbOfFin rfl
  obtain ⟨k,hk,hzero⟩ := sharp_system (show s.card < n by omega) (fun i j => A (x i) j)
  have hsub : (↑s : Set ℝ) ⊆ zeros D A k := by
    intro z hz
    have himage : z ∈ Set.range x := by rwa [Finset.range_orderEmbOfFin]
    obtain ⟨i,rfl⟩ := himage
    exact ⟨hs _ hz,hzero i⟩
  refine ⟨k,hk,Subset.antisymm ?_ hsub⟩
  intro z hz
  by_contra hnot
  have h := bound h k hk (insert z s) (by simpa using Set.insert_subset hz hsub)
  rw [Finset.card_insert_of_notMem hnot] at h
  omega

end
end FelixRadical
end

section
namespace FelixRadical
open Finset Set Real

/-- Retain the chosen columns and extend the coefficient vector by zero. -/
theorem prescribed_subfamily {m n : ℕ} (A : ℝ → Fin n → ℝ) (D : ℝ → Prop)
    (e : Fin m ↪ Fin n) (s : Finset ℝ) (hc : s.card+1=m) (hs : ∀x∈s,D x)
    (h : nonsingular D (fun x j => A x (e j))) :
    ∃ k : Fin n → ℝ,k≠0 ∧ zeros D A k=(s:Set ℝ) := by
  classical
  obtain ⟨v,hv,hzero⟩ := prescribed h s hc hs
  let K (i : Fin n) := ∑j : Fin m, if e j=i then v j else 0
  have hK (j) : K (e j)=v j := by simp [K,e.injective.eq_iff]
  have hev (x) : eval A K x=eval (fun y j => A y (e j)) v x := by
    simp only [eval,K,Finset.sum_mul,ite_mul,zero_mul]
    rw [Finset.sum_comm]
    simp
  refine ⟨K,fun h => hv (funext (fun j => (hK j).symm.trans (congrFun h (e j)))),?_⟩
  simpa only [zeros,hev] using hzero

theorem paired_all_counts {n : ℕ} (a b : Fin n → ℝ) (hab : ∀j,a j < b j)
    (hsep : ∀j l,j < l → b j≤a l) (s : Finset ℝ) (hc : s.card < n)
    (hs : ∀x∈s,∀j,b j≤x) :
    ∃ k : Fin n → ℝ, k≠0 ∧ zeros (fun x => ∀j,b j≤x)
      (fun x j => √(x-a j)-√(x-b j)) k=(s:Set ℝ) := by
  let e := Fin.castLEOrderEmb (show s.card+1≤n by omega)
  apply prescribed_subfamily _ _ e.toEmbedding s rfl hs
  intro x hx hd k hk
  exact pair_zero (a ∘ e) (b ∘ e) x k (fun j => hab _) (fun j l h => hsep _ _ (e.strictMono h)) hx
    (fun j i => hd i _) hk

private theorem single_one {n : ℕ} (hn : 2≤n) (a : Fin n → ℝ) (ha : StrictMono a)
    (e : Fin 1 → Fin n) (he : (e 0).val=0) :
    nonsingular (fun x => ∀j,a j≤x) (fun x j => √(x-a (e j))) := by
  intro x _ hx k hk j
  have hp : 0 < √(x 0-a (e 0)) := sqrt_pos.mpr (sub_pos.mpr
    ((ha (show e 0 < (⟨1,by omega⟩ : Fin n) by change (e 0).val < 1;omega)).trans_le (hx 0 _)))
  have h := hk 0
  simp only [eval,Fin.sum_univ_one] at h
  fin_cases j
  exact (mul_eq_zero.mp h).resolve_right hp.ne'

theorem single_all_counts {n : ℕ} (hn : 2≤n) (a : Fin n → ℝ) (ha : StrictMono a)
    (s : Finset ℝ) (hc : s.card < n) (hs : ∀x∈s,∀j,a j≤x) :
    ∃ k : Fin n → ℝ, k≠0 ∧ zeros (fun x => ∀j,a j≤x)
      (fun x j => √(x-a j)) k=(s:Set ℝ) := by
  let m := s.card+1
  have hm : 0 < m := Nat.succ_pos _
  have hmn : m ≤ n := by dsimp [m];omega
  suffices H : ∀ (d : ℕ) (hd : 0 < d) (hdn : d≤n) (hcard : s.card+1=d),
      ∃ k : Fin n → ℝ,k≠0 ∧ zeros (fun x => ∀j,a j≤x) (fun x j => √(x-a j)) k=(s:Set ℝ) from H m hm hmn rfl
  intro d hd hdn hcard
  let e := Fin.castLEOrderEmb hdn
  apply prescribed_subfamily _ _ e.toEmbedding s hcard hs
  by_cases h2 : 2≤d
  · intro x hx hxD k hzero
    exact power_half_zero h2 (a ∘ e) x k (ha.comp e.strictMono) hx (fun j i => hxD i _)
      (fun i => by simp only [←sqrt_eq_rpow,Function.comp_apply]; exact hzero i)
  · have h1 : d=1 := by omega
    clear hcard
    subst d
    exact single_one hn a ha (Fin.castLEOrderEmb hdn) rfl

end FelixRadical
end

namespace FelixRadical

private theorem sharp_of_all_counts {n : ℕ} {D : ℝ → Prop} {A : ℝ → Fin n → ℝ}
    (h : nonsingular D A)
    (hfull : ∀ (s : Finset ℝ), s.card < n → (∀ x ∈ s, D x) →
      ∃ k : Fin n → ℝ, k ≠ 0 ∧ zeros D A k = (s : Set ℝ)) : OMA.S_mo_447673.SharpRootCount D A := by
  constructor
  · intro k hk s hs
    exact bound h k hk s (fun x hx => hs x hx)
  · intro s hn hs
    obtain ⟨k,hk,he⟩ := hfull s hn hs
    exact ⟨k,hk,fun x => Set.ext_iff.mp he x⟩

end FelixRadical

theorem OMA.solution : type_of% @OMA.S_mo_447673.main := by
  refine ⟨?_,?_,?_⟩
  · intro a k x hk ha
    simp [hk, Real.sqrt_eq_zero (sub_nonneg.mpr ha), sub_eq_zero]
  · intro a b k x hab hk hbx
    exact mul_ne_zero hk (sub_ne_zero.mpr (Real.sqrt_lt_sqrt (sub_nonneg.mpr hbx) (by linarith)).ne')
  · intro n hn a b hab hsep
    constructor
    · have ha : StrictMono a := fun i j hij => (hab i).trans (hsep i j hij)
      apply FelixRadical.sharp_of_all_counts _ (FelixRadical.single_all_counts hn a ha)
      intro x hx hdom k hz
      apply FelixRadical.power_half_zero hn a x k ha hx (fun j i => hdom i j)
      simpa only [FelixRadical.eval,Real.sqrt_eq_rpow] using hz
    · have hs : ∀ i j, i < j → b i ≤ a j := fun i j h => (hsep i j h).le
      apply FelixRadical.sharp_of_all_counts _ (FelixRadical.paired_all_counts a b hab hs)
      intro x hx hdom k hz
      exact FelixRadical.pair_zero a b x k hab hs hx
        (fun j i => hdom i j) hz
