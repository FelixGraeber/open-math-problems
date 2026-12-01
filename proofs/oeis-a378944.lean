import OMAStatements.S_oeis_a378944
import Mathlib

/-!
# Roger Ford's stamp-folding formula, OEIS A378944

Cut the fold at stamp 2. Read each wing from 2 outwards. The stamps 3 through 2k
form an open meander, labeled canonically along its alternating path from the
nearer exposed lower end. The opposite wing, with its boundary replaced by a
new root at 2, is an arbitrary rooted folding. Choosing the side of the
meander gives the factor two. Gluing recovers the original rank permutation.
-/

namespace FelixStamp
open OMA.S_oeis_a378944

def OneCut (n k : ℕ) (p : List ℕ) : Prop :=
  ∀ i, i + 1 < n → (Between p[1]! p[i]! p[i+1]! ↔ i+1=2*k)

theorem cut_distinct {n : ℕ} {p : List ℕ} (h : RootedFolding n p)
    {i j : ℕ} (hi : i<n) (hj : j<n) (hij : i≠j) : p[i]! ≠ p[j]! :=
  fun he => hij ((List.getElem!_inj (h.1 ▸ hi) (h.1 ▸ hj) h.2.1).mp he)

theorem cut_step {n k i : ℕ} {p : List ℕ} (h : RootedFolding n p)
    (hc : OneCut n k p) (hlo : 2 ≤ i) (hi : i+1<n) (hb : i+1≠2*k) :
    p[i]! < p[1]! ↔ p[i+1]! < p[1]! := by
  have ha := cut_distinct h (i:=i) (j:=1) (by omega) (by omega) (by omega)
  have he := cut_distinct h (i:=i+1) (j:=1) hi (by omega) (by omega)
  have hn : ¬ Between p[1]! p[i]! p[i+1]! := fun hh => hb ((hc i hi).1 hh)
  unfold Between at hn
  omega

theorem cut_run {n k lo j : ℕ} {p : List ℕ} (h : RootedFolding n p)
    (hc : OneCut n k p) (hl : 2 ≤ lo) (hj : lo ≤ j) (hn : j < n)
    (hb : j < 2*k ∨ 2*k ≤ lo) :
    p[lo]! < p[1]! ↔ p[j]! < p[1]! := by
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    exact (ih (by omega) (by omega)).trans (cut_step h hc (by omega) hn (by omega))

theorem bridge_between {n k : ℕ} {p : List ℕ} (hc : OneCut n k p)
    (hk : 2 ≤ k) (hn : 2*k+1≤n) : Between p[1]! p[2*k-1]! p[2*k]! := by
  have eq : 2*k-1+1=2*k := by omega
  simpa only [eq] using (hc (2*k-1) (by omega)).2 eq

/-- In the outward order of the small block, stamp 3 precedes stamp 2k. -/
theorem small_endpoint_order {n k : ℕ} {p : List ℕ} (h : RootedFolding n p)
    (hc : OneCut n k p) (hk : 2≤k) (hn : 2*k+1≤n) :
    (p[2*k-1]! < p[2]! ∧ p[2]! < p[1]!) ∨
      (p[1]! < p[2]! ∧ p[2]! < p[2*k-1]!) := by
  have hr := cut_run (lo:=2) (j:=2*k-1) h hc (by omega) (by omega) (by omega) (by omega)
  have hg := bridge_between hc hk hn
  have hnc := h.2.2.2.2 1 (2*k-1) (by omega) (by omega) (by omega)
  have eq : 2*k-1+1=2*k := by omega
  simp only [eq, show 1+1=2 by rfl] at hnc
  have hne := cut_distinct h (i:=2*k-1) (j:=2) (by omega) (by omega) (by omega)
  have htwo := cut_distinct h (i:=2) (j:=1) (by omega) (by omega) (by omega)
  unfold Crosses Between at hnc
  unfold Between at hg
  omega

/-- Both lower endpoints of the meander remain exposed when the two boundary edges are cut. -/
theorem lower_ends_exposed {n k i : ℕ} {p : List ℕ} (h : RootedFolding n p)
    (hc : OneCut n k p) (hk : 2 ≤ k) (hn : 2*k+1 ≤ n)
    (hi : 3 ≤ i) (hj : i+1 < 2*k-1) (hp : i%2 = 1) :
    ¬ Between p[2]! p[i]! p[i+1]! ∧
    ¬ Between p[2*k-1]! p[i]! p[i+1]! := by
  have hs := cut_run (lo:=2) (j:=i) h hc (by omega) (by omega) (by omega) (by omega)
  have ht := cut_run (lo:=2) (j:=i+1) h hc (by omega) (by omega) (by omega) (by omega)
  have hg := bridge_between hc hk hn
  have he := small_endpoint_order h hc hk hn
  have hc₁ := h.2.2.2.2 i 1 (by omega) (by omega) (by omega)
  have hc₂ := h.2.2.2.2 i (2*k-1) (by omega) (by omega) (by omega)
  have eq : 2*k-1+1=2*k := by omega
  simp only [eq, show 1+1=2 by rfl] at hc₁ hc₂
  have h₁ := cut_distinct h (i:=1) (j:=i) (by omega) (by omega) (by omega)
  have h₂ := cut_distinct h (i:=1) (j:=i+1) (by omega) (by omega) (by omega)
  unfold Crosses Between at hc₁ hc₂
  unfold Between at hg ⊢
  omega

end FelixStamp

namespace FelixStamp
open OMA.S_oeis_a378944

/-- Rank-list representation of a permutation of the stack. -/
def rankList {n : ℕ} (p : Equiv.Perm (Fin n)) : List ℕ :=
  List.ofFn (fun i : Fin n => (p i).val)

@[simp] theorem rankList_length {n : ℕ} (p : Equiv.Perm (Fin n)) : (rankList p).length = n := by
  simp [rankList]

@[simp] theorem rankList_get {n : ℕ} (p : Equiv.Perm (Fin n)) (i : ℕ) (hi : i<n) :
    (rankList p)[i]! = (p ⟨i,hi⟩).val := by
  rw [getElem!_pos (rankList p) i (by simpa using hi)]
  simp [rankList]

theorem rankList_nodup {n : ℕ} (p : Equiv.Perm (Fin n)) : (rankList p).Nodup := by
  rw [rankList, List.nodup_ofFn]
  exact Fin.val_injective.comp p.injective

theorem rankList_lt {n : ℕ} (p : Equiv.Perm (Fin n)) {x} (hx : x ∈ rankList p) : x < n := by
  rw [rankList, List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  exact (p i).isLt

noncomputable def rankPerm {n : ℕ} {p : List ℕ} (hl : p.length=n) (hn : p.Nodup)
    (hb : ∀ x∈p, x<n) : Equiv.Perm (Fin n) := by
  let f : Fin n → Fin n := fun i => ⟨p[i.val]'(hl ▸ i.isLt), hb _ (List.getElem_mem ..)⟩
  refine Equiv.ofBijective f (Finite.injective_iff_bijective.mp ?_)
  intro i j he
  exact Fin.ext (hn.getElem_inj_iff.mp (congrArg Fin.val he))

@[simp] theorem rankList_rankPerm {n : ℕ} {p : List ℕ} (hl : p.length=n) (hn : p.Nodup)
    (hb : ∀ x∈p, x<n) : rankList (rankPerm hl hn hb) = p := by
  apply List.ext_getElem
  · simpa using hl.symm
  · intro i hi hj
    simp [rankList, rankPerm]

theorem rankList_injective {n : ℕ} : Function.Injective (@rankList n) := by
  intro p q h
  apply Equiv.ext
  intro i
  apply Fin.ext
  simpa only [rankList_get p i.val i.isLt, rankList_get q i.val i.isLt] using
    congrArg (fun l : List ℕ => l[i.val]!) h

end FelixStamp

namespace FelixStamp
open Equiv.Perm

theorem inv_eq_of_involutive {α : Type*} {s : Equiv.Perm α} (hs : Function.Involutive s) :
    s⁻¹ = s := by
  ext x
  apply s.injective
  simp [hs x]

/-- A connected pair of involutions with a fixed lower end is one cyclic orbit under two steps. -/
theorem connected_two_step {α : Type*} (t b : Equiv.Perm α) (ht : Function.Involutive t)
    (hb : Function.Involutive b) (e : α) (he : b e = e)
    (hc : ∀ y, Relation.ReflTransGen (fun a z => t a = z ∨ b a = z) e y) :
    ∀ y, (b*t).SameCycle e y := by
  let g := b * t
  have hcj : b * g * b⁻¹ = g⁻¹ := by
    dsimp [g]
    rw [mul_inv_rev, inv_eq_of_involutive ht, inv_eq_of_involutive hb]
    ext x
    exact hb _
  have stepB {z : α} (hz : g.SameCycle e z) : g.SameCycle e (b z) := by
    have h := hz.conj (g:=b)
    rwa [hcj, sameCycle_inv, he] at h
  intro y
  induction hc y with
  | refl => exact SameCycle.refl _ _
  | tail _ edge ih =>
    rcases edge with rfl | rfl
    · have hh := stepB ih
      exact (sameCycle_apply_right (f:=g)).1 (by simpa only [g, mul_apply, ht _] using hh)
    · exact stepB ih

noncomputable def orbitOrder {N : ℕ} (g : Equiv.Perm (Fin N)) (e : Fin N)
    (hc : ∀ y, g.SameCycle e y) : Equiv.Perm (Fin N) := by
  classical
  have hg : g.IsCycleOn (Finset.univ : Finset (Fin N)) := by
    rw [Finset.coe_univ]
    refine ⟨Set.bijOn_univ.mpr g.bijective, fun x _ y _ => (hc x).symm.trans (hc y)⟩
  refine Equiv.ofBijective (fun i : Fin N => (g ^ i.val) e) ⟨?_, ?_⟩
  · intro i j h
    have hij := (hg.pow_apply_eq_pow_apply (Finset.mem_univ e)).mp h
    apply Fin.ext
    simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using hij
  · intro y
    obtain ⟨n, hn, he⟩ := hg.exists_pow_eq (Finset.mem_univ e) (Finset.mem_univ y)
    exact ⟨⟨n, by simpa using hn⟩, he⟩

/-- Read around a cycle as 0, last, 1, penultimate, ... to recover the alternating path. -/
def zigIndex {m : ℕ} (i : Fin (2*m)) : Fin (2*m) :=
  ⟨if i.val % 2 = 0 then i.val/2 else 2*m-1-i.val/2, by split <;> omega⟩

theorem zig_injective {m : ℕ} : Function.Injective (@zigIndex m) := by
  intro i j hij
  have he := congrArg Fin.val hij
  dsimp [zigIndex] at he
  apply Fin.ext
  split at he <;> split at he <;> omega

noncomputable def pathOrder {m : ℕ} (g : Equiv.Perm (Fin (2*m))) (e : Fin (2*m))
    (hc : ∀ y, g.SameCycle e y) : Equiv.Perm (Fin (2*m)) :=
  (Equiv.ofBijective zigIndex (Finite.injective_iff_bijective.mp zig_injective)).trans (orbitOrder g e hc)

theorem reflection_orbit {α : Type*} (t b : Equiv.Perm α) (ht : Function.Involutive t)
    (hb : Function.Involutive b) (e : α) (he : b e=e) (z : ℤ) :
    b (((b*t)^z) e) = ((b*t)^(-z)) e ∧
      t (((b*t)^z) e) = ((b*t)^(-z-1)) e := by
  let g := b*t
  have hsemi : SemiconjBy b g g⁻¹ := by
    change b * (b*t) = (b*t)⁻¹ * b
    rw [mul_inv_rev, inv_eq_of_involutive ht, inv_eq_of_involutive hb]
    ext x
    simp only [mul_apply, hb _]
  have h1 : b ((g^z) e) = (g^(-z)) e := by
    have h := congrArg (fun s : Equiv.Perm α => s e) (hsemi.zpow_right z).eq
    simpa [mul_apply, he, inv_zpow, zpow_neg] using h
  refine ⟨h1, ?_⟩
  change t ((g ^ z) e) = (g ^ (-z-1)) e
  rw [show -z-1 = (-1 : ℤ) + -z by omega, zpow_add, mul_apply, ← h1, zpow_neg_one]
  change t _ = ((b*t)⁻¹) _
  rw [mul_inv_rev, inv_eq_of_involutive ht, inv_eq_of_involutive hb, mul_apply, hb _]

def pathExponent (i : ℕ) : ℤ :=
  if i % 2 = 0 then (i / 2 : ℕ) else -((i / 2 : ℕ) : ℤ)-1

theorem pathExponent_succ (i : ℕ) :
    pathExponent (i+1) = if i%2=0 then -pathExponent i-1 else -pathExponent i := by
  unfold pathExponent
  split <;> split <;> simp_all <;> omega

theorem successive_labels {α : Type*} (t b : Equiv.Perm α) (ht : Function.Involutive t)
    (hb : Function.Involutive b) (e : α) (he : b e=e) (i : ℕ) :
    ((b*t)^pathExponent (i+1)) e =
      (if i%2=0 then t else b) (((b*t)^pathExponent i) e) := by
  rw [pathExponent_succ]
  split <;> simp_all [reflection_orbit t b ht hb e he (pathExponent i)]

theorem orbitOrder_apply {N : ℕ} (g : Equiv.Perm (Fin N)) (e : Fin N)
    (hc : ∀ y, g.SameCycle e y) (i : Fin N) : orbitOrder g e hc i = (g^i.val) e := rfl

theorem pathOrder_apply {m : ℕ} (g : Equiv.Perm (Fin (2*m))) (e : Fin (2*m))
    (hc : ∀ y, g.SameCycle e y) (i : Fin (2*m)) :
    pathOrder g e hc i = (g ^ pathExponent i.val) e := by
  classical
  have hg : g.IsCycleOn (Finset.univ : Finset (Fin (2*m))) := by
    rw [Finset.coe_univ]
    exact ⟨Set.bijOn_univ.mpr g.bijective, fun x _ y _ => (hc x).symm.trans (hc y)⟩
  change (g^(zigIndex i).val) e = _
  rw [← zpow_natCast, hg.zpow_apply_eq_zpow_apply (Finset.mem_univ e)]
  simp only [Finset.card_univ, Fintype.card_fin, zigIndex, pathExponent]
  split
  · rfl
  · rw [Int.modEq_iff_dvd]
    refine ⟨-1, ?_⟩
    push_cast
    omega

/-- The canonical ordering starts at the marked end and follows the two matchings. -/
theorem pathOrder_step {m : ℕ} (t b : Equiv.Perm (Fin (2*m))) (ht : Function.Involutive t)
    (hb : Function.Involutive b) (e : Fin (2*m)) (he : b e=e)
    (hc : ∀ y, (b*t).SameCycle e y) (i : ℕ) (hi : i+1<2*m) :
    pathOrder (b*t) e hc ⟨i+1, hi⟩ = (if i%2=0 then t else b) (pathOrder (b*t) e hc ⟨i,by omega⟩) := by
  simpa only [pathOrder_apply] using successive_labels t b ht hb e he i

theorem pathOrder_start {m : ℕ} (g : Equiv.Perm (Fin (2*m))) (e : Fin (2*m))
    (hc : ∀ y, g.SameCycle e y) (hm : 0 < m) : pathOrder g e hc ⟨0,by omega⟩ = e := by
  simp [pathOrder_apply, pathExponent]

theorem pathOrder_unique {m : ℕ} (t b : Equiv.Perm (Fin (2*m))) (ht : Function.Involutive t)
    (hb : Function.Involutive b) (e : Fin (2*m)) (he : b e=e)
    (hc : ∀ y, (b*t).SameCycle e y) (f : Equiv.Perm (Fin (2*m))) (hm : 0 < m)
    (h0 : f ⟨0, by omega⟩ = e) (hstep : ∀ i (hi : i+1<2*m),
      f ⟨i+1,hi⟩ = (if i%2=0 then t else b) (f ⟨i,by omega⟩)) :
    f = pathOrder (b*t) e hc := by
  apply Equiv.ext
  intro ⟨i,hi⟩
  induction i with
  | zero => exact h0.trans (pathOrder_start (b*t) e hc hm).symm
  | succ i ih =>
    rw [hstep i hi, pathOrder_step t b ht hb e he hc i hi, ih (by omega)]

end FelixStamp

namespace FelixStamp

def topIdx {m : ℕ} (i : Fin (2*m)) : Fin (2*m) :=
  ⟨if i.val%2=0 then i.val+1 else i.val-1, by split <;> omega⟩

theorem topIdx_twice {m : ℕ} : Function.Involutive (@topIdx m) := by
  intro i
  apply Fin.ext
  dsimp [topIdx]
  split_ifs <;> omega

def botIdx {m : ℕ} (i : Fin (2*m)) : Fin (2*m) :=
  ⟨if i.val=0 ∨ i.val+1=2*m then i.val else if i.val%2=1 then i.val+1 else i.val-1,
   by split <;> first | split <;> omega | omega⟩

theorem botIdx_twice {m : ℕ} : Function.Involutive (@botIdx m) := by
  intro i
  apply Fin.ext
  have hi := i.isLt
  dsimp [botIdx]
  split_ifs <;> first | omega | rename_i h; rcases h with h | h <;> first | contradiction | omega

def topPartner {m : ℕ} (f : Equiv.Perm (Fin (2*m))) : Equiv.Perm (Fin (2*m)) :=
  f * Function.Involutive.toPerm topIdx topIdx_twice * f⁻¹

def botPartner {m : ℕ} (f : Equiv.Perm (Fin (2*m))) : Equiv.Perm (Fin (2*m)) :=
  f * Function.Involutive.toPerm botIdx botIdx_twice * f⁻¹

@[simp] theorem topPartner_apply {m : ℕ} (f : Equiv.Perm (Fin (2*m))) (i) :
    topPartner f (f i) = f (topIdx i) := by simp [topPartner, Equiv.Perm.mul_apply]

@[simp] theorem botPartner_apply {m : ℕ} (f : Equiv.Perm (Fin (2*m))) (i) :
    botPartner f (f i) = f (botIdx i) := by simp [botPartner, Equiv.Perm.mul_apply]

theorem topPartner_twice {m : ℕ} (f : Equiv.Perm (Fin (2*m))) : Function.Involutive (topPartner f) := by
  intro x
  obtain ⟨i,rfl⟩ := f.surjective x
  simp [topIdx_twice i]

theorem botPartner_twice {m : ℕ} (f : Equiv.Perm (Fin (2*m))) : Function.Involutive (botPartner f) := by
  intro x
  obtain ⟨i,rfl⟩ := f.surjective x
  simp [botIdx_twice i]

theorem topPartner_ne {m : ℕ} (f : Equiv.Perm (Fin (2*m))) (x : Fin (2*m)) : topPartner f x ≠ x := by
  obtain ⟨i,rfl⟩ := f.surjective x
  rw [topPartner_apply]
  intro h
  have he := congrArg Fin.val (f.injective h)
  dsimp [topIdx] at he
  split at he <;> omega

theorem botPartner_fixed {m : ℕ} (f : Equiv.Perm (Fin (2*m))) (i : Fin (2*m)) :
    botPartner f (f i) = f i ↔ i.val=0 ∨ i.val+1=2*m := by
  rw [botPartner_apply, EmbeddingLike.apply_eq_iff_eq, Fin.ext_iff]
  dsimp [botIdx]
  split_ifs <;> omega

theorem partners_step {m : ℕ} (f : Equiv.Perm (Fin (2*m))) (i : ℕ) (hi : i+1 < 2*m) :
    (if i%2=0 then topPartner f else botPartner f) (f ⟨i,by omega⟩) = f ⟨i+1,hi⟩ := by
  split
  · rename_i h
    rw [topPartner_apply]
    exact congrArg f (Fin.ext (by simp [topIdx,h]))
  · rename_i h
    rw [botPartner_apply]
    exact congrArg f (Fin.ext (by
      simp only [botIdx]
      split_ifs <;> omega))

theorem partners_connected {m : ℕ} (f : Equiv.Perm (Fin (2*m))) (x y) :
    Relation.ReflTransGen (fun a z => topPartner f a=z ∨ botPartner f a=z) x y := by
  let R := fun a z => topPartner f a=z ∨ botPartner f a=z
  have rev {u v} (h : R u v) : R v u := by
    rcases h with rfl | rfl
    · exact Or.inl (topPartner_twice f _)
    · exact Or.inr (botPartner_twice f _)
  have hstep (i : ℕ) (hi : i+1 < 2*m) : R (f ⟨i,by omega⟩) (f ⟨i+1,hi⟩) := by
    have h := partners_step f i hi
    split at h
    · exact Or.inl h
    · exact Or.inr h
  have to_right (a c : ℕ) (ha : a < 2*m) (hc : c < 2*m) (hle : a ≤ c) :
      Relation.ReflTransGen R (f ⟨a,ha⟩) (f ⟨c,hc⟩) := by
    induction c, hle using Nat.le_induction with
    | base => exact .refl
    | succ j _ ih => exact (ih (by omega)).tail (hstep j hc)
  have reverses {a b} (hab : Relation.ReflTransGen R a b) : Relation.ReflTransGen R b a := by
    induction hab with
    | refl => exact .refl
    | tail _ h ih => exact .head (rev h) ih
  obtain ⟨i,rfl⟩ := f.surjective x
  obtain ⟨j,rfl⟩ := f.surjective y
  rcases le_total i.val j.val with h | h
  · exact to_right _ _ i.isLt j.isLt h
  · exact reverses (to_right _ _ j.isLt i.isLt h)

end FelixStamp

namespace FelixStamp

theorem top_of_path {m : ℕ} (t b : Equiv.Perm (Fin (2*m))) (ht : Function.Involutive t)
    (f : Equiv.Perm (Fin (2*m)))
    (hs : ∀ i (hi : i+1 < 2*m), f ⟨i+1,hi⟩ = (if i%2=0 then t else b) (f ⟨i,by omega⟩)) :
    topPartner f = t := by
  apply Equiv.ext
  intro x
  obtain ⟨i,rfl⟩ := f.surjective x
  rw [topPartner_apply]
  by_cases h : i.val%2=0
  · have hi : i.val+1 < 2*m := by omega
    simpa [topIdx,h] using hs i.val hi
  · have step := hs (i.val-1) (by omega)
    have hp : (i.val-1)%2=0 := by omega
    have i2 : i.val-1+1=i.val := by omega
    simp only [hp, if_true] at step
    have ht' := congrArg t step
    rw [ht _] at ht'
    have ii : (⟨i.val-1+1,by omega⟩ : Fin (2*m)) = i := Fin.ext i2
    simpa only [topIdx,h,if_false,ii] using ht'.symm

theorem bot_of_path {m : ℕ} (t b : Equiv.Perm (Fin (2*m))) (hb : Function.Involutive b)
    (f : Equiv.Perm (Fin (2*m)))
    (hends : ∀ i : Fin (2*m), i.val=0 ∨ i.val+1=2*m → b (f i) = f i)
    (hs : ∀ i (hi : i+1 < 2*m), f ⟨i+1,hi⟩ = (if i%2=0 then t else b) (f ⟨i,by omega⟩)) :
    botPartner f = b := by
  apply Equiv.ext
  intro x
  obtain ⟨i,rfl⟩ := f.surjective x
  rw [botPartner_apply]
  by_cases h : i.val=0 ∨ i.val+1=2*m
  · simpa [botIdx,h] using (hends i h).symm
  by_cases hp : i.val%2=1
  · have h2 : i.val%2≠0 := by omega
    simpa [h2,botIdx,h,hp] using hs i.val (by omega)
  · have step := hs (i.val-1) (by omega)
    have he : (i.val-1)%2≠0 := by omega
    have i2 : i.val-1+1=i.val := by omega
    simp only [he, if_false] at step
    have ht' := congrArg b step
    rw [hb _] at ht'
    have ii : (⟨i.val-1+1,by omega⟩ : Fin (2*m)) = i := Fin.ext i2
    simpa only [botIdx,h,hp,if_false,ii] using ht'.symm

theorem final_fixed {m : ℕ} (t b : Equiv.Perm (Fin (2*m))) (ht : Function.Involutive t)
    (hb : Function.Involutive b) (e : Fin (2*m)) (he : b e=e)
    (hc : ∀ y, (b*t).SameCycle e y) (i : Fin (2*m)) (hi : i.val+1=2*m) :
    b (pathOrder (b*t) e hc i) = pathOrder (b*t) e hc i := by
  rw [pathOrder_apply, (reflection_orbit t b ht hb e he _).1]
  have hg : (b*t).IsCycleOn (Finset.univ : Finset (Fin (2*m))) := by
    rw [Finset.coe_univ]
    exact ⟨Set.bijOn_univ.mpr (b*t).bijective, fun x _ y _ => (hc x).symm.trans (hc y)⟩
  rw [hg.zpow_apply_eq_zpow_apply (Finset.mem_univ e)]
  simp only [Finset.card_univ, Fintype.card_fin, pathExponent, show i.val%2≠0 by omega, if_false]
  rw [Int.modEq_iff_dvd]
  refine ⟨-1, ?_⟩
  push_cast
  omega

end FelixStamp

namespace FelixStamp
open OMA.S_oeis_a378944

def first {m : ℕ} (hm : 0 < m) : Fin (2*m) := ⟨0, by omega⟩
def last {m : ℕ} (hm : 0 < m) : Fin (2*m) := ⟨2*m-1, by omega⟩

def MeanderOK {m : ℕ} (t b : Equiv.Perm (Fin (2*m))) : Prop :=
  NoncrossingInvolution t ∧ NoncrossingInvolution b ∧
  (∀ i, t i ≠ i) ∧ Set.ncard {i | b i = i} = 2 ∧
  (∀ i j, b i=i → ¬ Between i.val j.val (b j).val) ∧
  ∀ i j, Relation.ReflTransGen (fun a z => t a=z ∨ b a=z) i j

def PathOK {m : ℕ} (hm : 0 < m) (f : Equiv.Perm (Fin (2*m))) : Prop :=
  NoncrossingInvolution (topPartner f) ∧ NoncrossingInvolution (botPartner f) ∧
  (∀ i j, botPartner f i=i → ¬ Between i.val j.val (botPartner f j).val) ∧
  f (first hm) < f (last hm)

theorem fixed_pair {m : ℕ} (hm : 0 < m) (f : Equiv.Perm (Fin (2*m))) :
    {i | botPartner f i=i} = {f (first hm), f (last hm)} := by
  ext x
  obtain ⟨i,rfl⟩ := f.surjective x
  change botPartner f (f i) = f i ↔ f i = f (first hm) ∨ f i = f (last hm)
  rw [botPartner_fixed]
  simp only [EmbeddingLike.apply_eq_iff_eq, Fin.ext_iff, first, last]
  omega

theorem meander_of_path {m : ℕ} {hm : 0 < m} {f : Equiv.Perm (Fin (2*m))} (h : PathOK hm f) :
    MeanderOK (topPartner f) (botPartner f) := by
  refine ⟨h.1,h.2.1,topPartner_ne f,?_,h.2.2.1,partners_connected f⟩
  rw [fixed_pair hm f]
  exact Set.ncard_pair (ne_of_lt h.2.2.2)

theorem exists_path {m : ℕ} (hm : 0 < m) {t b : Equiv.Perm (Fin (2*m))} (h : MeanderOK t b) :
    ∃ f, PathOK hm f ∧ topPartner f=t ∧ botPartner f=b := by
  classical
  obtain ⟨x,y,hxy,hset⟩ := Set.ncard_eq_two.mp h.2.2.2.1
  have sorted : ∃ e z : Fin (2*m), e < z ∧ {i | b i=i} = {e,z} := by
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact ⟨x,y,hlt,hset⟩
    · exact ⟨y,x,hgt, hset.trans (Set.pair_comm ..)⟩
  obtain ⟨e,z,hez,hes⟩ := sorted
  have fixed (i : Fin (2*m)) : b i = i ↔ i=e ∨ i=z := by
    change i ∈ {i | b i=i} ↔ _
    simp [hes]
  have he := (fixed e).2 (Or.inl rfl)
  have hc := connected_two_step t b h.1.1 h.2.1.1 e he (h.2.2.2.2.2 e)
  let f := pathOrder (b*t) e hc
  have hs := pathOrder_step t b h.1.1 h.2.1.1 e he hc
  have hf : f (first hm)=e := pathOrder_start _ _ _ hm
  have hl : b (f (last hm)) = f (last hm) :=
    final_fixed t b h.1.1 h.2.1.1 e he hc (last hm) (by dsimp [last]; omega)
  have hne : f (last hm) ≠ f (first hm) := by
    exact fun hh => (show (last hm).val ≠ (first hm).val by dsimp [last,first]; omega)
      (congrArg Fin.val (f.injective hh))
  have hz : f (last hm)=z := ((fixed _).1 hl).resolve_left (by rwa [← hf])
  have htop : topPartner f=t := top_of_path t b h.1.1 f hs
  have hbot : botPartner f=b := by
    apply bot_of_path t b h.2.1.1 f _ hs
    intro i hi
    rcases hi with h0 | hL
    · obtain rfl : i = first hm := Fin.ext h0
      simpa [hf] using he
    · obtain rfl : i = last hm := Fin.ext (by dsimp [last]; omega)
      exact hl
  refine ⟨f,?_,htop,hbot⟩
  exact ⟨htop ▸ h.1,hbot ▸ h.2.1,hbot ▸ h.2.2.2.2.1, by simpa [hf,hz] using hez⟩

theorem path_injective {m : ℕ} {hm : 0 < m} {f g : Equiv.Perm (Fin (2*m))}
    (hf : PathOK hm f) (hg : PathOK hm g) (ht : topPartner f=topPartner g)
    (hb : botPartner f=botPartner g) : f=g := by
  let e := f (first hm)
  have hfixed : botPartner f e=e := (botPartner_fixed f (first hm)).2 (Or.inl rfl)
  have gfixed : botPartner g (g (first hm)) = g (first hm) :=
    (botPartner_fixed g (first hm)).2 (Or.inl rfl)
  have lower (p : Equiv.Perm (Fin (2*m))) (hp : PathOK hm p) (v : Fin (2*m))
      (hv : botPartner p v=v) : p (first hm) ≤ v := by
    change v ∈ {i | botPartner p i=i} at hv
    rw [fixed_pair hm p] at hv
    rcases hv with h | h
    · exact le_of_eq h.symm
    · rw [Set.mem_singleton_iff] at h
      exact h ▸ hp.2.2.2.le
  have ge : g (first hm)=e := le_antisymm
    (lower g hg e (hb ▸ hfixed)) (lower f hf _ (hb.symm ▸ gfixed))
  let hc := connected_two_step _ _ (topPartner_twice f) (botPartner_twice f) e hfixed
    (partners_connected f e)
  have ff := pathOrder_unique _ _ (topPartner_twice f) (botPartner_twice f) e hfixed hc f hm
    rfl (fun i hi => (partners_step f i hi).symm)
  have gg := pathOrder_unique _ _ (topPartner_twice f) (botPartner_twice f) e hfixed hc g hm
    ge (fun i hi => by simpa only [ht,hb] using (partners_step g i hi).symm)
  exact ff.trans gg.symm

noncomputable def meanderEquiv {m : ℕ} (hm : 0 < m) :
    {f // PathOK hm f} ≃ {p : Equiv.Perm (Fin (2*m)) × Equiv.Perm (Fin (2*m)) // MeanderOK p.1 p.2} :=
  Equiv.ofBijective (fun f => ⟨(topPartner f.val,botPartner f.val), meander_of_path f.property⟩) (by
    constructor
    · intro f g h
      exact Subtype.ext (path_injective f.property g.property
        (congrArg (fun p => p.val.1) h) (congrArg (fun p => p.val.2) h))
    · rintro ⟨⟨t,b⟩,hp⟩
      obtain ⟨f,hf,ht,hb⟩ := exists_path hm hp
      exact ⟨⟨f,hf⟩,Subtype.ext (Prod.ext ht hb)⟩)

end FelixStamp

namespace FelixStamp

/-- Distance from the cut starts at zero on each wing. The leftmost global site is reserved. -/
def wingPos (left : Bool) (cut r : ℕ) : ℕ :=
  if left then cut-1-r else cut+1+r

def cutAt (left : Bool) (s b : ℕ) : ℕ := if left then 1+s else 1+b

theorem wingPos_inj (left : Bool) (cut i j : ℕ) (hi : left=true → i<cut) (hj : left=true → j<cut) :
    wingPos left cut i = wingPos left cut j ↔ i=j := by
  cases left <;> simp_all [wingPos]; omega

theorem wing_opposite (left : Bool) (cut r t : ℕ) :
    wingPos left cut r ≠ wingPos (!left) cut t := by
  cases left <;> simp [wingPos] <;> omega

def position {s b : ℕ} (left : Bool) (f : Equiv.Perm (Fin s)) (g : Equiv.Perm (Fin (b+1)))
    (i : Fin (2+s+b)) : ℕ :=
  if h0 : i.val=0 then 0 else if h1 : i.val=1 then cutAt left s b else
  if h : i.val < 2+s then
    wingPos left (cutAt left s b) (f ⟨i.val-2,by omega⟩).val
  else
    wingPos (!left) (cutAt left s b) ((g ⟨i.val-(1+s),by omega⟩).val-1)

theorem position_low {s b : ℕ} (l : Bool) (f : Equiv.Perm (Fin s)) (g : Equiv.Perm (Fin (b+1)))
    (i : Fin (2+s+b)) (hi : 2 ≤ i.val) (hj : i.val < 2+s) :
    position l f g i = wingPos l (cutAt l s b) (f ⟨i.val-2,by omega⟩).val := by
  simp only [position, dif_neg (show i.val ≠ 0 by omega), dif_neg (show i.val ≠ 1 by omega), dif_pos hj]

theorem position_high {s b : ℕ} (l : Bool) (f : Equiv.Perm (Fin s)) (g : Equiv.Perm (Fin (b+1)))
    (i : Fin (2+s+b)) (hi : 2+s ≤ i.val) :
    position l f g i = wingPos (!l) (cutAt l s b) ((g ⟨i.val-(1+s),by omega⟩).val-1) := by
  simp only [position, dif_neg (show i.val ≠ 0 by omega), dif_neg (show i.val ≠ 1 by omega), dif_neg (show ¬ i.val < 2+s by omega)]

theorem high_positive {b : ℕ} (g : Equiv.Perm (Fin (b+1))) (hg : g 0 = 0)
    (j : Fin (b+1)) (hj : 0 < j.val) : 0 < (g j).val := by
  by_contra! h
  have he : g j = 0 := Fin.ext (by simpa using h)
  have : j = 0 := g.injective (he.trans hg.symm)
  omega

theorem position_lt {s b : ℕ} (l : Bool) (f : Equiv.Perm (Fin s)) (g : Equiv.Perm (Fin (b+1)))
    (hg : g 0 = 0) (i : Fin (2+s+b)) : position l f g i < 2+s+b := by
  by_cases h0 : i.val=0
  · simp [position,h0]
  by_cases h1 : i.val=1
  · cases l <;> simp [position,h1,cutAt] <;> omega
  by_cases hs : i.val < 2+s
  · rw [position_low l f g i (by omega) hs]
    generalize f ⟨i.val-2,by omega⟩ = j
    have hj := j.isLt
    cases l <;> simp [wingPos,cutAt] <;> omega
  · rw [position_high l f g i (by omega)]
    let z : Fin (b+1) := ⟨i.val-(1+s),by omega⟩
    have h := high_positive g hg z (by dsimp [z]; omega)
    change wingPos (!l) (cutAt l s b) ((g z).val-1) < _
    generalize g z = j at *
    have hj := j.isLt
    cases l <;> simp [wingPos,cutAt] <;> omega

theorem position_class {s b : ℕ} (l : Bool) (f : Equiv.Perm (Fin s)) (g : Equiv.Perm (Fin (b+1)))
    (hg : g 0=0) (i : Fin (2+s+b)) :
    (position l f g i = 0 ↔ i.val=0) ∧ (position l f g i=cutAt l s b ↔ i.val=1) ∧
    (2 ≤ i.val → (position l f g i < cutAt l s b ↔ (i.val < 2+s ↔ l=true))) := by
  by_cases h0 : i.val=0
  · cases l <;> simp [position,h0,cutAt] <;> omega
  by_cases h1 : i.val=1
  · cases l <;> simp [position,h1,cutAt]
  by_cases h : i.val < 2+s
  · rw [position_low l f g i (by omega) h]
    generalize f ⟨i.val-2,by omega⟩ = j
    have hj := j.isLt
    cases l <;> simp [wingPos,cutAt,h,h0,h1] <;> omega
  · rw [position_high l f g i (by omega)]
    let z : Fin (b+1) := ⟨i.val-(1+s),by omega⟩
    have hz := high_positive g hg z (by dsimp [z]; omega)
    change (wingPos (!l) (cutAt l s b) ((g z).val-1) = _ ↔ _) ∧ _
    generalize g z = j at *
    have hj := j.isLt
    cases l <;> simp [wingPos,cutAt,h0,h1,h] <;> omega

theorem position_injective {s b : ℕ} (l : Bool) (f : Equiv.Perm (Fin s)) (g : Equiv.Perm (Fin (b+1)))
    (hg : g 0=0) : Function.Injective (position l f g) := by
  intro i j he
  obtain ⟨h₀,h₁,hi⟩ := position_class l f g hg i
  obtain ⟨k₀,k₁,hj⟩ := position_class l f g hg j
  rw [← he] at k₀ k₁ hj
  apply Fin.ext
  by_cases i0 : i.val=0
  · exact i0.trans (k₀.mp (h₀.mpr i0)).symm
  by_cases i1 : i.val=1
  · exact i1.trans (k₁.mp (h₁.mpr i1)).symm
  have j0 : j.val≠0 := fun hh => i0 (h₀.mp (k₀.mpr hh))
  have j1 : j.val≠1 := fun hh => i1 (h₁.mp (k₁.mpr hh))
  have hs : i.val < 2+s ↔ j.val < 2+s := by
    have h := (hi (by omega)).symm.trans (hj (by omega))
    cases l <;> simp at h <;> omega
  by_cases h : i.val < 2+s
  · have hh := hs.mp h
    rw [position_low l f g i (by omega) h, position_low l f g j (by omega) hh] at he
    set x : Fin s := ⟨i.val-2,by omega⟩
    set y : Fin s := ⟨j.val-2,by omega⟩
    have hxy : (f x).val = (f y).val := (wingPos_inj _ _ _ _
      (by intro h; subst l; simp [cutAt]; omega) (by intro h; subst l; simp [cutAt]; omega)).mp he
    have hn := congrArg Fin.val (f.injective (Fin.ext hxy))
    dsimp [x,y] at hn
    omega
  · have hh : ¬ j.val < 2+s := fun h' => h (hs.mpr h')
    rw [position_high l f g i (by omega), position_high l f g j (by omega)] at he
    let x : Fin (b+1) := ⟨i.val-(1+s),by omega⟩
    let y : Fin (b+1) := ⟨j.val-(1+s),by omega⟩
    have hx := high_positive g hg x (by dsimp [x]; omega)
    have hy := high_positive g hg y (by dsimp [y]; omega)
    have hxy : (g x).val-1 = (g y).val-1 := (wingPos_inj _ _ _ _
      (by cases l <;> simp [cutAt]; omega) (by cases l <;> simp [cutAt]; omega)).mp he
    have hn := congrArg Fin.val (g.injective (Fin.ext (show (g x).val = (g y).val by omega)))
    dsimp [x,y] at hn
    omega

noncomputable def foldedPerm {s b : ℕ} (l : Bool) (f : Equiv.Perm (Fin s)) (g : Equiv.Perm (Fin (b+1)))
    (hg : g 0 = 0) : Equiv.Perm (Fin (2+s+b)) := by
  refine Equiv.ofBijective (fun i => ⟨position l f g i, position_lt l f g hg i⟩) ?_
  exact Finite.injective_iff_bijective.mp (fun _ _ h => position_injective l f g hg (congrArg Fin.val h))

def wingRank (left : Bool) (cut v : ℕ) : ℕ :=
  if left then cut-1-v else v-1-cut

theorem wingPos_rank (l : Bool) {cut v : ℕ} (hs : v < cut ↔ l=true) (hne : v ≠ cut) :
    wingPos l cut (wingRank l cut v) = v := by
  cases l <;> simp_all [wingPos,wingRank] <;> omega

theorem wingRank_pos (l : Bool) {cut r : ℕ} (hs : l=true → r < cut) :
    wingRank l cut (wingPos l cut r) = r := by
  cases l <;> simp_all [wingPos,wingRank] <;> omega

theorem wingRank_lt (l : Bool) {a b v : ℕ} (hv : v < 2+a+b) (h0 : 0 < v)
    (hc : v ≠ cutAt l a b) (hs : v < cutAt l a b ↔ l=true) :
    wingRank l (cutAt l a b) v < a := by
  cases l <;> simp_all [wingRank,cutAt] <;> omega

theorem cutAt_flip (l : Bool) (a b : ℕ) : cutAt (!l) b a = cutAt l a b := by
  cases l <;> rfl

end FelixStamp

namespace FelixStamp
open Finset

theorem cut_value {s b : ℕ} (hB : 0 < b) (l : Bool) (p : Equiv.Perm (Fin (2+s+b)))
    (h : ∀ i : Fin (2+s+b), p i < p 1 ↔ i.val = 0 ∨
      (2 ≤ i.val ∧ (i.val < 2+s ↔ l=true))) :
    (p 1).val = cutAt l s b := by
  classical
  let j : Fin (2+s+b) := ⟨2+s,by omega⟩
  cases l
  · have he : Iio (p 1) = (insert 0 (Ici j)).map p.toEmbedding := by
      ext x
      obtain ⟨i,rfl⟩ := p.surjective x
      simp only [mem_Iio, mem_map, Equiv.toEmbedding_apply, EmbeddingLike.apply_eq_iff_eq,
        exists_eq_right, mem_insert, mem_Ici, h, Bool.false_eq_true, iff_false]
      change _ ↔ i = 0 ∨ 2+s ≤ i.val
      have hi : i=0 ↔ i.val=0 := Fin.ext_iff
      omega
    apply_fun Finset.card at he
    rw [card_map, card_insert_of_notMem, Fin.card_Iio, Fin.card_Ici] at he
    · simp [j,cutAt] at he ⊢; omega
    · simp [j]
  · have he : Iio (p 1) = ((Iio j).erase 1).map p.toEmbedding := by
      ext x
      obtain ⟨i,rfl⟩ := p.surjective x
      simp only [mem_Iio, mem_map, Equiv.toEmbedding_apply, EmbeddingLike.apply_eq_iff_eq,
        exists_eq_right, mem_erase, h, iff_true]
      change _ ↔ i ≠ 1 ∧ i.val < 2+s
      have h₁ : i=1 ↔ i.val=1 := by
        rw [Fin.ext_iff]
        simp [Nat.mod_eq_of_lt (show 1 < 2+s+b by omega)]
      omega
    apply_fun Finset.card at he
    rw [card_map, card_erase_of_mem, Fin.card_Iio, Fin.card_Iio] at he
    · simp [j,cutAt] at he ⊢; omega
    · simp [j, Fin.lt_def, Nat.mod_eq_of_lt (show 1 < 2+s+b by omega)]; omega

/-- Restrict a globally ranked permutation to one whole side and renumber outwards from its cut. -/
noncomputable def wingPerm {a b : ℕ} (l : Bool) (u : Fin a → Fin (2+a+b)) (hu : Function.Injective u)
    (hn : ∀ i, 0 < (u i).val ∧ (u i).val ≠ cutAt l a b ∧ ((u i).val < cutAt l a b ↔ l=true)) :
    Equiv.Perm (Fin a) := by
  let w : Fin a → Fin a := fun i => ⟨wingRank l (cutAt l a b) (u i).val,
    wingRank_lt l (u i).isLt (hn i).1 (hn i).2.1 (hn i).2.2⟩
  refine Equiv.ofBijective w (Finite.injective_iff_bijective.mp ?_)
  intro i j hij
  apply hu
  apply Fin.ext
  have eq := congrArg (fun k : Fin a => wingPos l (cutAt l a b) k.val) hij
  change wingPos l _ (wingRank l _ _) = wingPos l _ (wingRank l _ _) at eq
  simpa only [wingPos_rank l (hn i).2.2 (hn i).2.1, wingPos_rank l (hn j).2.2 (hn j).2.1] using eq

theorem wingPerm_spec {a b : ℕ} (l : Bool) (u : Fin a → Fin (2+a+b)) (hu : Function.Injective u)
    (hn : ∀ i, 0 < (u i).val ∧ (u i).val ≠ cutAt l a b ∧ ((u i).val < cutAt l a b ↔ l=true)) (i) :
    wingPos l (cutAt l a b) ((wingPerm l u hu hn) i).val = (u i).val :=
  wingPos_rank l (hn i).2.2 (hn i).2.1

def addRoot {b : ℕ} (p : Equiv.Perm (Fin b)) : Equiv.Perm (Fin (b+1)) :=
  (finSuccEquiv b).trans ((p.optionCongr).trans (finSuccEquiv b).symm)

@[simp] theorem addRoot_zero {b : ℕ} (p : Equiv.Perm (Fin b)) : addRoot p 0 = 0 := by simp [addRoot]
@[simp] theorem addRoot_succ {b : ℕ} (p : Equiv.Perm (Fin b)) (i) : addRoot p i.succ = (p i).succ := by simp [addRoot]

end FelixStamp

namespace FelixStamp

def smallIdx {s b : ℕ} (i : Fin s) : Fin (2+s+b) := ⟨i.val+2,by omega⟩
def bigIdx {s b : ℕ} (i : Fin b) : Fin (2+s+b) := ⟨i.val+(2+s),by omega⟩

def CutSide {s b : ℕ} (l : Bool) (p : Equiv.Perm (Fin (2+s+b))) : Prop :=
  p 0=0 ∧ ∀ i : Fin (2+s+b), p i < p 1 ↔ i.val = 0 ∨ (2 ≤ i.val ∧ (i.val < 2+s ↔ l=true))

private theorem small_good {s b : ℕ} (hb : 0 < b) {l : Bool} {p : Equiv.Perm (Fin (2+s+b))} (h : CutSide l p)
    (i : Fin s) : 0 < (p (smallIdx i)).val ∧ (p (smallIdx i)).val ≠ cutAt l s b ∧
    ((p (smallIdx i)).val < cutAt l s b ↔ l=true) := by
  rw [← cut_value hb l p h.2]
  change 0 < (p (smallIdx i)).val ∧ (p (smallIdx i)).val ≠ (p 1).val ∧
    (p (smallIdx i) < p 1 ↔ l=true)
  have i0 : smallIdx (b:=b) i ≠ 0 := by
    intro he
    have := congrArg Fin.val he
    simp [smallIdx] at this
  have i1 : smallIdx (b:=b) i ≠ 1 := by
    intro he
    have := congrArg Fin.val he
    simp [smallIdx, Nat.mod_eq_of_lt (show 1 < 2+s+b by omega)] at this
  have hz : p (smallIdx i) ≠ 0 := fun he => i0 (p.injective (he.trans h.1.symm))
  have hp : (p (smallIdx i)).val ≠ (p 1).val := fun he => i1 (p.injective (Fin.ext he))
  have hn : (p (smallIdx i)).val ≠ 0 := fun e => hz (Fin.ext (by simpa using e))
  refine ⟨by omega,hp, (h.2 _).trans ?_⟩
  change ((i.val + 2 = 0) ∨ ((2 ≤ i.val + 2) ∧ ((i.val + 2 < 2 + s) ↔ (l = true)))) ↔ (l = true)
  simp [show i.val+2<2+s by omega]

private theorem big_good {s b : ℕ} (hb : 0 < b) {l : Bool} {p : Equiv.Perm (Fin (2+s+b))} (h : CutSide l p)
    (i : Fin b) : 0 < (p (bigIdx i)).val ∧ (p (bigIdx i)).val ≠ cutAt (!l) b s ∧
    ((p (bigIdx i)).val < cutAt (!l) b s ↔ (!l)=true) := by
  rw [cutAt_flip, ← cut_value hb l p h.2]
  change 0 < (p (bigIdx i)).val ∧ (p (bigIdx i)).val ≠ (p 1).val ∧
    (p (bigIdx i) < p 1 ↔ (!l)=true)
  have i0 : bigIdx (s:=s) i ≠ 0 := by
    intro he
    have := congrArg Fin.val he
    simp [bigIdx] at this
  have i1 : bigIdx (s:=s) i ≠ 1 := by
    intro he
    have := congrArg Fin.val he
    simp [bigIdx, Nat.mod_eq_of_lt (show 1 < 2+s+b by omega)] at this
    omega
  have hz : p (bigIdx i) ≠ 0 := fun he => i0 (p.injective (he.trans h.1.symm))
  have hp : (p (bigIdx i)).val ≠ (p 1).val := fun he => i1 (p.injective (Fin.ext he))
  have hn : (p (bigIdx i)).val ≠ 0 := fun e => hz (Fin.ext (by simpa using e))
  refine ⟨by omega,hp, (h.2 _).trans ?_⟩
  dsimp [bigIdx]
  cases l <;> simp; omega

noncomputable def recoverSmall {s b : ℕ} (hb : 0 < b) {l : Bool} {p : Equiv.Perm (Fin (2+s+b))} (h : CutSide l p) :
    Equiv.Perm (Fin s) := wingPerm l (fun i => p (smallIdx i)) (by
      intro i j he
      have := congrArg Fin.val (p.injective he)
      apply Fin.ext
      dsimp [smallIdx] at this
      omega) (small_good hb h)

noncomputable def recoverBig {s b : ℕ} (hb : 0 < b) {l : Bool} {p : Equiv.Perm (Fin (2+s+b))} (h : CutSide l p) :
    Equiv.Perm (Fin (b+1)) := addRoot (wingPerm (!l)
      (fun i => Fin.cast (show 2+s+b=2+b+s by omega) (p (bigIdx i))) (by
      intro i j he
      have h' := congrArg Fin.val he
      have hh := congrArg Fin.val (p.injective (Fin.ext h'))
      apply Fin.ext
      dsimp [bigIdx] at hh
      omega) (big_good hb h))

end FelixStamp

namespace FelixStamp
open OMA.S_oeis_a378944

theorem wing_between (l : Bool) (c x a b : ℕ) (h : l = true → x < c ∧ a < c ∧ b < c) :
    Between (wingPos l c x) (wingPos l c a) (wingPos l c b) ↔ Between x a b := by
  cases l <;> simp_all [Between,wingPos] <;> omega

theorem wing_crosses (l : Bool) (c a b u v : ℕ)
    (h : l = true → a < c ∧ b < c ∧ u < c ∧ v < c) :
    Crosses (wingPos l c a) (wingPos l c b) (wingPos l c u) (wingPos l c v) ↔ Crosses a b u v := by
  unfold Crosses
  rw [wing_between _ _ _ _ _ (by tauto),wing_between _ _ _ _ _ (by tauto)]
  simp only [ne_eq, wingPos_inj l c v a (by tauto) (by tauto), wingPos_inj l c v b (by tauto) (by tauto),
    wingPos_inj l c u a (by tauto) (by tauto), wingPos_inj l c u b (by tauto) (by tauto)]

theorem cut_not_between (l : Bool) (c a b : ℕ) :
    ¬ Between c (wingPos l c a) (wingPos l c b) := by
  cases l <;> simp [Between,wingPos] <;> omega

theorem cut_between_sides (l : Bool) (c a b : ℕ) (hc : 0<c) : Between c (wingPos l c a) (wingPos (!l) c b) := by
  cases l <;> simp [Between,wingPos] <;> omega

theorem opposite_edges (l : Bool) (c a b u v : ℕ) :
    ¬ Crosses (wingPos l c a) (wingPos l c b) (wingPos (!l) c u) (wingPos (!l) c v) := by
  cases l <;> simp [Crosses,Between,wingPos] <;> omega

theorem disjoint_if_exposed (l : Bool) {c a b x y : ℕ} (hc : 0<c)
    (h : l = true → a < c ∧ b < c ∧ x < c) (hx : ¬ Between x a b) :
    ¬ Crosses (wingPos l c a) (wingPos l c b) (wingPos l c x) (wingPos (!l) c y) := by
  have h1 := wing_between l c x a b (by tauto)
  cases l <;> simp_all [Crosses,Between,wingPos] <;> omega

end FelixStamp

namespace FelixStamp
open OMA.S_oeis_a378944

@[simp] theorem folded_zero {s b} (l) (f : Equiv.Perm (Fin s)) (g : Equiv.Perm (Fin (b+1))) (hg) :
    foldedPerm l f g hg 0=0 := Fin.ext (by simp [foldedPerm,position])

@[simp] theorem folded_one {s b} (l) (f : Equiv.Perm (Fin s)) (g : Equiv.Perm (Fin (b+1))) (hg) :
    (foldedPerm l f g hg 1).val=cutAt l s b := by
  change position l f g 1=_
  simp [position,Nat.mod_eq_of_lt (show 1 < 2+s+b by omega)]

@[simp] theorem folded_small {s b} (l) (f : Equiv.Perm (Fin s)) (g : Equiv.Perm (Fin (b+1))) (hg) (i : Fin s) :
    (foldedPerm l f g hg (smallIdx i)).val=wingPos l (cutAt l s b) (f i).val := by
  change position l f g (smallIdx i)=_
  rw [position_low l f g _ (by simp [smallIdx]) (by dsimp [smallIdx]; omega)]
  simp [smallIdx]

@[simp] theorem folded_big {s b} (l) (f : Equiv.Perm (Fin s)) (g : Equiv.Perm (Fin (b+1))) (hg) (i : Fin b) :
    (foldedPerm l f g hg (bigIdx i)).val=wingPos (!l) (cutAt l s b) ((g i.succ).val-1) := by
  change position l f g (bigIdx i)=_
  rw [position_high l f g _ (by simp [bigIdx])]
  congr 3
  apply congrArg g
  apply Fin.ext
  dsimp [bigIdx]
  omega

theorem folded_cut_side {s b} (l) (f : Equiv.Perm (Fin s)) (g : Equiv.Perm (Fin (b+1))) (hg) :
    CutSide l (foldedPerm l f g hg) := by
  refine ⟨folded_zero ..,fun i => ?_⟩
  change position l f g i < (foldedPerm l f g hg 1).val ↔ _
  rw [folded_one]
  obtain ⟨hz,ho,hh⟩ := position_class l f g hg i
  have hc : 0 < cutAt l s b := by cases l <;> simp [cutAt]
  by_cases h0 : i.val=0
  · simp [h0,hz.2 h0,hc]
  by_cases h1 : i.val=1
  · simp [h1,ho.2 h1]
  simp [h0,show 2 ≤ i.val by omega,hh (by omega)]

theorem recover_glues {s b : ℕ} (hb : 0 < b) {l : Bool} {p : Equiv.Perm (Fin (2+s+b))}
    (h : CutSide l p) :
    foldedPerm l (recoverSmall hb h) (recoverBig hb h) (by simp [recoverBig]) = p := by
  apply Equiv.ext
  intro i
  by_cases h0 : i.val=0
  · obtain rfl : i=0 := Fin.ext h0
    exact (folded_zero ..).trans h.1.symm
  by_cases h1 : i.val=1
  · obtain rfl : i=1 := Fin.ext (by simpa [Nat.mod_eq_of_lt (show 1 < 2+s+b by omega)] using h1)
    exact Fin.ext ((folded_one ..).trans (cut_value hb l p h.2).symm)
  by_cases hs : i.val < 2+s
  · let j : Fin s := ⟨i.val-2,by omega⟩
    have hsj : smallIdx j = i := Fin.ext (by dsimp [smallIdx,j]; omega)
    rw [←hsj]
    apply Fin.ext
    rw [folded_small]
    apply wingPerm_spec
  · let j : Fin b := ⟨i.val-(2+s),by omega⟩
    have hi : bigIdx j = i := Fin.ext (by dsimp [bigIdx,j]; omega)
    rw [←hi]
    apply Fin.ext
    rw [folded_big, recoverBig, addRoot_succ]
    simp only [Fin.val_succ, Nat.add_sub_cancel]
    rw [←cutAt_flip l s b]
    exact wingPerm_spec ..

theorem cut_side_unique {s b : ℕ} (hs : 0 < s) {l r : Bool} {p : Equiv.Perm (Fin (2+s+b))}
    (hl : CutSide l p) (hr : CutSide r p) : l=r := by
  let i : Fin (2+s+b) := ⟨2,by omega⟩
  have he := (hl.2 i).symm.trans (hr.2 i)
  simp only [i,show 2 < 2+s by omega, Nat.reduceEqDiff, false_or, le_refl, true_and,
    true_iff] at he
  cases l <;> cases r <;> simp_all

theorem same_side_inj {s b : ℕ} {l : Bool} {f f' : Equiv.Perm (Fin s)}
    {g g' : Equiv.Perm (Fin (b+1))} {hg : g 0=0} {hg' : g' 0=0}
    (he : foldedPerm l f g hg=foldedPerm l f' g' hg') : f=f' ∧ g=g' := by
  constructor
  · apply Equiv.ext
    intro i
    have h := congrArg (fun p : Equiv.Perm (Fin (2+s+b)) => (p (smallIdx i)).val) he
    simp only [folded_small] at h
    exact Fin.ext ((wingPos_inj l _ _ _ (by intro hl; simp [cutAt,hl]; omega)
      (by intro hl; simp [cutAt,hl]; omega)).1 h)
  · apply Equiv.ext
    intro i
    induction i using Fin.cases with
    | zero => exact hg.trans hg'.symm
    | succ i =>
      have h := congrArg (fun p : Equiv.Perm (Fin (2+s+b)) => (p (bigIdx i)).val) he
      simp only [folded_big] at h
      have hp := high_positive g hg i.succ (by simp)
      have hp' := high_positive g' hg' i.succ (by simp)
      have bound (v : Fin (b+1)) : (!l)=true → v.val-1<cutAt l s b := by
        cases l <;> simp [cutAt]; omega
      have he' := (wingPos_inj (!l) _ _ _ (bound _) (bound _)).1 h
      exact Fin.ext (by omega)

end FelixStamp

namespace FelixStamp
open OMA.S_oeis_a378944

theorem cut_orientation {m b : ℕ} (hm : 0 < m) (hb : 0 < b) (p : Equiv.Perm (Fin (2+2*m+b)))
    (hf : RootedFolding (2+2*m+b) (rankList p)) (hc : OneCut (2+2*m+b) (m+1) (rankList p)) :
    ∃ l, CutSide l p := by
  let N := 2+2*m+b
  let P := rankList p
  let l := decide (P[2]! < P[1]!)
  have hleft : l = true ↔ P[2]! < P[1]! := by simp [l]
  have hroot : p 0 = 0 := Fin.ext (by
    have hh := hf.2.2.2.1
    rw [rankList_get p 0 (by omega)] at hh
    exact hh)
  have h1 : (P[1]!) = (p 1).val := by
    rw [rankList_get p 1 (by omega)]
    congr 2
    exact Fin.ext (by simp [Nat.mod_eq_of_lt (show 1<2+2*m+b by omega)])
  have hs : P[2]! < P[1]! ↔ P[2*(m+1)-1]! < P[1]! :=
    cut_run hf hc (by omega) (by omega) (by omega) (by omega)
  have hbri := bridge_between hc (by omega) (by omega)
  change Between (P[1]!) (P[2*(m+1)-1]!) (P[2*(m+1)]!) at hbri
  unfold Between at hbri
  have hop : P[2*(m+1)]! < P[1]! ↔ ¬ P[2]! < P[1]! := by omega
  refine ⟨l,hroot,fun i => ?_⟩
  by_cases hi0 : i.val=0
  · have hi : i=0 := Fin.ext hi0
    have hp : p 1 ≠ 0 := by
      intro hh
      have hi := p.injective (hh.trans hroot.symm)
      have hh := congrArg Fin.val hi
      simp [Nat.mod_eq_of_lt (show 1<2+2*m+b by omega)] at hh
    have hp0 : 0 < (p 1).val := by
      by_contra! hn
      apply hp
      exact Fin.ext (by simpa using hn)
    simpa [hi,hroot] using hp0
  by_cases hi1 : i.val=1
  · have hi : i=1 := Fin.ext (by simpa [Nat.mod_eq_of_lt (show 1<2+2*m+b by omega)] using hi1)
    simp [hi, Nat.mod_eq_of_lt (show 1<2+2*m+b by omega)]
  have h2 : 2 ≤ i.val := by omega
  have hh : (P[i.val]!) = (p i).val := rankList_get p i.val i.isLt
  change (p i).val < (p 1).val ↔ _
  rw [←hh,←h1]
  simp only [hi0,false_or,h2,true_and,hleft]
  by_cases his : i.val < 2+2*m
  · simpa only [his,true_iff] using
      (cut_run hf hc (lo:=2) (j:=i.val) (by omega) (by omega) i.isLt (Or.inl (by omega))).symm
  · have hrun := cut_run hf hc (lo:=2*(m+1)) (j:=i.val) (by omega) (by omega) i.isLt (Or.inr le_rfl)
    change P[2*(m+1)]! < P[1]! ↔ P[i.val]! < P[1]! at hrun
    simpa only [his,false_iff] using hrun.symm.trans hop

end FelixStamp

namespace FelixStamp
open OMA.S_oeis_a378944

def RootPerm (b : ℕ) := {g : Equiv.Perm (Fin (b+1)) // RootedFolding (b+1) (rankList g)}
def Covers (n k : ℕ) := {p : List ℕ // RootedFolding n p ∧ OneCut n k p}

theorem rootPerm_zero {b : ℕ} (g : RootPerm b) : g.val 0 = 0 := by
  have h := g.property.2.2.2.1
  rw [rankList_get g.val 0 (by omega)] at h
  exact Fin.ext h

noncomputable def rootEquiv (b : ℕ) : RootPerm b ≃ {P : List ℕ // RootedFolding (b+1) P} :=
  Equiv.ofBijective (fun g => ⟨rankList g.val,g.property⟩) (by
    constructor
    · intro g f h
      exact Subtype.ext (rankList_injective (congrArg Subtype.val h))
    · rintro ⟨P,h⟩
      let g := rankPerm h.1 h.2.1 h.2.2.1
      have he : rankList g=P := rankList_rankPerm ..
      exact ⟨⟨g, he ▸ h⟩,Subtype.ext he⟩)

theorem card_formula {m b : ℕ} (hm : 0 < m) (hb : 0 < b)
    (glue : ∀ (l : Bool) (f : Equiv.Perm (Fin (2*m))) (g : Equiv.Perm (Fin (b+1))) (hg : g 0=0),
       PathOK hm f → RootedFolding (b+1) (rankList g) →
       RootedFolding (2+2*m+b) (rankList (foldedPerm l f g hg)) ∧
         OneCut (2+2*m+b) (m+1) (rankList (foldedPerm l f g hg)))
    (split : ∀ (l : Bool) (f : Equiv.Perm (Fin (2*m))) (g : Equiv.Perm (Fin (b+1))) (hg : g 0=0),
       RootedFolding (2+2*m+b) (rankList (foldedPerm l f g hg)) →
       OneCut (2+2*m+b) (m+1) (rankList (foldedPerm l f g hg)) →
       PathOK hm f ∧ RootedFolding (b+1) (rankList g)) :
    coveredCount (2+2*m+b) (m+1) = 2 * semiMeanders (b+1) * meanders m := by
  classical
  let X := Bool × RootPerm b × {f : Equiv.Perm (Fin (2*m)) // PathOK hm f}
  let F : X → Covers (2+2*m+b) (m+1) := fun ⟨l,g,f⟩ =>
    ⟨rankList (foldedPerm l f.val g.val (rootPerm_zero g)),glue l f.val g.val _ f.property g.property⟩
  have hi : Function.Injective F := by
    rintro ⟨l,g,f⟩ ⟨r,g',f'⟩ h
    have he := rankList_injective (congrArg Subtype.val h)
    change foldedPerm l f.val g.val (rootPerm_zero _) =
      foldedPerm r f'.val g'.val (rootPerm_zero _) at he
    have hc := folded_cut_side l f.val g.val (rootPerm_zero _)
    rw [he] at hc
    obtain rfl : l=r := cut_side_unique (by omega) hc (folded_cut_side ..)
    obtain ⟨hf,hg⟩ := same_side_inj he
    obtain rfl := Subtype.ext hf
    obtain rfl := Subtype.ext hg
    rfl
  have hs : Function.Surjective F := by
    rintro ⟨P,hP⟩
    let p := rankPerm hP.1.1 hP.1.2.1 hP.1.2.2.1
    have he : rankList p=P := rankList_rankPerm ..
    obtain ⟨l,hl⟩ := cut_orientation hm hb p (he ▸ hP.1) (he ▸ hP.2)
    let f := recoverSmall hb hl
    let g := recoverBig hb hl
    have hg : g 0=0 := by simp [g,recoverBig]
    have hfp : foldedPerm l f g hg = p := recover_glues hb hl
    have he' := (congrArg rankList hfp).trans he
    have hh := split l f g hg (he' ▸ hP.1) (he' ▸ hP.2)
    exact ⟨⟨l,⟨g,hh.2⟩,⟨f,hh.1⟩⟩,Subtype.ext he'⟩
  have hc := Nat.card_congr (Equiv.ofBijective F ⟨hi,hs⟩)
  change Nat.card (Covers (2+2*m+b) (m+1)) = _
  rw [←hc]
  dsimp only [X]
  rw [Nat.card_prod,Nat.card_prod,Nat.card_congr (rootEquiv b),Nat.card_congr (meanderEquiv hm)]
  change Nat.card Bool * (semiMeanders (b+1) * meanders m) = _
  rw [Nat.card_eq_fintype_card]
  simp [mul_assoc]

theorem original_of_formula (H : ∀ m b : ℕ, 0 < m → 0 < b →
    coveredCount (2+2*m+b) (m+1) = 2 * semiMeanders (b+1) * meanders m) :
    ∀ n k : ℕ, 2 ≤ k → 2*k+1 ≤ n →
    coveredCount n k = 2 * semiMeanders (n+1-2*k) * meanders (k-1) := by
  intro n k hk hn
  have h := H (k-1) (n-2*k) (by omega) (by omega)
  rwa [show 2+2*(k-1)+(n-2*k)=n by omega, show k-1+1=k by omega,
    show n-2*k+1=n+1-2*k by omega] at h

end FelixStamp

namespace FelixStamp
open OMA.S_oeis_a378944

private theorem split_cross_swap₁ (a b x y : ℕ) : Crosses a b x y ↔ Crosses b a x y := by
  unfold Crosses
  have rev (u : ℕ) : Between u a b ↔ Between u b a := by unfold Between; tauto
  rw [rev x,rev y]
  tauto
private theorem split_cross_swap₂ (a b x y : ℕ) : Crosses a b x y ↔ Crosses a b y x := by
  unfold Crosses
  tauto
private theorem split_degenerate (a x y : ℕ) : ¬Crosses a a x y ∧ ¬Crosses x y a a := by
  unfold Crosses Between
  omega

private def SplitEdge {N : ℕ} (par : ℕ) (x y : Fin N) : Prop :=
  ∃ k, k+1 < N ∧ k%2=par ∧
    ((x.val=k ∧ y.val=k+1) ∨ (y.val=k ∧ x.val=k+1))

private theorem split_top {m : ℕ} (i : Fin (2*m)) : SplitEdge 0 i (topIdx i) := by
  have hi := i.isLt
  by_cases hp : i.val%2=0
  · exact ⟨i.val,by omega,hp,Or.inl ⟨rfl,by simp [topIdx,hp]⟩⟩
  · refine ⟨i.val-1,by omega,by omega,Or.inr ⟨by simp [topIdx,hp],by omega⟩⟩

private theorem split_bot {m : ℕ} (i : Fin (2*m)) :
    i=botIdx i ∨ SplitEdge 1 i (botIdx i) := by
  have hi := i.isLt
  by_cases he : i.val=0 ∨ i.val+1=2*m
  · exact Or.inl (Fin.ext (by simp [botIdx,he]))
  · right
    by_cases hp : i.val%2=1
    · exact ⟨i.val,by omega,hp,Or.inl ⟨rfl,by simp [botIdx,hp,he]⟩⟩
    · exact ⟨i.val-1,by omega,by omega,Or.inr ⟨by simp [botIdx,hp,he],by omega⟩⟩

private theorem split_edges_nc {N : ℕ} (p : Equiv.Perm (Fin N))
    (h : ∀ i j : ℕ, i+1 < N → j+1 < N → i%2=j%2 →
      ¬ Crosses (rankList p)[i]! (rankList p)[i+1]! (rankList p)[j]! (rankList p)[j+1]!)
    {e : ℕ} {a b c d : Fin N} (h₁ : SplitEdge e a b) (h₂ : SplitEdge e c d) :
    ¬ Crosses (p a).val (p b).val (p c).val (p d).val := by
  rcases h₁ with ⟨i,hi,ip,ab⟩
  rcases h₂ with ⟨j,hj,jp,cd⟩
  have nc := h i j hi hj (ip.trans jp.symm)
  have eval (z : Fin N) : (p z).val = (rankList p)[z.val]! := (rankList_get p z.val z.isLt).symm
  rw [eval a,eval b,eval c,eval d]
  rcases ab with ⟨ha,hb⟩|⟨hb,ha⟩ <;> rcases cd with ⟨hc,hd⟩|⟨hd,hc⟩ <;>
    rw [ha,hb,hc,hd] <;> first | exact nc | exact fun q => nc ((split_cross_swap₁ ..).mp q) |
      exact fun q => nc ((split_cross_swap₂ ..).mp q) |
      exact fun q => nc ((split_cross_swap₁ ..).mp ((split_cross_swap₂ ..).mp q))

theorem split_path_of_edges {m : ℕ} (hm : 0 < m) (f : Equiv.Perm (Fin (2*m)))
    (nc : ∀ i j : ℕ, i+1 < 2*m → j+1 < 2*m → i%2=j%2 →
      ¬Crosses (rankList f)[i]! (rankList f)[i+1]! (rankList f)[j]! (rankList f)[j+1]!)
    (ex : ∀ i : ℕ, i+1 < 2*m → i%2=1 →
      ¬ Between (f (first hm)).val (rankList f)[i]! (rankList f)[i+1]! ∧
      ¬ Between (f (last hm)).val (rankList f)[i]! (rankList f)[i+1]!)
    (ends : f (first hm) < f (last hm)) : PathOK hm f := by
  refine ⟨⟨topPartner_twice f,?_⟩,⟨botPartner_twice f,?_⟩,?_,ends⟩
  · intro a b
    obtain ⟨i,rfl⟩ := f.surjective a
    obtain ⟨j,rfl⟩ := f.surjective b
    simpa only [topPartner_apply] using split_edges_nc f nc (split_top i) (split_top j)
  · intro a b
    obtain ⟨i,rfl⟩ := f.surjective a
    obtain ⟨j,rfl⟩ := f.surjective b
    simp only [botPartner_apply]
    rcases split_bot i with hi|hi
    · rw [← hi]
      exact (split_degenerate ..).1
    rcases split_bot j with hj|hj
    · rw [← hj]
      exact (split_degenerate ..).2
    exact split_edges_nc f nc hi hj
  · intro a b ha
    obtain ⟨i,rfl⟩ := f.surjective a
    obtain ⟨j,rfl⟩ := f.surjective b
    rw [botPartner_fixed] at ha
    simp only [botPartner_apply]
    rcases split_bot j with hj|⟨k,hk,hp,hjk⟩
    · rw [← hj]
      unfold Between
      omega
    have he := ex k hk hp
    have ei : i=first hm ∨ i=last hm := ha.imp (fun h => Fin.ext h)
      (fun h => Fin.ext (by dsimp [last]; omega))
    have ev (z : Fin (2*m)) : (f z).val = (rankList f)[z.val]! := (rankList_get f z.val z.isLt).symm
    rw [ev j,ev (botIdx j)]
    rcases hjk with ⟨h₁,h₂⟩|⟨h₂,h₁⟩ <;> rw [h₁,h₂] <;>
      rcases ei with rfl|rfl <;> unfold Between at * <;> tauto


noncomputable abbrev splitRanks {s b : ℕ} (l : Bool) (f : Equiv.Perm (Fin s))
    (g : Equiv.Perm (Fin (b+1))) (hg : g 0=0) := rankList (foldedPerm l f g hg)

theorem split_low_rank {s b : ℕ} (l : Bool) (f : Equiv.Perm (Fin s))
    (g : Equiv.Perm (Fin (b+1))) (hg : g 0=0) {i : ℕ} (hi : i < s) :
    (splitRanks l f g hg)[i+2]! = wingPos l (cutAt l s b) (rankList f)[i]! := by
  rw [rankList_get _ _ (by omega),rankList_get _ _ hi]
  change position l f g ⟨i+2,by omega⟩ = _
  rw [position_low l f g _ (by dsimp; omega) (by dsimp; omega)]
  simp

private theorem split_cut_rank {s b : ℕ} (l : Bool) (f : Equiv.Perm (Fin s))
    (g : Equiv.Perm (Fin (b+1))) (hg : g 0=0) :
    (splitRanks l f g hg)[1]! = cutAt l s b := by
  rw [rankList_get _ _ (by omega)]
  change position l f g ⟨1,by omega⟩ = _
  simp [position]

theorem split_small_ok {m b : ℕ} (hm : 0 < m) (hb : 0 < b) (l : Bool)
    (f : Equiv.Perm (Fin (2*m))) (g : Equiv.Perm (Fin (b+1))) (hg : g 0=0)
    (h : RootedFolding (2+2*m+b) (splitRanks l f g hg))
    (hc : OneCut (2+2*m+b) (m+1) (splitRanks l f g hg)) : PathOK hm f := by
  let L := splitRanks l f g hg
  let F := rankList f
  let C := cutAt l (2*m) b
  have low (i : ℕ) (hi : i < 2*m) : L[i+2]! = wingPos l C F[i]! :=
    split_low_rank l f g hg hi
  have bounds (i : ℕ) (hi : i < 2*m) : l=true → F[i]! < C := by
    rintro rfl
    dsimp [C,F]
    rw [rankList_get _ _ hi]
    have hh := (f ⟨i,hi⟩).isLt
    simp [cutAt]
    omega
  have firstval : (f (first hm)).val = F[0]! := (rankList_get f 0 (by omega)).symm
  have lastval : (f (last hm)).val = F[2*m-1]! := (rankList_get f _ (by omega)).symm
  have lastidx : 2*(m+1)-1 = (2*m-1)+2 := by omega
  have zeroidx : 2=0+2 := rfl
  apply split_path_of_edges hm f
  · intro i j hi hj hp
    have nc := h.2.2.2.2 (i+2) (j+2) (by omega) (by omega) (by omega)
    change ¬ Crosses L[i+2]! L[i+2+1]! L[j+2]! L[j+2+1]! at nc
    rw [show i+2+1=i+1+2 by omega,show j+2+1=j+1+2 by omega,low i (by omega),low (i+1) hi,
      low j (by omega),low (j+1) hj] at nc
    exact fun hh => nc ((wing_crosses _ _ _ _ _ _ (fun hl => ⟨bounds i (by omega) hl,
      bounds _ hi hl,bounds j (by omega) hl,bounds _ hj hl⟩)).2 hh)
  · intro i hi hp
    have e := lower_ends_exposed (i:=i+2) h hc (by omega) (by omega) (by omega) (by omega) (by omega)
    change ¬ Between L[2]! L[i+2]! L[i+2+1]! ∧ ¬ Between L[2*(m+1)-1]! L[i+2]! L[i+2+1]! at e
    rw [lastidx,zeroidx,show i+2+1=i+1+2 by omega,low 0 (by omega),low (2*m-1) (by omega),
      low i (by omega),low (i+1) hi] at e
    rw [firstval,lastval]
    exact ⟨fun q => e.1 ((wing_between _ _ _ _ _ (fun hl => ⟨bounds 0 (by omega) hl,
      bounds i (by omega) hl,bounds _ hi hl⟩)).2 q),fun q => e.2 ((wing_between _ _ _ _ _
        (fun hl => ⟨bounds _ (by omega) hl,bounds i (by omega) hl,bounds _ hi hl⟩)).2 q)⟩
  · have eo := small_endpoint_order h hc (by omega) (by omega)
    change (L[2*(m+1)-1]! < L[2]! ∧ L[2]! < L[1]!) ∨ (L[1]! < L[2]! ∧ L[2]! < L[2*(m+1)-1]!) at eo
    have atcut : L[1]! = C := split_cut_rank l f g hg
    rw [atcut,lastidx,zeroidx,low 0 (by omega),low (2*m-1) (by omega)] at eo
    change (f (first hm)).val < (f (last hm)).val
    rw [firstval,lastval]
    have h₀ := bounds 0 (by omega)
    have h₁ := bounds (2*m-1) (by omega)
    cases l <;> simp only [wingPos,C,cutAt,Bool.false_eq_true,ite_false,ite_true, true_implies] at eo h₀ h₁ <;> omega


theorem split_cross_cmp {ι : Type*} (A B : ι → ℕ) (rev : Bool)
    (cmp : ∀ i j, A i < A j ↔ if rev then B j < B i else B i < B j)
    (i j u v : ι) : Crosses (A i) (A j) (A u) (A v) ↔ Crosses (B i) (B j) (B u) (B v) := by
  have bet (x y z : ι) : Between (A x) (A y) (A z) ↔ Between (B x) (B y) (B z) := by
    cases rev <;> simp only [Between,cmp,Bool.false_eq_true,ite_false,ite_true]; tauto
  have ne (x y : ι) : A x ≠ A y ↔ B x ≠ B y := by
    cases rev <;> simp only [ne_iff_lt_or_gt,cmp,Bool.false_eq_true,ite_false,ite_true]; tauto
  simp only [Crosses,bet,ne]

private theorem split_high_rank {s b : ℕ} (l : Bool) (f : Equiv.Perm (Fin s))
    (g : Equiv.Perm (Fin (b+1))) (hg : g 0=0) {j : ℕ} (hj : j < b+1) (hj' : 0 < j) :
    (splitRanks l f g hg)[1+s+j]! =
      wingPos (!l) (cutAt l s b) ((g ⟨j,hj⟩).val-1) := by
  rw [rankList_get _ _ (by omega)]
  change position l f g ⟨1+s+j,by omega⟩ = _
  rw [position_high l f g _ (by dsimp; omega)]
  simp

theorem split_cmp_big {m b : ℕ} (hm : 0 < m) (l : Bool) (f : Equiv.Perm (Fin (2*m)))
    (g : Equiv.Perm (Fin (b+1))) (hg : g 0=0) :
    let A := fun j : Fin (b+1) => (splitRanks l f g hg)[1+2*m+j.val]!
    ∀ i j : Fin (b+1), A i < A j ↔ if !l then g j < g i else g i < g j := by
  intro A i j
  let C := cutAt l (2*m) b
  let F := rankList f
  have start : A 0 = wingPos l C F[2*m-1]! := by
    change (splitRanks l f g hg)[1+2*m+0]! = _
    rw [show 1+2*m+0=2*m-1+2 by omega]
    exact split_low_rank l f g hg (by omega)
  have pos (u : Fin (b+1)) (hu : u ≠ 0) :
      A u = wingPos (!l) C ((g u).val-1) :=
    split_high_rank l f g hg u.isLt (by have := u.isLt; by_contra! h; exact hu (Fin.ext (by simpa using h)))
  have positive (u : Fin (b+1)) (hu : u ≠ 0) : 0 < (g u).val :=
    high_positive g hg u (by by_contra! h; exact hu (Fin.ext (by simpa using h)))
  have near (u : Fin (b+1)) : (g u).val ≤ b := by have := (g u).isLt; omega
  by_cases hi : i=0 <;> by_cases hj : j=0
  · subst i; subst j; simp
  · subst i
    rw [start,pos j hj,hg]
    have h := positive j hj
    have k := near j
    cases l <;> simp only [C,cutAt,wingPos,Bool.not_true,Bool.not_false,Bool.false_eq_true,
      ite_true,ite_false,Fin.lt_def,Fin.val_zero] <;> omega
  · subst j
    rw [start,pos i hi,hg]
    have h := positive i hi
    have k := near i
    cases l <;> simp only [C,cutAt,wingPos,Bool.not_true,Bool.not_false,Bool.false_eq_true,
      ite_true,ite_false,Fin.lt_def,Fin.val_zero] <;> omega
  · rw [pos i hi,pos j hj]
    have h := positive i hi
    have k := near i
    have h' := positive j hj
    have k' := near j
    cases l <;> simp only [C,cutAt,wingPos,Bool.not_true,Bool.not_false,Bool.false_eq_true,
      ite_true,ite_false,Fin.lt_def] <;> omega

theorem split_big_ok {m b : ℕ} (hm : 0 < m) (l : Bool)
    (f : Equiv.Perm (Fin (2*m))) (g : Equiv.Perm (Fin (b+1))) (hg : g 0=0)
    (h : RootedFolding (2+2*m+b) (splitRanks l f g hg)) : RootedFolding (b+1) (rankList g) := by
  refine ⟨rankList_length g,rankList_nodup g,fun _ hu => rankList_lt g hu,?_,?_⟩
  · rw [rankList_get g 0 (by omega),show (⟨0,by omega⟩ : Fin (b+1))=0 by rfl,hg]
    rfl
  · intro i j hi hj hp
    let A := fun u : Fin (b+1) => (splitRanks l f g hg)[1+2*m+u.val]!
    let B := fun u : Fin (b+1) => (g u).val
    have eq := split_cross_cmp A B (!l) (split_cmp_big hm l f g hg)
      ⟨i,by omega⟩ ⟨i+1,hi⟩ ⟨j,by omega⟩ ⟨j+1,hj⟩
    have nc := h.2.2.2.2 (1+2*m+i) (1+2*m+j) (by omega) (by omega) (by omega)
    simp only [rankList_get g i (by omega),rankList_get g (i+1) hi,rankList_get g j (by omega),
      rankList_get g (j+1) hj]
    exact fun q => nc (by simpa only [A,Nat.add_assoc] using eq.mpr q)

theorem split_folding_ok {m b : ℕ} (hm : 0 < m) (hb : 0 < b) (l : Bool)
    (f : Equiv.Perm (Fin (2*m))) (g : Equiv.Perm (Fin (b+1))) (hg : g 0=0)
    (h : RootedFolding (2+2*m+b) (splitRanks l f g hg))
    (hc : OneCut (2+2*m+b) (m+1) (splitRanks l f g hg)) :
    PathOK hm f ∧ RootedFolding (b+1) (rankList g) :=
  ⟨split_small_ok hm hb l f g hg h hc,split_big_ok hm l f g hg h⟩


/-- The bridge and all later edges inherit noncrossing from the rooted large block. -/
theorem split_large_edges_noncross {m b : ℕ} (hm : 0 < m) (l : Bool)
    (f : Equiv.Perm (Fin (2*m))) (g : Equiv.Perm (Fin (b+1))) (hg : g 0=0)
    (root : RootedFolding (b+1) (rankList g)) {i j : ℕ}
    (h₁ : 1+2*m ≤ i) (h₂ : 1+2*m ≤ j) (hi : i+1 < 2+2*m+b) (hj : j+1 < 2+2*m+b)
    (hp : i%2=j%2) : let L := splitRanks l f g hg
    ¬Crosses L[i]! L[i+1]! L[j]! L[j+1]! := by
  intro L
  let u := i-(1+2*m)
  let v := j-(1+2*m)
  have hu : u+1 < b+1 := by dsimp [u]; omega
  have hv : v+1 < b+1 := by dsimp [v]; omega
  have he : u%2=v%2 := by dsimp [u,v]; omega
  have H := root.2.2.2.2 u v hu hv he
  simp only [rankList_get g u (by omega),rankList_get g (u+1) hu,rankList_get g v (by omega),
    rankList_get g (v+1) hv] at H
  let A := fun z : Fin (b+1) => L[1+2*m+z.val]!
  let B := fun z : Fin (b+1) => (g z).val
  have eq := split_cross_cmp A B (!l) (split_cmp_big hm l f g hg)
    ⟨u,by omega⟩ ⟨u+1,hu⟩ ⟨v,by omega⟩ ⟨v+1,hv⟩
  have H' : ¬Crosses (A ⟨u,by omega⟩) (A ⟨u+1,hu⟩) (A ⟨v,by omega⟩) (A ⟨v+1,hv⟩) :=
    fun hh => H (eq.mp hh)
  dsimp only [A] at H'
  simpa only [show 1+2*m+(u+1)=i+1 by dsimp [u]; omega, show 1+2*m+(v+1)=j+1 by dsimp [v]; omega,
    show 1+2*m+u=i by dsimp [u]; omega, show 1+2*m+v=j by dsimp [v]; omega] using H'

end FelixStamp

namespace FelixStamp
open OMA.S_oeis_a378944

private theorem crosses_swap {a b c d : ℕ} : Crosses a b c d ↔ Crosses c d a b := by
  unfold Crosses Between
  omega

private inductive Piece (m b : ℕ) (l : Bool) (s g : ℕ → ℕ) : ℕ → ℕ → ℕ → Prop where
  | root : Piece m b l s g 0 0 (cutAt l (2 * m) b)
  | start : Piece m b l s g 1 (cutAt l (2 * m) b) (wingPos l (cutAt l (2 * m) b) (s 0))
  | small (i : ℕ) (hi : i + 1 < 2 * m) : Piece m b l s g (2 + i)
      (wingPos l (cutAt l (2 * m) b) (s i)) (wingPos l (cutAt l (2 * m) b) (s (i + 1)))
  | bridge : Piece m b l s g (1 + 2 * m) (wingPos l (cutAt l (2 * m) b) (s (2 * m - 1)))
      (wingPos (!l) (cutAt l (2 * m) b) (g 1 - 1))
  | big (i : ℕ) (hi : 0 < i) (hb : i < b) : Piece m b l s g (1 + 2 * m + i)
      (wingPos (!l) (cutAt l (2 * m) b) (g i - 1)) (wingPos (!l) (cutAt l (2 * m) b) (g (i + 1) - 1))

private theorem piece_cut {m b : ℕ} {l : Bool} {s g : ℕ → ℕ} {i x y : ℕ}
    (hm : 0 < m) (t : Piece m b l s g i x y) :
    Between (cutAt l (2 * m) b) x y ↔ i + 1 = 2 * (m + 1) := by
  cases t with
  | root => unfold Between; omega
  | start => unfold Between; omega
  | small i hi => exact iff_of_false (cut_not_between _ _ _ _) (by omega)
  | bridge =>
    exact iff_of_true (cut_between_sides _ _ _ _ (by cases l <;> simp [cutAt])) (by omega)
  | big i hi hb => exact iff_of_false (cut_not_between _ _ _ _) (by omega)

private theorem piece_ncross {m b : ℕ} {l : Bool} {s g : ℕ → ℕ}
    (hm : 0 < m) (hb : 0 < b)
    (sr : ∀ i, i < 2 * m → s i < 2 * m)
    (gr : ∀ i, 0 < i → i ≤ b → 0 < g i ∧ g i ≤ b)
    (ends : s 0 < s (2 * m - 1))
    (sx : ∀ i j, i + 1 < 2 * m → j + 1 < 2 * m → i % 2 = j % 2 →
      ¬ Crosses (s i) (s (i + 1)) (s j) (s (j + 1)))
    (ex : ∀ i, i + 1 < 2 * m → i % 2 = 1 →
      ¬ Between (s 0) (s i) (s (i + 1)) ∧ ¬ Between (s (2 * m - 1)) (s i) (s (i + 1)))
    (gx : ∀ i j, i < b → j < b → i % 2 = j % 2 →
      ¬ Crosses (g i) (g (i + 1)) (g j) (g (j + 1))) (gz : g 0 = 0)
    {i j x y z w : ℕ} (hij : i ≤ j) (hp : i % 2 = j % 2)
    (ei : Piece m b l s g i x y) (ej : Piece m b l s g j z w) :
    ¬ Crosses x y z w := by
  have sfirst := sr 0 (by omega)
  have slast := sr (2 * m - 1) (by omega)
  have gone := gr 1 (by omega) (by omega)
  cases ei with
  | root =>
    cases ej with
    | root =>
      cases l <;> simp only [cutAt, Bool.false_eq_true, if_false, if_true, Crosses, Between] at * <;> omega
    | start =>
      omega
    | small v hv =>
      have vx := sr v (by omega)
      have vy := sr (v + 1) (by omega)
      cases l <;> simp only [wingPos, cutAt, Bool.false_eq_true, if_false, if_true, Crosses, Between] at * <;> omega
    | bridge =>
      omega
    | big v zv hv =>
      have vx := gr v (by omega) (by omega)
      have vy := gr (v + 1) (by omega) (by omega)
      cases l <;> simp only [wingPos, cutAt, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true, Crosses, Between] at * <;> omega
  | start =>
    cases ej with
    | root =>
      omega
    | start =>
      cases l <;> simp only [wingPos, cutAt, Bool.false_eq_true, if_false, if_true, Crosses, Between] at * <;> omega
    | small v hv =>
      have vx := sr v (by omega)
      have vy := sr (v + 1) (by omega)
      have loc := (ex v hv (by omega)).1
      cases l <;> simp only [wingPos, cutAt, Bool.false_eq_true, if_false, if_true, Crosses, Between] at * <;> omega
    | bridge =>
      cases l <;> simp only [wingPos, cutAt, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true, Crosses, Between] at * <;> omega
    | big v zv hv =>
      have vx := gr v (by omega) (by omega)
      have vy := gr (v + 1) (by omega) (by omega)
      cases l <;> simp only [wingPos, cutAt, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true, Crosses, Between] at * <;> omega
  | small u hu =>
    cases ej with
    | root =>
      omega
    | start =>
      omega
    | small v hv =>
      have ux := sr u (by omega)
      have uy := sr (u + 1) (by omega)
      have vx := sr v (by omega)
      have vy := sr (v + 1) (by omega)
      have loc := sx u v hu hv (by omega)
      cases l <;> simp only [wingPos, cutAt, Bool.false_eq_true, if_false, if_true, Crosses, Between] at * <;> omega
    | bridge =>
      have ux := sr u (by omega)
      have uy := sr (u + 1) (by omega)
      have loc := (ex u hu (by omega)).2
      cases l <;> simp only [wingPos, cutAt, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true, Crosses, Between] at * <;> omega
    | big v zv hv =>
      have ux := sr u (by omega)
      have uy := sr (u + 1) (by omega)
      have vx := gr v (by omega) (by omega)
      have vy := gr (v + 1) (by omega) (by omega)
      cases l <;> simp only [wingPos, cutAt, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true, Crosses, Between] at * <;> omega
  | bridge =>
    cases ej with
    | root =>
      omega
    | start =>
      omega
    | small v hv =>
      omega
    | bridge =>
      cases l <;> simp only [wingPos, cutAt, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true, Crosses, Between] at * <;> omega
    | big v zv hv =>
      have vx := gr v (by omega) (by omega)
      have vy := gr (v + 1) (by omega) (by omega)
      have loc := gx 0 v hb hv (by omega)
      rw [gz, Nat.zero_add] at loc
      cases l <;> simp only [wingPos, cutAt, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true, Crosses, Between] at * <;> omega
  | big u zu hu =>
    cases ej with
    | root =>
      omega
    | start =>
      omega
    | small v hv =>
      omega
    | bridge =>
      omega
    | big v zv hv =>
      have ux := gr u (by omega) (by omega)
      have uy := gr (u + 1) (by omega) (by omega)
      have vx := gr v (by omega) (by omega)
      have vy := gr (v + 1) (by omega) (by omega)
      have loc := gx u v hu hv (by omega)
      cases l <;> simp only [wingPos, cutAt, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true, Crosses, Between] at * <;> omega


theorem glue_local {m b : ℕ} (hm : 0 < m) (hb : 0 < b) (l : Bool)
    (f : Equiv.Perm (Fin (2 * m))) (g : Equiv.Perm (Fin (b + 1))) (hg : g 0 = 0)
    (hf : PathOK hm f) (hG : RootedFolding (b + 1) (rankList g)) :
    RootedFolding (2 + 2 * m + b) (rankList (foldedPerm l f g hg)) ∧
    OneCut (2 + 2 * m + b) (m + 1) (rankList (foldedPerm l f g hg)) := by
  let p := foldedPerm l f g hg
  let P := rankList p
  let s := fun i : ℕ => (rankList f)[i]!
  let G := fun i : ℕ => (rankList g)[i]!
  let c := cutAt l (2 * m) b
  have p0 : P[0]! = 0 := by
    rw [show P[0]! = (p ⟨0,by omega⟩).val from rankList_get p _ _]
    exact congrArg Fin.val (folded_zero ..)
  have p1 : P[1]! = c := by
    rw [show P[1]! = (p ⟨1,by omega⟩).val from rankList_get p _ _]
    have he : (⟨1,by omega⟩ : Fin (2 + 2 * m + b)) = 1 := Fin.ext (by simp [Nat.mod_eq_of_lt (show 1 < 2 + 2 * m + b by omega)])
    rw [he]
    exact folded_one ..
  have small_at (i : ℕ) (hi : i < 2 * m) :
      P[2 + i]! = wingPos l c (s i) := by
    change (rankList p)[2 + i]! = wingPos l c (rankList f)[i]!
    rw [rankList_get p _ (by omega), rankList_get f _ hi]
    have he : (⟨2 + i,by omega⟩ : Fin (2 + 2 * m + b)) = smallIdx ⟨i,hi⟩ := Fin.ext (by dsimp [smallIdx]; omega)
    rw [he]
    exact folded_small ..
  have big_at (i : ℕ) (hi : 0 < i) (hib : i ≤ b) :
      P[1 + 2 * m + i]! = wingPos (!l) c (G i - 1) := by
    change (rankList p)[1 + 2 * m + i]! = wingPos (!l) c ((rankList g)[i]!-1)
    rw [rankList_get p _ (by omega), rankList_get g _ (by omega)]
    let j : Fin b := ⟨i - 1,by omega⟩
    have he : (⟨1 + 2 * m + i,by omega⟩ : Fin (2 + 2 * m + b)) = bigIdx j := Fin.ext (by dsimp [bigIdx,j]; omega)
    have hj : j.succ = ⟨i,by omega⟩ := Fin.ext (by dsimp [j]; omega)
    rw [he, ←hj]
    exact folded_big ..
  have allPieces (i : ℕ) (hi : i + 1 < 2 + 2 * m + b) : Piece m b l s G i P[i]! P[i + 1]! := by
    by_cases h0 : i = 0
    · subst i
      rw [p0,p1]
      exact .root
    by_cases h1 : i = 1
    · subst i
      rw [p1,show 1 + 1 = 2 + 0 by rfl, small_at 0 (by omega)]
      exact .start
    by_cases hs : i < 1 + 2 * m
    · let t := i - 2
      have he : i = 2 + t := by dsimp [t]; omega
      rw [he,show 2 + t + 1 = 2 + (t + 1) by omega,small_at t (by omega),small_at (t + 1) (by omega)]
      exact .small t (by omega)
    by_cases he : i = 1 + 2 * m
    · subst i
      have origin : P[1 + 2 * m]! = wingPos l c (s (2 * m - 1)) := by
        rw [show 1 + 2 * m = 2 + (2 * m - 1) by omega, small_at _ (by omega)]
      rw [origin, big_at 1 (by omega) hb]
      exact .bridge
    · let t := i-(1 + 2 * m)
      have he' : i = 1 + 2 * m + t := by dsimp [t]; omega
      rw [he',show 1 + 2 * m + t + 1 = 1 + 2 * m + (t + 1) by omega,big_at t (by omega) (by omega),big_at (t + 1) (by omega) (by omega)]
      exact .big t (by omega) (by omega)
  have sr (i : ℕ) (hi : i < 2 * m) : s i < 2 * m := by
    change (rankList f)[i]! < 2 * m
    rw [rankList_get f _ hi]
    exact Fin.isLt _
  have gr (i : ℕ) (hi : 0 < i) (hb' : i ≤ b) : 0 < G i ∧ G i ≤ b := by
    change 0 < (rankList g)[i]! ∧ (rankList g)[i]! ≤ b
    rw [rankList_get g _ (by omega)]
    exact ⟨high_positive g hg ⟨i,by omega⟩ hi, Nat.le_of_lt_succ (Fin.isLt _)⟩
  have ends : s 0 < s (2 * m - 1) := by
    change (rankList f)[0]! < (rankList f)[2 * m - 1]!
    rw [rankList_get f _ (by omega),rankList_get f _ (by omega)]
    exact hf.2.2.2
  have sx (i j : ℕ) (hi : i + 1 < 2 * m) (hj : j + 1 < 2 * m) (hp : i % 2 = j % 2) :
      ¬ Crosses (s i) (s (i + 1)) (s j) (s (j + 1)) := by
    dsimp only [s]
    rw [rankList_get f i (by omega),rankList_get f (i + 1) hi,
      rankList_get f j (by omega),rankList_get f (j + 1) hj]
    rw [←partners_step f i hi, ← partners_step f j hj]
    by_cases hz : i % 2 = 0
    · simp only [hz,hp.symm,if_true]
      apply hf.1.2
    · simp only [hz,hp.symm,if_false]
      apply hf.2.1.2
  have ex (i : ℕ) (hi : i + 1 < 2 * m) (hp : i % 2 = 1) :
      ¬ Between (s 0) (s i) (s (i + 1)) ∧ ¬ Between (s (2 * m - 1)) (s i) (s (i + 1)) := by
    dsimp only [s]
    rw [rankList_get f 0 (by omega),rankList_get f (2 * m - 1) (by omega),
      rankList_get f i (by omega),rankList_get f (i + 1) hi, ←partners_step f i hi]
    simp only [hp, Nat.one_ne_zero, if_false]
    exact ⟨hf.2.2.1 _ _ ((botPartner_fixed f (first hm)).2 (Or.inl rfl)),
      hf.2.2.1 _ _ ((botPartner_fixed f (last hm)).2 (Or.inr (by dsimp [last]; omega)))⟩
  have gz : G 0 = 0 := hG.2.2.2.1
  have gx (i j : ℕ) (hi : i < b) (hj : j < b) (hp : i % 2 = j % 2) :
      ¬ Crosses (G i) (G (i + 1)) (G j) (G (j + 1)) := hG.2.2.2.2 i j (by omega) (by omega) hp
  have cross (i j : ℕ) (hi : i + 1 < 2 + 2 * m + b) (hj : j + 1 < 2 + 2 * m + b) (hp : i % 2 = j % 2) :
      ¬ Crosses P[i]! P[i + 1]! P[j]! P[j + 1]! := by
    rcases le_total i j with hij | hji
    · exact piece_ncross hm hb sr gr ends sx ex gx gz hij hp (allPieces i hi) (allPieces j hj)
    · exact fun hh => piece_ncross hm hb sr gr ends sx ex gx gz hji hp.symm (allPieces j hj) (allPieces i hi) (crosses_swap.1 hh)
  refine ⟨⟨rankList_length _,rankList_nodup _,fun x hx => rankList_lt p hx,p0,cross⟩,?_⟩
  intro i hi
  change Between P[1]! P[i]! P[i + 1]! ↔ _
  rw [p1]
  exact piece_cut hm (allPieces i hi)

end FelixStamp

theorem OMA.solution : type_of% @OMA.S_oeis_a378944.main := by
  apply FelixStamp.original_of_formula
  intro m b hm hb
  exact FelixStamp.card_formula hm hb (FelixStamp.glue_local hm hb) (FelixStamp.split_folding_ok hm hb)
