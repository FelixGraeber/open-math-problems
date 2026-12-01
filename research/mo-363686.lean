import OMAStatements.S_mo_363686
import Mathlib

/-!
# Exact comparison for the face numbers of pyramids over products of simplices

The original strict inequality fails when the two face counts tie. The existing
accepted disproof by @marcusbuffett gives an explicit endpoint example.
In project review #111276 @guiwi found further ties, and @ssepic identified the
sharp cutoff experimentally and proved the equality regime. Here we prove the
strict inequality for the entire remaining range by coupling lattice rectangles.
-/


open Finset

namespace FelixFaces

def rect (d k r s : ℕ) : ℕ :=
  ∑ i ∈ range r, ∑ j ∈ range s, (d-1-(i+j)).choose k

private theorem telescope (D L k : ℕ) (hL : L ≤ D) :
    ∑ j ∈ range L, ((D-1-j).choose k : ℤ) =
      (D.choose (k+1) : ℤ) - ((D-L).choose (k+1) : ℤ) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hstep := Nat.choose_succ_succ (D-1-L) k
    simp only [Nat.succ_eq_add_one] at hstep
    rw [show D-1-L+1=D-L by omega] at hstep
    rw [sum_range_succ, ih (by omega), show D-(L+1)=D-1-L by omega]
    exact_mod_cast (by omega :
      (D.choose (k+1) : ℤ) - ((D-L).choose (k+1) : ℤ) + ((D-1-L).choose k : ℤ) =
      (D.choose (k+1) : ℤ) - ((D-1-L).choose (k+1) : ℤ))

theorem faces_eq (d r s t k : ℕ) (hd : d = r+s+t) :
    OMA.S_mo_363686.faces r s t k = ((d+1).choose (k+1) : ℤ) + (rect d k r s : ℤ) := by
  unfold rect OMA.S_mo_363686.faces
  push_cast
  have row (i : ℕ) (hi : i ∈ range r) :
      ∑ j ∈ range s, ((d-1-(i+j)).choose k : ℤ) =
      ((d-i).choose (k+1) : ℤ) - ((d-i-s).choose (k+1) : ℤ) := by
    simpa only [show ∀ j, d-1-(i+j)=d-i-1-j by intro j;omega] using
      telescope (d-i) s k (by have := mem_range.mp hi;omega)
  rw [sum_congr rfl row, sum_sub_distrib]
  have a := telescope (d+1) r (k+1) (by omega)
  have b := telescope (d-s+1) r (k+1) (by omega)
  simp only [Nat.add_sub_cancel] at a b
  rw [a]
  have comm (i : ℕ) : d-i-s=d-s-i := by omega
  simp_rw [comm]
  rw [b]
  rw [show d+1-r=s+t+1 by omega, show d-s+1=r+t+1 by omega,
    show r+t+1-r=t+1 by omega, ← hd]
  have h := Nat.choose_succ_succ (d+1) (k+1)
  simp only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.reduceAdd] at h ⊢
  omega

end FelixFaces

namespace FelixFaces

open Finset

private theorem repeat_div (f : ℕ → ℕ) (a b : ℕ) (hb : 0 < b) :
    ∑ u ∈ range (a*b), f (u/b) = b * ∑ i ∈ range a, f i := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, Nat.mul_add]
    congr 1
    calc
      _ = ∑ _i ∈ range b, f a := by
        refine sum_congr rfl fun i hi => ?_
        have hi' := mem_range.mp hi
        rw [Nat.mul_comm a b, Nat.mul_add_div hb, Nat.div_eq_of_lt hi', Nat.add_zero]
      _ = _ := by simp

private def strip (f : ℕ → ℕ) (off a y : ℕ) :=
  ∑ i ∈ range a, ∑ j ∈ range y, f (off+i+j)

private def sample (f : ℕ → ℕ) (off a b _y x u v : ℕ) :=
  f (off+(a-1-u/b)+v/x)

private theorem samples (f : ℕ → ℕ) (off a b y x : ℕ) (hb : 0<b) (hx : 0<x) :
    ∑ u ∈ range (a*b), ∑ v ∈ range (y*x), sample f off a b y x u v =
      b*x*strip f off a y := by
  unfold sample strip
  have inner (u : ℕ) := repeat_div (fun v => f (off+(a-1-u/b)+v)) y x hx
  simp_rw [inner]
  rw [← mul_sum, repeat_div (fun u => ∑ j ∈ range y, f (off+(a-1-u)+j)) a b hb]
  rw [sum_range_reflect (fun i => ∑ j ∈ range y, f (off+i+j))]
  ring

private theorem divide_antitone {a b : ℕ} (ha : 0<a) (hab : a ≤ b) (u : ℕ) : u/b ≤ u/a := by
  exact (Nat.le_div_iff_mul_le ha).mpr
    ((Nat.mul_le_mul_left _ hab).trans (Nat.div_mul_le_self u b))

private theorem strict_binom {n m k : ℕ} (hk : 0<k) (h : n < m) (hm : k ≤ m) :
    n.choose k < m.choose k := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  exact (Nat.choose_le_choose _ (by omega : n≤t)).trans_lt (by
    rw [Nat.choose_succ_succ]; have := Nat.choose_pos (show p≤t by omega); omega)

private theorem strip_lt {d k a b x y : ℕ} (ha : 0<a) (hb : a<b) (hx : 0<x)
    (hxy : x≤y) (area : a*y=b*x) (hk : 0<k) (hka : k < d-a) :
    strip (fun t => (d-1-t).choose k) b a y <
      strip (fun t => (d-1-t).choose k) a b x := by
  let f (t : ℕ) := (d-1-t).choose k
  have hb' : 0<b := by omega
  have hy : 0<y := by omega
  have H (u v : ℕ) (hu : u<a*b) :
      sample f b a b y x u v ≤ sample f a b a x y u v := by
    have hu₁ := (Nat.div_lt_iff_lt_mul hb').mpr hu
    have hu₂ := (Nat.div_lt_iff_lt_mul ha).mpr (by simpa [Nat.mul_comm] using hu : u < b*a)
    have := divide_antitone ha hb.le u
    have := divide_antitone hx hxy v
    apply Nat.choose_le_choose
    omega
  let u₀ := a*b-1
  have h₀ : u₀ < a*b := by dsimp [u₀]; have := Nat.mul_pos ha hb'; omega
  have hdiv {A B : ℕ} (hA : 0<A) (hB : 0<B) : (A*B-1)/B=A-1 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hA)
    rw [Nat.succ_mul, Nat.add_sub_assoc (by omega : 1≤B), Nat.mul_comm m B, Nat.mul_add_div hB,
      Nat.div_eq_of_lt (by omega : B-1<B)]
    simp
  have hstrict : sample f b a b y x u₀ 0 < sample f a b a x y u₀ 0 := by
    have h₁ : u₀/b=a-1 := hdiv ha hb'
    have h₂ : u₀/a=b-1 := by simpa [u₀,Nat.mul_comm] using hdiv hb' ha
    simp [sample,f,h₁,h₂]
    apply strict_binom hk <;> omega
  have scaled : (∑ u ∈ range (a*b), ∑ v ∈ range (y*x), sample f b a b y x u v) <
      ∑ u ∈ range (a*b), ∑ v ∈ range (y*x), sample f a b a x y u v := by
    apply sum_lt_sum (fun u hu => sum_le_sum (fun v _ => H u v (mem_range.mp hu)))
    refine ⟨u₀, mem_range.mpr h₀, sum_lt_sum (fun v _ => H u₀ v h₀) ?_⟩
    exact ⟨0,mem_range.mpr (Nat.mul_pos hy hx),hstrict⟩
  rw [samples f b a b y x hb' hx] at scaled
  conv_rhs at scaled => rw [Nat.mul_comm a b,Nat.mul_comm y x,samples f a b a x y ha hy,area]
  exact Nat.lt_of_mul_lt_mul_left scaled

private theorem strip_zero {d k t a b : ℕ} (hk : 0 < k) (ht : d-k ≤ t) :
    strip (fun z => (d-1-z).choose k) t a b = 0 := by
  unfold strip
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  exact Nat.choose_eq_zero_of_lt (by omega)

theorem rectangles_compared {d k r₁ s₁ r₂ s₂ : ℕ} (hr : 0<r₁) (hr' : r₁<r₂)
    (hs' : s₂<s₁) (hbal : r₂ ≤ s₂) (hh : r₁*s₁=r₂*s₂) (hk : 0<k) :
    let box := fun r s : ℕ => ∑ i ∈ range r, ∑ j ∈ range s, (d-1-(i+j)).choose k
    (k < d-r₁ → box r₁ s₁ < box r₂ s₂) ∧
    (d-r₁ ≤ k → box r₁ s₁ = box r₂ s₂) := by
  let f (z : ℕ) := (d-1-z).choose k
  obtain ⟨x,rx⟩ := Nat.exists_eq_add_of_le hr'.le
  obtain ⟨y,sy⟩ := Nat.exists_eq_add_of_le hs'.le
  have hx : 0<x := by omega
  have harea : r₁*y=s₂*x := by rw [rx,sy] at hh; nlinarith
  have hxy : x≤y := by
    by_contra! bad
    have h := calc r₁*y < r₁*x := Nat.mul_lt_mul_of_pos_left bad hr
                   _ ≤ s₂*x := Nat.mul_le_mul_right x (by omega)
    omega
  let shared := ∑ i ∈ range r₁, ∑ j ∈ range s₂, f (i+j)
  have hand₁ :
      (∑ i ∈ range r₁, ∑ j ∈ range s₁, f (i+j)) = shared + strip f s₂ r₁ y := by
    rw [sy]
    simp_rw [sum_range_add]
    simp [shared,strip,sum_add_distrib,Nat.add_left_comm,Nat.add_assoc]
  have hand₂ :
      (∑ i ∈ range r₂, ∑ j ∈ range s₂, f (i+j)) = shared + strip f r₁ s₂ x := by
    rw [rx,sum_range_add]
    congr 1
    rw [sum_comm]
    simp [strip,Nat.add_comm,Nat.add_left_comm]
  change (k < d-r₁ → (∑ i ∈ range r₁, ∑ j ∈ range s₁, f (i+j)) <
       ∑ i ∈ range r₂, ∑ j ∈ range s₂, f (i+j)) ∧
    (d-r₁ ≤ k → (∑ i ∈ range r₁, ∑ j ∈ range s₁, f (i+j)) =
       ∑ i ∈ range r₂, ∑ j ∈ range s₂, f (i+j))
  rw [hand₁,hand₂]
  constructor
  · intro h
    exact Nat.add_lt_add_left (strip_lt hr (by omega) hx hxy harea hk h) _
  · intro h
    rw [show strip f s₂ r₁ y = 0 from strip_zero hk (by omega)]
    rw [show strip f r₁ s₂ x = 0 from strip_zero hk (by omega)]

end FelixFaces

namespace FelixFaces

open OMA.S_mo_363686

theorem exact_comparison {d k r₁ s₁ t₁ r₂ s₂ t₂ : ℕ}
    (hr : 0 < r₁) (hr' : r₁ < r₂) (hs : s₂ < s₁) (hbal : r₂ ≤ s₂)
    (hd₁ : d = r₁+s₁+t₁) (hd₂ : d = r₂+s₂+t₂)
    (hf₁ : d = r₁*s₁) (hf₂ : d = r₂*s₂) (hk : 0 < k) :
    (k < d-r₁ → faces r₁ s₁ t₁ k < faces r₂ s₂ t₂ k) ∧
    (d-r₁ ≤ k → faces r₁ s₁ t₁ k = faces r₂ s₂ t₂ k) := by
  rw [faces_eq d r₁ s₁ t₁ k hd₁, faces_eq d r₂ s₂ t₂ k hd₂]
  have h := rectangles_compared (d:=d) hr hr' hs hbal (hf₁.symm.trans hf₂) hk
  constructor
  · intro hlt
    exact add_lt_add_right (by exact_mod_cast h.1 hlt : (rect d k r₁ s₁ : ℤ) < rect d k r₂ s₂) _
  · intro hge
    rw [show rect d k r₁ s₁ = rect d k r₂ s₂ from h.2 hge]

end FelixFaces

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363686.main) := by
  intro h
  have he := (FelixFaces.exact_comparison (d:=12) (r₁:=2) (s₁:=6) (t₁:=4)
    (r₂:=3) (s₂:=4) (t₂:=5) (k:=10) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl (by decide)).2 (by decide)
  exact he.not_lt (h 12 2 6 4 3 4 5 10 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide))
