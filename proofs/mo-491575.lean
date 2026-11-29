import OMAStatements.S_mo_491575
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Character orthogonality and inclusion-exclusion for the complement. -/

namespace OMA.S_mo_491575

theorem dot_add_left {n : ℕ} (u v w : Fin n → ZMod 2) :
    dot (u+v) w = dot u w + dot v w := by
  simp [dot, add_mul, Finset.sum_add_distrib]

theorem signed_mod_two (u v : ZMod 2) :
    (-1:ℤ)^(u+v).val = (-1:ℤ)^u.val * (-1:ℤ)^v.val := by
  fin_cases u <;> fin_cases v <;> decide

theorem orthogonal {n : ℕ} (w : Fin n → ZMod 2) :
    (∑ ε : Fin n → ZMod 2, (-1:ℤ)^(dot ε w).val) = if w=0 then 2^n else 0 := by
  classical
  split_ifs with hw
  · subst w
    simp [dot, Fintype.card_pi]
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hwi : w i = 1 := by
    have all : ∀ a : ZMod 2, a ≠ 0 → a=1 := by decide
    exact all _ hi
  let u : Fin n → ZMod 2 := Pi.single i 1
  have hu : dot u w = 1 := by
    unfold dot u
    rw [Finset.sum_eq_single i]
    · simp [hwi]
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · simp
  let f : (Fin n → ZMod 2) → ℤ := fun ε => (-1:ℤ)^(dot ε w).val
  have eqsum : (∑ ε, f (u+ε)) = ∑ ε, f ε :=
    Fintype.sum_equiv (Equiv.addLeft u) _ _ (fun _ => rfl)
  have hf (ε) : f (u+ε) = -f ε := by
    simp [f, dot_add_left, signed_mod_two, hu, show (1 : ZMod 2).val = 1 by decide]
  simp only [hf, Finset.sum_neg_distrib] at eqsum
  change (∑ ε, f ε) = 0
  omega

def T {n : ℕ} (A : Finset (Fin n → ZMod 2)) : ℤ :=
  ∑ x ∈ A, ∑ y ∈ A, if x+y∈A then 1 else 0

theorem sum_zero_iff {n : ℕ} (x y z : Fin n → ZMod 2) :
    x+y+z=0 ↔ z=x+y := by
  have hd (a : Fin n → ZMod 2) : a+a=0 := by
    ext i
    change a i + a i=0
    exact (by decide : ∀ t : ZMod 2, t+t=0) _
  constructor
  · intro h
    have h' := congrArg (·+z) h
    simpa only [add_assoc, hd, add_zero, zero_add] using h'.symm
  · rintro rfl
    exact hd _

theorem S_eq {n : ℕ} (A : Finset (Fin n → ZMod 2)) : S A = 2^n * T A := by
  classical
  unfold S T
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := A)]
  simp_rw [orthogonal, sum_zero_iff]
  simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero]
  simp

def indicator {n : ℕ} (A : Finset (Fin n → ZMod 2)) (v : Fin n → ZMod 2) : ℤ :=
  if v∈A then 1 else 0

theorem sum_indicator {n : ℕ} (A : Finset (Fin n → ZMod 2)) (g : (Fin n → ZMod 2) → ℤ) :
    (∑ x ∈ A, g x) = ∑ x, indicator A x * g x := by
  simp only [indicator, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  simp

theorem T_indicator {n : ℕ} (A : Finset (Fin n → ZMod 2)) :
    T A = ∑ x, ∑ y, indicator A x * indicator A y * indicator A (x+y) := by
  classical
  change (∑ x ∈ A, ∑ y ∈ A, indicator A (x+y)) = _
  rw [sum_indicator]
  simp_rw [sum_indicator A (fun y => indicator A (_ + y)), Finset.mul_sum, mul_assoc]

theorem complement_identity {n : ℕ} (A : Finset (Fin n → ZMod 2)) :
    let N : ℤ := 2^n
    let B := Aᶜ
    T A = N^2-3*N*(B.card:ℤ)+3*(B.card:ℤ)^2 - T B := by
  classical
  let f := indicator Aᶜ
  let N : ℤ := 2^n
  let k : ℤ := Aᶜ.card
  have hw (x) : indicator A x = 1-f x := by
    by_cases hx : x∈A <;> simp [f, indicator, hx]
  have hf : (∑ x, f x) = k := by
    simpa [f, k] using (sum_indicator Aᶜ (fun _ => 1)).symm
  have hn : (Fintype.card (Fin n → ZMod 2) : ℤ) = N := by simp [N, Fintype.card_pi]
  have hs (x) : (∑ y, f (x+y)) = k := by
    rw [← hf]
    exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
  have hz : (∑ x, ∑ y, f y * f (x+y)) = k^2 := by
    rw [Finset.sum_comm]
    calc
      (∑ y, ∑ x, f y * f (x + y)) = ∑ y, f y * k := by
        apply Finset.sum_congr rfl
        intro y _
        rw [← Finset.mul_sum]
        simp_rw [add_comm _ y]
        rw [hs]
      _ = k^2 := by rw [← Finset.sum_mul, hf, pow_two]
  have hp (x y) : (1-f x)*(1-f y)*(1-f (x+y)) =
      1-f x-f y-f (x+y)+f x*f y+f x*f (x+y)+f y*f (x+y)-f x*f y*f (x+y) := by ring
  change T A = N ^ 2 - 3*N*k + 3*k^2 - T Aᶜ
  rw [T_indicator A, T_indicator Aᶜ]
  change _ = N ^ 2 - 3*N*k + 3*k^2 - ∑ x, ∑ y, f x*f y*f (x+y)
  simp_rw [hw, hp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hz]
  simp only [Finset.sum_sub_distrib]
  simp only [← Finset.mul_sum, hf, hs, ← Finset.sum_mul, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, hn, mul_one]
  ring


theorem of_extremal
    (bound : ∀ (n : ℕ) (B : Finset (Fin n → ZMod 2)), 0 < B.card → B.card < 2^n →
      B.card ≤ 2^(n-1) →
      T B ≤ (2^Nat.log 2 B.card : ℤ)^2 + 3*((B.card:ℤ)-(2^Nat.log 2 B.card:ℤ))^2)
    (n : ℕ) (A : Finset (Fin n → ZMod 2)) (hlo : 2^(n-1) < A.card) (hhi : A.card < 2^n) :
    (2^n : ℤ) * ((2^n : ℤ) - L n A.card) *
      (3*(A.card : ℤ) - 2^(n+1) + L n A.card) ≤ S A := by
  classical
  let B := Aᶜ
  have hsize : B.card + A.card = 2^n := by simp [B, Fintype.card_pi]
  have hpos : 0 < B.card := by omega
  have hapos : 0 < A.card := by
    exact (pow_pos (by decide) _).trans hlo
  have hsmall : B.card < 2^n := by omega
  have hhalf : B.card ≤ 2^(n-1) := by
    cases n with
    | zero => simp at hlo hhi; omega
    | succ m =>
      simp only [Nat.add_sub_cancel, pow_succ] at hlo hsize ⊢
      omega
  have hb := bound n B hpos hsmall hhalf
  have hc := complement_identity A
  change T A = (2^n : ℤ)^2 - 3*2^n*B.card + 3*(B.card:ℤ)^2 - T B at hc
  have hcast : (B.card : ℤ) + A.card = 2^n := by exact_mod_cast hsize
  have hsub : 2^n-A.card=B.card := by omega
  have hL : (L n A.card : ℤ) = 2 * 2^Nat.log 2 B.card := by
    simp [L, hsub, pow_add]
  rw [S_eq, hL, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [pow_succ]
  have hA : (A.card:ℤ) = 2^n-(B.card:ℤ) := by omega
  rw [hA, hc]
  linarith only [hb]

end OMA.S_mo_491575

/-! Binary numbering of the cube and cardinalities of its initial intervals. -/

namespace OMA.S_mo_491575

def code : (n : ℕ) → (Fin n → ZMod 2) → ℕ
  | 0, _ => 0
  | n+1, x => 2 * code n (Fin.tail x) + (x 0).val

theorem code_lt (n : ℕ) (x : Fin n → ZMod 2) : code n x < 2^n := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    have h := ih (Fin.tail x)
    have h0 := (x 0).val_lt
    rw [code, pow_succ]
    omega

theorem code_injective (n : ℕ) : Function.Injective (code n) := by
  induction n with
  | zero => intro a b _; exact Subsingleton.elim _ _
  | succ n ih =>
    intro a b h
    change 2*code n (Fin.tail a) + (a 0).val = 2*code n (Fin.tail b) + (b 0).val at h
    have ha := (a 0).val_lt
    have hb := (b 0).val_lt
    have h0 : a 0 = b 0 := ZMod.val_injective _ (by omega)
    have htail : Fin.tail a = Fin.tail b := ih (by omega)
    funext i
    exact Fin.cases h0 (fun j => congrFun htail j) i

def initial (n b : ℕ) : Finset (Fin n → ZMod 2) :=
  Finset.univ.filter (fun x => code n x < b)

theorem card_initial (n b : ℕ) (hb : b ≤ 2^n) : (initial n b).card = b := by
  classical
  let f : (Fin n → ZMod 2) → Fin (2 ^ n) := fun x => ⟨code n x, code_lt n x⟩
  have hs : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).2
    exact ⟨fun _ _ h => code_injective n (congrArg Fin.val h), by simp [Fintype.card_pi]⟩
  have himg : (initial n b).image (code n) = Finset.range b := by
    ext i
    simp only [Finset.mem_image, Finset.mem_range, initial, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x,hx,rfl⟩; exact hx
    · intro hi
      obtain ⟨x, hx⟩ := hs.2 ⟨i,hi.trans_le hb⟩
      have he : code n x = i := congrArg Fin.val hx
      exact ⟨x, he ▸ hi, he⟩
  rw [← Finset.card_image_of_injective _ (code_injective n), himg, Finset.card_range]

end OMA.S_mo_491575

/-! Count triples in the largest dyadic subgroup and its partially occupied coset. -/

namespace OMA.S_mo_491575

theorem code_zero (n : ℕ) : code n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 2 * code n 0 + (0 : ZMod 2).val = 0
    simp [ih]

theorem code_lt_step (n d : ℕ) (x : Fin (n+1) → ZMod 2) :
    code (n+1) x < 2^(d+1) ↔ code n (Fin.tail x) < 2^d := by
  rw [code, pow_succ]
  have h := (x 0).val_lt
  omega

theorem dyadic_sum (n : ℕ) (s : ℕ) (x y : Fin n → ZMod 2)
    (hx : code n x < 2^(s+1)) (hy : code n y < 2^(s+1)) :
    code n (x+y) < 2^(s+1) ∧
    (code n (x+y) < 2^s ↔ (code n x < 2^s ↔ code n y < 2^s)) := by
  induction n generalizing s with
  | zero => simp [code]
  | succ n ih =>
    cases s with
    | zero =>
      have hx0 : code n (Fin.tail x) = 0 := by
        have := (code_lt_step n 0 x).mp hx
        omega
      have hy0 : code n (Fin.tail y) = 0 := by
        have := (code_lt_step n 0 y).mp hy
        omega
      have htx : Fin.tail x = 0 := code_injective n (hx0.trans (code_zero n).symm)
      have hty : Fin.tail y = 0 := code_injective n (hy0.trans (code_zero n).symm)
      have htxy : Fin.tail (x+y) = 0 := by
        change Fin.tail x + Fin.tail y = 0
        rw [htx, hty, add_zero]
      simp only [code, htx, hty, htxy, code_zero, Nat.mul_zero, zero_add, Pi.add_apply]
      exact (by decide : ∀ a b : ZMod 2, (a+b).val < 2^(0+1) ∧
        ((a+b).val < 2^0 ↔ (a.val < 2^0 ↔ b.val < 2^0))) _ _
    | succ s =>
      simp only [code_lt_step] at hx hy ⊢
      exact ih s (Fin.tail x) (Fin.tail y) hx hy

def tri {n : ℕ} (A B C : Finset (Fin n → ZMod 2)) : ℤ :=
  ∑ x ∈ A, ∑ y ∈ B, indicator C (x+y)

theorem tri_swap12 {n : ℕ} (A B C : Finset (Fin n → ZMod 2)) :
    tri A B C = tri B A C := by
  classical
  unfold tri
  rw [Finset.sum_comm]
  simp only [add_comm]

theorem tri_swap13 {n : ℕ} (A B C : Finset (Fin n → ZMod 2)) :
    tri A B C = tri C B A := by
  classical
  unfold tri
  rw [Finset.sum_comm, Finset.sum_comm (s := C)]
  apply Finset.sum_congr rfl
  intro y _
  rw [sum_indicator, sum_indicator C]
  apply Fintype.sum_equiv (Equiv.addRight y)
  intro x
  have h2 : y+y=0 := by simpa using (sum_zero_iff 0 y y).mpr (by simp)
  simp [add_assoc, h2, mul_comm]

theorem tri_union1 {n : ℕ} {A D : Finset (Fin n → ZMod 2)}
    (h : Disjoint A D) (B C) : tri (A∪D) B C = tri A B C + tri D B C := Finset.sum_union h
theorem tri_union2 {n : ℕ} {A D : Finset (Fin n → ZMod 2)}
    (h : Disjoint A D) (B C) : tri B (A∪D) C = tri B A C + tri B D C := by
  rw [tri_swap12 B _, tri_union1 h, tri_swap12 A B, tri_swap12 D B]
theorem tri_union3 {n : ℕ} {A D : Finset (Fin n → ZMod 2)}
    (h : Disjoint A D) (B C) : tri B C (A∪D) = tri B C A + tri B C D := by
  rw [tri_swap13 B C _, tri_union1 h, tri_swap13 A C B, tri_swap13 D C B]

theorem tri_yes {n : ℕ} {A B C : Finset (Fin n → ZMod 2)}
    (h : ∀ x ∈ A, ∀ y ∈ B, x+y∈C) : tri A B C = A.card * (B.card:ℤ) := by
  calc
    _ = ∑ _x ∈ A, ∑ _y ∈ B, (1:ℤ) := Finset.sum_congr rfl fun x hx =>
      Finset.sum_congr rfl fun y hy => if_pos (h x hx y hy)
    _ = _ := by simp
theorem tri_no {n : ℕ} {A B C : Finset (Fin n → ZMod 2)}
    (h : ∀ x ∈ A, ∀ y ∈ B, x+y∉C) : tri A B C = 0 := by
  calc
    _ = ∑ _x ∈ A, ∑ _y ∈ B, (0:ℤ) := Finset.sum_congr rfl fun x hx =>
      Finset.sum_congr rfl fun y hy => if_neg (h x hx y hy)
    _ = _ := by simp

theorem count_initial (n b : ℕ) (hb : 0<b) (hn : b≤2^n) :
    T (initial n b) = (2^Nat.log 2 b : ℤ)^2 + 3*((b:ℤ)-(2^Nat.log 2 b:ℤ))^2 := by
  classical
  let s := Nat.log 2 b
  let P := 2^s
  have hp : P ≤ b := Nat.pow_log_le_self 2 (by omega)
  have hhi : b < 2^(s+1) := Nat.lt_pow_succ_log_self (by decide) b
  let I := initial n b
  let K := initial n P
  let D := I \ K
  have hK (x : Fin n → ZMod 2) : x∈K ↔ code n x < P := by simp [K, initial]
  have hI (x : Fin n → ZMod 2) : x∈I ↔ code n x < b := by simp [I, initial]
  have sub : K ⊆ I := fun x hx => (hI _).mpr (((hK _).mp hx).trans_le hp)
  have hd : Disjoint K D := Finset.disjoint_sdiff
  have he : K∪D=I := by ext x; simp [D]; tauto
  have hKc : K.card=P := card_initial n P (hp.trans hn)
  have hIc : I.card=b := card_initial n b hn
  have hDc : (D.card:ℤ) = (b:ℤ) - (P:ℤ) := by
    have h := Finset.card_union_of_disjoint hd
    rw [he, hIc, hKc] at h
    omega
  have dich {x y : Fin n → ZMod 2} (hx : x∈I) (hy : y∈I) :
      x+y∈K ↔ (x∈K ↔ y∈K) :=
    (hK _).trans ((dyadic_sum n s x y (((hI x).mp hx).trans hhi) (((hI y).mp hy).trans hhi)).2.trans
      (iff_congr (hK x).symm (hK y).symm))
  have hii : tri K K K = K.card * (K.card:ℤ) :=
    tri_yes (fun x hx y hy => (dich (sub hx) (sub hy)).2 ⟨fun _=>hy,fun _=>hx⟩)
  have hKKD : tri K K D = 0 := tri_no (fun x hx y hy h =>
    (Finset.mem_sdiff.mp h).2 ((dich (sub hx) (sub hy)).2 ⟨fun _=>hy,fun _=>hx⟩))
  have hDDK : tri D D K = D.card * (D.card:ℤ) := tri_yes (by
    intro x hx y hy
    obtain ⟨hxi,hxk⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hyi,hyk⟩ := Finset.mem_sdiff.mp hy
    exact (dich hxi hyi).2 (by tauto))
  have hDDD : tri D D D = 0 := tri_no (by
    intro x hx y hy h
    obtain ⟨hxi,hxk⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hyi,hyk⟩ := Finset.mem_sdiff.mp hy
    exact (Finset.mem_sdiff.mp h).2 ((dich hxi hyi).2 (by tauto)))
  have hDKK : tri D K K = 0 := (tri_swap13 D K K).trans hKKD
  have hKDK : tri K D K = 0 := (tri_swap12 K D K).trans hDKK
  have hKDD : tri K D D = D.card * (D.card:ℤ) := (tri_swap13 K D D).trans hDDK
  have hDKD : tri D K D = D.card * (D.card:ℤ) := (tri_swap12 D K D).trans hKDD
  change tri I I I = _
  rw [← he]
  simp only [tri_union1 hd, tri_union2 hd, tri_union3 hd, hii, hKKD, hDDK, hDDD,
    hDKK, hKDK, hKDD, hDKD, hDc, hKc]
  simp only [P, s, Nat.cast_pow, Nat.cast_ofNat]
  ring

end OMA.S_mo_491575

/-! Sort along two-point fibers and minimize the sum of binary coordinates. -/

namespace OMA.S_mo_491575
open Finset
open scoped BigOperators
noncomputable section
open scoped Classical

private def J {G : Type*} [Add G] [DecidableEq G] (A B C : Finset G) : ℤ :=
  ∑ x ∈ A, ∑ y ∈ B, if x+y∈C then 1 else 0

private def sorted (A : Finset (ZMod 2)) : Finset (ZMod 2) :=
  if A.card = 1 then {0} else A

private theorem sorted_counts : ∀ A : Finset (ZMod 2), (sorted A).card = A.card := by decide

private theorem sorted_improves :
    ∀ A B C : Finset (ZMod 2), J A B C ≤ J (sorted A) (sorted B) (sorted C) := by decide

private def coords {n : ℕ} (i : Fin n) (d : Fin n → ZMod 2) :
    (Fin n → ZMod 2) ≃+ (({j : Fin n // j ≠ i} → ZMod 2) × ZMod 2) where
  toFun x := (fun j => x j.val - x i * d j.val, x i)
  invFun p := fun j => if h : j = i then p.2 else p.1 ⟨j,h⟩ + p.2*d j
  left_inv x := by
    funext j
    dsimp only
    split_ifs with h <;> simp_all
  right_inv p := by
    apply Prod.ext
    · ext j
      simp [j.property]
    · simp
  map_add' x y := by
    apply Prod.ext
    · ext j; simp; ring
    · rfl

private theorem coords_pair {n : ℕ} (i : Fin n) (d : Fin n → ZMod 2) (hi : d i = 1)
    (u : {j : Fin n // j ≠ i} → ZMod 2) :
    (coords i d).symm (u, 1) = (coords i d).symm (u, 0) + d := by
  ext j
  by_cases h : j = i <;> simp [coords,h,hi]

private def classset {H : Type*} [DecidableEq H] (A : Finset (H × ZMod 2)) (h : H) :=
  Finset.univ.filter (fun b => (h,b) ∈ A)

private def assemble {H : Type*} [Fintype H] [DecidableEq H]
    (V : H → Finset (ZMod 2)) : Finset (H × ZMod 2) :=
  Finset.univ.biUnion fun h => (V h).image (Prod.mk h)

private theorem mem_assemble {H : Type*} [Fintype H] [DecidableEq H]
    (V : H → Finset (ZMod 2)) (v : H × ZMod 2) : v ∈ assemble V ↔ v.2 ∈ V v.1 := by
  rcases v with ⟨x,y⟩
  simp [assemble]

private theorem assemble_classset {H : Type*} [Fintype H] [DecidableEq H]
    (A : Finset (H × ZMod 2)) : assemble (classset A) = A := by
  ext p
  simp [mem_assemble,classset]

private theorem sum_assemble {H M : Type*} [Fintype H] [DecidableEq H] [AddCommMonoid M]
    (V : H → Finset (ZMod 2)) (f : H × ZMod 2 → M) :
    ∑ p ∈ assemble V, f p = ∑ h, ∑ b ∈ V h, f (h,b) := by
  unfold assemble
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro h _
    apply Finset.sum_image
    exact (Prod.mk_right_injective h).injOn
  · intro x _ y _ hxy
    apply Finset.disjoint_left.mpr
    rintro p hp hq
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨_,_,he⟩ := Finset.mem_image.mp hq
    exact hxy (congrArg Prod.fst he.symm)

private theorem triple_assemble {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (V : H → Finset (ZMod 2)) :
    J (assemble V) (assemble V) (assemble V) =
      ∑ u : H, ∑ v : H, J (V u) (V v) (V (u+v)) := by
  simp only [J]
  rw [sum_assemble]
  apply Finset.sum_congr rfl
  intro u hu
  simp_rw [sum_assemble,mem_assemble,Prod.fst_add,Prod.snd_add]
  rw [Finset.sum_comm]

private theorem triple_sorted {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (V : H → Finset (ZMod 2)) :
    J (assemble V) (assemble V) (assemble V) ≤
      J (assemble (sorted ∘ V)) (assemble (sorted ∘ V)) (assemble (sorted ∘ V)) := by
  simp only [triple_assemble]
  exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => sorted_improves _ _ _

private theorem triple_equiv {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    (e : G ≃+ H) (A : Finset G) :
    J (A.map e.toEquiv.toEmbedding) (A.map e.toEquiv.toEmbedding) (A.map e.toEquiv.toEmbedding) = J A A A := by
  simp only [J,Finset.sum_map,Equiv.toEmbedding_apply]
  simp

private theorem direction {n : ℕ} (x y : Fin n → ZMod 2) (h : code n x < code n y) :
    ∃ i, x i = 0 ∧ (y-x) i = 1 ∧
      ∀ u : Fin n → ZMod 2, u i = 0 → code n u < code n (u+(y-x)) := by
  induction n with
  | zero => simp [code] at h
  | succ n ih =>
    change 2*code n (Fin.tail x) + (x 0).val < 2*code n (Fin.tail y) + (y 0).val at h
    have x0 := (x 0).val_lt
    have y0 := (y 0).val_lt
    by_cases ht : code n (Fin.tail x) < code n (Fin.tail y)
    · obtain ⟨i,hx,hd,hi⟩ := ih (Fin.tail x) (Fin.tail y) ht
      refine ⟨i.succ,hx,hd,?_⟩
      intro u hu
      have hc := hi (Fin.tail u) hu
      change code n (Fin.tail u) < code n (Fin.tail (u+(y-x))) at hc
      have u0 := (u 0).val_lt
      have v0 := ((u+(y-x)) 0).val_lt
      simp only [code]
      omega
    · have htail : Fin.tail x = Fin.tail y := code_injective n (by omega)
      have hx : x 0 = 0 := ZMod.val_injective _ (by simpa using (show (x 0).val = 0 by omega))
      have hy : y 0 = 1 := ZMod.val_injective _ (by change (y 0).val = 1; omega)
      refine ⟨0,hx,by simp [hx,hy],?_⟩
      intro u hu
      have hu' : Fin.tail (u+(y-x)) = Fin.tail u := by
        ext j
        change u j.succ + (Fin.tail y j - Fin.tail x j) = u j.succ
        rw [htail]; simp
      simp [code,hu',hu,hx,hy]

private theorem bin_cases (b : ZMod 2) : b=0 ∨ b=1 := (by decide : ∀ z : ZMod 2, z=0 ∨ z=1) b

private theorem fiber_weight_le (f : ZMod 2 → ℕ) (hf : f 0 < f 1) (A : Finset (ZMod 2)) :
    ∑ z ∈ sorted A, f z ≤ ∑ z ∈ A, f z := by
  by_cases h : A.card=1
  · obtain ⟨b,hb⟩ := Finset.card_eq_one.mp h
    rw [sorted,if_pos h,hb]
    rcases bin_cases b with rfl|rfl
    · simp
    · simpa using hf.le
  · simp [sorted,h]

private theorem fiber_weight_lt (f : ZMod 2 → ℕ) (hf : f 0 < f 1) (A : Finset (ZMod 2))
    (h0 : 0 ∉ A) (h1 : 1 ∈ A) : ∑ z ∈ sorted A, f z < ∑ z ∈ A, f z := by
  have ha : A = {1} := by
    ext z
    rcases bin_cases z with rfl|rfl <;> simp [h0,h1]
  simpa [ha,sorted] using hf
private theorem better {n : ℕ} (A : Finset (Fin n → ZMod 2)) (x y : Fin n → ZMod 2)
    (hx : x ∉ A) (hy : y ∈ A) (hxy : code n x < code n y) :
    ∃ C : Finset (Fin n → ZMod 2), C.card = A.card ∧ T A ≤ T C ∧
      (∑ z ∈ C, code n z) < ∑ z ∈ A, code n z := by
  let d := y-x
  obtain ⟨i,hix,hid,hor⟩ := direction x y hxy
  let e := coords i d
  let U := A.map e.toEquiv.toEmbedding
  let V := classset U
  let p := (e x).1
  have h0 : e.symm (p,0) = x := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact Prod.ext rfl hix.symm
  have h1 : e.symm (p,1) = y := by
    rw [coords_pair i d hid, h0]
    simp [d,add_comm x]
  have hori (w : {j : Fin n // j≠i} → ZMod 2) :
      code n (e.symm (w,0)) < code n (e.symm (w,1)) := by
    rw [coords_pair i d hid]
    exact hor _ (by simp [e,coords])
  have hU : assemble V = U := assemble_classset U
  have hre : (assemble V).map e.symm.toEquiv.toEmbedding = A := by
    rw [hU]; ext z; simp [U]
  let V' := sorted ∘ V
  let C := (assemble V').map e.symm.toEquiv.toEmbedding
  have hcard (F : ({j : Fin n // j≠i} → ZMod 2) → Finset (ZMod 2)) :
      (assemble F).card = ∑ w, (F w).card := by
    simpa using (sum_assemble F (fun _ => (1:ℕ)))
  refine ⟨C,?_,?_,?_⟩
  · calc
      C.card = ∑ w, (V' w).card := by simp only [C,Finset.card_map,hcard]
      _ = ∑ w, (V w).card := by simp [V',sorted_counts]
      _ = A.card := by rw [← hcard, hU]; simp [U]
  · change J A A A ≤ J C C C
    calc
      _ = J U U U := (triple_equiv e A).symm
      _ ≤ J (assemble V') (assemble V') (assemble V') := by
        rw [← hU]
        exact triple_sorted V
      _ = _ := (triple_equiv e.symm (assemble V')).symm
  · have hsum (F : ({j : Fin n // j≠i} → ZMod 2) → Finset (ZMod 2)) :
        ∑ z ∈ (assemble F).map e.symm.toEquiv.toEmbedding, code n z =
        ∑ w, ∑ b ∈ F w, code n (e.symm (w,b)) := by
      rw [Finset.sum_map, sum_assemble]; rfl
    change (∑ z ∈ (assemble V').map e.symm.toEquiv.toEmbedding, code n z) < _
    rw [← hre, hsum,hsum]
    apply Finset.sum_lt_sum (fun w _ => fiber_weight_le _ (hori w) (V w))
    refine ⟨p,Finset.mem_univ _,fiber_weight_lt _ (hori p) (V p) ?_ ?_⟩
    · intro hz
      have hu := (Finset.mem_filter.mp hz).2
      obtain ⟨v,hv,he⟩ := Finset.mem_map.mp hu
      have hvx : v=x := by
        rw [← h0, ← he]; simp
      exact hx (hvx ▸ hv)
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,Finset.mem_map.mpr ⟨y,hy,?_⟩⟩
      rw [← h1]; exact e.apply_symm_apply _

theorem T_le_initial {n : ℕ} (A : Finset (Fin n → ZMod 2)) :
    T A ≤ T (initial n A.card) := by
  classical
  let candidates := Finset.univ.filter (fun B : Finset (Fin n → ZMod 2) => B.card=A.card ∧ T A ≤ T B)
  have ha : A ∈ candidates := by simp [candidates]
  obtain ⟨B,hb,hmin⟩ := Finset.exists_min_image candidates (fun B => ∑ z ∈ B, code n z) ⟨A,ha⟩
  obtain ⟨hs,ht⟩ := (Finset.mem_filter.mp hb).2
  have hbound : A.card ≤ 2^n := by simpa [Fintype.card_pi] using A.card_le_univ
  let I := initial n A.card
  have hcard : I.card = B.card := (card_initial n A.card hbound).trans hs.symm
  suffices B=I by simpa only [this] using ht
  by_contra hdiff
  have hnosub : ¬ B ⊆ I := fun h => hdiff (Finset.eq_of_subset_of_card_le h hcard.le)
  have hnosub' : ¬ I ⊆ B := fun h => hdiff (Finset.eq_of_subset_of_card_le h hcard.symm.le).symm
  obtain ⟨y,hy,hyI⟩ := Finset.not_subset.mp hnosub
  obtain ⟨x,hxI,hx⟩ := Finset.not_subset.mp hnosub'
  have hxy : code n x < code n y := by
    have h₁ : code n x < A.card := (Finset.mem_filter.mp hxI).2
    have h₂ : ¬ code n y < A.card := fun h => hyI (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    omega
  obtain ⟨C,hc,htc,hlt⟩ := better B x y hx hy hxy
  exact (not_lt_of_ge (hmin C (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc.trans hs,ht.trans htc⟩))) hlt

end
end OMA.S_mo_491575

open OMA.S_mo_491575

theorem OMA.solution : type_of% @OMA.S_mo_491575.main := by
  apply of_extremal
  intro n B hpos hcard _
  exact (T_le_initial B).trans_eq (count_initial n B.card hpos hcard.le)
