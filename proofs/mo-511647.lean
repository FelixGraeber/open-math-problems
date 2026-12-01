import OMAStatements.S_mo_511647

open Finset Matrix
open scoped Sym2
namespace FelixCycle

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def unitAt (r : Sym2 ι) (x y : ι) : ℤ := if s(x,y)=r then 1 else 0

def bi (r : Sym2 ι) (v w : ι → ℤ) : ℤ :=
  ∑ x, ∑ y, v x * w y * unitAt r x y

theorem bi_comm (r : Sym2 ι) (v w : ι → ℤ) : bi r v w = bi r w v := by
  unfold bi
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [mul_comm (v b), unitAt, Sym2.eq_swap (a := b) (b := a)]
  rfl

def sq (M : Matrix ι ι ℤ) : Matrix (Sym2 ι) (Sym2 ι) ℤ :=
  fun r => Sym2.lift ⟨fun p q => bi r (M · p) (M · q), fun _ _ => bi_comm ..⟩

@[simp] theorem sq_pair (M : Matrix ι ι ℤ) (r : Sym2 ι) (p q : ι) :
    sq M r s(p,q) = bi r (M · p) (M · q) := rfl

theorem lift_sum (r : Sym2 ι) (M : Matrix ι ι ℤ) (x y : ι) :
    (∑ h : Sym2 ι, sq M r h * unitAt h x y) = sq M r s(x,y) := by
  simp [unitAt]

private theorem swap_three {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℤ) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]

private theorem swap_four {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℤ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  simp_rw [swap_three (fun b c d => f _ b c d)]
  rw [swap_three]

@[simp] theorem sq_mul (M N : Matrix ι ι ℤ) : sq (M*N) = sq M * sq N := by
  ext r s
  induction s using Sym2.inductionOn with
  | _ a b =>
    rw [Matrix.mul_apply, sq_pair]
    simp only [sq_pair, bi, Matrix.mul_apply, mul_sum, sum_mul]
    rw [swap_three (fun h x y => sq M r h * (N x a * N y b * unitAt h x y))]
    rw [swap_four]
    conv_lhs => rw [sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    conv_rhs =>
      arg 2
      ext h
      rw [show sq M r h * (N x a * N y b * unitAt h x y) =
        (N x a * N y b) * (sq M r h * unitAt h x y) by ring]
    rw [← mul_sum, lift_sum, sq_pair, bi]
    simp only [mul_sum]
    congr 1 with u
    congr 1 with v
    ring

@[simp] theorem sq_one : sq (1 : Matrix ι ι ℤ) = 1 := by
  ext r s
  induction s using Sym2.inductionOn with
  | _ p q =>
    rw [sq_pair, bi]
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero]
    simp [unitAt, eq_comm]

end FelixCycle


open Finset Matrix
namespace FelixCycle

abbrev Ix (m : ℕ) := Fin (m+1)
def pred0 {m} (j : Ix m) : Ix m := ⟨j.val-1, by omega⟩
def succ0 {m} (j : Ix m) : Ix m := ⟨min (j.val+1) m, by omega⟩
def down {m} (j : Ix m) : Ix m := if j=0 then Fin.last m else pred0 j
def δ {ι : Type*} [DecidableEq ι] (i j : ι) : ℤ := if i=j then 1 else 0
def trans (m : ℕ) : Matrix (Ix m) (Ix m) ℤ := fun i j =>
  δ i (pred0 j) - if j=0 then 0 else δ i (Fin.last m)
def basis (m : ℕ) : Matrix (Ix m) (Ix m) ℤ := fun i j =>
  δ i j - if j=Fin.last m then 0 else δ i (succ0 j)
def invBasis (m : ℕ) : Matrix (Ix m) (Ix m) ℤ := fun i j => if j ≤ i then 1 else 0
def perm {ι : Type*} [DecidableEq ι] (f : ι → ι) : Matrix ι ι ℤ := fun i j => δ i (f j)

private theorem times_basis (m : ℕ) (M : Matrix (Ix m) (Ix m) ℤ) (i j : Ix m) :
    (M * basis m) i j = M i j - if j=Fin.last m then 0 else M i (succ0 j) := by
  by_cases h : j=Fin.last m <;> simp [Matrix.mul_apply, basis, δ, h, mul_sub, sum_sub_distrib, mul_ite]

theorem inv_basis (m : ℕ) : invBasis m * basis m = 1 := by
  ext i j
  rw [times_basis, Matrix.one_apply]
  simp only [invBasis]
  simp only [Fin.ext_iff, Fin.le_def, succ0, Fin.val_last]
  split_ifs <;> omega

theorem basis_inv (m : ℕ) : basis m * invBasis m = 1 := by
  simpa only [mul_eq_one_comm] using inv_basis m

private theorem times_perm {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ)
    (f : ι → ι) (i j : ι) : (M * perm f) i j = M i (f j) := by
  simp [Matrix.mul_apply, perm, δ, mul_ite]

theorem intertwines (m : ℕ) : trans m * basis m = basis m * perm down := by
  ext i j
  rw [times_basis, times_perm]
  simp only [trans, basis, down, δ]
  by_cases hj : j=0 <;> simp only [hj, if_true, if_false] <;>
    simp only [Fin.ext_iff, pred0, succ0, Fin.val_last, Fin.val_mk, Fin.val_zero] at * <;>
    split_ifs <;> omega

end FelixCycle

open Finset Matrix
open scoped Sym2
namespace FelixCycle

def column {m} (r : Sym2 (Ix m)) (p q : Ix m) : ℤ :=
  unitAt r (pred0 p) (pred0 q) -
    (if q=0 then 0 else unitAt r (pred0 p) (Fin.last m)) -
    (if p=0 then 0 else unitAt r (Fin.last m) (pred0 q)) +
    (if p=0 ∨ q=0 then 0 else unitAt r (Fin.last m) (Fin.last m))

theorem unit_swap {ι : Type*} [DecidableEq ι] (r : Sym2 ι) (i j : ι) :
    unitAt r i j = unitAt r j i := by rw [unitAt, Sym2.eq_swap (a:=i) (b:=j)]; rfl

theorem column_swap {m} (r : Sym2 (Ix m)) (p q : Ix m) :
    column r p q = column r q p := by
  simp only [column]
  rw [unit_swap r (pred0 p) (pred0 q), unit_swap r (Fin.last m) (pred0 p),
    unit_swap r (pred0 q) (Fin.last m)]
  simp only [or_comm (a := p=0)]
  ring

def original (m : ℕ) : Matrix (Sym2 (Ix m)) (Sym2 (Ix m)) ℤ := fun r =>
  Sym2.lift ⟨column r, column_swap r⟩

theorem bi_delta {ι : Type*} [Fintype ι] [DecidableEq ι] (r : Sym2 ι) (p q : ι) :
    bi r (fun i => δ i p) (fun i => δ i q) = unitAt r p q := by
  simp only [bi, δ, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp

theorem bi_sub_left {ι : Type*} [Fintype ι] [DecidableEq ι] (r : Sym2 ι) (v w t : ι → ℤ) :
    bi r (fun i => v i - w i) t = bi r v t - bi r w t := by simp [bi, sub_mul, sum_sub_distrib]

theorem bi_sub_right {ι : Type*} [Fintype ι] [DecidableEq ι] (r : Sym2 ι) (v w t : ι → ℤ) :
    bi r v (fun i => w i - t i) = bi r v w - bi r v t := by
  rw [bi_comm, bi_sub_left, bi_comm r w, bi_comm r t]

theorem original_eq (m : ℕ) : original m = sq (trans m) := by
  ext r s
  induction s using Sym2.inductionOn with
  | _ p q =>
    change column r p q = bi r _ _
    by_cases hp : p=0 <;> by_cases hq : q=0 <;>
      simp [column, trans, hp, hq, bi_sub_left, bi_sub_right, bi_delta]
    ring

end FelixCycle

open Finset Matrix
open scoped Sym2
namespace FelixCycle

@[simp] theorem sq_perm {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ι) :
    sq (perm f) = perm (Sym2.map f) := by
  ext r s
  induction s using Sym2.inductionOn with
  | _ p q =>
    rw [sq_pair]
    change bi r (fun i => δ i (f p)) (fun i => δ i (f q)) = _
    rw [bi_delta]
    simp only [unitAt, perm, δ, Sym2.map_mk]
    split_ifs <;> grind

@[simp] theorem perm_comp {ι : Type*} [Fintype ι] [DecidableEq ι] (f g : ι → ι) :
    perm (f ∘ g) = perm f * perm g := by
  ext i j
  simp [perm, Matrix.mul_apply, δ, mul_ite]

@[simp] theorem perm_id {ι : Type*} [Fintype ι] [DecidableEq ι] :
    perm (id : ι → ι) = 1 := by ext i j; simp [perm, δ, Matrix.one_apply]

theorem conjugate (m : ℕ) : original m * sq (basis m) =
    sq (basis m) * perm (Sym2.map down) := by
  rw [original_eq, ← sq_mul, intertwines, sq_mul, sq_perm]

theorem unitsBasis (m : ℕ) : IsUnit (sq (basis m)) := by
  apply isUnit_iff_exists.mpr
  exact ⟨sq (invBasis m), by rw [← sq_mul, basis_inv, sq_one], by rw [← sq_mul, inv_basis, sq_one]⟩

end FelixCycle

open Finset Matrix
open scoped Sym2
namespace FelixCycle

section Centers
variable {R : Type*} [CommRing R]

def midpoint (h : R) (r : Sym2 R) : R :=
  Sym2.lift ⟨fun a b => (a+b)*h, fun _ _ => by dsimp; ring⟩ r
def shift (c : R) : Sym2 R → Sym2 R := Sym2.map (fun i => i+c)

theorem mid_shift {h : R} (hh : 2*h=1) (r : Sym2 R) (c : R) :
    midpoint h (shift c r) = midpoint h r + c := by
  induction r using Sym2.inductionOn with
  | _ a b =>
    change (a+c+(b+c))*h=(a+b)*h+c
    linear_combination c * hh

theorem shift_shift (r : Sym2 R) (a b : R) : shift a (shift b r) = shift (b+a) r := by
  induction r using Sym2.inductionOn with
  | _ x y => simp [shift, add_assoc]

@[simp] theorem shift_zero (r : Sym2 R) : shift 0 r = r := by
  induction r using Sym2.inductionOn with
  | _ x y => simp [shift]

def centeredEquiv (h : R) (hh : 2*h=1) :
    Sym2 R ≃ R × {r : Sym2 R // midpoint h r = 0} where
  toFun r := (midpoint h r, ⟨shift (-midpoint h r) r, by simp [mid_shift hh]⟩)
  invFun p := shift p.1 p.2
  left_inv r := by simp [shift_shift]
  right_inv := by
    rintro ⟨a,v,hv⟩
    ext
    · simp [mid_shift hh, hv]
    · simp [mid_shift hh, shift_shift, hv]

theorem centeredEquiv_shift (h : R) (hh : 2*h=1) (r : Sym2 R) (d : R) :
    centeredEquiv h hh (shift d r) =
      ((centeredEquiv h hh r).1+d, (centeredEquiv h hh r).2) := by
  apply Prod.ext
  · exact mid_shift hh r d
  · apply Subtype.ext
    change shift (-midpoint h (shift d r)) (shift d r) = shift (-midpoint h r) r
    rw [mid_shift hh, shift_shift]
    congr 1
    abel

end Centers

open Fin.CommRing

def half (l : ℕ) : Ix (2*l) := (l+1 : ℕ)
theorem half_spec (l : ℕ) : 2*half l = 1 := by
  have h : ((2*l+1 : ℕ) : Ix (2*l)) = 0 := by apply Fin.ext; simp
  push_cast at h
  unfold half
  push_cast
  linear_combination h

abbrev centered (l : ℕ) := {r : Sym2 (Ix (2*l)) // midpoint (half l) r = 0}
noncomputable def orbitEquiv (l : ℕ) : Sym2 (Ix (2*l)) ≃ (Ix (2*l) × centered l) :=
  centeredEquiv (half l) (half_spec l)

theorem down_eq (m : ℕ) (i : Ix m) : down i = i-1 := by
  by_cases hi : i=0
  · subst i; simp only [down, if_true, zero_sub]; exact (Fin.neg_last m ▸ neg_neg (Fin.last m)).symm
  · apply Fin.ext
    rw [Fin.val_sub_one_of_ne_zero hi]
    simp [down, hi, pred0]

theorem translates (l : ℕ) (r : Sym2 (Ix (2*l))) :
    orbitEquiv l (Sym2.map down r) =
      ((orbitEquiv l r).1-1, (orbitEquiv l r).2) := by
  have he : Sym2.map down r = shift (-1 : Ix (2*l)) r := by
    apply congrFun (congrArg Sym2.map ?_) r
    funext i
    exact (down_eq _ i).trans (sub_eq_add_neg ..)
  rw [he]
  simpa only [orbitEquiv, sub_eq_add_neg] using centeredEquiv_shift _ (half_spec l) r (-1)

theorem centered_card (l : ℕ) : Nat.card (centered l) = l+1 := by
  classical
  have hc := Nat.card_congr (orbitEquiv l)
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α:=Sym2 _), Sym2.card, Fintype.card_fin,
    Nat.card_fin, Nat.choose_two_right] at hc
  have ht : (2*l+1+1)*(2*l+1+1-1) = 2*((2*l+1)*(l+1)) := by
    rw [Nat.add_sub_cancel]
    ring
  rw [ht, Nat.mul_div_cancel_left _ (by decide)] at hc
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0<2*l+1) hc.symm

end FelixCycle

open Finset Matrix Polynomial
open scoped Polynomial
namespace FelixCycle

theorem cyclic_char (m : ℕ) :
    (perm (down : Ix m → Ix m)).charpoly = (X^(m+1)-1 : ℤ[X]) := by
  classical
  let M := (perm (down : Ix m → Ix m)).map (Int.castRingHom ℂ)
  have root (z : ℂ) (hz : z^(m+1)=1) : M.charpoly.IsRoot z := by
    let v (j : Ix m) := z ^ j.val
    have hMV (i : Ix m) : (M *ᵥ v) i = z * v i := by
      rw [Matrix.mulVec, dotProduct, sum_eq_single (finRotate (m+1) i)]
      · have hz' : v (finRotate (m+1) i) = z*v i := by
          by_cases hi : i = Fin.last m
          · subst i
            simp only [v, finRotate_last, Fin.val_zero, pow_zero, Fin.val_last]
            rw [← pow_succ', hz]
          · rw [show v (finRotate (m+1) i) = z^(i.val+1) by change z ^ (finRotate _ i).val = _; rw [coe_finRotate, if_neg hi], pow_succ']
        have h : down (finRotate (m+1) i) = i := by rw [down_eq, finRotate_apply, add_sub_cancel_right]
        have hM : M i (finRotate (m+1) i) = 1 := by
          change ((δ i (down (finRotate (m+1) i))) : ℂ) = _
          rw [h]; simp [δ]
        rw [hM, one_mul, hz']
      · intro j _ hj
        have hi : i ≠ down j := by
          intro h
          apply hj
          rw [finRotate_apply, h, down_eq, sub_add_cancel]
        simp [M, perm, δ, hi]
      · simp
    rw [Polynomial.IsRoot, Matrix.eval_charpoly]
    apply Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (v:=v) (i:=0)
    · ext i
      rw [sub_mulVec, Pi.sub_apply, hMV]
      simp [Matrix.scalar, mulVec_diagonal]
    · simp [v]
  have hdeg := Matrix.charpoly_monic M
  have h : M.charpoly = (X^(m+1)-1 : ℂ[X]) := by
    apply eq_of_monic_of_dvd_of_natDegree_le (by simpa using monic_X_pow_sub_C (1:ℂ) (by omega : m+1 ≠ 0)) hdeg
    · rw [X_pow_sub_one_eq_prod (by omega : 0 < m+1) (Complex.isPrimitiveRoot_exp (m+1) (by omega))]
      apply Finset.prod_dvd_of_coprime
      · intro a _ b _ hab
        exact pairwise_coprime_X_sub_C Function.injective_id hab
      · intro z hz
        exact dvd_iff_isRoot.mpr (root z ((mem_nthRootsFinset (by omega) _).mp hz))
    · rw [← C_1, natDegree_X_pow_sub_C]; simp
  apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  simpa only [M, Matrix.charpoly_map, Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one] using h

end FelixCycle

open Matrix Finset
open scoped Sym2
namespace FelixCycle

theorem perm_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ι) (k : ℕ) :
    (perm f)^k = perm (f^[k]) := by
  induction k with
  | zero => simp only [pow_zero, Function.iterate_zero, perm_id]
  | succ k ih => rw [pow_succ, ih, ← perm_comp]; rfl

theorem map_iter {ι : Type*} (f : ι → ι) (k : ℕ) :
    (Sym2.map f)^[k] = Sym2.map (f^[k]) := by
  induction k with
  | zero => simp [Sym2.map_id]
  | succ k ih => rw [Function.iterate_succ, ih, Function.iterate_succ, Sym2.map_comp]

open Fin.CommRing in
theorem down_period (m : ℕ) : (down : Ix m → Ix m)^[m+1] = id := by
  have he (k : ℕ) (i : Ix m) : down^[k] i = i - (k : Ix m) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', down_eq, ih, Nat.cast_succ]; abel
  funext i
  rw [he]
  have hc : ((m+1 : ℕ) : Ix m) = 0 := by apply Fin.ext; simp
  rw [hc, sub_zero]; rfl

theorem original_period (m : ℕ) : (original m)^(m+1) = 1 := by
  let S := sq (basis m)
  let P := perm (Sym2.map (down : Ix m → Ix m))
  have h : original m * S = S * P := conjugate m
  have hl : (original m)^(m+1)*S = S*P^(m+1) := (SemiconjBy.pow_right (show SemiconjBy S P (original m) from h.symm) _).symm
  have hp : P^(m+1) = 1 := by rw [perm_pow, map_iter, down_period, Sym2.map_id, perm_id]
  rw [hp, mul_one] at hl
  exact (unitsBasis m).mul_left_inj.mp (hl.trans (one_mul S).symm)

end FelixCycle

open Matrix Polynomial Finset
open scoped Polynomial Sym2
namespace FelixCycle

theorem same_char (m : ℕ) : (original m).charpoly =
    (perm (Sym2.map (down : Ix m → Ix m))).charpoly := by
  let S := sq (basis m)
  let P := perm (Sym2.map (down : Ix m → Ix m))
  let Q := sq (invBasis m)
  have hl : S*Q=1 := by change sq _ * sq _ = 1; rw [← sq_mul, basis_inv, sq_one]
  have hr : Q*S=1 := by change sq _ * sq _ = 1; rw [← sq_mul, inv_basis, sq_one]
  have hh : original m = S*P*Q := by
    rw [← show original m * S = S * P from conjugate m, Matrix.mul_assoc, hl, Matrix.mul_one]
  rw [hh, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hr, Matrix.one_mul]

theorem block_poly {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : Matrix ι ι ℤ) :
    (blockDiagonal fun _ : κ => M).charpoly = M.charpoly ^ Fintype.card κ := by
  have he : (blockDiagonal fun _ : κ => M).charmatrix = blockDiagonal (fun _ : κ => M.charmatrix) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    by_cases h : a=b
    · subst b; simp [charmatrix_apply, diagonal_apply]
    · simp [blockDiagonal_apply, h]
  simp [Matrix.charpoly, he, det_blockDiagonal]

theorem permutation_blocks (l : ℕ) [DecidableEq (centered l)] :
    reindex (orbitEquiv l) (orbitEquiv l) (perm (Sym2.map (down : Ix (2*l) → _))) =
      blockDiagonal (fun _ : centered l => perm (down : Ix (2*l) → _)) := by
  classical
  let e := orbitEquiv l
  ext ⟨i,a⟩ ⟨j,b⟩
  change δ (e.symm (i,a)) (Sym2.map down (e.symm (j,b))) =
    (if a = b then δ i (down j) else 0)
  have hh : e.symm (i,a) = Sym2.map down (e.symm (j,b)) ↔ i=down j ∧ a=b := by
    rw [← e.injective.eq_iff, e.apply_symm_apply, show e (Sym2.map down (e.symm (j,b))) =
      ((e (e.symm (j,b))).1-1, (e (e.symm (j,b))).2) from translates ..,
      e.apply_symm_apply, Prod.mk.injEq, down_eq]
  simp only [δ, hh]
  by_cases h : a=b <;> simp [h]

theorem original_char (l : ℕ) :
    (original (2*l)).charpoly = (X^(2*l+1)-1 : ℤ[X])^(l+1) := by
  classical
  let : Fintype (centered l) := Fintype.ofFinite _
  rw [same_char, ← Matrix.charpoly_reindex (orbitEquiv l), permutation_blocks, block_poly,
    cyclic_char, ← Nat.card_eq_fintype_card, centered_card]

end FelixCycle

open Matrix
open scoped Sym2
namespace FelixCycle

open OMA.S_mo_511647 (blockMatrix blockEntry indicator)

private theorem pair_ordered {a b i j : ℕ} (hab : a≤b) (hij : i≤j) :
    (a=i ∧ b=j ∨ a=j ∧ b=i) ↔ a=i ∧ b=j := by omega

private theorem pair_rev {a b i j : ℕ} (hab : b≤a) (hij : i≤j) :
    (a=i ∧ b=j ∨ a=j ∧ b=i) ↔ a=j ∧ b=i := by omega

set_option maxHeartbeats 1500000 in
private theorem entry_ok {m : ℕ} (hm : 2 ≤ m) (i j p q : Ix m) (hij : i≤j) (hpq : p≤q) :
    blockEntry m i.val j.val p.val q.val = column s(i,j) p q := by
  have hi := i.isLt
  have hj := j.isLt
  have hp := p.isLt
  have hq := q.isLt
  simp only [Fin.le_def] at hij hpq
  simp only [blockEntry, indicator, column, unitAt, Sym2.eq_iff, 
    Fin.ext_iff, pred0, Fin.val_last, Fin.val_zero]
  simp only [pair_ordered (a:=p.val-1) (b:=q.val-1) (by omega) hij,
    pair_ordered (a:=p.val-1) (b:=m) (by omega) hij,
    pair_rev (a:=m) (b:=q.val-1) (by omega) hij,
    pair_ordered (a:=m) (b:=m) le_rfl hij]
  split <;> grind (splits := 26)

theorem blocks_eq {m : ℕ} (hm : 2 ≤ m) : blockMatrix m = original m := by
  ext r s
  obtain ⟨⟨⟨i,j⟩,hij⟩,rfl⟩ := (Sym2.sortEquiv.symm : _ ≃ Sym2 (Ix m)).surjective r
  obtain ⟨⟨⟨p,q⟩,hpq⟩,rfl⟩ := (Sym2.sortEquiv.symm : _ ≃ Sym2 (Ix m)).surjective s
  change blockEntry m s(i,j).inf.val s(i,j).sup.val s(p,q).inf.val s(p,q).sup.val = column s(i,j) p q
  simpa only [Sym2.inf_mk, Sym2.sup_mk, inf_of_le_left hij, inf_of_le_left hpq,
    sup_of_le_right hij, sup_of_le_right hpq] using entry_ok hm i j p q hij hpq

end FelixCycle

theorem OMA.solution : type_of% @OMA.S_mo_511647.main := by
  constructor
  · intro m hm
    rw [FelixCycle.blocks_eq hm]
    exact FelixCycle.original_period m
  · intro l hl
    rw [FelixCycle.blocks_eq (by omega : 2 ≤ 2*l)]
    exact FelixCycle.original_char l
