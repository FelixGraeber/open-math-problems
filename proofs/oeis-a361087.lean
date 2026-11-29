import OMAStatements.S_oeis_a361087
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fintype.Perm

/-! Every column-replacement determinant of a sign matrix of order n is divisible
by 2^(n-1) and satisfies Hadamard's bound. After sorting the absolute Cramer
numerators, the problem reduces to enumerating at most seven small coordinates.
Each over-threshold candidate has a nonzero null vector for its admissible sign
rows. `rowGrid` packs those rows into one integer. `pool6_sound`, `pool7_sound`
and the finite cases below check the certificates in the kernel. Explicit
invertible matrices attain the two bounds. -/

namespace HypercubeCount

lemma sign_det_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, A i j = 1 ∨ A i j = -1) : A.det^2 ≤ (n:ℝ)^n := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) := ⟨finrank_euclideanSpace_fin⟩
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let v (j : Fin n) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => A i j)
  have hv (j : Fin n) : ‖v j‖^2 = n := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have h (i : Fin n) : (v j i)^2 = 1 := by
      change (A i j)^2 = 1
      rcases hA i j with h|h <;> rw [h] <;> norm_num
    simp [h]
  have hdet : e.toBasis.det v = A.det := by
    rw [Module.Basis.det_apply]
    congr 1
  have hbound := e.toBasis.orientation.abs_volumeForm_apply_le v
  rw [e.toBasis.orientation.volumeForm_robust e rfl, hdet] at hbound
  have sqp := pow_le_pow_left₀ (abs_nonneg _) hbound 2
  rw [sq_abs, ← Finset.prod_pow] at sqp
  simpa only [hv,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using sqp


lemma sign_det_dvd {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (hA : ∀ i j, A i j = 1 ∨ A i j = -1) : (2:ℤ)^n ∣ A.det := by
  let L : Matrix (Fin (n+1)) (Fin (n+1)) ℤ := fun i j =>
    if j=0 then 1 else if i=j then 2 else 0
  let B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ := fun i j =>
    if i=0 then A 0 j else (A i j - A 0 j)/2
  have hL : L.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    have h0 : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hij)
    simp [L,h0,ne_of_lt hij]
  have hdet : L.det = 2^n := by
    rw [L.det_of_isLowerTriangular hL, Fin.prod_univ_succ]
    simp [L]
  have hfactor : L * B = A := by
    ext i j
    refine Fin.cases ?_ (fun k => ?_) i
    · rw [Matrix.mul_apply, Fin.sum_univ_succ]
      simp [L,B, Ne.symm (Fin.succ_ne_zero _)]
    · rw [Matrix.mul_apply, Fin.sum_univ_succ]
      simp [L,B, ite_mul,Finset.sum_ite_eq]
      rcases hA k.succ j with h|h <;> rcases hA 0 j with h'|h' <;> norm_num [h,h']
  exact ⟨B.det, by rw [← hfactor,Matrix.det_mul,hdet]⟩

end HypercubeCount

namespace HypercubeCount

def rowBits : {n : ℕ} → (Fin n → Bool) → ℕ
  | 0,_ => 0
  | n+1,s => (if s 0 then 2^n else 0) + rowBits (fun k => s k.succ)

def rowGrid : {n : ℕ} → (Fin n → ℕ) → ℕ
  | 0,_ => 1
  | n+1,z => let g := rowGrid (fun k => z k.succ)
             g ||| (g <<< (128*z 0 + 2^n))

def selected {n : ℕ} (z : Fin n → ℕ) (s : Fin n → Bool) := ∑ i, if s i then z i else 0

def signedDot {n : ℕ} (s : Fin n → Bool) (z : Fin n → ℤ) : ℤ :=
  ∑ i, if s i then z i else -(z i)

def rowMask {n : ℕ} (z : Fin n → ℕ) (d : ℕ) :=
  let k := (∑ i, z i)+d
  if k%2=0 then ((rowGrid z) >>> (128*(k/2))) % 2^128 else 0

lemma rowBits_lt {n : ℕ} (s : Fin n → Bool) : rowBits s < 2^n := by
  induction n with
  | zero => decide +revert
  | succ n ih =>
    have h := ih (fun k => s k.succ)
    rw [rowBits, pow_succ]
    split <;> omega

lemma selected_bit {n : ℕ} (z : Fin n → ℕ) (s : Fin n → Bool) :
    (rowGrid z).testBit (128*selected z s + rowBits s) = true := by
  induction n with
  | zero => simp [rowGrid,selected,rowBits]
  | succ n ih =>
    have h := ih (fun k => z k.succ) (fun k => s k.succ)
    simp only [rowGrid,rowBits,selected,Fin.sum_univ_succ,Nat.testBit_or,Bool.or_eq_true] at ⊢
    cases h0 : s 0
    · left; simpa [h0,selected] using h
    · right
      simp only [h0,if_true,Nat.testBit_shiftLeft]
      have he : 128*(z 0+∑ i : Fin n, if s i.succ = true then z i.succ else 0) +
          (2^n+rowBits (fun i => s i.succ)) = 128*z 0+2^n+
            (128*(∑ i : Fin n, if s i.succ = true then z i.succ else 0)+rowBits (fun i => s i.succ)) := by omega
      rw [he]
      simpa [selected] using h

lemma mask_contains {n : ℕ} (hn : 2^n ≤ 128) (z : Fin n → ℕ) (s : Fin n → Bool) (d : ℕ)
    (hd : signedDot s (fun i => (z i:ℤ)) = (d:ℤ)) : (rowMask z d).testBit (rowBits s) = true := by
  have he : (∑ i, z i) + d = 2*selected z s := by
    exact_mod_cast (show ((∑ i, z i : ℕ):ℤ) + (d:ℤ) = 2*(selected z s:ℤ) by
      rw [← hd]; push_cast [selected,signedDot]; rw [← Finset.sum_add_distrib,Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; cases s i <;> simp <;> ring)
  have hb := (rowBits_lt s).trans_le hn
  unfold rowMask
  dsimp only
  rw [he, if_pos (by omega), Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  have hdivide : 2 * selected z s / 2 = selected z s := by omega
  simpa only [hdivide,decide_eq_true hb, Bool.true_and] using selected_bit z s

end HypercubeCount

namespace HypercubeCount

def sizeSq {n : ℕ} (z : Fin n → ℕ) := ∑ i, (z i)^2

def testLevel {n : ℕ} (H : ℕ) (masks : List ℕ) (z : Fin n → ℕ) (t : ℕ) : Bool :=
  decide (sizeSq z ≤ H*t^2) ||
    (let r := rowMask z t; masks.any (fun w => (r ||| w) == w))

lemma bound_or_null {n : ℕ} {H t : ℕ} {masks : List ℕ}
    {P : List (ℕ × (Fin n → ℤ))} {z : Fin n → ℕ} (hn : 2^n ≤ 128)
    (hm : masks = P.map Prod.fst)
    (hp : ∀ v ∈ P, v.2 ≠ 0 ∧ ∀ s : Fin n → Bool, v.1.testBit (rowBits s) = true → signedDot s v.2 = 0)
    (h : testLevel H masks z t = true) :
    sizeSq z ≤ H*t^2 ∨ ∃ w : Fin n → ℤ, w ≠ 0 ∧ ∀ s : Fin n → Bool,
      signedDot s (fun i => (z i:ℤ)) = (t:ℤ) → signedDot s w = 0 := by
  simp only [testLevel, Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true, beq_iff_eq] at h
  rcases h with h|⟨m,hmem,hmask⟩
  · exact Or.inl h
  · rw [hm,List.mem_map] at hmem
    rcases hmem with ⟨v,hv,rfl⟩
    refine Or.inr ⟨v.2,(hp v hv).1,fun s hs => (hp v hv).2 s ?_⟩
    have hmask' := congrArg (fun a : ℕ => a.testBit (rowBits s)) hmask
    simpa [mask_contains hn z s t hs] using hmask'.symm

end HypercubeCount

namespace HypercubeCount
open scoped Matrix

private def polarity (x : ℤ) : ℤ := if 0 ≤ x then 1 else -1
private lemma pol_sign (x : ℤ) : polarity x = 1 ∨ polarity x = -1 := by
  unfold polarity; split <;> simp
private lemma pol_nonzero (x : ℤ) : polarity x ≠ 0 := by rcases pol_sign x with h | h <;> omega
private lemma pol_abs (x : ℤ) : polarity x * (x.natAbs:ℤ) = x := by
  cases x <;> simp [polarity] <;> omega
private lemma abs_pol (x : ℤ) : polarity x*x = x.natAbs := by cases x <;> simp [polarity] <;> omega

abbrev NoNull {n : ℕ} (z : Fin n → ℕ) (t : ℕ) :=
  ¬ ∃ w : Fin n → ℤ, w ≠ 0 ∧ ∀ s : Fin n → Bool,
      signedDot s (fun i => (z i : ℤ)) = (t:ℤ) → signedDot s w = 0

def OrderedBound (n B H : ℕ) : Prop :=
  ∀ z : Fin n → ℕ, Monotone z → (∀ i, z i ≤ B) → ∀ t : ℕ, 0<t →
    NoNull z t → sizeSq z ≤ H*t^2

lemma ordered_matrix {n B H : ℕ} (hb : OrderedBound n B H)
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : ∀ i j, A i j = 1 ∨ A i j = -1) (ha : A.det ≠ 0)
    (y : Fin n → ℤ) (hy : ∀ i, (y i).natAbs ≤ B) (d : ℤ) (hd : d ≠ 0)
    (he : A *ᵥ y = fun _ => d) : (∑ i, (y i)^2) ≤ (H:ℤ)*d^2 := by
  let p := Tuple.sort (fun i => (y i).natAbs)
  let z (i : Fin n) := (y (p i)).natAbs
  let u (i : Fin n) := polarity d * polarity (y (p i))
  let M := (A.submatrix id p) * Matrix.diagonal u
  have hM (i j : Fin n) : M i j = A i (p j)*u j := Matrix.mul_diagonal ..
  have hMd : M.det ≠ 0 := by
    simp only [M,Matrix.det_mul, Matrix.det_diagonal,Matrix.det_permute']
    exact mul_ne_zero (mul_ne_zero (Units.ne_zero _) ha)
      (Finset.prod_ne_zero_iff.mpr (fun i _ => mul_ne_zero (pol_nonzero _) (pol_nonzero _)))
  have hu (i j : Fin n) : M i j = 1 ∨ M i j = -1 := by
    rw [hM]; dsimp [u]
    rcases hA i (p j) with h|h <;> rcases pol_sign d with h'|h' <;>
      rcases pol_sign (y (p j)) with h''|h'' <;> simp [h,h',h'']
  let row (i j : Fin n) : Bool := decide (M i j = 1)
  have dot_row (i : Fin n) (w : Fin n → ℤ) : signedDot (row i) w = (M *ᵥ w) i := by
    unfold signedDot Matrix.mulVec dotProduct
    apply Finset.sum_congr rfl
    intro j _; rcases hu i j with h|h <;> simp [row,h]
  have hrow (i : Fin n) : signedDot (row i) (fun j => (z j:ℤ)) = (d.natAbs:ℤ) := by
    rw [dot_row]
    change (∑ j, M i j*(z j:ℤ)) = (d.natAbs:ℤ)
    calc
      _ = ∑ j, polarity d*(A i (p j)*y (p j)) := by
        apply Finset.sum_congr rfl
        intro j _; rw [hM]; dsimp [u,z]; calc
          _ = polarity d*(A i (p j)*(polarity (y (p j))*(y (p j)).natAbs)) := by ring
          _ = _ := by rw [pol_abs]
      _ = polarity d*(A *ᵥ y) i := by rw [← Finset.mul_sum, Equiv.sum_comp p (fun j => A i j*y j)]; rfl
      _ = _ := by rw [he]; exact abs_pol d
  have hn : NoNull z d.natAbs := by
    rintro ⟨w,hw,hh⟩
    have hz : M *ᵥ w = 0 := funext fun i => (dot_row i w).symm.trans (hh _ (hrow i))
    obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := by by_contra! hn; exact hw (funext hn)
    exact hMd (Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hz (mem_nonZeroDivisors_of_ne_zero hi))
  have h := hb z (Tuple.monotone_sort (fun i => (y i).natAbs)) (fun i => hy (p i)) d.natAbs (Int.natAbs_pos.mpr hd) hn
  have : (∑ i, ((z i:ℕ):ℤ)^2) ≤ (H:ℤ)*(d.natAbs:ℤ)^2 := by exact_mod_cast h
  simpa only [z,Int.natCast_natAbs,sq_abs,Equiv.sum_comp p (fun i => (y i)^2)] using this

end HypercubeCount

namespace HypercubeCount
open scoped Matrix
open OMA.S_oeis_a361087

private def signZ {n : ℕ} (f : Fin n × Fin n → Bool) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if f (i,j) then 1 else -1

private lemma rational_mat {n : ℕ} (f : Fin n × Fin n → Bool) :
    matOf f = (signZ f).map (fun z => (z:ℚ)) := by
  ext i j; cases h : f (i,j) <;> simp [matOf,signZ,h]

private lemma cramer_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :
    (withColOnes (A.map (fun z => (z:ℚ))) i).det = (A.cramer 1 i : ℤ) := by
  rw [Matrix.cramer_apply,Int.cast_det]; congr 1
  ext r c; by_cases h : c=i <;> simp [withColOnes,Matrix.updateCol,Function.update,h]

private lemma int_sign_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i j, A i j=1 ∨ A i j = -1) : A.det^2 ≤ (n:ℤ)^n := by
  have h := sign_det_sq (A.map (fun z => (z:ℝ))) (fun i j => by
    rcases hA i j with h|h <;> simp [h])
  rw [← Int.cast_det] at h
  exact_mod_cast h

lemma val_upper {m B H : ℕ} (f : Fin (m+1) × Fin (m+1) → Bool)
    (hB : ((m+1:ℕ):ℤ)^(m+1) < ((2:ℤ)^m * (B+1:ℕ))^2)
    (hb : OrderedBound (m+1) B H) : val (matOf f) ≤ (H:ℚ) := by
  let A := signZ f
  have hA (i j) : A i j = 1 ∨ A i j = -1 := by cases h : f (i,j) <;> simp [A,signZ,h]
  have Kpos : (0:ℤ) < 2^m := by positivity
  let K : ℤ := 2^m
  have K0 : K ≠ 0 := Kpos.ne'
  have hmat : matOf f = A.map (fun z => (z:ℚ)) := rational_mat f
  have hdet : (matOf f).det = (A.det:ℚ) := by rw [hmat,← Int.cast_det]
  by_cases ha : A.det = 0
  · simp [val,hdet,ha]
  have har : (matOf f).det ≠ 0 := by rw [hdet]; exact_mod_cast ha
  obtain ⟨d,hd'⟩ := sign_det_dvd A hA
  have hd : A.det = K*d := hd'
  have hd0 : d ≠ 0 := by intro h; simp_all
  have hcol (j r c : Fin (m+1)) : A.updateCol j 1 r c = 1 ∨ A.updateCol j 1 r c = -1 := by
    by_cases h : c=j <;> simp [Matrix.updateCol,Function.update,h,hA]
  have hcd (j : Fin (m+1)) : K ∣ A.cramer 1 j := by
    rw [Matrix.cramer_apply]; exact sign_det_dvd _ (hcol j)
  choose y hy using hcd
  have hyB (j : Fin (m+1)) : (y j).natAbs ≤ B := by
    have hz := int_sign_bound _ (hcol j)
    rw [← Matrix.cramer_apply, hy] at hz
    by_contra! h
    have h1 : (B+1:ℕ) ≤ (y j).natAbs := by omega
    have h2 := mul_le_mul_of_nonneg_left (show ((B+1:ℕ):ℤ) ≤ ((y j).natAbs:ℤ) by exact_mod_cast h1) Kpos.le
    have hs := pow_le_pow_left₀ (show 0 ≤ (2:ℤ)^m * (B+1:ℕ) by positivity) h2 2
    simp only [Int.natCast_natAbs, mul_pow, sq_abs] at hs
    dsimp only [K] at hz
    nlinarith [hB]
  have he : A *ᵥ y = fun _ => d := by
    funext i
    apply mul_left_cancel₀ K0
    calc
      K * (A *ᵥ y) i = (A *ᵥ A.cramer 1) i := by
        simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _; rw [hy]; ring
      _ = A.det := by rw [Matrix.mulVec_cramer]; simp
      _ = K*d := hd
  have hh := ordered_matrix hb A hA ha y hyB d hd0 he
  have hr : (∑ j, ((y j:ℤ):ℚ)^2) ≤ (H:ℚ)*(d:ℚ)^2 := by exact_mod_cast hh
  have hKq : (K:ℚ) ≠ 0 := by exact_mod_cast K0
  have hdq : (d:ℚ) ≠ 0 := by exact_mod_cast hd0
  simp only [val,if_neg har]
  calc
    _ = (∑ j, ((y j:ℤ):ℚ)^2)/(d:ℚ)^2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _; rw [hmat,cramer_one,← Int.cast_det,hy j,hd]; push_cast; field_simp
    _ ≤ H := (div_le_iff₀ (sq_pos_of_ne_zero hdq)).mpr hr

end HypercubeCount

namespace HypercubeCount
open OMA.S_oeis_a361087
open scoped Matrix

private lemma val_eq_of_solution {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (B : Matrix (Fin n) (Fin n) ℚ)
    (z : Fin n → ℚ) (hu : M*B=1) (hz : M *ᵥ z = 1) : val M = ∑ j, z j^2 := by
  have hd := Matrix.det_ne_zero_of_right_inverse hu
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hd))
  have hc : M.cramer 1 = M.det • z := hinj (by simp [Matrix.mulVec_cramer,Matrix.mulVec_smul,hz])
  rw [val, if_neg hd]; apply Finset.sum_congr rfl; intro i _
  have hcol : withColOnes M i = M.updateCol i 1 := by ext r c; by_cases h : c=i <;> simp [withColOnes,Matrix.updateCol,Function.update,h]
  rw [hcol,← Matrix.cramer_apply,hc,Pi.smul_apply,smul_eq_mul, mul_div_cancel_left₀ _ hd]

private def pattern6 : Fin 6 × Fin 6 → Bool := fun (i,j) => (![23, 26, 28, 38, 41, 48] i : ℕ).testBit j
private def inv6 : Matrix (Fin 6) (Fin 6) ℚ := !![(1/2 : ℚ), 0, 0, 0, (1/2 : ℚ), 0;
  (1/2 : ℚ), (1/2 : ℚ), 0, (1/2 : ℚ), (1/2 : ℚ), 0;
  (1/2 : ℚ), 0, (1/2 : ℚ), (1/2 : ℚ), (1/2 : ℚ), 0;
  (1/2 : ℚ), (1/2 : ℚ), (1/2 : ℚ), (1/2 : ℚ), 1, 0;
  1, (1/2 : ℚ), (1/2 : ℚ), (1/2 : ℚ), 1, (1/2 : ℚ);
  1, (1/2 : ℚ), (1/2 : ℚ), 1, (3/2 : ℚ), (1/2 : ℚ)]
lemma witness6 : ∃ f : Fin 6 × Fin 6 → Bool, val (matOf f) = 59 := by
  refine ⟨pattern6,?_⟩
  have hb : matOf pattern6 * inv6 = 1 := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> decide +kernel
  let z : Fin 6 → ℚ := ![1, 2, 2, 3, 4, 5]
  have hz : (matOf pattern6) *ᵥ z = 1 := by funext i; fin_cases i <;> decide +kernel
  rw [val_eq_of_solution _ _ z hb hz]
  decide +kernel

private def pattern7 : Fin 7 × Fin 7 → Bool := fun (i,j) => (![31, 46, 52, 56, 76, 82, 97] i : ℕ).testBit j
private def inv7 : Matrix (Fin 7) (Fin 7) ℚ := !![(1/2 : ℚ), 0, 0, 0, 0, 0, (1/2 : ℚ);
  (1/2 : ℚ), (1/2 : ℚ), 0, 0, 0, (1/2 : ℚ), (1/2 : ℚ);
  1, (1/2 : ℚ), (1/2 : ℚ), 0, (1/2 : ℚ), (1/2 : ℚ), 1;
  1, (1/2 : ℚ), 0, (1/2 : ℚ), (1/2 : ℚ), (1/2 : ℚ), 1;
  (3/2 : ℚ), (1/2 : ℚ), (1/2 : ℚ), (1/2 : ℚ), (1/2 : ℚ), 1, (3/2 : ℚ);
  (3/2 : ℚ), 1, (1/2 : ℚ), (1/2 : ℚ), (1/2 : ℚ), 1, 2;
  2, 1, (1/2 : ℚ), (1/2 : ℚ), 1, (3/2 : ℚ), (5/2 : ℚ)]
lemma witness7 : ∃ f : Fin 7 × Fin 7 → Bool, val (matOf f) = 203 := by
  refine ⟨pattern7,?_⟩
  have hb : matOf pattern7 * inv7 = 1 := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> decide +kernel
  let z : Fin 7 → ℚ := ![1, 2, 4, 4, 6, 7, 9]
  have hz : (matOf pattern7) *ᵥ z = 1 := by funext i; fin_cases i <;> decide +kernel
  rw [val_eq_of_solution _ _ z hb hz]
  decide +kernel

end HypercubeCount

namespace HypercubeCount

def pool6 : List (ℕ × (Fin 6 → ℤ)) := [
  (0, ![0, 0, 0, 0, 0, 1]),
  (7378697629483820646, ![0, 0, 0, 0, 1, 1]),
  (18374687579166474495, ![0, 1, -1, 0, 0, 0]),
  (1614565102720652904, ![0, 0, 1, 1, 1, 1]),
  (281474976645120, ![1, 1, 0, 0, 0, 0]),
  (78274679833913472, ![1, 1, 1, 1, 1, 1]),
  (6149008514797120170, ![0, 1, 0, 0, 0, 1]),
  (11068046444225730969, ![0, 0, 0, 0, 1, -1]),
  (1459801969127473704, ![0, 1, 1, 1, 1, 2]),
  (1154617363960717320, ![1, 1, 1, 1, 2, 2]),
  (12297829381041378645, ![1, 0, 0, 0, 0, -1]),
  (1441717304650907688, ![1, 1, 1, 2, 2, 3]),
  (4340410370284600380, ![0, 0, 0, 1, 1, 0]),
  (18446462598732906495, ![1, -1, 0, 0, 0, 0]),
  (3689348817318890700, ![1, 0, 0, 0, 1, 0]),
  (1459236657676026408, ![1, 1, 1, 1, 1, 3])
]

def masks6 : List ℕ := [
  0,
  7378697629483820646,
  18374687579166474495,
  1614565102720652904,
  281474976645120,
  78274679833913472,
  6149008514797120170,
  11068046444225730969,
  1459801969127473704,
  1154617363960717320,
  12297829381041378645,
  1441717304650907688,
  4340410370284600380,
  18446462598732906495,
  3689348817318890700,
  1459236657676026408
]

lemma masks6_eq : masks6 = (pool6.map Prod.fst) := by rfl

lemma pool6_sound : ∀ v ∈ pool6, v.2 ≠ 0 ∧ ∀ s : Fin 6 → Bool, v.1.testBit (rowBits s) = true → signedDot s v.2 = 0 := by
  have yes : (pool6.all fun v => decide (v.2 ≠ 0 ∧ ∀ s : Fin 6 → Bool, v.1.testBit (rowBits s) = true → signedDot s v.2 = 0)) = true := by decide +kernel
  simpa using yes

end HypercubeCount

namespace HypercubeCount

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma case6_0_0 : ∀ x2 : Fin 7, 0 ≤ x2 → ∀ x3 : Fin 7, x2 ≤ x3 → ∀ x4 : Fin 7, x3 ≤ x4 → ∀ x5 : Fin 7, x4 ≤ x5 → (testLevel 59 masks6 (![0, 0, x2, x3, x4, x5]) 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma case6_0_1 : ∀ x2 : Fin 7, 1 ≤ x2 → ∀ x3 : Fin 7, x2 ≤ x3 → ∀ x4 : Fin 7, x3 ≤ x4 → ∀ x5 : Fin 7, x4 ≤ x5 → (testLevel 59 masks6 (![0, 1, x2, x3, x4, x5]) 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma case6_0_2 : ∀ x2 : Fin 7, 2 ≤ x2 → ∀ x3 : Fin 7, x2 ≤ x3 → ∀ x4 : Fin 7, x3 ≤ x4 → ∀ x5 : Fin 7, x4 ≤ x5 → (testLevel 59 masks6 (![0, 2, x2, x3, x4, x5]) 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma case6_0_3 : ∀ x2 : Fin 7, 3 ≤ x2 → ∀ x3 : Fin 7, x2 ≤ x3 → ∀ x4 : Fin 7, x3 ≤ x4 → ∀ x5 : Fin 7, x4 ≤ x5 → (testLevel 59 masks6 (![0, 3, x2, x3, x4, x5]) 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma case6_0_4 : ∀ x2 : Fin 7, 4 ≤ x2 → ∀ x3 : Fin 7, x2 ≤ x3 → ∀ x4 : Fin 7, x3 ≤ x4 → ∀ x5 : Fin 7, x4 ≤ x5 → (testLevel 59 masks6 (![0, 4, x2, x3, x4, x5]) 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma case6_0_5 : ∀ x2 : Fin 7, 5 ≤ x2 → ∀ x3 : Fin 7, x2 ≤ x3 → ∀ x4 : Fin 7, x3 ≤ x4 → ∀ x5 : Fin 7, x4 ≤ x5 → (testLevel 59 masks6 (![0, 5, x2, x3, x4, x5]) 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma case6_0_6 : ∀ x2 : Fin 7, 6 ≤ x2 → ∀ x3 : Fin 7, x2 ≤ x3 → ∀ x4 : Fin 7, x3 ≤ x4 → ∀ x5 : Fin 7, x4 ≤ x5 → (testLevel 59 masks6 (![0, 6, x2, x3, x4, x5]) 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma case6_1_1 : ∀ x2 : Fin 7, 1 ≤ x2 → ∀ x3 : Fin 7, x2 ≤ x3 → ∀ x4 : Fin 7, x3 ≤ x4 → ∀ x5 : Fin 7, x4 ≤ x5 → (testLevel 59 masks6 (![1, 1, x2, x3, x4, x5]) 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma case6_1_2 : ∀ x2 : Fin 7, 2 ≤ x2 → ∀ x3 : Fin 7, x2 ≤ x3 → ∀ x4 : Fin 7, x3 ≤ x4 → ∀ x5 : Fin 7, x4 ≤ x5 → (testLevel 59 masks6 (![1, 2, x2, x3, x4, x5]) 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma case6_1_3 : ∀ x2 : Fin 7, 3 ≤ x2 → ∀ x3 : Fin 7, x2 ≤ x3 → ∀ x4 : Fin 7, x3 ≤ x4 → ∀ x5 : Fin 7, x4 ≤ x5 → (testLevel 59 masks6 (![1, 3, x2, x3, x4, x5]) 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma case6_1_4 : ∀ x2 : Fin 7, 4 ≤ x2 → ∀ x3 : Fin 7, x2 ≤ x3 → ∀ x4 : Fin 7, x3 ≤ x4 → ∀ x5 : Fin 7, x4 ≤ x5 → (testLevel 59 masks6 (![1, 4, x2, x3, x4, x5]) 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma case6_1_5 : ∀ x2 : Fin 7, 5 ≤ x2 → ∀ x3 : Fin 7, x2 ≤ x3 → ∀ x4 : Fin 7, x3 ≤ x4 → ∀ x5 : Fin 7, x4 ≤ x5 → (testLevel 59 masks6 (![1, 5, x2, x3, x4, x5]) 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma case6_1_6 : ∀ x2 : Fin 7, 6 ≤ x2 → ∀ x3 : Fin 7, x2 ≤ x3 → ∀ x4 : Fin 7, x3 ≤ x4 → ∀ x5 : Fin 7, x4 ≤ x5 → (testLevel 59 masks6 (![1, 6, x2, x3, x4, x5]) 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma case6_2_2 : ∀ x2 : Fin 7, 2 ≤ x2 → ∀ x3 : Fin 7, x2 ≤ x3 → ∀ x4 : Fin 7, x3 ≤ x4 → ∀ x5 : Fin 7, x4 ≤ x5 → (testLevel 59 masks6 (![2, 2, x2, x3, x4, x5]) 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma case6_2_3 : ∀ x2 : Fin 7, 3 ≤ x2 → ∀ x3 : Fin 7, x2 ≤ x3 → ∀ x4 : Fin 7, x3 ≤ x4 → ∀ x5 : Fin 7, x4 ≤ x5 → (testLevel 59 masks6 (![2, 3, x2, x3, x4, x5]) 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma case6_2_4 : ∀ x2 : Fin 7, 4 ≤ x2 → ∀ x3 : Fin 7, x2 ≤ x3 → ∀ x4 : Fin 7, x3 ≤ x4 → ∀ x5 : Fin 7, x4 ≤ x5 → (testLevel 59 masks6 (![2, 4, x2, x3, x4, x5]) 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma case6_2_5 : ∀ x2 : Fin 7, 5 ≤ x2 → ∀ x3 : Fin 7, x2 ≤ x3 → ∀ x4 : Fin 7, x3 ≤ x4 → ∀ x5 : Fin 7, x4 ≤ x5 → (testLevel 59 masks6 (![2, 5, x2, x3, x4, x5]) 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma case6_2_6 : ∀ x2 : Fin 7, 6 ≤ x2 → ∀ x3 : Fin 7, x2 ≤ x3 → ∀ x4 : Fin 7, x3 ≤ x4 → ∀ x5 : Fin 7, x4 ≤ x5 → (testLevel 59 masks6 (![2, 6, x2, x3, x4, x5]) 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma case6_3_3 : ∀ x2 : Fin 7, 3 ≤ x2 → ∀ x3 : Fin 7, x2 ≤ x3 → ∀ x4 : Fin 7, x3 ≤ x4 → ∀ x5 : Fin 7, x4 ≤ x5 → (testLevel 59 masks6 (![3, 3, x2, x3, x4, x5]) 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma case6_3_4 : ∀ x2 : Fin 7, 4 ≤ x2 → ∀ x3 : Fin 7, x2 ≤ x3 → ∀ x4 : Fin 7, x3 ≤ x4 → ∀ x5 : Fin 7, x4 ≤ x5 → (testLevel 59 masks6 (![3, 4, x2, x3, x4, x5]) 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma case6_3_5 : ∀ x2 : Fin 7, 5 ≤ x2 → ∀ x3 : Fin 7, x2 ≤ x3 → ∀ x4 : Fin 7, x3 ≤ x4 → ∀ x5 : Fin 7, x4 ≤ x5 → (testLevel 59 masks6 (![3, 5, x2, x3, x4, x5]) 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma case6_3_6 : ∀ x2 : Fin 7, 6 ≤ x2 → ∀ x3 : Fin 7, x2 ≤ x3 → ∀ x4 : Fin 7, x3 ≤ x4 → ∀ x5 : Fin 7, x4 ≤ x5 → (testLevel 59 masks6 (![3, 6, x2, x3, x4, x5]) 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma case6_4_4 : ∀ x2 : Fin 7, 4 ≤ x2 → ∀ x3 : Fin 7, x2 ≤ x3 → ∀ x4 : Fin 7, x3 ≤ x4 → ∀ x5 : Fin 7, x4 ≤ x5 → (testLevel 59 masks6 (![4, 4, x2, x3, x4, x5]) 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma case6_4_5 : ∀ x2 : Fin 7, 5 ≤ x2 → ∀ x3 : Fin 7, x2 ≤ x3 → ∀ x4 : Fin 7, x3 ≤ x4 → ∀ x5 : Fin 7, x4 ≤ x5 → (testLevel 59 masks6 (![4, 5, x2, x3, x4, x5]) 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma case6_4_6 : ∀ x2 : Fin 7, 6 ≤ x2 → ∀ x3 : Fin 7, x2 ≤ x3 → ∀ x4 : Fin 7, x3 ≤ x4 → ∀ x5 : Fin 7, x4 ≤ x5 → (testLevel 59 masks6 (![4, 6, x2, x3, x4, x5]) 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma case6_5_5 : ∀ x2 : Fin 7, 5 ≤ x2 → ∀ x3 : Fin 7, x2 ≤ x3 → ∀ x4 : Fin 7, x3 ≤ x4 → ∀ x5 : Fin 7, x4 ≤ x5 → (testLevel 59 masks6 (![5, 5, x2, x3, x4, x5]) 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma case6_5_6 : ∀ x2 : Fin 7, 6 ≤ x2 → ∀ x3 : Fin 7, x2 ≤ x3 → ∀ x4 : Fin 7, x3 ≤ x4 → ∀ x5 : Fin 7, x4 ≤ x5 → (testLevel 59 masks6 (![5, 6, x2, x3, x4, x5]) 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma case6_6_6 : ∀ x2 : Fin 7, 6 ≤ x2 → ∀ x3 : Fin 7, x2 ≤ x3 → ∀ x4 : Fin 7, x3 ≤ x4 → ∀ x5 : Fin 7, x4 ≤ x5 → (testLevel 59 masks6 (![6, 6, x2, x3, x4, x5]) 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma all6 : ∀ x0 : Fin 7, ∀ x1 : Fin 7, x0 ≤ x1 → ∀ x2 : Fin 7, x1 ≤ x2 → ∀ x3 : Fin 7, x2 ≤ x3 → ∀ x4 : Fin 7, x3 ≤ x4 → ∀ x5 : Fin 7, x4 ≤ x5 → (testLevel 59 masks6 (![x0, x1, x2, x3, x4, x5]) 1) = true := by
  intro x0 x1 h
  fin_cases x0 <;> fin_cases x1
  · exact case6_0_0
  · exact case6_0_1
  · exact case6_0_2
  · exact case6_0_3
  · exact case6_0_4
  · exact case6_0_5
  · exact case6_0_6
  · contradiction
  · exact case6_1_1
  · exact case6_1_2
  · exact case6_1_3
  · exact case6_1_4
  · exact case6_1_5
  · exact case6_1_6
  · contradiction
  · contradiction
  · exact case6_2_2
  · exact case6_2_3
  · exact case6_2_4
  · exact case6_2_5
  · exact case6_2_6
  · contradiction
  · contradiction
  · contradiction
  · exact case6_3_3
  · exact case6_3_4
  · exact case6_3_5
  · exact case6_3_6
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact case6_4_4
  · exact case6_4_5
  · exact case6_4_6
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact case6_5_5
  · exact case6_5_6
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact case6_6_6

end HypercubeCount

namespace HypercubeCount

def pool7 : List (ℕ × (Fin 7 → ℤ)) := [
  (0, ![0, 0, 0, 0, 0, 0, 1]),
  (136112946768375385385349842972707284582, ![0, 0, 0, 0, 0, 1, 1]),
  (338953159207253670954614305625116508415, ![0, 0, 1, -1, 0, 0, 0]),
  (204169420152563078078024764459060926873, ![0, 0, 0, 0, 0, 1, -1]),
  (5192296857325901809197342131159040, ![0, 1, 1, 0, 0, 0, 0]),
  (80066439275514932579617554689827814460, ![0, 0, 0, 0, 1, 1, 0]),
  (29783469240230457410939448359328945768, ![0, 0, 0, 1, 1, 1, 1]),
  (113429186379523348228037317453566814890, ![0, 0, 1, 0, 0, 0, 1]),
  (120099658913272398869426332034741721690, ![0, 0, 0, 0, 1, 0, 1]),
  (1329207713684792508760301806651703040, ![0, 0, 1, 1, 0, 0, 0]),
  (226854911254216254810310540446469018965, ![0, 1, 0, 0, 0, 0, -1]),
  (340282366841710300949110269842519228415, ![1, -1, 0, 0, 0, 0, 0]),
  (340277174624081137561565410089637052415, ![0, 1, -1, 0, 0, 0, 0]),
  (319097472482280815932580857552747622415, ![0, 0, 0, 1, -1, 0, 0]),
  (113427455640312821160607117168492587690, ![1, 0, 0, 0, 0, 0, 1]),
  (113427455666722208653064066985299192490, ![0, 1, 0, 0, 0, 0, 1]),
  (1443912986347755889657162051495684224, ![0, 1, 1, 1, 1, 1, 1]),
  (113868807607784855478016405599735666090, ![0, 0, 0, 1, 0, 0, 1]),
  (1329207792293989725676376733081665280, ![1, -1, -1, -1, 0, 0, 0]),
  (68056473431724590190165477600831261900, ![0, 1, 0, 0, 0, 1, 0]),
  (20016609818878733161180927561024205040, ![1, 0, 0, 0, 1, 0, 0]),
  (226853180541415115235337289978201396565, ![0, 0, 1, 0, 0, 0, -1]),
  (272225893536750770759631639501188838195, ![1, 0, 0, 0, 0, -1, 0]),
  (136112946741965997889203544342017762918, ![1, -1, 0, 0, 0, 1, 1]),
  (68059588714766641425117328443712982220, ![0, 0, 1, 0, 0, 1, 0]),
  (320261175733561276300172561469076934415, ![0, 0, 1, 0, -1, 0, 0]),
  (226853180515005727724433877562661950805, ![1, -1, -1, 0, 0, 0, 1]),
  (21298931016044506645153048858885906440, ![0, 1, 1, 1, 1, 2, 2]),
  (26928593322791759378419539437798179368, ![0, 0, 1, 1, 1, 1, 2]),
  (226854911280625642302767490263275623765, ![1, 0, 0, 0, 0, 0, -1]),
  (114676750707718680693240452027541504, ![1, 1, 1, 1, 2, 2, 2]),
  (79228162514264337589248983040, ![1, 1, 0, 0, 0, 0, 0]),
  (20016609888785935347096382958453453040, ![0, 1, 0, 0, 1, 0, 0]),
  (5192217631581239183526061278167040, ![1, 0, 1, 0, 0, 0, 0]),
  (26594990145533639572456066394538131496, ![0, 1, 1, 1, 2, 2, 3]),
  (113870518117404553915583568619079292330, ![0, 1, -1, -1, 0, 0, -1]),
  (29357694401022141951791664225659152488, ![1, 0, 0, 0, 1, 1, 1]),
  (338958311018522360474396808419209052415, ![1, 0, 0, -1, 0, 0, 0]),
  (68056473384187692703742967930579373260, ![1, 0, 0, 0, 0, 1, 0]),
  (1433484816476213116368078320681101440, ![1, 1, 1, 1, 1, 1, 2]),
  (1324055902416102988977799012559159040, ![1, 0, 0, 1, 0, 0, 0]),
  (136112946778939140378643274085547009638, ![1, -1, 0, 0, 0, -1, -1]),
  (7113555240431612044671025182125611680, ![1, 0, 0, 1, 1, 0, 1]),
  (4003321981485571190992906139977433280, ![1, 1, 0, 0, 1, 1, 0]),
  (10795318778625234527280903972470784, ![1, 1, 1, 2, 2, 2, 3]),
  (23128569794108836459763793345269622408, ![0, 0, 1, 1, 0, 1, 1]),
  (272225893489213873273209129830936949555, ![0, 1, 0, 0, 0, -1, 0]),
  (226851449775796409564376547828757976405, ![1, 1, -1, 0, 0, 0, -1]),
  (31283086464192551038530870048743424, ![1, 1, 2, 2, 2, 3, 3]),
  (21298923410024396672502487090984935432, ![1, 1, 1, 1, 2, 3, 3]),
  (22685491154471951735646419693871859848, ![1, 1, 0, 0, 0, 1, 1]),
  (10430235328378807253331249446535168, ![1, 1, 2, 2, 3, 3, 4]),
  (90741964538659644428321341177648521762, ![1, 1, 0, 0, 0, -1, 1]),
  (45370982293098270968439971866457949252, ![1, 1, 0, 0, 0, 1, -1]),
  (320265757102059730302193679870744006415, ![1, 0, 0, 0, -1, 0, 0]),
  (21278118727831860468393015484197388296, ![1, 1, 1, 2, 2, 3, 4]),
  (21288503480007975235273517899358150664, ![1, 1, 1, 1, 1, 2, 3]),
  (260215927588565673082006891987690832835, ![1, -1, 0, 0, 1, -1, 0]),
  (138781828077559216465405200622979257878, ![1, 0, 0, 0, -1, -1, -1]),
  (29359364055319356299194916265377818728, ![0, 0, 1, 0, 1, 1, 1]),
  (68059588762301846448596404375806790860, ![1, -1, -1, 0, 0, -1, 0]),
  (68055434988197790394136794242798898380, ![1, 1, -1, 0, 0, 1, 0]),
  (1324055981027703890649264420563255040, ![0, 1, 0, 1, 0, 0, 0]),
  (21278078162935272467845848985692553224, ![1, 1, 2, 2, 3, 4, 5]),
  (203549111071439506322903762240815776921, ![1, 1, -1, -1, 0, 1, -1]),
  (338953138925463027877997719065093734655, ![1, 1, -1, -1, 0, 0, 0]),
  (120099658886863011375884279625616611930, ![1, -1, 0, 0, 1, 0, 1]),
  (23126843095534598560584402866308408968, ![1, 0, 0, 1, 0, 1, 1]),
  (26584565144837144179823507218959958056, ![1, 1, 1, 1, 2, 2, 4]),
  (20021191187377187163202045962691277040, ![0, 0, 1, 0, 1, 0, 0]),
  (26918165167124973826005179783931101736, ![0, 1, 1, 1, 1, 1, 3]),
  (1443912979749051090963443621932066944, ![1, 0, 1, 1, 1, 1, 1]),
  (26594949580095168723457126789116084264, ![1, 1, 1, 2, 3, 3, 5]),
  (26594985074853565617052476410586742824, ![1, 1, 1, 1, 3, 3, 4]),
  (29357266832105955189720276584980572264, ![1, 1, -1, 0, 1, 1, 1]),
  (21184894438657647530793749879020589040, ![0, 0, 0, 1, 1, 0, 0]),
  (120099658935021306215070482232734538330, ![1, -1, 0, 0, -1, 0, -1]),
  (260215927645423530883757052741940396995, ![0, 0, 0, 0, 1, -1, 0]),
  (113425724927511681585633866695930063530, ![1, 1, -1, 0, 0, 0, 1]),
  (29359364080796372799751847172201932904, ![1, -1, -1, 0, -1, -1, -1]),
  (26916867073103591537925534393179308584, ![1, 1, 1, 2, 2, 2, 5]),
  (338958310939910759572725343011204956415, ![0, 1, 0, -1, 0, 0, 0]),
  (113429186405931526813121396714908265130, ![1, -1, -1, 0, 0, 0, -1]),
  (320265757032152528116278224473314758415, ![0, 1, 0, 0, -1, 0, 0]),
  (226413559313153607985358201832032545365, ![0, 0, 0, 1, 0, 0, -1]),
  (340277174703306882224191081370490044415, ![1, 0, -1, 0, 0, 0, 0]),
  (20021191257282184886158177193228759280, ![1, -1, -1, 0, -1, 0, 0]),
  (68850906925637354475079687106816914380, ![0, 0, 0, 1, 0, 1, 0]),
  (272222778206171822038257278988055229235, ![0, 0, 1, 0, 0, -1, 0]),
  (26918165008666220803280484167581827624, ![1, 1, 1, 1, 1, 1, 4]),
  (220182708007666064593948275397026489765, ![0, 0, 0, 0, 1, 0, -1]),
  (271431459995301108988294920324951297075, ![0, 0, 0, 1, 0, -1, 0]),
  (21184894508002690647984734080676663280, ![1, -1, 0, -1, -1, 0, 0]),
  (68850906972742658865762126589443453900, ![1, -1, 0, -1, 0, -1, 0]),
  (272222778158635408088958869901763425075, ![1, -1, -1, 0, 0, 1, 0]),
  (226413559286744220474526285160089234005, ![1, -1, 0, -1, 0, 0, 1])
]

def masks7 : List ℕ := [
  0,
  136112946768375385385349842972707284582,
  338953159207253670954614305625116508415,
  204169420152563078078024764459060926873,
  5192296857325901809197342131159040,
  80066439275514932579617554689827814460,
  29783469240230457410939448359328945768,
  113429186379523348228037317453566814890,
  120099658913272398869426332034741721690,
  1329207713684792508760301806651703040,
  226854911254216254810310540446469018965,
  340282366841710300949110269842519228415,
  340277174624081137561565410089637052415,
  319097472482280815932580857552747622415,
  113427455640312821160607117168492587690,
  113427455666722208653064066985299192490,
  1443912986347755889657162051495684224,
  113868807607784855478016405599735666090,
  1329207792293989725676376733081665280,
  68056473431724590190165477600831261900,
  20016609818878733161180927561024205040,
  226853180541415115235337289978201396565,
  272225893536750770759631639501188838195,
  136112946741965997889203544342017762918,
  68059588714766641425117328443712982220,
  320261175733561276300172561469076934415,
  226853180515005727724433877562661950805,
  21298931016044506645153048858885906440,
  26928593322791759378419539437798179368,
  226854911280625642302767490263275623765,
  114676750707718680693240452027541504,
  79228162514264337589248983040,
  20016609888785935347096382958453453040,
  5192217631581239183526061278167040,
  26594990145533639572456066394538131496,
  113870518117404553915583568619079292330,
  29357694401022141951791664225659152488,
  338958311018522360474396808419209052415,
  68056473384187692703742967930579373260,
  1433484816476213116368078320681101440,
  1324055902416102988977799012559159040,
  136112946778939140378643274085547009638,
  7113555240431612044671025182125611680,
  4003321981485571190992906139977433280,
  10795318778625234527280903972470784,
  23128569794108836459763793345269622408,
  272225893489213873273209129830936949555,
  226851449775796409564376547828757976405,
  31283086464192551038530870048743424,
  21298923410024396672502487090984935432,
  22685491154471951735646419693871859848,
  10430235328378807253331249446535168,
  90741964538659644428321341177648521762,
  45370982293098270968439971866457949252,
  320265757102059730302193679870744006415,
  21278118727831860468393015484197388296,
  21288503480007975235273517899358150664,
  260215927588565673082006891987690832835,
  138781828077559216465405200622979257878,
  29359364055319356299194916265377818728,
  68059588762301846448596404375806790860,
  68055434988197790394136794242798898380,
  1324055981027703890649264420563255040,
  21278078162935272467845848985692553224,
  203549111071439506322903762240815776921,
  338953138925463027877997719065093734655,
  120099658886863011375884279625616611930,
  23126843095534598560584402866308408968,
  26584565144837144179823507218959958056,
  20021191187377187163202045962691277040,
  26918165167124973826005179783931101736,
  1443912979749051090963443621932066944,
  26594949580095168723457126789116084264,
  26594985074853565617052476410586742824,
  29357266832105955189720276584980572264,
  21184894438657647530793749879020589040,
  120099658935021306215070482232734538330,
  260215927645423530883757052741940396995,
  113425724927511681585633866695930063530,
  29359364080796372799751847172201932904,
  26916867073103591537925534393179308584,
  338958310939910759572725343011204956415,
  113429186405931526813121396714908265130,
  320265757032152528116278224473314758415,
  226413559313153607985358201832032545365,
  340277174703306882224191081370490044415,
  20021191257282184886158177193228759280,
  68850906925637354475079687106816914380,
  272222778206171822038257278988055229235,
  26918165008666220803280484167581827624,
  220182708007666064593948275397026489765,
  271431459995301108988294920324951297075,
  21184894508002690647984734080676663280,
  68850906972742658865762126589443453900,
  272222778158635408088958869901763425075,
  226413559286744220474526285160089234005
]

lemma masks7_eq : masks7 = (pool7.map Prod.fst) := by rfl

lemma pool7_sound : ∀ v ∈ pool7, v.2 ≠ 0 ∧ ∀ s : Fin 7 → Bool, v.1.testBit (rowBits s) = true → signedDot s v.2 = 0 := by
  have yes : (pool7.all fun v => decide (v.2 ≠ 0 ∧ ∀ s : Fin 7 → Bool, v.1.testBit (rowBits s) = true → signedDot s v.2 = 0)) = true := by decide +kernel
  simpa using yes

end HypercubeCount

namespace HypercubeCount

def fast7 (x0 x1 x2 x3 x4 x5 x6 : ℕ) : Bool :=
  let norm := x0^2 + x1^2 + x2^2 + x3^2 + x4^2 + x5^2 + x6^2
  let total := x0 + x1 + x2 + x3 + x4 + x5 + x6
  let g0 := 1
  let g1 := g0 ||| (g0 <<< (128*x6 + 1))
  let g2 := g1 ||| (g1 <<< (128*x5 + 2))
  let g3 := g2 ||| (g2 <<< (128*x4 + 4))
  let g4 := g3 ||| (g3 <<< (128*x3 + 8))
  let g5 := g4 ||| (g4 <<< (128*x2 + 16))
  let g6 := g5 ||| (g5 <<< (128*x1 + 32))
  let g7 := g6 ||| (g6 <<< (128*x0 + 64))
  let check (t : ℕ) := decide (norm ≤ 203*t^2) ||
    (let k := total+t; let r := if k%2=0 then (g7 >>> (128*(k/2))) % (2^128) else 0
     masks7.any (fun w => (r ||| w) == w))
  check 1 && check 2

lemma fast7_spec (x0 x1 x2 x3 x4 x5 x6 : ℕ) : fast7 x0 x1 x2 x3 x4 x5 x6 =
    (testLevel 203 masks7 ![x0, x1, x2, x3, x4, x5, x6] 1 && testLevel 203 masks7 ![x0, x1, x2, x3, x4, x5, x6] 2) := by
  simp [fast7,testLevel,sizeSq,Fin.sum_univ_succ,rowMask,rowGrid,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,Fin.succ,add_assoc,Nat.testBit_or]

end HypercubeCount

namespace HypercubeCount
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_0_0 : ∀ x3 : Fin 15, 0 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 0 0 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_0_1 : ∀ x3 : Fin 15, 1 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 0 1 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_0_2 : ∀ x3 : Fin 15, 2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 0 2 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_0_3 : ∀ x3 : Fin 15, 3 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 0 3 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_0_4 : ∀ x3 : Fin 15, 4 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 0 4 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_0_5 : ∀ x3 : Fin 15, 5 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 0 5 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_0_6 : ∀ x3 : Fin 15, 6 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 0 6 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_0_7 : ∀ x3 : Fin 15, 7 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 0 7 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_0_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 0 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_0_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 0 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_0_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 0 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_0_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 0 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_0_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 0 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_0_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 0 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_0_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 0 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_0_0 : ∀ x2 : Fin 15, 0 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 0 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · exact triple_0_0_0
  · exact triple_0_0_1
  · exact triple_0_0_2
  · exact triple_0_0_3
  · exact triple_0_0_4
  · exact triple_0_0_5
  · exact triple_0_0_6
  · exact triple_0_0_7
  · exact triple_0_0_8
  · exact triple_0_0_9
  · exact triple_0_0_10
  · exact triple_0_0_11
  · exact triple_0_0_12
  · exact triple_0_0_13
  · exact triple_0_0_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_1_1 : ∀ x3 : Fin 15, 1 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 1 1 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_1_2 : ∀ x3 : Fin 15, 2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 1 2 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_1_3 : ∀ x3 : Fin 15, 3 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 1 3 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_1_4 : ∀ x3 : Fin 15, 4 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 1 4 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_1_5 : ∀ x3 : Fin 15, 5 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 1 5 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_1_6 : ∀ x3 : Fin 15, 6 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 1 6 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_1_7 : ∀ x3 : Fin 15, 7 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 1 7 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_1_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 1 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_1_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 1 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_1_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 1 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_1_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 1 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_1_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 1 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_1_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 1 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_1_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 1 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_0_1 : ∀ x2 : Fin 15, 1 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 1 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · exact triple_0_1_1
  · exact triple_0_1_2
  · exact triple_0_1_3
  · exact triple_0_1_4
  · exact triple_0_1_5
  · exact triple_0_1_6
  · exact triple_0_1_7
  · exact triple_0_1_8
  · exact triple_0_1_9
  · exact triple_0_1_10
  · exact triple_0_1_11
  · exact triple_0_1_12
  · exact triple_0_1_13
  · exact triple_0_1_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_2_2 : ∀ x3 : Fin 15, 2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 2 2 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_2_3 : ∀ x3 : Fin 15, 3 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 2 3 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_2_4 : ∀ x3 : Fin 15, 4 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 2 4 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_2_5 : ∀ x3 : Fin 15, 5 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 2 5 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_2_6 : ∀ x3 : Fin 15, 6 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 2 6 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_2_7 : ∀ x3 : Fin 15, 7 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 2 7 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_2_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 2 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_2_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 2 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_2_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 2 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_2_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 2 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_2_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 2 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_2_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 2 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_2_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 2 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_0_2 : ∀ x2 : Fin 15, 2 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 2 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · exact triple_0_2_2
  · exact triple_0_2_3
  · exact triple_0_2_4
  · exact triple_0_2_5
  · exact triple_0_2_6
  · exact triple_0_2_7
  · exact triple_0_2_8
  · exact triple_0_2_9
  · exact triple_0_2_10
  · exact triple_0_2_11
  · exact triple_0_2_12
  · exact triple_0_2_13
  · exact triple_0_2_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_3_3 : ∀ x3 : Fin 15, 3 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 3 3 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_3_4 : ∀ x3 : Fin 15, 4 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 3 4 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_3_5 : ∀ x3 : Fin 15, 5 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 3 5 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_3_6 : ∀ x3 : Fin 15, 6 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 3 6 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_3_7 : ∀ x3 : Fin 15, 7 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 3 7 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_3_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 3 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_3_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 3 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_3_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 3 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_3_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 3 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_3_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 3 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_3_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 3 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_3_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 3 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_0_3 : ∀ x2 : Fin 15, 3 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 3 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · exact triple_0_3_3
  · exact triple_0_3_4
  · exact triple_0_3_5
  · exact triple_0_3_6
  · exact triple_0_3_7
  · exact triple_0_3_8
  · exact triple_0_3_9
  · exact triple_0_3_10
  · exact triple_0_3_11
  · exact triple_0_3_12
  · exact triple_0_3_13
  · exact triple_0_3_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_4_4 : ∀ x3 : Fin 15, 4 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 4 4 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_4_5 : ∀ x3 : Fin 15, 5 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 4 5 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_4_6 : ∀ x3 : Fin 15, 6 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 4 6 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_4_7 : ∀ x3 : Fin 15, 7 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 4 7 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_4_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 4 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_4_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 4 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_4_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 4 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_4_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 4 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_4_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 4 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_4_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 4 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_4_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 4 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_0_4 : ∀ x2 : Fin 15, 4 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 4 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_0_4_4
  · exact triple_0_4_5
  · exact triple_0_4_6
  · exact triple_0_4_7
  · exact triple_0_4_8
  · exact triple_0_4_9
  · exact triple_0_4_10
  · exact triple_0_4_11
  · exact triple_0_4_12
  · exact triple_0_4_13
  · exact triple_0_4_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_5_5 : ∀ x3 : Fin 15, 5 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 5 5 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_5_6 : ∀ x3 : Fin 15, 6 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 5 6 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_5_7 : ∀ x3 : Fin 15, 7 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 5 7 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_5_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 5 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_5_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 5 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_5_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 5 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_5_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 5 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_5_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 5 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_5_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 5 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_5_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 5 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_0_5 : ∀ x2 : Fin 15, 5 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 5 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_0_5_5
  · exact triple_0_5_6
  · exact triple_0_5_7
  · exact triple_0_5_8
  · exact triple_0_5_9
  · exact triple_0_5_10
  · exact triple_0_5_11
  · exact triple_0_5_12
  · exact triple_0_5_13
  · exact triple_0_5_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_6_6 : ∀ x3 : Fin 15, 6 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 6 6 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_6_7 : ∀ x3 : Fin 15, 7 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 6 7 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_6_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 6 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_6_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 6 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_6_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 6 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_6_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 6 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_6_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 6 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_6_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 6 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_6_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 6 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_0_6 : ∀ x2 : Fin 15, 6 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 6 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_0_6_6
  · exact triple_0_6_7
  · exact triple_0_6_8
  · exact triple_0_6_9
  · exact triple_0_6_10
  · exact triple_0_6_11
  · exact triple_0_6_12
  · exact triple_0_6_13
  · exact triple_0_6_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_7_7 : ∀ x3 : Fin 15, 7 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 7 7 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_7_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 7 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_7_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 7 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_7_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 7 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_7_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 7 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_7_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 7 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_7_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 7 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_7_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 7 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_0_7 : ∀ x2 : Fin 15, 7 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 7 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_0_7_7
  · exact triple_0_7_8
  · exact triple_0_7_9
  · exact triple_0_7_10
  · exact triple_0_7_11
  · exact triple_0_7_12
  · exact triple_0_7_13
  · exact triple_0_7_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_8_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 8 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_8_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 8 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_8_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 8 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_8_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 8 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_8_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 8 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_8_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 8 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_8_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 8 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_0_8 : ∀ x2 : Fin 15, 8 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 8 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_0_8_8
  · exact triple_0_8_9
  · exact triple_0_8_10
  · exact triple_0_8_11
  · exact triple_0_8_12
  · exact triple_0_8_13
  · exact triple_0_8_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_9_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 9 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_9_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 9 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_9_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 9 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_9_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 9 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_9_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 9 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_9_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 9 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_0_9 : ∀ x2 : Fin 15, 9 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 9 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_0_9_9
  · exact triple_0_9_10
  · exact triple_0_9_11
  · exact triple_0_9_12
  · exact triple_0_9_13
  · exact triple_0_9_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_10_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 10 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_10_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 10 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_10_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 10 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_10_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 10 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_10_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 10 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_0_10 : ∀ x2 : Fin 15, 10 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 10 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_0_10_10
  · exact triple_0_10_11
  · exact triple_0_10_12
  · exact triple_0_10_13
  · exact triple_0_10_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_11_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 11 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_11_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 11 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_11_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 11 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_11_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 11 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_0_11 : ∀ x2 : Fin 15, 11 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 11 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_0_11_11
  · exact triple_0_11_12
  · exact triple_0_11_13
  · exact triple_0_11_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_12_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 12 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_12_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 12 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_12_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 12 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_0_12 : ∀ x2 : Fin 15, 12 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 12 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_0_12_12
  · exact triple_0_12_13
  · exact triple_0_12_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_13_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 13 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_13_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 13 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_0_13 : ∀ x2 : Fin 15, 13 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 13 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_0_13_13
  · exact triple_0_13_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_0_14_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 14 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_0_14 : ∀ x2 : Fin 15, 14 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 14 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_0_14_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma single_0 : ∀ x1 : Fin 15, 0 ≤ x1 → ∀ x2 : Fin 15, x1 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 0 x1 x2 x3 x4 x5 x6 = true := by
  intro x1 h
  fin_cases x1
  · exact pair_0_0
  · exact pair_0_1
  · exact pair_0_2
  · exact pair_0_3
  · exact pair_0_4
  · exact pair_0_5
  · exact pair_0_6
  · exact pair_0_7
  · exact pair_0_8
  · exact pair_0_9
  · exact pair_0_10
  · exact pair_0_11
  · exact pair_0_12
  · exact pair_0_13
  · exact pair_0_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_1_1 : ∀ x3 : Fin 15, 1 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 1 1 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_1_2 : ∀ x3 : Fin 15, 2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 1 2 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_1_3 : ∀ x3 : Fin 15, 3 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 1 3 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_1_4 : ∀ x3 : Fin 15, 4 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 1 4 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_1_5 : ∀ x3 : Fin 15, 5 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 1 5 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_1_6 : ∀ x3 : Fin 15, 6 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 1 6 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_1_7 : ∀ x3 : Fin 15, 7 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 1 7 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_1_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 1 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_1_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 1 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_1_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 1 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_1_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 1 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_1_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 1 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_1_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 1 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_1_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 1 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_1_1 : ∀ x2 : Fin 15, 1 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 1 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · exact triple_1_1_1
  · exact triple_1_1_2
  · exact triple_1_1_3
  · exact triple_1_1_4
  · exact triple_1_1_5
  · exact triple_1_1_6
  · exact triple_1_1_7
  · exact triple_1_1_8
  · exact triple_1_1_9
  · exact triple_1_1_10
  · exact triple_1_1_11
  · exact triple_1_1_12
  · exact triple_1_1_13
  · exact triple_1_1_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_2_2 : ∀ x3 : Fin 15, 2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 2 2 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_2_3 : ∀ x3 : Fin 15, 3 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 2 3 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_2_4 : ∀ x3 : Fin 15, 4 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 2 4 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_2_5 : ∀ x3 : Fin 15, 5 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 2 5 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_2_6 : ∀ x3 : Fin 15, 6 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 2 6 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_2_7 : ∀ x3 : Fin 15, 7 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 2 7 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_2_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 2 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_2_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 2 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_2_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 2 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_2_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 2 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_2_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 2 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_2_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 2 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_2_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 2 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_1_2 : ∀ x2 : Fin 15, 2 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 2 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · exact triple_1_2_2
  · exact triple_1_2_3
  · exact triple_1_2_4
  · exact triple_1_2_5
  · exact triple_1_2_6
  · exact triple_1_2_7
  · exact triple_1_2_8
  · exact triple_1_2_9
  · exact triple_1_2_10
  · exact triple_1_2_11
  · exact triple_1_2_12
  · exact triple_1_2_13
  · exact triple_1_2_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_3_3 : ∀ x3 : Fin 15, 3 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 3 3 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_3_4 : ∀ x3 : Fin 15, 4 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 3 4 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_3_5 : ∀ x3 : Fin 15, 5 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 3 5 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_3_6 : ∀ x3 : Fin 15, 6 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 3 6 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_3_7 : ∀ x3 : Fin 15, 7 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 3 7 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_3_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 3 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_3_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 3 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_3_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 3 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_3_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 3 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_3_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 3 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_3_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 3 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_3_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 3 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_1_3 : ∀ x2 : Fin 15, 3 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 3 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · exact triple_1_3_3
  · exact triple_1_3_4
  · exact triple_1_3_5
  · exact triple_1_3_6
  · exact triple_1_3_7
  · exact triple_1_3_8
  · exact triple_1_3_9
  · exact triple_1_3_10
  · exact triple_1_3_11
  · exact triple_1_3_12
  · exact triple_1_3_13
  · exact triple_1_3_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_4_4 : ∀ x3 : Fin 15, 4 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 4 4 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_4_5 : ∀ x3 : Fin 15, 5 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 4 5 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_4_6 : ∀ x3 : Fin 15, 6 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 4 6 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_4_7 : ∀ x3 : Fin 15, 7 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 4 7 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_4_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 4 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_4_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 4 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_4_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 4 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_4_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 4 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_4_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 4 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_4_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 4 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_4_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 4 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_1_4 : ∀ x2 : Fin 15, 4 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 4 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_1_4_4
  · exact triple_1_4_5
  · exact triple_1_4_6
  · exact triple_1_4_7
  · exact triple_1_4_8
  · exact triple_1_4_9
  · exact triple_1_4_10
  · exact triple_1_4_11
  · exact triple_1_4_12
  · exact triple_1_4_13
  · exact triple_1_4_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_5_5 : ∀ x3 : Fin 15, 5 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 5 5 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_5_6 : ∀ x3 : Fin 15, 6 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 5 6 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_5_7 : ∀ x3 : Fin 15, 7 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 5 7 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_5_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 5 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_5_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 5 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_5_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 5 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_5_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 5 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_5_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 5 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_5_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 5 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_5_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 5 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_1_5 : ∀ x2 : Fin 15, 5 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 5 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_1_5_5
  · exact triple_1_5_6
  · exact triple_1_5_7
  · exact triple_1_5_8
  · exact triple_1_5_9
  · exact triple_1_5_10
  · exact triple_1_5_11
  · exact triple_1_5_12
  · exact triple_1_5_13
  · exact triple_1_5_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_6_6 : ∀ x3 : Fin 15, 6 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 6 6 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_6_7 : ∀ x3 : Fin 15, 7 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 6 7 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_6_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 6 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_6_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 6 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_6_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 6 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_6_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 6 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_6_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 6 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_6_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 6 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_6_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 6 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_1_6 : ∀ x2 : Fin 15, 6 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 6 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_1_6_6
  · exact triple_1_6_7
  · exact triple_1_6_8
  · exact triple_1_6_9
  · exact triple_1_6_10
  · exact triple_1_6_11
  · exact triple_1_6_12
  · exact triple_1_6_13
  · exact triple_1_6_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_7_7 : ∀ x3 : Fin 15, 7 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 7 7 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_7_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 7 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_7_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 7 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_7_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 7 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_7_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 7 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_7_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 7 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_7_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 7 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_7_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 7 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_1_7 : ∀ x2 : Fin 15, 7 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 7 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_1_7_7
  · exact triple_1_7_8
  · exact triple_1_7_9
  · exact triple_1_7_10
  · exact triple_1_7_11
  · exact triple_1_7_12
  · exact triple_1_7_13
  · exact triple_1_7_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_8_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 8 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_8_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 8 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_8_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 8 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_8_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 8 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_8_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 8 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_8_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 8 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_8_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 8 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_1_8 : ∀ x2 : Fin 15, 8 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 8 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_1_8_8
  · exact triple_1_8_9
  · exact triple_1_8_10
  · exact triple_1_8_11
  · exact triple_1_8_12
  · exact triple_1_8_13
  · exact triple_1_8_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_9_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 9 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_9_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 9 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_9_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 9 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_9_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 9 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_9_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 9 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_9_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 9 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_1_9 : ∀ x2 : Fin 15, 9 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 9 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_1_9_9
  · exact triple_1_9_10
  · exact triple_1_9_11
  · exact triple_1_9_12
  · exact triple_1_9_13
  · exact triple_1_9_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_10_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 10 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_10_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 10 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_10_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 10 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_10_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 10 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_10_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 10 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_1_10 : ∀ x2 : Fin 15, 10 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 10 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_1_10_10
  · exact triple_1_10_11
  · exact triple_1_10_12
  · exact triple_1_10_13
  · exact triple_1_10_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_11_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 11 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_11_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 11 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_11_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 11 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_11_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 11 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_1_11 : ∀ x2 : Fin 15, 11 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 11 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_1_11_11
  · exact triple_1_11_12
  · exact triple_1_11_13
  · exact triple_1_11_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_12_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 12 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_12_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 12 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_12_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 12 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_1_12 : ∀ x2 : Fin 15, 12 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 12 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_1_12_12
  · exact triple_1_12_13
  · exact triple_1_12_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_13_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 13 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_13_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 13 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_1_13 : ∀ x2 : Fin 15, 13 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 13 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_1_13_13
  · exact triple_1_13_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_1_14_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 14 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_1_14 : ∀ x2 : Fin 15, 14 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 14 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_1_14_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma single_1 : ∀ x1 : Fin 15, 1 ≤ x1 → ∀ x2 : Fin 15, x1 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 1 x1 x2 x3 x4 x5 x6 = true := by
  intro x1 h
  fin_cases x1
  · contradiction
  · exact pair_1_1
  · exact pair_1_2
  · exact pair_1_3
  · exact pair_1_4
  · exact pair_1_5
  · exact pair_1_6
  · exact pair_1_7
  · exact pair_1_8
  · exact pair_1_9
  · exact pair_1_10
  · exact pair_1_11
  · exact pair_1_12
  · exact pair_1_13
  · exact pair_1_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_2_2 : ∀ x3 : Fin 15, 2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 2 2 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_2_3 : ∀ x3 : Fin 15, 3 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 2 3 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_2_4 : ∀ x3 : Fin 15, 4 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 2 4 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_2_5 : ∀ x3 : Fin 15, 5 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 2 5 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_2_6 : ∀ x3 : Fin 15, 6 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 2 6 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_2_7 : ∀ x3 : Fin 15, 7 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 2 7 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_2_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 2 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_2_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 2 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_2_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 2 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_2_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 2 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_2_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 2 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_2_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 2 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_2_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 2 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_2_2 : ∀ x2 : Fin 15, 2 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 2 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · exact triple_2_2_2
  · exact triple_2_2_3
  · exact triple_2_2_4
  · exact triple_2_2_5
  · exact triple_2_2_6
  · exact triple_2_2_7
  · exact triple_2_2_8
  · exact triple_2_2_9
  · exact triple_2_2_10
  · exact triple_2_2_11
  · exact triple_2_2_12
  · exact triple_2_2_13
  · exact triple_2_2_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_3_3 : ∀ x3 : Fin 15, 3 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 3 3 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_3_4 : ∀ x3 : Fin 15, 4 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 3 4 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_3_5 : ∀ x3 : Fin 15, 5 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 3 5 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_3_6 : ∀ x3 : Fin 15, 6 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 3 6 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_3_7 : ∀ x3 : Fin 15, 7 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 3 7 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_3_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 3 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_3_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 3 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_3_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 3 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_3_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 3 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_3_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 3 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_3_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 3 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_3_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 3 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_2_3 : ∀ x2 : Fin 15, 3 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 3 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · exact triple_2_3_3
  · exact triple_2_3_4
  · exact triple_2_3_5
  · exact triple_2_3_6
  · exact triple_2_3_7
  · exact triple_2_3_8
  · exact triple_2_3_9
  · exact triple_2_3_10
  · exact triple_2_3_11
  · exact triple_2_3_12
  · exact triple_2_3_13
  · exact triple_2_3_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_4_4 : ∀ x3 : Fin 15, 4 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 4 4 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_4_5 : ∀ x3 : Fin 15, 5 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 4 5 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_4_6 : ∀ x3 : Fin 15, 6 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 4 6 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_4_7 : ∀ x3 : Fin 15, 7 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 4 7 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_4_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 4 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_4_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 4 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_4_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 4 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_4_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 4 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_4_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 4 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_4_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 4 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_4_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 4 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_2_4 : ∀ x2 : Fin 15, 4 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 4 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_2_4_4
  · exact triple_2_4_5
  · exact triple_2_4_6
  · exact triple_2_4_7
  · exact triple_2_4_8
  · exact triple_2_4_9
  · exact triple_2_4_10
  · exact triple_2_4_11
  · exact triple_2_4_12
  · exact triple_2_4_13
  · exact triple_2_4_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_5_5 : ∀ x3 : Fin 15, 5 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 5 5 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_5_6 : ∀ x3 : Fin 15, 6 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 5 6 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_5_7 : ∀ x3 : Fin 15, 7 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 5 7 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_5_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 5 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_5_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 5 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_5_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 5 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_5_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 5 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_5_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 5 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_5_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 5 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_5_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 5 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_2_5 : ∀ x2 : Fin 15, 5 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 5 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_2_5_5
  · exact triple_2_5_6
  · exact triple_2_5_7
  · exact triple_2_5_8
  · exact triple_2_5_9
  · exact triple_2_5_10
  · exact triple_2_5_11
  · exact triple_2_5_12
  · exact triple_2_5_13
  · exact triple_2_5_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_6_6 : ∀ x3 : Fin 15, 6 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 6 6 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_6_7 : ∀ x3 : Fin 15, 7 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 6 7 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_6_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 6 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_6_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 6 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_6_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 6 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_6_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 6 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_6_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 6 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_6_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 6 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_6_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 6 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_2_6 : ∀ x2 : Fin 15, 6 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 6 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_2_6_6
  · exact triple_2_6_7
  · exact triple_2_6_8
  · exact triple_2_6_9
  · exact triple_2_6_10
  · exact triple_2_6_11
  · exact triple_2_6_12
  · exact triple_2_6_13
  · exact triple_2_6_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_7_7 : ∀ x3 : Fin 15, 7 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 7 7 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_7_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 7 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_7_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 7 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_7_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 7 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_7_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 7 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_7_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 7 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_7_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 7 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_7_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 7 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_2_7 : ∀ x2 : Fin 15, 7 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 7 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_2_7_7
  · exact triple_2_7_8
  · exact triple_2_7_9
  · exact triple_2_7_10
  · exact triple_2_7_11
  · exact triple_2_7_12
  · exact triple_2_7_13
  · exact triple_2_7_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_8_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 8 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_8_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 8 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_8_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 8 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_8_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 8 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_8_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 8 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_8_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 8 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_8_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 8 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_2_8 : ∀ x2 : Fin 15, 8 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 8 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_2_8_8
  · exact triple_2_8_9
  · exact triple_2_8_10
  · exact triple_2_8_11
  · exact triple_2_8_12
  · exact triple_2_8_13
  · exact triple_2_8_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_9_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 9 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_9_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 9 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_9_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 9 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_9_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 9 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_9_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 9 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_9_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 9 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_2_9 : ∀ x2 : Fin 15, 9 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 9 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_2_9_9
  · exact triple_2_9_10
  · exact triple_2_9_11
  · exact triple_2_9_12
  · exact triple_2_9_13
  · exact triple_2_9_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_10_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 10 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_10_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 10 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_10_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 10 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_10_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 10 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_10_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 10 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_2_10 : ∀ x2 : Fin 15, 10 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 10 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_2_10_10
  · exact triple_2_10_11
  · exact triple_2_10_12
  · exact triple_2_10_13
  · exact triple_2_10_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_11_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 11 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_11_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 11 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_11_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 11 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_11_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 11 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_2_11 : ∀ x2 : Fin 15, 11 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 11 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_2_11_11
  · exact triple_2_11_12
  · exact triple_2_11_13
  · exact triple_2_11_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_12_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 12 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_12_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 12 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_12_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 12 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_2_12 : ∀ x2 : Fin 15, 12 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 12 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_2_12_12
  · exact triple_2_12_13
  · exact triple_2_12_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_13_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 13 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_13_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 13 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_2_13 : ∀ x2 : Fin 15, 13 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 13 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_2_13_13
  · exact triple_2_13_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_2_14_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 14 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_2_14 : ∀ x2 : Fin 15, 14 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 14 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_2_14_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma single_2 : ∀ x1 : Fin 15, 2 ≤ x1 → ∀ x2 : Fin 15, x1 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 2 x1 x2 x3 x4 x5 x6 = true := by
  intro x1 h
  fin_cases x1
  · contradiction
  · contradiction
  · exact pair_2_2
  · exact pair_2_3
  · exact pair_2_4
  · exact pair_2_5
  · exact pair_2_6
  · exact pair_2_7
  · exact pair_2_8
  · exact pair_2_9
  · exact pair_2_10
  · exact pair_2_11
  · exact pair_2_12
  · exact pair_2_13
  · exact pair_2_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_3_3 : ∀ x3 : Fin 15, 3 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 3 3 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_3_4 : ∀ x3 : Fin 15, 4 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 3 4 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_3_5 : ∀ x3 : Fin 15, 5 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 3 5 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_3_6 : ∀ x3 : Fin 15, 6 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 3 6 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_3_7 : ∀ x3 : Fin 15, 7 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 3 7 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_3_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 3 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_3_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 3 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_3_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 3 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_3_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 3 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_3_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 3 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_3_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 3 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_3_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 3 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_3_3 : ∀ x2 : Fin 15, 3 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 3 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · exact triple_3_3_3
  · exact triple_3_3_4
  · exact triple_3_3_5
  · exact triple_3_3_6
  · exact triple_3_3_7
  · exact triple_3_3_8
  · exact triple_3_3_9
  · exact triple_3_3_10
  · exact triple_3_3_11
  · exact triple_3_3_12
  · exact triple_3_3_13
  · exact triple_3_3_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_4_4 : ∀ x3 : Fin 15, 4 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 4 4 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_4_5 : ∀ x3 : Fin 15, 5 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 4 5 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_4_6 : ∀ x3 : Fin 15, 6 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 4 6 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_4_7 : ∀ x3 : Fin 15, 7 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 4 7 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_4_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 4 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_4_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 4 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_4_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 4 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_4_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 4 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_4_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 4 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_4_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 4 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_4_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 4 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_3_4 : ∀ x2 : Fin 15, 4 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 4 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_3_4_4
  · exact triple_3_4_5
  · exact triple_3_4_6
  · exact triple_3_4_7
  · exact triple_3_4_8
  · exact triple_3_4_9
  · exact triple_3_4_10
  · exact triple_3_4_11
  · exact triple_3_4_12
  · exact triple_3_4_13
  · exact triple_3_4_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_5_5 : ∀ x3 : Fin 15, 5 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 5 5 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_5_6 : ∀ x3 : Fin 15, 6 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 5 6 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_5_7 : ∀ x3 : Fin 15, 7 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 5 7 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_5_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 5 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_5_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 5 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_5_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 5 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_5_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 5 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_5_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 5 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_5_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 5 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_5_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 5 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_3_5 : ∀ x2 : Fin 15, 5 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 5 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_3_5_5
  · exact triple_3_5_6
  · exact triple_3_5_7
  · exact triple_3_5_8
  · exact triple_3_5_9
  · exact triple_3_5_10
  · exact triple_3_5_11
  · exact triple_3_5_12
  · exact triple_3_5_13
  · exact triple_3_5_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_6_6 : ∀ x3 : Fin 15, 6 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 6 6 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_6_7 : ∀ x3 : Fin 15, 7 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 6 7 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_6_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 6 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_6_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 6 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_6_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 6 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_6_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 6 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_6_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 6 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_6_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 6 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_6_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 6 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_3_6 : ∀ x2 : Fin 15, 6 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 6 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_3_6_6
  · exact triple_3_6_7
  · exact triple_3_6_8
  · exact triple_3_6_9
  · exact triple_3_6_10
  · exact triple_3_6_11
  · exact triple_3_6_12
  · exact triple_3_6_13
  · exact triple_3_6_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_7_7 : ∀ x3 : Fin 15, 7 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 7 7 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_7_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 7 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_7_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 7 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_7_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 7 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_7_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 7 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_7_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 7 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_7_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 7 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_7_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 7 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_3_7 : ∀ x2 : Fin 15, 7 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 7 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_3_7_7
  · exact triple_3_7_8
  · exact triple_3_7_9
  · exact triple_3_7_10
  · exact triple_3_7_11
  · exact triple_3_7_12
  · exact triple_3_7_13
  · exact triple_3_7_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_8_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 8 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_8_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 8 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_8_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 8 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_8_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 8 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_8_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 8 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_8_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 8 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_8_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 8 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_3_8 : ∀ x2 : Fin 15, 8 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 8 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_3_8_8
  · exact triple_3_8_9
  · exact triple_3_8_10
  · exact triple_3_8_11
  · exact triple_3_8_12
  · exact triple_3_8_13
  · exact triple_3_8_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_9_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 9 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_9_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 9 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_9_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 9 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_9_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 9 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_9_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 9 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_9_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 9 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_3_9 : ∀ x2 : Fin 15, 9 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 9 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_3_9_9
  · exact triple_3_9_10
  · exact triple_3_9_11
  · exact triple_3_9_12
  · exact triple_3_9_13
  · exact triple_3_9_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_10_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 10 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_10_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 10 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_10_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 10 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_10_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 10 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_10_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 10 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_3_10 : ∀ x2 : Fin 15, 10 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 10 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_3_10_10
  · exact triple_3_10_11
  · exact triple_3_10_12
  · exact triple_3_10_13
  · exact triple_3_10_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_11_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 11 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_11_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 11 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_11_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 11 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_11_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 11 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_3_11 : ∀ x2 : Fin 15, 11 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 11 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_3_11_11
  · exact triple_3_11_12
  · exact triple_3_11_13
  · exact triple_3_11_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_12_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 12 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_12_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 12 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_12_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 12 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_3_12 : ∀ x2 : Fin 15, 12 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 12 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_3_12_12
  · exact triple_3_12_13
  · exact triple_3_12_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_13_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 13 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_13_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 13 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_3_13 : ∀ x2 : Fin 15, 13 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 13 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_3_13_13
  · exact triple_3_13_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_3_14_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 14 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_3_14 : ∀ x2 : Fin 15, 14 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 14 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_3_14_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma single_3 : ∀ x1 : Fin 15, 3 ≤ x1 → ∀ x2 : Fin 15, x1 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 3 x1 x2 x3 x4 x5 x6 = true := by
  intro x1 h
  fin_cases x1
  · contradiction
  · contradiction
  · contradiction
  · exact pair_3_3
  · exact pair_3_4
  · exact pair_3_5
  · exact pair_3_6
  · exact pair_3_7
  · exact pair_3_8
  · exact pair_3_9
  · exact pair_3_10
  · exact pair_3_11
  · exact pair_3_12
  · exact pair_3_13
  · exact pair_3_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_4_4 : ∀ x3 : Fin 15, 4 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 4 4 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_4_5 : ∀ x3 : Fin 15, 5 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 4 5 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_4_6 : ∀ x3 : Fin 15, 6 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 4 6 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_4_7 : ∀ x3 : Fin 15, 7 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 4 7 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_4_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 4 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_4_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 4 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_4_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 4 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_4_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 4 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_4_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 4 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_4_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 4 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_4_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 4 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_4_4 : ∀ x2 : Fin 15, 4 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 4 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_4_4_4
  · exact triple_4_4_5
  · exact triple_4_4_6
  · exact triple_4_4_7
  · exact triple_4_4_8
  · exact triple_4_4_9
  · exact triple_4_4_10
  · exact triple_4_4_11
  · exact triple_4_4_12
  · exact triple_4_4_13
  · exact triple_4_4_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_5_5 : ∀ x3 : Fin 15, 5 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 5 5 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_5_6 : ∀ x3 : Fin 15, 6 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 5 6 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_5_7 : ∀ x3 : Fin 15, 7 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 5 7 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_5_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 5 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_5_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 5 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_5_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 5 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_5_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 5 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_5_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 5 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_5_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 5 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_5_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 5 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_4_5 : ∀ x2 : Fin 15, 5 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 5 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_4_5_5
  · exact triple_4_5_6
  · exact triple_4_5_7
  · exact triple_4_5_8
  · exact triple_4_5_9
  · exact triple_4_5_10
  · exact triple_4_5_11
  · exact triple_4_5_12
  · exact triple_4_5_13
  · exact triple_4_5_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_6_6 : ∀ x3 : Fin 15, 6 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 6 6 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_6_7 : ∀ x3 : Fin 15, 7 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 6 7 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_6_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 6 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_6_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 6 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_6_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 6 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_6_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 6 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_6_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 6 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_6_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 6 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_6_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 6 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_4_6 : ∀ x2 : Fin 15, 6 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 6 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_4_6_6
  · exact triple_4_6_7
  · exact triple_4_6_8
  · exact triple_4_6_9
  · exact triple_4_6_10
  · exact triple_4_6_11
  · exact triple_4_6_12
  · exact triple_4_6_13
  · exact triple_4_6_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_7_7 : ∀ x3 : Fin 15, 7 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 7 7 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_7_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 7 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_7_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 7 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_7_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 7 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_7_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 7 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_7_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 7 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_7_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 7 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_7_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 7 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_4_7 : ∀ x2 : Fin 15, 7 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 7 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_4_7_7
  · exact triple_4_7_8
  · exact triple_4_7_9
  · exact triple_4_7_10
  · exact triple_4_7_11
  · exact triple_4_7_12
  · exact triple_4_7_13
  · exact triple_4_7_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_8_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 8 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_8_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 8 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_8_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 8 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_8_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 8 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_8_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 8 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_8_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 8 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_8_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 8 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_4_8 : ∀ x2 : Fin 15, 8 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 8 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_4_8_8
  · exact triple_4_8_9
  · exact triple_4_8_10
  · exact triple_4_8_11
  · exact triple_4_8_12
  · exact triple_4_8_13
  · exact triple_4_8_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_9_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 9 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_9_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 9 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_9_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 9 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_9_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 9 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_9_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 9 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_9_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 9 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_4_9 : ∀ x2 : Fin 15, 9 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 9 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_4_9_9
  · exact triple_4_9_10
  · exact triple_4_9_11
  · exact triple_4_9_12
  · exact triple_4_9_13
  · exact triple_4_9_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_10_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 10 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_10_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 10 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_10_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 10 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_10_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 10 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_10_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 10 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_4_10 : ∀ x2 : Fin 15, 10 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 10 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_4_10_10
  · exact triple_4_10_11
  · exact triple_4_10_12
  · exact triple_4_10_13
  · exact triple_4_10_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_11_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 11 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_11_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 11 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_11_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 11 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_11_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 11 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_4_11 : ∀ x2 : Fin 15, 11 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 11 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_4_11_11
  · exact triple_4_11_12
  · exact triple_4_11_13
  · exact triple_4_11_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_12_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 12 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_12_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 12 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_12_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 12 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_4_12 : ∀ x2 : Fin 15, 12 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 12 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_4_12_12
  · exact triple_4_12_13
  · exact triple_4_12_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_13_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 13 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_13_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 13 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_4_13 : ∀ x2 : Fin 15, 13 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 13 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_4_13_13
  · exact triple_4_13_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_4_14_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 14 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_4_14 : ∀ x2 : Fin 15, 14 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 14 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_4_14_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma single_4 : ∀ x1 : Fin 15, 4 ≤ x1 → ∀ x2 : Fin 15, x1 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 4 x1 x2 x3 x4 x5 x6 = true := by
  intro x1 h
  fin_cases x1
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact pair_4_4
  · exact pair_4_5
  · exact pair_4_6
  · exact pair_4_7
  · exact pair_4_8
  · exact pair_4_9
  · exact pair_4_10
  · exact pair_4_11
  · exact pair_4_12
  · exact pair_4_13
  · exact pair_4_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_5_5 : ∀ x3 : Fin 15, 5 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 5 5 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_5_6 : ∀ x3 : Fin 15, 6 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 5 6 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_5_7 : ∀ x3 : Fin 15, 7 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 5 7 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_5_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 5 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_5_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 5 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_5_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 5 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_5_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 5 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_5_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 5 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_5_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 5 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_5_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 5 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_5_5 : ∀ x2 : Fin 15, 5 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 5 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_5_5_5
  · exact triple_5_5_6
  · exact triple_5_5_7
  · exact triple_5_5_8
  · exact triple_5_5_9
  · exact triple_5_5_10
  · exact triple_5_5_11
  · exact triple_5_5_12
  · exact triple_5_5_13
  · exact triple_5_5_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_6_6 : ∀ x3 : Fin 15, 6 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 6 6 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_6_7 : ∀ x3 : Fin 15, 7 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 6 7 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_6_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 6 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_6_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 6 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_6_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 6 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_6_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 6 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_6_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 6 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_6_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 6 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_6_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 6 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_5_6 : ∀ x2 : Fin 15, 6 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 6 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_5_6_6
  · exact triple_5_6_7
  · exact triple_5_6_8
  · exact triple_5_6_9
  · exact triple_5_6_10
  · exact triple_5_6_11
  · exact triple_5_6_12
  · exact triple_5_6_13
  · exact triple_5_6_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_7_7 : ∀ x3 : Fin 15, 7 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 7 7 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_7_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 7 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_7_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 7 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_7_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 7 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_7_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 7 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_7_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 7 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_7_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 7 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_7_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 7 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_5_7 : ∀ x2 : Fin 15, 7 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 7 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_5_7_7
  · exact triple_5_7_8
  · exact triple_5_7_9
  · exact triple_5_7_10
  · exact triple_5_7_11
  · exact triple_5_7_12
  · exact triple_5_7_13
  · exact triple_5_7_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_8_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 8 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_8_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 8 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_8_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 8 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_8_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 8 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_8_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 8 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_8_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 8 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_8_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 8 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_5_8 : ∀ x2 : Fin 15, 8 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 8 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_5_8_8
  · exact triple_5_8_9
  · exact triple_5_8_10
  · exact triple_5_8_11
  · exact triple_5_8_12
  · exact triple_5_8_13
  · exact triple_5_8_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_9_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 9 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_9_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 9 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_9_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 9 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_9_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 9 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_9_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 9 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_9_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 9 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_5_9 : ∀ x2 : Fin 15, 9 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 9 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_5_9_9
  · exact triple_5_9_10
  · exact triple_5_9_11
  · exact triple_5_9_12
  · exact triple_5_9_13
  · exact triple_5_9_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_10_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 10 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_10_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 10 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_10_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 10 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_10_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 10 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_10_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 10 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_5_10 : ∀ x2 : Fin 15, 10 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 10 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_5_10_10
  · exact triple_5_10_11
  · exact triple_5_10_12
  · exact triple_5_10_13
  · exact triple_5_10_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_11_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 11 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_11_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 11 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_11_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 11 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_11_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 11 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_5_11 : ∀ x2 : Fin 15, 11 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 11 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_5_11_11
  · exact triple_5_11_12
  · exact triple_5_11_13
  · exact triple_5_11_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_12_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 12 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_12_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 12 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_12_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 12 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_5_12 : ∀ x2 : Fin 15, 12 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 12 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_5_12_12
  · exact triple_5_12_13
  · exact triple_5_12_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_13_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 13 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_13_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 13 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_5_13 : ∀ x2 : Fin 15, 13 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 13 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_5_13_13
  · exact triple_5_13_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_5_14_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 14 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_5_14 : ∀ x2 : Fin 15, 14 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 14 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_5_14_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma single_5 : ∀ x1 : Fin 15, 5 ≤ x1 → ∀ x2 : Fin 15, x1 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 5 x1 x2 x3 x4 x5 x6 = true := by
  intro x1 h
  fin_cases x1
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact pair_5_5
  · exact pair_5_6
  · exact pair_5_7
  · exact pair_5_8
  · exact pair_5_9
  · exact pair_5_10
  · exact pair_5_11
  · exact pair_5_12
  · exact pair_5_13
  · exact pair_5_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_6_6 : ∀ x3 : Fin 15, 6 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 6 6 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_6_7 : ∀ x3 : Fin 15, 7 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 6 7 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_6_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 6 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_6_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 6 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_6_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 6 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_6_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 6 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_6_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 6 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_6_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 6 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_6_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 6 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_6_6 : ∀ x2 : Fin 15, 6 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 6 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_6_6_6
  · exact triple_6_6_7
  · exact triple_6_6_8
  · exact triple_6_6_9
  · exact triple_6_6_10
  · exact triple_6_6_11
  · exact triple_6_6_12
  · exact triple_6_6_13
  · exact triple_6_6_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_7_7 : ∀ x3 : Fin 15, 7 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 7 7 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_7_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 7 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_7_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 7 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_7_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 7 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_7_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 7 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_7_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 7 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_7_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 7 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_7_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 7 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_6_7 : ∀ x2 : Fin 15, 7 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 7 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_6_7_7
  · exact triple_6_7_8
  · exact triple_6_7_9
  · exact triple_6_7_10
  · exact triple_6_7_11
  · exact triple_6_7_12
  · exact triple_6_7_13
  · exact triple_6_7_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_8_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 8 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_8_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 8 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_8_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 8 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_8_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 8 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_8_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 8 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_8_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 8 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_8_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 8 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_6_8 : ∀ x2 : Fin 15, 8 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 8 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_6_8_8
  · exact triple_6_8_9
  · exact triple_6_8_10
  · exact triple_6_8_11
  · exact triple_6_8_12
  · exact triple_6_8_13
  · exact triple_6_8_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_9_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 9 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_9_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 9 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_9_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 9 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_9_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 9 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_9_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 9 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_9_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 9 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_6_9 : ∀ x2 : Fin 15, 9 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 9 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_6_9_9
  · exact triple_6_9_10
  · exact triple_6_9_11
  · exact triple_6_9_12
  · exact triple_6_9_13
  · exact triple_6_9_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_10_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 10 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_10_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 10 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_10_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 10 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_10_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 10 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_10_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 10 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_6_10 : ∀ x2 : Fin 15, 10 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 10 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_6_10_10
  · exact triple_6_10_11
  · exact triple_6_10_12
  · exact triple_6_10_13
  · exact triple_6_10_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_11_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 11 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_11_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 11 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_11_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 11 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_11_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 11 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_6_11 : ∀ x2 : Fin 15, 11 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 11 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_6_11_11
  · exact triple_6_11_12
  · exact triple_6_11_13
  · exact triple_6_11_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_12_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 12 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_12_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 12 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_12_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 12 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_6_12 : ∀ x2 : Fin 15, 12 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 12 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_6_12_12
  · exact triple_6_12_13
  · exact triple_6_12_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_13_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 13 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_13_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 13 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_6_13 : ∀ x2 : Fin 15, 13 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 13 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_6_13_13
  · exact triple_6_13_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_6_14_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 14 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_6_14 : ∀ x2 : Fin 15, 14 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 14 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_6_14_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma single_6 : ∀ x1 : Fin 15, 6 ≤ x1 → ∀ x2 : Fin 15, x1 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 6 x1 x2 x3 x4 x5 x6 = true := by
  intro x1 h
  fin_cases x1
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact pair_6_6
  · exact pair_6_7
  · exact pair_6_8
  · exact pair_6_9
  · exact pair_6_10
  · exact pair_6_11
  · exact pair_6_12
  · exact pair_6_13
  · exact pair_6_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_7_7_7 : ∀ x3 : Fin 15, 7 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 7 7 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_7_7_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 7 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_7_7_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 7 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_7_7_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 7 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_7_7_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 7 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_7_7_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 7 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_7_7_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 7 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_7_7_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 7 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_7_7 : ∀ x2 : Fin 15, 7 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 7 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_7_7_7
  · exact triple_7_7_8
  · exact triple_7_7_9
  · exact triple_7_7_10
  · exact triple_7_7_11
  · exact triple_7_7_12
  · exact triple_7_7_13
  · exact triple_7_7_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_7_8_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 8 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_7_8_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 8 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_7_8_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 8 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_7_8_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 8 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_7_8_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 8 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_7_8_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 8 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_7_8_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 8 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_7_8 : ∀ x2 : Fin 15, 8 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 8 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_7_8_8
  · exact triple_7_8_9
  · exact triple_7_8_10
  · exact triple_7_8_11
  · exact triple_7_8_12
  · exact triple_7_8_13
  · exact triple_7_8_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_7_9_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 9 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_7_9_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 9 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_7_9_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 9 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_7_9_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 9 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_7_9_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 9 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_7_9_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 9 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_7_9 : ∀ x2 : Fin 15, 9 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 9 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_7_9_9
  · exact triple_7_9_10
  · exact triple_7_9_11
  · exact triple_7_9_12
  · exact triple_7_9_13
  · exact triple_7_9_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_7_10_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 10 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_7_10_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 10 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_7_10_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 10 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_7_10_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 10 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_7_10_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 10 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_7_10 : ∀ x2 : Fin 15, 10 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 10 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_7_10_10
  · exact triple_7_10_11
  · exact triple_7_10_12
  · exact triple_7_10_13
  · exact triple_7_10_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_7_11_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 11 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_7_11_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 11 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_7_11_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 11 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_7_11_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 11 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_7_11 : ∀ x2 : Fin 15, 11 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 11 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_7_11_11
  · exact triple_7_11_12
  · exact triple_7_11_13
  · exact triple_7_11_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_7_12_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 12 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_7_12_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 12 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_7_12_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 12 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_7_12 : ∀ x2 : Fin 15, 12 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 12 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_7_12_12
  · exact triple_7_12_13
  · exact triple_7_12_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_7_13_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 13 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_7_13_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 13 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_7_13 : ∀ x2 : Fin 15, 13 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 13 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_7_13_13
  · exact triple_7_13_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_7_14_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 14 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_7_14 : ∀ x2 : Fin 15, 14 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 14 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_7_14_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma single_7 : ∀ x1 : Fin 15, 7 ≤ x1 → ∀ x2 : Fin 15, x1 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 7 x1 x2 x3 x4 x5 x6 = true := by
  intro x1 h
  fin_cases x1
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact pair_7_7
  · exact pair_7_8
  · exact pair_7_9
  · exact pair_7_10
  · exact pair_7_11
  · exact pair_7_12
  · exact pair_7_13
  · exact pair_7_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_8_8_8 : ∀ x3 : Fin 15, 8 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 8 8 8 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_8_8_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 8 8 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_8_8_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 8 8 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_8_8_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 8 8 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_8_8_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 8 8 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_8_8_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 8 8 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_8_8_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 8 8 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_8_8 : ∀ x2 : Fin 15, 8 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 8 8 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_8_8_8
  · exact triple_8_8_9
  · exact triple_8_8_10
  · exact triple_8_8_11
  · exact triple_8_8_12
  · exact triple_8_8_13
  · exact triple_8_8_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_8_9_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 8 9 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_8_9_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 8 9 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_8_9_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 8 9 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_8_9_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 8 9 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_8_9_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 8 9 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_8_9_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 8 9 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_8_9 : ∀ x2 : Fin 15, 9 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 8 9 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_8_9_9
  · exact triple_8_9_10
  · exact triple_8_9_11
  · exact triple_8_9_12
  · exact triple_8_9_13
  · exact triple_8_9_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_8_10_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 8 10 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_8_10_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 8 10 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_8_10_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 8 10 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_8_10_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 8 10 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_8_10_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 8 10 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_8_10 : ∀ x2 : Fin 15, 10 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 8 10 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_8_10_10
  · exact triple_8_10_11
  · exact triple_8_10_12
  · exact triple_8_10_13
  · exact triple_8_10_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_8_11_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 8 11 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_8_11_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 8 11 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_8_11_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 8 11 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_8_11_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 8 11 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_8_11 : ∀ x2 : Fin 15, 11 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 8 11 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_8_11_11
  · exact triple_8_11_12
  · exact triple_8_11_13
  · exact triple_8_11_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_8_12_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 8 12 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_8_12_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 8 12 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_8_12_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 8 12 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_8_12 : ∀ x2 : Fin 15, 12 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 8 12 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_8_12_12
  · exact triple_8_12_13
  · exact triple_8_12_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_8_13_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 8 13 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_8_13_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 8 13 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_8_13 : ∀ x2 : Fin 15, 13 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 8 13 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_8_13_13
  · exact triple_8_13_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_8_14_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 8 14 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_8_14 : ∀ x2 : Fin 15, 14 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 8 14 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_8_14_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma single_8 : ∀ x1 : Fin 15, 8 ≤ x1 → ∀ x2 : Fin 15, x1 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 8 x1 x2 x3 x4 x5 x6 = true := by
  intro x1 h
  fin_cases x1
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact pair_8_8
  · exact pair_8_9
  · exact pair_8_10
  · exact pair_8_11
  · exact pair_8_12
  · exact pair_8_13
  · exact pair_8_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_9_9_9 : ∀ x3 : Fin 15, 9 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 9 9 9 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_9_9_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 9 9 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_9_9_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 9 9 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_9_9_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 9 9 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_9_9_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 9 9 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_9_9_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 9 9 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_9_9 : ∀ x2 : Fin 15, 9 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 9 9 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_9_9_9
  · exact triple_9_9_10
  · exact triple_9_9_11
  · exact triple_9_9_12
  · exact triple_9_9_13
  · exact triple_9_9_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_9_10_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 9 10 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_9_10_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 9 10 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_9_10_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 9 10 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_9_10_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 9 10 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_9_10_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 9 10 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_9_10 : ∀ x2 : Fin 15, 10 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 9 10 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_9_10_10
  · exact triple_9_10_11
  · exact triple_9_10_12
  · exact triple_9_10_13
  · exact triple_9_10_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_9_11_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 9 11 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_9_11_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 9 11 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_9_11_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 9 11 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_9_11_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 9 11 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_9_11 : ∀ x2 : Fin 15, 11 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 9 11 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_9_11_11
  · exact triple_9_11_12
  · exact triple_9_11_13
  · exact triple_9_11_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_9_12_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 9 12 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_9_12_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 9 12 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_9_12_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 9 12 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_9_12 : ∀ x2 : Fin 15, 12 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 9 12 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_9_12_12
  · exact triple_9_12_13
  · exact triple_9_12_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_9_13_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 9 13 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_9_13_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 9 13 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_9_13 : ∀ x2 : Fin 15, 13 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 9 13 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_9_13_13
  · exact triple_9_13_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_9_14_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 9 14 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_9_14 : ∀ x2 : Fin 15, 14 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 9 14 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_9_14_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma single_9 : ∀ x1 : Fin 15, 9 ≤ x1 → ∀ x2 : Fin 15, x1 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 9 x1 x2 x3 x4 x5 x6 = true := by
  intro x1 h
  fin_cases x1
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact pair_9_9
  · exact pair_9_10
  · exact pair_9_11
  · exact pair_9_12
  · exact pair_9_13
  · exact pair_9_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_10_10_10 : ∀ x3 : Fin 15, 10 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 10 10 10 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_10_10_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 10 10 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_10_10_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 10 10 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_10_10_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 10 10 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_10_10_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 10 10 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_10_10 : ∀ x2 : Fin 15, 10 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 10 10 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_10_10_10
  · exact triple_10_10_11
  · exact triple_10_10_12
  · exact triple_10_10_13
  · exact triple_10_10_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_10_11_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 10 11 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_10_11_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 10 11 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_10_11_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 10 11 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_10_11_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 10 11 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_10_11 : ∀ x2 : Fin 15, 11 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 10 11 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_10_11_11
  · exact triple_10_11_12
  · exact triple_10_11_13
  · exact triple_10_11_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_10_12_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 10 12 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_10_12_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 10 12 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_10_12_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 10 12 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_10_12 : ∀ x2 : Fin 15, 12 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 10 12 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_10_12_12
  · exact triple_10_12_13
  · exact triple_10_12_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_10_13_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 10 13 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_10_13_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 10 13 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_10_13 : ∀ x2 : Fin 15, 13 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 10 13 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_10_13_13
  · exact triple_10_13_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_10_14_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 10 14 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_10_14 : ∀ x2 : Fin 15, 14 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 10 14 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_10_14_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma single_10 : ∀ x1 : Fin 15, 10 ≤ x1 → ∀ x2 : Fin 15, x1 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 10 x1 x2 x3 x4 x5 x6 = true := by
  intro x1 h
  fin_cases x1
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact pair_10_10
  · exact pair_10_11
  · exact pair_10_12
  · exact pair_10_13
  · exact pair_10_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_11_11_11 : ∀ x3 : Fin 15, 11 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 11 11 11 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_11_11_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 11 11 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_11_11_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 11 11 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_11_11_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 11 11 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_11_11 : ∀ x2 : Fin 15, 11 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 11 11 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_11_11_11
  · exact triple_11_11_12
  · exact triple_11_11_13
  · exact triple_11_11_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_11_12_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 11 12 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_11_12_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 11 12 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_11_12_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 11 12 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_11_12 : ∀ x2 : Fin 15, 12 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 11 12 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_11_12_12
  · exact triple_11_12_13
  · exact triple_11_12_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_11_13_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 11 13 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_11_13_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 11 13 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_11_13 : ∀ x2 : Fin 15, 13 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 11 13 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_11_13_13
  · exact triple_11_13_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_11_14_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 11 14 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_11_14 : ∀ x2 : Fin 15, 14 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 11 14 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_11_14_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma single_11 : ∀ x1 : Fin 15, 11 ≤ x1 → ∀ x2 : Fin 15, x1 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 11 x1 x2 x3 x4 x5 x6 = true := by
  intro x1 h
  fin_cases x1
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact pair_11_11
  · exact pair_11_12
  · exact pair_11_13
  · exact pair_11_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_12_12_12 : ∀ x3 : Fin 15, 12 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 12 12 12 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_12_12_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 12 12 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_12_12_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 12 12 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_12_12 : ∀ x2 : Fin 15, 12 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 12 12 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_12_12_12
  · exact triple_12_12_13
  · exact triple_12_12_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_12_13_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 12 13 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_12_13_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 12 13 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_12_13 : ∀ x2 : Fin 15, 13 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 12 13 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_12_13_13
  · exact triple_12_13_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_12_14_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 12 14 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_12_14 : ∀ x2 : Fin 15, 14 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 12 14 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_12_14_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma single_12 : ∀ x1 : Fin 15, 12 ≤ x1 → ∀ x2 : Fin 15, x1 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 12 x1 x2 x3 x4 x5 x6 = true := by
  intro x1 h
  fin_cases x1
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact pair_12_12
  · exact pair_12_13
  · exact pair_12_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_13_13_13 : ∀ x3 : Fin 15, 13 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 13 13 13 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_13_13_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 13 13 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_13_13 : ∀ x2 : Fin 15, 13 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 13 13 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_13_13_13
  · exact triple_13_13_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_13_14_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 13 14 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_13_14 : ∀ x2 : Fin 15, 14 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 13 14 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_13_14_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma single_13 : ∀ x1 : Fin 15, 13 ≤ x1 → ∀ x2 : Fin 15, x1 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 13 x1 x2 x3 x4 x5 x6 = true := by
  intro x1 h
  fin_cases x1
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact pair_13_13
  · exact pair_13_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_14_14_14 : ∀ x3 : Fin 15, 14 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 14 14 14 x3 x4 x5 x6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pair_14_14 : ∀ x2 : Fin 15, 14 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 14 14 x2 x3 x4 x5 x6 = true := by
  intro x2 h
  fin_cases x2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact triple_14_14_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma single_14 : ∀ x1 : Fin 15, 14 ≤ x1 → ∀ x2 : Fin 15, x1 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 14 x1 x2 x3 x4 x5 x6 = true := by
  intro x1 h
  fin_cases x1
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact pair_14_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma allFast7 : ∀ x0 : Fin 15, ∀ x1 : Fin 15, x0 ≤ x1 → ∀ x2 : Fin 15, x1 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 x0 x1 x2 x3 x4 x5 x6 = true := by
  intro x0
  fin_cases x0
  · exact single_0
  · exact single_1
  · exact single_2
  · exact single_3
  · exact single_4
  · exact single_5
  · exact single_6
  · exact single_7
  · exact single_8
  · exact single_9
  · exact single_10
  · exact single_11
  · exact single_12
  · exact single_13
  · exact single_14

end HypercubeCount

namespace HypercubeCount
open OMA.S_oeis_a361087

private lemma big_height {n B H T t : ℕ} {z : Fin n → ℕ} (hz : ∀ i, z i ≤ B)
    (h : n*B^2 ≤ H*(T+1)^2) (ht : T<t) : sizeSq z ≤ H*t^2 := by
  calc
    _ ≤ ∑ _i : Fin n, B^2 := Finset.sum_le_sum (fun i _ => Nat.pow_le_pow_left (hz i) _)
    _ = n*B^2 := by simp
    _ ≤ H*(T+1)^2 := h
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)

lemma ordered6 : OrderedBound 6 6 59 := by
  intro z hz hb t ht hn
  by_cases large : 1<t
  · exact big_height hb (by decide) large
  let x (i : Fin 6) : Fin 7 := ⟨z i,Nat.lt_succ_of_le (hb i)⟩
  have h := all6 (x 0) (x 1) (hz (show (0:Fin 6) ≤ 1 by decide)) (x 2) (hz (show (1:Fin 6) ≤ 2 by decide)) (x 3) (hz (show (2:Fin 6) ≤ 3 by decide)) (x 4) (hz (show (3:Fin 6) ≤ 4 by decide)) (x 5) (hz (show (4:Fin 6) ≤ 5 by decide))
  have he : ![((x 0):ℕ), ((x 1):ℕ), ((x 2):ℕ), ((x 3):ℕ), ((x 4):ℕ), ((x 5):ℕ)] = z := by funext i; fin_cases i <;> rfl
  rw [he] at h
  have ht1 : t=1 := by omega
  subst t
  exact (bound_or_null (by decide) masks6_eq pool6_sound h).resolve_right hn

lemma ordered7 (allFast : ∀ x0 : Fin 15, ∀ x1 : Fin 15, x0 ≤ x1 → ∀ x2 : Fin 15, x1 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 x0 x1 x2 x3 x4 x5 x6 = true) : OrderedBound 7 14 203 := by
  intro z hz hb t ht hn
  by_cases large : 2<t
  · exact big_height hb (by decide) large
  let x (i : Fin 7) : Fin 15 := ⟨z i,Nat.lt_succ_of_le (hb i)⟩
  have h := allFast (x 0) (x 1) (hz (show (0:Fin 7) ≤ 1 by decide)) (x 2) (hz (show (1:Fin 7) ≤ 2 by decide)) (x 3) (hz (show (2:Fin 7) ≤ 3 by decide)) (x 4) (hz (show (3:Fin 7) ≤ 4 by decide)) (x 5) (hz (show (4:Fin 7) ≤ 5 by decide)) (x 6) (hz (show (5:Fin 7) ≤ 6 by decide))
  rw [fast7_spec] at h
  have he : ![((x 0):ℕ), ((x 1):ℕ), ((x 2):ℕ), ((x 3):ℕ), ((x 4):ℕ), ((x 5):ℕ), ((x 6):ℕ)] = z := by funext i; fin_cases i <;> rfl
  rw [he] at h
  have hh : testLevel 203 masks7 z 1 = true ∧ testLevel 203 masks7 z 2 = true := by simpa using h
  have tt : t=1 ∨ t=2 := by omega
  rcases tt with rfl|rfl
  · exact (bound_or_null (by decide) masks7_eq pool7_sound hh.1).resolve_right hn
  · exact (bound_or_null (by decide) masks7_eq pool7_sound hh.2).resolve_right hn

lemma max_value {n H : ℕ} (hu : ∀ f : Fin n × Fin n → Bool, val (matOf f) ≤ (H:ℚ))
    (hw : ∃ f : Fin n × Fin n → Bool, val (matOf f) = (H:ℚ)) : a n = (H:ℤ) := by
  classical
  let S := Finset.univ.image (fun f : Fin n × Fin n → Bool => val (matOf f))
  obtain ⟨f,hf⟩ := hw
  have hmem : (H:ℚ) ∈ S := Finset.mem_image.mpr ⟨f,Finset.mem_univ f,hf⟩
  have hs : S.Nonempty := ⟨_,hmem⟩
  have h := Finset.max'_mem S hs
  obtain ⟨g,_,hg⟩ := Finset.mem_image.mp h
  have hmax := le_antisymm (hg ▸ hu g) (S.le_max' _ hmem)
  change (S.max' hs).num = _
  rw [hmax]; simp

lemma six : a 6 = 59 := max_value (H:=59) (fun f => val_upper (m:=5) f (by decide) ordered6) witness6

lemma seven (allFast : ∀ x0 : Fin 15, ∀ x1 : Fin 15, x0 ≤ x1 → ∀ x2 : Fin 15, x1 ≤ x2 → ∀ x3 : Fin 15, x2 ≤ x3 → ∀ x4 : Fin 15, x3 ≤ x4 → ∀ x5 : Fin 15, x4 ≤ x5 → ∀ x6 : Fin 15, x5 ≤ x6 → fast7 x0 x1 x2 x3 x4 x5 x6 = true) : a 7 = 203 := max_value (H:=203) (fun f => val_upper (m:=6) f (by decide) (ordered7 allFast)) witness7

end HypercubeCount

open HypercubeCount in
theorem OMA.solution : type_of% @OMA.S_oeis_a361087.main := ⟨six, seven allFast7⟩
