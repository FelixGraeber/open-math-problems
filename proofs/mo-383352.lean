import OMAStatements.S_mo_383352

/-!
# A split torus whose primitive image lattices have a nonadditive union

The nilpotent matrix has square zero in dimension six. The torus
acts nontrivially on three source coordinates, fixing both target vectors.
The parameter values 2 and −3 put 2 and 3 times the first basis vector
in the union. Integrality at a parameter representing 1 would require an
integer unit congruent to 2 modulo 5. Source: A. Skutin, MathOverflow 383352.
Statement: @parker-spec, PR #122389. Prepared with AI assistance.
-/

namespace FelixLattice
open Matrix OMA.S_mo_383352

abbrev M := Matrix (Fin 6) (Fin 6) ℚ

def shape {R : Type*} [Ring R] (c r s : R)  : Matrix (Fin 6) (Fin 6) R := fun i j =>
  if i.val = 3 ∧ j.val = 4 then (r-1)*c else if i ≠ j then 0 else
    if i.val = 3 then r else if i.val = 5 then s else 1

def mat (r s : ℚ) : M := shape (1/5) r s

theorem atOne : mat 1 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Fin.ext_iff, mat, shape]

set_option maxHeartbeats 4000000 in
theorem mul_mat (a b c d : ℚ) : mat a b * mat c d = mat (a*c) (b*d) := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_succ]
  fin_cases i <;> fin_cases j <;> norm_num [Fin.ext_iff, mat, shape]
  ring

def torus (r : ℚˣ) : Mˣ where
  val := mat r (↑r⁻¹)
  inv := mat (↑r⁻¹) r
  val_inv := by rw [mul_mat]; simp [atOne]
  inv_val := by rw [mul_mat]; simp [atOne]

def hom : ℚˣ →* Mˣ where
  toFun := torus
  map_one' := by apply Units.ext; exact atOne
  map_mul' r s := by apply Units.ext; change mat _ _ = mat _ _ * mat _ _; rw [mul_mat]; congr 1; simp [mul_comm]

theorem inj : Function.Injective hom := by
  intro a b h
  apply Units.ext
  exact congrArg (fun u : Mˣ => u.val 3 3) h

abbrev G := hom.range

abbrev Vars := ((Fin 6 × Fin 6) ⊕ (Fin 6 × Fin 6))
abbrev P := MvPolynomial Vars ℚ

noncomputable def coord (i j : Fin 6) : P := MvPolynomial.X (.inl (i,j))
noncomputable def eqn (i j : Fin 6) : P :=
  coord i j - shape (MvPolynomial.C (1/5 : ℚ)) (coord 3 3) (coord 5 5) i j

theorem algebraic : IsAlgebraicSubgroup G := by
  classical
  let constraints : Set P := Set.range (fun ij : Fin 6 × Fin 6 => eqn ij.1 ij.2) ∪ {coord 3 3 * coord 5 5 - 1}
  refine ⟨constraints, fun g => ?_⟩
  let ev : Vars → ℚ := Sum.elim (fun ij => g.val ij.1 ij.2) (fun ij => (g⁻¹).val ij.1 ij.2)
  have eval_coord (i j : Fin 6) : MvPolynomial.eval ev (coord i j) = g.val i j := by simp [ev,coord]
  have eval_eqn (i j : Fin 6) : MvPolynomial.eval ev (eqn i j) = g.val i j - mat (g.val 3 3) (g.val 5 5) i j := by
    simp only [eqn, map_sub, eval_coord, mat, shape]; split_ifs <;> simp [eval_coord]
  change g ∈ hom.range ↔ ∀ p ∈ constraints, MvPolynomial.eval ev p = 0
  constructor
  · rintro ⟨r,rfl⟩ p (⟨ij,rfl⟩ | hp)
    · rw [eval_eqn]; exact sub_self _
    · rw [Set.mem_singleton_iff.mp hp, map_sub, map_mul, map_one, eval_coord, eval_coord]
      change (r:ℚ) * (↑r⁻¹ :ℚ) - 1 = 0; simp
  · intro h
    have hprod := h _ (Set.mem_union_right _ (Set.mem_singleton _))
    rw [map_sub, map_mul, map_one, eval_coord, eval_coord, sub_eq_zero] at hprod
    let r : ℚˣ := ⟨g.val 3 3, g.val 5 5, hprod, (mul_comm _ _).trans hprod⟩
    refine ⟨r,Units.ext ?_⟩
    ext i j
    have hh := h _ (Set.mem_union_left _ ⟨(i,j),rfl⟩)
    rw [eval_eqn,sub_eq_zero] at hh
    exact hh.symm

end FelixLattice

namespace FelixLattice
open Matrix OMA.S_mo_383352

def rows (r a s : ℚ) : M := fun i j =>
  if i.val = 0 ∧ j.val = 2 then 1 else
  if i.val = 1 then if j.val = 3 then r else if j.val = 4 then a else if j.val = 5 then s else 0 else 0

def A := rows 1 (-1/5) 1

set_option maxHeartbeats 5000000 in
theorem conjugate (r : ℚˣ) : ((hom r)⁻¹).val * A * (hom r).val = rows r (((r:ℚ)-2)/5) (↑r⁻¹) := by
  change mat (↑r⁻¹) r * A * mat r (↑r⁻¹) = _
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_succ]
  fin_cases i <;> fin_cases j <;> norm_num [Fin.ext_iff, mat, shape, A, rows]
  ring

set_option maxHeartbeats 2000000 in
theorem A_nil : IsNilpotent A := by
  refine ⟨2,?_⟩
  ext i j
  simp only [pow_two, Matrix.mul_apply, Fin.sum_univ_succ]
  fin_cases i <;> fin_cases j <;> norm_num [Fin.ext_iff, A,rows]

theorem A_nonzero : A ≠ 0 := by
  intro h
  have hh := congrArg (fun M : M => M 0 2) h
  norm_num [A,rows] at hh

theorem A_zero : A.mulVec (Pi.single 0 1) = 0 := by
  rw [Matrix.mulVec_single_one]; ext i; fin_cases i <;> decide

theorem G_fix (g : Mˣ) (hg : g ∈ G) : g.val.mulVec (Pi.single 0 1) = Pi.single 0 1 := by
  obtain ⟨r,rfl⟩ := hg
  rw [Matrix.mulVec_single_one]; ext i; fin_cases i <;> rfl

def Integral (q : ℚ) : Prop := ∃ k : ℤ, (k : ℚ) = q

theorem integral_entries (M : M) : MapsIntToInt M ↔ ∀ i j, Integral (M i j) := by
  constructor
  · intro h i j
    obtain ⟨w,hw⟩ := h (Pi.single j 1)
    have hh : (fun i => (((Pi.single j 1 : Fin 6 → ℤ) i):ℚ)) = Pi.single j 1 := by
      ext i; by_cases e:i=j <;> simp [e]
    rw [hh, Matrix.mulVec_single_one] at hw
    exact ⟨w i,(congrFun hw i).symm⟩
  · intro h v
    choose a ha using h
    refine ⟨fun i => ∑ j, a i j * v j,?_⟩
    funext i; simp [Matrix.mulVec, dotProduct, ha]

theorem scale_iff (s a b c : ℚ) : MapsIntToInt (s • rows a b c) ↔
    Integral s ∧ Integral (s*a) ∧ Integral (s*b) ∧ Integral (s*c) := by
  rw [integral_entries]
  constructor
  · intro h
    exact ⟨by simpa [Matrix.smul_apply,rows] using h 0 2, h 1 3,h 1 4,h 1 5⟩
  · rintro ⟨hs,ha,hb,hc⟩ i j
    have hz : Integral (0:ℚ) := ⟨0,rfl⟩
    fin_cases i <;> fin_cases j <;> norm_num [Fin.ext_iff, rows,Matrix.smul_apply,smul_eq_mul,hs,ha,hb,hc,hz]

theorem firstRow (s a b c : ℚ) (v : Fin 6 → ℤ) :
    ((s • rows a b c).mulVec (fun i => (v i : ℚ))) 0 = s * v 2 := by
  norm_num [Fin.ext_iff, Matrix.mulVec,dotProduct,rows, Fin.sum_univ_succ]

theorem image_wit (s a b c : ℚ) : ∃ v : Fin 6 → ℤ,
    (s • rows a b c).mulVec (fun i => (v i : ℚ)) = Pi.single 0 s := by
  refine ⟨Pi.single 2 1, ?_⟩
  have h : (fun i : Fin 6 => (((Pi.single 2 1 : Fin 6 → ℤ) i):ℚ)) = Pi.single 2 1 := by
    ext i; by_cases e:i=2 <;> simp [e]
  rw [h,Matrix.mulVec_single_one]; ext i; fin_cases i <;> norm_num [Fin.ext_iff, rows,Matrix.smul_apply,Pi.single_apply]

end FelixLattice

namespace FelixLattice
open Matrix OMA.S_mo_383352

private theorem modulus_bound {k s : ℚ} (hs : s ≠ 0) (hk : 0 < k) (hi : Integral (s/k)) : k ≤ |s| := by
  obtain ⟨z,hz⟩ := hi
  have hmul := (eq_div_iff hk.ne').mp hz
  have hn : z ≠ 0 := by intro he; simp [he] at hmul; exact hs hmul.symm
  have hl : 1 ≤ |z| := Int.add_one_le_iff.mpr (abs_pos.mpr hn)
  have hq : (1:ℚ) ≤ |(z:ℚ)| := by exact_mod_cast hl
  rw [← hmul, abs_mul, abs_of_pos hk]; nlinarith

private theorem negI {q : ℚ} (h : Integral (-q)) : Integral q := by
  obtain ⟨k,hk⟩ := h; exact ⟨-k,by push_cast; linarith⟩

private theorem noIntegral (r : ℚˣ) (h1 : Integral (r:ℚ))
    (h2 : Integral (((r:ℚ)-2)/5)) (h3 : Integral (↑r⁻¹:ℚ)) : False := by
  obtain ⟨a,ha⟩ := h1
  obtain ⟨b,hb⟩ := h3
  obtain ⟨c,hc⟩ := h2
  have hab : a*b=1 := by exact_mod_cast (show (a:ℚ)*(b:ℚ)=1 by rw [ha,hb]; exact r.val_inv)
  have hcq : (5:ℚ)*c = (a:ℚ)-2 := by rw [ha]; linarith
  have hci : (5:ℤ)*c = a-2 := by exact_mod_cast hcq
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hab with e | e <;> omega

private theorem notOne : (1:ℤ) ∉ TargetSet (n:=5) A G := by
  rintro ⟨g,⟨r,rfl⟩,s,hs,v,hv⟩
  rw [conjugate] at hs hv
  have he := congrFun hv 0
  rw [firstRow] at he
  simp at he
  obtain ⟨⟨a,ha⟩,hb,hc,hd⟩ := (scale_iff ..).mp hs.2.1
  have hav : a*v 2=1 := by exact_mod_cast (show (a:ℚ)*(v 2:ℚ)=1 by rwa [ha])
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hav with e | e
  · have es : s=1 := by simpa [e] using ha.symm
    exact noIntegral r (by simpa [es] using hb) (by simpa [es] using hc) (by simpa [es] using hd)
  · have es : s= -1 := by simpa [e] using ha.symm
    exact noIntegral r (negI (by simpa [es] using hb)) (negI (by simpa [es] using hc)) (negI (by simpa [es] using hd))

private theorem hasTwo : (2:ℤ) ∈ TargetSet (n:=5) A G := by
  let r : ℚˣ := Units.mk0 2 (by norm_num)
  refine ⟨hom r,⟨r,rfl⟩,2,?_,?_⟩ <;> rw [conjugate]
  · refine ⟨by norm_num,(scale_iff ..).2 ?_,?_⟩
    · exact ⟨⟨2,by norm_num [r]⟩,⟨4,by norm_num [r]⟩,⟨0,by norm_num [r]⟩,⟨1,by norm_num [r]⟩⟩
    · intro s hs hi
      have hb := ((scale_iff ..).1 hi).2.2.2
      change Integral (s*(2:ℚ)⁻¹) at hb
      simpa using modulus_bound hs (by norm_num : (0:ℚ)<2) (by simpa [div_eq_mul_inv] using hb)
  · exact image_wit ..

private theorem hasThree : (3:ℤ) ∈ TargetSet (n:=5) A G := by
  let r : ℚˣ := Units.mk0 (-3) (by norm_num)
  refine ⟨hom r,⟨r,rfl⟩,3,?_,?_⟩ <;> rw [conjugate]
  · refine ⟨by norm_num,(scale_iff ..).2 ?_,?_⟩
    · exact ⟨⟨3,by norm_num [r]⟩,⟨-9,by norm_num [r]⟩,⟨-3,by norm_num [r]⟩,⟨-1,by norm_num [r]⟩⟩
    · intro s hs hi
      have hb := ((scale_iff ..).1 hi).2.2.2
      change Integral (s*(-3:ℚ)⁻¹) at hb
      simpa using modulus_bound hs (by norm_num : (0:ℚ)<3) (negI (by simpa [div_eq_mul_inv] using hb))
  · exact image_wit ..

theorem obstruction : ¬ (type_of% @OMA.S_mo_383352.main) := by
  intro h
  have ht := h.2 5 A G A_nil A_nonzero A_zero algebraic G_fix ⟨(MonoidHom.ofInjective inj).symm⟩
  exact notOne (by simpa using ht.2.1 3 hasThree (-2) (ht.2.2 2 hasTwo))

end FelixLattice

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383352.main) := FelixLattice.obstruction
