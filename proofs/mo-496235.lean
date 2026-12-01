import OMAStatements.S_mo_496235

section

namespace FelixHencky

open scoped Matrix Matrix.Norms.Operator
open Matrix NormedSpace
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem has_line (A T : E) :
    HasDerivAt (fun t : ℝ => A + t • T) T 0 := by
  simpa only [Pi.add_def, id_eq, one_smul, zero_add] using
    (hasDerivAt_const (0:ℝ) A).add ((hasDerivAt_id (0:ℝ)).smul_const T)

theorem exp_commutator_deriv (A T : E) :
    T * exp A + A * (fderiv ℝ exp A T) = (fderiv ℝ exp A T) * A + exp A * T := by
  let X (t : ℝ) := A + t • T
  have hX : HasDerivAt X T 0 := has_line A T
  have hx0 : X 0 = A := by simp [X]
  have hE : HasDerivAt (fun t => exp (X t)) (fderiv ℝ exp A T) 0 := by
    simpa only [hx0,Function.comp_def] using ((exp_analytic (𝕂 := ℝ) (X 0)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hX)
  have h := hX.mul hE
  have g := hE.mul hX
  have heq : (fun t => X t * exp (X t)) = (fun t => exp (X t) * X t) :=
    funext (fun t => (Commute.refl (X t)).exp_right.eq)
  change HasDerivAt (fun t => X t * exp (X t)) _ 0 at h
  rw [heq] at h
  simpa [hx0,add_comm] using h.unique g

theorem exp_deriv_commuting (A T : E) (hc : Commute A T) :
    fderiv ℝ exp A T = exp A * T := by
  let := NormedAlgebra.restrictScalars ℚ ℝ E
  let X (t : ℝ) := A + t • T
  have hh := ((exp_analytic (𝕂 := ℝ) (X 0)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0
    (show HasDerivAt X T 0 from has_line A T))
  have h : HasDerivAt (fun t : ℝ => exp (A + t • T)) (fderiv ℝ exp A T) 0 := by
    simpa only [Function.comp_def, X,zero_smul,add_zero] using hh
  have hg : HasDerivAt (fun t : ℝ => exp (t • T)) T 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) T (0:ℝ)
  have h' := hg.const_mul (exp A)
  have heq : (fun t : ℝ => exp (A+t • T)) = (fun t => exp A * exp (t • T)) :=
    funext fun t => NormedSpace.exp_add_of_commute (hc.smul_right t)
  change HasDerivAt (fun t : ℝ => exp (A+t • T)) _ 0 at h
  rw [heq] at h
  exact h.unique h'

theorem exp_deriv_bracket (A T : E) :
    fderiv ℝ exp A (T * A - A * T) = T * exp A - exp A * T := by
  let := NormedAlgebra.restrictScalars ℚ ℝ E
  let g (t : ℝ) := exp (t • T)
  let k (t : ℝ) := exp (t • (-T))
  have hg : HasDerivAt g T 0 := by simpa [g] using hasDerivAt_exp_smul_const (𝕂 := ℝ) T (0:ℝ)
  have hk : HasDerivAt k (-T) 0 := by simpa [k] using hasDerivAt_exp_smul_const (𝕂 := ℝ) (-T) (0:ℝ)
  have hpath (B : E) : HasDerivAt (fun t => g t * B * k t) (T*B - B*T) 0 := by
    simpa [g,k,Pi.mul_def,sub_eq_add_neg,add_comm] using (hg.mul_const B).mul hk
  have hmain := ((exp_analytic (𝕂 := ℝ) (g 0 * A * k 0)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 (hpath A))
  have heq : (fun t => exp (g t * A * k t)) = (fun t => g t * exp A * k t) := by
    funext t
    let u : Eˣ := ⟨exp (t • T), exp (-(t • T)),
      (invertibleExp (t • T)).mul_invOf_self, (invertibleExp (t • T)).invOf_mul_self⟩
    simpa [g,k,u] using exp_units_conj u A
  have hmain' : HasDerivAt (fun t => exp (g t * A * k t)) (fderiv ℝ exp A (T*A-A*T)) 0 := by
    simpa only [g,k,Function.comp_def,zero_smul,exp_zero,one_mul,mul_one] using hmain
  rw [heq] at hmain'
  exact hmain'.unique (hpath _)

end FelixHencky
end

section

namespace FelixHencky

open Matrix
open scoped Matrix
abbrev T3 := Matrix (Fin 3) (Fin 3) ℝ

def gramVariation (F V : T3) := F.transpose * V + V.transpose * F

theorem gram_expansion (F V : T3) (t : ℝ) :
    (F + t • V).transpose * (F + t • V) =
      F.transpose * F + t • gramVariation F V + t^2 • (V.transpose * V) := by
  simp [gramVariation, add_mul, mul_add, smul_add,
    smul_smul, pow_two, add_assoc, add_left_comm]

def transposeUnit (F : T3ˣ) : T3ˣ where
  val := (F : T3).transpose
  inv := (↑F⁻¹ : T3).transpose
  val_inv := by simp only [←transpose_mul,Units.inv_mul,transpose_one]
  inv_val := by simp only [←transpose_mul,Units.mul_inv,transpose_one]

theorem gram_kernel (F : T3ˣ) (V : T3) :
    gramVariation F V = 0 ↔
      ∃ W : T3, W.transpose = -W ∧ V = W * F := by
  have h (W : T3) : gramVariation F (W * F) =
      (F : T3).transpose * (W + W.transpose) * F := by
    simp [gramVariation,transpose_mul,mul_add,add_mul,mul_assoc]
  constructor
  · intro hv
    let W := V * (↑F⁻¹ : T3)
    have hW : V = W * F := by simp [W,mul_assoc]
    refine ⟨W, ?_, hW⟩
    rw [hW, h] at hv
    let ft := transposeUnit F
    have hft : (ft : T3) = (F : T3).transpose := rfl
    have z : (ft : T3) * (W+W.transpose) * F = 0 := hft ▸ hv
    have zz := congrArg (fun X : T3 => (↑ft⁻¹ : T3) * X * (↑F⁻¹ : T3)) z
    simp [← mul_assoc] at zz
    exact eq_neg_of_add_eq_zero_right zz
  · rintro ⟨W,hw,rfl⟩
    rw [h,hw,add_neg_cancel,mul_zero,zero_mul]

theorem gram_right_inverse (F : T3ˣ) (S : T3) (hs : S.transpose = S) :
    gramVariation F ((1/2 : ℝ) • ((↑(transposeUnit F)⁻¹ : T3) * S)) = S := by
  let invT : T3 := (↑(transposeUnit F)⁻¹ : T3)
  change gramVariation F ((1/2 : ℝ) • (invT * S)) = S
  have hprod : (F : T3).transpose * invT = 1 := (transposeUnit F).val_inv
  have hprod' : invT.transpose * (F : T3) = 1 := by
    simpa [transpose_mul] using congrArg Matrix.transpose hprod
  simp only [gramVariation, transpose_smul, transpose_mul, hs, Matrix.mul_smul, Matrix.smul_mul]
  rw [← mul_assoc, hprod, one_mul, mul_assoc, hprod', mul_one, ← add_smul]
  norm_num

end FelixHencky
end

section
namespace FelixHencky
open Matrix NormedSpace
open scoped Matrix Matrix.Norms.Operator
noncomputable section
variable {n:ℕ}

def expDifference (a b : ℝ) : ℝ :=
  if a=b then Real.exp a else (Real.exp b-Real.exp a)/(b-a)

private theorem diag_single (d:Fin n→ℝ) (i j:Fin n) (x:ℝ) :
    diagonal d * single i j x = d i • single i j x := by
  ext k l
  simp only [diagonal_mul,Matrix.smul_apply,smul_eq_mul,single_apply]
  split_ifs with h
  · rw [h.1]
  · simp

private theorem single_diag (d:Fin n→ℝ) (i j:Fin n) (x:ℝ) :
    single i j x * diagonal d = d j • single i j x := by
  ext k l
  simp only [mul_diagonal,Matrix.smul_apply,smul_eq_mul,single_apply]
  split_ifs with h
  · rw [h.2,mul_comm]
  · simp

theorem exp_diag_single (d:Fin n→ℝ) (i j:Fin n) (x:ℝ) :
    fderiv ℝ NormedSpace.exp (diagonal d : M n) (single i j x) =
      expDifference (d i) (d j) • single i j x := by
  let A : M n := diagonal d
  let U : M n := single i j x
  have ex : NormedSpace.exp A = diagonal (fun k => Real.exp (d k)) := by
    change NormedSpace.exp (diagonal d)=_
    rw [Matrix.exp_diagonal]
    congr 1;funext k;rw [Pi.coe_exp,Real.exp_eq_exp_ℝ]
  by_cases h : d i=d j
  · have hc : Commute A U := by
      change diagonal d*single i j x=single i j x*diagonal d
      rw [diag_single,single_diag,h]
    change fderiv ℝ NormedSpace.exp A U = expDifference (d i) (d j) • U
    rw [expDifference,if_pos h]
    calc
      _ = NormedSpace.exp A * U := exp_deriv_commuting A U hc
      _ = _ := by rw [ex];exact diag_single _ i j x
  · have H := exp_deriv_bracket A U
    have hA : U*A-A*U=(d j-d i) • U := by
      change single i j x*diagonal d-diagonal d*single i j x=_
      rw [single_diag,diag_single,sub_smul]
    have hE : U*NormedSpace.exp A-NormedSpace.exp A*U=(Real.exp (d j)-Real.exp (d i)) • U := by
      rw [ex];change single i j x*_ - _*single i j x=_
      rw [single_diag,diag_single,sub_smul]
    have H1 : fderiv ℝ NormedSpace.exp A ((d j-d i) • U)=(Real.exp (d j)-Real.exp (d i)) • U :=
      (congrArg (fderiv ℝ NormedSpace.exp A) hA.symm).trans (H.trans hE)
    rw [map_smul] at H1
    ext k l
    have H' := congrArg (fun z : M n => z k l) H1
    simp only [Matrix.smul_apply,smul_eq_mul] at H' ⊢
    rw [expDifference,if_neg h]
    change (fderiv ℝ NormedSpace.exp A U) k l = _*(U k l)
    field_simp [sub_ne_zero.mpr (Ne.symm h)]
    linarith

/-- The Daleckii–Krein formula for exp in a diagonal eigenbasis, on arbitrary
real perturbations. The repeated-eigenvalue branch is the scalar derivative. -/
theorem exp_diag_entries (d:Fin n→ℝ) (V:M n) (i j:Fin n) :
    fderiv ℝ NormedSpace.exp (diagonal d : M n) V i j =
      expDifference (d i) (d j)*V i j := by
  conv_lhs => rw [matrix_eq_sum_single V]
  simp_rw [map_sum,exp_diag_single,smul_single,smul_eq_mul]
  rw [Matrix.sum_sum_single]
  rfl

theorem exp_conjugate_derivative {E:Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    (u:Eˣ) (A V : E) :
    fderiv ℝ NormedSpace.exp ((↑u : E) * A * (↑u⁻¹ : E) : E) ((↑u : E) * V * (↑u⁻¹ : E)) =
      (↑u : E) * (fderiv ℝ NormedSpace.exp A V) * (↑u⁻¹ : E) := by
  let X (t:ℝ) := A+t • V
  have hX : HasDerivAt X V 0 := by
    simpa only [X,Pi.add_def,id_eq,one_smul,zero_add] using
      (hasDerivAt_const (0:ℝ) A).add ((hasDerivAt_id (0:ℝ)).smul_const V)
  have hx : X 0=A := by simp [X]
  have hcon := (hX.const_mul (↑u:E)).mul_const ((↑u⁻¹ : E):E)
  let e := (NormedSpace.exp : E→E)
  have hE (B:E) : HasFDerivAt e (fderiv ℝ e B) B := (exp_analytic (𝕂:=ℝ) B).differentiableAt.hasFDerivAt
  have hL := (hE ((↑u : E)*X 0*(↑u⁻¹ : E))).comp_hasDerivAt 0 hcon
  have hR := (((hE (X 0)).comp_hasDerivAt 0 hX).const_mul (↑u:E)).mul_const ((↑u⁻¹ : E):E)
  have heq (t:ℝ) : e ((↑u : E)*X t*(↑u⁻¹ : E))=(↑u : E)*e (X t)*(↑u⁻¹ : E) := by
    let := NormedAlgebra.restrictScalars ℚ ℝ E
    exact NormedSpace.exp_units_conj u (X t)
  change HasDerivAt (fun t => e ((↑u : E)*X t*(↑u⁻¹ : E))) _ 0 at hL
  simp_rw [heq] at hL
  simpa [e,hx] using hL.unique hR

end
end FelixHencky
end

section

namespace FelixHencky
open Matrix NormedSpace
open scoped Matrix Matrix.Norms.Operator Topology
noncomputable section
variable {n:ℕ}

def materialC (H : M n) : M n := NormedSpace.exp ((2:ℝ) • H)
def logStrainFactor (a b:ℝ) : ℝ :=
  if a=b then 2*Real.exp (2*a) else (Real.exp (2*b)-Real.exp (2*a))/(b-a)

theorem factor_continuous_at_repetition (a:ℝ) : ContinuousAt (logStrainFactor a) a := by
  have h : HasDerivAt (fun b:ℝ=>Real.exp (2*b)) (2*Real.exp (2*a)) a := by
    simpa [mul_comm] using (((hasDerivAt_id a).const_mul 2).exp)
  have he : logStrainFactor a = Function.update
      (fun b:ℝ => (Real.exp (2*b)-Real.exp (2*a))/(b-a)) a (2*Real.exp (2*a)) := by
    funext b;by_cases hb:a=b
    · subst b;simp [logStrainFactor]
    · simp [logStrainFactor,hb,Ne.symm hb,Function.update_of_ne]
  rw [he];exact h.continuousAt_div

private theorem derivative_scaled (H V : M n) :
    fderiv ℝ materialC H V = fderiv ℝ NormedSpace.exp ((2:ℝ) • H) ((2:ℝ) • V) := by
  let D : M n →L[ℝ] M n := (2:ℝ) • ContinuousLinearMap.id ℝ (M n)
  have h := ((exp_analytic (𝕂:=ℝ) (D H)).differentiableAt.hasFDerivAt.comp H D.hasFDerivAt).fderiv
  exact congrArg (fun d : M n →L[ℝ] M n => d V) h

theorem material_in_basis (u:(M n)ˣ) (a:Fin n→ℝ) (V:M n) :
    fderiv ℝ materialC ((u:M n)*diagonal a*(↑u⁻¹:M n)) V =
      (u:M n)*Matrix.of (fun i j => logStrainFactor (a i) (a j)*((↑u⁻¹:M n)*V*(u:M n)) i j)*(↑u⁻¹:M n) := by
  let Z := (↑u⁻¹:M n)*V*(u:M n)
  let b := fun i => 2*a i
  have hs : (2:ℝ) • ((u:M n)*diagonal a*(↑u⁻¹:M n)) = (u:M n)*diagonal b*(↑u⁻¹:M n) := by
    rw [←Matrix.smul_mul,←Matrix.mul_smul,←diagonal_smul];rfl
  have hv : (2:ℝ) • V=(u:M n)*((2:ℝ) • Z)*(↑u⁻¹:M n) := by
    simp [Z,mul_assoc]
  rw [derivative_scaled,hs,hv]
  refine (exp_conjugate_derivative u (diagonal b) ((2:ℝ) • Z)).trans ?_
  congr 2
  ext i j
  refine (exp_diag_entries b ((2:ℝ) • Z) i j).trans ?_
  change expDifference (2*a i) (2*a j)*(2*(Z i j))=logStrainFactor (a i) (a j)*Z i j
  by_cases h:a i=a j
  · simp [expDifference,logStrainFactor,h];ring
  · have h' : (2:ℝ)*a i≠2*a j := fun eq=>h (by linarith)
    rw [expDifference,logStrainFactor,if_neg h',if_neg h]
    field_simp [sub_ne_zero.mpr (Ne.symm h'),sub_ne_zero.mpr (Ne.symm h)]

def stretchFactor (r s:ℝ) : ℝ := if r=s then 2*r^2 else (s^2-r^2)/(Real.log s-Real.log r)

theorem factor_log {r s:ℝ} (hr:0<r) (hs:0<s) :
    logStrainFactor (Real.log r) (Real.log s)=stretchFactor r s := by
  have E {v:ℝ} (hv:0<v) : Real.exp (2*Real.log v)=v^2 := by
    rw [two_mul,Real.exp_add,Real.exp_log hv,pow_two]
  by_cases h:r=s
  · subst s;simp [logStrainFactor,stretchFactor,E hr]
  · have hl : Real.log r≠Real.log s := fun h' => h (Real.log_injOn_pos hr hs h')
    simp [logStrainFactor,stretchFactor,h,hl,E hr,E hs]

theorem stretch_continuous_at_repetition {r:ℝ} (hr:0<r) : ContinuousAt (stretchFactor r) r := by
  have hh := (factor_continuous_at_repetition (Real.log r)).comp (Real.continuousAt_log hr.ne')
  apply hh.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with s hs
  exact (factor_log hr hs).symm

theorem material_stretches (u:(M n)ˣ) (stretch : Fin n→ℝ) (hpos : ∀i,0<stretch i) (V:M n) :
    fderiv ℝ materialC ((u:M n)*diagonal (fun i => Real.log (stretch i))*(↑u⁻¹:M n)) V =
      (u:M n)*Matrix.of (fun i j => stretchFactor (stretch i) (stretch j)*((↑u⁻¹:M n)*V*(u:M n)) i j)*(↑u⁻¹:M n) := by
  simpa only [factor_log (hpos _) (hpos _)] using material_in_basis u (fun i => Real.log (stretch i)) V

theorem material_value (u:(M n)ˣ) (stretch : Fin n→ℝ) (hpos : ∀i,0<stretch i) :
    materialC ((u:M n)*diagonal (fun i=>Real.log (stretch i))*(↑u⁻¹:M n)) =
      (u:M n)*diagonal (fun i => (stretch i)^2)*(↑u⁻¹:M n) := by
  let b := fun i => 2*Real.log (stretch i)
  have hs : (2:ℝ) • ((u:M n)*diagonal (fun i=>Real.log (stretch i))*(↑u⁻¹:M n)) =
      (u:M n)*diagonal b*(↑u⁻¹:M n) := by
    rw [←Matrix.smul_mul,←Matrix.mul_smul,←diagonal_smul];rfl
  unfold materialC
  rw [hs, Matrix.exp_units_conj,Matrix.exp_diagonal]
  congr 2
  congr 1
  funext i
  rw [Pi.coe_exp,←Real.exp_eq_exp_ℝ]
  simp [b,two_mul,Real.exp_add,Real.exp_log (hpos i),pow_two]

theorem gram_derivative (F V:T3) : fderiv ℝ (fun X:T3 => X.transpose*X) F V = gramVariation F V := by
  let T : T3→L[ℝ]T3 := (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℝ).toLinearMap.toContinuousLinearMap
  have H := (T.hasFDerivAt.mul' (hasFDerivAt_id F)).fderiv
  exact congrArg (fun d:T3→L[ℝ]T3 => d V) H

/-- An explicit infinitesimal rotation makes the obstruction nontrivial at every F. -/
theorem gram_noninjective (F:T3ˣ) : ¬Function.Injective (fderiv ℝ (fun X:T3=>X.transpose*X) (F:T3)) := by
  let W:T3 := single 0 1 1 - single 1 0 1
  have skew:W.transpose = -W := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [W,single_apply]
  have nz : W≠0 := by
    intro he
    have hh := congrArg (fun X:T3=>X 0 1) he
    norm_num [W,single_apply] at hh
  intro hin
  have h0 := (gram_kernel F (W*(F:T3))).mpr ⟨W,skew,rfl⟩
  rw [←gram_derivative] at h0
  have eq : W*(F:T3)=0 := hin (h0.trans (map_zero _).symm)
  apply nz
  simpa [mul_assoc] using congrArg (fun X:T3=>X*(↑F⁻¹:T3)) eq

end
end FelixHencky
end


theorem OMA.solution : type_of% @OMA.S_mo_496235.main := by
  refine ⟨?_,?_,?_⟩
  · intro F
    refine ⟨FelixHencky.gram_noninjective F, FelixHencky.gram_derivative (F : FelixHencky.T3),?_,?_⟩
    · intro V
      change fderiv ℝ (fun X:FelixHencky.T3 => X.transpose*X) (F:FelixHencky.T3) V = 0 ↔ _
      rw [FelixHencky.gram_derivative]
      exact FelixHencky.gram_kernel F V
    · intro S h
      refine ⟨(1/2 : ℝ) • ((↑(FelixHencky.transposeUnit F)⁻¹ : FelixHencky.T3) * S), ?_⟩
      exact (FelixHencky.gram_derivative _ _).trans (FelixHencky.gram_right_inverse F S h)
  · intro Q s hs
    exact ⟨FelixHencky.material_value Q s hs,FelixHencky.material_stretches Q s hs⟩
  · exact fun _ hr => FelixHencky.stretch_continuous_at_repetition hr
