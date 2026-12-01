import OMAStatements.S_mo_427468

/-! This proof computes the normalized Gram–Schmidt residual by a Gram
determinant ratio and controls the error of an explicit finite expectation
formula using Gaussian tilting. The original question is due to Yaroslav
Bulatov. -/

section
open OMA.S_mo_427468
open OMA.S_mo_427468
open scoped RealInnerProductSpace
noncomputable section
namespace FelixGram

def gramJ {d m : ℕ} (g : Samples d m) : ℝ := (Matrix.gram ℝ (column g)).det

def gramD {d m : ℕ} (g : Samples d m) : ℝ :=
  (Matrix.gram ℝ (fun i : Fin m => column g i.castSucc)).det * ‖column g (Fin.last m)‖^2

theorem gram_factor {d m : ℕ} (g : Samples d m) :
    gramJ g = (Matrix.gram ℝ (fun i : Fin m => column g i.castSucc)).det *
      ‖column g (Fin.last m) - (spanBefore g).starProjection (column g (Fin.last m))‖^2 := by
  classical
  let v := column g
  let K := spanBefore g
  let a := Fin.last m
  let u := v a - K.starProjection (v a)
  let A := Matrix.gram ℝ v
  have hp := K.starProjection_apply_mem (v a)
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hp
  let k : Fin (m+1) → ℝ := Fin.lastCases 1 (fun i => -c i)
  let B := A.updateRow a (∑ i, k i • A i)
  have hdet : B.det = A.det := by simp [B,Matrix.det_updateRow_sum,k,a]
  have hrow (j) : B a j = ⟪u,v j⟫ := by
    simp only [B,Matrix.updateRow_self,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [Fin.sum_univ_castSucc]
    simp [k,a,A,u,←hc,inner_add_left,inner_neg_left,sum_inner,real_inner_smul_left,sub_eq_add_neg,add_comm]
    rfl
  have ho := K.sub_starProjection_mem_orthogonal (v a)
  have hzero (i : Fin m) : B a i.castSucc=0 := by
    rw [hrow]
    exact K.inner_left_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self i)) ho
  have haa : B a a = ‖u‖^2 := by
    rw [hrow,←real_inner_self_eq_norm_sq]
    have hh : ⟪u,K.starProjection (v a)⟫ = 0 := K.inner_left_of_mem_orthogonal hp ho
    conv_rhs => arg 2; change v a - K.starProjection (v a)
    rw [inner_sub_right,hh,sub_zero]
  have hminor : B.submatrix a.succAbove a.succAbove =
      Matrix.gram ℝ (fun i : Fin m => v i.castSucc) := by
    ext i j
    simp [B,a,A,Matrix.submatrix_apply,Matrix.updateRow_ne]
  change A.det = _ * ‖u‖^2
  rw [←hdet,Matrix.det_succ_row B a,Fin.sum_univ_castSucc]
  simp only [hzero,mul_zero,zero_mul,Finset.sum_const_zero,zero_add]
  change (-1:ℝ)^((a:ℕ)+(a:ℕ))* B a a * (B.submatrix a.succAbove a.succAbove).det = _
  rw [haa,hminor,←two_mul, pow_mul]
  norm_num [mul_comm,v]

theorem residual_gram_ratio {d m : ℕ} (g : Samples d m) (h : 0 < gramD g) :
    let v := column g (Fin.last m)
    let x := ‖v‖⁻¹ • v
    ‖x-(spanBefore g).starProjection x‖^2 = gramJ g/gramD g := by
  dsimp only
  rw [map_smul,←smul_sub,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,gram_factor]
  unfold gramD at h ⊢
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp h.ne'
  field_simp [ha,hb]

end FelixGram
end

section
open OMA.S_mo_427468
open MeasureTheory ProbabilityTheory OMA.S_mo_427468
noncomputable section
namespace FelixGram

private theorem gauss_fin_ac (n : ℕ) :
    (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) ≪ (volume : Measure (Fin n → ℝ)) := by
  induction n with
  | zero => rw [Measure.pi_of_empty,Measure.volume_pi_eq_dirac]
  | succ n ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
    have h := ((gaussianReal_absolutelyContinuous 0 (v:=1) one_ne_zero).prod ih).map e.measurable
    have hg := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => gaussianReal 0 1) 0).symm
    have hv := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
    exact hg.map_eq ▸ hv.map_eq ▸ h

theorem sampleLaw_ac (d m : ℕ) : sampleLaw d m ≪ volume := by
  let I := Fin (m+1) × Fin d
  let e := (Fintype.equivFin I).symm
  let f := MeasurableEquiv.piCongrLeft (fun _ : I => ℝ) e
  have h := (gauss_fin_ac (Fintype.card I)).map f.measurable
  have hg := measurePreserving_piCongrLeft (α:=fun _ : I => ℝ) (fun _ => gaussianReal 0 1) e
  have hv := volume_measurePreserving_piCongrLeft (fun _ : I => ℝ) e
  unfold sampleLaw
  rw [←hg.map_eq,←hv.map_eq]
  exact h

private def topSquare {d m k : ℕ} (ha : k ≤ m+1) (hb : k ≤ d) (g : Samples d m) :
    Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => g (Fin.castLE ha i,Fin.castLE hb j)

theorem first_columns_independent {d m k : ℕ} (ha : k ≤ m+1) (hb : k ≤ d) :
    ∀ᵐ g ∂sampleLaw d m, LinearIndependent ℝ (fun i : Fin k => column g (Fin.castLE ha i)) := by
  classical
  let V := Samples d m
  let S : Set V := {g | (topSquare ha hb g).det ≠ 0}
  let delta : V := fun p => if p.1.val=p.2.val then 1 else 0
  let L : ℝ →ₗ[ℝ] V := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight delta
  have cont : Continuous (fun g : V => (topSquare ha hb g).det) := by
    apply Continuous.matrix_det
    exact continuous_pi fun i => continuous_pi fun j => continuous_apply _
  have hS : MeasurableSet S := (isOpen_ne_fun cont continuous_const).measurableSet
  have hh : ∀ᵐ g ∂(volume : Measure V), g ∈ S := by
    apply ae_mem_of_ae_add_linearMap_mem L (volume : Measure ℝ) volume hS
    intro g
    let A := topSquare ha hb g
    have hc : (-A).charpoly ≠ 0 := (-A).charpoly_monic.ne_zero
    have hv : ∀ᵐ t : ℝ, (-A).charpoly.eval t ≠ 0 := by
      rw [ae_iff]
      simpa [Polynomial.IsRoot] using (Polynomial.finite_setOfPred_isRoot hc).measure_zero (μ:=volume)
    filter_upwards [hv] with t ht
    change (topSquare ha hb (g+L t)).det ≠ 0
    rw [Matrix.eval_charpoly,sub_neg_eq_add] at ht
    have eq : topSquare ha hb (g+L t) = Matrix.scalar (Fin k) t + A := by
      ext i j
      change g (Fin.castLE ha i,Fin.castLE hb j) + t * (if i.val=j.val then 1 else 0) = _
      by_cases h : i=j
      · subst j
        simp [topSquare,Matrix.scalar_apply,A,add_comm]
      · have hv : i.val ≠ j.val := fun he => h (Fin.ext he)
        simp [topSquare,Matrix.scalar_apply,A,h,hv]
    rwa [eq]
  filter_upwards [(sampleLaw_ac d m).ae_le hh] with g hg
  have hr := Matrix.linearIndependent_rows_of_det_ne_zero hg
  let P : Ambient d →ₗ[ℝ] (Fin k → ℝ) :=
    LinearMap.pi fun j => (Real.sqrt (((Fin.castLE hb j).val:ℝ)+1)) •
      (EuclideanSpace.projₗ (Fin.castLE hb j) : Ambient d →ₗ[ℝ] ℝ)
  apply LinearIndependent.of_comp P
  have heq : P ∘ (fun i : Fin k => column g (Fin.castLE ha i)) =
      fun i => topSquare ha hb g i := by
    ext i j
    change Real.sqrt ((j.val:ℝ)+1) * (g (Fin.castLE ha i,Fin.castLE hb j) /
      Real.sqrt ((j.val:ℝ)+1)) = g (Fin.castLE ha i,Fin.castLE hb j)
    have hn : Real.sqrt ((j.val:ℝ)+1) ≠ 0 := by positivity
    field_simp
  rw [heq]
  exact hr

theorem gramD_pos_ae {d m : ℕ} (hd : m<d) : ∀ᵐ g ∂sampleLaw d m, 0<gramD g := by
  filter_upwards [first_columns_independent (d:=d) (m:=m) (k:=m+1) le_rfl hd] with g h
  have hi : LinearIndependent ℝ (column g) := by simpa using h
  have hp : LinearIndependent ℝ (fun i : Fin m => column g i.castSucc) :=
    hi.comp Fin.castSucc (Fin.castSucc_injective m)
  exact mul_pos (Matrix.posDef_gram_of_linearIndependent hp).det_pos
    (sq_pos_of_pos (norm_pos_iff.mpr (hi.ne_zero (Fin.last m))))

theorem meanResidual_after_dimension {d m : ℕ} (hd : d ≤ m) : meanResidual d m=0 := by
  have hle : d ≤ m+1 := by omega
  unfold meanResidual
  apply integral_eq_zero_of_ae
  filter_upwards [first_columns_independent (d:=d) (m:=m) (k:=d) hle le_rfl] with g hg
  have hs := hg.span_eq_top_of_card_eq_finrank' (by simp)
  have hn : spanBefore g=⊤ := by
    apply top_unique
    rw [←hs]
    apply Submodule.span_mono
    rintro z ⟨i,rfl⟩
    exact ⟨Fin.castLE hd i,rfl⟩
  simp [hn,Submodule.starProjection_top]

end FelixGram
end

section
open OMA.S_mo_427468
open OMA.S_mo_427468
open scoped RealInnerProductSpace
noncomputable section
namespace FelixGram

theorem eval_entryPoly {d m : ℕ} (g : Samples d m) (i j : Fin (m+1)) :
    MvPolynomial.eval₂ (algebraMap ℚ ℝ) g (entryPoly i j) =
      ⟪column g i,column g j⟫ := by
  classical
  change MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) g _ = _
  rw [entryPoly, map_sum]
  simp only [map_mul,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',column,
    EuclideanSpace.inner_toLp_toLp,dotProduct,Pi.star_apply,star_trivial]
  apply Finset.sum_congr rfl
  intro k _
  have h : 0 < (k.val : ℝ) + 1 := by positivity
  change (algebraMap ℚ ℝ) (1 / ((k.val : ℚ) + 1)) * g (i,k) * g (j,k) = _
  push_cast
  rw [div_mul_div_comm,←sq,Real.sq_sqrt h.le]
  ring

theorem eval_subGramPoly {d m k : ℕ} (g : Samples d m) (p : Fin k → Fin (m+1)) :
    MvPolynomial.eval₂ (algebraMap ℚ ℝ) g (subGramPoly p).det =
      (Matrix.gram ℝ (fun i => column g (p i))).det := by
  change MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) g _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  exact eval_entryPoly g (p i) (p j)

theorem eval_numPoly {d m : ℕ} (g : Samples d m) :
    MvPolynomial.eval₂ (algebraMap ℚ ℝ) g (numPoly d m) = (Matrix.gram ℝ (column g)).det :=
  eval_subGramPoly g id

theorem eval_denPoly {d m : ℕ} (g : Samples d m) :
    MvPolynomial.eval₂ (algebraMap ℚ ℝ) g (denPoly d m) =
      (Matrix.gram ℝ (fun i : Fin m => column g i.castSucc)).det * ‖column g (Fin.last m)‖^2 := by
  rw [denPoly,MvPolynomial.eval₂_mul,eval_subGramPoly,eval_entryPoly,real_inner_self_eq_norm_sq]

theorem column_bound {d m : ℕ} (g : Samples d m) (i : Fin (m+1)) :
    ‖column g i‖^2 ≤ ∑ k : Fin d, g (i,k)^2 := by
  rw [←real_inner_self_eq_norm_sq,column,EuclideanSpace.inner_toLp_toLp]
  apply Finset.sum_le_sum
  intro k _
  have h : 1 ≤ (k.val : ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) k.val]
  simp only [Pi.star_apply,star_trivial]
  rw [div_mul_div_comm,←sq,←sq,Real.sq_sqrt (by linarith)]
  exact div_le_self (sq_nonneg _) h

theorem den_scaled_le_one {d m : ℕ} (g : Samples d m) :
    MvPolynomial.eval₂ (algebraMap ℚ ℝ) g (denPoly d m) *
      Real.exp (-((m:ℝ)+1)*(∑ i, (g i)^2)) ≤ 1 := by
  classical
  let v := fun i : Fin m => column g i.castSucc
  let A := Matrix.gram ℝ v
  let S := ∑ i, (g i)^2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hall : S = (∑ i : Fin m, ∑ k : Fin d, g (i.castSucc,k)^2) +
      ∑ k : Fin d, g (Fin.last m,k)^2 := by
    rw [show S = ∑ i, (g i)^2 from rfl,Fintype.sum_prod_type,Fin.sum_univ_castSucc]
  have htrace : A.trace ≤ S := by
    rw [hall]
    apply le_add_of_le_of_nonneg _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    apply Finset.sum_le_sum
    intro i _
    change ⟪column g i.castSucc,column g i.castSucc⟫ ≤ _
    rw [real_inner_self_eq_norm_sq]
    exact column_bound g i.castSucc
  have hlast : ‖column g (Fin.last m)‖^2 ≤ S := by
    rw [hall]
    exact (column_bound g _).trans (le_add_of_nonneg_left (by positivity))
  have hp : A.PosSemidef := Matrix.posSemidef_gram ℝ v
  have heig (i) : hp.isHermitian.eigenvalues i ≤ S := by
    apply le_trans _ htrace
    rw [hp.isHermitian.trace_eq_sum_eigenvalues]
    simpa using Finset.single_le_sum (s := Finset.univ)
      (f := hp.isHermitian.eigenvalues) (fun j _ => hp.eigenvalues_nonneg j) (Finset.mem_univ i)
  have hdet : A.det ≤ S^m := by
    rw [hp.isHermitian.det_eq_prod_eigenvalues]
    simpa using Finset.prod_le_prod (s := Finset.univ)
      (fun i _ => hp.eigenvalues_nonneg i) (fun i _ => heig i)
  rw [eval_denPoly]
  change (A.det * _) * Real.exp (-((m:ℝ)+1)*S) ≤ 1
  have hD : A.det * ‖column g (Fin.last m)‖^2 ≤ S^(m+1) := by
    rw [pow_succ]
    exact mul_le_mul hdet hlast (sq_nonneg _) (pow_nonneg hS _)
  have hE : S^(m+1) ≤ Real.exp (((m:ℝ)+1)*S) := by
    rw [← Nat.cast_succ,Real.exp_nat_mul]
    exact pow_le_pow_left₀ hS (by linarith [Real.add_one_le_exp S]) _
  have := mul_le_mul_of_nonneg_right (hD.trans hE) (Real.exp_pos (-((m:ℝ)+1)*S)).le
  rw [←Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero] at this
  simpa only [neg_mul] using this

end FelixGram
end

section
open OMA.S_mo_427468
noncomputable section
open MeasureTheory ProbabilityTheory Real Polynomial
open scoped NNReal ENNReal
namespace FelixGram

private theorem gaussian_derivs (v : ℝ) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ => exp (v*t^2/2)) =
      fun t => (momentPoly v k).eval t * exp (v*t^2/2) := by
  induction k with
  | zero => simp [momentPoly]
  | succ k hk =>
    ext x
    rw [iteratedDeriv_succ,hk]
    have h : HasDerivAt (fun x : ℝ => v*x^2/2) (v*x) x := by
      convert! (((hasDerivAt_id x).pow 2).const_mul v).div_const 2 using 1
      simp
      ring
    rw [((show HasDerivAt (fun t : ℝ => (momentPoly v k).eval t * exp (v*t^2/2)) _ x from
      ((momentPoly v k).hasDerivAt x).mul h.exp)).deriv]
    simp [momentPoly]
    ring

theorem integral_gaussian_pow (v : ℝ≥0) (k : ℕ) :
    (∫ x : ℝ, x^k ∂gaussianReal 0 v) = (momentPoly v k).eval 0 := by
  have h := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 v) (by simp) k
  rw [mgf_fun_id_gaussianReal] at h
  simp only [zero_mul,zero_add,Pi.pow_apply] at h
  rw [← h, gaussian_derivs]
  simp

theorem integral_moment (a k : ℕ) :
    (∫ x : ℝ, x^k * exp (-((a:ℝ)*x^2)) ∂gaussianReal 0 1) = momentValue a k := by
  have hp : (0:ℝ) < 1+2*a := by positivity
  have hvar : tiltVar a ≠ 0 := by
    intro h
    have hh := congrArg (fun z : ℝ≥0 => (z:ℝ)) h
    exact (inv_pos.mpr hp).ne' hh
  rw [momentValue,←integral_gaussian_pow,
    integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0) ≠ 0),
    integral_gaussianReal_eq_integral_smul hvar, ←integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  simp only [smul_eq_mul,gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
  have hs : √(2*π*(tiltVar a:ℝ)) = √(2*π)*√(tiltVar a:ℝ) :=
    Real.sqrt_mul (by positivity) _
  rw [hs]
  have he : -x^2/(2*(tiltVar a:ℝ)) = -x^2/2 + -((a:ℝ)*x^2) := by
    change -x^2/(2*(1+2*(a:ℝ))⁻¹) = _
    field_simp
    ring
  rw [he,Real.exp_add]
  have ht : 0 < (tiltVar a:ℝ) := inv_pos.mpr hp
  field_simp

theorem integrable_moment (a k : ℕ) :
    Integrable (fun x : ℝ => x^k * exp (-((a:ℝ)*x^2))) (gaussianReal 0 1) := by
  have h : MemLp (fun x : ℝ => x) (k:ℝ≥0∞) (gaussianReal 0 1) :=
    memLp_id_gaussianReal' _ (by simp)
  apply h.integrable_norm_pow'.mono' (by fun_prop)
  apply ae_of_all
  intro x
  simp only [norm_mul,norm_pow,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  apply mul_le_of_le_one_right (by positivity)
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))

end FelixGram
end

section
open OMA.S_mo_427468
open MeasureTheory ProbabilityTheory Real Finset
open scoped Polynomial
noncomputable section
namespace FelixGram
variable {ι : Type*} [Fintype ι]

def damp (a : ℕ) (x : ι → ℝ) : ℝ := exp (-(a:ℝ) * ∑ i, (x i)^2)

private theorem damp_prod (a : ℕ) (x : ι → ℝ) :
    damp a x = ∏ i, exp (-((a:ℝ)*(x i)^2)) := by
  rw [←Real.exp_sum]
  simp [damp,Finset.mul_sum,Finset.sum_neg_distrib]

private theorem expand (p : MvPolynomial ι ℚ) (a : ℕ) (x : ι → ℝ) :
    p.eval₂ (algebraMap ℚ ℝ) x * damp a x =
      ∑ s ∈ p.support, ((p.coeff s : ℚ) : ℝ) * ∏ i, ((x i)^(s i) * exp (-((a:ℝ)*(x i)^2))) := by
  rw [MvPolynomial.eval₂_eq',Finset.sum_mul,damp_prod]
  simp [Finset.prod_mul_distrib,mul_assoc]

theorem integrable_poly_damp (p : MvPolynomial ι ℚ) (a : ℕ) :
    Integrable (fun x : ι→ℝ => p.eval₂ (algebraMap ℚ ℝ) x * damp a x)
      (Measure.pi fun _ => gaussianReal 0 1) := by
  simp_rw [expand]
  apply integrable_finsetSum
  intro s _
  exact (Integrable.fintype_prod (fun i => integrable_moment a (s i))).const_mul _

theorem integral_poly_damp (p : MvPolynomial ι ℚ) (a : ℕ) :
    (∫ x : ι→ℝ, p.eval₂ (algebraMap ℚ ℝ) x * damp a x ∂Measure.pi fun _ => gaussianReal 0 1) =
      polyValue a p := by
  simp_rw [expand]
  rw [integral_finsetSum]
  · unfold polyValue
    apply Finset.sum_congr rfl
    intro s _
    rw [integral_const_mul,integral_fintype_prod_eq_prod (fun i x => x^(s i) * exp (-((a:ℝ)*x^2)))]
    simp_rw [integral_moment]
  · intro s _
    exact (Integrable.fintype_prod (fun i => integrable_moment a (s i))).const_mul _

def weightedEval (b : ℕ) (P : (MvPolynomial ι ℚ)[X]) (x : ι → ℝ) : ℝ :=
  P.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x) (damp b x)

private theorem weighted_expand (b : ℕ) (P : (MvPolynomial ι ℚ)[X]) (x : ι → ℝ) :
    weightedEval b P x =
    ∑ t ∈ P.support, (P.coeff t).eval₂ (algebraMap ℚ ℝ) x * damp (b*t) x := by
  rw [weightedEval,Polynomial.eval₂_eq_sum]
  unfold Polynomial.sum
  apply Finset.sum_congr rfl
  intro t _
  simp only [MvPolynomial.coe_eval₂Hom,damp,←Real.exp_nat_mul,Nat.cast_mul]
  ring_nf

theorem weighted_integrable (b : ℕ) (P : (MvPolynomial ι ℚ)[X]) :
    Integrable (weightedEval b P) (Measure.pi fun _ => gaussianReal 0 1) := by
  change Integrable (fun x => weightedEval b P x) _
  simp_rw [weighted_expand]
  apply integrable_finsetSum
  exact fun t _ => integrable_poly_damp _ _

theorem weighted_integral (b : ℕ) (P : (MvPolynomial ι ℚ)[X]) :
    (∫ x, weightedEval b P x ∂Measure.pi fun _ => gaussianReal 0 1) = polySeriesValue b P := by
  simp_rw [weighted_expand]
  rw [integral_finsetSum _ (fun t _ => integrable_poly_damp _ _)]
  simp_rw [integral_poly_damp]
  rfl

end FelixGram
end

section
open OMA.S_mo_427468
open MeasureTheory Filter Finset
open scoped Topology
noncomputable section
namespace FelixGram

def partialSum (K : ℕ) (j d : ℝ) : ℝ := j * ∑ k ∈ range K, (1-d)^k

theorem geometric_error {d j : ℝ} (hd : 0<d) (hd' : d≤1) (hj : 0≤j) (hj' : j≤d) (K : ℕ) :
    0 ≤ j/d - partialSum K j d ∧ j/d - partialSum K j d ≤ (1-d)^K := by
  have hs : (∑ k ∈ range K, (1-d)^k)*d = 1-(1-d)^K := by
    simpa using geom_sum_mul_neg (1-d) K
  have he : j/d - partialSum K j d = (j/d)*(1-d)^K := by
    unfold partialSum
    field_simp
    linear_combination -j * hs
  rw [he]
  have hpow : 0≤(1-d)^K := pow_nonneg (sub_nonneg.mpr hd') _
  exact ⟨mul_nonneg (div_nonneg hj hd.le) hpow,
    mul_le_of_le_one_left hpow ((div_le_one hd).mpr hj')⟩

theorem integral_remainder {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (D : Ω → ℝ) (hm : AEMeasurable D μ)
    (hd : ∀ᵐ x ∂μ, 0<D x ∧ D x≤1) :
    Tendsto (fun K : ℕ => ∫ x, (1-D x)^K ∂μ) atTop (𝓝 0) := by
  have ht : Tendsto (fun K : ℕ => ∫ x, (1-D x)^K ∂μ) atTop
      (𝓝 (∫ _ : Ω, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    · intro k
      fun_prop
    · exact integrable_const 1
    · intro k
      filter_upwards [hd] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hx.2) _)]
      exact pow_le_one₀ (sub_nonneg.mpr hx.2) (by linarith [hx.1])
    · filter_upwards [hd] with x hx
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hx.2) (by linarith [hx.1])
  simpa using ht

end FelixGram
end

section
open OMA.S_mo_427468
open MeasureTheory ProbabilityTheory Real Finset Filter Polynomial
open scoped Topology
noncomputable section
namespace FelixGram

variable {ι : Type*} [Fintype ι]

private theorem eval_low (p q : MvPolynomial ι ℚ) (K b : ℕ) (x : ι→ℝ) :
    weightedEval b (lowerPoly p q K) x =
      partialSum K (p.eval₂ (algebraMap ℚ ℝ) x * damp b x)
        (q.eval₂ (algebraMap ℚ ℝ) x * damp b x) := by
  classical
  simp [weightedEval,lowerPoly,partialSum,Polynomial.eval₂_finsetSum,Polynomial.eval₂_pow,Polynomial.eval₂_sub]

private theorem eval_err (q : MvPolynomial ι ℚ) (K b : ℕ) (x : ι→ℝ) :
    weightedEval b (errorPoly q K) x = (1-q.eval₂ (algebraMap ℚ ℝ) x * damp b x)^K := by
  simp [weightedEval,errorPoly,Polynomial.eval₂_pow,Polynomial.eval₂_sub]

theorem certified (p q : MvPolynomial ι ℚ) (b : ℕ) (f : (ι→ℝ)→ℝ)
    (he : ∀ᵐ x ∂Measure.pi (fun _ : ι => gaussianReal 0 1),
      f x = p.eval₂ (algebraMap ℚ ℝ) x / q.eval₂ (algebraMap ℚ ℝ) x)
    (hf : ∀ᵐ x ∂Measure.pi (fun _ : ι => gaussianReal 0 1), 0≤f x ∧ f x≤1)
    (hq : ∀ᵐ x ∂Measure.pi (fun _ : ι => gaussianReal 0 1),
      0<q.eval₂ (algebraMap ℚ ℝ) x * damp b x ∧ q.eval₂ (algebraMap ℚ ℝ) x * damp b x≤1) :
    (∀ K : ℕ, polySeriesValue b (lowerPoly p q K) ≤ ∫ x, f x ∂Measure.pi (fun _ => gaussianReal 0 1)) ∧
    (∀ K : ℕ, (∫ x, f x ∂Measure.pi (fun _ => gaussianReal 0 1)) ≤
        polySeriesValue b (lowerPoly p q K) + polySeriesValue b (errorPoly q K)) ∧
    Tendsto (fun K => polySeriesValue b (errorPoly q K)) atTop (𝓝 0) := by
  let μ := Measure.pi (fun _ : ι => gaussianReal 0 1)
  let J (x : ι→ℝ) := p.eval₂ (algebraMap ℚ ℝ) x * damp b x
  let D (x : ι→ℝ) := q.eval₂ (algebraMap ℚ ℝ) x * damp b x
  have hmeasD : AEMeasurable D μ := (integrable_poly_damp q b).aestronglyMeasurable.aemeasurable
  have hex : f =ᵐ[μ] fun x => J x/D x := by
    filter_upwards [he] with x hx
    dsimp [D,J,damp]
    rw [hx,mul_div_mul_right _ _ (Real.exp_pos _).ne']
  have hm : AEStronglyMeasurable f μ :=
    (((integrable_poly_damp p b).aestronglyMeasurable.aemeasurable.div hmeasD).aestronglyMeasurable).congr hex.symm
  have hfi : Integrable f μ := (integrable_const (1:ℝ)).mono' hm (by
    filter_upwards [hf] with x hx
    simpa [Real.norm_eq_abs,abs_of_nonneg hx.1] using hx.2)
  have herr (K : ℕ) : ∀ᵐ x ∂μ,
      0≤ f x - weightedEval b (lowerPoly p q K) x ∧
      f x - weightedEval b (lowerPoly p q K) x ≤ weightedEval b (errorPoly q K) x := by
    filter_upwards [hq,hf,hex] with x hd hfx hh
    change 0<D x ∧ D x≤1 at hd
    change f x=J x/D x at hh
    rw [hh] at hfx ⊢
    have hJ : 0≤J x := by simpa using (le_div_iff₀ hd.1).mp hfx.1
    have hJd : J x ≤ D x := (div_le_one hd.1).mp hfx.2
    simpa only [eval_low,eval_err,J,D] using geometric_error hd.1 hd.2 hJ hJd K
  refine ⟨?_,?_,?_⟩
  · intro K
    rw [←weighted_integral]
    apply integral_mono_ae (weighted_integrable _ _) hfi
    filter_upwards [herr K] with x hx using by linarith [hx.1]
  · intro K
    rw [←weighted_integral,←weighted_integral,←integral_add (weighted_integrable _ _) (weighted_integrable _ _)]
    apply integral_mono_ae hfi ((weighted_integrable _ _).add (weighted_integrable _ _))
    filter_upwards [herr K] with x hx using by simpa [Pi.add_apply] using sub_le_iff_le_add'.mp hx.2
  · have hlim := integral_remainder D hmeasD hq
    simpa only [←weighted_integral,eval_err,D,μ] using hlim

end FelixGram
end

section
open OMA.S_mo_427468
open MeasureTheory ProbabilityTheory OMA.S_mo_427468
open scoped ENNReal
noncomputable section
namespace FelixGram

instance (d m : ℕ) : IsProbabilityMeasure (sampleLaw d m) := by
  unfold sampleLaw
  infer_instance

private theorem normalized_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
  by_cases h : v=0
  · simp [h]
  · simp [norm_smul, norm_ne_zero_iff.mpr h]

theorem meanResidual_mem_Icc (d m : ℕ) : meanResidual d m ∈ Set.Icc 0 1 := by
  unfold meanResidual
  constructor
  · exact integral_nonneg fun _ => sq_nonneg _
  · calc
      _ ≤ ∫ _, (1:ℝ) ∂sampleLaw d m := by
        apply integral_mono_of_nonneg (ae_of_all _ (fun _ => sq_nonneg _)) (integrable_const 1)
        apply ae_of_all
        intro g
        let v := column g (Fin.last m)
        let x := ‖v‖⁻¹ • v
        let V := spanBefore g
        change ‖x - V.starProjection x‖^2 ≤ 1
        rw [←Submodule.starProjection_orthogonal_val]
        exact pow_le_one₀ (norm_nonneg _) ((Vᗮ.norm_starProjection_apply_le x).trans (normalized_norm v))
      _ = 1 := by simp

theorem meanResidual_first {d : ℕ} (hd : 0 < d) : meanResidual d 0 = 1 := by
  let a : Fin d := ⟨0,hd⟩
  let p : Fin (0+1) × Fin d := (Fin.last 0,a)
  have hm := measurePreserving_eval (fun _ : Fin (0+1) × Fin d => gaussianReal 0 1) p
  have hg : ∀ᵐ g ∂sampleLaw d 0, g p ≠ 0 := by
    let _ := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    have hx : ∀ᵐ x ∂gaussianReal 0 1, x ≠ 0 := ae_iff.mpr (by simp)
    exact hm.quasiMeasurePreserving.ae hx
  unfold meanResidual
  calc
    _ = ∫ _, (1:ℝ) ∂sampleLaw d 0 := by
      apply integral_congr_ae
      filter_upwards [hg] with g hg
      have hn : column g (Fin.last 0) ≠ 0 := by
        intro h
        apply hg
        have he := congrArg (fun v : Ambient d => v a) h
        simpa [column,p,a] using he
      have hs : spanBefore g = ⊥ := by simp [spanBefore]
      have hz : ‖column g 0‖ ≠ 0 := norm_ne_zero_iff.mpr (by simpa using hn)
      simp [hs, norm_smul, hz]
    _ = 1 := by simp

end FelixGram
end

section
open OMA.S_mo_427468
open MeasureTheory ProbabilityTheory Filter OMA.S_mo_427468
open scoped Topology
noncomputable section
namespace FelixGram

theorem finite_formula (d m : ℕ) (hd : m<d) :
    (∀ K, lowerValue d m K ≤ meanResidual d m ∧ meanResidual d m ≤ lowerValue d m K + errorValue d m K) ∧
    Tendsto (errorValue d m) atTop (𝓝 0) := by
  let f (g : Samples d m) :=
    let v := column g (Fin.last m)
    let x := ‖v‖⁻¹ • v
    ‖x-(spanBefore g).starProjection x‖^2
  have hr := gramD_pos_ae (m:=m) (d:=d) hd
  have he : ∀ᵐ g ∂sampleLaw d m,
      f g = (numPoly d m).eval₂ (algebraMap ℚ ℝ) g / (denPoly d m).eval₂ (algebraMap ℚ ℝ) g := by
    filter_upwards [hr] with g hg
    rw [eval_numPoly,eval_denPoly]
    exact residual_gram_ratio g hg
  have hf : ∀ᵐ g ∂sampleLaw d m, 0≤f g ∧ f g≤1 := by
    apply ae_of_all
    intro g
    let v := column g (Fin.last m)
    let x := ‖v‖⁻¹ • v
    let V := spanBefore g
    change 0≤‖x-V.starProjection x‖^2 ∧ ‖x-V.starProjection x‖^2≤1
    rw [←Submodule.starProjection_orthogonal_val]
    refine ⟨sq_nonneg _,pow_le_one₀ (norm_nonneg _) ((Vᗮ.norm_starProjection_apply_le x).trans ?_)⟩
    by_cases hh : v=0
    · simp [x,hh]
    · simp [x,norm_smul,norm_ne_zero_iff.mpr hh]
  have hq : ∀ᵐ g ∂sampleLaw d m,
      0 < (denPoly d m).eval₂ (algebraMap ℚ ℝ) g * damp (m+1) g ∧
      (denPoly d m).eval₂ (algebraMap ℚ ℝ) g * damp (m+1) g ≤ 1 := by
    filter_upwards [hr] with g hg
    refine ⟨mul_pos ?_ (Real.exp_pos _),?_⟩
    · rw [eval_denPoly]
      exact hg
    · simpa [damp] using den_scaled_le_one g
  obtain ⟨hl,hu,ht⟩ := certified (numPoly d m) (denPoly d m) (m+1) f he hf hq
  exact ⟨fun K => ⟨hl K,hu K⟩,ht⟩

end FelixGram
end

section
open OMA.S_mo_427468
open MeasureTheory ProbabilityTheory OMA.S_mo_427468
noncomputable section
namespace FelixGram

private def omitFirst {d m : ℕ} (g : Samples d (m+1)) : Samples d m := fun p => g (p.1.succ,p.2)

private theorem omitFirst_preserves (d m : ℕ) : MeasurePreserving (omitFirst (d:=d) (m:=m))
    (sampleLaw d (m+1)) (sampleLaw d m) := by
  let I := Fin (m+1) × Fin d
  let J := Fin (m+2) × Fin d
  let e : I → J := fun p => (p.1.succ,p.2)
  have he : Function.Injective e := fun p q h => Prod.ext
    (Fin.succ_injective _ (congrArg Prod.fst h)) (congrArg (fun z : J => z.2) h)
  let μ : J → Measure ℝ := fun _ => gaussianReal 0 1
  have hi := (iIndepFun_pi (μ:=μ) (X:=fun _ => id) (fun _ => aemeasurable_id)).precomp he
  refine ⟨measurable_pi_lambda _ (fun p => measurable_pi_apply (e p)),?_⟩
  change (Measure.pi μ).map (fun g p => g (e p)) = _
  rw [hi.map_fun_eq_pi_map (fun p => (measurable_pi_apply (e p)).aemeasurable)]
  simp only [(measurePreserving_eval μ _).map_eq]
  rfl

private def normResid {d m : ℕ} (g : Samples d m) : ℝ :=
  let v := column g (Fin.last m)
  let x := ‖v‖⁻¹ • v
  ‖x-(spanBefore g).starProjection x‖^2

private theorem normResid_le_one {d m : ℕ} (g : Samples d m) : normResid g≤1 := by
  let v := column g (Fin.last m)
  let x := ‖v‖⁻¹ • v
  have hx : ‖x‖ ≤ 1 := by
    by_cases h : v=0
    · simp [x,h]
    · simp [x,norm_smul,norm_ne_zero_iff.mpr h]
  change ‖x-(spanBefore g).starProjection x‖^2 ≤ 1
  rw [←Submodule.starProjection_orthogonal_val]
  exact pow_le_one₀ (norm_nonneg _) (((spanBefore g)ᗮ.norm_starProjection_apply_le x).trans hx)

private theorem normResid_integrable {d m : ℕ} (hd : m<d) : Integrable (normResid (d:=d) (m:=m)) (sampleLaw d m) := by
  have hc (i : Fin (m+1)) : Continuous (fun g : Samples d m => column g i) :=
    (PiLp.continuous_toLp _ _).comp (continuous_pi (fun j => (continuous_apply (i,j)).div_const _))
  have hcj : Continuous (gramJ (d:=d) (m:=m)) := by
    apply Continuous.matrix_det
    exact continuous_pi fun i => continuous_pi fun j => (hc i).inner (hc j)
  have hcd : Continuous (gramD (d:=d) (m:=m)) := by
    apply Continuous.mul _ ((hc (Fin.last m)).norm.pow 2)
    apply Continuous.matrix_det
    exact continuous_pi fun i => continuous_pi fun j => (hc i.castSucc).inner (hc j.castSucc)
  have hm := (hcj.measurable.div hcd.measurable).aestronglyMeasurable (μ:=sampleLaw d m)
  have eq : normResid =ᵐ[sampleLaw d m] fun g => gramJ g/gramD g := by
    filter_upwards [gramD_pos_ae hd] with g hg
    exact residual_gram_ratio g hg
  apply (integrable_const (1:ℝ)).mono' (hm.congr eq.symm)
  apply ae_of_all
  intro g
  have hn : 0 ≤ normResid g := sq_nonneg _
  rw [Real.norm_eq_abs,abs_of_nonneg hn]
  exact normResid_le_one g

private theorem normResid_drop {d m : ℕ} (g : Samples d (m+1)) : normResid g ≤ normResid (omitFirst g) := by
  let K := spanBefore g
  let R := spanBefore (omitFirst g)
  let u := column g (Fin.last (m+1))
  let x := ‖u‖⁻¹ • u
  have hs : R ≤ K := by
    apply Submodule.span_mono
    rintro z ⟨i,rfl⟩
    exact ⟨i.succ,rfl⟩
  change ‖x-K.starProjection x‖^2 ≤ ‖x-R.starProjection x‖^2
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [Submodule.starProjection_minimal]
  have hb : BddBelow (Set.range (fun w : K => ‖x - (w : Ambient d)‖)) :=
    ⟨0,Set.forall_mem_range.mpr (fun w => norm_nonneg _)⟩
  exact ciInf_le hb (⟨R.starProjection x,hs (R.starProjection_apply_mem x)⟩ : K)

theorem meanResidual_antitone (d : ℕ) : Antitone (meanResidual d) := by
  apply antitone_nat_of_succ_le
  intro m
  by_cases hd : m<d
  · let H := omitFirst_preserves d m
    have hg := normResid_integrable hd
    have heq : (∫ g, normResid (omitFirst g) ∂sampleLaw d (m+1)) =
        ∫ y, normResid y ∂sampleLaw d m := by
      rw [← H.map_eq,integral_map H.measurable.aemeasurable]
      rw [H.map_eq]
      exact hg.aestronglyMeasurable
    change (∫ g, normResid g ∂sampleLaw d (m+1)) ≤ ∫ g, normResid g ∂sampleLaw d m
    rw [←heq]
    apply integral_mono_of_nonneg (ae_of_all _ (fun g => sq_nonneg _)) ((H.integrable_comp hg.aestronglyMeasurable).mpr hg)
    exact ae_of_all _ normResid_drop
  · have h := le_of_not_gt hd
    rw [meanResidual_after_dimension h,meanResidual_after_dimension (h.trans (Nat.le_succ _))]

end FelixGram
end

open FelixGram
theorem OMA.solution : type_of% @OMA.S_mo_427468.main := by
  exact ⟨fun _ => meanResidual_first, fun _ _ => meanResidual_after_dimension, meanResidual_antitone, finite_formula⟩
