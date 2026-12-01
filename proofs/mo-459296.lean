import OMAStatements.S_mo_459296

section
open Filter NormedSpace
open scoped Topology

namespace FelixGolden

section Banach
variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E] [NormOneClass E]

omit [CompleteSpace E] in
private theorem norm_exp_majorant (A : E) : ‖exp A‖ ≤ Real.exp ‖A‖ := by
  rw [Real.exp_eq_exp_ℝ, exp_eq_tsum ℝ, exp_eq_tsum ℝ]
  calc
    _ ≤ ∑' k : ℕ, ‖(k.factorial : ℝ)⁻¹ • A^k‖ :=
      norm_tsum_le_tsum_norm (norm_expSeries_summable' (𝕂 := ℝ) A)
    _ ≤ _ := (norm_expSeries_summable' (𝕂 := ℝ) A).tsum_le_tsum (fun k => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (norm_pow_le A k) (by positivity))
      (expSeries_summable' (𝕂 := ℝ) ‖A‖)

omit [NormedAlgebra ℝ E] [CompleteSpace E] in
private theorem power_error (a b : E) {r : ℝ} (hr : 1 ≤ r) (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r)
    (n : ℕ) : ‖a^n-b^n‖ ≤ n * r^n * ‖a-b‖ := by
  have hr₀ : 0 ≤ r := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := (norm_pow_le a n).trans (pow_le_pow_left₀ (norm_nonneg a) ha n)
    have hpow : r^n ≤ r^(n+1) := by
      rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg hr₀ n) hr
    calc
      ‖a^(n+1)-b^(n+1)‖ = ‖a^n*(a-b) + (a^n-b^n)*b‖ := by
        congr 1; noncomm_ring
      _ ≤ ‖a^n*(a-b)‖ + ‖(a^n-b^n)*b‖ := norm_add_le _ _
      _ ≤ ‖a^n‖*‖a-b‖ + ‖a^n-b^n‖*‖b‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ r^(n+1)*‖a-b‖ + (n * r^n * ‖a-b‖)*r :=
        add_le_add (mul_le_mul_of_nonneg_right (hn.trans hpow) (norm_nonneg _))
          (mul_le_mul ih hb (norm_nonneg _) (by positivity))
      _ = _ := by rw [pow_succ, Nat.cast_add_one]; ring

omit [NormOneClass E] in
private theorem derivative_exp_zero (a : E) :
    HasDerivAt (fun t : ℝ => exp (t • a)) a 0 := by
  simpa using hasDerivAt_exp_smul_const a (0 : ℝ)

theorem lie_trotter {E' : Type*} [NormedRing E'] [NormedAlgebra ℝ E'] [CompleteSpace E']
    [NormOneClass E'] (A B : E') :
    Tendsto (fun n : ℕ => (exp ((n:ℝ)⁻¹ • A) * exp ((n:ℝ)⁻¹ • B))^n) atTop
      (𝓝 (exp (A+B))) := by
  let X := fun t : ℝ => exp (t • A) * exp (t • B)
  let Y := fun t : ℝ => exp (t • (A+B))
  let C := ‖A‖ + ‖B‖
  have hX : HasDerivAt X (A+B) 0 := by
    simpa [X, Pi.mul_def, add_comm] using (derivative_exp_zero A).mul (derivative_exp_zero B)
  have hY : HasDerivAt Y (A+B) 0 := derivative_exp_zero (A+B)
  have hd : HasDerivAt (fun t => X t - Y t) 0 0 := by simpa [Pi.sub_def] using hX.sub hY
  have hinv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [one_div] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      simp [Nat.ne_of_gt hn]
  have herr : Tendsto (fun n : ℕ => (n:ℝ) * ‖X (n:ℝ)⁻¹ - Y (n:ℝ)⁻¹‖) atTop (𝓝 0) := by
    have h := hd.tendsto_slope_zero.comp hinv
    simpa [Function.comp_def, X, Y, norm_smul, Real.norm_eq_abs] using h.norm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun n : ℕ => (n:ℝ) * ‖X (n:ℝ)⁻¹ - Y (n:ℝ)⁻¹‖ * Real.exp C)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn₀ : (n:ℝ) ≠ 0 := by positivity
    let t : ℝ := (n:ℝ)⁻¹
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have hR : 1 ≤ Real.exp (t*C) := Real.one_le_exp (mul_nonneg ht (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    have hnorm (Z : E') : ‖exp (t • Z)‖ ≤ Real.exp (t*‖Z‖) := by
      simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] using norm_exp_majorant (t • Z)
    have hx : ‖X t‖ ≤ Real.exp (t*C) := by
      calc
        _ ≤ _ := norm_mul_le _ _
        _ ≤ _ := mul_le_mul (hnorm A) (hnorm B) (norm_nonneg _) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add, ← mul_add]
    have hy : ‖Y t‖ ≤ Real.exp (t*C) := (hnorm (A+B)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (norm_add_le A B) ht))
    have hp : Y t ^ n = exp (A+B) := by
      let _ : NormedAlgebra ℚ E' := .restrictScalars ℚ ℝ E'
      dsimp [Y]; rw [← exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      simp [t, hn₀]
    have he : Real.exp (t*C)^n = Real.exp C := by
      rw [← Real.exp_nat_mul]; congr 1; dsimp [t]; field_simp
    change ‖X t^n - exp (A+B)‖ ≤ _
    rw [← hp]
    calc
      _ ≤ _ := power_error (X t) (Y t) hR hx hy n
      _ = _ := by rw [he]; ring
  · simpa using herr.mul_const (Real.exp C)

end Banach

open scoped Matrix.Norms.Operator in
theorem matrix_lie_trotter (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    Tendsto (fun j : ℕ =>
      (exp ((1/(2^j:ℝ)) • A) * exp ((1/(2^j:ℝ)) • B)) ^ (2^j:ℕ)) atTop
      (𝓝 (exp (A+B))) := by
  cases n with
  | zero => exact tendsto_const_nhds.congr (fun _ => Subsingleton.elim _ _)
  | succ n =>
    have h := (lie_trotter A B).comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
    simp only [Function.comp_def, Nat.cast_pow, Nat.cast_ofNat] at h
    simp only [one_div]
    convert! h using 1

end FelixGolden
end

section
open Matrix Module InnerProductSpace

namespace FelixGolden

private theorem diag_product {n : ℕ} {P Q : Matrix (Fin n) (Fin n) ℂ}
    (hP : P.IsUpperTriangular) (hQ : Q.IsUpperTriangular) (i : Fin n) :
    (P*Q) i i = P i i * Q i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hij | hij
    · rw [hP (show id j < id i from hij),zero_mul]
    · rw [hQ (show id i < id j from hij),mul_zero]
  · simp

/-- Gram-Schmidt triangularizes a diagonalizable operator in the prescribed eigenvalue order. -/
theorem exists_schur_basis {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (T : E →ₗ[ℂ] E) (b : Basis (Fin n) ℂ E) (v : Fin n → ℂ)
    (hv : T.toMatrix b b = diagonal v) :
    ∃ q : OrthonormalBasis (Fin n) ℂ E, (T.toMatrix q.toBasis q.toBasis).IsUpperTriangular ∧
      ∀ i, T.toMatrix q.toBasis q.toBasis i i = v i := by
  let h := Module.finrank_eq_card_basis b
  let q := gramSchmidtOrthonormalBasis h b
  let P := q.toBasis.toMatrix b
  let Q := b.toMatrix q.toBasis
  have hP : P.IsUpperTriangular := gramSchmidtOrthonormalBasis_inv_isUpperTriangular h b
  have hinv : Invertible P := Basis.invertibleToMatrix q.toBasis b
  have hcancel : P*Q=1 := Basis.toMatrix_mul_toMatrix_flip _ _
  have hQ : Q.IsUpperTriangular := by
    have H := Matrix.blockTriangular_inv_of_blockTriangular hP
    rwa [Matrix.inv_eq_right_inv hcancel] at H
  have he : P * diagonal v * Q = T.toMatrix q.toBasis q.toBasis := by
    rw [← hv]
    exact basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix _ _ _ _ _
  have hD : (diagonal v).IsUpperTriangular := blockTriangular_diagonal v
  refine ⟨q, he ▸ (hP.mul hD).mul hQ, ?_⟩
  intro i
  have h1 := diag_product hP hQ i
  rw [hcancel,one_apply_eq] at h1
  rw [← he,diag_product (hP.mul hD) hQ,diag_product hP hD,diagonal_apply_eq]
  linear_combination -v i * h1

open Unitary
open scoped Matrix

/-- Matrix form of Schur triangularization for a supplied diagonalization. -/
theorem schur_of_diagonalization {n : ℕ} (M S : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ)
    (hS : IsUnit S) (hM : M = S * diagonal v * S⁻¹) :
    ∃ U : unitary (Matrix (Fin n) (Fin n) ℂ),
      let N := conjStarAlgAut ℂ _ (star U) M
      N.IsUpperTriangular ∧ ∀ i, N i i = v i := by
  let a := EuclideanSpace.basisFun (Fin n) ℂ
  let b := a.toBasis.map (S.toLinearEquiv a.toBasis ((Matrix.isUnit_iff_isUnit_det S).mp hS))
  have hB : a.toBasis.toMatrix b = S := by
    change a.toBasis.toMatrix ((S.toLin a.toBasis a.toBasis) ∘ a.toBasis) = S
    rw [← LinearMap.toMatrix_eq_basisToMatrix, LinearMap.toMatrix_toLin]
  have hBi : b.toMatrix a.toBasis = S⁻¹ := by
    apply Eq.symm
    apply Matrix.inv_eq_right_inv
    rw [← hB]
    exact Basis.toMatrix_mul_toMatrix_flip _ _
  let T := (diagonal v).toLin b b
  have hTb : T.toMatrix b b = diagonal v := LinearMap.toMatrix_toLin _ _ _
  have hTa : T.toMatrix a.toBasis a.toBasis = M := by
    rw [← basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix a.toBasis b a.toBasis b T,
      hTb,hB,hBi,hM]
  obtain ⟨q,hq,hd⟩ := exists_schur_basis T b v hTb
  let U : unitary (Matrix (Fin n) (Fin n) ℂ) :=
    ⟨a.toBasis.toMatrix q, a.toMatrix_orthonormalBasis_mem_unitary q⟩
  have hs : (star U : Matrix (Fin n) (Fin n) ℂ) = q.toBasis.toMatrix a.toBasis := by
    calc _ = (U : Matrix (Fin n) (Fin n) ℂ)⁻¹ := (Matrix.inv_eq_right_inv (coe_mul_star_self U)).symm
         _ = _ := Matrix.inv_eq_right_inv (Basis.toMatrix_mul_toMatrix_flip a.toBasis q.toBasis)
  have he : conjStarAlgAut ℂ _ (star U) M = T.toMatrix q.toBasis q.toBasis := by
    rw [conjStarAlgAut_apply]
    change (star U : Matrix (Fin n) (Fin n) ℂ) * M * (star (star U) : unitary _) = _
    rw [star_star,hs,← hTa]
    change q.toBasis.toMatrix a.toBasis * T.toMatrix a.toBasis a.toBasis * a.toBasis.toMatrix q.toBasis = _
    exact basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix _ _ _ _ _
  exact ⟨U,he.symm ▸ hq,fun i => he.symm ▸ hd i⟩

end FelixGolden
end

section
open Set
namespace FelixGolden

noncomputable def traceWeight (d : ℕ) (x : ℝ) : ℝ :=
  x^d - (d:ℝ)^2*x + ((d:ℝ)^2-d)*Real.log x

theorem traceWeight_shape (d : ℕ) (hd : 1 ≤ d) :
    ConvexOn ℝ (Ici 1) (traceWeight d) ∧ MonotoneOn (traceWeight d) (Ici 1) := by
  obtain _ | _ | k := d
  · omega
  · change ConvexOn ℝ (Ici 1) (traceWeight 1) ∧ MonotoneOn (traceWeight 1) (Ici 1)
    have he : traceWeight 1 = fun _ => 0 := by funext x; simp [traceWeight]
    rw [he]
    exact ⟨convexOn_const _ (convex_Ici _), monotoneOn_const⟩
  let D : ℝ := k+2
  let p (x : ℝ) := D*x^(k+1) - D^2 + (D^2-D)*x⁻¹
  let q (x : ℝ) := D*(D-1)*(x^k - (x^2)⁻¹)
  let f := traceWeight (k+2)
  have hf (x : ℝ) (hx : 1 ≤ x) : HasDerivAt f (p x) x := by
    have hn : x ≠ 0 := by linarith
    have h := (((hasDerivAt_pow (k+2) x).sub ((hasDerivAt_id x).const_mul (D^2))).add
      ((Real.hasDerivAt_log hn).const_mul (D^2-D)))
    unfold f traceWeight
    convert h using 1 <;> (try funext y) <;> (try dsimp [p, D]) <;> (try push_cast) <;> (first | rfl | ring)
  have hp (x : ℝ) (hx : 1 ≤ x) : HasDerivAt p (q x) x := by
    have hn : x ≠ 0 := by linarith
    have h := ((((hasDerivAt_pow (k+1) x).const_mul D).sub_const (D^2)).add
      (((hasDerivAt_id x).inv hn).const_mul (D^2-D)))
    convert h using 1 <;> (try dsimp [p, q, D]) <;> (try push_cast) <;> (first | rfl | ring)
  have hq (x : ℝ) (hx : 1 ≤ x) : 0 ≤ q x := by
    have hh : 1 ≤ x^2 := one_le_pow₀ hx
    have hi : (x^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hh
    have hj : 1 ≤ x^k := one_le_pow₀ hx
    dsimp [q,D]
    exact mul_nonneg (mul_nonneg (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) k])) (by linarith)
  have hc : ContinuousOn f (Ici 1) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hm : MonotoneOn p (Ici 1) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    (fun x hx => (hp x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hp x (interior_subset hx)).hasDerivWithinAt) (fun x hx => hq x (interior_subset hx))
  constructor
  · exact convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici _) hc
      (fun x hx => (hf x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => (hp x (interior_subset hx)).hasDerivWithinAt) (fun x hx => hq x (interior_subset hx))
  · apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) hc
      (fun x hx => (hf x (interior_subset hx)).hasDerivWithinAt)
    intro x hx
    have hh : p 1 ≤ p x := hm (show (1:ℝ) ∈ Ici (1:ℝ) from Set.mem_Ici.mpr le_rfl) (interior_subset hx) (interior_subset hx)
    have hz : p 1 = 0 := by simp [p]
    rwa [hz] at hh

/-- A doubly stochastic bound on squared eigenvalues plus equality of log
determinants suffices for the quantitative power trace estimate. -/
theorem power_gap {ι : Type*} [Fintype ι] (d : ℕ) (hd : 1 ≤ d)
    (x y : ι → ℝ) (W : ι → ι → ℝ)
    (hx : ∀ i, 1 ≤ x i) (hy : ∀ i, 1 ≤ y i) (hw : ∀ i j, 0 ≤ W i j)
    (hr : ∀ i, ∑ j, W i j = 1) (hc : ∀ j, ∑ i, W i j = 1)
    (hdom : ∀ i, x i ≤ ∑ j, W i j * y j)
    (hdet : ∑ i, Real.log (x i) = ∑ j, Real.log (y j)) :
    (d:ℝ)^2 * (∑ j, y j - ∑ i, x i) ≤ ∑ j, (y j)^d - ∑ i, (x i)^d := by
  obtain ⟨hconv,hmono⟩ := traceWeight_shape d hd
  have hrow (i : ι) : traceWeight d (x i) ≤ ∑ j, W i j * traceWeight d (y j) := by
    have hj := hconv.map_sum_le (t:=Finset.univ) (w:=W i) (p:=y)
      (fun j _ => hw i j) (hr i) (fun j _ => hy j)
    exact (hmono (hx i) (le_trans (hx i) (hdom i)) (hdom i)).trans (by simpa using hj)
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hrow i)
  rw [Finset.sum_comm] at hsum
  simp_rw [← Finset.sum_mul, hc, one_mul] at hsum
  simp only [traceWeight, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hdet] at hsum
  linarith

end FelixGolden
end

section
open scoped Matrix ComplexOrder
open Matrix Unitary
namespace FelixGolden

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private theorem gram_diag {n : ℕ} (M : Mat n) (i : Fin n) :
    ((Mᴴ*M) i i).re = ∑ j, Complex.normSq (M j i) := by
  simp [Matrix.mul_apply, conjTranspose_apply, Complex.re_sum, ← Complex.normSq_eq_conj_mul_self]

private theorem unit_row {n : ℕ} (U : unitary (Mat n)) (i : Fin n) :
    ∑ j, Complex.normSq ((U : Mat n) i j) = 1 := by
  have h := congrArg (fun V : Mat n => (V i i).re) (coe_mul_star_self U)
  simpa [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, Complex.mul_conj,
    Complex.re_sum] using h

private theorem unit_col {n : ℕ} (U : unitary (Mat n)) (i : Fin n) :
    ∑ j, Complex.normSq ((U : Mat n) j i) = 1 := by
  have h := congrArg (fun V : Mat n => (V i i).re) (coe_star_mul_self U)
  simpa only [star_eq_conjTranspose, gram_diag, Matrix.one_apply_eq, Complex.one_re] using h

private theorem spectral_diag {n : ℕ} {G : Mat n} (hG : G.IsHermitian) (i : Fin n) :
    (G i i).re = ∑ j, Complex.normSq ((hG.eigenvectorUnitary : Mat n) i j) * hG.eigenvalues j := by
  conv_lhs => rw [hG.spectral_theorem, conjStarAlgAut_apply]
  rw [Matrix.mul_apply]
  simp only [star_eq_conjTranspose, conjTranspose_apply, mul_diagonal, Complex.re_sum, Function.comp_apply]
  apply Finset.sum_congr rfl; intro j _
  rw [mul_right_comm]
  simp [Complex.mul_conj, ← Complex.ofReal_mul]

private theorem spectral_trace {n : ℕ} {G : Mat n} (hG : G.IsHermitian) (d : ℕ) :
    (G^d).trace.re = ∑ j, (hG.eigenvalues j)^d := by
  conv_lhs => rw [hG.spectral_theorem, ← map_pow, Matrix.diagonal_pow, conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, coe_star_mul_self, one_mul, Matrix.trace_diagonal]
  simp [Complex.re_sum, Pi.pow_apply, ← Complex.ofReal_pow]

private theorem tri_diag_mul {n : ℕ} {A B : Mat n} (hA : A.IsUpperTriangular)
    (hB : B.IsUpperTriangular) (i : Fin n) : (A*B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with h|h
    · rw [hA h, zero_mul]
    · rw [hB h, mul_zero]
  · simp

private theorem tri_diag_pow {n : ℕ} {M : Mat n} (hM : M.IsUpperTriangular) (d : ℕ) (i : Fin n) :
    (M^d) i i = (M i i)^d := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ, tri_diag_mul (hM.pow _) hM, ih, pow_succ]

theorem triangular_trace_gap {n : ℕ} (M : Mat n) (l : Fin n → ℝ)
    (hM : M.IsUpperTriangular) (hm : ∀ i, M i i = (l i : ℂ)) (hl : ∀ i, 1 ≤ l i)
    (hG : (Mᴴ*M).IsHermitian) (hy : ∀ i, 1 ≤ hG.eigenvalues i) (d : ℕ) (hd : 1 ≤ d) :
    (d:ℝ)^2 * ((Mᴴ*M).trace.re - (M^2).trace.re) ≤
      ((Mᴴ*M)^d).trace.re - (M^(2*d)).trace.re := by
  let U := hG.eigenvectorUnitary
  let x (i : Fin n) := (l i)^2
  have hx (i : Fin n) : 1 ≤ x i := one_le_pow₀ (hl i)
  have hj (i : Fin n) : x i ≤ ∑ j, Complex.normSq ((U : Mat n) i j) * hG.eigenvalues j := by
    rw [← spectral_diag hG, gram_diag]
    have hh := Finset.single_le_sum (s:=Finset.univ) (f:=fun j => Complex.normSq (M j i))
      (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
    simpa [hm, x, Complex.normSq_ofReal, pow_two] using hh
  have hdet : ∏ i, x i = ∏ i, hG.eigenvalues i := by
    have h := hG.det_eq_prod_eigenvalues
    rw [det_mul, det_conjTranspose, det_of_isUpperTriangular hM] at h
    simpa [hm, x, pow_two, Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← Complex.ofReal_mul] using h
  have hlog : ∑ i, Real.log (x i) = ∑ j, Real.log (hG.eigenvalues j) := by
    rw [← Real.log_prod (fun i _ => (lt_of_lt_of_le zero_lt_one (hx i)).ne'),
      ← Real.log_prod (fun i _ => (lt_of_lt_of_le zero_lt_one (hy i)).ne'), hdet]
  have htr (b : ℕ) : (M^(2*b)).trace.re = ∑ i, (x i)^b := by
    simp [Matrix.trace, Matrix.diag, tri_diag_pow hM, hm, Complex.re_sum, x, pow_mul, ← Complex.ofReal_pow]
  have a := power_gap d hd x hG.eigenvalues (fun i j => Complex.normSq ((U : Mat n) i j))
    hx hy (fun _ _ => Complex.normSq_nonneg _) (unit_row U) (unit_col U) hj hlog
  have h₁ := spectral_trace hG 1
  have h₂ := htr 1
  rw [spectral_trace hG, htr]
  simpa [show (Mᴴ*M).trace.re = ∑ i, hG.eigenvalues i by simpa using h₁,
    show (M^2).trace.re = ∑ i, x i by simpa using h₂] using a

end FelixGolden
end

section
open scoped Matrix ComplexOrder
open Matrix Unitary
open OMA.S_mo_459296
namespace FelixGolden


private theorem sq_trace {n : ℕ} (D : Mat n) :
    (∑ i, ∑ j, Complex.normSq (D i j)) = (D * star D).trace.re := by
  simp [trace, Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, Complex.mul_conj,
    Complex.re_sum]

private theorem conjugate_commSq {n : ℕ} (U : unitary (Mat n)) (A B : Mat n) :
    commutatorSq (conjStarAlgAut ℂ _ U A) (conjStarAlgAut ℂ _ U B) = commutatorSq A B := by
  let F := conjStarAlgAut ℂ _ U
  change commutatorSq (F A) (F B) = commutatorSq A B
  simp only [commutatorSq, sq_trace, ← map_mul, ← map_sub, ← map_star]
  change (conjStarAlgAut ℂ _ U ((A * B - B * A) * star (A * B - B * A))).trace.re = _
  rw [conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self, one_mul]

private theorem exp_conjugate {n : ℕ} (U : unitary (Mat n)) (D : Mat n) :
    conjStarAlgAut ℂ _ U (NormedSpace.exp D) = NormedSpace.exp (conjStarAlgAut ℂ _ U D) := by
  simp only [conjStarAlgAut_apply]
  have hi : (U : Mat n)⁻¹ = (star U : Mat n) := Matrix.inv_eq_right_inv (coe_mul_star_self U)
  rw [← hi, Matrix.exp_conj _ _ Unitary.isUnit_coe]

private theorem diff_exp {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x-y)^2 ≤ (Real.exp x - Real.exp y)^2 := by
  have inc : ∀ u v : ℝ, 0 ≤ v → v ≤ u → u-v ≤ Real.exp u - Real.exp v := by
    intro u v hv huv
    have h₁ := Real.add_one_le_exp (u-v)
    have h₂ := Real.one_le_exp hv
    have h₃ : Real.exp u = Real.exp (u-v) * Real.exp v := by
      rw [← Real.exp_add]; ring_nf
    nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr huv),
      mul_le_mul_of_nonneg_right h₁ (Real.exp_pos v).le]
  rcases le_total y x with h|h
  · exact pow_le_pow_left₀ (sub_nonneg.mpr h) (inc x y hy h) 2
  · simpa only [← neg_sub x y, ← neg_sub (Real.exp x) (Real.exp y), neg_sq] using
      pow_le_pow_left₀ (sub_nonneg.mpr h) (inc y x hx h) 2

private theorem diag_comm {n : ℕ} (d : Fin n → ℝ) (B : Mat n) :
    commutatorSq (diagonal (fun i => (d i : ℂ))) B =
      ∑ i, ∑ j, (d i-d j)^2 * Complex.normSq (B i j) := by
  unfold commutatorSq
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  simp only [Matrix.sub_apply, diagonal_mul, mul_diagonal]
  rw [mul_comm (B i j), ← sub_mul, ← Complex.ofReal_sub, Complex.normSq_mul, Complex.normSq_ofReal,
    pow_two]

private theorem diag_exp {n : ℕ} (d : Fin n → ℝ) (t : ℝ) :
    NormedSpace.exp (t • diagonal (fun i => (d i : ℂ))) =
      diagonal (fun i => (Real.exp (t*d i) : ℂ)) := by
  rw [← diagonal_smul, exp_diagonal, Pi.exp_def]
  congr 1
  funext i
  change NormedSpace.exp (t • (d i : ℂ)) = _
  rw [← Complex.exp_eq_exp_ℂ, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_exp]

theorem exp_commSq_left {n : ℕ} {A : Mat n} (hA : A.PosSemidef) (B : Mat n)
    {t : ℝ} (ht : 0 ≤ t) :
    t^2 * commutatorSq A B ≤ commutatorSq (NormedSpace.exp (t • A)) B := by
  let U := star hA.isHermitian.eigenvectorUnitary
  let F := conjStarAlgAut ℂ _ U
  have hd : F A = diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) :=
    hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hs : F (t • A) = t • F A := by
    change (U : Mat n) * (t • A) * (star U : Mat n) = t • ((U : Mat n) * A * (star U : Mat n))
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [← conjugate_commSq U A B, ← conjugate_commSq U (NormedSpace.exp (t • A)) B]
  change t^2 * commutatorSq (F A) (F B) ≤ commutatorSq (F (NormedSpace.exp (t • A))) (F B)
  rw [exp_conjugate, hs, hd, diag_exp, diag_comm, diag_comm, Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro j _
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
  rw [← mul_pow, mul_sub]
  exact diff_exp (mul_nonneg ht (hA.eigenvalues_nonneg i)) (mul_nonneg ht (hA.eigenvalues_nonneg j))

private theorem swap_commSq {n : ℕ} (A B : Mat n) : commutatorSq A B = commutatorSq B A := by
  unfold commutatorSq
  rw [← neg_sub (B*A) (A*B)]
  simp only [Matrix.neg_apply, Complex.normSq_neg]

theorem exp_commSq {n : ℕ} {A B : Mat n} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) : t^4 * commutatorSq A B ≤
      commutatorSq (NormedSpace.exp (t • A)) (NormedSpace.exp (t • B)) := by
  have h₁ := exp_commSq_left hA B ht
  have h₂ := exp_commSq_left hB (NormedSpace.exp (t • A)) ht
  rw [swap_commSq B, swap_commSq (NormedSpace.exp (t • B))] at h₂
  calc
    _ = t^2 * (t^2 * commutatorSq A B) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h₁ (sq_nonneg t)).trans h₂

end FelixGolden
end

section
open scoped Matrix ComplexOrder
open Matrix Unitary NormedSpace
namespace FelixGolden

theorem pos_unit_conj {n : ℕ} (U : unitary (Mat n)) {G : Mat n} (h : G.PosSemidef) :
    (conjStarAlgAut ℂ _ U G).PosSemidef := by
  exact h.mul_mul_conjTranspose_same (U : Mat n)

theorem eigen_ge_one {n : ℕ} {G : Mat n} (hG : G.IsHermitian) (h : (G-1).PosSemidef)
    (i : Fin n) : 1 ≤ hG.eigenvalues i := by
  have h' := pos_unit_conj (star hG.eigenvectorUnitary) h
  rw [map_sub, map_one, hG.conjStarAlgAut_star_eigenvectorUnitary] at h'
  have hs := h'.diag_nonneg (i:=i)
  have hle : (1:ℂ) ≤ (hG.eigenvalues i : ℂ) := by simpa using hs
  exact (Complex.real_le_real).mp hle

theorem exp_psd_sub_one {n : ℕ} {A : Mat n} (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    (exp (t • A) - 1).PosSemidef := by
  let U := hA.isHermitian.eigenvectorUnitary
  let D := diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ))
  have hD : A = (U : Mat n) * D * (star U : Mat n) := hA.isHermitian.spectral_theorem
  have hi : (U : Mat n)⁻¹ = (star U : Mat n) := Matrix.inv_eq_right_inv (coe_mul_star_self U)
  have hS : t • A = (U : Mat n) * (t • D) * (star U : Mat n) := by
    rw [hD, Matrix.mul_smul, Matrix.smul_mul]
  have he : exp (t • A) = conjStarAlgAut ℂ _ U (diagonal
      (fun i => (Real.exp (t*hA.isHermitian.eigenvalues i) : ℂ))) := by
    conv_lhs => rw [hS, ← hi, Matrix.exp_conj _ _ Unitary.isUnit_coe, hi]
    rw [conjStarAlgAut_apply]
    congr 2
    rw [← diagonal_smul, exp_diagonal, Pi.exp_def]
    congr 1
    funext i
    change NormedSpace.exp (t • (hA.isHermitian.eigenvalues i : ℂ)) = _
    rw [← Complex.exp_eq_exp_ℂ, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_exp]
  rw [he, ← map_one (conjStarAlgAut ℂ _ U), ← map_sub]
  apply pos_unit_conj
  rw [← Matrix.diagonal_one, diagonal_sub, posSemidef_diagonal_iff]
  intro i
  apply sub_nonneg.mpr
  exact Complex.real_le_real.mpr (Real.one_le_exp (mul_nonneg ht (hA.eigenvalues_nonneg i)))

theorem exp_herm {n : ℕ} {A : Mat n} (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    (exp (t • A)).IsHermitian := by
  simpa using ((exp_psd_sub_one hA ht).add (PosSemidef.one : (1 : Mat n).PosSemidef)).isHermitian

theorem exp_double {n : ℕ} (A : Mat n) (t : ℝ) :
    exp (t • A) * exp (t • A) = exp ((2*t) • A) := by
  rw [← Matrix.exp_add_of_commute _ _ (.refl _), ← add_smul, two_mul]

theorem exp_gram {n : ℕ} {A : Mat n} (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    ((exp (t • A))ᴴ * exp (t • A) - 1).PosSemidef := by
  rw [(exp_herm hA ht).eq, exp_double]
  exact exp_psd_sub_one hA (by positivity)

theorem gram_product {n : ℕ} (X Y : Mat n) (hx : (Xᴴ*X-1).PosSemidef)
    (hy : (Yᴴ*Y-1).PosSemidef) : ((X*Y)ᴴ*(X*Y)-1).PosSemidef := by
  have h := (hx.conjTranspose_mul_mul_same Y).add hy
  convert h using 1
  rw [conjTranspose_mul]
  noncomm_ring

theorem sandwich_positive {n : ℕ} (X Z : Mat n) (hx : (X-1).PosSemidef)
    (hz : Z.IsHermitian) (hg : (Zᴴ*Z-1).PosSemidef) : (Z*X*Z-1).PosSemidef := by
  have h := (hx.conjTranspose_mul_mul_same Z).add hg
  rw [hz.eq] at h
  convert h using 1
  noncomm_ring

end FelixGolden
end

section
open scoped Matrix ComplexOrder
open Matrix Unitary NormedSpace
namespace FelixGolden

theorem exp_product_eigenbasis {n : ℕ} {A B : Mat n} (ha : A.PosSemidef) (hb : B.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ (S : Mat n) (l : Fin n → ℝ), IsUnit S ∧ (∀ i, 1 ≤ l i) ∧
      exp (t • A) * exp (t • B) = S * diagonal (fun i => (l i : ℂ)) * S⁻¹ := by
  let X := exp (t • A)
  let Z := exp ((t/2) • B)
  have ht' : 0 ≤ t/2 := by positivity
  have hz : IsUnit Z := Matrix.isUnit_exp _
  have hi := Matrix.nonsing_inv_mul Z ((Matrix.isUnit_iff_isUnit_det Z).mp hz)
  have hj := Matrix.mul_nonsing_inv Z ((Matrix.isUnit_iff_isUnit_det Z).mp hz)
  have hz2 : Z*Z = exp (t • B) := by simpa only [Z, show 2*(t/2)=t by ring] using exp_double B (t/2)
  let H := Z*X*Z
  have hh : (H-1).PosSemidef := sandwich_positive X Z (exp_psd_sub_one ha ht) (exp_herm hb ht') (exp_gram hb ht')
  have hH : H.IsHermitian := by simpa using (hh.add (PosSemidef.one : (1 : Mat n).PosSemidef)).isHermitian
  let U := hH.eigenvectorUnitary
  let D := diagonal fun i => (hH.eigenvalues i : ℂ)
  have he : H = (U : Mat n) * D * (star U : Mat n) := hH.spectral_theorem
  let S : Mat n := Z⁻¹ * U
  have hsinv : S⁻¹ = (star U : Mat n) * Z := by
    apply Matrix.inv_eq_right_inv
    change Z⁻¹ * (U : Mat n) * ((star U : Mat n) * Z) = 1
    have hu : (U : Mat n) * star (U : Mat n) = 1 := coe_mul_star_self U
    rw [← Matrix.mul_assoc, Matrix.mul_assoc Z⁻¹, hu, mul_one, hi]
  have hsi : IsUnit S := (Matrix.isUnit_nonsing_inv_iff.mpr hz).mul Unitary.isUnit_coe
  refine ⟨S, hH.eigenvalues, hsi, eigen_ge_one hH hh, ?_⟩
  change X * exp (t • B) = S * D * S⁻¹
  rw [← hz2, hsinv]
  change X*(Z*Z) = Z⁻¹*(U : Mat n)*D*((star U : Mat n)*Z)
  calc
    _ = Z⁻¹*H*Z := by dsimp [H]; simp [← Matrix.mul_assoc, hi]
    _ = _ := by rw [he]; simp [Matrix.mul_assoc]

theorem conj_trace {n : ℕ} (U : unitary (Mat n)) (G : Mat n) :
    (conjStarAlgAut ℂ _ U G).trace = G.trace := by
  rw [conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self, one_mul]

theorem exp_product_power_gap {n : ℕ} {A B : Mat n} (ha : A.PosSemidef) (hb : B.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) (d : ℕ) (hd : 1 ≤ d) :
    let M := exp (t • A) * exp (t • B)
    (d:ℝ)^2 * ((Mᴴ*M).trace.re - (M^2).trace.re) ≤
      ((Mᴴ*M)^d).trace.re - (M^(2*d)).trace.re := by
  let M := exp (t • A) * exp (t • B)
  obtain ⟨S,l,hS,hl,he⟩ := exp_product_eigenbasis ha hb ht
  obtain ⟨U,hN,hdiag⟩ := schur_of_diagonalization M S (fun i => (l i : ℂ)) hS he
  let F := conjStarAlgAut ℂ _ (star U)
  have hmap : (F M)ᴴ * F M = F (Mᴴ*M) := by change star (F M)*F M = F (star M*M); rw [map_mul F (star M) M, map_star F M]
  have hfmap : ((F M)ᴴ*F M-1).PosSemidef := by
    rw [hmap, ← map_one F, ← map_sub]
    exact pos_unit_conj _ (gram_product _ _ (exp_gram ha ht) (exp_gram hb ht))
  have hgram := (posSemidef_conjTranspose_mul_self (F M)).isHermitian
  have h := triangular_trace_gap (F M) l hN hdiag hl hgram (eigen_ge_one hgram hfmap) d hd
  rw [hmap, ← map_pow, ← map_pow, ← map_pow] at h
  simpa only [F, conj_trace] using h

end FelixGolden
end

section
open Filter Matrix NormedSpace
open scoped Topology Matrix ComplexOrder
open OMA.S_mo_459296

namespace FelixGolden

private abbrev LimitMat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

noncomputable def trace_at {n : ℕ} (A B : LimitMat n) (d : ℕ) : ℝ :=
  ((exp ((1/(d:ℝ)) • A) * exp ((1/(d:ℝ)) • B))^d).trace.re

theorem bound_of_dyadic {n : ℕ} (A B : LimitMat n) (q : ℝ)
    (step : ∀ d : ℕ, 0<d → q/(32*(d:ℝ)^2) ≤ trace_at A B d - trace_at A B (2*d)) :
    q/24 ≤ ((exp A * exp B).trace - (exp (A+B)).trace).re := by
  have partialBound (j : ℕ) :
      (1-(1/4:ℝ)^j)*q/24 ≤ trace_at A B 1 - trace_at A B (2^j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hs := step (2^j) (by positivity)
      rw [Nat.cast_pow,Nat.cast_ofNat] at hs
      have den : ((2:ℝ)^j)^2 = 4^j := by
        rw [← pow_mul,Nat.mul_comm,pow_mul]
        norm_num
      have eq : q/(32*((2:ℝ)^j)^2) = (1/4:ℝ)^j*q/32 := by
        rw [den,_root_.one_div_pow]
        ring
      rw [eq,Nat.mul_comm 2, ← pow_succ] at hs
      rw [pow_succ (1/4 : ℝ)]
      linarith
  have ht : Tendsto (fun j : ℕ => trace_at A B (2^j)) atTop (𝓝 (exp (A+B)).trace.re) := by
    have hs := matrix_lie_trotter n A B
    have ct : Continuous (fun X : LimitMat n => X.trace.re) := by
      unfold Matrix.trace
      fun_prop
    simpa [Function.comp_def,trace_at] using ct.continuousAt.tendsto.comp hs
  have hg := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/4:ℝ)) (by norm_num)
  have hL : Tendsto (fun j : ℕ => (1-(1/4:ℝ)^j)*q/24) atTop (𝓝 (q/24)) := by
    simpa using (((tendsto_const_nhds (x:=(1:ℝ))).sub hg).mul_const q).div_const 24
  have h := le_of_tendsto_of_tendsto' hL (tendsto_const_nhds.sub ht) partialBound
  simpa [trace_at] using h

private theorem exp_scalar_shift {n : ℕ} (A : LimitMat n) (a : ℝ) :
    exp (A + (a:ℂ) • 1) = (Real.exp a : ℂ) • exp A := by
  have hc : Commute A ((a:ℂ) • (1 : LimitMat n)) := (Commute.one_right A).smul_right _
  rw [Matrix.exp_add_of_commute _ _ hc]
  have he : exp ((a:ℂ) • (1 : LimitMat n)) = (Real.exp a:ℂ) • 1 := by
    rw [smul_one_eq_diagonal,smul_one_eq_diagonal,exp_diagonal, Pi.exp_def]
    congr 1
    funext i
    rw [← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  rw [he,Matrix.mul_smul,mul_one]

theorem shifted_of_psd (psd : ∀ (n : ℕ) (A B : LimitMat n), A.PosSemidef → B.PosSemidef →
    commutatorSq A B/24 ≤ ((exp A*exp B).trace - (exp (A+B)).trace).re) :
    type_of% @OMA.S_mo_459296.main := by
  intro n A B a b _ _ hA hB
  let X := A - (a:ℂ) • 1
  let Y := B - (b:ℂ) • 1
  have h1 : X+(a:ℂ) • 1=A := sub_add_cancel _ _
  have h2 : Y+(b:ℂ) • 1=B := sub_add_cancel _ _
  have h3 : (X+Y)+((a+b:ℝ):ℂ) • 1 = A+B := by
    rw [Complex.ofReal_add,add_smul,add_add_add_comm,h1,h2]
  have hh := psd n X Y hA hB
  have hc : commutatorSq X Y = commutatorSq A B := by
    have eq : X*Y-Y*X = A*B-B*A := by
      dsimp [X,Y]
      simp only [sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,smul_smul]
      rw [mul_comm a b]
      abel
    simp only [commutatorSq,eq]
  have hx := exp_scalar_shift X a
  have hy := exp_scalar_shift Y b
  have hxy := exp_scalar_shift (X+Y) (a+b)
  rw [h1] at hx
  rw [h2] at hy
  rw [h3] at hxy
  rw [hx,hy,hxy,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    ← Complex.ofReal_mul,← Real.exp_add, trace_smul,trace_smul,← smul_sub]
  rw [hc] at hh
  have hh' := mul_le_mul_of_nonneg_left hh (Real.exp_pos (a+b)).le
  simpa only [smul_eq_mul,Complex.re_ofReal_mul,mul_div_assoc] using hh'

end FelixGolden
end

section
open scoped Matrix ComplexOrder
open Matrix NormedSpace OMA.S_mo_459296
namespace FelixGolden

theorem cyclic_powers {n : ℕ} (A B : Mat n) (d : ℕ) :
    ((A*B)^d).trace = ((B*A)^d).trace := by
  cases d with
  | zero => simp
  | succ k =>
    rw [pow_succ, ← Matrix.mul_assoc, mul_pow_mul, trace_mul_comm, ← Matrix.mul_assoc, ← pow_succ']

theorem gram_trace_diff {n : ℕ} (M : Mat n) :
    (∑ i, ∑ j, Complex.normSq ((M-Mᴴ) i j)) = 2*((Mᴴ*M).trace.re - (M^2).trace.re) := by
  have hsq (D : Mat n) : (∑ i, ∑ j, Complex.normSq (D i j)) = (D*Dᴴ).trace.re := by
    simp [Matrix.trace, Matrix.mul_apply, conjTranspose_apply, Complex.mul_conj, Complex.re_sum]
  rw [hsq, conjTranspose_sub, conjTranspose_conjTranspose, sub_mul, mul_sub, mul_sub,
    trace_sub, trace_sub, trace_sub, pow_two]
  rw [trace_mul_comm M Mᴴ, ← conjTranspose_mul M M, trace_conjTranspose]
  simp only [Complex.sub_re, Complex.star_def, Complex.conj_re]
  ring

theorem quantitative_step {n : ℕ} {A B : Mat n} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (d : ℕ) (hd : 0 < d) :
    commutatorSq A B/(32*(d:ℝ)^2) ≤ trace_at A B d - trace_at A B (2*d) := by
  let t : ℝ := 1/(2*(d:ℝ))
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hn : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  let X := exp (t • A)
  let Y := exp (t • B)
  let M := X*Y
  have hx : X.IsHermitian := exp_herm ha ht
  have hy : Y.IsHermitian := exp_herm hb ht
  have hstar : Mᴴ = Y*X := by dsimp [M]; rw [conjTranspose_mul, hx.eq, hy.eq]
  have he : 1/(d:ℝ) = 2*t := by dsimp [t]; ring
  have htrace : trace_at A B d = ((Mᴴ*M)^d).trace.re := by
    unfold trace_at
    rw [he, ← exp_double, ← exp_double]
    change (((X*X)*(Y*Y))^d).trace.re = ((Mᴴ*M)^d).trace.re
    rw [hstar]
    change (((X*X)*(Y*Y))^d).trace.re = ((Y*X*(X*Y))^d).trace.re
    have hcy := cyclic_powers ((X*X)*Y) Y d
    simpa only [Matrix.mul_assoc] using congrArg Complex.re hcy
  have htrace2 : trace_at A B (2*d) = (M^(2*d)).trace.re := by
    simp only [trace_at, Nat.cast_mul, Nat.cast_ofNat]; rfl
  have hg : t^4*commutatorSq A B ≤ 2*((Mᴴ*M).trace.re - (M^2).trace.re) := by
    have hc := exp_commSq ha hb ht
    change t^4 * commutatorSq A B ≤ commutatorSq X Y at hc
    rw [← gram_trace_diff]
    simpa only [commutatorSq, hstar, M] using hc
  have hg' := mul_le_mul_of_nonneg_left hg (sq_nonneg (d:ℝ))
  have hq := exp_product_power_gap ha hb ht d hd
  change (d:ℝ)^2*((Mᴴ*M).trace.re - (M^2).trace.re) ≤
    ((Mᴴ*M)^d).trace.re-(M^(2*d)).trace.re at hq
  have heq : (d:ℝ)^2*t^4 = 1/(16*(d:ℝ)^2) := by dsimp [t]; field_simp; ring
  rw [← mul_assoc, heq] at hg'
  rw [htrace,htrace2]
  calc
    _ = (1/(16*(d:ℝ)^2)*commutatorSq A B)/2 := by ring
    _ ≤ _ := by linarith

end FelixGolden

theorem OMA.solution : type_of% @OMA.S_mo_459296.main :=
  FelixGolden.shifted_of_psd fun _ A B hA hB =>
    FelixGolden.bound_of_dyadic A B _ (FelixGolden.quantitative_step hA hB)
end
