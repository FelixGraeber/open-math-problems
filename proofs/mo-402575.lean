import OMAStatements.S_mo_402575

/-! The fixed-size sharp bound and divergence across sizes. The Schur-square bound follows the published tracial argument of Vybíral and Khare. -/

section
namespace FelixCov
open Matrix
noncomputable section
variable {n : ℕ}

def kernel (σ : ℝ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => Real.exp (-((x i - x j)^2) / (2 * σ^2))

def total (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, A i j

end
end FelixCov
end

section
namespace FelixCov
open Matrix Finset
open scoped MatrixOrder
variable {n : ℕ}
private theorem swapBlocks {f : Fin n → Fin n → Fin n → Fin n → ℝ} :
    (∑ a, ∑ b, ∑ i, ∑ j, f a b i j) = ∑ i, ∑ j, ∑ a, ∑ b, f a b i j := by
  let F := fun (s t : Fin n × Fin n) => f s.1 s.2 t.1 t.2
  simpa only [F, Fintype.sum_prod_type] using
    (Finset.sum_comm (s := (Finset.univ : Finset (Fin n × Fin n)))
      (t := (Finset.univ : Finset (Fin n × Fin n))) (f := F))

theorem squareGram (A : Matrix (Fin n) (Fin n) ℝ) (ha : A.PosSemidef)
    (hd : ∀ i, A i i = 1) (c : Fin n → ℝ) :
    (∑ i, c i)^2 ≤ (n : ℝ) * ∑ i, ∑ j, c i * c j * (A i j)^2 := by
  classical
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  have hentry (i j) : A i j = ∑ a, B a i * B a j := by
    rw [hB, Matrix.mul_apply]
    simp only [Matrix.star_apply, star_trivial]
  let T (a b : Fin n) := ∑ i, c i * B a i * B b i
  have htr : (∑ a, T a a) = ∑ i, c i := by
    dsimp only [T]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum, ← hentry, hd, mul_one]
  have hsq : (∑ a, ∑ b, (T a b)^2) = ∑ i, ∑ j, c i * c j * (A i j)^2 := by
    unfold T
    simp_rw [sq, Finset.sum_mul_sum, hentry, Finset.mul_sum]
    rw [swapBlocks]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro a _
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    ring
  have hoff : (∑ a, (T a a)^2) ≤ ∑ a, ∑ b, (T a b)^2 :=
    Finset.sum_le_sum fun a _ => Finset.single_le_sum (f := fun b => (T a b)^2)
      (fun b _ => sq_nonneg _) (Finset.mem_univ a)
  calc
    _ = (∑ a, T a a)^2 := by rw [htr]
    _ ≤ (n : ℝ) * ∑ a, (T a a)^2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun a => T a a)
    _ ≤ _ := mul_le_mul_of_nonneg_left (hoff.trans_eq hsq) (Nat.cast_nonneg _)

end FelixCov
end

section
namespace FelixCov
open Matrix Finset
variable {n : ℕ}

theorem inverseTotal (K A : Matrix (Fin n) (Fin n) ℝ) (ha : A.PosSemidef)
    (hd : ∀ i, A i i = 1) (hK : ∀ i j, K i j = (A i j)^2)
    (hinv : K.det ≠ 0) : total K⁻¹ ≤ (n : ℝ) := by
  classical
  let c := K⁻¹ *ᵥ (1 : Fin n → ℝ)
  have hsolve : K *ᵥ c = 1 := by
    dsimp only [c]
    rw [mulVec_mulVec, mul_nonsing_inv K (isUnit_iff_ne_zero.mpr hinv), one_mulVec]
  have htotal : (∑ i, c i) = total K⁻¹ := by
    simp [c, total, mulVec, dotProduct]
  have form : (∑ i, ∑ j, c i * c j * (A i j)^2) = ∑ i, c i := by
    apply sum_congr rfl; intro i _
    have h := congrFun hsolve i
    change (∑ j, K i j * c j) = 1 at h
    calc
      _ = ∑ j, c i * (K i j * c j) := by
        apply sum_congr rfl; intro j _
        rw [hK]; ring
      _ = _ := by rw [← mul_sum, h, mul_one]
  have hs := squareGram A ha hd c
  rw [form, htotal] at hs
  by_contra! h
  have hp : 0 < total K⁻¹ := lt_of_le_of_lt (Nat.cast_nonneg _) h
  nlinarith [mul_pos hp (sub_pos.mpr h)]

end FelixCov
end

section
open scoped BigOperators
namespace FelixCov

/-- Adapted from our finite exponential kernel in MO-392036, PR #119874.
Each Taylor coefficient of the quadratic form is a nonnegative multiple of a square. -/
private theorem gaussian_exp_kernel {ι : Type*} [Fintype ι] (a : ℝ) (ha : 0 ≤ a) (x A : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, A i * A j * Real.exp (a * x i * x j) := by
  have h (i j : ι) : HasSum (fun k : ℕ => (A i*A j) * ((a*x i*x j)^k / k.factorial))
      (A i*A j * Real.exp (a*x i*x j)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (a*x i*x j)).mul_left (A i*A j)
  have H := hasSum_sum (s := Finset.univ) fun (i : ι) _ =>
    hasSum_sum (s := Finset.univ) fun (j : ι) _ => h i j
  rw [← H.tsum_eq]
  apply tsum_nonneg
  intro k
  have he : (∑ i, ∑ j, (A i * A j) * ((a*x i*x j)^k / (k.factorial:ℝ))) =
      (a^k / (k.factorial:ℝ)) * (∑ i, A i * x i^k)^2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [mul_pow]
    ring
  rw [he]
  positivity

open Matrix

noncomputable def half {n : ℕ} (σ : ℝ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => Real.exp (-((x i - x j)^2)/(4*σ^2))

theorem half_psd {n : ℕ} (σ : ℝ) (x : Fin n → ℝ) (hσ : 0 < σ) : (half σ x).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, half]
    ring_nf
  · intro b
    let w (i : Fin n) := Real.exp (-(x i)^2 / (4 * σ^2))
    let a := 2 / (4 * σ^2)
    have hentry (i j : Fin n) : half σ x i j = w i * w j * Real.exp (a*x i*x j) := by
      dsimp [half, w, a]
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hn := gaussian_exp_kernel a (by dsimp [a]; positivity) x (fun i => b i * w i)
    apply le_of_le_of_eq hn
    symm
    simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hentry]
    ring

end FelixCov
end

section
namespace FelixCov

open Filter Matrix
open scoped Topology

/-- Equally spaced sites, whose separation tends to infinity. -/
def spaced (n : ℕ) (t : ℝ) (i : Fin n) : ℝ := t * (i.val : ℝ)

theorem kernel_spaced_tendsto (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun t => kernel σ (spaced n t)) atTop
      (𝓝 (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  by_cases h : i = j
  · subst j
    simp [kernel]
  · have hne : (i.val : ℝ) ≠ (j.val : ℝ) := by
      exact_mod_cast fun he : i.val = j.val => h (Fin.ext he)
    have hc : -(((i.val : ℝ) - (j.val : ℝ))^2 / (2*σ^2)) < 0 :=
      neg_lt_zero.mpr (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by positivity))
    have hlim := Real.tendsto_exp_atBot.comp ((tendsto_pow_atTop (α := ℝ) (n := 2)
      (by decide)).atTop_mul_const_of_neg hc)
    simpa only [Matrix.one_apply_ne h] using
      (show Tendsto (fun t => kernel σ (spaced n t) i j) atTop (𝓝 0) from by
        convert hlim using 1
        funext t
        simp only [kernel, spaced, Function.comp_apply]
        congr 1
        ring)

theorem sharp (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    (∀ᶠ t : ℝ in atTop, (kernel σ (spaced n t)).det ≠ 0) ∧
      Tendsto (fun t => total ((kernel σ (spaced n t))⁻¹)) atTop (𝓝 (n : ℝ)) := by
  let I := (1 : Matrix (Fin n) (Fin n) ℝ)
  have hk := kernel_spaced_tendsto n hσ
  have hdet : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ => M.det) :=
    continuous_id.matrix_det
  have hi : ContinuousAt Inv.inv I := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (by simp [I])
  have ht : Continuous (total (n := n)) := by
    unfold total
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_id.matrix_elem i j
  refine ⟨(hdet.continuousAt.tendsto.comp hk).eventually_ne (by simp), ?_⟩
  have ht1 : total I⁻¹ = (n : ℝ) := by simp [I, total, Matrix.one_apply]
  rw [← ht1]
  exact ht.continuousAt.tendsto.comp (hi.tendsto.comp hk)

end FelixCov
end

section
namespace FelixCov
open Matrix Finset Filter
open scoped Topology
noncomputable section
variable {n d : ℕ}

theorem upper (σ : ℝ) (x : Fin n → ℝ) (hσ : 0 < σ)
    (hinv : (kernel σ x).det ≠ 0) : total (kernel σ x)⁻¹ ≤ (n : ℝ) := by
  apply inverseTotal _ (half σ x) (half_psd σ x hσ) _ _ hinv
  · intro i; simp [half]
  · intro i j
    simp only [half, kernel, sq (Real.exp _), ← Real.exp_add]
    congr 1
    ring

def multiKernel (σ : ℝ) (x : Fin n → Fin d → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => Real.exp (-(∑ k, (x i k - x j k)^2) / (2 * σ^2))

private theorem product_psd (s : Finset (Fin d)) (σ : ℝ) (x : Fin n → Fin d → ℝ)
    (hσ : 0 < σ) : Matrix.PosSemidef (Matrix.of fun i j =>
      ∏ k ∈ s, half σ (fun a => x a k) i j) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa [Matrix.vecMulVec, Matrix.of_apply] using
      (Matrix.posSemidef_vecMulVec_self_star (fun _ : Fin n => (1 : ℝ)))
  | @insert k s hk ih =>
    have hp := (half_psd σ (fun a => x a k) hσ).hadamard ih
    have he : (Matrix.of fun i j => ∏ l ∈ insert k s, half σ (fun a => x a l) i j) =
        (half σ (fun a => x a k)).hadamard (Matrix.of fun i j => ∏ l ∈ s, half σ (fun a => x a l) i j) := by
      ext i j
      simp [Finset.prod_insert hk, Matrix.hadamard_apply]
    rw [he]; exact hp

theorem upper_euclidean (σ : ℝ) (x : Fin n → Fin d → ℝ) (hσ : 0 < σ)
    (hinv : (multiKernel σ x).det ≠ 0) : total (multiKernel σ x)⁻¹ ≤ (n : ℝ) := by
  apply inverseTotal _ _ (product_psd univ σ x hσ) _ _ hinv
  · intro i; simp [half]
  · intro i j
    simp only [multiKernel, Matrix.of_apply, half, ← Real.exp_sum, sq (Real.exp _), ← Real.exp_add]
    congr 1
    simp only [← Finset.sum_div, ← Finset.sum_neg_distrib]; ring

end
end FelixCov
end

section
namespace FelixCov
open Filter Set
open scoped Topology
noncomputable section

def values (n : ℕ) (σ : ℝ) : Set ℝ :=
  {s | ∃ x : Fin n → ℝ, (kernel σ x).det ≠ 0 ∧ total (kernel σ x)⁻¹ = s}

theorem sharp_lub (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    IsLUB (values n σ) (n : ℝ) := by
  refine ⟨?_, ?_⟩
  · rintro s ⟨x,hx,rfl⟩
    exact upper σ x hσ hx
  · intro b hb
    obtain ⟨hi, ht⟩ := sharp n hσ
    apply le_of_tendsto ht
    filter_upwards [hi] with t h
    exact hb ⟨spaced n t,h,rfl⟩

theorem unbounded_all_sizes {σ : ℝ} (hσ : 0 < σ) (b : ℝ) :
    ∃ (n : ℕ) (x : Fin n → ℝ), (kernel σ x).det ≠ 0 ∧ b < total (kernel σ x)⁻¹ := by
  obtain ⟨n,hn⟩ := exists_nat_gt b
  by_contra! hc
  have hb : b ∈ upperBounds (values n σ) := by
    rintro s ⟨x,hx,rfl⟩; exact hc n x hx
  exact hn.not_ge ((sharp_lub n hσ).2 hb)

end
end FelixCov
end

theorem OMA.solution : type_of% @OMA.S_mo_402575.main := by
  intro σ hσ
  exact ⟨fun n => FelixCov.sharp_lub n hσ, FelixCov.unbounded_all_sizes hσ,
    fun _ _ x h => FelixCov.upper_euclidean σ x hσ h⟩
