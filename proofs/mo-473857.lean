import OMAStatements.S_mo_473857

/-!
# A uniform gap for a truncated Gaussian second moment

Jesse van Rhijn posed the question at https://mathoverflow.net/questions/473857.
The imported statement was submitted by Sudharsan Rajendiran (@SudharsanAnimations)
in https://github.com/lefttosolve2/open-math-agents/pull/122558.
Felix Graeber (@FelixGraeber) contributed this proof with Codex assistance.

The proof uses dilation on the positive orthant and simultaneous positive translations
of pairs of coordinates. It gives the uniform factor 1 - 1/131072 for all n ≥ 2.
-/

section
open MeasureTheory Set Filter Topology
open OMA.S_mo_473857
namespace FelixGaussian
noncomputable section

private theorem orth_meas (n : ℕ) : MeasurableSet (orthant n) := by
  have h : orthant n = ⋂ i : Fin n, {x : Fin n → ℝ | 0 ≤ x i} := by ext x; simp [orthant]
  rw [h]
  exact (isClosed_iInter (fun i : Fin n => isClosed_le continuous_const (continuous_apply i : Continuous (fun x : Fin n → ℝ => x i)))).measurableSet

private theorem quad_smul (n : ℕ) (a : ℝ) (x : Fin n → ℝ) :
    quad n (a • x) = a^2 * quad n x := by
  simp only [quad, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem orth_smul (n : ℕ) {a : ℝ} (ha : 0 < a) (x : Fin n → ℝ) :
    a • x ∈ orthant n ↔ x ∈ orthant n := by
  simp [orthant, Pi.smul_apply, ha, smul_eq_mul]

private theorem scaleZ (n : ℕ) {a : ℝ} (ha : 0 < a) :
    (∫ x in orthant n, dens n (a • x)) = (a^n)⁻¹ * ∫ x in orthant n, dens n x := by
  let f := (orthant n).indicator (dens n)
  have hs := Measure.integral_comp_smul_of_nonneg (volume : Measure (Fin n → ℝ)) f a (hR := ha.le)
  have eq (x : Fin n → ℝ) : f (a • x) = (orthant n).indicator (fun y => dens n (a • y)) x := by
    by_cases h : x ∈ orthant n
    · simp [f,h,(orth_smul n ha x).2 h]
    · simp [f,h,mt (orth_smul n ha x).1 h]
  simpa only [eq, f, integral_indicator (orth_meas n), Module.finrank_fin_fun, smul_eq_mul] using hs

private theorem scalar_bound (q a : ℝ) :
    Real.exp (-q/2) + ((1-a^2)/2) * (q * Real.exp (-q/2)) ≤
      Real.exp (-(a^2*q)/2) := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((1-a^2)*q/2)) (Real.exp_pos (-q/2)).le
  rw [← Real.exp_add] at h
  calc
    _ = (((1-a^2)*q/2)+1)*Real.exp (-q/2) := by ring
    _ ≤ _ := h.trans_eq (by congr 1; ring)

theorem cone_energy_from_integrable (n : ℕ)
    (hZ : IntegrableOn (dens n) (orthant n))
    (hE : IntegrableOn (fun x => quad n x * dens n x) (orthant n))
    (hscale : ∀ a : ℝ, 0 < a → IntegrableOn (fun x => dens n (a • x)) (orthant n)) :
    (∫ x in orthant n, quad n x * dens n x) ≤ (n:ℝ) * ∫ x in orthant n, dens n x := by
  let Z := ∫ x in orthant n, dens n x
  let E := ∫ x in orthant n, quad n x * dens n x
  have h (a : ℝ) (ha : 0 < a) : Z + (1-a^2)/2 * E ≤ (a^n)⁻¹ * Z := by
    have hp (x : Fin n → ℝ) : dens n x + (1-a^2)/2 * (quad n x * dens n x) ≤ dens n (a • x) := by
      simpa only [dens, quad_smul] using scalar_bound (quad n x) a
    have hh := integral_mono (μ := volume.restrict (orthant n)) (hZ.add (hE.const_mul ((1-a^2)/2))) (hscale a ha) hp
    simpa only [Pi.add_apply, integral_add hZ (hE.const_mul _),integral_const_mul,scaleZ n ha,Z,E] using hh
  let g := fun a : ℝ => (a^n)⁻¹ * Z - Z - ((1-a^2)/2)*E
  have hm : IsLocalMin g 1 := by
    filter_upwards [lt_mem_nhds (zero_lt_one : (0:ℝ)<1)] with a ha
    simpa [g] using (by linarith [h a ha] : (0:ℝ) ≤ (a^n)⁻¹ * Z - Z - ((1-a^2)/2)*E)
  have hd : HasDerivAt g (-(n:ℝ)*Z+E) 1 := by
    unfold g
    convert (((((hasDerivAt_pow n (1:ℝ)).inv (by simp)).mul_const Z).sub_const Z).sub
      ((((hasDerivAt_const (1:ℝ) (1:ℝ)).sub (hasDerivAt_pow 2 (1:ℝ))).div_const 2).mul_const E)) using 1 <;> first | rfl | norm_num
  have he := hm.hasDerivAt_eq_zero hd
  change E ≤ (n:ℝ) * Z
  linarith

private theorem quad_lower (n : ℕ) {x : Fin n → ℝ} (hx : x ∈ orthant n) :
    ∑ i, x i ^ 2 ≤ quad n x := by
  apply Finset.sum_le_sum
  intro i _
  have hd : (i:ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  calc
    x i^2 ≤ Q n i i * x i * x i := by
      simp only [Q, if_true]
      nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)-(i:ℝ)-1 by linarith) (sq_nonneg (x i))]
    _ ≤ _ := by
      apply Finset.single_le_sum (f := fun j : Fin n => Q n i j * x i * x j) _ (Finset.mem_univ i)
      intro j _
      have : 0 ≤ Q n i j := by
        by_cases hij : i = j
        · subst j; simp [Q]
        · simp [Q,hij]; split <;> norm_num
      exact mul_nonneg (mul_nonneg this (hx i)) (hx j)

theorem cone_scale_integrable (n : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x => dens n (a • x)) (orthant n) := by
  let b := a^2/2
  have hb : 0 < b := by dsimp [b]; positivity
  let g := fun x : Fin n → ℝ => ∏ i, Real.exp (-b * (x i)^2)
  have hg : Integrable g :=
    Integrable.fintype_prod (μ := fun _ : Fin n => (volume : Measure ℝ))
      (f := fun _ : Fin n => fun t : ℝ => Real.exp (-b*t^2)) (fun _ => integrable_exp_neg_mul_sq hb)
  have hc : Continuous (fun x : Fin n → ℝ => dens n (a • x)) := by
    simp only [dens, quad_smul]
    unfold quad
    fun_prop
  apply hg.integrableOn.mono' hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (orth_meas n)] with x hx
  simp only [g, dens, quad_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  rw [← Finset.mul_sum]
  have hh := mul_le_mul_of_nonneg_left (quad_lower n hx) hb.le
  dsimp [b] at *
  linarith

theorem cone_dens_integrable (n : ℕ) : IntegrableOn (dens n) (orthant n) := by
  simpa using cone_scale_integrable n (a:=1) zero_lt_one

theorem cone_weight_integrable (n : ℕ) :
    IntegrableOn (fun x => quad n x * dens n x) (orthant n) := by
  have hi := (cone_scale_integrable n (a:=1/2) (by norm_num)).const_mul (8/3 : ℝ)
  have hc : Continuous (fun x => quad n x * dens n x) := by
    unfold dens
    unfold quad
    fun_prop
  apply hi.mono' hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (orth_meas n)] with x hx
  have hq : 0 ≤ quad n x := le_trans (Finset.sum_nonneg (fun i _ => sq_nonneg (x i))) (quad_lower n hx)
  have hp := scalar_bound (quad n x) (1/2)
  simp only [dens, quad_smul, Real.norm_of_nonneg (mul_nonneg hq (Real.exp_pos _).le)]
  linarith [Real.exp_pos (-(quad n x)/2)]

theorem cone_energy (n : ℕ) :
    (∫ x in orthant n, quad n x * dens n x) ≤ (n:ℝ) * ∫ x in orthant n, dens n x :=
  cone_energy_from_integrable n (cone_dens_integrable n) (cone_weight_integrable n) (fun _ h => cone_scale_integrable n h)

end
end FelixGaussian
end

section

namespace FelixTruncated
open OMA.S_mo_473857
open scoped BigOperators
noncomputable section

abbrev V (n : ℕ) := Fin n → ℝ
def weight {n : ℕ} (i : Fin n) : ℝ := (n : ℝ) - i.val
def diagEnergy {n : ℕ} (x : V n) : ℝ := ∑ i, weight i * (x i)^2
def field {n : ℕ} (i : Fin n) (x : V n) : ℝ := ∑ j, Q n i j * x j
def weightedSum {n : ℕ} (x : V n) : ℝ := ∑ i, weight i * x i

theorem weight_pos {n : ℕ} (i : Fin n) : 0 < weight i := by
  change 0 < (n:ℝ) - (i.val:ℝ); exact sub_pos.mpr (by exact_mod_cast i.isLt)

theorem qdiag {n : ℕ} (i : Fin n) : Q n i i = weight i := by simp [Q,weight]

theorem qsymm {n : ℕ} (i j : Fin n) : Q n i j = Q n j i := by
  unfold Q; by_cases h : i=j
  · subst j; rfl
  · simp [h,Ne.symm h, Nat.add_comm i.val j.val]

theorem qpos {n : ℕ} (i j : Fin n) : 0 ≤ Q n i j := by
  by_cases h : i=j
  · subst j; rw [qdiag]; exact (weight_pos i).le
  · simp only [Q,if_neg h]; split <;> norm_num

theorem field_pos {n : ℕ} {x : V n} (hx : x ∈ orthant n) (i : Fin n) :
    0 ≤ field i x := Finset.sum_nonneg fun j _ => mul_nonneg (qpos i j) (hx j)

theorem qfield {n : ℕ} (x : V n) : quad n x = ∑ i, x i*field i x := by
  unfold quad field
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _;ring

theorem qscale {n : ℕ} (x : V n) (a : ℝ) : quad n (a • x) = a^2 * quad n x := by
  unfold quad
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  simp only [Pi.smul_apply,smul_eq_mul];ring

theorem diag_nonneg {n : ℕ} (x : V n) : 0 ≤ diagEnergy x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (weight_pos i).le (sq_nonneg _)

theorem diag_le {n : ℕ} {x : V n} (hx : x ∈ orthant n) : diagEnergy x ≤ quad n x := by
  unfold diagEnergy quad
  apply Finset.sum_le_sum; intro i _
  calc
    weight i * x i ^ 2 = Q n i i * x i * x i := by rw [qdiag]; ring
    _ ≤ _ := Finset.single_le_sum (fun j _ => mul_nonneg (mul_nonneg (qpos i j) (hx i)) (hx j)) (Finset.mem_univ i)

def blockSize (n : ℕ) := (n+1)/3
def leftBlock (n : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => i.val < blockSize n
def rightBlock (n : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => blockSize n ≤ i.val ∧ i.val < 2*blockSize n

theorem block_sizes {n : ℕ} (hn : 2 ≤ n) : 1 ≤ blockSize n ∧ n ≤ 4*blockSize n ∧ 2*blockSize n ≤ n := by
  unfold blockSize;omega

theorem block_card {n : ℕ} (hn : 2 ≤ n) :
    (leftBlock n).card = blockSize n ∧ (rightBlock n).card = blockSize n := by
  have h := block_sizes hn
  let ell : Fin (blockSize n) ↪ Fin n :=
    ⟨fun i => ⟨i.val,by have := i.isLt;omega⟩,fun i j hij => Fin.ext (congrArg (fun z : Fin n => z.val) hij)⟩
  let rr : Fin (blockSize n) ↪ Fin n :=
    ⟨fun i => ⟨i.val+blockSize n,by have := i.isLt;omega⟩,by
      intro i j hij;apply Fin.ext
      have : i.val + blockSize n = j.val+blockSize n := congrArg (fun z : Fin n => z.val) hij
      omega⟩
  have hl : leftBlock n = Finset.univ.map ell := by
    ext i;simp only [leftBlock,Finset.mem_filter,Finset.mem_map,Finset.mem_univ,true_and]
    constructor
    · intro hi;exact ⟨⟨i,hi⟩,rfl⟩
    · rintro ⟨j,rfl⟩;exact j.isLt
  have hr : rightBlock n = Finset.univ.map rr := by
    ext i;simp only [rightBlock,Finset.mem_filter,Finset.mem_map,Finset.mem_univ,true_and]
    constructor
    · intro hi;refine ⟨⟨i.val-blockSize n,by omega⟩,Fin.ext ?_⟩
      change i.val-blockSize n+blockSize n=i.val;omega
    · rintro ⟨j,rfl⟩
      change blockSize n ≤ j.val+blockSize n ∧ j.val+blockSize n < 2 * blockSize n
      have := j.isLt;omega
  simp [hl,hr]

theorem blocks_adjacent {n:ℕ} {i j:Fin n} (hi:i∈leftBlock n) (hj:j∈rightBlock n) :
    i≠j ∧ Q n i j=1 := by
  simp only [leftBlock,rightBlock,Finset.mem_filter,Finset.mem_univ,true_and] at hi hj
  have hij:i≠j := by intro he;subst j;omega
  refine ⟨hij,?_⟩
  rw [Q,if_neg hij,if_pos]
  unfold blockSize at hi hj;omega

private theorem card_prefix {n k:ℕ} (hk:k≤n) :
    (Finset.univ.filter (fun i : Fin n => i.val<k)).card=k := by
  let emb : Fin k ↪ Fin n :=
    ⟨fun i => ⟨i.val,lt_of_lt_of_le i.isLt hk⟩,
     fun i j hij => Fin.ext (congrArg (fun z:Fin n => z.val) hij)⟩
  have he : Finset.univ.filter (fun i : Fin n => i.val<k) = Finset.univ.map emb := by
    ext i;simp only [Finset.mem_filter,Finset.mem_map,Finset.mem_univ,true_and]
    constructor
    · intro hi;exact ⟨⟨i,hi⟩,rfl⟩
    · rintro ⟨j,rfl⟩;exact j.isLt
  simp [he]

theorem col_bound {n : ℕ} (j : Fin n) : ∑ i : Fin n, Q n i j ≤ 2*weight j := by
  have h (i:Fin n) : Q n i j ≤ (if i=j then weight j else 0) +
      (if i.val<n-j.val then (1:ℝ) else 0) := by
    by_cases he : i=j
    · subst i;rw [qdiag,if_pos rfl];split <;> linarith
    · rw [Q,if_neg he,if_neg he];have hn := j.isLt
      split_ifs <;> norm_num
      omega
  calc
    _ ≤ _ := Finset.sum_le_sum (fun i _ => h i)
    _ = 2*weight j := by
      rw [Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_univ j)]
      simp_rw [←Finset.sum_filter]
      simp [card_prefix (Nat.sub_le n j.val),weight,Nat.cast_sub j.isLt.le,two_mul]

theorem total_field_le {n : ℕ} {x : V n} (hx : x∈orthant n) :
    ∑ i, field i x ≤ 2*weightedSum x := by
  unfold field weightedSum
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum; intro j _
  rw [←Finset.sum_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (col_bound j) (hx j)

theorem weighted_sum_bound {n : ℕ} (x : V n) {s : ℝ} (hs : s^2=n) (_hp:0<s) :
    2*s*weightedSum x ≤ (n:ℝ)^2 + (n:ℝ)*diagEnergy x := by
  have h (i:Fin n) : 2*s*(weight i*x i) ≤ weight i + (n:ℝ)*(weight i*x i^2) := by
    rw [←hs]
    nlinarith only [mul_nonneg (weight_pos i).le (sq_nonneg (s*x i-1))]
  have hw : ∑ i : Fin n, weight i ≤ (n:ℝ)^2 := by
    calc
      _ ≤ ∑ _i : Fin n, (n:ℝ) := Finset.sum_le_sum fun i _ => by unfold weight; exact sub_le_self _ (by positivity)
      _ = _ := by simp [pow_two]
  unfold weightedSum diagEnergy
  rw [Finset.mul_sum,Finset.mul_sum]
  exact (Finset.sum_le_sum fun i _ => h i).trans (by rw [Finset.sum_add_distrib];linarith)

end
end FelixTruncated
end

section

namespace FelixTruncated
open OMA.S_mo_473857 MeasureTheory Set
open scoped BigOperators
noncomputable section

def pairShift {n : ℕ} (i j : Fin n) (t : ℝ) : V n := Pi.single i t + Pi.single j t

def gap {n:ℕ} (x:V n) : ℝ := ∑ i ∈ leftBlock n, ∑ j ∈ rightBlock n, x i*x j

theorem gap_nonneg {n:ℕ} {x:V n} (hx:x∈orthant n) : 0≤gap x :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hx i) (hx j)

theorem gap_add_diag {n:ℕ} {x:V n} (hx:x∈orthant n) : gap x + diagEnergy x ≤ quad n x := by
  let e (i j:Fin n) := Q n i j*x i*x j
  have ep (i j:Fin n) : 0 ≤ e i j := mul_nonneg (mul_nonneg (qpos i j) (hx i)) (hx j)
  have row (i:Fin n) : (if i∈leftBlock n then ∑ j∈rightBlock n,x i*x j else 0)
      + weight i*x i^2 ≤ ∑ j,e i j := by
    have diag : weight i*x i^2=e i i := by unfold e;rw [qdiag];ring
    rw [diag,←Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    apply add_le_add_left
    split_ifs with hi
    · calc
        _ = ∑ j∈rightBlock n,e i j := by
          apply Finset.sum_congr rfl;intro j hj;unfold e;rw [(blocks_adjacent hi hj).2,one_mul]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj => Finset.mem_erase.mpr ⟨Ne.symm (blocks_adjacent hi hj).1,Finset.mem_univ j⟩)
          (fun j _ _ => ep i j)
    · exact Finset.sum_nonneg (fun j _ => ep i j)
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => row i)
  rw [Finset.sum_add_distrib] at H
  simpa [gap,diagEnergy,quad,e,Finset.sum_ite_mem] using H

private theorem field_shift {n:ℕ} (x:V n) (a i j:Fin n) (t:ℝ) :
    field a (x+pairShift i j t) = field a x + Q n a i*t + Q n a j*t := by
  unfold field pairShift
  simp only [Pi.add_apply]
  simp_rw [mul_add,Finset.sum_add_distrib]
  simp [Pi.single_apply,mul_ite,Finset.sum_ite_eq',add_assoc]

theorem shift_quad {n:ℕ} (x:V n) (i j:Fin n) (t:ℝ) :
    quad n (x+pairShift i j t) = quad n x + 2*t*(field i x+field j x)
        + t^2*(weight i+weight j+2*Q n i j) := by
  rw [qfield,qfield]
  simp_rw [field_shift]
  unfold pairShift
  simp only [Pi.add_apply,Pi.single_apply]
  simp_rw [add_mul,mul_add,Finset.sum_add_distrib]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have col (a:Fin n) : ∑ p, x p * (Q n p a * t) = t*field a x := by
    unfold field;rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p _;rw [qsymm p a];ring
  rw [col,col,qdiag,qdiag,qsymm j i];ring

private theorem shift_nonnegative {n:ℕ} (i j:Fin n) {t:ℝ} (ht:0≤t) (a:Fin n) : 0≤pairShift i j t a := by
  simp only [pairShift,Pi.add_apply,Pi.single_apply];split_ifs <;> linarith

theorem add_shift_mem {n:ℕ} {x:V n} (hx:x∈orthant n) (i j:Fin n) {t:ℝ} (ht:0≤t) :
    x+pairShift i j t∈orthant n := fun a => add_nonneg (hx a) (shift_nonnegative i j ht a)

theorem shifted_pair {n:ℕ} {x:V n} (hx:x∈orthant n) {i j:Fin n} (hne:i≠j) {t:ℝ} (ht:0≤t) :
    t*t ≤ (x+pairShift i j t) i*(x+pairShift i j t) j := by
  simp [pairShift,hne,Ne.symm hne]
  nlinarith [hx i,hx j,mul_nonneg (hx i) (hx j),mul_nonneg ht (hx i),mul_nonneg ht (hx j)]

end
end FelixTruncated
end

section

namespace FelixTruncated
open OMA.S_mo_473857 MeasureTheory Set
open scoped BigOperators
noncomputable section

def testPair {n:ℕ} (i j:Fin n) (x:V n) : ℝ :=
  (orthant n).indicator (fun y => y i*y j*dens n y) x

def barrier {n:ℕ} (t:ℝ) (x:V n) : ℝ :=
    t^2*((blockSize n:ℝ)^2*(1-2*(n:ℝ)*t^2)-4*t*(blockSize n:ℝ)*weightedSum x)*dens n x

theorem test_nonneg {n:ℕ} (i j:Fin n) (x:V n) : 0≤testPair i j x := by
  by_cases hx:x∈orthant n
  · rw [testPair,indicator_of_mem hx];exact mul_nonneg (mul_nonneg (hx i) (hx j)) (Real.exp_pos _).le
  · rw [testPair,indicator_of_notMem hx]

theorem pair_lower {n:ℕ} {x:V n} (hx:x∈orthant n) {i j:Fin n} (hi:i∈leftBlock n)
    (hj:j∈rightBlock n) {t:ℝ} (ht:0≤t) (hn:2≤n) :
    t^2 * (1 - t*(field i x+field j x) - 2*(n:ℝ)*t^2) *dens n x ≤
      testPair i j (x+pairShift i j t) := by
  have hne := (blocks_adjacent hi hj).1
  let v := pairShift i j t
  let delta := t*(field i x+field j x) + t^2/2*(weight i+weight j+2*Q n i j)
  have hD : dens n (x+v)=Real.exp (-delta)*dens n x := by
    unfold dens;rw [←Real.exp_add];congr 1
    dsimp [v,delta];rw [shift_quad];ring
  have hr : delta ≤ t*(field i x+field j x) + 2*(n:ℝ)*t^2 := by
    have hn' : (2:ℝ)≤n := by exact_mod_cast hn
    have hq := (blocks_adjacent hi hj).2
    have hW : weight i+weight j+2*Q n i j ≤ 4*(n:ℝ) := by
      rw [hq];unfold weight;have h1 : (0:ℝ) ≤ i.val := by positivity
      have h2 : (0:ℝ) ≤ j.val := by positivity
      linarith
    dsimp [delta];nlinarith [mul_le_mul_of_nonneg_right hW (sq_nonneg t)]
  rw [testPair,Set.indicator_of_mem (add_shift_mem hx i j ht)]
  calc
    _ ≤ t^2*(Real.exp (-delta))*dens n x := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      linarith [Real.add_one_le_exp (-delta)]
    _ = t^2*dens n (x+v) := by rw [hD];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by simpa only [pow_two] using shifted_pair hx hne ht) (Real.exp_pos _).le

theorem total_pair_field {n:ℕ} (hn:2≤n) {x:V n} (hx:x∈orthant n) :
    (∑ i∈leftBlock n,∑ j∈rightBlock n, (field i x+field j x)) ≤
      4*(blockSize n:ℝ)*weightedSum x := by
  have he (S:Finset (Fin n)) : ∑ i∈S, field i x ≤ 2*weightedSum x :=
    (Finset.sum_le_univ_sum_of_nonneg (fun i=>field_pos hx i)).trans (total_field_le hx)
  have eq : (∑ i∈leftBlock n,∑ j∈rightBlock n,(field i x+field j x))=
      (blockSize n:ℝ)*((∑i∈leftBlock n,field i x)+(∑j∈rightBlock n,field j x)) := by
    simp_rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul, (block_card hn).1,(block_card hn).2,←Finset.mul_sum]
    ring
  rw [eq]
  nlinarith [mul_le_mul_of_nonneg_left (he (leftBlock n)) (Nat.cast_nonneg (α:=ℝ) (blockSize n)),
    mul_le_mul_of_nonneg_left (he (rightBlock n)) (Nat.cast_nonneg (α:=ℝ) (blockSize n))]

theorem pointwise_barrier {n:ℕ} (hn:2≤n) {t:ℝ} (ht:0≤t) {x:V n} (hx:x∈orthant n) :
    barrier t x ≤ ∑ i∈leftBlock n,∑ j∈rightBlock n, testPair i j (x+pairShift i j t) := by
  let F (i j : Fin n) := field i x+field j x
  have eq : (∑i∈leftBlock n,∑j∈rightBlock n,t^2 * (1 - t*F i j - 2*(n:ℝ)*t^2) * dens n x) =
      t^2*((blockSize n:ℝ)^2*(1-2*(n:ℝ)*t^2)-t*(∑ i∈leftBlock n,∑ j∈rightBlock n,F i j))*dens n x := by
    simp_rw [show ∀ i j, 1-t*F i j-2*(n:ℝ)*t^2= (1-2*(n:ℝ)*t^2)-t*F i j by intro i j;ring,
      ←Finset.sum_mul,←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    rw [(block_card hn).1,(block_card hn).2];simp_rw [←Finset.mul_sum];ring
  calc
    _ ≤ t^2*((blockSize n:ℝ)^2*(1-2*(n:ℝ)*t^2)-t*(∑ i∈leftBlock n,∑ j∈rightBlock n,F i j))*dens n x := by
      unfold barrier
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have H := mul_le_mul_of_nonneg_left (total_pair_field hn hx) ht
      change _ ≤ _ - t*(∑i∈leftBlock n,∑ j∈rightBlock n,(field i x+field j x));linarith
    _ = _ := eq.symm
    _ ≤ _ := Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => pair_lower hx hi hj ht hn

end
end FelixTruncated
end

section

namespace FelixTruncated
open OMA.S_mo_473857 MeasureTheory Set
open scoped BigOperators
noncomputable section

theorem orth_meas (n:ℕ) : MeasurableSet (orthant n) := by
  have : orthant n = ⋂ i:Fin n, {x:V n | 0≤x i} := by ext x;simp [orthant]
  rw [this];exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)

theorem dens_cont (n:ℕ) : Continuous (dens n) := by unfold dens quad;fun_prop

theorem pair_integrable {n:ℕ} (hE:IntegrableOn (fun x => quad n x*dens n x) (orthant n))
    {i j:Fin n} (hi:i∈leftBlock n) (hj:j∈rightBlock n) : Integrable (testPair i j) := by
  apply IntegrableOn.integrable_indicator _ (orth_meas n)
  apply hE.mono'
  · exact (Continuous.aestronglyMeasurable (((continuous_apply i).mul (continuous_apply j)).mul (dens_cont n)))
  · filter_upwards [ae_restrict_mem (μ:=volume) (orth_meas n)] with x hx
    have he := Finset.single_le_sum (fun j' (_: j' ∈ rightBlock n) => mul_nonneg (hx i) (hx j')) hj
    have hh := Finset.single_le_sum (fun i' (_:i'∈leftBlock n) =>
      Finset.sum_nonneg (fun j' (_:j'∈rightBlock n) => mul_nonneg (hx i') (hx j'))) hi
    have xij : x i*x j ≤ quad n x := by
      have g := gap_add_diag hx
      unfold gap at g
      linarith [diag_nonneg x]
    have hd : 0 ≤ dens n x := (Real.exp_pos _).le
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg (hx i) (hx j)) hd)]
    exact mul_le_mul_of_nonneg_right xij (Real.exp_pos _).le

def step (n:ℕ) : ℝ := 1/(64*Real.sqrt n)
def coeffA (n:ℕ) : ℝ := (step n)^2*((blockSize n:ℝ)^2*(1-2*(n:ℝ)*(step n)^2)-
  (blockSize n:ℝ)*(n:ℝ)/32)
def coeffB (n:ℕ) : ℝ := (step n)^2*(blockSize n:ℝ)/32

theorem tangent_barrier {n:ℕ} (hn:2≤n) {x:V n} (hx:x∈orthant n) :
    coeffA n*dens n x-coeffB n*(quad n x*dens n x) ≤ barrier (step n) x := by
  have hnpos : 0<(n:ℝ) := by exact_mod_cast (by omega:0<n)
  let s := Real.sqrt n
  have hs : 0<s := Real.sqrt_pos.mpr hnpos
  have hss : s^2=n := Real.sq_sqrt hnpos.le
  have hW := weighted_sum_bound x hss hs
  have hWQ : 2*s*weightedSum x ≤ (n:ℝ)^2+(n:ℝ)*quad n x :=
    hW.trans (by gcongr;exact diag_le hx)
  have hR : 4*step n*weightedSum x ≤ ((n:ℝ)+quad n x)/32 := by
    change 4*(1/(64*s))*weightedSum x ≤ _
    field_simp
    apply (le_of_mul_le_mul_left _ hs)
    rw [←hss] at hWQ ⊢
    nlinarith only [hWQ]
  have hg := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg (α:=ℝ) (blockSize n))
  have H := mul_le_mul_of_nonneg_left hg (sq_nonneg (step n))
  unfold coeffA coeffB barrier
  have hd : 0≤dens n x := (Real.exp_pos _).le
  nlinarith only [mul_le_mul_of_nonneg_right H hd]

theorem translated_integral {n:ℕ} (hn:2≤n)
    (hZ:IntegrableOn (dens n) (orthant n))
    (hE:IntegrableOn (fun x => quad n x*dens n x) (orthant n)) :
    coeffA n*(∫ x in orthant n, dens n x) - coeffB n*(∫ x in orthant n,quad n x*dens n x)
      ≤ ∫ x in orthant n,gap x*dens n x := by
  let t := step n
  have ht : 0≤t := by dsimp [t,step];positivity
  let P := fun x:V n => ∑ i∈leftBlock n,∑ j∈rightBlock n,testPair i j (x+pairShift i j t)
  have hIt (i j:Fin n) (hi:i∈leftBlock n) (hj:j∈rightBlock n) :
      Integrable fun x => testPair i j (x+pairShift i j t) :=
    ((measurePreserving_add_right volume _).integrable_comp (pair_integrable hE hi hj).aestronglyMeasurable).mpr
      (pair_integrable hE hi hj)
  have hI : Integrable P := integrable_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj => hIt i j hi hj
  let A := fun x:V n => coeffA n*dens n x-coeffB n*(quad n x*dens n x)
  have hIA : IntegrableOn A (orthant n) := (hZ.const_mul _).sub (hE.const_mul _)
  have hcomp : (orthant n).indicator A ≤ P := by
    intro x
    by_cases hx:x∈orthant n
    · rw [indicator_of_mem hx];exact (tangent_barrier hn hx).trans (pointwise_barrier hn ht hx)
    · rw [indicator_of_notMem hx];exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => test_nonneg _ _ _
  have HH := integral_mono (hIA.integrable_indicator (orth_meas n)) hI hcomp
  rw [integral_indicator (orth_meas n)] at HH
  dsimp [A] at HH
  rw [integral_sub (hZ.const_mul _) (hE.const_mul _),integral_const_mul,integral_const_mul] at HH
  refine HH.trans_eq ?_
  have hIp (i j:Fin n) (hi:i∈leftBlock n) (hj:j∈rightBlock n) :
      IntegrableOn (fun x:V n => x i*x j*dens n x) (orthant n) :=
    (integrable_indicator_iff (orth_meas n)).mp (pair_integrable hE hi hj)
  change (∫ x, ∑ i∈leftBlock n,∑ j∈rightBlock n,testPair i j (x+pairShift i j t))=_
  rw [integral_finsetSum _ (fun i hi => integrable_finsetSum _ (fun j hj => hIt i j hi hj))]
  unfold gap
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun i hi => integrable_finsetSum _ (fun j hj => hIp i j hi hj))]
  apply Finset.sum_congr rfl;intro i hi
  rw [integral_finsetSum _ (fun j hj => hIt i j hi hj),integral_finsetSum _ (fun j hj => hIp i j hi hj)]
  apply Finset.sum_congr rfl;intro j hj
  rw [integral_add_right_eq_self]
  exact integral_indicator (orth_meas n)

end
end FelixTruncated
end

section

namespace FelixTruncated
open OMA.S_mo_473857 MeasureTheory Set
open scoped BigOperators
noncomputable section

theorem coeff_gap {n:ℕ} (hn:2≤n) : (n:ℝ)/131072 ≤ coeffA n - coeffB n*(n:ℝ) := by
  have hnpos : 0 < (n:ℝ) := by exact_mod_cast (by omega:0<n)
  have hss := Real.sq_sqrt hnpos.le
  have hS : (step n)^2 = 1/(4096*(n:ℝ)) := by
    unfold step; rw [div_pow,mul_pow,hss];norm_num
  have hk : (n:ℝ) ≤ 4*(blockSize n:ℝ) := by exact_mod_cast (block_sizes hn).2.1
  have hK := Nat.cast_nonneg (α:=ℝ) (blockSize n)
  have hk2 := mul_nonneg (sub_nonneg.mpr hk) (show 0≤4*(blockSize n:ℝ)+(n:ℝ) by positivity)
  have hk3 := mul_le_mul_of_nonneg_right hk hK
  unfold coeffA coeffB;rw [hS]
  field_simp
  nlinarith only [hk2,hk3,sq_nonneg (blockSize n:ℝ),sq_nonneg (n:ℝ)]

theorem main_bound {n:ℕ} (hn:2≤n) : condMoment n ≤ (1-1/131072:ℝ)*(n:ℝ) := by
  let S := orthant n
  let e (x:V n) := quad n x * dens n x
  let g (x:V n) := gap x * dens n x
  let d (x:V n) := diagEnergy x * dens n x
  have he := FelixGaussian.cone_weight_integrable n
  have hD : IntegrableOn d S := by
    apply he.mono'
    · apply Continuous.aestronglyMeasurable;unfold d diagEnergy dens quad;fun_prop
    · filter_upwards [ae_restrict_mem (μ:=volume) (orth_meas n)] with x hx
      have hd : 0≤dens n x := (Real.exp_pos _).le
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (diag_nonneg x) hd)]
      exact mul_le_mul_of_nonneg_right (diag_le hx) hd
  have hG : IntegrableOn g S := by
    apply he.mono'
    · apply Continuous.aestronglyMeasurable;unfold g gap dens quad;fun_prop
    · filter_upwards [ae_restrict_mem (μ:=volume) (orth_meas n)] with x hx
      have hd : 0≤dens n x := (Real.exp_pos _).le
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (gap_nonneg hx) hd)]
      exact mul_le_mul_of_nonneg_right (by linarith [gap_add_diag hx,diag_nonneg x]) hd
  have hcross : (∫ x in S, g x)+(∫ x in S,d x) ≤ ∫ x in S,e x := by
    rw [←integral_add hG hD]
    apply integral_mono_ae (hG.add hD) he
    filter_upwards [ae_restrict_mem (μ:=volume) (orth_meas n)] with x hx
    exact (add_mul _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right (gap_add_diag hx) (Real.exp_pos _).le)
  let Z := ∫ x in S,dens n x
  have hz : 0≤Z := integral_nonneg (fun _=>(Real.exp_pos _).le)
  have hCE : (∫ x in S,e x) ≤ (n:ℝ)*Z := FelixGaussian.cone_energy n
  have hlower : coeffA n*Z-coeffB n*(∫ x in S,e x) ≤ ∫ x in S,g x :=
    translated_integral hn (FelixGaussian.cone_dens_integrable n) he
  have hB : 0≤coeffB n := by unfold coeffB;positivity
  have hmain : (∫ x in S,d x) ≤ ((1-1/131072:ℝ)*(n:ℝ))*Z := by
    nlinarith only [hcross,hCE,hlower,mul_le_mul_of_nonneg_left hCE hB,
      mul_le_mul_of_nonneg_right (coeff_gap hn) hz]
  unfold condMoment
  simp_rw [qdiag]
  change (∫ x in S,d x)/Z ≤ _
  rcases hz.eq_or_lt with h|h
  · rw [←h,div_zero];positivity
  · exact (div_le_iff₀ h).mpr hmain

end
end FelixTruncated

theorem OMA.solution : type_of% @OMA.S_mo_473857.main := by
  exact ⟨1-1/131072,by norm_num,fun _ hn => FelixTruncated.main_bound hn⟩
end
