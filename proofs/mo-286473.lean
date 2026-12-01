import OMAStatements.S_mo_286473
import Mathlib

/-!
Héctor Blandin defined n-exceptions and gave the power-sum examples and the
degree-three equation. Christian Remling discussed the permutation symmetry
behind the dimension lower bound (MathOverflow 204706).
The project's previous power-sum proofs include PRs 120797, 165337 and 166907.
The original special case is rederived here from the general rank identity.
The coefficient criterion and the all-parameter product family are the main
contributions of this file. Prepared by FelixGraeber with AI assistance.
-/

namespace FelixExceptions
open Finset Submodule
noncomputable section
variable {P : Type*} [AddCommGroup P] [Module ℝ P]

theorem augmented_rank {n : ℕ} (hn : 0<n) (v : Fin n → P) (u : P)
    (rigid : ∀ (a : Fin n → ℝ) (t : ℝ), (∑ i, a i • v i) + t • u = 0 → ∀ i j, a i = a j) :
    Module.finrank ℝ (span ℝ (Set.range v ∪ {u})) + 1 =
      n + Module.finrank ℝ (span ℝ ({∑ i, v i, u} : Set P)) := by
  let F := (Fintype.linearCombination ℝ v).coprod (LinearMap.toSpanSingleton ℝ P u)
  let G := (LinearMap.toSpanSingleton ℝ P (∑ i, v i)).coprod (LinearMap.toSpanSingleton ℝ P u)
  let i0 : Fin n := ⟨0,hn⟩
  let emb : LinearMap.ker G →ₗ[ℝ] LinearMap.ker F := {
    toFun := fun a => ⟨(fun _ => a.val.1,a.val.2), show F _ = 0 from by
      change ∑ i, a.val.1 • v i + _ = _
      rw [← Finset.smul_sum]
      exact a.property⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have he : Function.Bijective emb := by
    constructor
    · intro a b h
      exact Subtype.ext (Prod.ext (congrArg (fun (z : LinearMap.ker F) => z.val.1 i0) h) (congrArg (fun (z : LinearMap.ker F) => z.val.2) h))
    · intro a
      have heq := rigid a.val.1 a.val.2 a.property
      have ha : a.val.1 = fun _ => a.val.1 i0 := funext fun i => heq i i0
      refine ⟨⟨(a.val.1 i0,a.val.2),?_⟩,?_⟩
      · change (a.val.1 i0) • (∑ i, v i) + a.val.2 • u = 0
        rw [Finset.smul_sum]
        exact (show ∑ i, a.val.1 i0 • v i + _ = 0 from by
          simpa only [←(funext fun i => congrArg (fun t : ℝ => t • v i) (heq i i0))] using (show (∑ i, a.val.1 i • v i) + a.val.2 • u = 0 from a.property))
      · exact Subtype.ext (Prod.ext ha.symm rfl)
  have hker := (LinearEquiv.ofBijective emb he).finrank_eq
  have hf := F.finrank_range_add_finrank_ker
  have hg := G.finrank_range_add_finrank_ker
  have fRange : F.range = span ℝ (Set.range v ∪ {u}) := by
    dsimp only [F]; rw [LinearMap.range_coprod,Fintype.range_linearCombination,LinearMap.range_toSpanSingleton,span_union]
  have gRange : G.range = span ℝ ({∑ i, v i, u}:Set P) := by
    dsimp only [G]; rw [LinearMap.range_coprod,LinearMap.range_toSpanSingleton,LinearMap.range_toSpanSingleton,span_insert]
  rw [fRange,Module.finrank_prod] at hf
  rw [gRange,Module.finrank_prod] at hg
  simp only [Module.finrank_pi,Module.finrank_self,Fintype.card_fin] at hf hg
  omega

end
end FelixExceptions

namespace FelixExceptions
open Finset MvPolynomial OMA.S_mo_286473
noncomputable section

variable {n : ℕ} {f : MvPolynomial (Fin n) ℝ}

private theorem rename_d (hs : f.IsSymmetric) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    rename σ (pderiv i f) = pderiv (σ i) f := by
  rw [←pderiv_rename σ.injective, hs σ]

private theorem rename_e (hs : f.IsSymmetric) (σ : Equiv.Perm (Fin n)) :
    rename σ (E f) = E f := by
  simp only [E,map_sum,map_mul,rename_X,←pderiv_rename σ.injective,hs σ]
  exact Equiv.sum_comp σ (fun i => X i * pderiv i (pderiv i f))

private theorem swapSum {P : Type*} [AddCommGroup P] [Module ℝ P] (a : Fin n → ℝ) (v : Fin n → P)
    {i j : Fin n} (hij : i ≠ j) :
    (∑ k, a k • v (Equiv.swap i j k)) - (∑ k, a k • v k) = (a i-a j) • (v j-v i) := by
  classical
  rw [←Finset.sum_sub_distrib]
  let g (k : Fin n) := a k • v (Equiv.swap i j k) - a k • v k
  rw [← Finset.sum_add_sum_compl ({i,j}:Finset (Fin n)) g]
  have hz : ∑ k ∈ ({i,j}:Finset (Fin n))ᶜ, g k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hkn : k ≠ i ∧ k ≠ j := by simpa using hk
    simp [g,Equiv.swap_apply_of_ne_of_ne hkn.1 hkn.2]
  rw [hz,add_zero]
  simp [g,hij,sub_smul,smul_sub]
  abel

theorem rigid_derivatives (hs : f.IsSymmetric) (hv : Function.Injective (fun i => pderiv i f))
    (a : Fin n → ℝ) (t : ℝ) (ha : (∑ i, a i • pderiv i f) + t • E f = 0) :
    ∀ i j, a i = a j := by
  intro i j
  by_cases hij : i=j
  · rw [hij]
  let σ := Equiv.swap i j
  have h2 := congrArg (rename σ) ha
  simp only [map_add,map_sum,map_smul,map_zero,rename_e hs σ,rename_d hs σ] at h2
  have hsub : (∑ k, a k • pderiv (σ k) f) - (∑ k, a k • pderiv k f) = 0 := by rw [sub_eq_zero]; exact add_right_cancel (h2.trans ha.symm)
  rw [swapSum a (fun k => pderiv k f) hij] at hsub
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr (fun he => hij (hv he).symm)))

theorem rank_for_injective (hs : f.IsSymmetric) (hn : 0 < n) (hv : Function.Injective (fun i => pderiv i f)) :
    Module.finrank ℝ (Submodule.span ℝ (A f)) + 1 =
      n + Module.finrank ℝ (Submodule.span ℝ ({∑ i,pderiv i f, E f}:Set _)) :=
  augmented_rank hn (fun i => pderiv i f) (E f) (rigid_derivatives hs hv)

theorem derivatives_constant_of_not_injective (hs : f.IsSymmetric)
    (hv : ¬ Function.Injective (fun i => pderiv i f)) :
    ∃ i, ∀ k, pderiv i f = pderiv k f := by
  classical
  rw [Function.not_injective_iff] at hv
  obtain ⟨i,j,h,hij⟩ := hv
  refine ⟨i,fun k => ?_⟩
  by_cases hki : i=k
  · rw [hki]
  have h' := congrArg (rename (Equiv.swap j k)) h
  simpa [rename_d hs,Equiv.swap_apply_of_ne_of_ne hij hki] using h'

end
end FelixExceptions

namespace FelixExceptions
open Finset Submodule MvPolynomial OMA.S_mo_286473
noncomputable section

variable {n : ℕ}
theorem value_first (f : PolynomialN n) (i : Fin n) (m : Exponents n) :
    coeff m (pderiv i f) = cFirst f i m := coeff_pderiv f m

theorem value_sum (f : PolynomialN n) (m : Exponents n) :
    coeff m (∑ i,pderiv i f) = cSum f m := by simp [cSum,coeff_sum,value_first]

theorem value_weight (f : PolynomialN n) (m : Exponents n) :
    coeff m (E f) = cWeight f m := by
  classical
  simp only [E,coeff_sum,cWeight]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_X_mul']
  by_cases hi : i ∈ m.support
  · have hle : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr (by have := Finsupp.mem_support_iff.mp hi; omega)
    rw [if_pos hi,coeff_pderiv,tsub_add_cancel_of_le hle,value_first]
    have hh : (((m - Finsupp.single i 1 : Exponents n) i : ℕ) : ℝ) + 1 = (m i : ℝ) := by
      rw [Finsupp.tsub_apply,Finsupp.single_eq_same,Nat.cast_sub (by have := Finsupp.mem_support_iff.mp hi; omega)]
      push_cast; ring
    rw [hh,mul_comm]
  · have h0 : m i = 0 := Finsupp.notMem_support_iff.mp hi
    simp [hi,h0]

private lemma pair_one_iff (p q : PolynomialN n) :
    Module.finrank ℝ (Submodule.span ℝ ({p,q}:Set _)) = 1 ↔
    ((∃ m, coeff m p ≠ 0 ∨ coeff m q ≠ 0) ∧
      ∀ m t, coeff m p * coeff t q = coeff t p * coeff m q) := by
  classical
  have := Module.Finite.span_of_finite ℝ (Set.toFinite ({p,q}:Set _))
  by_cases hp : p = 0
  · subst p
    rw [show (span ℝ ({0,q}:Set (PolynomialN n)))=ℝ ∙ q by rw [span_insert]; simp]
    by_cases hq : q=0
    · subst q; rw [span_singleton_eq_bot.mpr rfl]; simp
    · obtain ⟨m,hm⟩ := exists_coeff_ne_zero hq
      rw [finrank_span_singleton hq]; simp [show ∃ a, coeff a q ≠ 0 from ⟨m,hm⟩]
  obtain ⟨a,ha⟩ := exists_coeff_ne_zero hp
  have hl : (ℝ ∙ p) ≤ span ℝ ({p,q}:Set _) := span_mono (by simp)
  have hq : q ∈ span ℝ ({p,q}:Set _) := subset_span (by simp)
  have proper : ∃ m, coeff m p ≠ 0 ∨ coeff m q ≠ 0 := ⟨a,Or.inl ha⟩
  rw [and_iff_right proper]
  constructor
  · intro h
    have heq := Submodule.eq_of_le_of_finrank_le hl (by simp [h,finrank_span_singleton hp])
    rw [←heq,Submodule.mem_span_singleton] at hq
    obtain ⟨z,rfl⟩ := hq
    intro m t
    simp [coeff_smul]; ring
  · intro h
    have heq : q = (coeff a q / coeff a p) • p := by
      ext m
      rw [coeff_smul,smul_eq_mul]
      field_simp
      linear_combination h a m
    have hf : span ℝ ({p,q}:Set _) = ℝ ∙ p := by
      apply le_antisymm _ hl
      rw [span_le]
      rintro x (h|h)
      · subst x; exact mem_span_singleton_self _
      · have hh : x=q := h
        rw [hh,heq]
        exact smul_mem _ _ (mem_span_singleton_self _)
    rw [hf,finrank_span_singleton hp]

private lemma dim_when_constant {f : PolynomialN n} {d : ℕ} (hh : f.IsHomogeneous d)
    (hs : f.IsSymmetric) (hv : ¬ Function.Injective (fun i => pderiv i f)) :
    Module.finrank ℝ (span ℝ (A f)) ≤ 1 := by
  obtain ⟨i,hi⟩ := derivatives_constant_of_not_injective hs hv
  have he : E f = (d-1) • pderiv i f := by
    rw [E]
    calc _ = ∑ j, X j * pderiv j (pderiv i f) := by
             apply Finset.sum_congr rfl
             intro j _
             rw [←hi j]
         _ = _ := (IsHomogeneous.pderiv hh).sum_X_mul_pderiv
  have hsub : span ℝ (A f) ≤ ℝ ∙ pderiv i f := by
    rw [span_le]
    rintro p (⟨j,rfl⟩|h)
    · change pderiv j f ∈ ℝ ∙ pderiv i f; rw [←hi j]; exact mem_span_singleton_self _
    · have hp : p=E f := h
      rw [hp,he]
      exact (ℝ ∙ pderiv i f).nsmul_mem (mem_span_singleton_self _) _
  have hl := Submodule.finrank_mono hsub
  by_cases h : pderiv i f = 0
  · rw [h,span_singleton_eq_bot.mpr rfl,finrank_bot] at hl; omega
  · simpa [finrank_span_singleton h] using hl

theorem coefficient_criterion {n d : ℕ} (hn : 2 ≤ n) (f : PolynomialN n)
    (hh : f.IsHomogeneous d) (hs : f.IsSymmetric) :
    IsException n d f ↔
      (∀ i j : Fin n, i ≠ j → ∃ m, cFirst f i m ≠ cFirst f j m) ∧
      (∃ m, cSum f m ≠ 0 ∨ cWeight f m ≠ 0) ∧
      (∀ m t, cSum f m * cWeight f t = cSum f t * cWeight f m) := by
  classical
  have hI : (∀ i j : Fin n, i ≠ j → ∃ m, cFirst f i m ≠ cFirst f j m) ↔
      Function.Injective (fun i => pderiv i f) := by
    constructor
    · intro h i j hij; by_contra hn
      obtain ⟨m,hm⟩ := h i j hn
      exact hm (by simpa only [value_first] using congrArg (coeff m) hij)
    · intro h i j hij
      by_contra! hz
      exact hij (h (MvPolynomial.ext _ _ (by simpa only [value_first] using hz)))
  rw [IsException,and_iff_right hh,and_iff_right hs,hI]
  by_cases hv : Function.Injective (fun i => pderiv i f)
  · rw [and_iff_right hv]
    have hr := rank_for_injective hs (by omega) hv
    have hp := pair_one_iff (∑ i, pderiv i f) (E f)
    simp only [value_sum,value_weight] at hp
    rw [←hp]
    constructor
    · intro h; rw [h] at hr; exact (Nat.add_left_cancel hr).symm
    · intro h; rw [h] at hr; exact Nat.add_right_cancel hr
  · simp only [hv,false_and,iff_false]
    have hl := dim_when_constant hh hs hv
    omega

end
end FelixExceptions

namespace FelixExceptions
open Finset Submodule MvPolynomial OMA.S_mo_286473

/-- All tests use only indices of degree d - 1. There are finitely many of them. -/
theorem finite_coefficient_criterion {n d : ℕ} (hn : 2 ≤ n) (_hd : 2 ≤ d) (f : PolynomialN n)
    (hh : f.IsHomogeneous d) (hs : f.IsSymmetric) :
    IsException n d f ↔
      (∀ i j : Fin n, i ≠ j → ∃ m, m.degree = d-1 ∧ cFirst f i m ≠ cFirst f j m) ∧
      (∃ m, m.degree = d-1 ∧ (cSum f m ≠ 0 ∨ cWeight f m ≠ 0)) ∧
      (∀ m t, m.degree = d-1 → t.degree = d-1 → cSum f m * cWeight f t = cSum f t * cWeight f m) := by
  have hzero (m : Exponents n) (hm : m.degree ≠ d-1) (i : Fin n) : cFirst f i m = 0 :=
    (value_first ..).symm.trans ((hh.pderiv (i:=i)).coeff_eq_zero hm)
  have hz (m : Exponents n) (hm : m.degree ≠ d-1) : cSum f m = 0 ∧ cWeight f m = 0 := by
    simp [cSum,cWeight,hzero m hm]
  rw [coefficient_criterion hn f hh hs]
  constructor
  · rintro ⟨h1,⟨m,hm⟩,h3⟩
    refine ⟨?_,⟨m,?_,hm⟩,fun a b _ _ => h3 a b⟩
    · intro i j hij
      obtain ⟨l,hl⟩ := h1 i j hij
      exact ⟨l,by by_contra hx; rw [hzero l hx,hzero l hx] at hl; exact hl rfl,hl⟩
    · by_contra h
      exact hm.elim (fun h' => h' (hz m h).1) (fun h' => h' (hz m h).2)
  · rintro ⟨h1,⟨m,_,hm⟩,h3⟩
    refine ⟨fun i j hij => ?_,⟨m,hm⟩,?_⟩
    · obtain ⟨l,_,hl⟩ := h1 i j hij
      exact ⟨l,hl⟩
    · intro a b
      by_cases ha : a.degree = d-1
      · by_cases hb : b.degree = d-1
        · exact h3 a b ha hb
        · simp [(hz b hb).1,(hz b hb).2]
      · simp [(hz a ha).1,(hz a ha).2]
end FelixExceptions

namespace FelixExceptions
open Finset MvPolynomial OMA.S_mo_286473
open scoped BigOperators
noncomputable section

abbrev Pol (n : ℕ) := MvPolynomial (Fin n) ℝ
def s (n : ℕ) : Pol n := ∑ i, X i
def q (n : ℕ) : Pol n := ∑ i, (X i)^2
def family (n r : ℕ) : Pol n := q n * s n^(r+1)
def dj (n r : ℕ) (i : Fin n) : Pol n :=
  (2 * X i * s n + (r+1 : Pol n) * q n) * s n^r
def e (n r : ℕ) : Pol n :=
  (2 * s n^2 + ((r+1 : Pol n) * (r+4 : Pol n)) * q n) * s n^r

private theorem ds {n : ℕ} (i : Fin n) : pderiv i (s n) = 1 := by
  simp [s, map_sum, Pi.single_apply]

private theorem dq {n : ℕ} (i : Fin n) : pderiv i (q n) = 2 * X i := by
  classical
  simp [q,map_sum,Pi.single_apply, mul_ite]

theorem first_derivative {n r : ℕ} (i : Fin n) : pderiv i (family n r) = dj n r i := by
  rw [family,pderiv_mul,dq,pderiv_pow,ds]
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,mul_one,dj]
  rw [pow_succ]
  ring

private theorem e_mul_s {n : ℕ} (f : Pol n) :
    E (f*s n) = E f * s n + 2 * ∑ i, X i * pderiv i f := by
  unfold E
  rw [Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [pderiv_mul,ds,mul_one,map_add]
  ring

private theorem eq0 (n : ℕ) : E (q n) = 2*s n := by
  unfold E
  rw [s,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [dq, show (2:Pol n)=1+1 by norm_num, add_mul, one_mul, map_add, pderiv_X_self]; ring

private theorem sum_deriv (n r : ℕ) :
    (∑ i, X i * pderiv i (family n r)) = (r+3 : Pol n) * family n r := by
  simp_rw [first_derivative]; simp only [dj,family]
  calc _ = (∑ i : Fin n, (X i : Pol n)^2) * (2*s n * s n^r) +
             (∑ i : Fin n, (X i : Pol n)) * ((r+1 : Pol n)*q n*s n^r) := by
             rw [Finset.sum_mul,Finset.sum_mul,←Finset.sum_add_distrib]
             apply Finset.sum_congr rfl; intro i _; ring
       _ = _ := by change q n * _ + s n * _ = _; rw [pow_succ]; ring

theorem extra (n r : ℕ) : E (family n r) = e n r := by
  induction r with
  | zero =>
    rw [family,pow_one,e_mul_s,eq0]
    simp only [dq]
    have h : (∑ i : Fin n, (X i : Pol n) * (2*X i)) = 2*q n := by
      rw [q,Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
    rw [h]; simp [e]; ring
  | succ r ih =>
    have h : family n (r+1) = family n r * s n := by simp [family,pow_succ,mul_assoc]
    rw [h,e_mul_s,ih,sum_deriv]
    dsimp [e,family]
    push_cast
    rw [pow_succ]
    ring

end
end FelixExceptions

namespace FelixExceptions
open Finset MvPolynomial OMA.S_mo_286473
noncomputable section

private def unitPt {n : ℕ} (j i : Fin n) : ℝ := if i=j then 1 else 0
private lemma unit_s {n : ℕ} (j : Fin n) : eval (unitPt j) (s n) = 1 := by simp [s,unitPt]
private lemma unit_q {n : ℕ} (j : Fin n) : eval (unitPt j) (q n) = 1 := by
  simp [q,unitPt,ite_pow]
private lemma ones_s (n : ℕ) : eval (fun _ => 1:Fin n → ℝ) (s n) = n := by simp [s]
private lemma ones_q (n : ℕ) : eval (fun _ => 1:Fin n → ℝ) (q n) = n := by simp [q]

private lemma weight_units {n r : ℕ} (a : Fin n → ℝ) (j : Fin n) :
    eval (unitPt j) (∑ i, a i • dj n r i) = 2 * a j + (r+1:ℝ)*(∑ i, a i) := by
  classical
  simp only [map_sum,←C_mul',map_mul,eval_C,dj,map_add,map_ofNat,eval_X,unit_s,unit_q,
    mul_one,map_natCast,map_one,map_pow,one_pow,unitPt]
  simp [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,mul_ite,mul_comm]

private lemma all_equal {n r : ℕ} (a : Fin n → ℝ) (h : ∀ i j : Fin n,
    eval (unitPt i) (∑ t, a t • dj n r t) = eval (unitPt j) (∑ t, a t • dj n r t)) :
    ∀ i j, a i = a j := by
  intro i j
  specialize h i j
  rw [weight_units,weight_units] at h
  linarith

private lemma derivatives_independent (n r : ℕ) : LinearIndependent ℝ (dj n r) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha j
  have hc := all_equal (r:=r) a (by simp [ha])
  have h : 2*a j + (r+1:ℝ)*(∑ i, a i) = 0 := by rw [← weight_units,ha]; simp
  have hs : (∑ i, a i) = (n:ℝ)*a j := (Finset.sum_congr rfl (fun i _ => hc i j)).trans (by simp)
  rw [hs] at h
  have hh : (2+(r+1:ℝ)*(n:ℝ))*a j=0 := by linarith only [h,show (2+(r+1:ℝ)*(n:ℝ))*a j=2*a j+(r+1:ℝ)*((n:ℝ)*a j) by ring]
  exact (mul_eq_zero.mp hh).resolve_left (by positivity)

private lemma e_in_span {n r : ℕ} (hn : 2 ≤ n) :
    e n r ∈ Submodule.span ℝ (Set.range (dj n r)) ↔ n = r+4 := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨a,ha⟩
    let j : Fin n := ⟨0,by omega⟩
    have hc := all_equal (r:=r) a (by simp [ha,e,unit_s,unit_q])
    have hs : (∑ i, a i) = (n:ℝ)*a j := (Finset.sum_congr rfl (fun i _ => hc i j)).trans (by simp)
    have h1 := congrArg (eval (unitPt j)) ha
    rw [weight_units,hs] at h1
    simp [e,unit_s,unit_q] at h1
    have h2 := congrArg (eval (fun _ => 1 : Fin n → ℝ)) ha
    simp only [map_sum,←C_mul',map_mul,eval_C,dj,e,map_add,map_ofNat,eval_X,ones_s,ones_q,
      map_pow,map_natCast,map_one] at h2
    simp only [←Finset.sum_mul,hs,mul_one] at h2
    have hn' : (1:ℝ) < n := by exact_mod_cast hn
    have h2' : (n:ℝ)*a j*(2*n+(r+1:ℝ)*n)=2*(n:ℝ)^2+(r+1:ℝ)*(r+4)*n := by
      apply mul_right_cancel₀ (show (n:ℝ)^r ≠ 0 by positivity)
      convert h2 using 1; ring
    have h3 : a j * ((r+3:ℝ)*(n:ℝ)) = 2*n + (r+1:ℝ)*(r+4) := by
      apply mul_right_cancel₀ (show (n:ℝ) ≠ 0 by positivity)
      convert h2' using 1 <;> ring
    have hv : ((n:ℝ)-1)*(a j-1)=0 := by linear_combination (h3 - h1) / 2
    have hone := (mul_eq_zero.mp hv).resolve_left (by linarith)
    have hc1 : a j=1 := by linarith
    rw [hc1] at h1
    have h4 : (r+1:ℝ) *((n:ℝ)-(r+4))=0 := by linear_combination h1
    exact_mod_cast (sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left (by positivity)))
  · intro heq
    refine ⟨fun _ => 1,?_⟩
    simp only [one_smul,dj,e,←Finset.sum_mul,Finset.sum_add_distrib,←Finset.mul_sum,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hn' : (n: Pol n)=(r+4: Pol n) := by exact_mod_cast heq
    rw [show (∑ i : Fin n, (X i : Pol n))=s n by rfl,hn']
    ring

private lemma dimCriterion {n r : ℕ} (hn : 2 ≤ n) :
    Module.finrank ℝ (Submodule.span ℝ (A (family n r))) = n ↔ n = r+4 := by
  have hA : A (family n r) = Set.range (dj n r) ∪ {e n r} := by simp only [A,first_derivative,extra]
  rw [hA,←e_in_span hn]
  by_cases hm : e n r ∈ Submodule.span ℝ (Set.range (dj n r))
  · have hspan : Submodule.span ℝ (Set.range (dj n r) ∪ {e n r}) = Submodule.span ℝ (Set.range (dj n r)) := by
      apply le_antisymm _ (Submodule.span_mono Set.subset_union_left)
      rw [Submodule.span_le]
      rintro f (h|h)
      · exact Submodule.subset_span h
      · simpa using (Set.mem_singleton_iff.mp h).symm ▸ hm
    rw [hspan,finrank_span_eq_card (derivatives_independent n r)]; simp [hm]
  · let v := (fun o : Option (Fin n) => Option.casesOn' o (e n r) (dj n r))
    have hv : LinearIndependent ℝ v := (derivatives_independent n r).option hm
    have hr : Set.range v = Set.range (dj n r) ∪ {e n r} := by
      ext P
      constructor
      · rintro ⟨(_|i),rfl⟩
        · exact Or.inr rfl
        · exact Or.inl ⟨i,rfl⟩
      · rintro (⟨i,rfl⟩|h)
        · exact ⟨some i,rfl⟩
        · exact ⟨none,(Set.mem_singleton_iff.mp h).symm⟩
    rw [←hr,finrank_span_eq_card hv]; simp [hm]

/-- The complete family asked about in MO 286473, including all degrees beyond the examples. -/
theorem power_sum_product_iff (n d : ℕ) (hn : 2 ≤ n) (hd : 3 ≤ d) :
    IsException n d (psum (Fin n) ℝ 2 * (psum (Fin n) ℝ 1)^(d-2)) ↔ n=d+1 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hs : (s n).IsHomogeneous 1 := IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_X ℝ i)
  have hq : (q n).IsHomogeneous 2 := IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_X_pow i 2)
  have hh : (family n r).IsHomogeneous (r+3) := by
    simpa [family,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hq.mul (hs.pow (r+1))
  have hsp : (s n).IsSymmetric := by simpa [s] using psum_isSymmetric (Fin n) ℝ 1
  have hsym : (family n r).IsSymmetric := by
    intro σ
    simp only [family,map_mul,map_pow,hsp σ,show rename σ (q n)=q n from psum_isSymmetric (Fin n) ℝ 2 σ]
  have h : psum (Fin n) ℝ 2 * (psum (Fin n) ℝ 1)^((r+3)-2) = family n r := by
    rw [psum_one]; rfl
  rw [h,IsException]
  simp only [hh,hsym,true_and,dimCriterion hn]

end
end FelixExceptions

namespace FelixExceptions
open MvPolynomial Finset OMA.S_mo_286473
noncomputable section

/-- Retains the established power-sum special case using the rank formula above. -/
theorem power_sum_original (n k : ℕ) (hn : 3 ≤ n) (hk : 2 ≤ k) :
    IsException n k (psum (Fin n) ℝ k) := by
  classical
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' hk
  let f := psum (Fin n) ℝ (r+2)
  have hd (i : Fin n) : pderiv i f = (r+2:ℝ) • ((X i)^(r+1) : MvPolynomial (Fin n) ℝ) := by
    simp [f,psum,map_sum,Pi.single_apply,mul_ite,smul_eq_C_mul]
    rw [show (2:ℝ)=1+1 by norm_num,map_add,map_one]; ring
  have hE : E f = (r+1:ℝ) • ∑ i, pderiv i f := by
    rw [E,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hd,Derivation.map_smul,pderiv_pow,pderiv_X_self]
    simp [smul_eq_C_mul,pow_succ]; ring
  let pt (i j : Fin n) : ℝ := if j=i then 1 else 0
  have hev (i j : Fin n) : eval (pt i) (pderiv j f) = if j=i then (r:ℝ)+2 else 0 := by
    rw [hd,← C_mul',map_mul,eval_C,map_pow,eval_X]
    simp [pt,ite_pow,mul_ite]
  have hi : Function.Injective (fun i => pderiv i f) := by
    intro i j hij
    by_contra h
    have he := congrArg (eval (pt i)) hij
    simp [hev, Ne.symm h] at he
    linarith [show (0:ℝ) ≤ r by positivity]
  have hD : (∑ i, pderiv i f) ≠ 0 := by
    intro hd0
    let i : Fin n := ⟨0,by omega⟩
    have he := congrArg (eval (pt i)) hd0
    simp [map_sum,hev] at he
    linarith [show (0:ℝ) ≤ r by positivity]
  have hspan : Submodule.span ℝ ({∑ i,pderiv i f,E f}:Set _) = ℝ ∙ (∑ i,pderiv i f) := by
    apply le_antisymm _ (Submodule.span_mono (by simp))
    apply Submodule.span_le.mpr
    rintro y (hy|hy)
    · subst y; exact Submodule.mem_span_singleton_self _
    · have hy' : y=E f := hy
      rw [hy',hE]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hs := psum_isSymmetric (Fin n) ℝ (r+2)
  refine ⟨IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_X_pow i _),hs,?_⟩
  have hr := rank_for_injective hs (by omega) hi
  change Module.finrank ℝ (Submodule.span ℝ (A f)) + 1 =
    n + Module.finrank ℝ (Submodule.span ℝ ({∑ i,pderiv i f,E f}:Set _)) at hr
  rw [hspan,finrank_span_singleton hD] at hr
  exact Nat.add_right_cancel hr

end
end FelixExceptions

theorem OMA.solution : type_of% @OMA.S_mo_286473.main := by
  refine ⟨fun n hn k hk => FelixExceptions.power_sum_original n k hn hk,
    fun n d hn hd f hh hs => FelixExceptions.finite_coefficient_criterion hn hd f hh hs,
    fun n d hn hd => FelixExceptions.power_sum_product_iff n d hn hd⟩
