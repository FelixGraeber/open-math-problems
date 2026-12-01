import OMAStatements.S_mo_312003

/-! Integrability criterion and strict sign for the ordinary integral. -/

section
namespace FelixMatch
open MeasureTheory Finset
noncomputable section
abbrev Point (n : ℕ) := Fin n → ℂ
abbrev Edge (n : ℕ) := Fin n × Fin n
variable {n : ℕ}

def matching (E : Finset (Edge n)) : Prop :=
  (∀ e∈E, e.1 < e.2) ∧ (∀ e∈E, ∀ f∈E, e≠f → e.1≠f.1 ∧ e.1≠f.2 ∧ e.2≠f.1 ∧ e.2≠f.2)

def integrand (E F : Finset (Edge n)) (z : Point n) : ℂ :=
  (∏ e ∈ E, (z e.1/z e.2 + z e.2/z e.1 - 2)) * ∏ e ∈ F, ((‖z e.1-z e.2‖:ℝ):ℂ)^2

def spin (t : Fin n → Fin 4) (z : Point n) : Point n := fun i => Complex.I^(t i).val * z i

def shell (n : ℕ) : Set (Point n) := {z | 1 < ∑ i, ‖z i‖^2 ∧ ∑ i, ‖z i‖^2 < 4}

end
end FelixMatch
end

section
namespace FelixMatch
open Finset
noncomputable section
variable {n : ℕ}

def orientation (d : Fin 3) : ℤ := if d = 0 then 0 else if d=1 then 1 else -1

def incidence (e : Edge n) (d : Fin 3) (i : Fin n) : ℤ :=
  if i=e.1 then orientation d else if i=e.2 then -orientation d else 0

def totalCharge (S : Finset (Edge n)) (d : S → Fin 3) (i : Fin n) : ℤ :=
  ∑ e : S, incidence e.val (d e) i

def phaseSite (s w : ℂ) (q : ℤ) : ℂ := s ^ q.natAbs * w ^ q

@[simp] theorem phaseSite_zero (s w : ℂ) : phaseSite s w 0 = 1 := by simp [phaseSite]

def edgeChar (s : ℂ) (w : Point n) (e : Edge n) (d : Fin 3) : ℂ :=
  ∏ i, phaseSite s (w i) (incidence e d i)

theorem edgeChar_endpoints (s : ℂ) (w : Point n) (e : Edge n) (he : e.1 ≠ e.2) (d : Fin 3) :
    edgeChar s w e d = phaseSite s (w e.1) (orientation d) *
      phaseSite s (w e.2) (-orientation d) := by
  have hh (i : Fin n) : phaseSite s (w i) (incidence e d i) =
      (if i=e.1 then phaseSite s (w i) (orientation d) else 1) *
      (if i=e.2 then phaseSite s (w i) (-orientation d) else 1) := by
    by_cases h : i=e.1
    · subst i; simp [incidence,he]
    · by_cases h' : i=e.2 <;> simp [incidence,h,h',Ne.symm he]
  simp only [edgeChar,hh,Finset.prod_mul_distrib,Fintype.prod_ite_eq']

private theorem support_unique {S : Finset (Edge n)} (hs : matching S) (d : S → Fin 3)
    {i : Fin n} {e f : S} (he : incidence e.val (d e) i ≠ 0)
    (hf : incidence f.val (d f) i ≠ 0) : e=f := by
  by_contra h
  have h' := hs.2 e e.property f f.property (fun heq => h (Subtype.ext heq))
  have left : i=e.val.1 ∨ i=e.val.2 := by
    by_contra! hn; exact he (by simp [incidence,hn.1,hn.2])
  have right : i=f.val.1 ∨ i=f.val.2 := by
    by_contra! hn; exact hf (by simp [incidence,hn.1,hn.2])
  grind

theorem single_incidence (e : Edge n) (d : Fin 3) (i : Fin n) :
    -1 ≤ incidence e d i ∧ incidence e d i ≤ 1 := by
  fin_cases d <;> simp [incidence,orientation] <;> split_ifs <;> decide

theorem site_compress {S : Finset (Edge n)} (hs : matching S) (d : S → Fin 3)
    (i : Fin n) (s w : ℂ) :
    (-1 ≤ totalCharge S d i ∧ totalCharge S d i ≤ 1) ∧
    (∏ e : S, phaseSite s w (incidence e.val (d e) i)) = phaseSite s w (totalCharge S d i) := by
  by_cases h : ∃ e : S, incidence e.val (d e) i ≠ 0
  · obtain ⟨e,he⟩ := h
    have hin (f : S) (hf : f≠e) : incidence f.val (d f) i = 0 :=
      by_contra (fun h => hf (support_unique hs d h he))
    have ht : totalCharge S d i = incidence e.val (d e) i :=
      Finset.sum_eq_single_of_mem _ (Finset.mem_univ e) (fun f _ => hin f)
    rw [ht]; refine ⟨single_incidence _ _ _,?_⟩
    apply Finset.prod_eq_single_of_mem _ (Finset.mem_univ e)
    intro f _ hf; simp [hin f hf]
  · push Not at h
    simp [totalCharge,h]

theorem matching_char {S : Finset (Edge n)} (hs : matching S) (d : S → Fin 3)
    (s : ℂ) (w : Point n) :
    (∏ e : S, edgeChar s w e.val (d e)) = ∏ i, phaseSite s (w i) (totalCharge S d i) := by
  unfold edgeChar
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl (fun i _ => (site_compress hs d i s (w i)).2)

end
end FelixMatch
end

section
namespace FelixMatch
open Complex
open scoped BigOperators
noncomputable section
private lemma quartic (a b : ℤ) (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1)
    (z : ℂ) (hz : z ≠ 0) :
    (∑ j : Fin 4, (I ^ a.natAbs * (I ^ j.val * z) ^ a) *
      ((-I) ^ b.natAbs * (I ^ j.val * z) ^ b)) =
      if a+b=0 then 4 else 0 := by
  obtain ⟨ha₁,ha₂⟩ := ha
  obtain ⟨hb₁,hb₂⟩ := hb
  interval_cases a <;> interval_cases b <;>
    norm_num [Fin.sum_univ_four, Complex.I_sq, Complex.I_pow_three, Complex.I_ne_zero,hz] <;>
    field_simp [hz,Complex.I_ne_zero] <;> ring_nf <;> norm_num [Complex.I_sq]

theorem signed_character_average {n : ℕ} (a b : Fin n → ℤ)
    (ha : ∀ i, -1 ≤ a i ∧ a i ≤ 1) (hb : ∀ i, -1 ≤ b i ∧ b i ≤ 1)
    (z : Fin n → ℂ) (hz : ∀ i, z i ≠ 0) :
    (∑ t : Fin n → Fin 4, (∏ i, I ^ (a i).natAbs * (I ^ (t i).val * z i) ^ a i) *
      (∏ i, (-I) ^ (b i).natAbs * (I ^ (t i).val * z i) ^ b i)) =
      ∏ i, (if a i + b i = 0 then (4 : ℂ) else 0) := by
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin n) (j : Fin 4) =>
      (I ^ (a i).natAbs * (I ^ j.val * z i) ^ a i) *
          ((-I) ^ (b i).natAbs * (I ^ j.val * z i) ^ b i))]
  exact Finset.prod_congr rfl (fun i _ => quartic _ _ (ha i) (hb i) _ (hz i))

end
end FelixMatch
end

section
namespace FelixMatch
open Finset Complex
open scoped ComplexConjugate
noncomputable section
variable {n : ℕ}

def phUnit (b : Bool) : ℂ := if b then -I else I

def phFactor (b : Bool) (w : Point n) (e : Edge n) : ℂ :=
  if b then (‖w e.1 - w e.2‖ : ℂ)^2 else -(w e.1/w e.2 + w e.2/w e.1 - 2)

def phWeight (b : Bool) (w : Point n) (e : Edge n) (d : Fin 3) : ℝ :=
  if b then
    if d=0 then ‖w e.1‖^2 + ‖w e.2‖^2 else if d=1 then ‖w e.2‖^2 else ‖w e.1‖^2
  else if d=0 then 2 else 1

theorem phWeight_pos (b : Bool) {w : Point n} (hw : ∀ i, w i ≠ 0) (e : Edge n) (d : Fin 3) :
    0 < phWeight b w e d := by
  have h1 : 0 < ‖w e.1‖ := norm_pos_iff.mpr (hw _)
  have h2 : 0 < ‖w e.2‖ := norm_pos_iff.mpr (hw _)
  cases b <;> fin_cases d <;> simp [phWeight] <;> positivity

theorem phWeight_spin (b : Bool) (w : Point n) (t : Fin n → Fin 4) (e : Edge n) (d : Fin 3) :
    phWeight b (spin t w) e d = phWeight b w e d := by
  simp [phWeight,spin]

private lemma norm_complex_sq (x : ℂ) : ((‖x‖ : ℝ) : ℂ)^2 = x * conj x := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]

private lemma distance_ratio (x y : ℂ) (hx : x≠0) (hy : y≠0) :
    (‖x-y‖ : ℂ)^2 = (‖x‖ : ℂ)^2 + (‖y‖ : ℂ)^2 -
      (‖y‖ : ℂ)^2 * (x/y) - (‖x‖ : ℂ)^2 * (y/x) := by
  rw [norm_complex_sq,norm_complex_sq,norm_complex_sq,map_sub]
  field_simp; ring

theorem edge_expansion (b : Bool) (e : Edge n) (he : e.1 ≠ e.2) (w : Point n) (hw : ∀ i, w i≠0) :
    phFactor b w e = ∑ j : Fin 3, (phWeight b w e j : ℂ) * edgeChar (phUnit b) w e j := by
  rw [Fin.sum_univ_three]
  simp only [edgeChar_endpoints _ _ _ he]
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  cases b
  · norm_num [phFactor,phWeight,phUnit,phaseSite,orientation,h20,h21,div_eq_mul_inv]
    ring_nf; norm_num [Complex.I_sq]; ring
  · rw [phFactor,if_pos rfl,distance_ratio _ _ (hw _) (hw _)]
    norm_num [phWeight,phUnit,phaseSite,orientation,h20,h21,div_eq_mul_inv]
    ring_nf; norm_num [Complex.I_sq]; ring

end
end FelixMatch
end

section
namespace FelixMatch
open Finset Complex
noncomputable section
variable {n : ℕ}

def weightProduct (b : Bool) (S : Finset (Edge n)) (z : Point n) (d : S → Fin 3) : ℝ :=
  ∏ e : S, phWeight b z e.val (d e)

theorem weightProduct_pos (b : Bool) (S : Finset (Edge n)) {z : Point n} (hz : ∀ i, z i ≠ 0)
    (d : S → Fin 3) : 0 < weightProduct b S z d :=
  Finset.prod_pos (fun e _ => phWeight_pos b hz e.val (d e))

def charProduct (b : Bool) (S : Finset (Edge n)) (w : Point n) (d : S → Fin 3) : ℂ :=
  ∏ i, phaseSite (phUnit b) (w i) (totalCharge S d i)

theorem family_expansion {S : Finset (Edge n)} (hs : matching S) (b : Bool) (z : Point n)
    (hz : ∀ i, z i ≠ 0) (t : Fin n → Fin 4) :
    (∏ e ∈ S, phFactor b (spin t z) e) =
      ∑ d : S → Fin 3, (weightProduct b S z d : ℂ) * charProduct b S (spin t z) d := by
  classical
  have hw (i : Fin n) : spin t z i ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (hz i)
  rw [← Finset.prod_attach]
  change (∏ e : S, phFactor b (spin t z) (e : Edge n)) = _
  calc
    _ = ∏ e : S, ∑ j : Fin 3, (phWeight b z e j : ℂ) * edgeChar (phUnit b) (spin t z) e j := by
      apply Finset.prod_congr rfl
      intro e _
      rw [edge_expansion b e (hs.1 _ e.prop).ne _ hw]
      simp only [phWeight_spin]
    _ = _ := by
      rw [Fintype.prod_sum]
      apply Finset.sum_congr rfl
      intro d _
      simp only [Finset.prod_mul_distrib,weightProduct,Complex.ofReal_prod,charProduct,
        matching_char hs]

def signMass (E F : Finset (Edge n)) (d : E → Fin 3) (f : F → Fin 3) : ℝ :=
  ∏ i, if totalCharge E d i + totalCharge F f i = 0 then 4 else 0

theorem mean_char {E F : Finset (Edge n)} (hE : matching E) (hF : matching F) (z : Point n)
    (hz : ∀ i, z i ≠ 0) (d : E → Fin 3) (f : F → Fin 3) :
    (∑ t : Fin n → Fin 4, charProduct false E (spin t z) d * charProduct true F (spin t z) f) =
    (signMass E F d f : ℂ) := by
  have ha i := (site_compress hE d i 1 1).1
  have hb i := (site_compress hF f i 1 1).1
  unfold charProduct phaseSite phUnit spin
  simp only [Bool.false_eq_true, if_false, if_true]
  rw [signed_character_average (totalCharge E d) (totalCharge F f) ha hb z hz]
  simp only [signMass,Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  split_ifs <;> norm_num

theorem signed_expansion {E F : Finset (Edge n)} (hE : matching E) (hF : matching F) (z : Point n)
    (hz : ∀ i, z i ≠ 0) (t : Fin n → Fin 4) :
    (-1 : ℂ)^E.card * integrand E F (spin t z) =
      ∑ d : E → Fin 3, ∑ f : F → Fin 3,
        ((weightProduct false E z d * weightProduct true F z f : ℝ) : ℂ) *
          (charProduct false E (spin t z) d * charProduct true F (spin t z) f) := by
  have expand := congrArg₂ (fun x y : ℂ => x*y) (family_expansion hE false z hz t)
    (family_expansion hF true z hz t)
  simp only [Finset.sum_mul,Finset.mul_sum] at expand
  calc
    _ = (∏ e ∈ E, phFactor false (spin t z) e) * ∏ e ∈ F, phFactor true (spin t z) e := by
      simp only [phFactor,Bool.false_eq_true,if_false,if_true,integrand,Finset.prod_neg,mul_assoc]
    _ = _ := by
      rw [expand, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro d _
      apply Finset.sum_congr rfl; intro f _
      push_cast; ring

end
end FelixMatch
end

section
namespace FelixMatch
open Finset Complex
noncomputable section
variable {n : ℕ}

def phaseMass (E F : Finset (Edge n)) (z : Point n) (d : E → Fin 3) (f : F → Fin 3) : ℝ :=
  (weightProduct false E z d * weightProduct true F z f) * signMass E F d f

theorem phase_formula {E F : Finset (Edge n)} (hE : matching E) (hF : matching F) (z : Point n)
    (hz : ∀ i, z i ≠ 0) :
    (-1 : ℂ)^E.card * (∑ t : Fin n → Fin 4, integrand E F (spin t z)) =
      ((∑ d : E → Fin 3, ∑ f : F → Fin 3, phaseMass E F z d f : ℝ) : ℂ) := by
  classical
  let u (d : E → Fin 3) (f : F → Fin 3) := ((weightProduct false E z d * weightProduct true F z f : ℝ) : ℂ)
  let v (d : E → Fin 3) (f : F → Fin 3) (t : Fin n → Fin 4) :=
    charProduct false E (spin t z) d * charProduct true F (spin t z) f
  calc
    _ = ∑ t : Fin n → Fin 4, ∑ d : E → Fin 3, ∑ f : F → Fin 3, u d f * v d f t := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      exact signed_expansion hE hF z hz t
    _ = ∑ d : E → Fin 3, ∑ f : F → Fin 3, ∑ t : Fin n → Fin 4, u d f * v d f t := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro d _
      rw [Finset.sum_comm]
    _ = _ := by
      push_cast only [Complex.ofReal_sum]
      apply Finset.sum_congr rfl; intro d _
      apply Finset.sum_congr rfl; intro f _
      rw [← Finset.mul_sum]
      exact (congrArg (u d f * ·) (mean_char hE hF z hz d f)).trans (by simp [u,phaseMass])

theorem spin_average_im {E F : Finset (Edge n)} (hE : matching E) (hF : matching F) (z : Point n)
    (hz : ∀ i, z i ≠ 0) :
    (((-1 : ℂ)^E.card) * ∑ t : Fin n → Fin 4, integrand E F (spin t z)).im = 0 := by
  rw [phase_formula hE hF z hz,Complex.ofReal_im]

theorem spin_average_pos {E F : Finset (Edge n)} (hE : matching E) (hF : matching F) (z : Point n)
    (hz : ∀ i, z i ≠ 0) :
    0 < (((-1 : ℂ)^E.card) * ∑ t : Fin n → Fin 4, integrand E F (spin t z)).re := by
  classical
  rw [phase_formula hE hF z hz,Complex.ofReal_re]
  have hnon (d : E → Fin 3) (f : F → Fin 3) : 0 ≤ phaseMass E F z d f := by
    have hs : 0 ≤ signMass E F d f :=
      Finset.prod_nonneg (fun i _ => by split_ifs <;> norm_num)
    exact mul_nonneg (mul_pos (weightProduct_pos _ _ hz d) (weightProduct_pos _ _ hz f)).le hs
  have hpos : 0 < phaseMass E F z (fun _ => 0) (fun _ => 0) := by
    have ht (S : Finset (Edge n)) (i : Fin n) : totalCharge S (fun _ => 0) i = 0 := by
      simp [totalCharge,incidence,orientation]
    have hs : 0 < signMass E F (fun _ => 0) (fun _ => 0) := by
      simp [signMass,ht]
    exact mul_pos (mul_pos (weightProduct_pos _ _ hz _) (weightProduct_pos _ _ hz _)) hs
  exact Finset.sum_pos' (fun d _ => Finset.sum_nonneg (fun f _ => hnon d f))
    ⟨fun _ => 0,Finset.mem_univ _,Finset.sum_pos' (fun f _ => hnon _ f)
      ⟨fun _ => 0,Finset.mem_univ _,hpos⟩⟩

end
end FelixMatch
end

section
namespace FelixMatch
open MeasureTheory Finset Metric
open scoped ENNReal

noncomputable def radialFactor (z : ℂ) : ℝ := 1+‖z‖⁻¹

lemma radialFactor_one_le (z : ℂ) : 1 ≤ radialFactor z := by
  unfold radialFactor
  exact le_add_of_nonneg_right (by positivity)

lemma radialFactor_integrable : IntegrableOn radialFactor (ball (0:ℂ) 2) := by
  have hi : IntegrableOn (fun z : ℂ => ‖z‖⁻¹) (ball 0 2) := by
    apply integrableOn_ball_of_norm_le_rpow (C:=1) (α:=1) (by simp)
      (by norm_num [Complex.finrank_real_complex])
    · filter_upwards with z
      simp [Real.rpow_neg_one]
    · fun_prop
  have h1 : IntegrableOn (fun _ : ℂ => (1:ℝ)) (ball 0 2) :=
    integrableOn_const measure_ball_lt_top.ne
  exact h1.add hi

def coordBox (n : ℕ) : Set (Point n) := Set.univ.pi (fun _ => ball (0:ℂ) 2)

lemma factor_product_integrable (n : ℕ) :
    IntegrableOn (fun z : Point n => ∏ i, radialFactor (z i)) (coordBox n) := by
  unfold coordBox IntegrableOn
  change Integrable _ ((Measure.pi (fun _ : Fin n => (volume : Measure ℂ))).restrict _)
  rw [Measure.restrict_pi_pi]
  exact Integrable.fintype_prod (fun _ => radialFactor_integrable)

lemma matching_product_bound {n : ℕ} {E : Finset (Edge n)} (h : matching E)
    (f : Fin n → ℝ) (hf : ∀ i, 1 ≤ f i) :
    ∏ e ∈ E, (f e.1 * f e.2) ≤ ∏ i, f i := by
  let ends (e : Edge n) : Finset (Fin n) := {e.1,e.2}
  have hd : Set.PairwiseDisjoint (↑E) ends := by
    intro e he a ha hne
    rcases h.2 e he a ha hne with ⟨h₁,h₂,h₃,h₄⟩
    apply disjoint_left.2
    intro i hi hi'
    simp only [ends, mem_insert,mem_singleton] at hi hi'
    grind
  have H : ∏ e ∈ E, (f e.1 * f e.2) = ∏ i ∈ E.biUnion ends, f i := by
    rw [prod_biUnion hd]
    apply prod_congr rfl
    intro e he
    simp [ends, (h.1 e he).ne]
  rw [H]
  apply Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
  · exact fun i _ => zero_le_one.trans (hf i)
  · exact fun i _ _ => hf i

end FelixMatch
end

section
namespace FelixMatch
open MeasureTheory Finset Metric

lemma matching_edge_bound {x y : ℂ} (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2) :
    ‖x/y+y/x-2‖ ≤ 2*(radialFactor x*radialFactor y) := by
  calc
    ‖x/y+y/x-2‖ ≤ ‖x/y+y/x‖+‖(2:ℂ)‖ := norm_sub_le _ _
    _ ≤ (‖x/y‖+‖y/x‖)+‖(2:ℂ)‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ _ := by
      rw [norm_div,norm_div]
      norm_num only [Complex.norm_ofNat]
      simp only [radialFactor,div_eq_mul_inv]
      nlinarith [mul_le_mul_of_nonneg_right hx (inv_nonneg.2 (norm_nonneg y)),
        mul_le_mul_of_nonneg_right hy (inv_nonneg.2 (norm_nonneg x)),
        mul_nonneg (inv_nonneg.2 (norm_nonneg x)) (inv_nonneg.2 (norm_nonneg y))]

lemma integrand_bound {n : ℕ} (E F : Finset (Edge n)) (hE : matching E)
    (z : Point n) (hz : ∀ i, ‖z i‖ ≤ 2) :
    ‖integrand E F z‖ ≤ (2^E.card*16^F.card : ℝ) * ∏ i, radialFactor (z i) := by
  have he := Finset.prod_le_prod
    (s:=E) (f:=fun e : Edge n => ‖z e.1/z e.2+z e.2/z e.1-2‖)
    (fun _ _ => norm_nonneg _) (fun e _ => matching_edge_bound (hz e.1) (hz e.2))
  rw [Finset.prod_mul_distrib,Finset.prod_const] at he
  have he' := he.trans (mul_le_mul_of_nonneg_left
    (matching_product_bound hE (fun i => radialFactor (z i)) (fun i => radialFactor_one_le (z i)))
    (by positivity))
  have hf : ∀ e : Edge n, ‖((‖z e.1-z e.2‖:ℝ):ℂ)^2‖ ≤ 16 := by
    intro e
    have h := (norm_sub_le (z e.1) (z e.2)).trans (add_le_add (hz e.1) (hz e.2))
    simp only [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    nlinarith [sq_nonneg (‖z e.1-z e.2‖),sq_nonneg (2-‖z e.1-z e.2‖),
      mul_nonneg (show 0 ≤ 4-‖z e.1-z e.2‖ by linarith) (show 0 ≤ 4+‖z e.1-z e.2‖ by positivity)]
  have hf' := Finset.prod_le_prod (s:=F)
    (f:=fun e : Edge n => ‖((‖z e.1-z e.2‖:ℝ):ℂ)^2‖) (fun _ _ => norm_nonneg _) (fun e _ => hf e)
  rw [Finset.prod_const] at hf'
  simp only [integrand,norm_mul,norm_prod]
  calc
    _ ≤ (2^E.card * ∏ i, radialFactor (z i)) * 16^F.card :=
      mul_le_mul he' hf' (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
        (mul_nonneg (by positivity) (Finset.prod_nonneg (fun i _ => zero_le_one.trans (radialFactor_one_le _))))
    _ = _ := by ring

lemma integrand_integrable {n : ℕ} (E F : Finset (Edge n)) (hE : matching E) :
    IntegrableOn (integrand E F) (shell n) volume := by
  have hs : shell n ⊆ coordBox n := by
    intro z hz i _
    have hi := Finset.single_le_sum (f:= fun j => ‖z j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have ht := hz.2
    rw [Metric.mem_ball,dist_zero_right]
    nlinarith
  refine IntegrableOn.mono_set ?_ hs
  apply Integrable.mono' ((factor_product_integrable n).const_mul (2^E.card*16^F.card : ℝ))
  · unfold integrand
    fun_prop
  · filter_upwards [self_mem_ae_restrict (MeasurableSet.univ_pi (fun _ => measurableSet_ball) :
      MeasurableSet (coordBox n))] with z hz
    apply integrand_bound E F hE z
    intro i
    have hi := hz i (Set.mem_univ i)
    exact (by simpa [dist_zero_right] using (Metric.mem_ball.mp hi) : ‖z i‖ < 2).le

end FelixMatch
end

section
namespace FelixMatch
open MeasureTheory Finset Metric Set
open scoped ENNReal

private theorem plane_pole {r : ℝ} (hr : 0 < r) :
    ¬ IntegrableOn (fun z : ℂ => (‖z‖^2)⁻¹) (ball 0 r) volume := by
  intro h
  have hi := (integrableOn_fun_norm_addHaar (E := ℂ) volume (f := fun t : ℝ => (t^2)⁻¹)).mp h
  have hj : IntegrableOn (fun t : ℝ => t ^ (-1 : ℝ)) (Ioo 0 r) := by
    apply hi.congr_fun _ measurableSet_Ioo
    intro t ht
    simp only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul, Real.rpow_neg_one]
    field_simp [ht.1.ne']
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff hr).mp hj
  linarith

theorem no_pole_ball {n : ℕ} (i : Fin n) {x : Point n} (hx : x i = 0) {r : ℝ} (hr : 0 < r) :
    ¬ IntegrableOn (fun z : Point n => (‖z i‖^2)⁻¹) (ball x r) volume := by
  intro h
  let μ (k : Fin n) : Measure ℂ := volume.restrict (ball (x k) r)
  let f := fun z : ℂ => (‖z‖^2)⁻¹
  have hmeas : Measurable f := by unfold f; fun_prop
  change Integrable _ ((Measure.pi (fun _ : Fin n => (volume : Measure ℂ))).restrict _) at h
  rw [ball_pi x hr, Measure.restrict_pi_pi] at h
  have hh : Integrable f ((Measure.pi μ).map (Function.eval i)) :=
    (integrable_map_measure hmeas.aestronglyMeasurable (measurable_pi_apply i).aemeasurable).2 h
  rw [Measure.pi_map_eval,integrable_smul_measure] at hh
  · apply plane_pole hr
    simpa [μ,hx,f,IntegrableOn] using hh
  · apply Finset.prod_ne_zero_iff.mpr
    intro j _
    simpa [μ] using (measure_ball_pos (μ := (volume : Measure ℂ)) (x j) hr).ne'
  · exact ENNReal.prod_ne_top fun j _ => by simpa [μ] using (show (volume : Measure ℂ) (ball (x j) r) < ⊤ from measure_ball_lt_top).ne

end FelixMatch
end

section
namespace FelixMatch
open MeasureTheory Finset Metric
noncomputable section
variable {n : ℕ}

def edgeNorm (z : Point n) (e : Edge n) := ‖z e.1-z e.2‖^2
def denom (z : Point n) (e : Edge n) := ‖z e.1‖*‖z e.2‖
def numer (E F : Finset (Edge n)) (z : Point n) := (∏ e ∈ E, edgeNorm z e) * ∏ e ∈ F, edgeNorm z e

def residual (E : Finset (Edge n)) (a b : Edge n) (i : Fin n) (z : Point n) :=
  ‖z (if a.1=i then a.2 else a.1)‖ * ‖z (if b.1=i then b.2 else b.1)‖ *
   ∏ e ∈ (E.erase a).erase b, denom z e

theorem num_cont (E F : Finset (Edge n)) : Continuous (numer E F) := by
  unfold numer edgeNorm; fun_prop

theorem residual_cont (E : Finset (Edge n)) (a b : Edge n) (i : Fin n) :
    Continuous (residual E a b i) := by unfold residual denom; fun_prop

theorem num_pos {E F : Finset (Edge n)} (hE : ∀ e∈E, e.1<e.2) (hF : ∀ e∈F, e.1<e.2)
    {x : Point n} (hx : Function.Injective x) : 0 < numer E F x := by
  have hp (e : Edge n) (he : e.1<e.2) : 0 < edgeNorm x e := by
    apply sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun h => he.ne (hx h)))
  exact mul_pos (Finset.prod_pos fun e he => hp e (hE e he)) (Finset.prod_pos fun e he => hp e (hF e he))

private theorem abs_factor (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖x/y + y/x - 2‖ * (‖x‖ * ‖y‖) = ‖x-y‖^2 := by
  rw [← norm_mul, ← norm_mul, ← norm_pow]
  congr 1; field_simp; ring

theorem norm_times_denom (E F : Finset (Edge n)) {z : Point n} (hz : ∀ i, z i ≠ 0) :
    ‖integrand E F z‖ * (∏ e ∈ E, denom z e) = numer E F z := by
  unfold integrand numer
  simp only [norm_mul, norm_prod, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  rw [mul_right_comm, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun e _ => abs_factor _ _ (hz e.1) (hz e.2)

theorem factor_pole {E F : Finset (Edge n)} {a b : Edge n} {i : Fin n}
    (ha : a∈E) (hb : b∈E) (hab : a≠b) (hia : a.1=i ∨ a.2=i) (hib : b.1=i ∨ b.2=i)
    {z : Point n} (hz : ∀ i, z i ≠ 0) :
    ‖integrand E F z‖ * ‖z i‖^2 * residual E a b i z = numer E F z := by
  rw [← norm_times_denom E F hz]
  have line (e : Edge n) (h : e.1=i ∨ e.2=i) : denom z e = ‖z i‖ * ‖z (if e.1=i then e.2 else e.1)‖ := by
    by_cases h1:e.1=i
    · simp [denom,h1]
    · simp [denom,h1,h.resolve_left h1,mul_comm]
  have hb' : b∈E.erase a := Finset.mem_erase.mpr ⟨hab.symm,hb⟩
  rw [← Finset.mul_prod_erase E (denom z) ha, ← Finset.mul_prod_erase (E.erase a) (denom z) hb', line a hia, line b hib]
  unfold residual; ring

end
end FelixMatch
end

section
namespace FelixMatch
open MeasureTheory Finset Metric
noncomputable section
variable {n : ℕ}

theorem exists_axis_anchor (i j : Fin n) (hne : j ≠ i) :
    ∃ x : Point n, x i = 0 ∧ Function.Injective x ∧ x ∈ shell n := by
  let a : Point n := fun k => (k.val:ℂ) - (i.val:ℂ)
  have ha : Function.Injective a := by
    intro u v huv
    apply Fin.ext
    exact_mod_cast (sub_left_inj.mp huv : (u.val:ℂ)=(v.val:ℂ))
  have hai : a i = 0 := sub_self _
  have hnz : a j ≠ 0 := fun e => hne (ha (e.trans hai.symm))
  let S := ∑ k, ‖a k‖^2
  have hS : 0 < S := Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨j,mem_univ _,sq_pos_of_pos (norm_pos_iff.mpr hnz)⟩
  let c := Real.sqrt (2/S)
  have hc : 0<c := Real.sqrt_pos.2 (by positivity)
  have hc2 : c^2=2/S := Real.sq_sqrt (by positivity)
  refine ⟨fun k => (c:ℂ)*a k,by simp [hai],?_,?_⟩
  · intro u v huv
    exact ha (mul_left_cancel₀ (by exact_mod_cast hc.ne' : (c:ℂ)≠0) huv)
  · have hh : ∑ k, ‖(c:ℂ)*a k‖^2=2 := by
      simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg hc.le,mul_pow,← Finset.mul_sum]
      change c^2*S=2
      rw [hc2,div_mul_cancel₀ _ hS.ne']
    change 1 < ∑ k, ‖(c:ℂ)*a k‖^2 ∧ (∑ k, ‖(c:ℂ)*a k‖^2)<4
    rw [hh]; norm_num

end
end FelixMatch
end

section
namespace FelixMatch
open MeasureTheory Finset Metric Set Filter
open scoped Topology
noncomputable section
variable {n : ℕ}

private theorem no_double {E F : Finset (Edge n)} (hE : ∀ e∈E, e.1 < e.2)
    (hF : matching F) (hI : IntegrableOn (integrand E F) (shell n) volume)
    {a b : Edge n} {i : Fin n} (ha : a∈E) (hb : b∈E) (hab : a≠b)
    (hia : a.1=i ∨ a.2=i) (hib : b.1=i ∨ b.2=i) : False := by
  have ex : ∃ j, j ≠ i := by
    rcases hia with e | e
    · exact ⟨a.2,by simpa [← e] using (hE a ha).ne.symm⟩
    · exact ⟨a.1,by simpa [← e] using (hE a ha).ne⟩
  obtain ⟨j,hj⟩ := ex
  obtain ⟨x,hx,hxin,hxS⟩ := exists_axis_anchor i j hj
  let A := numer E F x / 2
  let B := residual E a b i x + 1
  have hp := num_pos hE hF.1 hxin
  have hA : 0 < A := by dsimp [A]; positivity
  have hscont : Continuous (fun z : Point n => ∑ k, ‖z k‖^2) := by fun_prop
  have hU : IsOpen (shell n) :=
    (isOpen_Ioo.preimage hscont : IsOpen ((fun z : Point n => ∑ k, ‖z k‖^2) ⁻¹' Ioo 1 4))
  have hnum : ∀ᶠ z in 𝓝 x, A < numer E F z := (isOpen_Ioi.preimage (num_cont E F)).mem_nhds
    (show A < numer E F x by dsimp [A]; linarith)
  have hden : ∀ᶠ z in 𝓝 x, residual E a b i z < B := (isOpen_Iio.preimage (residual_cont E a b i)).mem_nhds
    (show residual E a b i x < B by dsimp [B]; linarith)
  have hnear : ∀ᶠ z in 𝓝 x, z ∈ shell n ∧ A < numer E F z ∧ residual E a b i z < B :=
    Filter.Eventually.and (hU.mem_nhds hxS) (hnum.and hden)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hnear
  have hsub : ball x r ⊆ shell n := fun z hz => (hball hz).1
  have hint := ((hI.mono_set hsub).norm.const_mul (B/A))
  apply no_pole_ball i hx hr
  apply hint.mono' (Measurable.aestronglyMeasurable (by fun_prop))
  have hzpos : ∀ᵐ z : Point n ∂volume, ∀ k, z k ≠ 0 :=
    ae_all_iff.2 fun k => Measure.ae_eval_ne (fun _ : Fin n => (volume : Measure ℂ)) k 0
  filter_upwards [self_mem_ae_restrict measurableSet_ball, ae_restrict_of_ae hzpos] with z hz hn
  obtain ⟨_,hnum',hden'⟩ := hball hz
  have hzz : 0 < ‖z i‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (hn i))
  have htot : A ≤ ‖integrand E F z‖ * ‖z i‖^2 * B := calc
    A ≤ numer E F z := hnum'.le
    _ = _ := (factor_pole ha hb hab hia hib hn).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hden'.le (by positivity)
  simp only [Real.norm_of_nonneg (inv_nonneg.mpr hzz.le)]
  change (‖z i‖^2)⁻¹ ≤ B/A * ‖integrand E F z‖
  rw [inv_eq_one_div,div_le_iff₀ hzz]
  calc
    1 ≤ (‖integrand E F z‖ * ‖z i‖^2 * B)/A := (le_div_iff₀ hA).2 (by simpa using htot)
    _ = _ := by ring

theorem matching_of_integrable {E F : Finset (Edge n)} (hE : ∀ e∈E, e.1<e.2)
    (hF : matching F) (hI : IntegrableOn (integrand E F) (shell n) volume) : matching E := by
  refine ⟨hE,fun a ha b hb hab => ?_⟩
  have hd := @no_double n E F hE hF hI a b
  exact ⟨fun h => hd (i:=a.1) ha hb hab (.inl rfl) (.inl h.symm),
    fun h => hd (i:=a.1) ha hb hab (.inl rfl) (.inr h.symm),
    fun h => hd (i:=a.2) ha hb hab (.inr rfl) (.inl h.symm),
    fun h => hd (i:=a.2) ha hb hab (.inr rfl) (.inr h.symm)⟩

end
end FelixMatch
end

section
namespace FelixMatch
open MeasureTheory Finset Set
noncomputable section
variable {n : ℕ}

private def quarter (a : Fin 4) : Circle := ⟨Complex.I^a.val, mem_sphere_zero_iff_norm.mpr (by simp)⟩

private def spinEquiv (t : Fin n → Fin 4) : Point n ≃ᵐ Point n :=
  MeasurableEquiv.piCongrRight fun i => (rotation (quarter (t i))).toHomeomorph.toMeasurableEquiv

private theorem spin_embedding (t : Fin n → Fin 4) : MeasurableEmbedding (spin t) :=
  (spinEquiv t).measurableEmbedding

theorem spin_preserves (t : Fin n → Fin 4) : MeasurePreserving (spin t) volume volume :=
  volume_preserving_pi fun i => (rotation (quarter (t i))).measurePreserving

private theorem preimage_shell (t : Fin n → Fin 4) : spin t ⁻¹' shell n = shell n := by
  ext z
  simp [spin,shell]

private theorem spin_shell_integrable {f : Point n → ℂ} (hf : IntegrableOn f (shell n) volume)
    (t : Fin n → Fin 4) : IntegrableOn (fun x => f (spin t x)) (shell n) volume := by
  have h := ((spin_preserves t).integrableOn_comp_preimage (spin_embedding t) (f:=f) (s:=shell n)).2 hf
  simpa [preimage_shell, Function.comp_def] using h

private theorem spin_shell_integral (f : Point n → ℂ) (t : Fin n → Fin 4) :
    ∫ z in shell n, f (spin t z) = ∫ z in shell n, f z := by
  simpa only [preimage_shell] using (spin_preserves t).setIntegral_preimage_emb (spin_embedding t) f (shell n)

private theorem nonzero_coordinates : ∀ᵐ z : Point n ∂volume, ∀ i, z i≠0 := by
  apply ae_all_iff.mpr
  intro i
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure ℂ)) i).ae (volume.ae_ne 0)

private theorem shell_positive (hn : 0<n) : 0 < volume (shell n) := by
  have hc : Continuous (fun z : Point n => ∑ i, ‖z i‖^2) := by fun_prop
  apply ((isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)).measure_pos volume
  let i0 : Fin n := ⟨0,hn⟩
  let z : Point n := fun i => if i=i0 then (3/2:ℂ) else 0
  refine ⟨z,?_⟩
  have hs : ∑ i, ‖z i‖^2 = (3/2:ℝ)^2 := by
    simp only [z,apply_ite norm,norm_zero,ite_pow,zero_pow (by decide : 2≠0)]
    simp
  change (1 < ∑ i, ‖z i‖^2) ∧ (∑ i, ‖z i‖^2) < 4
  rw [hs]
  norm_num

private theorem integral_phase_eq {f : Point n → ℂ} (a : ℂ) (hI : IntegrableOn f (shell n) volume) :
    (∫ z in shell n, a * ∑ t : Fin n → Fin 4, f (spin t z)) =
      (Fintype.card (Fin n → Fin 4) : ℂ) * (a * ∫ z in shell n, f z) := by
  rw [integral_const_mul,integral_finsetSum _ fun t _ => spin_shell_integrable hI t]
  simp only [spin_shell_integral,sum_const,card_univ,nsmul_eq_mul]
  ring

/-- Strict positivity of the finite angular average implies a genuine nonzero
Lebesgue integral. Coordinate quarter turns preserve both volume and the shell. -/
theorem nonzero_of_phase {f : Point n → ℂ} (hn : 0<n) (a : ℂ)
    (hI : IntegrableOn f (shell n) volume)
    (hphase : ∀ z : Point n, (∀ i, z i≠0) → 0 < (a*∑ t : Fin n → Fin 4, f (spin t z)).re) :
    0 < (a * (∫ z in shell n, f z)).re := by
  let T := Fin n → Fin 4
  let h := fun z : Point n => a * ∑ t : T, f (spin t z)
  let ν := (volume : Measure (Point n)).restrict (shell n)
  have hi : Integrable h ν := (integrable_finsetSum _ (fun t _ => spin_shell_integrable hI t)).const_mul a
  have hp : ∀ᵐ z ∂ν, 0 < (h z).re := ae_restrict_of_ae (nonzero_coordinates.mono hphase)
  have hs : Function.support (fun z => (h z).re) =ᵐ[ν] univ := hp.mono fun z hz => by
    apply propext
    change ((h z).re ≠ 0) ↔ True
    simp [hz.ne']
  have pos : 0<∫ z, (h z).re ∂ν := (integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ h => h.le) hi.re).mpr (by
    rw [measure_congr hs,Measure.restrict_apply_univ]
    exact shell_positive hn)
  have har := Complex.reCLM.integral_comp_comm hi
  change (∫ z, (h z).re ∂ν) = (∫ z, h z ∂ν).re at har
  rw [har] at pos
  have heq : (∫ z, h z ∂ν) = (Fintype.card T : ℂ) * (a * ∫ z in shell n, f z) := integral_phase_eq a hI
  rw [heq] at pos
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im,zero_mul,sub_zero] at pos
  exact pos_of_mul_pos_right pos (Nat.cast_nonneg (Fintype.card T))

theorem real_of_phase {f : Point n → ℂ} (a : ℂ) (hI : IntegrableOn f (shell n) volume)
    (hphase : ∀ z : Point n, (∀ i, z i≠0) → (a*∑ t : Fin n → Fin 4, f (spin t z)).im=0) :
    (a * (∫ z in shell n, f z)).im=0 := by
  let h := fun z : Point n => a * ∑ t : Fin n → Fin 4, f (spin t z)
  let ν := (volume : Measure (Point n)).restrict (shell n)
  have hi : Integrable h ν := (integrable_finsetSum _ (fun t _ => spin_shell_integrable hI t)).const_mul a
  have hz : (fun z => (h z).im) =ᵐ[ν] (fun _ => 0) := ae_restrict_of_ae (nonzero_coordinates.mono hphase)
  have hzero := integral_congr_ae hz
  rw [integral_zero] at hzero
  have him := Complex.imCLM.integral_comp_comm hi
  change (∫ z, (h z).im ∂ν) = (∫ z, h z ∂ν).im at him
  rw [him] at hzero
  change (∫ z in shell n, a * ∑ t : Fin n → Fin 4, f (spin t z)).im=0 at hzero
  rw [integral_phase_eq a hI] at hzero
  rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

end
end FelixMatch
end

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_312003.main := by
  intro n hn E F hE hF
  constructor
  · exact ⟨FelixMatch.matching_of_integrable hE hF, FelixMatch.integrand_integrable E F⟩
  · intro hi
    have hm := FelixMatch.matching_of_integrable hE hF hi
    have hp := FelixMatch.nonzero_of_phase hn ((-1:ℂ)^E.card) hi (FelixMatch.spin_average_pos hm hF)
    have hz := FelixMatch.real_of_phase ((-1:ℂ)^E.card) hi (FelixMatch.spin_average_im hm hF)
    refine ⟨?_,hp,hz⟩
    intro h
    change (∫ z in FelixMatch.shell n, FelixMatch.integrand E F z)=0 at h
    change 0 < (((-1:ℂ)^E.card)*(∫ z in FelixMatch.shell n, FelixMatch.integrand E F z)).re at hp
    rw [h] at hp
    simp at hp

