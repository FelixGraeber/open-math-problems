import OMAStatements.S_mo_74165
import Mathlib

/-! Counterexample to the proposed two-circle hypothesis of MO 74165. The cubic is expressed after the coordinate change (x,y,z) ↦ (y,z+1,x); irreducibility follows by Eisenstein. Problem by Adam Sheffer, statement by s66lem, proof by FelixGraeber with Codex assistance. -/

namespace FelixSphere
open MvPolynomial
noncomputable section

abbrev R := MvPolynomial (Fin 2) ℝ
abbrev Y : R := X 0
abbrev Z : R := X 1
abbrev A : R := Y - 2
abbrev B : R := Z ^ 2 + (Y - 1) * (Y - 2)

def cubic : MvPolynomial (Fin 3) ℝ :=
  (X 1 - 2) * X 0 ^ 2 + X 1 * (X 2 ^ 2 + (X 1 - 1) * (X 1 - 2))

private lemma value_obstruction (v : Fin 2 → ℝ) {a b : R}
    (ha : eval v a = 0) (hb : eval v b ≠ 0) : ¬ a ∣ b := by
  rintro ⟨c,rfl⟩
  exact hb (by simp [ha])

theorem cubic_irreducible : Irreducible cubic := by
  have hA : Irreducible A := by
    apply (MulEquiv.irreducible_iff (finSuccEquiv ℝ 1)).mp
    simpa [A,Y,finSuccEquiv_X_zero, ← one_add_one_eq_two] using
      (Polynomial.irreducible_X_sub_C (2 : MvPolynomial (Fin 1) ℝ))
  have hY : Prime Y := MvPolynomial.X_prime
  have hYA : ¬ Y ∣ A := value_obstruction ![0,0] (by simp [Y]) (by norm_num [A,Y])
  have hYB : ¬ Y ∣ B := value_obstruction ![0,0] (by simp [Y]) (by norm_num [B,Y,Z])
  have hAYB : ¬ A ∣ Y*B :=
    value_obstruction ![2,1] (by norm_num [A,Y]) (by norm_num [A,B,Y,Z])
  let g : Polynomial R := Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C (Y*B)
  have hg : g.degree = 2 := by
    have h := Polynomial.degree_C_mul_X_pow 2 hA.ne_zero
    apply (Polynomial.degree_add_eq_left_of_degree_lt ?_).trans h
    exact lt_of_le_of_lt Polynomial.degree_C_le (by rw [h]; decide)
  have hcoef (j : ℕ) : g.coeff j = (if j=2 then A else 0) + (if j=0 then Y*B else 0) := by
    simp only [g,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C]
  have h2 : g.natDegree = 2 := by
    rw [Polynomial.natDegree, hg]; rfl
  have hl : g.leadingCoeff = A := by
    simp [Polynomial.leadingCoeff,h2,hcoef]
  have hgirr : Irreducible g := by
    apply Polynomial.irreducible_of_eisenstein_criterion
      ((Ideal.span_singleton_prime hY.ne_zero).2 hY)
    · simpa [hl,Ideal.mem_span_singleton] using hYA
    · intro j hj
      rw [hg] at hj
      have hj' : j<2 := by exact_mod_cast hj
      interval_cases j <;> simp [hcoef,Ideal.mem_span_singleton]
    · rw [hg]; decide
    · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,hcoef]
      simpa [pow_two,mul_dvd_mul_iff_left hY.ne_zero] using hYB
    · intro a hdiv
      have h := (Polynomial.C_dvd_iff_dvd_coeff a g).1 hdiv
      have ha : a ∣ A := by simpa [hcoef] using h 2
      have hb : a ∣ Y*B := by simpa [hcoef] using h 0
      rcases hA.dvd_iff.mp ha with hu|hs
      · exact hu
      · exact False.elim (hAYB (dvd_trans hs.dvd hb))
  apply (MulEquiv.irreducible_iff (finSuccEquiv ℝ 2)).mp
  convert hgirr using 1
  change (finSuccEquiv ℝ 2) cubic = g
  have h1 : (finSuccEquiv ℝ 2) (X (1 : Fin 3)) = Polynomial.C Y :=
    @finSuccEquiv_X_succ ℝ _ 2 (0 : Fin 2)
  have h2' : (finSuccEquiv ℝ 2) (X (2 : Fin 3)) = Polynomial.C Z :=
    @finSuccEquiv_X_succ ℝ _ 2 (1 : Fin 2)
  simp [cubic,g,A,B,h1,h2',finSuccEquiv_X_zero, ← one_add_one_eq_two]
end
end FelixSphere


namespace FelixSphere
open OMA.S_mo_74165 MvPolynomial
noncomputable section

@[local simp] private lemma third (a b c : ℝ) : ![a,b,c] (2 : Fin 3) = c := rfl

abbrev center : Point := ![0,1,0]
abbrev north : Point := ![0,2,0]
abbrev south : Point := ![0,0,0]
abbrev plusCircle : Set Point := Circle center 1 ![1,0,-1]
abbrev minusCircle : Set Point := Circle center 1 ![1,0,1]
abbrev extraCircle : Set Point := Circle ![0,3/2,0] (1/2) ![1,0,0]

private lemma on_sphere (v : Point) : v ∈ Sphere center 1 ↔
    v 0 ^ 2 + (v 1-1)^2 + v 2^2=1 := by
  simp [Sphere,center,Fin.sum_univ_three]

private lemma on_plus (v : Point) : v ∈ plusCircle ↔ v ∈ Sphere center 1 ∧ v 0 = v 2 := by
  simp [plusCircle,OMA.S_mo_74165.Circle,Fin.sum_univ_three, center]; intro _; constructor <;> intro h <;> linarith

private lemma on_minus (v : Point) : v ∈ minusCircle ↔ v ∈ Sphere center 1 ∧ v 0 = -v 2 := by
  simp [minusCircle,OMA.S_mo_74165.Circle,Fin.sum_univ_three,center]; intro _; constructor <;> intro h <;> linarith

private lemma on_extra (v : Point) : v ∈ extraCircle ↔
    v 0 ^ 2 + (v 1-3/2)^2 + v 2^2 = 1/4 ∧ v 0 = 0 := by
  simp [extraCircle,OMA.S_mo_74165.Circle,Sphere,Fin.sum_univ_three]; norm_num

private lemma eval_cubic (v : Point) : eval v cubic =
  (v 1-1)*(v 0^2+(v 1-1)^2+v 2^2-1)+v 2^2-v 0^2 := by
  simp [cubic]; ring

private lemma plus_zero (v : Point) (h : v ∈ plusCircle) : eval v cubic = 0 := by
  obtain ⟨hs, hp⟩ := (on_plus _).mp h
  rw [eval_cubic,(on_sphere _).mp hs,hp]; ring

private lemma minus_zero (v : Point) (h : v ∈ minusCircle) : eval v cubic = 0 := by
  obtain ⟨hs, hp⟩ := (on_minus _).mp h
  rw [eval_cubic,(on_sphere _).mp hs,hp]; ring

private lemma extra_zero (v : Point) (h : v ∈ extraCircle) : eval v cubic = 0 := by
  obtain ⟨hs,hp⟩ := (on_extra _).mp h
  rw [eval_cubic,hp]; rw [hp] at hs
  linear_combination (v 1) * hs

theorem refutes : ¬ (type_of% @OMA.S_mo_74165.main) := by
  intro h
  let family : Set (Set Point) := {plusCircle, minusCircle, extraCircle}
  have h1 : IsCircle plusCircle := ⟨_,_,_,by norm_num,fun h => by
    have := congrFun h 0; norm_num at this, rfl⟩
  have h2 : IsCircle minusCircle := ⟨_,_,_,by norm_num,fun h => by
    have := congrFun h 0; norm_num at this, rfl⟩
  have h3 : IsCircle extraCircle := ⟨_,_,_,by norm_num,fun h => by
    have := congrFun h 0; norm_num at this, rfl⟩
  have hp : north ∈ Sphere center 1 := (on_sphere _).2 (by norm_num [north])
  have hb : south ∈ Sphere center 1 := (on_sphere _).2 (by norm_num [south])
  have hc : center ∈ extraCircle := (on_extra _).2 (by norm_num [center])
  have hn : center ∉ Sphere center 1 := by rw [on_sphere]; norm_num [center]
  have hPe : plusCircle ≠ extraCircle := fun e => hn ((on_plus _).1 (e ▸ hc)).1
  have hMe : minusCircle ≠ extraCircle := fun e => hn ((on_minus _).1 (e ▸ hc)).1
  have hPM : plusCircle ≠ minusCircle := by
    let v : Point := ![2/3,4/3,2/3]
    have hpv : v ∈ plusCircle := (on_plus _).2 ⟨(on_sphere _).2 (by norm_num [v]),rfl⟩
    intro e
    have := ((on_minus _).1 (e ▸ hpv)).2
    norm_num [v] at this
  have bad := h cubic cubic_irreducible north south center 1 family extraCircle
    (by intro e; have := congrFun e 1; norm_num [north,south] at this)
    (by norm_num) (by simp [family])
    ⟨plusCircle, ⟨Set.mem_insert _ _, hPe⟩, minusCircle, ⟨Set.mem_insert_of_mem _ (Set.mem_insert _ _), hMe⟩, hPM⟩
    (by
      intro c hc'
      simp only [family,Set.mem_insert_iff,Set.mem_singleton_iff] at hc'
      rcases hc' with rfl|rfl|rfl
      · exact ⟨h1,(on_plus _).2 ⟨hp,rfl⟩,plus_zero⟩
      · exact ⟨h2,(on_minus _).2 ⟨hp,by norm_num [north]⟩,minus_zero⟩
      · exact ⟨h3,(on_extra _).2 (by norm_num [north]),extra_zero⟩)
    (by
      intro c hc'
      rcases hc' with ⟨hin, hout⟩
      simp only [family,Set.mem_insert_iff,Set.mem_singleton_iff] at hin
      rcases hin with rfl|rfl|rfl
      · exact ⟨(on_plus _).2 ⟨hb,rfl⟩,fun v hv => ((on_plus _).1 hv).1⟩
      · exact ⟨(on_minus _).2 ⟨hb,by norm_num [south]⟩,fun v hv => ((on_minus _).1 hv).1⟩
      · exact False.elim (hout rfl))
    (fun h => hn (h hc)) 1
  have hder : pderiv (1 : Fin 3) (2 : MvPolynomial (Fin 3) ℝ) = 0 := by
    rw [← one_add_one_eq_two (R := MvPolynomial (Fin 3) ℝ), map_add]; simp
  have hn21 : (2 : Fin 3) ≠ 1 := by decide
  norm_num [cubic,north,MvPolynomial.pderiv_X,Pi.single_apply,hder,hn21] at bad

end
end FelixSphere

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_74165.main) := FelixSphere.refutes
