import OMAStatements.S_mo_307217

/-!
# Two components and a singleton restricted conjugacy orbit

Source: https://mathoverflow.net/questions/307217 (second question) and
https://math.stackexchange.com/questions/2858989 (the author calls it the end question).
The existing registered disjunction was proved by Aryan-Poonacha with a complex
structure giving one component (upstream PR 87946). This companion for the
additional source question computes the two components in the nilpotent case
and proves that its entire restricted conjugacy orbit is a singleton.
-/

namespace FelixNilpotent

open OMA.S_mo_307217
open Set

abbrev BMat := Matrix (Fin 4) (Fin 4) ℝ
abbrev Space := ↥(S 0 0 ∩ {B : BMat | B.det ≠ 0})

def block (a b c d : ℝ) (v : Fin 4 → ℝ) : BMat :=
  !![a, 0, c, 0; v 0, a, v 1, c; b, 0, d, 0; v 2, b, v 3, d]

def minor (B : BMat) : ℝ := B 0 0 * B 2 2 - B 0 2 * B 2 0

lemma block_det (a b c d : ℝ) (v : Fin 4 → ℝ) :
    (block a b c d v).det = (a*d-c*b)^2 := by
  simp [block, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    Matrix.submatrix, Matrix.of_apply, Fin.succAbove]
  ring

lemma constraints (B : BMat) : B ∈ S 0 0 ↔
    B 0 1 = 0 ∧ B 1 1 = B 0 0 ∧ B 2 1 = 0 ∧ B 3 1 = B 2 0 ∧
    B 0 3 = 0 ∧ B 1 3 = B 0 2 ∧ B 2 3 = 0 ∧ B 3 3 = B 2 2 := by
  simp [S, A, funext_iff, Fin.forall_fin_succ, Matrix.mul_apply,
    Fin.sum_univ_succ, Pi.single_apply, Matrix.transpose_apply, sub_eq_zero, and_assoc]
  aesop

lemma block_mem (a b c d : ℝ) (v : Fin 4 → ℝ) : block a b c d v ∈ S 0 0 := by
  simp [constraints, block]

def free (B : BMat) : Fin 4 → ℝ := ![B 1 0, B 1 2, B 3 0, B 3 2]

lemma recover {B : BMat} (h : B ∈ S 0 0) :
    block (B 0 0) (B 2 0) (B 0 2) (B 2 2) (free B) = B := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := (constraints B).mp h
  ext i j
  fin_cases i <;> fin_cases j <;> simp_all [block, free]

lemma minor_ne (B : Space) : minor B.1 ≠ 0 := by
  have h := block_det (B.1 0 0) (B.1 2 0) (B.1 0 2) (B.1 2 2) (free B.1)
  rw [recover B.2.1] at h
  intro hz
  change B.1 0 0 * B.1 2 2 - B.1 0 2 * B.1 2 0 = 0 at hz
  exact B.2.2 (by simpa [hz] using h)


abbrev Param := ℂ × ℝ × ℝ × (Fin 4 → ℝ)

noncomputable def height (s : Bool) (t : ℝ) : ℝ :=
  if s then Real.exp t else -Real.exp t

noncomputable def frame (s : Bool) (p : Param) : BMat :=
  let z := Complex.exp p.1
  let h := p.2.1
  let t := height s p.2.2.1
  block z.re z.im (z.re*h-z.im*t) (z.im*h+z.re*t) p.2.2.2

lemma minor_frame (s : Bool) (p : Param) :
    minor (frame s p) = Complex.normSq (Complex.exp p.1) * height s p.2.2.1 := by
  simp [minor, frame, block, Complex.normSq_apply]
  ring

noncomputable def chart (s : Bool) (p : Param) : Space := ⟨frame s p, by
  refine ⟨block_mem .., ?_⟩
  change (block _ _ _ _ _).det ≠ 0
  rw [block_det]
  apply pow_ne_zero
  change minor (frame s p) ≠ 0
  rw [minor_frame]
  apply mul_ne_zero (Complex.normSq_pos.mpr (Complex.exp_ne_zero _)).ne'
  cases s <;> simp [height, Real.exp_ne_zero]⟩

lemma chart_continuous (s : Bool) : Continuous (chart s) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> cases s <;> simp [frame, block, height] <;> fun_prop

noncomputable def positive (B : Space) : Bool := decide (0 < minor B.1)

lemma positive_continuous : Continuous positive := by
  have entry (i j : Fin 4) : Continuous (fun B : Space => B.1 i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  have hm : Continuous (fun B : Space => minor B.1) :=
    ((entry 0 0).mul (entry 2 2)).sub ((entry 0 2).mul (entry 2 0))
  apply (continuous_bool_rng true).mpr
  have he : positive ⁻¹' {true} = {B : Space | 0 < minor B.1} := by
    ext B
    simp [positive]
  rw [he]
  refine ⟨?_,isOpen_lt continuous_const hm⟩
  have hi : {B : Space | 0 < minor B.1} = {B : Space | 0 ≤ minor B.1} := by
    ext B
    change (0 < minor B.1) ↔ (0 ≤ minor B.1)
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (minor_ne B).symm⟩
  rw [hi]
  exact isClosed_le continuous_const hm

lemma positive_chart (s : Bool) (p : Param) : positive (chart s p) = s := by
  have hz := Complex.normSq_pos.mpr (Complex.exp_ne_zero p.1)
  have ht := Real.exp_pos p.2.2.1
  unfold positive
  change decide (0 < minor (frame s p)) = s
  rw [minor_frame]
  cases s <;> simp [height, hz, ht, ht.le]

lemma chart_covers (B : Space) : ∃ p : Param, chart (positive B) p = B := by
  let z : ℂ := ⟨B.1 0 0, B.1 2 0⟩
  have hz : z ≠ 0 := by
    intro H
    have X := congrArg Complex.re H
    have Y := congrArg Complex.im H
    apply minor_ne B
    change B.1 0 0 = 0 at X
    change B.1 2 0 = 0 at Y
    simp [minor,X,Y]
  let D := (B.1 0 0)^2 + (B.1 2 0)^2
  have hD : 0 < D := by
    have h := Complex.normSq_pos.mpr hz
    simpa [D,Complex.normSq_apply,z,pow_two] using h
  let s := minor B.1 / D
  let h := (B.1 0 0 * B.1 0 2 + B.1 2 0 * B.1 2 2)/D
  have hs : s ≠ 0 := div_ne_zero (minor_ne B) hD.ne'
  have ht : height (positive B) (Real.log |s|) = s := by
    rw [height, Real.exp_log (abs_pos.mpr hs)]
    by_cases H : 0 < minor B.1
    · simp [positive,H]
      exact (div_pos H hD : 0 < s).le
    · have hh : s < 0 := div_neg_of_neg_of_pos (lt_of_le_of_ne (le_of_not_gt H) (minor_ne B)) hD
      simp [positive,H,abs_of_neg hh]
  refine ⟨(Complex.log z,h,Real.log |s|,free B.1), Subtype.ext ?_⟩
  change frame (positive B) _ = B.1
  simp only [frame, Complex.exp_log hz, ht]
  change block _ _ (B.1 0 0*h-B.1 2 0*s) (B.1 2 0*h+B.1 0 0*s) _ = _
  have hc : B.1 0 0*h-B.1 2 0*s = B.1 0 2 := by
    dsimp only [h,s,minor]
    field_simp [hD.ne']
    dsimp [D]
    ring
  have hd : B.1 2 0*h+B.1 0 0*s = B.1 2 2 := by
    dsimp only [h,s,minor]
    field_simp [hD.ne']
    dsimp [D]
    ring
  rw [hc,hd]
  exact recover B.2.1

theorem two_components : Nat.card (ConnectedComponents Space) = 2 := by
  let f := positive_continuous.connectedComponentsLift
  let g (s : Bool) := ConnectedComponents.mk (chart s 0)
  have e : ConnectedComponents Space ≃ Bool := {
    toFun := f
    invFun := g
    right_inv := fun s => positive_chart s 0
    left_inv := by
      intro c
      obtain ⟨B,rfl⟩ := ConnectedComponents.surjective_coe c
      change ConnectedComponents.mk (chart (positive B) 0) = ConnectedComponents.mk B
      obtain ⟨p,hp⟩ := chart_covers B
      conv_rhs => rw [← hp]
      exact congrArg (chart_continuous (positive B)).connectedComponentsMap
        (Subsingleton.elim (ConnectedComponents.mk (0 : Param)) (ConnectedComponents.mk p)) }
  rw [Nat.card_congr e]
  simp

end FelixNilpotent

open OMA.S_mo_307217

namespace FelixNilpotentOrbit

private abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

private theorem commutes_of_mem {B : Mat} (h : B ∈ S 0 0) : A 0 0 * B = B * A 0 0 := by
  simp [S, A, funext_iff, Fin.forall_fin_succ, Matrix.col_apply,
    Matrix.mul_apply, Fin.sum_univ_four, Pi.single_apply] at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A, Matrix.mul_apply, Fin.sum_univ_four, Pi.single_apply] <;> grind

theorem orbit_eq_singleton :
    (fun B : Mat => B⁻¹ * A 0 0 * B) ''
      (S 0 0 ∩ {B : Mat | B.det ≠ 0}) = {A 0 0} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨B, ⟨hS, hdet⟩, rfl⟩
    change B⁻¹ * A 0 0 * B = A 0 0
    rw [mul_assoc, commutes_of_mem hS, Matrix.nonsing_inv_mul_cancel_left B _ (isUnit_iff_ne_zero.mpr hdet)]
  · rintro _ (rfl : _ = _)
    refine ⟨1, ⟨?_, by simp⟩, by simp⟩
    simp [S, Matrix.col, funext_iff]

end FelixNilpotentOrbit

namespace FelixNilpotentOrbit
open OMA.S_mo_307217

theorem complete :
    Nat.card (ConnectedComponents ↥(S 0 0 ∩ {B : Matrix (Fin 4) (Fin 4) ℝ | B.det ≠ 0})) = 2 ∧
    IsConnected ((fun B : Matrix (Fin 4) (Fin 4) ℝ => B⁻¹ * A 0 0 * B) ''
      (S 0 0 ∩ {B | B.det ≠ 0})) := by
  refine ⟨FelixNilpotent.two_components, ?_⟩
  rw [orbit_eq_singleton]
  exact isConnected_singleton

end FelixNilpotentOrbit

#print axioms FelixNilpotentOrbit.complete
