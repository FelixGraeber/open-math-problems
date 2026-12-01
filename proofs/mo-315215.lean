import OMAStatements.S_mo_315215
import Mathlib

/-!
An invertible diagonal scaling makes two distinct upper-triangular idempotents
arbitrarily close to diagonal at the same time. No change of basis diagonalizes
them together since they do not commute. The original simultaneous-similarity
commutation invariant was formalized separately by @Genbox and others.
-/

open OMA.S_mo_315215

namespace FelixOffDiagonal

private def pencil (z : ℂ) : Mat 2 := !![0, z; 0, 1]
private def scaling (z : ℂ) : Mat 2 := !![z, 0; 0, 1]

private noncomputable def scaleUnit (t : ℝ) (ht : 0 < t) : (Mat 2)ˣ where
  val := scaling (t:ℂ)
  inv := scaling (t:ℂ)⁻¹
  val_inv := by
    have hn : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    ext i j
    fin_cases i <;> fin_cases j <;> simp [scaling, Matrix.mul_apply, Fin.sum_univ_two, hn]
  inv_val := by
    have hn : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    ext i j
    fin_cases i <;> fin_cases j <;> simp [scaling, Matrix.mul_apply, Fin.sum_univ_two, hn]

private theorem conjugate_scale (t : ℝ) (ht : 0<t) (z : ℂ) :
    (scaleUnit t ht : Mat 2) * pencil z * ((scaleUnit t ht)⁻¹ : (Mat 2)ˣ).val =
      pencil (t*z) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scaleUnit, scaling, pencil, Matrix.mul_apply, Fin.sum_univ_two]

private theorem off_pencil (z : ℂ) : offFrob (pencil z) = ‖z‖ := by
  simp [offFrob, pencil, Fin.sum_univ_two]

private theorem off_nonneg {n : ℕ} (A : Mat n) : 0 ≤ offFrob A := Real.sqrt_nonneg _

private theorem off_zero {A : Mat 2} (ha : offFrob A = 0) :
    A 0 1 = 0 ∧ A 1 0 = 0 := by
  have h : ‖A 0 1‖ ^ 2 + ‖A 1 0‖ ^ 2 = 0 := by
    have e := Real.sq_sqrt (add_nonneg (sq_nonneg ‖A 0 1‖) (sq_nonneg ‖A 1 0‖))
    have h₀ : Real.sqrt (‖A 0 1‖ ^ 2 + ‖A 1 0‖ ^ 2) = 0 := by
      simpa [offFrob,Fin.sum_univ_two] using ha
    rw [h₀] at e
    linarith
  constructor <;> apply norm_eq_zero.mp <;> nlinarith [sq_nonneg ‖A 0 1‖,sq_nonneg ‖A 1 0‖]

private theorem eq_of_zero {A B : Mat 2} (U : (Mat 2)ˣ)
    (h : objective A B U = 0) : A * B = B * A := by
  let X := (U : Mat 2) * A * (↑U⁻¹ : Mat 2)
  let Y := (U : Mat 2) * B * (↑U⁻¹ : Mat 2)
  change offFrob X + offFrob Y = 0 at h
  obtain ⟨hx, hy⟩ := add_eq_zero_iff_of_nonneg (off_nonneg X) (off_nonneg Y) |>.mp h
  obtain ⟨hx₁,hx₂⟩ := off_zero hx
  obtain ⟨hy₁,hy₂⟩ := off_zero hy
  have hxy : X*Y = Y*X := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_two,hx₁,hx₂,hy₁,hy₂,mul_comm]
  have he := congrArg (fun T : Mat 2 => (↑U⁻¹ : Mat 2) * T * (U : Mat 2)) hxy
  simpa [X,Y,mul_assoc] using he

private theorem nonnormal (z : ℂ) (hz : z ≠ 0) :
    pencil z * (pencil z).conjTranspose ≠ (pencil z).conjTranspose * pencil z := by
  intro h
  have e := congrArg (fun M : Mat 2 => M 0 1) h
  apply hz
  simpa [pencil,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two] using e

private theorem noncommuting : pencil 1 * pencil (-1) ≠ pencil (-1) * pencil 1 := by
  intro h
  have e := congrArg (fun M : Mat 2 => M 0 1) h
  norm_num [pencil,Matrix.mul_apply,Fin.sum_univ_two] at e

theorem no_minimizer : ¬∃ U : (Mat 2)ˣ, ∀ V : (Mat 2)ˣ,
    objective (pencil 1) (pencil (-1)) U ≤ objective (pencil 1) (pencil (-1)) V := by
  intro ⟨U,hU⟩
  let s := objective (pencil 1) (pencil (-1)) U
  have hs : 0 ≤ s := add_nonneg (off_nonneg _) (off_nonneg _)
  have hs' : 0 < s := hs.lt_of_ne (fun he => noncommuting (eq_of_zero U he.symm))
  have ht : 0 < s/4 := by linarith
  have h := hU (scaleUnit (s/4) ht)
  change s ≤ _ at h
  simp only [objective,conjugate_scale,off_pencil,mul_one,mul_neg, norm_neg,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] at h
  linarith

end FelixOffDiagonal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315215.main) := by
  intro h
  open FelixOffDiagonal in
    exact no_minimizer (h 2 _ _ (nonnormal 1 one_ne_zero)
      (nonnormal (-1) (by norm_num)) noncommuting)
