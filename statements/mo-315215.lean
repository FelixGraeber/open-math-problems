import Mathlib

/-!
# Does the off-diagonal Frobenius objective attain its minimum?

Source: https://mathoverflow.net/questions/315215
Credit: @FelixGraeber

Jiro asks for an invertible simultaneous change of basis minimizing the sum of the
two off-diagonal Frobenius norms, for noncommuting nonnormal complex matrices.
The assertion below is the existence presupposed by that request. The earlier
formalization by @Genbox proves that simultaneous similarity preserves commutation.
-/

namespace OMA.S_mo_315215

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

noncomputable def offFrob {n : ℕ} (A : Mat n) : ℝ :=
  Real.sqrt (∑ i, ∑ j, if i = j then 0 else ‖A i j‖ ^ 2)

noncomputable def objective {n : ℕ} (A B : Mat n) (U : (Mat n)ˣ) : ℝ :=
  offFrob ((U : Mat n) * A * ((U⁻¹ : (Mat n)ˣ) : Mat n)) + offFrob ((U : Mat n) * B * ((U⁻¹ : (Mat n)ˣ) : Mat n))

theorem main : ∀ (n : ℕ) (A B : Mat n),
    A * A.conjTranspose ≠ A.conjTranspose * A →
    B * B.conjTranspose ≠ B.conjTranspose * B → A * B ≠ B * A →
    ∃ U : (Mat n)ˣ, ∀ V : (Mat n)ˣ, objective A B U ≤ objective A B V := by
  sorry

end OMA.S_mo_315215
