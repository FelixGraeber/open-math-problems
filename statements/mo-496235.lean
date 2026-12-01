import Mathlib

/-!
# The Gram derivative and the material Hencky strain

Source: https://mathoverflow.net/questions/496235 (user544899).
The original uses the reference eigenvectors of the right stretch and positive principal stretches.
The spectral formula below is the exponential case of the classical Daleckii–Krein theorem.
Credit: @FelixGraeber for the Lean formalization and application to both questions.
-/
namespace OMA.S_mo_496235
open scoped Matrix Matrix.Norms.Operator
noncomputable section

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

def gram (F : Mat) : Mat := F.transpose * F

def materialC (H : Mat) : Mat := NormedSpace.exp ((2 : ℝ) • H)

def factor (r s : ℝ) : ℝ :=
  if r=s then 2*r^2 else (s^2-r^2)/(Real.log s-Real.log r)

/-- The Gram derivative has an infinitesimal-rotation kernel and maps onto symmetric
increments. In an eigenbasis for material H, the derivative of C is a divided-difference
multiplier, including repeated principal stretches. An orthogonal basis unit is a special
case of the basis change here. -/
theorem main :
    (∀ F : Matˣ, ¬ Function.Injective (fderiv ℝ gram (F : Mat)) ∧
      (∀ V : Mat, fderiv ℝ gram (F : Mat) V = F.val.transpose * V + V.transpose * F.val) ∧
      (∀ V : Mat, fderiv ℝ gram (F : Mat) V = 0 ↔
        ∃ Ω : Mat, Ω.transpose = -Ω ∧ V = Ω * F.val) ∧
      (∀ S : Mat, S.transpose = S → ∃ V : Mat, fderiv ℝ gram (F : Mat) V = S)) ∧
    (∀ (Q : Matˣ) (stretch : Fin 3 → ℝ), (∀ i, 0 < stretch i) →
      let H := Q.val * Matrix.diagonal (fun i => Real.log (stretch i)) * (↑Q⁻¹ : Mat)
      materialC H = Q.val * Matrix.diagonal (fun i => (stretch i)^2) * (↑Q⁻¹ : Mat) ∧
      ∀ V : Mat, fderiv ℝ materialC H V = Q.val *
        Matrix.of (fun i j => factor (stretch i) (stretch j) * ((↑Q⁻¹ : Mat)*V*Q.val) i j) *
        (↑Q⁻¹ : Mat)) ∧
    ∀ r : ℝ, 0 < r → ContinuousAt (factor r) r := by
  sorry

end
end OMA.S_mo_496235
