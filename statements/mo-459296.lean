import Mathlib

open scoped ComplexOrder

namespace OMA.S_mo_459296

/-- The unnormalized squared Hilbert–Schmidt norm of a commutator. -/
noncomputable def commutatorSq {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ i, ∑ j, Complex.normSq ((A*B-B*A) i j)

/-- A quantitative Golden–Thompson lower bound for all finite complex Hermitian matrices.
The real numbers a,b may attain the least respective eigenvalues. -/
theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) (a b : ℝ),
    A.IsHermitian → B.IsHermitian → (A - (a:ℂ) • 1).PosSemidef →
    (B - (b:ℂ) • 1).PosSemidef →
    Real.exp (a+b) * commutatorSq A B / 24 ≤
      ((NormedSpace.exp A * NormedSpace.exp B).trace -
        (NormedSpace.exp (A+B)).trace).re := by
  sorry

end OMA.S_mo_459296
