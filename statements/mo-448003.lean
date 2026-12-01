import Mathlib

/-!
# Distinct local maximum values of a Hermitian pencil

Source: https://mathoverflow.net/questions/448003
The question asks whether a pencil of n-by-n Hermitian matrices can have
more than n distinct numerical local maximum values. The coefficients are
real. We restrict them to the Euclidean unit sphere, which represents real
projective space up to antipodes. For a Hermitian matrix the spectral norm is
the largest absolute value of its real eigenvalues. This translation counts
heights; the separate proposal in project PR #108182 counts projective points.
The real or complex case suffices for a counterexample.
-/

namespace OMA.S_mo_448003

def UnitCoeff {r : ℕ} (x : Fin r → ℝ) : Prop := ∑ i, x i ^ 2 = 1

noncomputable def EigenAt {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}
    (A : Fin r → Matrix (Fin n) (Fin n) 𝕜) (x : Fin r → ℝ) (ev : ℝ) : Prop :=
  ((∑ i, (x i : 𝕜) • A i) - (ev : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜)).det = 0

/-- A spectral-norm height attained by the pencil which bounds all spectral
norms on a relative neighborhood of its coefficient vector on the sphere. -/
def LocalHeight {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}
    (A : Fin r → Matrix (Fin n) (Fin n) 𝕜) (m : ℝ) : Prop :=
  ∃ (x : Fin r → ℝ) (ev : ℝ), UnitCoeff x ∧ EigenAt A x ev ∧ |ev| = m ∧
    ∃ U : Set (Fin r → ℝ), IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, UnitCoeff y → ∀ z : ℝ, EigenAt A y z → |z| ≤ m

theorem main : ∀ (𝕜 : Type) [RCLike 𝕜] (n r : ℕ), 0 < n → 0 < r →
    ∀ A : Fin r → Matrix (Fin n) (Fin n) 𝕜, (∀ i, (A i).IsHermitian) →
    (Set.ofPred (LocalHeight A)).encard ≤ n := by
  sorry

end OMA.S_mo_448003
