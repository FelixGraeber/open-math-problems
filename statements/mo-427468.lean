import Mathlib

/-!
# Expected orthogonal contributions of normalized harmonic Gaussian vectors

Yaroslav Bulatov asks how the expected squared Gram–Schmidt residual changes
with the rank when the covariance eigenvalues are 1, 1/2, ..., 1/d.
Here m counts preceding vectors, each coordinate of the unscaled sample is
an independent real standard Gaussian, and the next vector is normalized
before its orthogonal residual is taken.

The theorem determines this expectation in every finite dimension and at
every rank. The endpoints are exact. Every intermediate value is trapped in
explicit finite intervals whose widths tend to zero. Both endpoints are
computed from rational polynomials and positive square roots; neither requires
a further expectation, integral, limit, or optimization to evaluate at a fixed
truncation K. The Gram determinant ratio yields the finite polynomials.
Gaussian tilting evaluates each term by the elementary Gaussian moment
recurrence. Separate asymptotic descriptions are outside this statement.

Source: https://mathoverflow.net/questions/427468
Formalized with AI assistance for Felix Graeber.
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Polynomial
open scoped Topology NNReal
namespace OMA.S_mo_427468

abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev Samples (d m : ℕ) := Fin (m+1) × Fin d → ℝ

def sampleLaw (d m : ℕ) : Measure (Samples d m) :=
  Measure.pi fun _ => gaussianReal 0 1

def column {d m : ℕ} (g : Samples d m) (i : Fin (m+1)) : Ambient d :=
  WithLp.toLp 2 (fun j : Fin d => g (i,j) / Real.sqrt ((j.val:ℝ)+1))

def spanBefore {d m : ℕ} (g : Samples d m) : Submodule ℝ (Ambient d) :=
  Submodule.span ℝ (Set.range (fun i : Fin m => column g i.castSucc))

def meanResidual (d m : ℕ) : ℝ :=
  ∫ g, let v := column g (Fin.last m)
       let x := ‖v‖⁻¹ • v
       ‖x - (spanBefore g).starProjection x‖^2 ∂sampleLaw d m

def momentPoly (v : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | k+1 => (momentPoly v k).derivative + C v * X * momentPoly v k

def tiltVar (a : ℕ) : ℝ≥0 := ⟨(1+2*(a:ℝ))⁻¹, by positivity⟩

def momentValue (a k : ℕ) : ℝ := √(tiltVar a : ℝ) * (momentPoly (tiltVar a) k).eval 0

def polyValue {ι : Type*} [Fintype ι] (a : ℕ) (p : MvPolynomial ι ℚ) : ℝ :=
  ∑ s ∈ p.support, ((p.coeff s : ℚ) : ℝ) * ∏ i, momentValue a (s i)

def polySeriesValue {ι : Type*} [Fintype ι] (b : ℕ) (P : (MvPolynomial ι ℚ)[X]) : ℝ :=
  ∑ t ∈ P.support, polyValue (b*t) (P.coeff t)

def lowerPoly {ι : Type*} (p q : MvPolynomial ι ℚ) (K : ℕ) : (MvPolynomial ι ℚ)[X] :=
  (C p * X) * ∑ k ∈ Finset.range K, (1 - C q * X)^k

def errorPoly {ι : Type*} (q : MvPolynomial ι ℚ) (K : ℕ) : (MvPolynomial ι ℚ)[X] :=
  (1 - C q * X)^K

def entryPoly {d m : ℕ} (i j : Fin (m+1)) :
    MvPolynomial (Fin (m+1) × Fin d) ℚ :=
  ∑ k : Fin d, MvPolynomial.C (1 / ((k.val : ℚ) + 1)) *
    MvPolynomial.X (i,k) * MvPolynomial.X (j,k)

def subGramPoly {d m k : ℕ} (p : Fin k → Fin (m+1)) :
    Matrix (Fin k) (Fin k) (MvPolynomial (Fin (m+1) × Fin d) ℚ) :=
  Matrix.of fun i j => entryPoly (p i) (p j)

def numPoly (d m : ℕ) : MvPolynomial (Fin (m+1) × Fin d) ℚ :=
  (subGramPoly id).det

def denPoly (d m : ℕ) : MvPolynomial (Fin (m+1) × Fin d) ℚ :=
  (subGramPoly Fin.castSucc).det * entryPoly (Fin.last m) (Fin.last m)

def lowerValue (d m K : ℕ) : ℝ :=
  polySeriesValue (m+1) (lowerPoly (numPoly d m) (denPoly d m) K)

def errorValue (d m K : ℕ) : ℝ :=
  polySeriesValue (m+1) (errorPoly (denPoly d m) K)

theorem main :
    (∀ d : ℕ, 0 < d → meanResidual d 0 = 1) ∧
    (∀ d m : ℕ, d ≤ m → meanResidual d m = 0) ∧
    (∀ d : ℕ, Antitone (meanResidual d)) ∧
    ∀ d m : ℕ, m < d →
      (∀ K : ℕ, lowerValue d m K ≤ meanResidual d m ∧
        meanResidual d m ≤ lowerValue d m K + errorValue d m K) ∧
      Tendsto (errorValue d m) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_427468
