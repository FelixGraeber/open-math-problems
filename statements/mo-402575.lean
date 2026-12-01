import Mathlib

/-!
# Sharp upper bound for the sum of the inverse Gaussian kernel matrix

Source: https://mathoverflow.net/questions/402575
For fixed size the exact supremum is n for every positive bandwidth. No
finite bound works for all sizes. The upper bound extends to sites in every
finite Euclidean dimension. The two-site version on upstream main is due to
Genbox. This separately checked statement gives the full original question.
The underlying Schur-square inequality is due to Vybíral (2020). See also
A. Khare, doi:10.1090/proc/15555, and Derek's separated-sites example in
the comments on the source.
-/

namespace OMA.S_mo_402575
open Matrix Set
noncomputable section

def kernel {n : ℕ} (σ : ℝ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => Real.exp (-((x i - x j)^2) / (2 * σ^2))

def total {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, A i j

def values (n : ℕ) (σ : ℝ) : Set ℝ :=
  {s | ∃ x : Fin n → ℝ, (kernel σ x).det ≠ 0 ∧ total (kernel σ x)⁻¹ = s}

def multiKernel {n d : ℕ} (σ : ℝ) (x : Fin n → Fin d → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => Real.exp (-(∑ k, (x i k - x j k)^2) / (2 * σ^2))

theorem main : ∀ σ : ℝ, 0 < σ →
    (∀ n : ℕ, IsLUB (values n σ) (n : ℝ)) ∧
    (∀ b : ℝ, ∃ (n : ℕ) (x : Fin n → ℝ),
      (kernel σ x).det ≠ 0 ∧ b < total (kernel σ x)⁻¹) ∧
    (∀ (n d : ℕ) (x : Fin n → Fin d → ℝ),
      (multiKernel σ x).det ≠ 0 → total (multiKernel σ x)⁻¹ ≤ (n : ℝ)) := by
  sorry

end
end OMA.S_mo_402575
