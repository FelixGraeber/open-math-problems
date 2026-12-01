import Mathlib

/-!
# A monomial-coefficient characterization of the n-exceptions

Source: https://mathoverflow.net/questions/286473
Héctor Blandin asks for equations on the monomial coefficients of a homogeneous
symmetric polynomial describing the entire exceptional locus, especially for
degree at least four. He also gives numerical examples from the family p₂p₁^(d−2).
Credit: @zarnab222-dev for the original definitions and power-sum case.
The first conjunct preserves that case. The second gives the complete criterion
using only degree-(d−1) monomial indices. For a symmetric polynomial, the
coefficient at an exponent vector is its monomial-symmetric coefficient indexed
by the decreasing rearrangement of that vector. The last conjunct settles the
parameter range of the family mentioned in the source.

The prior dimension-bound discussion by Christian Remling is acknowledged in
https://mathoverflow.net/questions/204706. The coefficient criterion, family
and Lean verification were contributed by FelixGraeber with AI assistance:
https://github.com/lefttosolve2/open-math-agents/pull/120763#issuecomment-7315814815
-/

namespace OMA.S_mo_286473
open MvPolynomial

/-- The polynomial sum_j x_j d^2 f / dx_j^2. -/
noncomputable def E {n : ℕ} (f : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ j, X j * pderiv j (pderiv j f)

/-- The set A_f of the source. -/
def A {n : ℕ} (f : MvPolynomial (Fin n) ℝ) : Set (MvPolynomial (Fin n) ℝ) :=
  Set.range (fun i => pderiv i f) ∪ {E f}

/-- `f` is a homogeneous symmetric polynomial of degree `d` whose set `A_f` spans a space of dimension `n`. -/
def IsException (n d : ℕ) (f : MvPolynomial (Fin n) ℝ) : Prop :=
  f.IsHomogeneous d ∧ f.IsSymmetric ∧ Module.finrank ℝ (Submodule.span ℝ (A f)) = n

variable {n : ℕ}

abbrev Exponents (n : ℕ) := Fin n →₀ ℕ
abbrev PolynomialN (n : ℕ) := MvPolynomial (Fin n) ℝ

noncomputable def cFirst (f : PolynomialN n) (i : Fin n) (m : Exponents n) : ℝ :=
  coeff (m + Finsupp.single i 1) f * (m i + 1)
noncomputable def cSum (f : PolynomialN n) (m : Exponents n) : ℝ := ∑ i, cFirst f i m
noncomputable def cWeight (f : PolynomialN n) (m : Exponents n) : ℝ := ∑ i, (m i : ℝ)*cFirst f i m

theorem main :
    (∀ n : ℕ, 3 ≤ n → ∀ k : ℕ, 2 ≤ k → IsException n k (psum (Fin n) ℝ k)) ∧
    (∀ n d : ℕ, 2 ≤ n → 2 ≤ d → ∀ f : PolynomialN n, f.IsHomogeneous d → f.IsSymmetric →
      (IsException n d f ↔
        (∀ i j : Fin n, i ≠ j → ∃ m, m.degree = d-1 ∧ cFirst f i m ≠ cFirst f j m) ∧
        (∃ m, m.degree = d-1 ∧ (cSum f m ≠ 0 ∨ cWeight f m ≠ 0)) ∧
        (∀ m t, m.degree = d-1 → t.degree = d-1 →
          cSum f m * cWeight f t = cSum f t * cWeight f m))) ∧
    ∀ n d : ℕ, 2 ≤ n → 3 ≤ d →
      (IsException n d (psum (Fin n) ℝ 2 * (psum (Fin n) ℝ 1)^(d-2)) ↔ n = d+1) := by
  sorry

end OMA.S_mo_286473
