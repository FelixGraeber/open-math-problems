import Mathlib

/-!
# Growth of the constants in polynomial approximation

Saúl RM asks for a uniform monomial coefficient bound for all bounded Lipschitz
functions on [0,1] approximated to strict accuracy 1/n.
Source: https://mathoverflow.net/questions/442523

The first assertion supplies an explicit exponential budget at that accuracy.
The second gives an exponential obstruction even with arbitrary polynomial degree.
Real functions below are used only on [0,1], so their behavior elsewhere is free.
For related earlier results see Jackson's theorem and Trefethen's Theorem 2,
https://doi.org/10.1007/s44007-022-00039-6.
-/
open Polynomial Finset Real Set
noncomputable section
namespace OMA.S_mo_442523

def coeffCost (p : ℝ[X]) : ℝ := ∑ j ∈ range (p.natDegree+1), |p.coeff j|
def resolution (N L : ℝ) (n : ℕ) : ℕ := ⌈1024*(L+N)*n⌉₊ + 2
def budget (N L : ℝ) (n : ℕ) : ℝ :=
  let m := resolution N L n
  1+48*(m:ℝ)*(8*m+1)*N*5^(4*m)

/-- Quantitative upper bound for arbitrary Lipschitz data and lower bound for the unit class. -/
theorem main :
    (∀ (N L : ℝ) (n : ℕ), 0 ≤ N → 0 ≤ L → 0 < n → ∀ f : ℝ → ℝ,
      (∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ N) →
      (∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |f x-f y| ≤ L*|x-y|) →
      ∃ p : ℝ[X], (∀ x ∈ Icc (0:ℝ) 1, |p.eval x-f x| < 1/(n:ℝ)) ∧
        coeffCost p < budget N L n) ∧
    ∀ k : ℕ, 1 ≤ k → ∃ f : ℝ → ℝ,
      (∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ 1) ∧
      (∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |f x-f y| ≤ |x-y|) ∧
      ∀ p : ℝ[X], (∀ x ∈ Icc (0:ℝ) 1, |p.eval x-f x| ≤ 1/(4*Real.pi*k)) →
        (2:ℝ)^k/(4*Real.pi*k) ≤ coeffCost p := by sorry

end OMA.S_mo_442523
