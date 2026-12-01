import Mathlib

/-!
# No uniform power estimate for all positive Schrödinger–Bessel exponents

Dapao Zhang asks whether the truncated integral admits a power bound in the
spatial variable uniform in time and frequency cutoff for a general exponent
s > 0. At dimension one, s = 1/8 and the fixed point v = 1, every admissible
smooth cutoff gives arbitrarily large values, even if the frequency radius is
required to exceed any prescribed threshold.

Source: https://mathoverflow.net/questions/419683
-/
namespace OMA.S_mo_419683
open MeasureTheory Real
open scoped ContDiff

theorem main : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η →
    (∀ x, η x ∈ Set.Icc (0 : ℝ) 1) → (∀ x, |x| ≤ 1 → η x = 1) →
    (∀ x, 2 ≤ |x| → η x = 0) → ∀ N₀ C : ℝ, ∃ N w : ℝ,
      max 1 N₀ ≤ N ∧ |w| ≤ 1 ∧ C < ‖∫ ξ : ℝ,
        Complex.exp (((2*π*ξ-w*ξ^2 : ℝ) : ℂ)*Complex.I) *
        (η (ξ/N) : ℂ) / (((1+ξ^2)^(1/8 : ℝ) : ℝ) : ℂ)‖ := by
  sorry

end OMA.S_mo_419683
