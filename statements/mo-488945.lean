import Mathlib

/-!
# Pointwise Littlewood–Paley estimate for the Japanese bracket

Gâteau-Gallois asks whether multiplication by ⟨z⟩^α obeys a pointwise estimate
on dyadic frequency blocks, including at arbitrarily high frequencies.
Source: https://mathoverflow.net/questions/488945

A block with Schwartz Fourier symbol m acts by convolution with its inverse
Fourier transform. Taking m supported on the dyadic annulus gives the usual
smooth Littlewood–Paley block. The result applies to every nonzero Schwartz
symbol, so it applies in particular to every nonzero such dyadic block.
The functions violating the estimate can be taken smooth and compactly supported.
-/
open MeasureTheory FourierTransform
open scoped SchwartzMap
noncomputable section
namespace OMA.S_mo_488945

abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin (d+1))

def bracket {d : ℕ} (a : ℝ) (z : V d) : ℝ := Real.sqrt (1+‖z‖^2) ^ a

def block {d : ℕ} (m : 𝓢(V d,ℂ)) (f : V d → ℂ) (x : V d) : ℂ :=
  ∫ y, (𝓕⁻ m : 𝓢(V d,ℂ)) y * f (x-y)

/-- Every scale and every proposed pointwise bound fail for positive bracket powers. -/
theorem main : ∀ (d j : ℕ) (a : ℝ), 0 < a → ∀ m : 𝓢(V d,ℂ), m ≠ 0 →
    ∀ C : ℝ, 0 ≤ C → ∃ f : 𝓢(V d,ℂ), HasCompactSupport (f : V d → ℂ) ∧ ∃ x : V d,
    C*(2:ℝ)^((j:ℝ)*a)*‖block m f x‖ <
      ‖block m (fun z => (bracket a z : ℂ)*f z) x‖ := by sorry

end OMA.S_mo_488945
