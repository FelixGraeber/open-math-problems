import Mathlib

/-!
# A nonvanishing annulus integral for matching difference factors

Source: https://mathoverflow.net/questions/312003, by user173856.
The problem uses ordinary complex Lebesgue integration on a bounded annulus
in C^n. A canonical edge (i,j) with i<j represents an unordered pair.
The norm on C^n in the definition of the annulus is Euclidean; product
Lebesgue volume is used on its complex coordinates.

The earlier project statement #133943 and proof #134725 by ember-lab-admin
exhibit a zero of the totalized Lean integral in a nonintegrable case. Here
we characterize exactly which integrands are integrable, and give the strict
sign whenever they are. This distinguishes an actual zero from divergence.
-/

namespace OMA.S_mo_312003
open MeasureTheory Finset
noncomputable section
abbrev Point (n : ℕ) := Fin n → ℂ
abbrev Edge (n : ℕ) := Fin n × Fin n
variable {n : ℕ}

def matching (E : Finset (Edge n)) : Prop :=
  (∀ e∈E, e.1 < e.2) ∧ (∀ e∈E, ∀ f∈E, e≠f → e.1≠f.1 ∧ e.1≠f.2 ∧ e.2≠f.1 ∧ e.2≠f.2)

def integrand (E F : Finset (Edge n)) (z : Point n) : ℂ :=
  (∏ e ∈ E, (z e.1/z e.2 + z e.2/z e.1 - 2)) * ∏ e ∈ F, ((‖z e.1-z e.2‖:ℝ):ℂ)^2

def shell (n : ℕ) : Set (Point n) := {z | 1 < ∑ i, ‖z i‖^2 ∧ ∑ i, ‖z i‖^2 < 4}

theorem main : ∀ (n : ℕ), 0<n → ∀ E F : Finset (Edge n),
    (∀ e∈E, e.1<e.2) → matching F →
    (IntegrableOn (integrand E F) (shell n) volume ↔ matching E) ∧
    (IntegrableOn (integrand E F) (shell n) volume →
      let I := ∫ z in shell n, integrand E F z
      I ≠ 0 ∧ 0 < (((-1:ℂ)^E.card)*I).re ∧ (((-1:ℂ)^E.card)*I).im = 0) := by
  sorry

end
end OMA.S_mo_312003
