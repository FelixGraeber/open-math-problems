import Mathlib

/-!
# Matching coordinates of two extremal eigenvectors of a Hermitian matrix

In jvn99's three-dimensional example the last coordinates have the same modulus
and the first coordinates have the same modulus across the two eigenvectors.
Each individual eigenvector can have different moduli at different coordinates.
This file characterizes the pairwise, cross-vector property used in that example.
Nonzero vectors with matching moduli have equal Euclidean norm, so both can be
normalized by the same scalar. Repeated extremal eigenvalues are allowed.

Source: https://mathoverflow.net/questions/286608
Earlier project PRs #144957 and #144968 concern a different flatness condition.
-/

namespace OMA.S_mo_286608
open Matrix Set
open scoped Matrix ComplexOrder
noncomputable section
variable {n : ℕ}

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Vec (n : ℕ) := Fin n → ℂ

def matched (A : Mat n) (l h : ℝ) : Prop :=
  ∃ v w : Vec n, v ≠ 0 ∧ w ≠ 0 ∧ A *ᵥ v = (l : ℂ) • v ∧
    A *ᵥ w = (h : ℂ) • w ∧ ∀ i, ‖v i‖ = ‖w i‖

def shifted (A : Mat n) (t : ℝ) : Mat n := A - (t : ℂ) • 1

def stacked (A : Mat n) (l h : ℝ) (z : Vec n) :
    Matrix (Fin n ⊕ Fin n) (Fin n) ℂ :=
  fromRows (shifted A l) (shifted A h * diagonal z)

def phaseTest (A : Mat n) (l h : ℝ) : Prop :=
  ∃ z : Vec n, (∀ i, ‖z i‖ = 1) ∧ ((stacked A l h z)ᴴ * stacked A l h z).det = 0

def errorAt (A : Mat n) (l h : ℝ) (z : Fin n → Circle) : ℝ :=
  ‖((stacked A l h fun i => (z i : ℂ))ᴴ * stacked A l h fun i => (z i : ℂ)).det‖

def rootsOfUnityTest (A : Mat n) (l h : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q : Fin n → ℚ, errorAt A l h (fun i => Real.fourierChar (q i : ℝ)) < ε

def border (M : Mat n) (r k : Fin n) : Mat n := M.updateRow r (Pi.single k 1)

def pivot (M : Mat n) (r k : Fin n) : Vec n := (border M r k)⁻¹ *ᵥ Pi.single r 1

def mass (v : Vec n) : ℝ := ∑ i, ‖v i‖

def profile (v : Vec n) : Fin n → ℝ := fun i => ‖v i‖ / mass v

/-- Extremal spectral values are the least and greatest real roots of the
characteristic determinant. The first two equivalences apply to arbitrary
multiplicities. The last test uses a single invertible row replacement per
shifted matrix and requires only matrix arithmetic. -/
theorem main : ∀ (n : ℕ), 2 < n → ∀ (A : Mat n), A.IsHermitian → ∀ l h : ℝ,
    IsLeast {t : ℝ | (shifted A t).det = 0} l →
    IsGreatest {t : ℝ | (shifted A t).det = 0} h →
    (matched A l h ↔ phaseTest A l h) ∧
    (matched A l h ↔ rootsOfUnityTest A l h) ∧
    ∀ r k s j : Fin n,
      (border (shifted A l) r k).det ≠ 0 → (border (shifted A h) s j).det ≠ 0 →
      (matched A l h ↔ profile (pivot (shifted A l) r k) = profile (pivot (shifted A h) s j)) := by
  sorry

end
end OMA.S_mo_286608
