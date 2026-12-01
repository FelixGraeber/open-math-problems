import Mathlib

/-!
# Bounded-degree Cayley expanders in which every two-step path lies in a nontrivial square

MathOverflow 335606 asks for expander families with many nontrivial squares.
The construction applies to every finite symmetric identity-free generating
set and every auxiliary finite group of order at least three. The absolute
nonconstant spectral bound is the bound on the normalized walk on mean-zero
functions. The degree is multiplied by the fixed order of the auxiliary group.

Source: https://mathoverflow.net/questions/335606
Formalization: Felix Graeber with AI assistance.
-/
namespace OMA.S_mo_335606

open Finset

noncomputable def walk {G : Type*} [Group G] (S : Finset G) (f : G → ℝ) (x : G) : ℝ :=
  (∑ a ∈ S, f (x * a)) / S.card

def spectralBound {G : Type*} [Group G] [Fintype G] (S : Finset G) (β : ℝ) : Prop :=
  ∀ (lam : ℝ) (f : G → ℝ), (∑ x, f x) = 0 → (∃ x, f x ≠ 0) →
    (∀ x, walk S f x = lam * f x) → |lam| ≤ β

def squares {G : Type*} [Group G] (S : Finset G) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a*b ≠ 1 →
    ∃ c ∈ S, ∃ d ∈ S, a*b = c*d ∧ c ≠ a ∧ c ≠ b

theorem main : ∀ {G K : Type*} [Group G] [Group K] [Fintype G] [Fintype K]
    (S : Finset G) (hid : 1 ∉ S) (hsym : ∀ a ∈ S, a⁻¹ ∈ S)
    (hk : 3 ≤ Fintype.card K) {β : ℝ} (hβ : 0 ≤ β) (hs : spectralBound S β),
    let T := S ×ˢ (univ : Finset K)
    1 ∉ T ∧ (∀ a ∈ T, a⁻¹ ∈ T) ∧ T.card = S.card * Fintype.card K ∧
      spectralBound T β ∧ squares T := by
  sorry

end OMA.S_mo_335606
