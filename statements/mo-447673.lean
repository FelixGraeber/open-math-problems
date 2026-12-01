import Mathlib

/-!
# The sharp number of real roots of the two sums of radicals

Source: https://mathoverflow.net/questions/447673/the-number-of-roots-of-the-sum-of-radicals
Credit: @FelixGraeber
Genbox formalized the single-radical endpoint case in the first conjunct. The other
conjuncts cover paired increments and both source functions at arbitrary finite size.
Zeros are distinct and the rays include their endpoints.
-/
namespace OMA.S_mo_447673

/-- Every nonzero coefficient vector has at most n−1 distinct zeros on D.
Every prescribed set of exactly n−1 points in D is its entire zero set
for a suitable nonzero coefficient vector. -/
def SharpRootCount {n : ℕ} (D : ℝ → Prop) (A : ℝ → Fin n → ℝ) : Prop :=
  (∀ k : Fin n → ℝ, k ≠ 0 → ∀ s : Finset ℝ,
    (∀ x ∈ s, D x ∧ (∑ j, k j * A x j) = 0) → s.card < n) ∧
  (∀ s : Finset ℝ, s.card+1 = n → (∀ x ∈ s, D x) →
    ∃ k : Fin n → ℝ, k ≠ 0 ∧ ∀ x, (D x ∧ (∑ j, k j * A x j) = 0) ↔ x ∈ s)

theorem main :
    (∀ a k x : ℝ, k ≠ 0 → a ≤ x → (k * Real.sqrt (x-a) = 0 ↔ x=a)) ∧
    (∀ a b k x : ℝ, a<b → k≠0 → b≤x → k*(Real.sqrt (x-a)-Real.sqrt (x-b)) ≠ 0) ∧
    ∀ (n : ℕ), 2 ≤ n → ∀ a b : Fin n → ℝ, (∀ j, a j < b j) →
      (∀ i j, i<j → b i < a j) →
      SharpRootCount (fun x => ∀ j, a j ≤ x) (fun x j => Real.sqrt (x-a j)) ∧
      SharpRootCount (fun x => ∀ j, b j ≤ x)
        (fun x j => Real.sqrt (x-a j) - Real.sqrt (x-b j)) := by
  sorry

end OMA.S_mo_447673
