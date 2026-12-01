import Mathlib

namespace A344409Certificate

/-- The two consecutive Fibonacci residues over the common modulus 90. -/
def fibPair : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n + 1 => let (a, b) := fibPair n
             (b, (a + b) % 90)

theorem fibPair_eq (n : ℕ) : fibPair n = (Nat.fib n % 90, Nat.fib (n + 1) % 90) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fibPair, ih, Nat.fib_add_two]
    rw [← Nat.add_mod]

theorem least_scalar_power :
    90 ∣ Nat.fib 60 ∧ ∀ n : ℕ, 0 < n → n < 60 → ¬ 45 ∣ Nat.fib n := by
  have h₁ : (fibPair 60).1 = 0 := by decide +kernel
  have h₂ : ∀ i : Fin 59, (fibPair (i.val + 1)).1 % 45 ≠ 0 := by decide +kernel
  constructor
  · rw [fibPair_eq] at h₁
    exact Nat.dvd_of_mod_eq_zero h₁
  · intro n hn hlt hd
    have hi := h₂ ⟨n - 1, by omega⟩
    rw [show n - 1 + 1 = n by omega, fibPair_eq] at hi
    change (Nat.fib n % 90) % 45 ≠ 0 at hi
    rw [Nat.mod_mod_of_dvd _ (show 45 ∣ 90 by decide)] at hi
    exact hi (Nat.mod_eq_zero_of_dvd hd)

theorem integer_certificate :
    40500 = 5 * 90^2 ∧ 10125 = 5 * 45^2 ∧ 40500 / 4 = 10125 ∧
      40500 = 2^2 * 3^4 * 5^3 ∧ ¬ 5^4 ∣ 40500 :=
  by decide +kernel

end A344409Certificate
