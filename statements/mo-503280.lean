import Mathlib

/-!
# Largest monochromatic contiguous square in a random binary grid

Source: https://mathoverflow.net/questions/503280, by Dominic van der Zypen.
For continuity with Pankaj's (@pankajarm) earlier project statement #131014,
the four definitions ConstOn, HasSquare, M and E are reproduced from it.
Pankaj's proof #131030 treats the conditional asymptotic question; the source
comments of Fedor Petrov and RaphaelB4 concern asymptotic estimates.

The primary source question asks for a closed formula for the expected side
length E_n. The two conclusions here give an exact finite signed sum both for
each tail count and for E_n. A placement consists of a lower corner and a
prescribed colour. Each term chooses a nonempty set t of placements. The
factor at a pixel is 2 if no placement covers it, 1 if the colour is fixed
consistently, and 0 if both colours are required. Thus the right hand sides
use positions and overlap geometry only, without iterating over grid
colourings or invoking probabilities. The range n indexes sizes 1 through n.
-/

namespace OMA.S_mo_503280

/-- `c` is constant on the `k x k` block with 0-based lower corner `(x, y)`. -/
def ConstOn (n : ℕ) (c : Fin n × Fin n → Bool) (x y k : ℕ) : Prop :=
  ∃ b : Bool, ∀ p : Fin n × Fin n,
    x ≤ (p.1 : ℕ) → (p.1 : ℕ) < x + k → y ≤ (p.2 : ℕ) → (p.2 : ℕ) < y + k → c p = b

/-- `c` has a `k`-square: `1 ≤ k` and `c` is constant on some `k x k` block inside the grid. -/
def HasSquare (n : ℕ) (c : Fin n × Fin n → Bool) (k : ℕ) : Prop :=
  1 ≤ k ∧ ∃ x y : ℕ, x + k ≤ n ∧ y + k ≤ n ∧ ConstOn n c x y k

/-- `M(c)`: the largest `k` such that `c` has a `k`-square. -/
noncomputable def M (n : ℕ) (c : Fin n × Fin n → Bool) : ℕ := sSup {k | HasSquare n c k}

/-- `E_n`: the average of `M(c)` over all colourings of the `n x n` grid. -/
noncomputable def E (n : ℕ) : ℝ := (∑ c : Fin n × Fin n → Bool, (M n c : ℝ)) / 2 ^ (n ^ 2)


open Finset
open scoped Classical

abbrev Origin := (ℕ × ℕ) × Bool
abbrev Pixel (n : ℕ) := Fin n × Fin n

def contains {n : ℕ} (k : ℕ) (a : Origin) (p : Pixel n) : Prop :=
  a.1.1 ≤ p.1.val ∧ p.1.val < a.1.1+k ∧ a.1.2 ≤ p.2.val ∧ p.2.val < a.1.2+k

noncomputable def positions (n k : ℕ) : Finset Origin :=
  (((range (n+1)) ×ˢ (range (n+1))) ×ˢ univ).filter
    (fun a => a.1.1+k ≤ n ∧ a.1.2+k ≤ n)

noncomputable def choices {n : ℕ} (k : ℕ) (t : Finset Origin) (p : Pixel n) : Finset Bool :=
  univ.filter (fun b => ∀ a ∈ t, contains k a p → b = a.2)

noncomputable def countFormula (n k : ℕ) : ℤ :=
  ∑ t : ((positions n k).powerset.filter (·.Nonempty)),
    (-1 : ℤ)^(t.1.card + 1) * ∏ p : Pixel n, ((choices k t.1 p).card : ℤ)

noncomputable def meanFormula (n : ℕ) : ℝ :=
  (∑ j ∈ range n, (countFormula n (j+1) : ℝ)) / 2^(n^2)

theorem main :
    (∀ n k : ℕ, 0 < k →
      (((univ.filter (fun c : Pixel n → Bool => HasSquare n c k)).card : ℤ) = countFormula n k)) ∧
    (∀ n : ℕ, E n = meanFormula n) := by
  sorry

end OMA.S_mo_503280
