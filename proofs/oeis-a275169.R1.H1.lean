import OMAReductions.R_oeis_a275169_R1

-- Credit: @FelixGraeber
/-!
The exception count and the largest entry below the cutoff were reported by Zhi-Wei Sun
(OEIS A275169). We formalize this finite calculation using the shifted bitset sumset
proposed in the reduction by @perturbedmuffin. The kernel checks the complete exception
mask and its 174-element cardinality. The unrestricted tail remains a separate step.
-/

namespace CubicSquareExceptions

/-- Shift a bit vector through all values f(i), i < k, taking the union. -/
private def shifts (seed : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => shifts seed f k ||| (seed <<< f k)

private theorem shifts_bit (seed : ℕ) (f : ℕ → ℕ) (k n : ℕ) :
    (shifts seed f k).testBit n = true ↔
      ∃ i < k, ∃ m, seed.testBit m = true ∧ n = f i + m := by
  induction k with
  | zero => simp [shifts]
  | succ k ih =>
    simp only [shifts, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨i, hi, m, hm, he⟩ | ⟨hle, hbit⟩)
      · exact ⟨i, by omega, m, hm, he⟩
      · exact ⟨k, by omega, n - f k, hbit, by omega⟩
    · rintro ⟨i, hi, m, hm, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact Or.inl ⟨_, hi, _, hm, rfl⟩
      · exact Or.inr ⟨by omega, by simpa using hm⟩

private def represented : ℕ :=
  shifts (shifts (shifts 1 (fun z => z^2) 613) (fun y => 2*y^2) 434) (fun x => x^3) 73

private theorem represented_iff (n : ℕ) (hn : n ≤ 375565) :
    represented.testBit n = true ↔ ∃ x y z : ℕ, n = x^3 + 2*y^2 + z^2 := by
  simp only [represented, shifts_bit, Nat.testBit_one_eq_true_iff_self_eq_zero]
  constructor
  · rintro ⟨x, _, m, ⟨y, _, k, ⟨z, _, _, rfl, rfl⟩, rfl⟩, rfl⟩
    exact ⟨x, y, z, by ring⟩
  · rintro ⟨x, y, z, h⟩
    have hx : x < 73 := by
      by_contra! h'
      have := Nat.pow_le_pow_left h' 3
      norm_num at this
      omega
    have hy : y < 434 := by
      by_contra! h'
      have := Nat.pow_le_pow_left h' 2
      norm_num at this
      omega
    have hz : z < 613 := by
      by_contra! h'
      have := Nat.pow_le_pow_left h' 2
      norm_num at this
      omega
    exact ⟨x, hx, 2*y^2+z^2, ⟨y, hy, z^2, ⟨z, hz, 0, rfl, by simp⟩, rfl⟩, by simpa [Nat.add_assoc] using h⟩

private def exceptions : List ℕ := [15, 21, 47, 53, 79, 85, 92, 111, 117, 120, 181, 183, 245, 309, 311, 335, 372, 373, 398, 405, 421, 437, 447, 501, 565, 573, 629, 636, 645, 655, 693, 757, 791, 807, 820, 821, 853, 869, 885, 888, 949, 967, 1013, 1045, 1077, 1141, 1205, 1223, 1269, 1271, 1303, 1461, 1555, 1591, 1613, 1653, 2087, 2101, 2255, 2421, 2612, 2631, 2661, 2887, 2959, 3023, 3125, 3303, 3445, 3535, 3557, 3661, 3821, 3836, 3893, 4047, 4207, 4311, 4405, 4495, 4668, 4887, 5053, 5357, 5524, 6159, 6245, 6287, 6439, 6605, 6703, 6735, 7119, 7141, 7439, 7591, 7853, 7951, 8021, 8191, 8231, 8399, 8583, 8709, 8933, 9191, 9365, 9829, 9933, 10074, 10277, 10479, 11549, 11621, 12468, 12517, 13413, 13621, 14799, 15205, 15527, 15959, 16101, 16549, 16679, 17919, 18047, 18381, 18453, 18789, 19237, 19655, 20775, 21477, 22023, 22373, 24375, 27357, 27749, 28415, 31461, 33573, 33791, 35125, 35498, 37199, 48413, 48693, 52157, 53591, 60341, 61599, 67367, 70421, 71573, 72031, 79911, 85877, 87781, 90663, 94053, 105223, 118399, 125607, 154909, 169485, 174693, 183877, 201319, 202805, 243879, 248359, 345311, 375565]

private def mask : List ℕ → ℕ
  | [] => 0
  | n :: ns => (1 <<< n) ||| mask ns

private theorem mask_bit (l : List ℕ) (n : ℕ) : (mask l).testBit n = true ↔ n ∈ l := by
  induction l with
  | nil => simp [mask]
  | cons a l ih =>
    simp only [mask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero, ih, List.mem_cons]
    grind

set_option maxRecDepth 4000 in
private theorem certificate :
    (represented % (1 <<< 375566)) ^^^ (mask exceptions) = (1 <<< 375566) - 1 := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem exc_iff (n : ℕ) :
    n ∈ exceptions ↔ 0 < n ∧ n ≤ 375565 ∧ ¬ ∃ x y z : ℕ, n = x^3 + 2*y^2 + z^2 := by
  have inside : ∀ i ∈ exceptions, 0 < i ∧ i ≤ 375565 := by decide
  by_cases bound : 0 < n ∧ n ≤ 375565
  · have h := congrArg (fun v : ℕ => v.testBit n) certificate
    have lt : n < 375566 := by omega
    simp only [Nat.one_shiftLeft, Nat.testBit_xor, Nat.testBit_mod_two_pow,
      Nat.testBit_two_pow_sub_one, lt, decide_true, Bool.true_and] at h
    rw [← mask_bit, ← represented_iff n bound.2]
    simp only [bound.1, bound.2, true_and]
    cases hr : represented.testBit n <;> cases hm : (mask exceptions).testBit n <;> simp_all
  · exact ⟨fun h => (bound (inside n h)).elim, fun h => (bound ⟨h.1,h.2.1⟩).elim⟩

set_option maxRecDepth 4000 in
theorem result :
    Set.ncard {n : ℕ | 0 < n ∧ n ≤ 375565 ∧ ¬ ∃ x y z : ℕ, n = x ^ 3 + 2 * y ^ 2 + z ^ 2} = 174 ∧
    ¬ ∃ x y z : ℕ, 375565 = x ^ 3 + 2 * y ^ 2 + z ^ 2 := by
  have heq : {n : ℕ | 0 < n ∧ n ≤ 375565 ∧ ¬ ∃ x y z : ℕ, n = x ^ 3 + 2 * y ^ 2 + z ^ 2} =
      (↑exceptions.toFinset : Set ℕ) := by
    ext n
    simpa using (exc_iff n).symm
  constructor
  · rw [heq, Set.ncard_coe_finset]
    decide
  · exact ((exc_iff _).mp (by decide : 375565 ∈ exceptions)).2.2

end CubicSquareExceptions

theorem OMA.solution : OMA.R_oeis_a275169_R1.H1 := CubicSquareExceptions.result
