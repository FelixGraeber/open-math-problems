import OMAStatements.S_mo_238039

namespace WeightedParts
open OMA.S_mo_238039

private theorem split_sum {α β : Type} (xs : List α) (f : α → List β) (g : β → ℕ) :
    ((xs.flatMap f).map g).sum = (xs.map fun x => ((f x).map g).sum).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih]

private theorem scale_sum {α : Type} (c : ℕ) (xs : List α) (f : α → ℕ) :
    (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, Nat.mul_add]

private theorem equality (b m n k : ℕ) : partitionSum b m n k = table b m n k := by
  induction m generalizing n k with
  | zero =>
    simp only [partitionSum, vectors, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero, total, weight, table]
    simp [eq_comm]
  | succ m ih =>
    unfold partitionSum
    rw [vectors, split_sum, table]
    apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    rw [List.map_map]
    simp only [Function.comp_def, total, weight, Nat.add_sub_cancel, List.sum_cons]
    by_cases h : (m+1)*j ≤ n ∧ j ≤ k
    · rw [if_pos h, ← ih]
      unfold partitionSum
      rw [← scale_sum]
      apply congrArg List.sum
      apply List.map_congr_left
      intro v hv
      have test : (m+1)*j + total m v = n ∧ j + v.sum = k ↔
          total m v = n - (m+1)*j ∧ v.sum = k-j := by omega
      simp only [test]
      split <;> simp_all
    · rw [if_neg h]
      have hz (v : List ℕ) : ¬ ((m+1)*j + total m v = n ∧ j + v.sum = k) := by omega
      simp [hz]

end WeightedParts

theorem OMA.solution : type_of% @OMA.S_mo_238039.main := by
  intro n k
  exact WeightedParts.equality k n n k
