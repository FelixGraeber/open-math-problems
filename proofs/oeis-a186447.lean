import OMAStatements.S_oeis_a186447

/-!
The binary word of length 38 whose only ones are at offsets 2, 9, 16, 23,
30 and 37 cannot occur. In any attempted occurrence, one of its six blocks
001 starts at an index v with v+1 divisible by 6. The two applications of
the recurrence at v+1 and v+2 both follow a zero. Their inputs are identical
because the floor quotients by 2 and by 3 agree. Their output bits must
therefore agree, contradicting the last two bits of 001.
-/

namespace OMA.Word186447
open OMA.S_oeis_a186447

private lemma table_length (n : ℕ) : (tbl n).length = n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tbl, ih]

private lemma extended (m i : ℕ) (hi : i < m+2) :
    (tbl (m+1)).getD i false = (tbl m).getD i false := by
  have hh : i < (tbl m).length := by rwa [table_length]
  simp [tbl, List.getD_eq_getElem?_getD, List.getElem?_append, hh]

private lemma stable {m n : ℕ} (hm : m ≤ n) (i : ℕ) (hi : i < m+2) :
    (tbl n).getD i false = (tbl m).getD i false := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => rfl
  | succ d ih => exact (extended (m+d) i (by omega)).trans (ih (by omega))

private lemma read_table (m i : ℕ) (hi : i < m+2) : (tbl m).getD i false = a i := by
  rcases le_total i m with h|h
  · exact stable h i (by omega)
  · exact (stable h i hi).symm

private lemma after_zero (n : ℕ) (hz : a (n+1) = false) :
    a (n+2) = xor (a ((n+2)/3)) (a ((n+2)/2)) := by
  rw [← read_table (n+1) (n+2) (by omega)]
  have here : (tbl (n+1)).getD (n+2) false = step (n+2) (tbl n) := by
    simp [tbl, List.getD_eq_getElem?_getD, table_length]
  rw [here]
  simp only [step, show n+2-1=n+1 by omega, read_table n (n+1) (by omega), hz, Bool.false_eq_true,
    if_false, Nat.add_zero, read_table n ((n+2)/3) (by omega), read_table n ((n+2)/2) (by omega)]

private lemma aligned (v : ℕ) (hm : (v+1)%6=0)
    (h0 : a v = false) (h1 : a (v+1) = false) : a (v+2) = false := by
  have hv : 1 ≤ v := by omega
  have hx := after_zero (v-1) (by simpa [Nat.sub_add_cancel hv] using h0)
  rw [show v-1+2=v+1 by omega] at hx
  have h2 := after_zero v h1
  rw [show (v+2)/3=(v+1)/3 by omega, show (v+2)/2=(v+1)/2 by omega] at h2
  exact h2.trans (hx.symm.trans h1)

def forbiddenWord : List Bool :=
  List.ofFn (fun j : Fin 38 => decide (j.val % 7 = 2))

theorem forbiddenWord_never_occurs (i : ℕ) :
    ¬ ∀ j : Fin forbiddenWord.length, a (i + j.val) = forbiddenWord.get j := by
  intro hi
  let j := 5 - i % 6
  have hj : j ≤ 5 := by dsimp [j]; omega
  have hh : (i + 7*j + 1)%6=0 := by dsimp [j]; omega
  have obs (s : ℕ) (hs : s < 38) :
      OMA.S_oeis_a186447.a (i+s) = decide (s%7=2) := by
    have := hi (⟨s, by simpa [forbiddenWord] using hs⟩ : Fin forbiddenWord.length)
    simpa only [forbiddenWord, List.get_ofFn, Fin.val_cast] using this
  have h0 : OMA.S_oeis_a186447.a (i+7*j) = false := by simpa using obs (7*j) (by omega)
  have h1 : OMA.S_oeis_a186447.a (i+7*j+1) = false := by
    simpa [Nat.add_assoc, Nat.add_mod] using obs (7*j+1) (by omega)
  have h2 : OMA.S_oeis_a186447.a (i+7*j+2) = true := by
    simpa [Nat.add_assoc, Nat.add_mod] using obs (7*j+2) (by omega)
  have := aligned (i+7*j) hh h0 h1
  simp_all

end OMA.Word186447

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a186447.main) := by
  intro h
  obtain ⟨i, hi⟩ := (h OMA.Word186447.forbiddenWord).nonempty
  exact OMA.Word186447.forbiddenWord_never_occurs i hi
