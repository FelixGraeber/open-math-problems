import OMAReductions.R_oeis_a387731_R1

namespace A387731Independent
open OMA.S_oeis_a387731
open Classical

private lemma candidate (p q : ℕ) (t : List ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hc : Nat.Coprime p q) :
    ∃ k, p < k ∧ ok (p :: q :: t) p q k := by
  let l := p :: q :: t
  let r := p * (l.sum + 1) + 1
  have hrp : Nat.Coprime r p := by
    simp [r, Nat.coprime_mul_left_add_left]
  have hcp : Nat.Coprime (q * r) p := hc.symm.mul_left hrp
  have hlarge : l.sum < q * r := by
    have hr : l.sum + 1 ≤ r := by
      dsimp [r]
      have : l.sum + 1 ≤ p * (l.sum + 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hm : r ≤ q * r := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hpl : p ≤ l.sum := by simp [l]
  refine ⟨q * r, by omega, ?_⟩
  refine ⟨by positivity, ?_, hcp, ?_⟩
  · intro hk
    have hk' : q * r ≤ l.sum := List.le_sum_of_mem hk
    omega
  · simpa [Nat.gcd_mul_left_left] using (show 1 < q by omega)

private lemma next_ok (p q : ℕ) (t : List ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hc : Nat.Coprime p q) :
    ok (p :: q :: t) p q (next (p :: q :: t)) := by
  obtain ⟨k, hkp, hk⟩ := candidate p q t hp hq hc
  simp only [next]
  split
  · rename_i h
    exact (Finset.mem_filter.mp (Finset.max'_mem _ h)).2
  · have hs : {j : ℕ | p < j ∧ ok (p :: q :: t) p q j}.Nonempty := ⟨k, hkp, hk⟩
    exact (Nat.sInf_mem hs).2

private lemma hist_invariant (m : ℕ) :
    ∃ p q t, hist m = p :: q :: t ∧ 2 ≤ p ∧ 2 ≤ q ∧ Nat.Coprime p q := by
  induction m with
  | zero => exact ⟨3, 2, [1], rfl, by omega, by omega, by decide⟩
  | succ m ih =>
    obtain ⟨p, q, t, he, hp, hq, hc⟩ := ih
    have hn := next_ok p q t hp hq hc
    refine ⟨next (p :: q :: t), p, q :: t, ?_, ?_, hp, hn.2.2.1⟩
    · simp [hist, he]
    · have hg := Nat.gcd_le_left q hn.1
      have hg2 := hn.2.2.2
      omega

private lemma hist_next_unused (m : ℕ) : next (hist m) ∉ hist m := by
  obtain ⟨p, q, t, he, hp, hq, hc⟩ := hist_invariant m
  rw [he]
  exact (next_ok p q t hp hq hc).2.1

private lemma a_succ (m : ℕ) : a (m + 4) = next (hist m) := by
  simp [a, hist, show ¬ m + 4 ≤ 3 by omega, show m + 4 - 3 = m + 1 by omega]

private lemma a_mem_hist (m n : ℕ) (hn : 0 < n) (hnm : n ≤ m + 3) :
    a n ∈ hist m := by
  induction m with
  | zero =>
    interval_cases n <;> norm_num [a, hist] at *
  | succ m ih =>
    by_cases he : n = m + 4
    · subst n
      rw [a_succ, hist]
      exact List.mem_cons_self
    · have hh : n ≤ m + 3 := by omega
      exact List.mem_cons_of_mem _ (ih hh)

 theorem injective_positive : ∀ n m, 0 < n → 0 < m → a n = a m → n = m := by
  have ordered : ∀ n m, 0 < n → n < m → a n ≠ a m := by
    intro n m hn hnm he
    by_cases hm : m ≤ 3
    · have hn3 : n ≤ 3 := by omega
      simp only [a, if_pos hm, if_pos hn3] at he
      omega
    · have hm4 : m - 4 + 4 = m := by omega
      have hold := a_mem_hist (m - 4) n hn (by omega)
      rw [he, ← hm4, a_succ] at hold
      exact hist_next_unused (m - 4) hold
  intro n m hn hm he
  rcases lt_trichotomy n m with h | h | h
  · exact False.elim (ordered n m hn h he)
  · exact h
  · exact False.elim (ordered m n hm h he.symm)
end A387731Independent

theorem OMA.solution : OMA.R_oeis_a387731_R1.H2 :=
  A387731Independent.injective_positive
