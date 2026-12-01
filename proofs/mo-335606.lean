import OMAStatements.S_mo_335606

namespace FelixBlowup

open Finset OMA.S_mo_335606

private theorem walk_lift {G K : Type*} [Group G] [Group K] [Fintype K]
    (S : Finset G) (f : G × K → ℝ) (x : G × K) :
    walk (S ×ˢ (univ : Finset K)) f x =
      (∑ a ∈ S, ∑ k : K, f (x.1*a,k)) / ((S.card : ℝ) * Fintype.card K) := by
  classical
  simp only [walk, sum_product, card_product, card_univ, Nat.cast_mul]
  congr 1
  apply sum_congr rfl
  intro a _
  exact Equiv.sum_comp (Equiv.mulLeft x.2) (fun k => f (x.1*a,k))

theorem answer : type_of% @OMA.S_mo_335606.main := by
  classical
  intro G K _ _ _ _ S hid hsym hk β hβ hs
  dsimp only
  refine ⟨?_, ?_, by simp, ?_, ?_⟩
  · simpa using hid
  · intro a ha
    exact mem_product.mpr ⟨hsym _ (mem_product.mp ha).1, mem_univ _⟩
  · intro l f hsum hNZ he
    by_cases hl : l = 0
    · simpa [hl] using hβ
    have fiber (x : G) (k : K) : f (x,k) = f (x,1) := by
      apply mul_left_cancel₀ hl
      rw [← he, ← he, walk_lift, walk_lift]
    let g (x : G) := f (x,1)
    have hcard : (Fintype.card K : ℝ) ≠ 0 := by positivity
    apply hs l g
    · rw [Fintype.sum_prod_type] at hsum
      simp only [fiber, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at hsum
      exact (mul_eq_zero.mp hsum).resolve_left hcard
    · obtain ⟨x,hx⟩ := hNZ
      exact ⟨x.1, fun hz => hx ((fiber x.1 x.2).trans hz)⟩
    · intro x
      have h := he (x,1)
      rw [walk_lift] at h
      simp only [fiber, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at h
      change (∑ a ∈ S, f (x*a,1)) / (S.card : ℝ) = _
      convert h using 1
      field_simp
  · intro a ha b hb _
    have cardlt : ({a.2,b.2} : Finset K).card < (univ : Finset K).card := by
      have H := card_insert_le a.2 ({b.2} : Finset K)
      simp only [card_singleton, card_univ] at H ⊢
      omega
    obtain ⟨k,_,hk'⟩ := exists_mem_notMem_of_card_lt_card cardlt
    simp only [mem_insert, mem_singleton, not_or] at hk'
    refine ⟨(a.1,k), mem_product.mpr ⟨(mem_product.mp ha).1,mem_univ _⟩,
      (b.1,k⁻¹*(a.2*b.2)), mem_product.mpr ⟨(mem_product.mp hb).1,mem_univ _⟩,
      ?_, fun h => hk'.1 (congrArg Prod.snd h), fun h => hk'.2 (congrArg Prod.snd h)⟩
    exact Prod.ext rfl (by simp)

end FelixBlowup

theorem OMA.solution : type_of% @OMA.S_mo_335606.main := FelixBlowup.answer
