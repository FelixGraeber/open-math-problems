import OMAStatements.S_mo_503280
open Finset
open scoped Classical
namespace FelixQR
open OMA.S_mo_503280

noncomputable def event (n k : ℕ) (a : Origin) : Finset (Pixel n → Bool) :=
  univ.filter (fun c => ∀ p, contains k a p → c p = a.2)

lemma union_event {n k : ℕ} (hk : 0<k) :
    (positions n k).biUnion (event n k) = univ.filter (fun c => HasSquare n c k) := by
  ext c
  simp only [mem_biUnion, event, mem_filter, mem_univ, true_and, positions,
    mem_product, mem_range]
  constructor
  · rintro ⟨⟨⟨x,y⟩,b⟩, ⟨_, hx,hy⟩, hc⟩
    exact ⟨hk,x,y,hx,hy,b,fun p h₁ h₂ h₃ h₄ => hc p ⟨h₁,h₂,h₃,h₄⟩⟩
  · rintro ⟨_,x,y,hx,hy,b,hc⟩
    exact ⟨((x,y),b), ⟨⟨⟨by change x < n+1; omega, by change y < n+1; omega⟩, by simp⟩,hx,hy⟩,fun p h =>
      hc p h.1 h.2.1 h.2.2.1 h.2.2.2⟩

lemma intersection_event {n k : ℕ} (t : Finset Origin) (h : t.Nonempty) :
    t.inf' h (event n k) = Fintype.piFinset (choices (n:=n) k t) := by
  ext c
  simp only [Finset.mem_inf', event, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, choices]
  constructor
  · intro H p a ha
    exact H a ha p
  · intro H a ha p
    exact H p a ha

lemma count_eq {n k : ℕ} (hk : 0<k) :
    ((univ.filter (fun c : Pixel n → Bool => HasSquare n c k)).card : ℤ) = countFormula n k := by
  rw [← union_event hk, inclusion_exclusion_card_biUnion, countFormula]
  apply Finset.sum_congr rfl
  intro t _
  rw [intersection_event, Fintype.card_piFinset, Nat.cast_prod]

lemma square_le {n m : ℕ} {c : Pixel n → Bool} (h : HasSquare n c m) : m ≤ n := by
  rcases h with ⟨_,x,y,hx,_,_⟩
  omega

lemma has_of_le {n m k : ℕ} {c : Pixel n → Bool} (hk : 0<k) (hkm : k ≤ m)
    (h : HasSquare n c m) : HasSquare n c k := by
  rcases h with ⟨_,x,y,hx,hy,b,hb⟩
  exact ⟨hk,x,y,by omega,by omega,b,fun p h₁ h₂ h₃ h₄ =>
    hb p h₁ (by omega) h₃ (by omega)⟩

lemma max_spec (n : ℕ) (c : Pixel n → Bool) : M n c ≤ n ∧
    ∀ k : ℕ, 0<k → (k ≤ M n c ↔ HasSquare n c k) := by
  let s : Set ℕ := {k | HasSquare n c k}
  have sub : s ⊆ Set.Iic n := fun _ h => square_le h
  have hfin : s.Finite := Set.finite_Iic n |>.subset sub
  change sSup s ≤ n ∧ ∀ k, 0<k → (k ≤ sSup s ↔ k∈s)
  by_cases h : s.Nonempty
  · have hm := h.csSup_mem hfin
    exact ⟨sub hm, fun _ hk => ⟨fun hkm => has_of_le hk hkm hm, le_csSup hfin.bddAbove⟩⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    simp
    omega

lemma layer (n : ℕ) (c : Pixel n → Bool) :
    (M n c : ℝ) = ∑ j ∈ range n, if HasSquare n c (j+1) then (1:ℝ) else 0 := by
  obtain ⟨hm,he⟩ := max_spec n c
  have H : (range n).filter (fun j => HasSquare n c (j+1)) = range (M n c) := by
    ext j
    simp only [mem_filter, mem_range, ← he (j+1) (by omega)]
    omega
  rw [← sum_filter, H]
  simp

theorem answer (n : ℕ) : E n = meanFormula n := by
  unfold E meanFormula
  congr 1
  simp_rw [layer n]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← sum_filter, sum_const, nsmul_one, ← count_eq (n:=n) (k:=j+1) (by omega)]
  norm_cast

end FelixQR

theorem OMA.solution : type_of% @OMA.S_mo_503280.main :=
  ⟨fun _ _ hk => FelixQR.count_eq hk, FelixQR.answer⟩
