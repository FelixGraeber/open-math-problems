import OMAStatements.S_mo_83940

/-!
A 28-by-28 block construction using the seven-vertex Paley tournament gives a common
host for every two nonconstant binary matrices. Fixing two marked bits in each matrix
gives a uniform probability lower bound of 1/16, disproving convergence to zero.
Source: Trinh Huynh, MathOverflow 83940 (2011). Statement contributed by ijohanne.
-/

namespace FelixDoubleCover
open OMA.S_mo_83940

abbrev Hub := Fin 7 × Bool × Bool

private def beats (h r : Fin 7) : Bool := decide (r-h = 1 ∨ r-h = 2 ∨ r-h = 4)

private theorem beats_irrefl : ∀ h : Fin 7, beats h h = false := by decide
private theorem beats_asymm : ∀ h r : Fin 7, beats h r = true → beats r h = false := by decide
private theorem common_hub : ∀ r c : Fin 7, ∃ h : Fin 7, beats h r = true ∧ beats h c = true := by decide

private def paste {n : ℕ} (h : Hub) (x : Hub × Fin n) (u : Fin n)
    (hne : x.1 ≠ h) : Fin n ↪ Hub × Fin n where
  toFun i := if i = u then x else (h,i)
  inj' := by
    intro i j hij
    change (if i = u then x else (h,i)) = (if j = u then x else (h,j)) at hij
    split at hij <;> split at hij
    · grind
    · exact (hne (congrArg Prod.fst hij)).elim
    · exact (hne (congrArg Prod.fst hij.symm)).elim
    · exact congrArg Prod.snd hij

private theorem paste_apply {n : ℕ} (h : Hub) (x : Hub × Fin n) (u : Fin n)
    (hne : x.1 ≠ h) (i : Fin n) :
    paste h x u hne i = if i = u then x else (h,i) := rfl

private def host {n : ℕ} (M : Bool → BinaryMatrix n n)
    (u v : Bool → Bool → Fin n) (x y : Hub × Fin n) : Bool :=
  let r := x.1
  let c := y.1
  if r = c then M r.2.1 x.2 y.2
  else if beats r.1 c.1 then M r.2.1 x.2 (v r.2.1 r.2.2)
  else if beats c.1 r.1 then M c.2.1 (u c.2.1 c.2.2) y.2
  else false

private theorem host_covers {n : ℕ} (M : Bool → BinaryMatrix n n)
    (u v : Bool → Bool → Fin n) (mark : ∀ t b, M t (u t b) (v t b) = b)
    (x y : Hub × Fin n) (t : Bool) :
    ∃ (R C : Fin n ↪ Hub × Fin n), x ∈ Set.range R ∧ y ∈ Set.range C ∧
       ∀ i j, host M u v (R i) (C j) = M t i j := by
  let b := host M u v x y
  obtain ⟨d, dx, dy⟩ := common_hub x.1.1 y.1.1
  let h : Hub := (d,t,b)
  have xh : x.1 ≠ h := by
    intro e
    have : x.1.1 = d := congrArg Prod.fst e
    simp [this, beats_irrefl] at dx
  have yh : y.1 ≠ h := by
    intro e
    have : y.1.1 = d := congrArg Prod.fst e
    simp [this, beats_irrefl] at dy
  have xd := beats_asymm _ _ dx
  refine ⟨paste h x (u t b) xh, paste h y (v t b) yh,
    ⟨u t b, by simp [paste_apply]⟩, ⟨v t b, by simp [paste_apply]⟩, ?_⟩
  intro i j
  by_cases hi : i = u t b <;> by_cases hj : j = v t b
  · subst i; subst j
    simpa [paste_apply] using (mark t b).symm
  · subst i
    simp [paste_apply,hj,host,xh,h,dx,xd] 
  · subst j
    simp [paste_apply,hi,host,Ne.symm yh,h,dy]
  · simp [paste_apply,hi,hj,host,h]

theorem host_pair {n : ℕ} (hn : 0 < n) (A B : BinaryMatrix n n)
    (hA : ∀ b : Bool, ∃ i j, A i j = b) (hB : ∀ b : Bool, ∃ i j, B i j = b) :
    (A,B) ∈ smallHostPairs n (784 * n^2) := by
  classical
  let M (t : Bool) := if t then B else A
  have allColors : ∀ t b, ∃ i j, M t i j = b := by
    rintro ⟨⟩ b
    · exact hA b
    · exact hB b
  choose u v mark using allColors
  let e : (Hub × Fin n) ≃ Fin (28*n) := Fintype.equivFinOfCardEq (by simp [Hub])
  let H : BinaryMatrix (28*n) (28*n) := fun x y => host M u v (e.symm x) (e.symm y)
  have hcov (t : Bool) : Covers (M t) H := by
    intro x y
    obtain ⟨R,C,⟨i,hi⟩,⟨j,hj⟩,hc⟩ := host_covers M u v mark (e.symm x) (e.symm y) t
    refine ⟨R.trans e.toEmbedding, C.trans e.toEmbedding, ⟨i,?_⟩, ⟨j,?_⟩, ?_⟩
    · simpa using congrArg e hi
    · simpa using congrArg e hj
    · intro i j
      simpa [H] using hc i j
  exact ⟨28*n,28*n,H,by positivity, by nlinarith, hcov false, hcov true⟩

end FelixDoubleCover

namespace FelixDoubleCover
open OMA.S_mo_83940 Filter Topology

private def fixBits {n : ℕ} (u v : Fin n) (A : BinaryMatrix n n) : BinaryMatrix n n :=
  fun i j => if i = u ∧ j = u then false else if i = u ∧ j = v then true else A i j

private theorem fixBits_colors {n : ℕ} (u v : Fin n) (hne : u ≠ v)
    (A : BinaryMatrix n n) : ∀ b, ∃ i j, fixBits u v A i j = b := by
  rintro ⟨⟩
  · exact ⟨u, u, by simp [fixBits]⟩
  · exact ⟨u, v, by simp [fixBits, Ne.symm hne]⟩

private theorem fixBits_recover {n : ℕ} (u v : Fin n) {A B : BinaryMatrix n n}
    (h : fixBits u v A = fixBits u v B) (h₀ : A u u = B u u)
    (h₁ : A u v = B u v) : A = B := by
  funext i j
  by_cases h0 : i = u ∧ j = u
  · simpa [h0.1,h0.2] using h₀
  by_cases h1 : i = u ∧ j = v
  · simpa [h1.1,h1.2] using h₁
  simpa [fixBits,h0,h1] using congrFun (congrFun h i) j

theorem card_bound (n : ℕ) (hn : 2 ≤ n) :
    Fintype.card (BinaryMatrix n n × BinaryMatrix n n) ≤
    (smallHostPairs n (784 * n^2)).ncard * 16 := by
  classical
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨1, by omega⟩
  have huv : u ≠ v := by intro h; have := congrArg Fin.val h; simp [u,v] at this
  let S := smallHostPairs n (784*n^2)
  let encode (p : BinaryMatrix n n × BinaryMatrix n n) : S × ((Bool × Bool) × (Bool × Bool)) :=
    (⟨(fixBits u v p.1,fixBits u v p.2), host_pair (by omega) _ _
        (fixBits_colors u v huv _) (fixBits_colors u v huv _)⟩,
       ((p.1 u u,p.1 u v),(p.2 u u,p.2 u v)))
  have hi : Function.Injective encode := by
    intro p q h
    apply Prod.ext
    · apply fixBits_recover u v
      · exact congrArg (fun z => z.1.val.1) h
      · exact congrArg (fun z => z.2.1.1) h
      · exact congrArg (fun z => z.2.1.2) h
    · apply fixBits_recover u v
      · exact congrArg (fun z => z.1.val.2) h
      · exact congrArg (fun z => z.2.2.1) h
      · exact congrArg (fun z => z.2.2.2) h
  have hcard := Fintype.card_le_of_injective encode hi
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  simpa [S,Fintype.card_prod] using hcard

end FelixDoubleCover

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_83940.main) := by
  open OMA.S_mo_83940 Filter Topology in
  intro h
  have hsmall := (h 784).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))
  obtain ⟨n, hn, hs⟩ := ((eventually_ge_atTop 2).and hsmall).exists
  have hc : (Fintype.card (BinaryMatrix n n × BinaryMatrix n n) : ℝ) ≤
      (smallHostPairs n (784 * n^2)).ncard * (16 : ℝ) := by
    exact_mod_cast FelixDoubleCover.card_bound n hn
  have hd : (0 : ℝ) < Fintype.card (BinaryMatrix n n × BinaryMatrix n n) := by positivity
  change (smallHostPairs n (784 * n^2)).ncard / (Fintype.card (BinaryMatrix n n × BinaryMatrix n n) : ℝ) < 1 / 16 at hs
  have hmul := (div_lt_iff₀ hd).mp hs
  linarith
