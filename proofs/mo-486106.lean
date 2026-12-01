import OMAStatements.S_mo_486106

open Matrix
open scoped BigOperators Matrix

noncomputable section
namespace OMA.S_mo_486106
section Proof

variable {n r : ℕ}

private lemma entryEdge (X Y : Matrix (Fin r) (Fin n) ℂ) (i j : Fin n) :
    X * Matrix.single i j (1 : ℂ) * Y.transpose =
      Matrix.vecMulVec (fun a => X a i) (fun b => Y b j) := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp [Matrix.mul_single_apply_same, Matrix.vecMulVec]
  · intro t _ ht
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ ht, zero_mul]
  · simp

private lemma vanishingEdge (hr : 2 ≤ r) (X Y : Matrix (Fin r) (Fin n) ℂ)
    (i j : Fin n) (c : ℂ)
    (hc : X * Matrix.single i j (1 : ℂ) * Y.transpose = c • (1 : Matrix (Fin r) (Fin r) ℂ)) :
    X * Matrix.single i j (1 : ℂ) * Y.transpose = 0 := by
  suffices c = 0 by simpa [this] using hc
  by_contra h
  have h₁ := Matrix.rank_vecMulVec_le (fun a => X a i) (fun b => Y b j)
  rw [← entryEdge X Y, hc, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero h)] at h₁
  simp only [Matrix.rank_one, Fintype.card_fin] at h₁
  omega

private lemma extractSet (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hr : 2 ≤ r)
    (h : compressible r (graphSlice G)) : hasIndependent G r := by
  classical
  obtain ⟨X,Y,hsc,k,hk⟩ := h
  have hedge (i j : Fin n) (hij : G.Adj i j) :
      X * Matrix.single i j (1 : ℂ) * Y.transpose = 0 := by
    obtain ⟨c,hc⟩ := hsc (some (i,j))
    exact vanishingEdge hr X Y i j c (by simpa [graphSlice,hij] using hc)
  have hid : X * Y.transpose = 1 := by
    cases k with
    | none => simpa [graphSlice] using hk
    | some p =>
      obtain ⟨i,j⟩ := p
      by_cases e : G.Adj i j
      · have hh : (0 : Matrix (Fin r) (Fin r) ℂ) = 1 := by
          simpa [graphSlice,e,hedge i j e] using hk
        have a : Fin r := ⟨0,by omega⟩
        have := congrArg (fun M : Matrix (Fin r) (Fin r) ℂ => M a a) hh
        simp at this
      · simpa [graphSlice,e] using hk
  let active (i : Fin n) : Prop := (∃ a, X a i ≠ 0) ∧ ∃ b, Y b i ≠ 0
  let S := {i : Fin n // active i}
  let L : Matrix (Fin r) S ℂ := fun a i => X a i.val
  let R : Matrix S (Fin r) ℂ := fun i b => Y b i.val
  have hLR : L * R = 1 := by
    rw [← hid]
    ext a b
    change (∑ i : S, X a i.val * Y b i.val) = ∑ i : Fin n, X a i * Y b i
    rw [← Finset.sum_subtype (p := active) (Finset.univ.filter active) (by simp) (fun i => X a i * Y b i)]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    by_contra hnon
    obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hnon
    exact hi (by exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨a,hx⟩,⟨b,hy⟩⟩⟩)
  have hcard : r ≤ Fintype.card S := by
    have hh := (Matrix.rank_mul_le_left L R).trans L.rank_le_card_width
    simpa [hLR] using hh
  obtain ⟨f⟩ : Nonempty (Fin r ↪ S) := Function.Embedding.nonempty_of_card_le (by simpa using hcard)
  refine ⟨f.trans (Function.Embedding.subtype _), ?_⟩
  intro a b he
  obtain ⟨p,hp⟩ := (f a).property.1
  obtain ⟨q,hq⟩ := (f b).property.2
  have hz := congrArg (fun M : Matrix (Fin r) (Fin r) ℂ => M p q) (hedge _ _ he)
  rw [entryEdge] at hz
  exact (mul_ne_zero hp hq) hz

private lemma buildCompression (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : hasIndependent G r) : compressible r (graphSlice G) := by
  classical
  obtain ⟨f,hf⟩ := h
  let X : Matrix (Fin r) (Fin n) ℂ := fun a i => if f a = i then 1 else 0
  have hid : X * X.transpose = 1 := by
    ext a b
    rw [Matrix.mul_apply, Finset.sum_eq_single (f a)]
    · change ((if f a = f a then 1 else 0) * (if f b = f a then 1 else 0) : ℂ) = _
      simp [Matrix.one_apply, eq_comm]
    · intro t _ ht
      simp [X, Ne.symm ht]
    · simp
  have hedge (i j : Fin n) (e : G.Adj i j) : X * Matrix.single i j (1 : ℂ) * X.transpose = 0 := by
    rw [entryEdge]
    ext a b
    by_cases ha : f a = i <;> by_cases hb : f b = j
    · exact False.elim (hf a b (by simpa only [ha,hb] using e))
    all_goals simp [Matrix.vecMulVec,X,ha,hb]
  refine ⟨X,X,?_,none,by simpa [graphSlice] using hid⟩
  rintro (_|⟨i,j⟩)
  · exact ⟨1,by simpa [graphSlice] using hid⟩
  · by_cases e : G.Adj i j
    · exact ⟨0,by simpa [graphSlice,e] using hedge i j e⟩
    · exact ⟨1,by simpa [graphSlice,e] using hid⟩

theorem full (n r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hr : 2 ≤ r) (hrn : r ≤ n) :
    (compressible r (graphSlice G) ↔ hasIndependent G r) ∧
    (∀ k, graphSlice G k ≠ 0) ∧
    (∀ k a b, graphSlice G k a b = if graphBit G k a b then 1 else 0) ∧
    Fintype.card (Option (Fin n × Fin n)) * n^2 = (1+n^2)*n^2 := by
  refine ⟨⟨extractSet G hr, buildCompression G⟩, ?_, ?_, ?_⟩
  · have hn : NeZero n := ⟨by omega⟩
    rintro (_|⟨a,b⟩)
    · simpa [graphSlice] using (one_ne_zero : (1 : Matrix (Fin n) (Fin n) ℂ) ≠ 0)
    · by_cases e : G.Adj a b
      · intro h
        have hh := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M a b) h
        simpa [graphSlice,e] using hh
      · simpa [graphSlice,e] using (one_ne_zero : (1 : Matrix (Fin n) (Fin n) ℂ) ≠ 0)
  · rintro (_|⟨i,j⟩) a b
    · simp [graphSlice,graphBit,Matrix.one_apply]
    · by_cases h : G.Adj i j <;> simp [graphSlice,graphBit,h,Matrix.single,Matrix.one_apply]
  · simp [pow_two, Nat.add_comm]

end Proof
end OMA.S_mo_486106

theorem OMA.solution : type_of% @OMA.S_mo_486106.main := OMA.S_mo_486106.full
