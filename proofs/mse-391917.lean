import OMAStatements.S_mse_391917

open IntermediateField
open scoped IntermediateField
open OMA.S_mse_391917

namespace MSE391917Proof

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private theorem acceptable_iff (D : FieldList F E) (x y : E) (t : F) :
    acceptable D x y t = true ↔ ∀ K ∈ D.fields, x + t • y ∈ K → x ∈ K ∧ y ∈ K := by
  simp only [acceptable, List.all_eq_true]
  constructor
  · intro h K hK hz
    have := h K hK
    simpa [(D.correct K hK _).2 hz, D.correct K hK] using this
  · intro h K hK
    by_cases hz : x + t • y ∈ K
    · obtain ⟨hx, hy⟩ := h K hK hz
      simp [(D.correct K hK _).2 hx, (D.correct K hK _).2 hy]
    · have hf : D.test K (x + t • y) = false := Bool.eq_false_iff.mpr (fun h => hz ((D.correct _ hK _).mp h))
      simp [hf]

private theorem exists_acceptable (D : FieldList F E) (x y : E) (pool : List F)
    (hnd : pool.Nodup) (hl : D.fields.length + 1 < pool.length) :
    ∃ t ∈ pool, acceptable D x y t = true := by
  classical
  let imageFields := insert (⊤ : IntermediateField F E) D.fields.toFinset
  let generate := fun t : F => F⟮x + t • y⟯
  have hsize : imageFields.card < pool.toFinset.card := by
    have h₁ : imageFields.card ≤ D.fields.toFinset.card + 1 := Finset.card_insert_le _ _
    have h₂ := D.fields.toFinset_card_le
    simpa [List.toFinset_card_of_nodup hnd] using h₁.trans_lt (by omega)
  have hmap : ∀ t ∈ pool.toFinset, generate t ∈ imageFields := by
    intro t _
    by_cases h : generate t = ⊤
    · simp [imageFields, h]
    · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr ((D.complete _).mpr h))
  obtain ⟨t, ht, u, _, htu, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hsize hmap
  have htmem : x + t • y ∈ generate t := mem_adjoin_simple_self F _
  have humem : x + u • y ∈ generate t := heq ▸ mem_adjoin_simple_self F _
  have hdiff := (generate t).sub_mem htmem humem
  rw [show (x + t • y) - (x + u • y) = (t-u) • y by rw [sub_smul]; abel] at hdiff
  have hy := (generate t).smul_mem hdiff (x := (t-u)⁻¹)
  rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr htu), one_smul] at hy
  have hx := (generate t).sub_mem htmem ((generate t).smul_mem hy (x := t))
  rw [add_sub_cancel_right] at hx
  refine ⟨t, List.mem_toFinset.mp ht, (acceptable_iff D x y t).mpr ?_⟩
  intro K _ hK
  have hle : generate t ≤ K := adjoin_simple_le_iff.mpr hK
  exact ⟨hle hx, hle hy⟩

private theorem merge_mem (D : FieldList F E) (x y : E) (pool : List F)
    (hnd : pool.Nodup) (hl : D.fields.length + 1 < pool.length)
    (K : IntermediateField F E) (hK : K ∈ D.fields) (hm : merge D pool x y ∈ K) :
    x ∈ K ∧ y ∈ K := by
  obtain ⟨t, ht, good⟩ := exists_acceptable D x y pool hnd hl
  cases h : pool.find? (acceptable D x y) with
  | none => exact (List.find?_eq_none.mp h t ht good).elim
  | some a =>
    apply (acceptable_iff D x y a).mp (List.find?_some h) K hK
    simpa [merge, h] using hm

private theorem large_search (D : FieldList F E) (pool : List F) (hnd : pool.Nodup)
    (hl : D.fields.length + 1 < pool.length) (gens : List E)
    (hg : adjoin F {x | x ∈ gens} = ⊤) : F⟮combine D pool gens⟯ = ⊤ := by
  by_contra hnt
  let K := F⟮combine D pool gens⟯
  have hK : K ∈ D.fields := (D.complete _).mpr hnt
  have contains : ∀ l : List E, combine D pool l ∈ K → ∀ z ∈ l, z ∈ K := by
    intro l
    induction l with
    | nil => simp
    | cons y ys ih =>
      intro hc z hz
      obtain ⟨hys, hy⟩ := merge_mem D _ y pool hnd hl K hK hc
      rcases List.mem_cons.mp hz with rfl | h
      · exact hy
      · exact ih hys _ h
  have hsub : adjoin F {z | z ∈ gens} ≤ K :=
    adjoin_le_iff.mpr (contains gens (mem_adjoin_simple_self F _))
  rw [hg] at hsub
  exact hnt (top_unique hsub)

private theorem finite_search (D : FieldList F E) [Finite F] [FiniteDimensional F E]
    (entries : List E) (hall : ∀ x, x ∈ entries) :
    ∃ x, exhaustive D entries = some x ∧ F⟮x⟯ = ⊤ := by
  let p := fun x : E => D.fields.all fun K => !(D.test K x)
  have hiff (x : E) : p x = true ↔ F⟮x⟯ = ⊤ := by
    constructor
    · intro hp
      by_contra hnt
      have hmem := (D.complete _).mpr hnt
      have q := List.all_eq_true.mp hp _ hmem
      simp [(D.correct _ hmem _).mpr (mem_adjoin_simple_self F x)] at q
    · intro ht
      apply List.all_eq_true.mpr
      intro K hK
      have hnot : x ∉ K := by
        intro hx
        have hle : F⟮x⟯ ≤ K := adjoin_simple_le_iff.mpr hx
        rw [ht] at hle
        exact (D.complete _).mp hK (top_unique hle)
      simp [Bool.eq_false_iff.mpr (fun h => hnot ((D.correct _ hK _).mp h))]
  obtain ⟨z, hz⟩ := Field.exists_primitive_element_of_finite_bot F E
  cases h : entries.find? p with
  | none => exact (List.find?_eq_none.mp h z (hall z) ((hiff _).mpr hz)).elim
  | some x => exact ⟨x, h, (hiff x).mp (List.find?_some h)⟩

theorem verified (D : FieldList F E) : SearchCorrect D :=
  ⟨large_search D, @finite_search _ _ _ _ _ D⟩

end MSE391917Proof

theorem OMA.solution : type_of% @OMA.S_mse_391917.main := by
  intro F E _ _ _ D
  exact MSE391917Proof.verified D
