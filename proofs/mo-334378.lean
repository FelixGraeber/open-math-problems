import OMAStatements.S_mo_334378

open Set Topology
open scoped InnerProductSpace

namespace FelixOrthCols
open OMA.S_mo_334378
noncomputable section
variable {n : ℕ}

private lemma radius_scale (a : ℝ) (h : 0 ≤ a) (x : Cols n) :
    radius (a • x) = a*radius x := by
  simp [radius,norm_smul,Real.norm_eq_abs,abs_of_nonneg h,Finset.mul_sum]

private lemma radius_pos (x : X n) : 0 < radius x.val := by
  obtain ⟨i, hi⟩ : ∃ i, x.val i ≠ 0 := by
    by_contra! hh
    exact x.property.2 (funext hh)
  exact Finset.sum_pos' (fun j _ => norm_nonneg _) ⟨i, Finset.mem_univ _, norm_pos_iff.mpr hi⟩

private lemma orth_scale {x : Cols n} (hx : orth x) (a : ℝ) : orth (a • x) := by
  intro i j hij
  simp [real_inner_smul_left,real_inner_smul_right,hx hij]

private lemma rad_cont : Continuous (radius (n:=n)) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).norm

private def polar (n : ℕ) : X n ≃ₜ Link n × Ioi (0:ℝ) where
  toFun x := (⟨(radius x.val)⁻¹ • x.val, orth_scale x.2.1 _,
    by rw [radius_scale _ (inv_nonneg.mpr (radius_pos x).le), inv_mul_cancel₀ (radius_pos x).ne']⟩,
      ⟨radius x.val,radius_pos x⟩)
  invFun p := ⟨p.2.val • p.1.val,orth_scale p.1.2.1 _,by
    intro h
    have h' := congrArg radius h
    rw [radius_scale _ p.2.2.le,p.1.2.2,mul_one] at h'
    have hz : radius (0:Cols n)=0 := by simp [radius]
    exact p.2.2.ne' (h'.trans hz)⟩
  left_inv x := by
    apply Subtype.ext
    simp [smul_smul,(radius_pos x).ne']
  right_inv p := by
    apply Prod.ext <;> apply Subtype.ext
    · change (radius (p.2.val • p.1.val))⁻¹ • (p.2.val • p.1.val) = p.1.val
      rw [radius_scale _ p.2.2.le,p.1.2.2,mul_one,smul_smul,inv_mul_cancel₀ p.2.2.ne',one_smul]
    · exact (radius_scale _ p.2.2.le _).trans (by rw [p.1.2.2,mul_one])
  continuous_toFun := by
    have hr : Continuous (fun x:X n => radius x.val) := rad_cont.comp continuous_subtype_val
    exact Continuous.prodMk
      (((hr.inv₀ (fun x => (radius_pos x).ne')).smul continuous_subtype_val).subtype_mk _)
      (hr.subtype_mk _)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_snd).smul (continuous_subtype_val.comp continuous_fst)

private lemma frame_norm (f : Frame n) (i : Fin n) : ‖(f.val i).val‖=1 := by
  simp

private def assemble (n : ℕ) (p : Frame n × Delta n) : Link n :=
  ⟨weighted p,by
    intro i j hij
    simp [weighted,real_inner_smul_left,real_inner_smul_right,p.1.2 hij],by
    simpa [radius,weighted,norm_smul, Real.norm_eq_abs,abs_of_nonneg (p.2.2.1 _),frame_norm]
      using p.2.2.2⟩

private lemma assemble_cont : Continuous (assemble n) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).smul
    (continuous_subtype_val.comp ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)))

private lemma assemble_surj : Function.Surjective (assemble n) := by
  intro x
  let v (i : Fin n) := ‖x.val i‖⁻¹ • x.val i
  let s := {i | x.val i ≠ 0}
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    constructor
    · intro i
      have h : ‖x.val i.val‖ ≠ 0 := norm_ne_zero_iff.mpr i.2
      simp [s,v,Set.domRestrict, norm_smul,h]
    · intro i j hij
      have h : i.val ≠ j.val := fun he => hij (Subtype.ext he)
      simp [v,Set.domRestrict,real_inner_smul_left,real_inner_smul_right,x.2.1 h]
  obtain ⟨B,hB⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp [E])
  let frame : Frame n := ⟨fun i => ⟨B i, by simp [Metric.mem_sphere]⟩,
    B.orthonormal.2⟩
  let lens : Delta n := ⟨fun i => ‖x.val i‖, fun i => norm_nonneg _,x.2.2⟩
  refine ⟨(frame,lens), Subtype.ext (funext fun i => ?_)⟩
  change ‖x.val i‖ • B i = x.val i
  by_cases hi : x.val i=0
  · simp [hi]
  · rw [hB i hi]
    simp [v,smul_smul,norm_ne_zero_iff.mpr hi]

private lemma assemble_fiber (a b : Frame n × Delta n) :
    assemble n a=assemble n b ↔ a.2=b.2 ∧ ∀ i, a.2.val i≠0 → a.1.val i=b.1.val i := by
  constructor
  · intro h
    have hval : ∀ i, a.2.val i • (a.1.val i).val = b.2.val i • (b.1.val i).val :=
      congrFun (congrArg Subtype.val h)
    have hl (i) : a.2.val i=b.2.val i := by
      simpa [norm_smul,frame_norm,Real.norm_eq_abs,abs_of_nonneg (a.2.2.1 i),
        abs_of_nonneg (b.2.2.1 i)] using congrArg norm (hval i)
    refine ⟨Subtype.ext (funext hl),fun i hi => ?_⟩
    have he := hval i
    rw [← hl i] at he
    exact Subtype.ext ((smul_right_injective _ hi) he)
  · rintro ⟨hl,hframe⟩
    apply Subtype.ext
    funext i
    change a.2.val i • _ = b.2.val i • _
    rw [← hl]
    by_cases h : a.2.val i=0
    · simp [h]
    · rw [hframe i h]

private lemma frame_compact (n : ℕ) : CompactSpace (Frame n) := by
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  change IsClosed {f : Fin n → Metric.sphere (0:E n) 1 | ∀ ⦃i j⦄, i≠j →
    inner ℝ (f i).val (f j).val = 0}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter (fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_subtype_val.comp (continuous_apply i)).inner
      (continuous_subtype_val.comp (continuous_apply j))) continuous_const)

end
end FelixOrthCols

open FelixOrthCols OMA.S_mo_334378 in
theorem OMA.solution : type_of% @OMA.S_mo_334378.main := by
  intro n
  letI := frame_compact n
  exact ⟨⟨polar n, fun _ => rfl⟩, assemble n,
    Topology.IsQuotientMap.of_surjective_continuous assemble_surj assemble_cont,
    fun _ => rfl, assemble_fiber⟩
