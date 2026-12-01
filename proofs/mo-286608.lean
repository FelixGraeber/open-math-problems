import OMAStatements.S_mo_286608
import Mathlib

/-!
Complete answer to jvn99's cross-vector question, allowing all multiplicities.
Fedja previously gave a spectral parametrization and pointed to general real
quantifier elimination. The first test below eliminates both eigenvectors via
a Gram determinant. The second samples only tuples of roots of unity. A finite
Cramer test applies whenever a nonzero cofactor is found for each shift.
Classical background on cofactors and eigenvector moduli is surveyed in
Denton, Parke, Tao and Zhang, https://doi.org/10.1090/bull/1722.
AI-assisted contribution by FelixGraeber (OpenAI Codex).
-/

namespace FelixExtreme
open OMA.S_mo_286608
open Matrix Set
open scoped Matrix ComplexOrder
noncomputable section
variable {n : ℕ}

lemma shift_eq (A : Mat n) (t : ℝ) (v : Vec n) :
    shifted A t *ᵥ v = 0 ↔ A *ᵥ v = (t : ℂ) • v := by
  simp [shifted, sub_mulVec, smul_mulVec, sub_eq_zero]

lemma phases {v w : Vec n} (hw : ∀ i, ‖v i‖ = ‖w i‖) :
    ∃ z : Vec n, (∀ i, ‖z i‖ = 1) ∧ (diagonal z *ᵥ v) = w := by
  let z : Vec n := fun i => if v i = 0 then 1 else w i / v i
  refine ⟨z, ?_, ?_⟩
  · intro i
    by_cases h : v i = 0
    · simp [z,h]
    · simp [z,h,←hw i]
  · ext i
    by_cases h : v i = 0
    · have hi : w i = 0 := norm_eq_zero.mp ((hw i).symm.trans (by simp [h]))
      simp [mulVec_diagonal, h, hi]
    · simp [mulVec_diagonal,z,h]

lemma stacked_eq (A : Mat n) (l h : ℝ) (z v : Vec n) :
    stacked A l h z *ᵥ v = 0 ↔
      A *ᵥ v = (l : ℂ) • v ∧
      A *ᵥ (diagonal z *ᵥ v) = (h : ℂ) • (diagonal z *ᵥ v) := by
  rw [←shift_eq, ←shift_eq, stacked, fromRows_mulVec, ←mulVec_mulVec]
  constructor
  · intro e
    exact ⟨funext (fun i => congrFun e (.inl i)), funext (fun i => congrFun e (.inr i))⟩
  · rintro ⟨e,f⟩
    ext (i|i)
    · exact congrFun e i
    · exact congrFun f i

theorem matched_iff_phase (A : Mat n) (l h : ℝ) : matched A l h ↔ phaseTest A l h := by
  constructor
  · rintro ⟨v,w,hv,-,ev,ew,eq⟩
    obtain ⟨z,hz,rfl⟩ := phases eq
    refine ⟨z,hz, exists_mulVec_eq_zero_iff.mp ⟨v,hv,?_⟩⟩
    exact (conjTranspose_mul_self_mulVec_eq_zero _ _).mpr ((stacked_eq ..).mpr ⟨ev,ew⟩)
  · rintro ⟨z,hz,det⟩
    obtain ⟨v,hv,ev⟩ := exists_mulVec_eq_zero_iff.mpr det
    have eq := (stacked_eq ..).mp ((conjTranspose_mul_self_mulVec_eq_zero _ _).mp ev)
    have norm_eq (i : Fin n) : ‖v i‖ = ‖(diagonal z *ᵥ v) i‖ := by
      simp [mulVec_diagonal,hz]
    refine ⟨v,_,hv,?_,eq.1,eq.2,norm_eq⟩
    intro e
    apply hv
    exact funext fun i => norm_eq_zero.mp ((norm_eq i).trans (by simp [e]))

lemma continuous_error (A : Mat n) (l h : ℝ) : Continuous (errorAt A l h) := by
  have cont : Continuous (fun z : Fin n → Circle => stacked A l h (fun i => (z i : ℂ))) := by
    apply continuous_matrix
    rintro (i|i) j
    · exact continuous_const
    · change Continuous fun z : Fin n → Circle => (shifted A h * diagonal (fun k => (z k : ℂ))) i j
      simp only [mul_diagonal]
      fun_prop
  exact (cont.matrix_conjTranspose.matrix_mul cont).matrix_det.norm

lemma dense_phases : DenseRange (fun q : Fin n → ℚ => fun i => Real.fourierChar (q i : ℝ)) := by
  have surj : Function.Surjective Real.fourierChar := by
    intro z
    obtain ⟨x,rfl⟩ := Circle.exp_surjective z
    refine ⟨x/(2*Real.pi),?_⟩
    rw [Real.fourierChar_apply']
    congr 1
    field_simp
  have d : DenseRange (fun r : ℚ => Real.fourierChar (r : ℝ)) :=
    surj.denseRange.comp Rat.denseRange_cast Real.continuous_fourierChar
  exact DenseRange.piMap (fun (_ : Fin n) => d)

theorem matched_iff_roots (A : Mat n) (l h : ℝ) : matched A l h ↔ rootsOfUnityTest A l h := by
  rw [matched_iff_phase]
  constructor
  · rintro ⟨z,hz,hd⟩ ε hε
    let u : Fin n → Circle := fun i => ⟨z i,by simpa [Submonoid.unitSphere] using hz i⟩
    have eth : errorAt A l h u = 0 := by change ‖_‖ = 0; exact norm_eq_zero.mpr hd
    exact dense_phases.exists_mem_open ((continuous_error A l h).isOpen_preimage _ isOpen_Iio)
      ⟨u,show errorAt A l h u < ε by rwa [eth]⟩
  · intro hq
    obtain ⟨u,-,hu⟩ := isCompact_univ.exists_isMinOn (s := (univ : Set (Fin n → Circle)))
      univ_nonempty (continuous_error A l h).continuousOn
    have he : errorAt A l h u = 0 := by
      apply le_antisymm _ (norm_nonneg _)
      by_contra! pos
      obtain ⟨q,hq'⟩ := hq _ pos
      exact (not_lt_of_ge (hu (mem_univ (fun i => Real.fourierChar (q i : ℝ))))) hq'
    exact ⟨fun i => (u i : ℂ),fun i => (u i).norm_coe,norm_eq_zero.mp he⟩

lemma pivot_spans {M : Mat n} {r k : Fin n} (hu : (border M r k).det ≠ 0)
    {v : Vec n} (hv : M *ᵥ v = 0) : v = v k • pivot M r k := by
  have hr : border M r k *ᵥ v = v k • Pi.single r 1 := by
    rw [border, updateRow_mulVec, hv]
    ext i
    by_cases hi : i = r
    · subst i
      simp [single_dotProduct]
    · simp [hi, Pi.single_eq_of_ne]
  calc
    v = ((border M r k)⁻¹ * border M r k) *ᵥ v := by
      rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hu), one_mulVec]
    _ = v k • pivot M r k := by rw [←mulVec_mulVec,hr,mulVec_smul,pivot]

lemma mass_pos {v : Vec n} (hv : v ≠ 0) : 0 < mass v := by
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  exact Finset.sum_pos' (fun _ _ => norm_nonneg _) ⟨i,Finset.mem_univ i,norm_pos_iff.mpr hi⟩

lemma profile_smul {v : Vec n} {s : ℂ} (hs : s ≠ 0) : profile (s • v) = profile v := by
  ext i
  simp [profile,mass,Pi.smul_apply,smul_eq_mul,←Finset.mul_sum]
  exact mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hs)

lemma profile_eq_of_coord {v w : Vec n} (eq : ∀ i, ‖v i‖ = ‖w i‖) :
    profile v = profile w := by
  ext i
  simp only [profile,mass,eq]

lemma pivot_props {M : Mat n} {r k : Fin n} (hu : (border M r k).det ≠ 0)
    (hs : M.det = 0) : pivot M r k ≠ 0 ∧ M *ᵥ pivot M r k = 0 := by
  obtain ⟨v,hv,hk⟩ := exists_mulVec_eq_zero_iff.mpr hs
  have h := pivot_spans hu hk
  have hvk : v k ≠ 0 := by
    intro z
    exact hv (by simpa [z] using h)
  refine ⟨fun z => hv (by simpa [z] using h), ?_⟩
  have step : v k • (M *ᵥ pivot M r k) = 0 := by
    rw [←mulVec_smul, ←h, hk]
  exact (smul_eq_zero.mp step).resolve_left hvk

theorem matched_iff_pivots (A : Mat n) (l h : ℝ) (r k s j : Fin n)
    (hl : (shifted A l).det = 0) (hh : (shifted A h).det = 0)
    (hlp : (border (shifted A l) r k).det ≠ 0)
    (hhp : (border (shifted A h) s j).det ≠ 0) :
    matched A l h ↔ profile (pivot (shifted A l) r k) = profile (pivot (shifted A h) s j) := by
  let u := pivot (shifted A l) r k
  let z := pivot (shifted A h) s j
  obtain ⟨hu0,heu⟩ := pivot_props hlp hl
  obtain ⟨hz0,hez⟩ := pivot_props hhp hh
  constructor
  · rintro ⟨v,w,hv,hw,ev,ew,eq⟩
    have fv := pivot_spans hlp ((shift_eq ..).mpr ev)
    have fw := pivot_spans hhp ((shift_eq ..).mpr ew)
    have hvk : v k ≠ 0 := fun zero => hv (by simpa [zero] using fv)
    have hwj : w j ≠ 0 := fun zero => hw (by simpa [zero] using fw)
    calc
      _ = profile (v k • u) := (profile_smul hvk).symm
      _ = profile v := congrArg profile fv.symm
      _ = profile w := profile_eq_of_coord eq
      _ = profile (w j • z) := congrArg profile fw
      _ = _ := profile_smul hwj
  · intro eq
    have pu : 0 < mass u := mass_pos hu0
    have pz : 0 < mass z := mass_pos hz0
    refine ⟨(mass z : ℂ) • u,(mass u : ℂ) • z,?_,?_,?_,?_,?_⟩
    · exact smul_ne_zero (by exact_mod_cast pz.ne') hu0
    · exact smul_ne_zero (by exact_mod_cast pu.ne') hz0
    · apply (shift_eq ..).mp
      rw [mulVec_smul,heu,smul_zero]
    · apply (shift_eq ..).mp
      rw [mulVec_smul,hez,smul_zero]
    · intro i
      have q : ‖u i‖ / mass u = ‖z i‖ / mass z := congrFun eq i
      have q' := (div_eq_div_iff pu.ne' pz.ne').mp q
      simpa [Pi.smul_apply,smul_eq_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos pz,abs_of_pos pu,mul_comm] using q'

end
end FelixExtreme

theorem OMA.solution : type_of% @OMA.S_mo_286608.main := by
  intro n _ A _ l h hl hh
  refine ⟨FelixExtreme.matched_iff_phase .., FelixExtreme.matched_iff_roots .., ?_⟩
  intro r k s j hlp hhp
  exact FelixExtreme.matched_iff_pivots A l h r k s j hl.1 hh.1 hlp hhp
