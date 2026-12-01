import OMAStatements.S_mo_448003
import Mathlib

/-! Four distinct local spectral-norm heights. PR #115750 previously produced
four maximizers of one common height for the alternative point-count question. -/

open Matrix Set OMA.S_mo_448003

namespace FelixSpectral

private abbrev P := Fin 4 → ℝ
private abbrev V := Fin 3 → ℝ
private abbrev M := Matrix (Fin 3) (Fin 3) ℝ

private def unit3 (a b c : ℝ) := a^2+b^2+c^2=1
private def cubic (a b c e : ℝ) := e^3=e+2*a*b*c
private def core : Set P := {u | 0≤u 0 ∧ 0≤u 1 ∧ 0≤u 2 ∧
  unit3 (u 0) (u 1) (u 2) ∧ cubic (u 0) (u 1) (u 2) (u 3)}

private theorem bounded_roots {a b c e : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hn : unit3 a b c) (he : cubic a b c e) :
    a≤1 ∧ b≤1 ∧ c≤1 ∧ -1≤e ∧ e≤3 := by
  unfold unit3 at hn
  unfold cubic at he
  have h₁ : a ≤ 1 := by nlinarith [sq_nonneg b,sq_nonneg c,sq_nonneg (a-1)]
  have h₂ : b ≤ 1 := by nlinarith [sq_nonneg a,sq_nonneg c,sq_nonneg (b-1)]
  have h₃ : c ≤ 1 := by nlinarith [sq_nonneg b,sq_nonneg a,sq_nonneg (c-1)]
  have hp : a*b*c ≤ 1 := by
    calc a*b*c ≤ 1*1*1 := by gcongr
         _ = 1 := by norm_num
  refine ⟨h₁,h₂,h₃,?_,?_⟩
  · by_contra! h
    have hsq : 0 < e^2-1 := by nlinarith [sq_nonneg (e+1)]
    nlinarith [mul_neg_of_neg_of_pos (show e<0 by linarith) hsq,
      mul_nonneg (mul_nonneg ha hb) hc]
  · by_contra! h
    have hsq : 1 < e^2-1 := by nlinarith [sq_nonneg (e-3)]
    nlinarith [mul_pos (show 0<e-3 by linarith) (show 0<e^2-1 by linarith)]

private theorem compact_core : IsCompact core := by
  have cl : IsClosed core := by
    apply IsClosed.inter (isClosed_le continuous_const (continuous_apply 0))
    apply IsClosed.inter (isClosed_le continuous_const (continuous_apply 1))
    apply IsClosed.inter (isClosed_le continuous_const (continuous_apply 2))
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) (by fun_prop))
  apply (isCompact_Icc (a := (fun _ : Fin 4 => (-3 : ℝ))) (b := (fun _ => 3))).of_isClosed_subset cl
  intro u hu
  obtain ⟨h₀,h₁,h₂,hn,he⟩ := hu
  obtain ⟨b₀,b₁,b₂,b₃,b₄⟩ := bounded_roots h₀ h₁ h₂ hn he
  constructor <;> intro i <;> fin_cases i <;> simp <;> linarith

private noncomputable def point (q : Fin 4) (a b c : ℝ) : V :=
  ![![a,-b,-c],![-b,a,-c],![-b,-c,a],![b,c,a]] q

private noncomputable def shift (x : V) := (x 0+2*x 1+3*x 2)/100

private noncomputable def level (q : Fin 4) (u : P) :=
  u 3 + shift (point q (u 0) (u 1) (u 2))

private theorem level_cont (q : Fin 4) : Continuous (level q) := by
  change Continuous (fun u : P => level q u)
  fin_cases q <;> simp [level,point,shift] <;> fun_prop

private theorem shift_bound (q : Fin 4) {a b c : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (ba : a≤1) (bb : b≤1) (bc : c≤1) :
    -(6/100:ℝ) ≤ shift (point q a b c) ∧ shift (point q a b c) ≤ 6/100 := by
  fin_cases q <;> simp [shift,point] <;> constructor <;> linarith

private noncomputable def center : P :=
  ![Real.sqrt 3/3,Real.sqrt 3/3,Real.sqrt 3/3,2*(Real.sqrt 3/3)]

private theorem center_mem : center ∈ core := by
  have h := Real.sq_sqrt (by norm_num : 0≤(3:ℝ))
  have hh : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  simp [center,core,unit3,cubic]
  constructor
  · positivity
  constructor
  · nlinarith
  · nlinarith [congrArg (fun t : ℝ => t*Real.sqrt 3) h]

private theorem center_high (q : Fin 4) : (106/100 : ℝ) < level q center := by
  have h := Real.sq_sqrt (by norm_num : 0≤(3:ℝ))
  have lb : (17/10:ℝ) < Real.sqrt 3 := by
    have hh := Real.sqrt_nonneg 3
    by_contra! hl
    nlinarith [mul_nonneg (show 0≤17/10-Real.sqrt 3 by linarith)
      (show 0≤17/10+Real.sqrt 3 by positivity)]
  fin_cases q <;> simp [center,level,point,shift] <;> linarith

private theorem pos_components {q : Fin 4} {u : P} (hu : u ∈ core)
    (h : (106/100 : ℝ) < level q u) : 0<u 0 ∧ 0<u 1 ∧ 0<u 2 := by
  obtain ⟨ha,hb,hc,hn,he⟩ := hu
  obtain ⟨ba,bb,bc,_,_⟩ := bounded_roots ha hb hc hn he
  have hS := (shift_bound q ha hb hc ba bb bc).2
  unfold level at h
  have big : 1 < u 3 := by linarith
  have epos : 0 < u 3 ^ 3-u 3 := by
    have p : 0 < u 3^2-1 := by nlinarith [sq_nonneg (u 3-1)]
    nlinarith [mul_pos (by linarith : 0<u 3) p]
  unfold cubic at he
  have habc : u 0 * u 1 * u 2 ≠ 0 := by intro z; nlinarith
  exact ⟨lt_of_le_of_ne ha (by intro z; simp [← z] at habc),
    lt_of_le_of_ne hb (by intro z; simp [← z] at habc),
    lt_of_le_of_ne hc (by intro z; simp [← z] at habc)⟩

private noncomputable def unpoint (q : Fin 4) (x : V) : V :=
  ![![x 0,-x 1,-x 2],![x 1,-x 0,-x 2],![x 2,-x 0,-x 1],![x 2,x 0,x 1]] q

private theorem point_unpoint (q : Fin 4) (x : V) :
    point q (unpoint q x 0) (unpoint q x 1) (unpoint q x 2) = x := by
  fin_cases q <;> ext i <;> fin_cases i <;> simp [unpoint,point]

private theorem unpoint_point (q : Fin 4) (a b c : ℝ) :
    unpoint q (point q a b c) = ![a,b,c] := by
  fin_cases q <;> ext i <;> fin_cases i <;> simp [unpoint,point]

private theorem point_unit (q : Fin 4) (a b c : ℝ) :
    UnitCoeff (point q a b c) ↔ unit3 a b c := by
  fin_cases q <;> simp [UnitCoeff, Fin.sum_univ_succ, unit3, point] <;> ring_nf

private theorem point_prod (q : Fin 4) (a b c : ℝ) :
    point q a b c 0 * point q a b c 1 * point q a b c 2 = a*b*c := by
  fin_cases q
  · change a * (-b) * (-c) = _
    ring
  · change (-b) * a * (-c) = _
    ring
  · change (-b) * (-c) * a = _
    ring
  · change b*c*a = _
    ring

private noncomputable def A : Fin 3 → M :=
  ![!![1/100,0,0; 0,1/100,1; 0,1,1/100],
    !![2/100,0,1; 0,2/100,0; 1,0,2/100],
    !![3/100,1,0; 1,3/100,0; 0,0,3/100]]

private theorem herm (i : Fin 3) : (A i).IsHermitian := by
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [A,Matrix.conjTranspose_apply]

private theorem spec {x : V} (hx : UnitCoeff x) (z : ℝ) :
    EigenAt A x z ↔ cubic (x 0) (x 1) (x 2) (z-shift x) := by
  have hx' : (x 0)^2+(x 1)^2+(x 2)^2=1 := by
    simpa [UnitCoeff,Fin.sum_univ_three] using hx
  simp [EigenAt,A,Matrix.det_fin_three,Fin.sum_univ_three, 
    Matrix.sub_apply,Matrix.smul_apply,shift,cubic]
  constructor <;> intro h <;> linear_combination (norm := ring_nf) -h + (z-(x 0+2*x 1+3*x 2)/100)*hx'

private theorem level_order {i j : Fin 4} (h : i<j) {u : P}
    (ha : 0<u 0) (hb : 0<u 1) (hc : 0<u 2) : level i u < level j u := by
  fin_cases i <;> fin_cases j <;> norm_num at h <;> simp [level,point,shift] <;> linarith

private theorem patch_open (q : Fin 4) :
    IsOpen {x : V | 0<unpoint q x 0 ∧ 0<unpoint q x 1 ∧ 0<unpoint q x 2} := by
  have h (i : Fin 3) : Continuous (fun x : V => unpoint q x i) := by
    fin_cases q <;> fin_cases i <;> simp [unpoint] <;> fun_prop
  exact (isOpen_lt continuous_const (h 0)).inter
    ((isOpen_lt continuous_const (h 1)).inter (isOpen_lt continuous_const (h 2)))

private theorem winner_exists (q : Fin 4) :
    ∃ u ∈ core, ∀ v∈core, level q v ≤ level q u :=
  compact_core.exists_isMaxOn ⟨center,center_mem⟩ (level_cont q).continuousOn

private theorem winner_height {q : Fin 4} {u : P} (hu : u∈core)
    (hmax : ∀ v∈core, level q v≤level q u) : LocalHeight A (level q u) := by
  have hbig := (center_high q).trans_le (hmax center center_mem)
  obtain ⟨pa,pb,pc⟩ := pos_components hu hbig
  obtain ⟨_,_,_,hn,he⟩ := hu
  let x := point q (u 0) (u 1) (u 2)
  have ux : UnitCoeff x := (point_unit q _ _ _).2 hn
  have charx : cubic (x 0) (x 1) (x 2) (level q u-shift x) := by
    dsimp only [level,x]
    rw [add_sub_cancel_right]
    unfold cubic at he ⊢
    linear_combination he - 2 * point_prod q (u 0) (u 1) (u 2)
  refine ⟨x,level q u,ux,(spec ux _).2 charx,abs_of_pos (by linarith),_,patch_open q,?_,?_⟩
  · change 0 < unpoint q x 0 ∧ 0 < unpoint q x 1 ∧ 0 < unpoint q x 2
    rw [show unpoint q x = ![u 0,u 1,u 2] from unpoint_point q _ _ _]
    exact ⟨pa,pb,pc⟩
  · intro y hy uy z hz
    obtain ⟨ya,yb,yc⟩ := hy
    let d := unpoint q y
    have idy : point q (d 0) (d 1) (d 2) = y := point_unpoint q y
    have un : unit3 (d 0) (d 1) (d 2) := (point_unit q _ _ _).1 (idy ▸ uy)
    have cub : cubic (d 0) (d 1) (d 2) (z-shift y) := by
      have eq := point_prod q (d 0) (d 1) (d 2)
      rw [idy] at eq
      have hh := (spec uy z).1 hz
      unfold cubic at hh ⊢
      linear_combination hh + 2*eq
    let v : P := ![d 0,d 1,d 2,z-shift y]
    have hv : v∈core := ⟨ya.le,yb.le,yc.le,un,cub⟩
    have lvl : level q v = z := by
      change z-shift y+shift (point q (d 0) (d 1) (d 2))=z
      rw [idy]
      ring
    obtain ⟨ba,bb,bc,bl,_⟩ := bounded_roots ya.le yb.le yc.le un cub
    have sl := (shift_bound q ya.le yb.le yc.le ba bb bc).1
    change -(6/100:ℝ) ≤ shift (point q (d 0) (d 1) (d 2)) at sl
    rw [idy] at sl
    exact abs_le.mpr ⟨by linarith, lvl ▸ hmax v hv⟩

end FelixSpectral

open FelixSpectral in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448003.main) := by
  intro h
  choose u hu hm using winner_exists
  let f : Fin 4 → ℝ := fun q => level q (u q)
  have f_strict : StrictMono f := by
    intro i j hij
    obtain ⟨ha,hb,hc⟩ := pos_components (hu i) ((center_high i).trans_le (hm i center center_mem))
    exact (level_order hij ha hb hc).trans_le (hm j (u i) (hu i))
  have sub : Set.range f ⊆ Set.ofPred (LocalHeight A) := by
    rintro _ ⟨i,rfl⟩
    exact winner_height (hu i) (hm i)
  have absurd_le := (f_strict.injective.encard_range.trans (Set.encard_mono sub)).trans
    (h ℝ 3 3 (by decide) (by decide) A herm)
  norm_num [ENat.card_eq_coe_fintype_card] at absurd_le

