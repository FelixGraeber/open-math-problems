import OMAStatements.S_mo_472391
import Mathlib

/-!
# Hausdorff-essential and length-essential derivative bounds differ

The proposed equality quantifies over real Hausdorff exponents. At n=1, k=1/2,
the quarter Cantor set has positive half-dimensional measure and zero length.
Construct a continuous monotone function whose derivative is one on that set.
Insert rescaled sixteenth Cantor staircases in disjoint dyadic intervals covering
its complement up to countably many endpoints. Their supports have zero
half-dimensional measure. The derivative then vanishes length-almost everywhere.

Related singular-function constructions: Fernandez Sanchez, Viader, Paradis
and Diaz Carrillo, Nonlinear Analysis 75 (2012), DOI 10.1016/j.na.2012.04.015.
-/

open Set MeasureTheory
open scoped ENNReal NNReal

namespace Haus472391

abbrev Bits := ℕ → Fin 2

def qdigit (z : Fin 2) : Fin 4 := if z = 0 then 0 else 3

noncomputable def qval (a : Bits) : ℝ := Real.ofDigits (fun i => qdigit (a i))

def qset : Set ℝ := range qval

lemma qcompact : IsCompact qset := by
  apply isCompact_range
  unfold qval
  apply Real.continuous_ofDigits.comp
  exact continuous_pi fun i => (continuous_of_discreteTopology (f := qdigit)).comp (continuous_apply i)

lemma qsub : qset ⊆ Icc 0 1 := by
  rintro _ ⟨a, rfl⟩
  exact ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩

lemma qstep (a : Bits) : qval a = ((qdigit (a 0) : ℝ) + qval (fun i => a (i+1))) / 4 := by
  unfold qval
  rw [Real.ofDigits_eq_sum_add_ofDigits _ 1]
  simp [Real.ofDigitsTerm]
  ring

private lemma qgap_aux {a b : Bits} (ha : a 0 = 0) (hb : b 0 ≠ 0) :
    1/2 ≤ qval b - qval a := by
  rw [qstep b, qstep a]
  have h₁ := (qsub (mem_range_self (fun i => a (i+1)))).2
  have h₂ := (qsub (mem_range_self (fun i => b (i+1)))).1
  norm_num [qdigit, ha, hb]
  linarith

private lemma qgap {a b : Bits} (hab : a 0 ≠ b 0) : 1/2 ≤ |qval a - qval b| := by
  by_cases h : a 0 = 0
  · have hb : b 0 ≠ 0 := by grind
    exact (qgap_aux h hb).trans (by rw [abs_sub_comm]; exact le_abs_self _)
  · have hb : b 0 = 0 := by have := (a 0).isLt; have := (b 0).isLt; omega
    exact (qgap_aux hb h).trans (le_abs_self _)

private lemma qsep {a b : Bits} {n : ℕ} (h : ∀ i < n, a i = b i) (hn : a n ≠ b n) :
    (4:ℝ)⁻¹ ^ n / 2 ≤ |qval a - qval b| := by
  unfold qval
  rw [Real.ofDigits_eq_sum_add_ofDigits (fun i => qdigit (a i)) n,
    Real.ofDigits_eq_sum_add_ofDigits (fun i => qdigit (b i)) n]
  have same : (∑ i ∈ Finset.range n, Real.ofDigitsTerm (fun i => qdigit (a i)) i) =
      ∑ i ∈ Finset.range n, Real.ofDigitsTerm (fun i => qdigit (b i)) i := by
    exact Finset.sum_congr rfl fun i hi => by simp [Real.ofDigitsTerm, h i (Finset.mem_range.mp hi)]
  rw [same, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← inv_pow]
  exact (by norm_cast
            simpa only [qval, div_eq_mul_inv, one_mul] using
    (mul_le_mul_of_nonneg_left (qgap (a := fun i => a (i+n)) (b := fun i => b (i+n))
      (by simpa using hn)) (show 0 ≤ (4:ℝ)⁻¹ ^ n by positivity)))

private lemma bits_split {a b : Bits} (h : a ≠ b) :
    ∃ n, (∀ i < n, a i = b i) ∧ a n ≠ b n := by
  classical
  have hex : ∃ n, a n ≠ b n := Function.ne_iff.mp h
  exact ⟨Nat.find hex, fun i hi => not_not.mp (Nat.find_min hex hi), Nat.find_spec hex⟩

lemma qinj : Function.Injective qval := by
  intro a b he
  by_contra h
  obtain ⟨n, hn, hne⟩ := bits_split h
  have H := qsep hn hne
  rw [he, sub_self, abs_zero] at H
  exact (not_le_of_gt (by positivity)) H

noncomputable def qdecode (x : ℝ) := Real.ofDigits (Function.invFun qval x)

lemma qdecode_val (a : Bits) : qdecode (qval a) = Real.ofDigits a := by
  rw [qdecode, Function.leftInverse_invFun qinj]

private lemma qdist (a b : Bits) :
    |Real.ofDigits a - Real.ofDigits b| ≤ 2 * Real.sqrt |qval a - qval b| := by
  by_cases h : a = b
  · simp [h]
  obtain ⟨n, hn, hne⟩ := bits_split h
  have H := Real.abs_ofDigits_sub_ofDigits_le hn
  have G := qsep hn hne
  have E : (((2:ℝ)^n)⁻¹)^2 = (4:ℝ)⁻¹ ^ n := by
    rw [← inv_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
  have H0 : 0 ≤ ((2:ℝ)^n)⁻¹ := by positivity
  have S := Real.sq_sqrt (abs_nonneg (qval a - qval b))
  have R := Real.sqrt_nonneg |qval a - qval b|
  apply H.trans
  nlinarith [sq_nonneg (((2:ℝ)^n)⁻¹ + 2 * Real.sqrt |qval a - qval b|)]

lemma qholder : HolderOnWith 2 (1/2) qdecode qset := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [qdecode_val, qdecode_val]
  apply (ENNReal.toReal_le_toReal (edist_ne_top _ _) (by finiteness)).mp
  simpa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, edist_dist, Real.dist_eq, Real.sqrt_eq_rpow]
    using qdist a b

lemma qpositive : 0 < Measure.hausdorffMeasure (1/2) qset := by
  by_contra! h
  have h0 := le_antisymm h (by positivity)
  have H := qholder.hausdorffMeasure_image_le (by norm_num) (d := 1) (by norm_num)
  have sub : Icc (0:ℝ) 1 ⊆ qdecode '' qset := by
    intro x hx
    obtain ⟨a, _, ha⟩ := Real.ofDigits_SurjOn (b := 2) (by norm_num) hx
    exact ⟨_, mem_range_self a, (qdecode_val a).trans ha⟩
  have H' := (measure_mono (μ := Measure.hausdorffMeasure (1:ℝ)) sub).trans H
  norm_num [h0, Real.volume_Icc] at H'

lemma qsplit : qset ⊆ (AffineMap.homothety (0:ℝ) (1/4:ℝ)) '' qset ∪
    (AffineMap.homothety (1:ℝ) (1/4:ℝ)) '' qset := by
  rintro _ ⟨a, rfl⟩
  have ht := mem_range_self (f := qval) (fun i => a (i+1))
  by_cases h : a 0 = 0
  · left
    refine ⟨_, ht, ?_⟩
    rw [qstep a, AffineMap.homothety_apply]
    norm_num [qdigit,h]; ring
  · right
    refine ⟨_, ht, ?_⟩
    rw [qstep a, AffineMap.homothety_apply]
    norm_num [qdigit,h]; ring

lemma qnull : volume qset = 0 := by
  have H := (measure_mono (μ := Measure.hausdorffMeasure (1:ℝ)) qsplit).trans
    (measure_union_le _ _)
  rw [hausdorffMeasure_homothety_image (by norm_num) _ (by norm_num),
      hausdorffMeasure_homothety_image (by norm_num) _ (by norm_num)] at H
  have hf : volume qset ≠ ⊤ := qcompact.measure_lt_top.ne
  have C : ‖(1/4:ℝ)‖₊ = (1/4 : ℝ≥0) := by ext; norm_num [Real.norm_eq_abs]
  simp only [hausdorffMeasure_real, NNReal.rpow_one, C, ENNReal.smul_def,
    smul_eq_mul] at H
  have Hr := ENNReal.toReal_mono (by finiteness) H
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at Hr
  norm_num [ENNReal.toReal_mul] at Hr
  exact (ENNReal.toReal_eq_zero_iff _).mp (by have := ENNReal.toReal_nonneg (a := volume qset); linarith) |>.resolve_right hf

end Haus472391

open MeasureTheory Set Filter

namespace Haus472391

private abbrev E := EuclideanSpace ℝ (Fin 1)
private noncomputable def lineIso : ℝ ≃ₗᵢ[ℝ] E := (OrthonormalBasis.singleton (Fin 1) ℝ).repr

private theorem ae_line {d : ℝ} {U : Set ℝ} {P : E → Prop} :
    (∀ᵐ x ∂((Measure.hausdorffMeasure d).restrict (lineIso.symm ⁻¹' U)), P x) ↔
      ∀ᵐ t ∂((Measure.hausdorffMeasure d).restrict U), P (lineIso t) := by
  let i := lineIso.toIsometryEquiv
  let e := i.toHomeomorph.toMeasurableEquiv
  have hmap : Measure.map e ((Measure.hausdorffMeasure d).restrict U) =
      (Measure.hausdorffMeasure d).restrict (lineIso.symm ⁻¹' U) := by
    calc
      _ = (Measure.map e (Measure.hausdorffMeasure d)).restrict (lineIso.symm ⁻¹' U) := by
        rw [e.restrict_map]
        congr 2
        ext t
        change t ∈ U ↔ lineIso.symm (lineIso t) ∈ U
        simp
      _ = _ := congrArg (fun μ : Measure E => μ.restrict (lineIso.symm ⁻¹' U)) (i.map_hausdorffMeasure d)
  rw [← hmap, ← e.map_ae]
  rfl

private theorem deriv_line {f : ℝ → ℝ} {x r : ℝ} (h : HasDerivAt f r x) :
    fderiv ℝ (f ∘ lineIso.symm) (lineIso x) =
      (ContinuousLinearMap.toSpanSingleton ℝ r).comp
        lineIso.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  have ht : HasFDerivAt f (ContinuousLinearMap.toSpanSingleton ℝ r) (lineIso.symm (lineIso x)) := by simpa using h.hasFDerivAt
  exact (ht.comp (lineIso x) lineIso.symm.toContinuousLinearEquiv.hasFDerivAt).fderiv

/-- Real witnesses refute the one-dimensional Euclidean essential-supremum claim. -/
theorem transported_counterexample {U C : Set ℝ} {f : ℝ → ℝ}
    (hU : IsOpen U) (hf : ContinuousOn f U)
    (hd : ∀ᵐ x ∂((Measure.hausdorffMeasure (1/2)).restrict U), DifferentiableAt ℝ f x)
    (hzero : ∀ᵐ x ∂((volume : Measure ℝ).restrict U), HasDerivAt f 0 x)
    (hC : C ⊆ U) (hpos : Measure.hausdorffMeasure (1/2) C ≠ 0)
    (hone : ∀ x ∈ C, HasDerivAt f 1 x) :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 1))) (g : EuclideanSpace ℝ (Fin 1) → ℝ),
      IsOpen Ω ∧ ContinuousOn g Ω ∧
      (∀ᵐ x ∂((Measure.hausdorffMeasure (1/2)).restrict Ω), DifferentiableAt ℝ g x) ∧
      eLpNormEssSup (fderiv ℝ g) ((Measure.hausdorffMeasure (1/2)).restrict Ω) ≠
      eLpNormEssSup (fderiv ℝ g) ((Measure.hausdorffMeasure (1:ℝ)).restrict Ω) := by
  let Ω := lineIso.symm ⁻¹' U
  let g := f ∘ lineIso.symm
  refine ⟨Ω, g, hU.preimage lineIso.symm.continuous, hf.comp lineIso.symm.continuous.continuousOn (fun _ h => h), ?_, ?_⟩
  · apply (ae_line (U:=U) (d:=(1/2:ℝ)) (P:=fun y => DifferentiableAt ℝ g y)).mpr
    filter_upwards [hd] with x hx
    apply DifferentiableAt.comp (g:=f) (f:=⇑lineIso.symm)
    · simpa using hx
    · exact lineIso.symm.toContinuousLinearEquiv.differentiableAt
  · have hz : eLpNormEssSup (fderiv ℝ g) ((Measure.hausdorffMeasure (1:ℝ)).restrict Ω) = 0 := by
      apply (eLpNormEssSup_eq_zero_iff (f:=fderiv ℝ g) (μ:=(Measure.hausdorffMeasure (1:ℝ)).restrict Ω)).mpr
      apply (ae_line (U:=U) (d:=(1:ℝ)) (P:=fun y => fderiv ℝ g y = 0)).mpr
      rw [hausdorffMeasure_real]
      filter_upwards [hzero] with x hx
      simpa [g] using deriv_line hx
    rw [hz]
    intro hcontra
    have hp := (ae_line (U:=U) (d:=(1/2:ℝ)) (P:=fun y => fderiv ℝ g y = 0)).mp ((eLpNormEssSup_eq_zero_iff (f:=fderiv ℝ g) (μ:=(Measure.hausdorffMeasure (1/2)).restrict Ω)).mp hcontra)
    have hbad : ∀ᵐ x ∂((Measure.hausdorffMeasure (1/2)).restrict U), x ∉ C := by
      filter_upwards [hp] with x hx hmem
      change fderiv ℝ (f ∘ lineIso.symm) (lineIso x) = 0 at hx
      rw [deriv_line (hone x hmem)] at hx
      have he := congrArg (fun L : E →L[ℝ] ℝ => L (lineIso 1)) hx
      simp at he
    apply hpos
    have hzC : ((Measure.hausdorffMeasure (1/2)).restrict U) C = 0 := by simpa [ae_iff] using hbad
    rwa [Measure.restrict_apply' hU.measurableSet, inter_eq_self_of_subset_left hC] at hzC

end Haus472391

noncomputable section
open Set Filter
open scoped Topology
namespace FelixHaus

abbrev Grid := ℕ × ℤ

def left (i : Grid) : ℝ := i.2 / (2:ℝ)^i.1
def right (i : Grid) : ℝ := (i.2+1) / (2:ℝ)^i.1

theorem left_lt (i : Grid) : left i < right i := by
  unfold left right
  apply (div_lt_div_iff_of_pos_right (by positivity)).2
  linarith

theorem width (i : Grid) : right i - left i = ((1/2:ℝ)^i.1) := by
  unfold right left
  rw [←sub_div,one_div_pow]
  ring

def nested (i j : Grid) : Prop := left i ≤ left j ∧ right j ≤ right i

theorem nested_of_overlap {i j : Grid} (hi : i.1 ≤ j.1) {x : ℝ}
    (hx : x ∈ Ioo (left i) (right i)) (hy : x ∈ Ioo (left j) (right j)) :
    nested i j := by
  let K : ℤ := 2^(j.1-i.1)
  have hk : 0 < K := by dsimp [K]; positivity
  have eq : (2:ℝ)^j.1 = 2^i.1 * (K:ℝ) := by
    dsimp [K]
    push_cast
    rw [←pow_add,Nat.add_sub_of_le hi]
  have h1 := hx.1.trans hy.2
  have h2 := hy.1.trans hx.2
  dsimp [left,right] at h1 h2 ⊢
  have den : 0 < (2:ℝ)^i.1 := by positivity
  have dK : (0:ℝ) < K := by exact_mod_cast hk
  rw [eq, ←div_div] at h1 h2
  have k1 : (i.2:ℝ)*K < j.2+1 := by
    have h := (lt_div_iff₀ dK).1 h1
    field_simp at h
    linarith
  have k2 : (j.2:ℝ) < ((i.2:ℝ)+1)*K := by
    have h := (div_lt_iff₀ dK).1 h2
    field_simp at h
    linarith
  have z1 : i.2*K < j.2+1 := by exact_mod_cast k1
  have z2 : j.2 < (i.2+1)*K := by exact_mod_cast k2
  have z3 : (i.2:ℝ)*K ≤ j.2 := by exact_mod_cast (show i.2*K ≤ j.2 by omega)
  have z4 : (j.2:ℝ)+1 ≤ ((i.2:ℝ)+1)*K := by exact_mod_cast (show j.2+1 ≤ (i.2+1)*K by omega)
  change left i ≤ left j ∧ right j ≤ right i
  unfold left right
  rw [eq]
  constructor
  · rw [le_div_iff₀ (mul_pos den dK)]
    calc
      _ = (i.2:ℝ)*K := by field_simp
      _ ≤ _ := z3
  · rw [div_le_iff₀ (mul_pos den dK)]
    calc
      _ ≤ ((i.2:ℝ)+1)*K := z4
      _ = _ := by field_simp

def good (C : Set ℝ) (i : Grid) : Prop :=
  ∀ x ∈ C, ∀ y ∈ Icc (left i) (right i), right i - left i ≤ (y-x)^2

def chosen (C : Set ℝ) : Set Grid := {i | good C i ∧
  ∀ j, j.1 < i.1 → nested j i → ¬good C j}

theorem interiors_disjoint {C : Set ℝ} {i j : Grid} (hi : i ∈ chosen C) (hj : j ∈ chosen C)
    (hne : i ≠ j) : Disjoint (Ioo (left i) (right i)) (Ioo (left j) (right j)) := by
  rw [Set.disjoint_left]
  intro x hx hy
  rcases lt_trichotomy i.1 j.1 with h | h | h
  · exact hj.2 i h (nested_of_overlap h.le hx hy) hi.1
  · have hn := nested_of_overlap h.le hx hy
    have hn' := nested_of_overlap h.ge hy hx
    have eq := le_antisymm hn.1 hn'.1
    unfold left at eq
    rw [h] at eq
    have z : i.2 = j.2 := by exact_mod_cast (div_left_inj' (by positivity : (2:ℝ)^j.1 ≠ 0)).1 eq
    exact hne (Prod.ext h z)
  · exact hi.2 j h (nested_of_overlap h.le hy hx) hj.1

def atPoint (n : ℕ) (x : ℝ) : Grid := (n,⌊x*(2:ℝ)^n⌋)

theorem atPoint_bounds (n : ℕ) (x : ℝ) :
    left (atPoint n x) ≤ x ∧ x < right (atPoint n x) := by
  dsimp [left,right,atPoint]
  exact ⟨(div_le_iff₀ (by positivity)).2 (Int.floor_le _),
    (lt_div_iff₀ (by positivity)).2 (Int.lt_floor_add_one _)⟩

theorem good_some {C : Set ℝ} (hC : IsClosed C) {x : ℝ} (hx : x ∉ C) :
    ∃ n, good C (atPoint n x) := by
  obtain ⟨d,hd,hball⟩ := Metric.isOpen_iff.mp hC.isOpen_compl x hx
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (r:= (1/2:ℝ)) (by norm_num) (by norm_num)
  have hn := ((tendsto_order.1 hlim).2 _ (lt_min (by positivity : 0 < d/2) (by positivity : 0 < (d/2)^2))).exists
  obtain ⟨n,hn⟩ := hn
  have hb := atPoint_bounds n x
  refine ⟨n,fun z hz y hy => ?_⟩
  have hdist : d ≤ |z-x| := by
    by_contra! h
    exact (hball (show z ∈ Metric.ball x d by rwa [Metric.mem_ball,Real.dist_eq]) hz)
  have hchord : |y-x| ≤ (1/2:ℝ)^n := by
    change |y-x| ≤ (1/2:ℝ)^(atPoint n x).1
    rw [←width (atPoint n x)]
    exact abs_le.mpr ⟨by linarith [hy.1,hb.2],by linarith [hy.2,hb.1]⟩
  have lower : d/2 ≤ |y-z| := by
    have htri : |z-x| ≤ |y-z| + |y-x| := by
      simpa only [Real.dist_eq,abs_sub_comm z y] using dist_triangle z y x
    linarith [lt_min_iff.mp hn |>.1]
  have hc : (d/2)^2 ≤ (y-z)^2 := by
    have hh := sq_le_sq₀ (show 0 ≤ d/2 by positivity) (abs_nonneg _) |>.2 lower
    simpa using hh
  exact (width _).le.trans ((lt_min_iff.mp hn).2.le.trans hc)

def endpoints := Set.range left ∪ Set.range right

theorem endpoint_countable : endpoints.Countable := (countable_range _).union (countable_range _)

theorem cover_off {C : Set ℝ} (hC : IsClosed C) {x : ℝ} (hx : x ∉ C) (he : x ∉ endpoints) :
    ∃ i ∈ chosen C, x ∈ Ioo (left i) (right i) := by
  classical
  have hg := good_some hC hx
  let n := Nat.find hg
  let i := atPoint n x
  have hI (k : ℕ) : x ∈ Ioo (left (atPoint k x)) (right (atPoint k x)) := by
    have hh := atPoint_bounds k x
    exact ⟨hh.1.lt_of_ne (fun h => he (Or.inl ⟨_,h⟩)),hh.2⟩
  refine ⟨i,⟨Nat.find_spec hg,?_⟩,hI n⟩
  intro j hj hn hgj
  have hxi := hI n
  have hxj : x ∈ Ioo (left j) (right j) := ⟨lt_of_le_of_lt hn.1 hxi.1,hxi.2.trans_le hn.2⟩
  have hk := hI j.1
  have hn₁ := (nested_of_overlap (i:=j) (j:=atPoint j.1 x) le_rfl hxj hk).1
  have hn₂ := (nested_of_overlap (i:=atPoint j.1 x) (j:=j) le_rfl hk hxj).1
  have eq := le_antisymm hn₁ hn₂
  have eq' : j = atPoint j.1 x := by
    refine Prod.ext ?_ ?_
    · rfl
    unfold left at eq
    exact_mod_cast (div_left_inj' (by positivity : (2:ℝ)^j.1 ≠ 0)).1 eq
  exact Nat.find_min hg hj (eq' ▸ hgj)

end FelixHaus

end

open Set MeasureTheory

namespace FelixHaus

def exceptional (D : Set ℝ) : Set ℝ :=
  endpoints ∪ ⋃ i : Grid, (fun t => left i + (right i - left i) * t) '' D

theorem exceptional_hausdorff {D : Set ℝ}
    (hD : Measure.hausdorffMeasure (1/2) D = 0) :
    Measure.hausdorffMeasure (1/2) (exceptional D) = 0 := by
  let _ : NullSingletonClass (Measure.hausdorffMeasure (1/2) : Measure ℝ) :=
    Measure.nullSingletonClass_hausdorff ℝ (by norm_num)
  refine measure_union_null (endpoint_countable.measure_zero _) (measure_iUnion_null fun i => ?_)
  let a := left i
  let b := right i - left i
  have h : LipschitzWith ‖b‖₊ (fun t : ℝ => a + b * t) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [Real.dist_eq, add_sub_add_left_eq_sub, ←mul_sub, abs_mul, coe_nnnorm, Real.norm_eq_abs]
    exact le_rfl
  apply le_antisymm _ bot_le
  have hb := h.hausdorffMeasure_image_le (show (0:ℝ) ≤ 1/2 by norm_num) D
  rwa [hD, mul_zero] at hb

theorem exceptional_volume {D : Set ℝ}
    (hD : Measure.hausdorffMeasure (1/2) D = 0) : volume (exceptional D) = 0 := by
  rw [← hausdorffMeasure_real]
  exact le_antisymm ((Measure.hausdorffMeasure_mono (show (1/2:ℝ) ≤ 1 by norm_num) _).trans_eq
    (exceptional_hausdorff hD)) bot_le

end FelixHaus

noncomputable section
open Set
namespace FelixHaus

def stretch (g : ℝ → ℝ) (i : Grid) (x : ℝ) := left i + (right i-left i) * g ((x-left i)/(right i-left i))

def active (C : Set ℝ) (x : ℝ) := ∃ i ∈ chosen C, x ∈ Ioo (left i) (right i)

def gl (C : Set ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ := by
  classical
  exact if h : active C x then stretch g h.choose x else x

theorem gl_on {C : Set ℝ} {g : ℝ → ℝ} {i : Grid} (hi : i ∈ chosen C)
    {x : ℝ} (hx : x ∈ Ioo (left i) (right i)) : gl C g x = stretch g i x := by
  classical
  have H : active C x := ⟨i,hi,hx⟩
  have eq : H.choose = i := by
    by_contra hn
    exact Set.disjoint_left.1 (interiors_disjoint H.choose_spec.1 hi hn) H.choose_spec.2 hx
  simp only [gl,dif_pos H,eq]

theorem gl_off {C : Set ℝ} {g : ℝ → ℝ} {x : ℝ} (h : ¬active C x) : gl C g x=x := by
  simp [gl,h]

private theorem stretch_range {g : ℝ → ℝ} (hr : ∀ x, g x ∈ Icc (0:ℝ) 1) (i : Grid) (x : ℝ) :
    stretch g i x ∈ Icc (left i) (right i) := by
  have h := hr ((x-left i)/(right i-left i))
  have hp := (sub_pos.mpr (left_lt i)).le
  have a := mul_nonneg hp h.1
  have b := mul_le_mul_of_nonneg_left h.2 hp
  constructor <;> dsimp [stretch] <;> linarith

theorem gl_quad {C : Set ℝ} {g : ℝ → ℝ} (hr : ∀ x, g x ∈ Icc (0:ℝ) 1)
    {z : ℝ} (hz : z ∈ C) (y : ℝ) : |gl C g y-y| ≤ (y-z)^2 := by
  by_cases ha : active C y
  · obtain ⟨i,hi,hy⟩ := ha
    rw [gl_on hi hy]
    have rg := stretch_range hr i y
    exact (abs_le.mpr ⟨by linarith [rg.1,hy.2],by linarith [rg.2,hy.1]⟩ :
      |stretch g i y-y| ≤ right i-left i).trans (hi.1 z hz y ⟨hy.1.le,hy.2.le⟩)
  · simpa only [gl_off ha,sub_self,abs_zero] using sq_nonneg (y-z)

private theorem stretch_mono {g : ℝ → ℝ} (hg : Monotone g) (i : Grid) : Monotone (stretch g i) := by
  intro x y h
  have hw := (sub_pos.mpr (left_lt i)).le
  exact add_le_add_right (mul_le_mul_of_nonneg_left (hg (div_le_div_of_nonneg_right (sub_le_sub_right h _) hw)) hw) _

theorem gl_monotone {C : Set ℝ} {g : ℝ → ℝ} (hg : Monotone g) (hr : ∀ x, g x ∈ Icc (0:ℝ) 1) :
    Monotone (gl C g) := by
  intro x y h
  by_cases hx : active C x
  · obtain ⟨i,hi,hxi⟩ := hx
    rw [gl_on hi hxi]
    have rx := (stretch_range hr i x).2
    by_cases hy : active C y
    · obtain ⟨j,hj,hyj⟩ := hy
      rw [gl_on hj hyj]
      by_cases hij : i=j
      · subst j
        exact stretch_mono hg i h
      · have hd := Set.Ioo_disjoint_Ioo.mp (interiors_disjoint hi hj hij)
        have ry := (stretch_range hr j y).1
        rcases le_max_iff.mp hd with h₁ | h₂ <;> rcases min_le_iff.mp ‹_› with h₃ | h₄ <;>
          linarith [hxi.1,hxi.2,hyj.1,hyj.2]
    · rw [gl_off hy]
      exact rx.trans (le_of_not_gt (fun hyi => hy ⟨i,hi,hxi.1.trans_le h,hyi⟩))
  · rw [gl_off hx]
    by_cases hy : active C y
    · obtain ⟨j,hj,hyj⟩ := hy
      rw [gl_on hj hyj]
      exact le_trans (le_of_not_gt (fun hxj => hx ⟨j,hj,hxj,h.trans_lt hyj.2⟩)) (stretch_range hr j y).1
    · rwa [gl_off hy]

theorem gl_surjective {C : Set ℝ} {g : ℝ → ℝ} (hc : Continuous g) (hz : g 0=0) (ho : g 1=1) :
    Function.Surjective (gl C g) := by
  intro y
  by_cases h : active C y
  · obtain ⟨i,hi,hy⟩ := h
    have hw := sub_pos.mpr (left_lt i)
    have h₀ : stretch g i (left i)=left i := by simp [stretch,hz]
    have h₁ : stretch g i (right i)=right i := by simp [stretch,hw.ne',ho]
    have hcont : Continuous (stretch g i) := by unfold stretch; fun_prop
    have hY : y ∈ Ioo (stretch g i (left i)) (stretch g i (right i)) := by simpa [h₀,h₁] using hy
    obtain ⟨x,hx,he⟩ := intermediate_value_Ioo (left_lt i).le hcont.continuousOn hY
    exact ⟨x,(gl_on hi hx).trans he⟩
  · exact ⟨y,gl_off h⟩

theorem gl_continuous {C : Set ℝ} {g : ℝ → ℝ} (hc : Continuous g) (hm : Monotone g)
    (hz : g 0=0) (ho : g 1=1) (hr : ∀ x, g x ∈ Icc (0:ℝ) 1) : Continuous (gl C g) :=
  (gl_monotone hm hr).continuous_of_surjective (gl_surjective hc hz ho)

end FelixHaus

end

noncomputable section

namespace FelixHaus
open Set Filter MeasureTheory Real
open scoped Topology ENNReal

private abbrev Seq := ℕ → Fin 2
private def digit (b : Fin 2) : Fin 16 := if b = 0 then 0 else 15
private def code (a : Seq) : ℝ := ofDigits (digit ∘ a)
private def value (a : Seq) : Set.Icc (0:ℝ) 1 :=
  ⟨ofDigits a, ofDigits_nonneg _, ofDigits_le_one _⟩

private theorem digits_gap {b n : ℕ} (a c : ℕ → Fin b)
    (h : ∀ i < n, a i = c i) :
    (((b:ℝ)^(n+1))⁻¹ * ((c n:ℝ) - a n - 1)) ≤ ofDigits c - ofDigits a := by
  have hh : ∑ i ∈ Finset.range n, ofDigitsTerm a i = ∑ i ∈ Finset.range n, ofDigitsTerm c i :=
    Finset.sum_congr rfl (fun i hi => by simp [ofDigitsTerm, h i (Finset.mem_range.mp hi)])
  rw [ofDigits_eq_sum_add_ofDigits a (n+1),ofDigits_eq_sum_add_ofDigits c (n+1),
    Finset.sum_range_succ,Finset.sum_range_succ,hh]
  have t := sub_nonneg.mpr (ofDigits_nonneg (fun i => c (i + (n+1))))
  have u := ofDigits_le_one (fun i => a (i + (n+1)))
  dsimp only [ofDigitsTerm]
  nlinarith [mul_nonneg (show 0 ≤ ((b:ℝ)^(n+1))⁻¹ by positivity)
    (show 0 ≤ ofDigits (fun i => c (i + (n+1))) - ofDigits (fun i => a (i + (n+1))) + 1 by linarith)]

private theorem value_mono {a b : Seq} (hab : code a ≤ code b) : value a ≤ value b := by
  classical
  by_cases he : a = b
  · exact he ▸ le_rfl
  have hex : ∃ n, a n ≠ b n := Function.ne_iff.mp he
  let n := Nat.find hex
  have hp (i) (hi : i < n) : a i = b i := not_not.mp (Nat.find_min hex hi)
  have hn : a n ≠ b n := Nat.find_spec hex
  have both (v : Fin 2) : v = 0 ∨ v = 1 := by fin_cases v <;> decide
  have ha := both (a n)
  have hb := both (b n)
  rcases ha with h₁ | h₁ <;> rcases hb with h₂ | h₂
  · exact (hn (h₁.trans h₂.symm)).elim
  · have h := digits_gap a b hp
    norm_num [h₁,h₂] at h
    exact h
  · have h := digits_gap (digit ∘ b) (digit ∘ a) (n:=n) (fun i hi => by simp [hp i hi])
    change ofDigits (digit ∘ a) ≤ ofDigits (digit ∘ b) at hab
    simp only [Function.comp_apply,h₁,h₂] at h
    norm_num [digit] at h
    have z : 0 < ((16:ℝ)^(n+1))⁻¹ := by positivity
    linarith
  · exact (hn (h₁.trans h₂.symm)).elim

private def stairs (x : ℝ) : Set.Icc (0:ℝ) 1 :=
  ⨆ a : Seq, ⨆ _ : code a ≤ x, value a

private theorem stairs_mono : Monotone stairs := by
  intro x y hxy
  apply iSup_le
  intro a
  apply iSup_le
  intro h
  exact le_iSup_of_le a (le_iSup_of_le (h.trans hxy) le_rfl)

private theorem stairs_code (a : Seq) : stairs (code a) = value a := by
  apply le_antisymm
  · exact iSup_le (fun _ => iSup_le (fun h => value_mono h))
  · exact le_iSup_of_le a (le_iSup_of_le le_rfl le_rfl)

private theorem stairs_continuous : Continuous stairs := by
  apply stairs_mono.continuous_of_surjective
  intro y
  obtain ⟨a, _, ha⟩ := (ofDigits_SurjOn (b:=2) (by decide)) y.2
  exact ⟨code a, (stairs_code a).trans (Subtype.ext ha)⟩

private theorem code_cont : Continuous code :=
  continuous_ofDigits.comp (continuous_pi (fun n => (continuous_of_discreteTopology (f:=digit)).comp (continuous_apply n)))

private theorem stairs_zero : (stairs 0 : ℝ) = 0 := by
  let a : Seq := fun _ => 0
  have ha : code a = 0 := by simp [code,a,digit,ofDigits,ofDigitsTerm]
  have hh := stairs_code a
  rw [ha] at hh
  rw [hh]
  simp [value,a,ofDigits,ofDigitsTerm]

private theorem stairs_one : (stairs 1 : ℝ) = 1 := by
  let a : Seq := fun _ => 1
  have ha : code a = 1 := by
    convert! (ofDigits_const_last_eq_one' (b:=16) (by decide)) using 1
  have hh := stairs_code a
  rw [ha] at hh
  rw [hh]
  exact ofDigits_const_last_eq_one' (b:=2) (by decide)

private theorem locally_stairs {x : ℝ} (hx : x ∉ range code) :
    HasDerivAt (fun y => (stairs y : ℝ)) 0 x := by
  have hopen := (isCompact_range code_cont).isClosed.isOpen_compl
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hopen x hx
  apply (hasDerivAt_const x (stairs x : ℝ)).congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy
  have eq (a : Seq) : code a ≤ y ↔ code a ≤ x := by
    by_contra hc
    have h : code a ∈ Metric.ball x ε := by
      simp only [Metric.mem_ball,Real.dist_eq,abs_lt] at hy ⊢
      grind
    exact hball h ⟨a,rfl⟩
  simp only [stairs,eq]

private def cylinder (n : ℕ) (w : Fin n → Fin 2) : Set ℝ :=
  {x | ∃ b : Seq, code b = x ∧ ∀ i : Fin n, b i = w i}

private theorem cylinder_diam (n : ℕ) (w : Fin n → Fin 2) :
    Metric.ediam (cylinder n w) ≤ ENNReal.ofReal ((1/16:ℝ)^n) := by
  apply Metric.ediam_le_iff.mpr
  rintro _ ⟨a,rfl,ha⟩ _ ⟨b,rfl,hb⟩
  rw [edist_dist, Real.dist_eq]
  apply ENNReal.ofReal_le_ofReal
  have h := abs_ofDigits_sub_ofDigits_le (x:=digit ∘ a) (y:=digit ∘ b) (n:=n)
    (fun i hi => congrArg digit ((ha ⟨i,hi⟩).trans (hb ⟨i,hi⟩).symm))
  simpa [code,div_pow] using h

private theorem code_null : Measure.hausdorffMeasure (1/2:ℝ) (range code) = 0 := by
  let δ (n : ℕ) := ENNReal.ofReal ((1/16:ℝ)^n)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ, Function.comp_def, ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/16:ℝ)) (by norm_num))
  have h := Measure.hausdorffMeasure_le_liminf_sum (1/2:ℝ) (range code) δ hδ cylinder
    (Eventually.of_forall cylinder_diam) (Eventually.of_forall (fun n => by
      rintro _ ⟨a,rfl⟩
      exact mem_iUnion.mpr ⟨fun i => a i, a, rfl, fun _ => rfl⟩))
  have root (n : ℕ) : δ n ^ (1/2:ℝ) = ENNReal.ofReal ((1/4:ℝ)^n) := by
    change ENNReal.ofReal ((1/16:ℝ)^n) ^ (1/2:ℝ) = _
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← Real.sqrt_eq_rpow]
    have he : (1/16:ℝ)^n = ((1/4:ℝ)^n)^2 := by
      rw [← pow_mul, Nat.mul_comm n 2, pow_mul]
      norm_num
    rw [he,Real.sqrt_sq (by positivity)]
  have bound (n : ℕ) :
      (∑ w : Fin n → Fin 2, Metric.ediam (cylinder n w) ^ (1/2:ℝ)) ≤
      ENNReal.ofReal ((1/2:ℝ)^n) := by
    calc
      _ ≤ ∑ _w : Fin n → Fin 2, (δ n) ^ (1/2:ℝ) :=
        Finset.sum_le_sum (fun w _ => ENNReal.rpow_le_rpow (cylinder_diam n w) (by norm_num))
      _ = _ := by
        simp only [root,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
          nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
        rw [show (2:ℝ≥0∞)^n = ENNReal.ofReal ((2:ℝ)^n) by simp [ENNReal.ofReal_pow],
          ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
        norm_num
  have lim : Tendsto (fun n : ℕ => ENNReal.ofReal ((1/2:ℝ)^n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num))
  apply le_antisymm _ bot_le
  exact h.trans ((liminf_le_liminf (Eventually.of_forall bound)).trans_eq lim.liminf_eq)

/-- A monotone Cantor staircase supported on a set of zero half-dimensional Hausdorff measure. -/
theorem exists_thin_stairs :
    ∃ (g : ℝ → ℝ) (D : Set ℝ), Continuous g ∧ Monotone g ∧ g 0 = 0 ∧ g 1 = 1 ∧
      (∀ x, g x ∈ Icc (0:ℝ) 1) ∧ Measure.hausdorffMeasure (1/2:ℝ) D = 0 ∧
      ∀ x ∉ D, HasDerivAt g 0 x :=
  ⟨fun x => (stairs x : ℝ), range code, continuous_subtype_val.comp stairs_continuous,
    fun _ _ h => stairs_mono h, stairs_zero, stairs_one, fun x => (stairs x).2,
    code_null, fun _ h => locally_stairs h⟩

end FelixHaus

end

open Set Filter
open scoped Topology

namespace FelixHaus

theorem deriv_one_of_quadratic {f : ℝ → ℝ} {z : ℝ}
    (h : ∀ y, |f y - y| ≤ (y - z)^2) : HasDerivAt f 1 z := by
  have hfix : f z = z := sub_eq_zero.mp (by simpa using h z)
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds z hc] with y hy
  have habs : |y-z| < c := by simpa [Metric.mem_ball, Real.dist_eq] using hy
  simp only [hfix, smul_eq_mul, mul_one, Real.norm_eq_abs]
  calc
    |f y - z - (y-z)| = |f y-y| := by ring_nf
    _ ≤ (y-z)^2 := h y
    _ = |y-z| * |y-z| := by rw [← sq, sq_abs]
    _ ≤ c * |y-z| := mul_le_mul_of_nonneg_right habs.le (abs_nonneg _)

theorem deriv_zero_of_interval_scale {f g : ℝ → ℝ} {a b x : ℝ}
    (hx : x ∈ Set.Ioo a b)
    (he : ∀ y ∈ Set.Ioo a b, f y = a + (b-a)*g ((y-a)/(b-a)))
    (hg : HasDerivAt g 0 ((x-a)/(b-a))) : HasDerivAt f 0 x := by
  have hd : HasDerivAt (fun y : ℝ => (y-a)/(b-a)) (1/(b-a)) x :=
    ((hasDerivAt_id x).sub_const a).div_const _
  have hf : HasDerivAt (fun y : ℝ => a+(b-a)*g ((y-a)/(b-a))) 0 x := by
    simpa [Function.comp_def] using ((hg.comp x hd).const_mul (b-a)).const_add a
  apply hf.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  exact he y hy

end FelixHaus

open Set MeasureTheory
open scoped ENNReal Topology

namespace FelixHaus

theorem line_example :
    ∃ f : ℝ → ℝ, Continuous f ∧
      (∀ᵐ x ∂(Measure.hausdorffMeasure (1/2) : Measure ℝ), DifferentiableAt ℝ f x) ∧
      (∀ᵐ x : ℝ, HasDerivAt f 0 x) ∧
      ∀ x ∈ Haus472391.qset, HasDerivAt f 1 x := by
  obtain ⟨g,D,hg,hm,hzero,hone,hr,hD,hder⟩ := exists_thin_stairs
  let C := Haus472391.qset
  let f := gl C g
  have der1 {x : ℝ} (hx : x ∈ C) : HasDerivAt f 1 x :=
    deriv_one_of_quadratic (gl_quad hr hx)
  have der0 {x : ℝ} (hx : x ∉ C) (he : x ∉ exceptional D) : HasDerivAt f 0 x := by
    have hep : x ∉ endpoints := fun h => he (Or.inl h)
    obtain ⟨i,hi,hxi⟩ := cover_off Haus472391.qcompact.isClosed hx hep
    apply deriv_zero_of_interval_scale hxi (fun y hy => gl_on hi hy)
    apply hder
    intro hmem
    apply he
    right
    apply mem_iUnion.mpr
    refine ⟨i,(x-left i)/(right i-left i),hmem,?_⟩
    have hwidth := (sub_pos.mpr (left_lt i)).ne'
    field_simp
    ring
  refine ⟨f,gl_continuous hg hm hzero hone hr,?_,?_,fun x hx => der1 hx⟩
  · have good_ae : ∀ᵐ x ∂(Measure.hausdorffMeasure (1/2): Measure ℝ), x ∉ exceptional D := by
      simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using exceptional_hausdorff hD
    filter_upwards [good_ae] with x hx
    by_cases hc : x ∈ C
    · exact (der1 hc).differentiableAt
    · exact (der0 hc hx).differentiableAt
  · have good_ae : ∀ᵐ x : ℝ, x ∉ exceptional D := by
      simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using exceptional_volume hD
    have good_c : ∀ᵐ x : ℝ, x ∉ C := by
      simpa only [ae_iff,not_not,Set.ofPred_mem_eq,C] using Haus472391.qnull
    filter_upwards [good_ae,good_c] with x he hx
    exact der0 hx he

end FelixHaus

theorem FelixHaus.counterE :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 1))) (g : EuclideanSpace ℝ (Fin 1) → ℝ),
      IsOpen Ω ∧ ContinuousOn g Ω ∧
      (∀ᵐ x ∂((Measure.hausdorffMeasure (1/2)).restrict Ω), DifferentiableAt ℝ g x) ∧
      eLpNormEssSup (fderiv ℝ g) ((Measure.hausdorffMeasure (1/2)).restrict Ω) ≠
      eLpNormEssSup (fderiv ℝ g) ((Measure.hausdorffMeasure (1:ℝ)).restrict Ω) := by
  obtain ⟨f,hc,hd,hz,ho⟩ := FelixHaus.line_example
  have dU : ∀ᵐ x ∂((Measure.hausdorffMeasure (1/2) : Measure ℝ).restrict univ), DifferentiableAt ℝ f x := by rwa [Measure.restrict_univ]
  have zU : ∀ᵐ x ∂((volume : Measure ℝ).restrict univ), HasDerivAt f 0 x := by rwa [Measure.restrict_univ]
  exact Haus472391.transported_counterexample (U:=univ) (C:=Haus472391.qset) (f:=f) isOpen_univ
    hc.continuousOn dU zU (subset_univ Haus472391.qset) Haus472391.qpositive.ne' ho
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472391.main) := by
  intro H
  obtain ⟨Ω,g,hΩ,hg,hD,he⟩ := FelixHaus.counterE
  have hh := H 1 (1/2) (by norm_num) (by norm_num) Ω g hΩ hg hD
  exact he (by simpa only [Nat.cast_one] using hh)

