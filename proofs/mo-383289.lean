import OMAStatements.S_mo_383289

section
namespace FelixBall

open MeasureTheory Set Metric
open scoped ENNReal

abbrev CrossSpace (k : ℕ) := EuclideanSpace ℝ (Fin k)
abbrev BallSpace (k : ℕ) := ℝ × CrossSpace k

def unitBall (k : ℕ) : Set (BallSpace k) :=
  {p | p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ 1}

noncomputable def ambientVolume (k : ℕ) : Measure (BallSpace k) :=
  (volume : Measure ℝ).prod (volume : Measure (CrossSpace k))

noncomputable def ballLaw (k : ℕ) : Measure (BallSpace k) :=
  ((ambientVolume k) (unitBall k))⁻¹ • (ambientVolume k).restrict (unitBall k)

noncomputable def crossWeight (k : ℕ) (x : ℝ) : ℝ := (Real.sqrt (1 - x^2))^k

def slab (k : ℕ) (a b : ℝ) : Set (BallSpace k) :=
  unitBall k ∩ Prod.fst ⁻¹' Icc a b

theorem unitBall_measurable (k : ℕ) : MeasurableSet (unitBall k) := by
  exact measurableSet_le (by fun_prop) measurable_const

theorem crossWeight_continuous (k : ℕ) : Continuous (crossWeight k) := by
  unfold crossWeight
  fun_prop

theorem crossWeight_nonneg (k : ℕ) (x : ℝ) : 0 ≤ crossWeight k x := by
  exact pow_nonneg (Real.sqrt_nonneg _) _

theorem crossWeight_pos_mass (k : ℕ) : 0 < ∫ x in (0 : ℝ)..1, crossWeight k x := by
  apply intervalIntegral.integral_pos (by norm_num) (crossWeight_continuous k).continuousOn
    (fun x _ => crossWeight_nonneg k x)
  exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [crossWeight]⟩

private theorem section_eq (k : ℕ) {a b x : ℝ}
    (ha : -1 ≤ a) (hb : b ≤ 1) (hx : x ∈ Icc a b) :
    Prod.mk x ⁻¹' slab k a b = closedBall 0 (Real.sqrt (1-x^2)) := by
  have hn : 0 ≤ 1-x^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 1+x by linarith [hx.1]) (show 0 ≤ 1-x by linarith [hx.2])]
  ext y
  change (x^2 + ‖y‖^2 ≤ 1 ∧ x ∈ Icc a b) ↔ _
  rw [and_iff_left hx, mem_closedBall_zero_iff, Real.le_sqrt (norm_nonneg _) hn]
  constructor <;> intro h <;> linarith

theorem slab_volume (k : ℕ) {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ambientVolume k (slab k a b) = ENNReal.ofReal (∫ x in a..b, crossWeight k x) *
      volume (closedBall (0 : CrossSpace k) 1) := by
  have hm : MeasurableSet (slab k a b) :=
    (unitBall_measurable k).inter (measurable_fst measurableSet_Icc)
  rw [ambientVolume, Measure.prod_apply hm]
  calc
    _ = ∫⁻ x : ℝ, (Icc a b).indicator
          (fun v => ENNReal.ofReal (crossWeight k v) * volume (closedBall (0 : CrossSpace k) 1)) x := by
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ Icc a b
      · rw [indicator_of_mem hx, section_eq k ha hb hx, Measure.addHaar_closedBall' _ _ (Real.sqrt_nonneg _)]
        simp [crossWeight]
      · rw [indicator_of_notMem hx]
        suffices Prod.mk x ⁻¹' slab k a b = ∅ by rw [this, measure_empty]
        exact eq_empty_iff_forall_notMem.mpr fun y hy => hx hy.2
    _ = _ := by
      rw [lintegral_indicator measurableSet_Icc,
        lintegral_mul_const _ ((crossWeight_continuous k).measurable.ennreal_ofReal),
        ← ofReal_integral_eq_lintegral_ofReal (crossWeight_continuous k).continuousOn.integrableOn_Icc
          (Filter.Eventually.of_forall (crossWeight_nonneg k)),
        integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]

theorem unitBall_fst_mem {k : ℕ} {p : BallSpace k} (hp : p ∈ unitBall k) : p.1 ∈ Icc (-1 : ℝ) 1 := by
  change p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ 1 at hp
  constructor <;> nlinarith [sq_nonneg ‖p.2‖, sq_nonneg (p.1 + 1), sq_nonneg (p.1 - 1)]

theorem whole_volume (k : ℕ) :
    ambientVolume k (unitBall k) = ENNReal.ofReal (2 * ∫ x in (0:ℝ)..1, crossWeight k x) *
      volume (closedBall (0 : CrossSpace k) 1) := by
  have hsl : slab k (-1) 1 = unitBall k :=
    inter_eq_left.mpr fun _ hp => unitBall_fst_mem hp
  rw [← hsl, slab_volume k (by norm_num) (by norm_num) (by norm_num)]
  congr 2
  have hneg := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := 1) (f := crossWeight k)
  simp only [crossWeight, neg_sq, neg_zero] at hneg
  have h := intervalIntegral.integral_add_adjacent_intervals
    ((crossWeight_continuous k).intervalIntegrable (μ := volume) (a := -1) (b := 0))
    ((crossWeight_continuous k).intervalIntegrable (μ := volume) (a := 0) (b := 1))
  unfold crossWeight at h ⊢
  linarith

theorem whole_volume_pos (k : ℕ) : 0 < ambientVolume k (unitBall k) := by
  rw [whole_volume]
  exact ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) (crossWeight_pos_mass k)),
    measure_closedBall_pos _ _ zero_lt_one⟩

theorem whole_volume_lt_top (k : ℕ) : ambientVolume k (unitBall k) < ⊤ := by
  rw [whole_volume]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top

instance ballLaw_probability (k : ℕ) : IsProbabilityMeasure (ballLaw k) := by
  constructor
  simp [ballLaw, ENNReal.inv_mul_cancel (whole_volume_pos k).ne' (whole_volume_lt_top k).ne]

theorem ballLaw_Iic_interval (k : ℕ) {t : ℝ} (ht : -1 ≤ t) (ht' : t ≤ 1) :
    (ballLaw k).real (Prod.fst ⁻¹' Iic t) =
      (∫ x in (-1:ℝ)..t, crossWeight k x) / (2 * ∫ x in (0:ℝ)..1, crossWeight k x) := by
  have hm : MeasurableSet (Prod.fst ⁻¹' Iic t : Set (BallSpace k)) := measurable_fst measurableSet_Iic
  have hsl : (Prod.fst ⁻¹' Iic t) ∩ unitBall k = slab k (-1) t := by
    ext p
    constructor
    · rintro ⟨htp,hp⟩
      exact ⟨hp, (unitBall_fst_mem hp).1, htp⟩
    · rintro ⟨hp,hp'⟩
      exact ⟨hp'.2,hp⟩
  rw [measureReal_def, ballLaw, Measure.smul_apply, Measure.restrict_apply hm, hsl,
    whole_volume, slab_volume k (by norm_num) ht ht']
  simp only [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (show 0 ≤ 2 * ∫ x in (0:ℝ)..1, crossWeight k x by
      positivity [crossWeight_pos_mass k]),
    ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg_of_forall ht (crossWeight_nonneg k))]
  have hc := ENNReal.toReal_pos (measure_closedBall_pos (volume : Measure (CrossSpace k)) 0 zero_lt_one).ne'
    measure_closedBall_lt_top.ne
  field_simp [ne_of_gt hc, ne_of_gt (crossWeight_pos_mass k)]

theorem ballLaw_Iic (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (ballLaw k).real (Prod.fst ⁻¹' Iic t) =
      1 / 2 + (∫ x in (0:ℝ)..t, (Real.sqrt (1 - x^2))^k) /
        (2 * ∫ x in (0:ℝ)..1, (Real.sqrt (1 - x^2))^k) := by
  rw [ballLaw_Iic_interval k (by linarith) ht']
  have hneg := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := 1) (f := crossWeight k)
  simp only [crossWeight, neg_sq, neg_zero] at hneg
  have h := intervalIntegral.integral_add_adjacent_intervals
    ((crossWeight_continuous k).intervalIntegrable (μ := volume) (a := -1) (b := 0))
    ((crossWeight_continuous k).intervalIntegrable (μ := volume) (a := 0) (b := t))
  have hnt := (crossWeight_pos_mass k).ne'
  unfold crossWeight at h hnt ⊢
  rw [← h, ← hneg]
  field_simp

end FelixBall
end

section
namespace FelixBall
open MeasureTheory Set Metric Filter
open scoped ENNReal

noncomputable def thresholdLaw : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (-1:ℝ) 1)
noncomputable def sampleLaw (k n : ℕ) : Measure (Fin n → BallSpace k) :=
  Measure.pi fun _ => ballLaw k

instance sampleLaw_probability (k n : ℕ) : IsProbabilityMeasure (sampleLaw k n) := by
  unfold sampleLaw
  infer_instance

instance thresholdLaw_probability : IsProbabilityMeasure thresholdLaw := by
  constructor
  simp [thresholdLaw, Real.volume_Icc]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

def rejectEvent (k n : ℕ) : Set (ℝ × (Fin n → BallSpace k)) :=
  {p | (∀ i, (p.2 i).1 < p.1) ∨ (∀ i, p.1 < (p.2 i).1)}

noncomputable def probReject (k n : ℕ) : ℝ :=
  (thresholdLaw.prod (sampleLaw k n)).real (rejectEvent k n)

noncomputable def coordCDF (k : ℕ) (t : ℝ) : ℝ :=
  (ballLaw k).real (Prod.fst ⁻¹' Iic t)

theorem rejectEvent_measurable (k n : ℕ) : MeasurableSet (rejectEvent k n) := by
  change MeasurableSet ({p : ℝ × (Fin n → BallSpace k) | ∀ i, (p.2 i).1 < p.1} ∪
    {p : ℝ × (Fin n → BallSpace k) | ∀ i, p.1 < (p.2 i).1})
  apply MeasurableSet.union <;> rw [ofPred_forall] <;> apply MeasurableSet.iInter <;> intro i <;>
    exact measurableSet_lt (by fun_prop) (by fun_prop)

theorem ballLaw_fst_atom (k : ℕ) (t : ℝ) : ballLaw k (Prod.fst ⁻¹' {t}) = 0 := by
  have hz : ambientVolume k (Prod.fst ⁻¹' {t}) = 0 := by
    have he : Prod.fst ⁻¹' {t} = {t} ×ˢ (univ : Set (CrossSpace k)) := by ext; simp
    rw [he, ambientVolume, Measure.prod_prod]
    simp
  rw [ballLaw, Measure.smul_apply, Measure.restrict_apply (measurable_fst (measurableSet_singleton t))]
  simp [measure_mono_null inter_subset_left hz]

theorem ballLaw_Iio (k : ℕ) (t : ℝ) : (ballLaw k).real (Prod.fst ⁻¹' Iio t) = coordCDF k t := by
  apply measureReal_congr
  have he : ∀ᵐ p : BallSpace k ∂ballLaw k, p.1 ≠ t := by
    rw [ae_iff]
    simpa [Set.preimage] using ballLaw_fst_atom k t
  filter_upwards [he] with p hp
  exact propext (lt_iff_le_and_ne.trans (and_iff_left hp))

theorem ballLaw_Ioi (k : ℕ) (t : ℝ) : (ballLaw k).real (Prod.fst ⁻¹' Ioi t) = 1 - coordCDF k t := by
  exact (show Prod.fst ⁻¹' Ioi t = (Prod.fst ⁻¹' Iic t : Set (BallSpace k))ᶜ by ext; simp).symm ▸
    probReal_compl_eq_one_sub (μ := ballLaw k) (measurable_fst measurableSet_Iic)

private theorem sampleLaw_box (k n : ℕ) (s : Set (BallSpace k)) :
    (sampleLaw k n).real (univ.pi fun _ => s) = (ballLaw k).real s ^ n := by
  simp [sampleLaw, measureReal_def, Measure.pi_pi]

theorem reject_slice (k n : ℕ) (hn : 0<n) (t : ℝ) :
    (sampleLaw k n).real (Prod.mk t ⁻¹' rejectEvent k n) =
      coordCDF k t ^ n + (1-coordCDF k t)^n := by
  let L : Set (Fin n → BallSpace k) := univ.pi fun _ => Prod.fst ⁻¹' Iio t
  let U : Set (Fin n → BallSpace k) := univ.pi fun _ => Prod.fst ⁻¹' Ioi t
  have he : Prod.mk t ⁻¹' rejectEvent k n = L ∪ U := by
    ext X
    simp [L, U, rejectEvent]
  have hd : Disjoint L U := by
    rw [Set.disjoint_left]
    intro X hL hU
    let i : Fin n := ⟨0,hn⟩
    have hl : (X i).1 < t := hL i (mem_univ _)
    have hu : t < (X i).1 := hU i (mem_univ _)
    exact lt_asymm hl hu
  have hm : MeasurableSet U := MeasurableSet.univ_pi fun _ => measurable_fst measurableSet_Ioi
  rw [he, measureReal_union hd hm, show (sampleLaw k n).real L = _ from sampleLaw_box k n _,
    show (sampleLaw k n).real U = _ from sampleLaw_box k n _, ballLaw_Iio, ballLaw_Ioi]

noncomputable def analyticCDF (k : ℕ) (t : ℝ) : ℝ :=
  1/2 + (∫ x in (0:ℝ)..t, crossWeight k x)/(2 * ∫ x in (0:ℝ)..1, crossWeight k x)

theorem coordCDF_eq (k : ℕ) {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) : coordCDF k t = analyticCDF k t := by
  rw [coordCDF, ballLaw_Iic_interval k ht.1 ht.2]
  have hneg := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := 1) (f := crossWeight k)
  simp only [crossWeight, neg_sq, neg_zero] at hneg
  have h := intervalIntegral.integral_add_adjacent_intervals
    ((crossWeight_continuous k).intervalIntegrable (μ := volume) (a := -1) (b := 0))
    ((crossWeight_continuous k).intervalIntegrable (μ := volume) (a := 0) (b := t))
  have hnt := (crossWeight_pos_mass k).ne'
  unfold analyticCDF crossWeight at *
  rw [← h, ← hneg]
  field_simp

theorem analyticCDF_continuous (k : ℕ) : Continuous (analyticCDF k) := by
  have h := intervalIntegral.continuous_primitive (μ := volume) ((crossWeight_continuous k).intervalIntegrable) 0
  unfold analyticCDF
  fun_prop

theorem analyticCDF_neg (k : ℕ) (t : ℝ) : analyticCDF k (-t) = 1 - analyticCDF k t := by
  have h := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := t) (f := crossWeight k)
  simp only [crossWeight, neg_sq, neg_zero] at h
  unfold analyticCDF crossWeight
  rw [intervalIntegral.integral_symm (b := (0:ℝ)) (a := -t), ← h]
  ring

theorem probReject_eq (k n : ℕ) (hn : 0 < n) : probReject k n =
    ∫ t in (0:ℝ)..1, coordCDF k t ^ n + (1-coordCDF k t)^n := by
  let G (t : ℝ) := analyticCDF k t ^ n + (1-analyticCDF k t)^n
  have hGc : Continuous G := ((analyticCDF_continuous k).pow n).add ((continuous_const.sub (analyticCDF_continuous k)).pow n)
  have hGe : ∀ t, G (-t) = G t := by
    intro t
    simp only [G, analyticCDF_neg, sub_sub_cancel]
    ac_rfl
  have hmeas := rejectEvent_measurable k n
  have hnint := integral_toReal (μ := thresholdLaw)
    (measurable_measure_prodMk_left (ν := sampleLaw k n) hmeas).aemeasurable
    (Eventually.of_forall fun t => measure_lt_top (sampleLaw k n) (Prod.mk t ⁻¹' rejectEvent k n))
  have hev : ∀ t ∈ Icc (-1:ℝ) 1, (sampleLaw k n).real (Prod.mk t ⁻¹' rejectEvent k n) = G t :=
    fun t ht => by rw [reject_slice k n hn, coordCDF_eq k ht]
  rw [probReject, measureReal_def, Measure.prod_apply hmeas, ← hnint]
  change (∫ t, (sampleLaw k n).real (Prod.mk t ⁻¹' rejectEvent k n) ∂thresholdLaw) = _
  rw [thresholdLaw, integral_smul_measure, setIntegral_congr_fun measurableSet_Icc hev,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  have he := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := 1) (f := G)
  simp only [hGe, neg_zero] at he
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hGc.intervalIntegrable (μ := volume) (a := -1) (b := 0))
    (hGc.intervalIntegrable (μ := volume) (a := 0) (b := 1))
  rw [← hadd, ← he]
  have hfinal : (∫ t in (0:ℝ)..1, coordCDF k t ^ n + (1-coordCDF k t)^n) = ∫ t in (0:ℝ)..1, G t := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (0:ℝ) 1 := by simpa using ht
    dsimp only [G]
    rw [coordCDF_eq k ⟨by linarith [ht'.1], ht'.2⟩]
  rw [hfinal]
  simp
  ring

end FelixBall
end

section
namespace FelixBall
open Set

/-- Coordinate hyperplanes fail to hit a finite convex hull exactly when
every sample lies strictly to one side. -/
theorem rejectEvent_iff_misses {k n : ℕ} (t : ℝ) (X : Fin n → BallSpace k) :
    (t,X) ∈ rejectEvent k n ↔
      Disjoint (convexHull ℝ (Set.range X)) {p : BallSpace k | p.1 = t} := by
  let l := LinearMap.fst ℝ ℝ (CrossSpace k)
  have him : l '' convexHull ℝ (range X) = convexHull ℝ (range (fun i => (X i).1)) := by
    rw [l.image_convexHull, ← range_comp]
    rfl
  have hmiss : Disjoint (convexHull ℝ (range X)) {p : BallSpace k | p.1 = t} ↔
      t ∉ convexHull ℝ (range (fun i => (X i).1)) := by
    rw [← him, Set.disjoint_left]
    constructor
    · rintro h ⟨y,hy,ht⟩
      exact h hy ht
    · rintro h y hy ht
      exact h ⟨y,hy,ht⟩
  rw [hmiss]
  change ((∀ i, (X i).1 < t) ∨ ∀ i, t < (X i).1) ↔ _
  constructor
  · rintro (h | h) ht
    · have hsub : range (fun i => (X i).1) ⊆ Iio t := by rintro _ ⟨i,rfl⟩; exact h i
      exact (lt_irrefl t) (convexHull_min hsub (convex_Iio t) ht)
    · have hsub : range (fun i => (X i).1) ⊆ Ioi t := by rintro _ ⟨i,rfl⟩; exact h i
      exact (lt_irrefl t) (convexHull_min hsub (convex_Ioi t) ht)
  · intro h
    by_contra! hc
    obtain ⟨i,hi⟩ := hc.2
    obtain ⟨j,hj⟩ := hc.1
    have vi := subset_convexHull ℝ _ (Set.mem_range_self (f := fun i => (X i).1) i)
    have vj := subset_convexHull ℝ _ (Set.mem_range_self (f := fun i => (X i).1) j)
    exact h ((convex_convexHull ℝ _).ordConnected.out vi vj ⟨hi,hj⟩)

end FelixBall
end

section
namespace FelixBallBounds
open MeasureTheory Set intervalIntegral
noncomputable section

def w (k : ℕ) (u : ℝ) := (Real.sqrt (1-u^2))^k
def z (k : ℕ) := ∫ u in (0:ℝ)..1, w k u
def f (k : ℕ) (t : ℝ) := 1/2 + (∫ u in (0:ℝ)..t, w k u) / (2*z k)
def g (n : ℕ) (v : ℝ) := v^n+(1-v)^n
def rejection (k n : ℕ) := ∫ t in (0:ℝ)..1, g n (f k t)

theorem w_cont (k : ℕ) : Continuous (w k) := by unfold w; fun_prop
theorem w_decr (k : ℕ) : AntitoneOn (w k) (Icc 0 1) := by
  intro x hx y hy hxy
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by nlinarith [hx.1,hy.1])) _
theorem w_nonneg (k : ℕ) (t : ℝ) : 0 ≤ w k t := pow_nonneg (Real.sqrt_nonneg _) _
theorem z_pos (k : ℕ) : 0 < z k := by
  unfold z
  apply intervalIntegral_pos_of_pos_on ((w_cont k).intervalIntegrable _ _) _ zero_lt_one
  intro x hx
  exact pow_pos (Real.sqrt_pos.mpr (by nlinarith [hx.1,hx.2, mul_pos (sub_pos.mpr hx.2) (by linarith [hx.1] : 0 < 1+x)])) _

theorem f_cont (k : ℕ) : Continuous (f k) := by
  have hc := continuous_primitive (μ := volume) ((w_cont k).intervalIntegrable) 0
  unfold f
  fun_prop
theorem f_mono (k : ℕ) : Monotone (f k) := by
  intro a b hab
  have h := intervalIntegral.integral_nonneg (μ:=volume) hab (f:=w k) (fun t _ => w_nonneg k t)
  have he := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) ((w_cont k).intervalIntegrable 0 a)
    ((w_cont k).intervalIntegrable a b)
  have hh : (∫ u in (0:ℝ)..a, w k u) ≤ ∫ u in (0:ℝ)..b, w k u := by linarith
  unfold f
  linarith [div_le_div_of_nonneg_right hh (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (z_pos k).le)]

theorem f_one (k : ℕ) : f k 1 = 1 := by
  unfold f; change 1 / 2 + z k / (2 * z k) = 1
  field_simp [ne_of_gt (z_pos k)]; ring
theorem f_ge (k : ℕ) {t : ℝ} (h : t ∈ Icc 0 1) : (1+t)/2 ≤ f k t := by
  let head := ∫ u in (0:ℝ)..t, w k u
  let tail := ∫ u in t..1, w k u
  have hhead : t * w k t ≤ head := by
    have hm := intervalIntegral.integral_mono_on (μ:=volume) h.1
      (intervalIntegrable_const (c:=w k t)) ((w_cont k).intervalIntegrable 0 t)
      (fun u hu => w_decr k ⟨hu.1,hu.2.trans h.2⟩ h hu.2)
    simpa [head] using hm
  have htail : tail ≤ (1-t) * w k t := by
    have hm := intervalIntegral.integral_mono_on (μ:=volume) h.2
      ((w_cont k).intervalIntegrable t 1) (intervalIntegrable_const (c:=w k t))
      (fun u hu => w_decr k h ⟨h.1.trans hu.1,hu.2⟩ hu.1)
    simpa [tail] using hm
  have hadd : head + tail = z k :=
    intervalIntegral.integral_add_adjacent_intervals ((w_cont k).intervalIntegrable 0 t)
      ((w_cont k).intervalIntegrable t 1)
  have hh : t * z k ≤ head := by
    rw [← hadd]
    nlinarith [mul_le_mul_of_nonneg_left htail h.1,
      mul_le_mul_of_nonneg_left hhead (sub_nonneg.mpr h.2)]
  change (1+t)/2 ≤ 1/2 + head / (2*z k)
  have hd := z_pos k
  field_simp
  linarith

end
end FelixBallBounds
end

section
namespace FelixBallBounds
open MeasureTheory Set intervalIntegral
noncomputable section

theorem g_cont (n : ℕ) : Continuous (g n) := by unfold g; fun_prop
theorem g_mono (n : ℕ) : MonotoneOn (g n) (Icc (1/2 : ℝ) 1) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (g_cont n).continuousOn
    (f' := fun x => (n:ℝ)*x^(n-1) - n*(1-x)^(n-1))
  · intro x _
    have A := hasDerivAt_pow n x
    have B := ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).pow n
    convert (A.add B).hasDerivWithinAt using 1 <;> try rfl
    change (n:ℝ)*x^(n-1) - n*(1-x)^(n-1) =
      n*x^(n-1) + n*(1-x)^(n-1)*(0-1)
    ring
  · intro x hx
    have h := interior_subset hx
    have hh : 1-x ≤ x := by linarith [h.1]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr h.2) hh _) (Nat.cast_nonneg _))

theorem uniform_integral (n : ℕ) :
    (∫ t in (0:ℝ)..1, g n ((1+t)/2)) = 2/((n:ℝ)+1) := by
  let H (t : ℝ) := ((1:ℝ)/2 + 1/2*t)^n
  let L (t : ℝ) := ((1:ℝ)/2 + (-1/2)*t)^n
  have hh := intervalIntegral.integral_comp_add_mul (a:=0) (b:=1) (fun z : ℝ => z^n)
    (by norm_num : (1/2:ℝ) ≠ 0) (1/2)
  have hl := intervalIntegral.integral_comp_add_mul (a:=0) (b:=1) (fun z : ℝ => z^n)
    (by norm_num : (-1/2:ℝ) ≠ 0) (1/2)
  have he (t : ℝ) : g n ((1+t)/2) = H t + L t := by
    unfold g H L; congr 2 <;> ring
  simp_rw [he]
  rw [intervalIntegral.integral_add (f:=H) (g:=L)
    ((by unfold H; fun_prop : Continuous H).intervalIntegrable _ _)
    ((by unfold L; fun_prop : Continuous L).intervalIntegrable _ _)]
  unfold H L
  rw [hh,hl,integral_pow,integral_pow]
  norm_num
  ring

theorem universal (k n : ℕ) : 2 / ((n:ℝ)+1) ≤ rejection k n := by
  rw [← uniform_integral]
  apply intervalIntegral.integral_mono_on zero_le_one
    (((g_cont n).comp (by fun_prop : Continuous (fun t : ℝ => (1+t)/2))).intervalIntegrable _ _)
    (((g_cont n).comp (f_cont k)).intervalIntegrable _ _)
  intro t ht
  have ha : (1+t)/2 ∈ Icc (1/2 : ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hb : f k t ∈ Icc (1/2:ℝ) 1 := ⟨ha.1.trans (f_ge k ht),(f_mono k ht.2).trans_eq (f_one k)⟩
  exact g_mono n ha hb (f_ge k ht)

theorem impossible (k n : ℕ) (hn : 1 < n) : 1/(n:ℝ) < rejection k n := by
  have h : (1:ℝ) < n := by exact_mod_cast hn
  apply lt_of_lt_of_le _ (universal k n)
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; linarith

end
end FelixBallBounds
end

section
namespace FelixBallBounds
open MeasureTheory Set intervalIntegral
noncomputable section

theorem z_lower (k : ℕ) : 1 / ((k:ℝ)+1) ≤ z k := by
  have he := intervalIntegral.integral_comp_sub_left (a:=0) (b:=1) (fun t : ℝ => t^k) 1
  norm_num only [sub_self,sub_zero] at he
  rw [integral_pow] at he
  simp at he
  have h := intervalIntegral.integral_mono_on (μ:=volume) (a:=0) (b:=1) zero_le_one
    (f:=fun t : ℝ => (1-t)^k) (g:=w k) ((by fun_prop : Continuous (fun t : ℝ => (1-t)^k)).intervalIntegrable _ _)
    ((w_cont k).intervalIntegrable _ _) (fun t ht => by
      apply pow_le_pow_left₀ (sub_nonneg.mpr ht.2)
      apply Real.le_sqrt_of_sq_le
      nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)])
  rw [he] at h; simpa [one_div,z] using h

theorem cap_upper (k : ℕ) {b : ℝ} (hb : b ∈ Icc 0 1) :
    1-f k b ≤ ((k:ℝ)+1)/2 * (1-b) * w k b := by
  have hs := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    ((w_cont k).intervalIntegrable 0 b) ((w_cont k).intervalIntegrable b 1)
  have htail := intervalIntegral.integral_mono_on (μ:=volume) hb.2
    ((w_cont k).intervalIntegrable b 1) (intervalIntegrable_const (c:=w k b))
    (fun t ht => w_decr k hb ⟨hb.1.trans ht.1,ht.2⟩ ht.1)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at htail
  have hd := z_pos k
  have hlow := z_lower k
  have hk : 0 < (k:ℝ)+1 := by positivity
  have hden : 1 ≤ ((k:ℝ)+1)*z k := by
    have h := (div_le_iff₀ hk).mp hlow; nlinarith
  have hfac : 0 ≤ (1-b)*w k b := mul_nonneg (sub_nonneg.mpr hb.2) (w_nonneg _ _)
  change (∫ u in (0:ℝ)..b, w k u)+(∫ u in b..1, w k u) = z k at hs
  unfold f
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hden hfac]

theorem finite_need (k n : ℕ) {b p : ℝ} (hb : b ∈ Icc 0 1) (hp : rejection k n ≤ p) :
    2 * (1-b-p) ≤ (n:ℝ) * ((k:ℝ)+1) * (1-b)^2 * w k b := by
  have hfb : 0 ≤ f k b := (show (0:ℝ) ≤ (1+b)/2 by linarith [hb.1]).trans (f_ge k hb)
  have he := one_add_mul_sub_le_pow (show (-1:ℝ) ≤ f k b by linarith) n
  have hge {t : ℝ} (ht : t ∈ Icc b 1) : (f k b)^n ≤ g n (f k t) := by
    have hft := (f_mono k ht.2).trans_eq (f_one k)
    exact le_trans (pow_le_pow_left₀ hfb (f_mono k ht.1) _)
      (le_add_of_nonneg_right (pow_nonneg (sub_nonneg.mpr hft) _))
  have hcon : Continuous (fun t => g n (f k t)) := by unfold g; have := f_cont k; fun_prop
  have hh := intervalIntegral.integral_mono_on (μ:=volume) hb.2
    (intervalIntegrable_const (c := (f k b)^n)) (hcon.intervalIntegrable _ _) (fun t ht => hge ht)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hh
  have hpos : 0 ≤ ∫ t in (0:ℝ)..b, g n (f k t) := by
    apply intervalIntegral.integral_nonneg hb.1
    intro t ht
    have h := f_ge k ⟨ht.1, ht.2.trans hb.2⟩
    have h' := (f_mono k (ht.2.trans hb.2)).trans_eq (f_one k)
    exact add_nonneg (pow_nonneg (by linarith [ht.1]) _) (pow_nonneg (by linarith) _)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hcon.intervalIntegrable 0 b) (hcon.intervalIntegrable b 1)
  change (∫ t in (0:ℝ)..1, g n (f k t)) ≤ p at hp
  have hbound : (1-b)*(f k b)^n ≤ p := by linarith
  have hc := cap_upper k hb
  have cn := mul_le_mul_of_nonneg_left hc (show 0 ≤ (n:ℝ) by positivity)
  nlinarith [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hb.2),
    mul_le_mul_of_nonneg_left cn (sub_nonneg.mpr hb.2)]
end
end FelixBallBounds
end

section
namespace FelixBallBounds
open MeasureTheory Set intervalIntegral Filter
open scoped Topology

theorem z_upper (k : ℕ) : z k ≤ 1 := by
  have h := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := 1) zero_le_one
    ((w_cont k).intervalIntegrable _ _) (intervalIntegrable_const (c := (1 : ℝ)))
    (fun u hu => (w_decr k (show (0:ℝ) ∈ Icc 0 1 by simp) hu hu.1).trans_eq (by simp [w]))
  simpa [z] using h

/-- A rectangle under the cap density retains the sharp exponential rate as c decreases to b. -/
theorem cap_lower_slice (k : ℕ) {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ 1) :
    (c-b)*w k c/2 ≤ 1-f k b := by
  have hs := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((w_cont k).intervalIntegrable 0 b) ((w_cont k).intervalIntegrable b 1)
  change (∫ u in (0:ℝ)..b, w k u) + (∫ u in b..1, w k u) = z k at hs
  have hs' := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((w_cont k).intervalIntegrable b c) ((w_cont k).intervalIntegrable c 1)
  have hrect := intervalIntegral.integral_mono_on (μ := volume) hbc (intervalIntegrable_const (c := w k c))
    ((w_cont k).intervalIntegrable _ _)
    (fun t ht => w_decr k ⟨hb.trans ht.1,ht.2.trans hc⟩ ⟨hb.trans hbc,hc⟩ ht.2)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hrect
  have htail := intervalIntegral.integral_nonneg_of_forall (μ := volume) hc (w_nonneg k)
  have hfac := mul_nonneg (sub_nonneg.mpr hbc) (w_nonneg k c)
  have hz := z_pos k
  have hZ := z_upper k
  unfold f
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hZ hfac]

theorem rejection_upper (k n : ℕ) (hn : 0 < n) {b : ℝ} (hb : b ∈ Icc 0 1) :
    rejection k n ≤ 1-b + 2 * Real.exp (-(n:ℝ)*(1-f k b)) := by
  have hcon : Continuous (fun t => g n (f k t)) := by unfold g; have := f_cont k; fun_prop
  have hbounds {t : ℝ} (ht : t ∈ Icc 0 1) : 1/2 ≤ f k t ∧ f k t ≤ 1 :=
    ⟨(show (1:ℝ)/2 ≤ (1+t)/2 by linarith [ht.1]).trans (f_ge k ht),
      (f_mono k ht.2).trans_eq (f_one k)⟩
  have hhead := intervalIntegral.integral_mono_on (μ := volume) hb.1
    (hcon.intervalIntegrable 0 b) (intervalIntegrable_const (c := 2*(f k b)^n))
    (fun t ht => by
      have ⟨h₁,h₂⟩ := hbounds (show t ∈ Icc 0 1 from ⟨ht.1,ht.2.trans hb.2⟩)
      have htf := f_mono k ht.2
      have ha := pow_le_pow_left₀ (by linarith : 0 ≤ f k t) htf n
      have hc := pow_le_pow_left₀ (sub_nonneg.mpr h₂) (by linarith : 1-f k t ≤ f k b) n
      unfold g
      linarith)
  have htail := intervalIntegral.integral_mono_on (μ := volume) hb.2
    (hcon.intervalIntegrable b 1) (intervalIntegrable_const (c := (1:ℝ)))
    (fun t ht => by
      have ⟨h₁,h₂⟩ := hbounds (show t ∈ Icc 0 1 from ⟨hb.1.trans ht.1,ht.2⟩)
      have ha := pow_le_of_le_one (show 0 ≤ f k t by linarith) h₂ hn.ne'
      have hc := pow_le_of_le_one (sub_nonneg.mpr h₂) (by linarith : 1-f k t ≤ 1) hn.ne'
      unfold g
      linarith)
  have hs := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcon.intervalIntegrable 0 b) (hcon.intervalIntegrable b 1)
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hhead htail
  have he : f k b ^ n ≤ Real.exp (-(n:ℝ)*(1-f k b)) := by
    have hbase : f k b ≤ Real.exp (f k b-1) := by linarith [Real.add_one_le_exp (f k b-1)]
    have h := pow_le_pow_left₀ (by linarith [(hbounds hb).1] : 0 ≤ f k b) hbase n
    rw [← Real.exp_nat_mul] at h
    exact h.trans (Real.exp_le_exp.mpr (by nlinarith))
  unfold rejection
  nlinarith [mul_le_mul_of_nonneg_right hb.2 (pow_nonneg (by linarith [(hbounds hb).1] : 0 ≤ f k b) n)]

end FelixBallBounds
end

section
namespace FelixBallBounds

open Set Filter
open scoped Topology

noncomputable def minSamples (k : ℕ) (p : ℝ) : ℕ :=
  sInf {n : ℕ | 0 < n ∧ rejection k n ≤ p}

private theorem root_pos {c : ℝ} (hc : c ∈ Ioo 0 1) : 0 < Real.sqrt (1-c^2) := by
  apply Real.sqrt_pos.mpr
  nlinarith [mul_pos (sub_pos.mpr hc.2) (show 0 < 1+c by linarith [hc.1])]

/-- A sample size of order (1 / sqrt (1-c^2))^k suffices for every c above 1-p. -/
theorem sufficient_family {p c : ℝ} (hp : p ∈ Ioo 0 1) (hc : c ∈ Ioo (1-p) 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ, ∃ n : ℕ, 0 < n ∧ rejection k n ≤ p ∧
      (n:ℝ) ≤ A / (Real.sqrt (1-c^2))^k := by
  obtain ⟨b,hxb,hbc⟩ := exists_between hc.1
  have hb : b ∈ Icc 0 1 := ⟨by linarith [hp.2],by linarith [hc.2]⟩
  let δ := b+p-1
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδ' : δ < 1 := by dsimp [δ]; linarith [hp.2,hb.2]
  let H := Real.log (2/δ)
  have hH : 0 < H := Real.log_pos ((lt_div_iff₀ hδ).mpr (by linarith))
  let B := H*2/(c-b)
  have hB : 0 < B := div_pos (mul_pos hH (by norm_num)) (sub_pos.mpr hbc)
  refine ⟨B+1,by linarith,fun k => ?_⟩
  have hw : 0 < w k c := pow_pos (root_pos ⟨by linarith [hb.1],hc.2⟩) k
  have hwu : w k c ≤ 1 := (w_decr k (show (0:ℝ) ∈ Icc 0 1 by simp)
    ⟨by linarith [hb.1],hc.2.le⟩ (by linarith [hb.1])).trans_eq (by simp [w])
  let n := ⌊B/w k c⌋₊ + 1
  have hn : 0 < n := Nat.succ_pos _
  have hl : B/w k c ≤ (n:ℝ) := by simpa [n] using (Nat.lt_floor_add_one (B/w k c)).le
  have hu : (n:ℝ) ≤ B/w k c + 1 := by
    simp only [n, Nat.cast_add, Nat.cast_one, add_le_add_iff_right]
    exact Nat.floor_le (div_nonneg hB.le hw.le)
  refine ⟨n,hn,?_, ?_⟩
  · have hmass := cap_lower_slice k hb.1 hbc.le hc.2.le
    have hscale := (div_le_iff₀ hw).mp hl
    have hcrit : H ≤ (n:ℝ)*(1-f k b) := by
      have hbnd := (div_le_iff₀ (sub_pos.mpr hbc)).mp (show H*2/(c-b) ≤ (n:ℝ)*w k c from hscale)
      nlinarith [mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg n)]
    have hsmall := Real.exp_le_exp.mpr (show -(n:ℝ)*(1-f k b) ≤ -H by linarith)
    rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 2/δ)] at hsmall
    have hrec : (2/δ)⁻¹ = δ/2 := by field_simp
    rw [hrec] at hsmall
    have h := rejection_upper k n hn hb
    dsimp [δ] at hsmall
    linarith
  · change (n:ℝ) ≤ (B+1)/w k c
    apply hu.trans
    field_simp
    linarith

theorem minSamples_spec {p : ℝ} (hp : p ∈ Ioo 0 1) (k : ℕ) :
    0 < minSamples k p ∧ rejection k (minSamples k p) ≤ p := by
  obtain ⟨c,hc⟩ := exists_between (show 1-p < 1 by linarith [hp.1])
  obtain ⟨_,_,h⟩ := sufficient_family hp (show c ∈ Ioo (1-p) 1 from hc)
  obtain ⟨n,hn,hp',_⟩ := h k
  exact Nat.sInf_mem (s := {n : ℕ | 0<n ∧ rejection k n ≤ p}) ⟨n,hn,hp'⟩

private theorem min_log_upper {p c : ℝ} (hp : p ∈ Ioo 0 1) (hc : c ∈ Ioo (1-p) 1) :
    ∃ A : ℝ, ∀ k : ℕ, Real.log (minSamples k p : ℝ) ≤
      A - (k:ℝ)*Real.log (Real.sqrt (1-c^2)) := by
  obtain ⟨A,hA,h⟩ := sufficient_family hp hc
  refine ⟨Real.log A, fun k => ?_⟩
  obtain ⟨n,hn,hr,hN⟩ := h k
  have he : minSamples k p ≤ n := Nat.sInf_le (s := {n : ℕ | 0 < n ∧ rejection k n ≤ p}) ⟨hn,hr⟩
  have hlog := Real.log_le_log (show (0:ℝ) < minSamples k p by exact_mod_cast (minSamples_spec hp k).1)
    ((show (minSamples k p : ℝ) ≤ n by exact_mod_cast he).trans hN)
  have hw := root_pos (show c ∈ Ioo 0 1 from ⟨by linarith [hp.2,hc.1],hc.2⟩)
  rwa [Real.log_div hA.ne' (pow_pos hw k).ne', Real.log_pow] at hlog

private theorem min_log_lower {p b : ℝ} (hp : p ∈ Ioo 0 1) (hb : b ∈ Ioo 0 (1-p)) :
    ∃ A : ℝ, ∀ k : ℕ, A - Real.log ((k:ℝ)+1) - (k:ℝ)*Real.log (Real.sqrt (1-b^2)) ≤
      Real.log (minSamples k p : ℝ) := by
  have hb1 : b<1 := by linarith [hp.1,hb.2]
  have hb' : 0 < 1-b := by linarith
  have hw := root_pos (show b ∈ Ioo 0 1 from ⟨hb.1,hb1⟩)
  have hbase : 0 < 2*(1-b-p) := by linarith [hb.2]
  refine ⟨Real.log (2*(1-b-p)) - Real.log ((1-b)^2), fun k => ?_⟩
  have hs := minSamples_spec hp k
  have hpN : (0:ℝ) < minSamples k p := by exact_mod_cast hs.1
  have hineq := Real.log_le_log hbase (finite_need k (minSamples k p) ⟨hb.1.le,hb1.le⟩ hs.2)
  unfold w at hineq
  have hk : 0 < (k:ℝ)+1 := by positivity
  rw [Real.log_mul (show (minSamples k p : ℝ)*((k:ℝ)+1)*(1-b)^2 ≠ 0 by positivity) (pow_pos hw _).ne',
    Real.log_mul (mul_pos hpN hk).ne' (pow_pos hb' 2).ne',
    Real.log_mul hpN.ne' hk.ne', Real.log_pow (Real.sqrt (1-b^2))] at hineq
  linarith

theorem rejection_antitone (k : ℕ) : Antitone (rejection k) := by
  intro n m hnm
  have hc (j : ℕ) : Continuous (fun t => g j (f k t)) := by
    unfold g; have := f_cont k; fun_prop
  apply intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    ((hc m).intervalIntegrable _ _) ((hc n).intervalIntegrable _ _)
  intro t ht
  have h0 : 0 ≤ f k t := by linarith [f_ge k ht,ht.1]
  have h1 := (f_mono k ht.2).trans_eq (f_one k)
  exact add_le_add (pow_le_pow_of_le_one h0 h1 hnm)
    (pow_le_pow_of_le_one (sub_nonneg.mpr h1) (by linarith) hnm)

theorem supercritical (N : ℕ → ℕ) {a p : ℝ} (hp : p ∈ Ioo 0 1)
    (hcut : 1 < a * Real.sqrt (2*p-p^2))
    (hN : ∀ᶠ k in atTop, a^k ≤ (N k : ℝ)) :
    ∀ᶠ k in atTop, rejection k (N k) ≤ p := by
  let t := 1-p
  have ht : t < 1 := by dsimp [t]; linarith [hp.1]
  have he : 1 < a * Real.sqrt (1-t^2) := by
    rwa [show 1-t^2 = 2*p-p^2 by dsimp [t]; ring]
  have hnear : ∀ᶠ c in 𝓝[>] t, 1 < a * Real.sqrt (1-c^2) := by
    have h : Continuous (fun c : ℝ => a*Real.sqrt (1-c^2)) := by fun_prop
    exact (h.continuousAt.tendsto.eventually_const_lt he).filter_mono nhdsWithin_le_nhds
  have hlt : ∀ᶠ c in 𝓝[>] t, c < 1 := (gt_mem_nhds ht).filter_mono nhdsWithin_le_nhds
  have hgt : ∀ᶠ c in 𝓝[>] t, t < c := self_mem_nhdsWithin
  obtain ⟨c,hc1,htc,hc⟩ := (hlt.and (hgt.and hnear)).exists
  obtain ⟨A,_,hs⟩ := sufficient_family hp (show c ∈ Ioo (1-p) 1 from ⟨htc,hc1⟩)
  have hpow := (tendsto_pow_atTop_atTop_of_one_lt hc).eventually_ge_atTop A
  have hw := root_pos (show c ∈ Ioo 0 1 from ⟨by change 1-p<c at htc; linarith [hp.2],hc1⟩)
  filter_upwards [hN,hpow] with k hk hA
  obtain ⟨n,_,hn,hn'⟩ := hs k
  rw [mul_pow] at hA
  have hle := (le_div_iff₀ (pow_pos hw k)).mp hn'
  have hle' : (n:ℝ) ≤ a^k := (le_of_mul_le_mul_right (hle.trans hA) (pow_pos hw k))
  exact (rejection_antitone k (show n ≤ N k by exact_mod_cast hle'.trans hk)).trans hn

private noncomputable def capRate (t : ℝ) := -Real.log (Real.sqrt (1-t^2))

private theorem capRate_cont {x : ℝ} (hx : x ∈ Ioo 0 1) : ContinuousAt capRate x := by
  unfold capRate
  have h := (root_pos hx).ne'
  fun_prop (disch := assumption)

private theorem envelope (A u : ℝ) : Tendsto (fun k : ℕ => (A-(k:ℝ)*u)/((k:ℝ)+1))
    atTop (𝓝 (-u)) := by
  have h0 : Tendsto (fun k : ℕ => 1/((k:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h := (h0.const_mul A).sub ((tendsto_natCast_div_add_atTop (1:ℝ)).mul_const u)
  convert h using 1
  · ext k; ring
  · ring_nf

private theorem envelope_log (A u : ℝ) :
    Tendsto (fun k : ℕ => (A-Real.log ((k:ℝ)+1)-(k:ℝ)*u)/((k:ℝ)+1)) atTop (𝓝 (-u)) := by
  have hnat : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop b] with k hk
    linarith
  have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hnat
  have h := (envelope A u).sub hl
  convert h using 1
  · ext k; dsimp; ring
  · ring_nf

/-- Sharp dimension-normalized logarithmic growth of the minimum positive sample size. -/
theorem sample_exponent {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    Tendsto (fun k : ℕ => Real.log (minSamples k p : ℝ)/((k:ℝ)+1)) atTop
      (𝓝 (-(1/2)*Real.log (2*p-p^2))) := by
  let t := 1-p
  have ht : t ∈ Ioo (0:ℝ) 1 := ⟨by dsimp [t]; linarith,by dsimp [t]; linarith⟩
  have he : capRate t = -(1/2)*Real.log (2*p-p^2) := by
    unfold capRate
    rw [show 1-t^2 = 2*p-p^2 by dsimp [t]; ring, Real.log_sqrt (by nlinarith [mul_pos hp (show 0<2-p by linarith)])]
    ring
  rw [← he, tendsto_order]
  constructor
  · intro x hx
    have hn : ∀ᶠ b in 𝓝[<] t, x < capRate b :=
      ((capRate_cont ht).tendsto.eventually_const_lt hx).filter_mono nhdsWithin_le_nhds
    have hpos : ∀ᶠ b in 𝓝[<] t, 0 < b := (lt_mem_nhds ht.1).filter_mono nhdsWithin_le_nhds
    have hlt : ∀ᶠ b in 𝓝[<] t, b<t := self_mem_nhdsWithin
    obtain ⟨b,hb0,hbt,hxb⟩ := (hpos.and (hlt.and hn)).exists
    obtain ⟨A,hA⟩ := min_log_lower (show p ∈ Ioo 0 1 from ⟨hp,hp'⟩) (show b ∈ Ioo 0 (1-p) from ⟨hb0,hbt⟩)
    have hv := (envelope_log A (Real.log (Real.sqrt (1-b^2)))).eventually_const_lt hxb
    filter_upwards [hv] with k hk
    exact hk.trans_le (div_le_div_of_nonneg_right (hA k) (by positivity))
  · intro x hx
    have hn : ∀ᶠ c in 𝓝[>] t, capRate c < x :=
      ((capRate_cont ht).tendsto.eventually_lt_const hx).filter_mono nhdsWithin_le_nhds
    have hb : ∀ᶠ c in 𝓝[>] t, c < 1 := (gt_mem_nhds ht.2).filter_mono nhdsWithin_le_nhds
    have hgt : ∀ᶠ c in 𝓝[>] t, t<c := self_mem_nhdsWithin
    obtain ⟨c,hc1,htc,hcx⟩ := (hb.and (hgt.and hn)).exists
    obtain ⟨A,hA⟩ := min_log_upper (show p ∈ Ioo 0 1 from ⟨hp,hp'⟩) (show c ∈ Ioo (1-p) 1 from ⟨htc,hc1⟩)
    have hv := (envelope A (Real.log (Real.sqrt (1-c^2)))).eventually_lt_const hcx
    filter_upwards [hv] with k hk
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (hA k) (by positivity)) hk

end FelixBallBounds
end

section
namespace FelixBallTarget
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

def actual (k n : ℕ) : ℝ :=
  (FelixBall.thresholdLaw.prod (FelixBall.sampleLaw k n)).real
    {p | Disjoint (convexHull ℝ (Set.range p.2)) {z : FelixBall.BallSpace k | z.1 = p.1}}

theorem actual_eq (k n : ℕ) (hn : 0 < n) : actual k n = FelixBallBounds.rejection k n := by
  have he : {p : ℝ × (Fin n → FelixBall.BallSpace k) | Disjoint (convexHull ℝ (Set.range p.2))
      {z : FelixBall.BallSpace k | z.1 = p.1}} = FelixBall.rejectEvent k n := by
    ext ⟨t,X⟩
    exact (FelixBall.rejectEvent_iff_misses t X).symm
  unfold actual
  rw [he]
  change FelixBall.probReject k n = _
  rw [FelixBall.probReject_eq k n hn]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0:ℝ) 1 := by simpa using ht
  dsimp only
  rw [FelixBall.coordCDF_eq k ⟨by linarith [ht'.1],ht'.2⟩]
  rfl

theorem dim_one (n : ℕ) : FelixBallBounds.rejection 0 n = 2 / ((n:ℝ)+1) := by
  rw [← FelixBallBounds.uniform_integral]
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  suffices h : FelixBallBounds.f 0 t = (1+t)/2 by rw [h]
  simp [FelixBallBounds.f, FelixBallBounds.z, FelixBallBounds.w]
  ring

end
end FelixBallTarget
end

namespace FelixBallTarget
open Set Filter
theorem eq_reject {k n : ℕ} (hn : 0 < n) : OMA.S_mo_383289.reject k n =
    FelixBallBounds.rejection k n := actual_eq k n hn

theorem least_eq (k : ℕ) (p : ℝ) : OMA.S_mo_383289.leastSample k p =
    FelixBallBounds.minSamples k p := by
  apply congrArg sInf
  ext n
  change (0 < n ∧ OMA.S_mo_383289.reject k n ≤ p) ↔ (0 < n ∧ FelixBallBounds.rejection k n ≤ p)
  by_cases h : 0 < n
  · rw [eq_reject h]
  · simp [h]
end FelixBallTarget

open FelixBallTarget in
theorem OMA.solution : type_of% @OMA.S_mo_383289.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k n hn
    exact eq_reject hn
  · intro k n hn
    rw [eq_reject hn]
    exact FelixBallBounds.universal k n
  · intro n hn
    rw [eq_reject hn]
    exact dim_one n
  · intro k n hn
    rw [eq_reject (by omega : 0 < n)]
    exact FelixBallBounds.impossible k n hn
  · intro k n b p hn hb hp
    rw [eq_reject hn] at hp
    exact FelixBallBounds.finite_need k n hb hp
  · intro p hp
    simp only [least_eq]
    constructor
    · intro k
      have hs := FelixBallBounds.minSamples_spec hp k
      exact ⟨hs.1, (eq_reject hs.1).symm ▸ hs.2⟩
    · exact FelixBallBounds.sample_exponent hp.1 hp.2

