import OMAStatements.S_mo_286295

/-! The positive result uses Gaussian increment covariances, a dominated
time-pair integral and a bound for Lipschitz perturbations. For the
counterexample alternating polygonal waves at separated frequencies produce
two different limits along explicit sequences of mesh sizes. -/

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology

namespace OMA.S_mo_286295



theorem measurable_signum : Measurable signum :=
  Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

theorem norm_signum_le (x : ℝ) : ‖signum x‖ ≤ 1 := by
  unfold signum
  split_ifs <;> norm_num

theorem signum_neg (x : ℝ) : signum (-x) = -signum x := by
  unfold signum
  split_ifs <;> simp_all
  linarith

theorem continuousAt_signum {x : ℝ} (hx : x ≠ 0) : ContinuousAt signum x := by
  rcases lt_or_gt_of_ne hx with h|h
  · apply (continuousAt_const (y := (-1:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with y hy
    simp [signum, hy, not_lt.mpr hy.le]
  · apply (continuousAt_const (y := (1:ℝ))).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with y hy
    simp [signum, hy]

noncomputable def rho (H u : ℝ) : ℝ :=
  (|u+1|^(2*H) + |u-1|^(2*H) - 2*|u|^(2*H)) / 2




instance : NullSingletonClass normal := nullSingletonClass_gaussianReal one_ne_zero

noncomputable def normalPair (r : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  fun z => (z.1, r*z.1 + Real.sqrt (1-r^2)*z.2)





end OMA.S_mo_286295
end

section
open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
namespace OMA.S_mo_286295

private theorem variance_linear_standard {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : Ω → ℝ} {r : ℝ}
    (hU : MemLp U 2 P) (hV : MemLp V 2 P) (vu : Var[U;P] = 1) (vv : Var[V;P] = 1)
    (hc : cov[U,V;P] = r) (a b : ℝ) :
    Var[fun ω => a*U ω+b*V ω;P] = a^2+2*a*b*r+b^2 := by
  rw [variance_fun_add (hU.const_mul a) (hV.const_mul b), variance_const_mul, variance_const_mul,
    covariance_const_mul_left, covariance_const_mul_right, hc, vu, vv]
  ring

private theorem mean_linear_centered {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : Ω → ℝ} (hU : Integrable U P) (hV : Integrable V P)
    (mu : ∫ ω, U ω ∂P = 0) (mv : ∫ ω, V ω ∂P = 0) (a b : ℝ) :
    ∫ ω, a*U ω+b*V ω ∂P = 0 := by
  rw [integral_add (hU.const_mul a) (hV.const_mul b), integral_const_mul, integral_const_mul, mu, mv]
  ring

theorem hasLaw_normalPair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : Ω → ℝ} {r : ℝ}
    (h : HasGaussianLaw (fun ω => (U ω,V ω)) P) (mu : ∫ ω, U ω ∂P = 0) (mv : ∫ ω, V ω ∂P = 0)
    (vu : Var[U;P] = 1) (vv : Var[V;P] = 1) (hc : cov[U,V;P] = r) :
    HasLaw (fun ω => (U ω,V ω)) ((normal.prod normal).map (normalPair r)) P := by
  let : IsGaussian normal := inferInstanceAs (IsGaussian (gaussianReal 0 1))
  let Z := normal.prod normal
  let A := ContinuousLinearMap.fst ℝ ℝ ℝ
  let B := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hpair : HasGaussianLaw (normalPair r) Z :=
    IsGaussian.hasGaussianLaw_id.map (A.prod (r • A + Real.sqrt (1-r^2) • B))
  have hU := h.fst.memLp_two
  have hV := h.snd.memLp_two
  have hvar := variance_linear_standard hU hV vu vv hc
  have hrad : 0 ≤ 1-r^2 := by
    have hn := variance_nonneg (fun ω => (-r)*U ω + 1*V ω) P
    rw [hvar] at hn
    nlinarith
  have hg : HasGaussianLaw id Z := IsGaussian.hasGaussianLaw_id
  have hfst : HasGaussianLaw (Prod.fst : ℝ × ℝ → ℝ) Z := hg.map A
  have hsnd : HasGaussianLaw (Prod.snd : ℝ × ℝ → ℝ) Z := hg.map B
  have hmf : ∫ z : ℝ × ℝ, z.1 ∂Z = 0 := by
    simpa [Z, normal] using (integral_fun_fst (μ:=normal) (ν:=normal) (fun x : ℝ => x))
  have hms : ∫ z : ℝ × ℝ, z.2 ∂Z = 0 := by
    simpa [Z, normal] using (integral_fun_snd (μ:=normal) (ν:=normal) (fun x : ℝ => x))
  have hvl (a b : ℝ) : Var[fun z : ℝ × ℝ => a*z.1+b*z.2;Z] = a^2 + b^2 := by
    have hLp : MemLp (fun x : ℝ => x) 2 normal := IsGaussian.hasGaussianLaw_id.memLp_two
    rw [variance_add_prod (hLp.const_mul a) (hLp.const_mul b), variance_const_mul, variance_const_mul]
    simp [normal]
  refine ⟨h.aemeasurable, Measure.ext_of_charFunDual (funext fun L => ?_)⟩
  rw [h.charFunDual_map_eq_fun, hpair.charFunDual_map_eq_fun]
  let a := L (1,0)
  let b := L (0,1)
  have he (x y : ℝ) : L (x,y) = a*x+b*y := by
    rw [show (x,y) = x • (1,0) + y • (0,1) by ext <;> simp, map_add, map_smul, map_smul]
    dsimp [a,b]
    ring
  have he' (z : ℝ × ℝ) : L (normalPair r z) = (a+b*r)*z.1+(b*Real.sqrt (1-r^2))*z.2 := by
    unfold normalPair
    rw [he]
    ring
  simp_rw [he', he]
  rw [mean_linear_centered h.fst.integrable h.snd.integrable mu mv,
      mean_linear_centered hfst.integrable hsnd.integrable hmf hms, hvar, hvl]
  rw [show (a+b*r)^2+(b*Real.sqrt (1-r^2))^2 = a^2+2*a*b*r+b^2 by
    rw [mul_pow, Real.sq_sqrt hrad]; ring]

end OMA.S_mo_286295
end

section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace OMA.S_mo_286295

noncomputable def signCorr (r : ℝ) : ℝ :=
  ∫ z, signum (normalPair r z).1 * signum (normalPair r z).2 ∂normal.prod normal

theorem normalPair_measurable (r : ℝ) : Measurable (normalPair r) := by
  unfold normalPair
  fun_prop

theorem signCorr_zero : signCorr 0 = 0 := by
  have symm : normal.map (fun x : ℝ => -x) = normal := by
    simp [normal, gaussianReal_map_neg]
  have hz : (∫ x, signum x ∂normal) = 0 := by
    calc
      _ = ((∫ x, signum x ∂normal) + (∫ x, signum (-x) ∂normal)) / 2 := by
        rw [← integral_map (φ := fun x : ℝ => -x) (by fun_prop) measurable_signum.aestronglyMeasurable,
          symm]
        ring
      _ = 0 := by simp [signum_neg,integral_neg]
  simp [signCorr, normalPair, integral_prod_mul, hz]

theorem continuousAt_signCorr : ContinuousAt signCorr 0 := by
  dsimp [ContinuousAt, signCorr]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · exact .of_forall fun r => ((measurable_signum.comp (normalPair_measurable r).fst).mul
      (measurable_signum.comp (normalPair_measurable r).snd)).aestronglyMeasurable
  · refine .of_forall fun r => .of_forall fun z => ?_
    rw [norm_mul]
    simpa using mul_le_mul (norm_signum_le _) (norm_signum_le _) (norm_nonneg _) zero_le_one
  · exact integrable_const _
  · filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=normal) (ν:=normal)).ae (normal.ae_ne (0:ℝ))]
      with z hz
    have h : ContinuousAt (fun r : ℝ => r*z.1+Real.sqrt (1-r^2)*z.2) 0 := by fun_prop
    have h' : (fun r : ℝ => r*z.1+Real.sqrt (1-r^2)*z.2) 0 ≠ 0 := by simpa using (show z.2 ≠ 0 from hz)
    exact tendsto_const_nhds.mul ((continuousAt_signum h').tendsto.comp h.tendsto)

end OMA.S_mo_286295
end

section
open Filter Set
open scoped Topology
namespace OMA.S_mo_286295

private theorem step_mvt (f df : ℝ → ℝ) (hf : ∀ x, 0 < x → HasDerivAt f (df x) x)
    {s : ℝ} (hs : 0 < s) :
    ∃ t ∈ Ioo s (s+1), f (s+1)-f s = df t := by
  have hc : ContinuousOn f (Icc s (s+1)) :=
    fun x hx => (hf x (hs.trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f df (by linarith : s < s+1)
    hc (fun x hx => hf x (hs.trans hx.1))
  exact ⟨t, ht, by simpa only [add_sub_cancel_left, div_one] using he.symm⟩

theorem rho_abs_le {H u : ℝ} (hH : H < 1) (hu : 1 < u) :
    |rho H u| ≤ (|2*H*(2*H-1)| / 2) * (u-1)^(2*H-2) := by
  let p := 2*H
  have hDelta (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun y : ℝ => (y+1)^p-y^p)
        (p*(x+1)^(p-1)-p*x^(p-1)) x := by
    have h := (Real.hasDerivAt_rpow_const (p := p) (Or.inl (by positivity : x+1 ≠ 0))).comp x
      ((hasDerivAt_id x).add_const 1)
    exact (by simpa only [Function.comp_def, id_eq, mul_one] using h : HasDerivAt (fun y : ℝ => (y+1)^p) (p*(x+1)^(p-1)) x).sub
      (Real.hasDerivAt_rpow_const (Or.inl hx.ne'))
  obtain ⟨s,hs,hslope⟩ := step_mvt _ _ hDelta (sub_pos.mpr hu)
  obtain ⟨t,ht,htslope⟩ := step_mvt (fun y : ℝ => y^(p-1)) _
    (fun y hy => Real.hasDerivAt_rpow_const (Or.inl hy.ne')) ((sub_pos.mpr hu).trans hs.1)
  simp only [sub_add_cancel] at hslope
  have hi : rho H u = (p*(p-1)/2)*t^(p-2) := by
    unfold rho
    rw [abs_of_pos (by linarith : 0 < u+1), abs_of_pos (sub_pos.mpr hu),
      abs_of_pos (by linarith : 0 < u)]
    change ( (u+1)^p + (u-1)^p - 2*u^p )/2 = _
    rw [show p-2=p-1-1 by ring]
    linear_combination hslope / 2 + p * htslope / 2
  have hpow := Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hu) (hs.1.trans ht.1).le
    (by dsimp [p]; linarith : p-2 ≤ 0)
  rw [hi, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith [hs.1,ht.1] : 0≤t) _),
      abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

theorem rho_tendsto_zero {H : ℝ} (_hH : 0 < H) (h₁ : H < 1) :
    Tendsto (rho H) atTop (𝓝 0) := by
  have h : Tendsto (fun u : ℝ => (u-1)^(2*H-2)) atTop (𝓝 0) := by
    rw [show 2*H-2= -(2-2*H) by ring]
    exact (tendsto_rpow_neg_atTop (by linarith)).comp
      (tendsto_atTop_add_const_right _ (-1:ℝ) tendsto_id)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (g := fun u : ℝ => (|2*H*(2*H-1)| / 2) * (u-1)^(2*H-2))
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with u hu
    exact rho_abs_le h₁ hu
  · simpa only [mul_zero] using h.const_mul (|2*H*(2*H-1)| / 2)

end OMA.S_mo_286295
end

section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace OMA.S_mo_286295

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem square_identity (f : ℝ → Ω → ℝ) (T : ℝ)
    (hm : Measurable (Function.uncurry f)) (hb : ∀ t ω, ‖f t ω‖ ≤ 1) :
    (∫ ω, (∫ t in Ioc 0 T, f t ω)^2 ∂P) =
      ∫ z, (∫ ω, f z.1 ω * f z.2 ω ∂P)
        ∂(volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 T)) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  let F (z : ℝ×ℝ) (ω : Ω) := f z.1 ω * f z.2 ω
  have hF : Measurable (Function.uncurry F) :=
    (hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hbound (z : ℝ×ℝ) (ω : Ω) : ‖F z ω‖ ≤ 1 := by
    dsimp [F]
    rw [abs_mul]
    simpa using mul_le_mul (hb _ _) (hb _ _) (norm_nonneg _) zero_le_one
  have hInt : Integrable (Function.uncurry F) ((μ.prod μ).prod P) :=
    Integrable.of_bound hF.aestronglyMeasurable 1 (.of_forall fun z => hbound _ _)
  change _ = ∫ z, ∫ ω, F z ω ∂P ∂μ.prod μ
  rw [integral_integral_swap hInt]
  apply integral_congr_ae
  filter_upwards with ω
  simpa [F, μ, sq] using (integral_prod_mul (μ:=μ) (ν:=μ) (fun t => f t ω) (fun t => f t ω)).symm

theorem second_moment_tendsto {f : ℝ → ℝ → Ω → ℝ} (T : ℝ)
    (hm : ∀ e, Measurable (Function.uncurry (f e)))
    (hb : ∀ e t ω, ‖f e t ω‖ ≤ 1)
    (hlim : ∀ s t, 0 ≤ s → 0 ≤ t → s ≠ t →
      Tendsto (fun e => ∫ ω, f e s ω * f e t ω ∂P) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun e => ∫ ω, (∫ t in Ioc 0 T, f e t ω)^2 ∂P) (𝓝[>] 0) (𝓝 0) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  simp_rw [square_identity (P:=P) _ T (hm _) (hb _)]
  let F (e : ℝ) (z : ℝ×ℝ) (ω : Ω) := f e z.1 ω * f e z.2 ω
  have hF (e : ℝ) : Measurable (Function.uncurry (F e)) :=
    ((hm e).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      ((hm e).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hbound (e : ℝ) (z : ℝ×ℝ) (ω : Ω) : ‖F e z ω‖ ≤ 1 := by
    dsimp [F]
    rw [abs_mul]
    simpa using mul_le_mul (hb _ _ _) (hb _ _ _) (norm_nonneg _) zero_le_one
  have h0 : ∀ᵐ t ∂μ, 0 ≤ t := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc (0:ℝ) T) measurableSet_Ioc] with t ht
    exact ht.1.le
  have hnd : ∀ᵐ z ∂μ.prod μ, z.1 ≠ z.2 :=
    (Measure.ae_prod_iff_ae_ae ((measurableSet_eq_fun measurable_fst measurable_snd).compl)).mpr
      (.of_forall fun s => (μ.ae_ne s).mono fun _ h => Ne.symm h)
  have hd := tendsto_integral_filter_of_dominated_convergence (μ:=μ.prod μ) (l:=𝓝[>] (0:ℝ))
    (F:=fun e z => ∫ ω, F e z ω ∂P) (f:=fun _ => (0:ℝ)) (fun _ => 1)
    (.of_forall fun e => (hF e).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
    (.of_forall fun e => .of_forall fun z => by simpa using norm_integral_le_of_norm_le_const (μ:=P) (.of_forall (hbound e z)))
    (integrable_const 1) ?_
  · simpa [μ, F] using hd
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae h0,
      Measure.quasiMeasurePreserving_snd.ae h0, hnd] with z hs ht hn
    exact hlim z.1 z.2 hs ht hn

end OMA.S_mo_286295
end

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped Topology

namespace OMA.S_mo_286295

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

noncomputable def normalized (H : ℝ) (B : ℝ → Ω → ℝ) (e s : ℝ) (ω : Ω) : ℝ :=
  inc B e s ω / e^H

def IncrementLaws (H : ℝ) (B : ℝ → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ e s t, 0 < e → 0 ≤ s → 0 ≤ t →
    HasLaw (fun ω => (normalized H B e s ω, normalized H B e t ω))
      ((normal.prod normal).map (normalPair (rho H (|t-s|/e)))) P

theorem joint_inc {B : ℝ → Ω → ℝ} (hB : Measurable (Function.uncurry B)) (e : ℝ) :
    Measurable (Function.uncurry (inc B e)) := by
  exact (hB.comp ((measurable_fst.add_const e).prodMk measurable_snd)).sub hB

theorem signum_div_pos (x : ℝ) {c : ℝ} (hc : 0 < c) : signum (x/c) = signum x := by
  simp [signum, div_pos_iff_of_pos_right hc, show (x/c < 0 ↔ x < 0) by simpa using (show (x/c < (0:ℝ) ↔ x < 0*c) from div_lt_iff₀ hc)]

omit [IsProbabilityMeasure P] in
theorem normalized_law {H : ℝ} {B : ℝ → Ω → ℝ} (hB : IncrementLaws H B P)
    {e s : ℝ} (he : 0 < e) (hs : 0 ≤ s) : HasLaw (normalized H B e s) normal P := by
  have h := hB e s s he hs hs
  refine ⟨h.aemeasurable.fst, ?_⟩
  rw [← show Prod.fst ∘ (fun ω => (normalized H B e s ω, normalized H B e s ω)) =
      normalized H B e s from rfl,
    ← AEMeasurable.map_map_of_aemeasurable (by fun_prop : AEMeasurable Prod.fst _) h.aemeasurable,
    h.map_eq, Measure.map_map measurable_fst (normalPair_measurable _)]
  exact measurePreserving_fst.map_eq

omit [IsProbabilityMeasure P] in
theorem pure_pair_tendsto {H : ℝ} (hH : 0 < H) (h₁ : H < 1)
    {B : ℝ → Ω → ℝ} (hB : IncrementLaws H B P) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s ≠ t) : Tendsto (fun e => ∫ ω, signum (inc B e s ω)*signum (inc B e t ω) ∂P)
        (𝓝[>] 0) (𝓝 0) := by
  have hr : Tendsto (fun e : ℝ => |t-s|/e) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop
      (abs_pos.mpr (sub_ne_zero.mpr hst.symm))
  have h := continuousAt_signCorr.tendsto.comp ((rho_tendsto_zero hH h₁).comp hr)
  rw [signCorr_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  have he' : 0 < e := he
  let φ (z : ℝ×ℝ) := signum z.1 * signum z.2
  have hm : Measurable φ := (measurable_signum.comp measurable_fst).mul
    (measurable_signum.comp measurable_snd)
  have hl := (hB e s t he' hs ht).integral_comp hm.aestronglyMeasurable
  rw [integral_map (normalPair_measurable _).aemeasurable hm.aestronglyMeasurable] at hl
  simpa [signCorr, φ, Function.comp_def, normalized, signum_div_pos _ (Real.rpow_pos_of_pos he' H)]
    using hl.symm

theorem pure_second_moment {H : ℝ} (hH : 0 < H) (h₁ : H < 1) {B : ℝ → Ω → ℝ}
    (hB : IncrementLaws H B P) (hm : Measurable (Function.uncurry B)) (T : ℝ) :
    Tendsto (fun e => ∫ ω, (integralSign B e T ω)^2 ∂P) (𝓝[>] 0) (𝓝 0) :=
  second_moment_tendsto T (fun e => measurable_signum.comp (joint_inc hm e))
    (fun _ _ _ => norm_signum_le _) (pure_pair_tendsto hH h₁ hB)

end OMA.S_mo_286295
end

section
noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped ProbabilityTheory
namespace OMA.S_mo_286295



private theorem rho_even' (H u : ℝ) : rho H (-u) = rho H u := by
  unfold rho
  rw [show -u+1 = -(u-1) by ring,show -u-1 = -(u+1) by ring]
  simp only [abs_neg]; ring

private theorem cov_diff_scaled (H e s t : ℝ) (he : 0<e) :
    (fbCov H (s+e) (t+e) - fbCov H (s+e) t - fbCov H s (t+e) + fbCov H s t)/e^H/e^H
    = rho H (|t-s|/e) := by
  have h (v : ℝ) : |v|^(2*H)/e^H/e^H = |v/e|^(2*H) := by
    rw [abs_div,abs_of_pos he,Real.div_rpow (abs_nonneg _) he.le,←div_mul_eq_div_div, ←Real.rpow_add he,←two_mul]
  have hr : rho H (|t-s|/e) = rho H ((t-s)/e) := by
    rcases le_or_gt 0 (t-s) with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h,neg_div,rho_even']
  rw [hr]
  unfold fbCov rho
  rw [show t+e-(s+e)=t-s by ring,show t-(s+e)=t-s-e by ring,show t+e-s=t-s+e by ring]
  rw [show (t-s)/e+1=(t-s+e)/e by field_simp,show (t-s)/e-1=(t-s-e)/e by field_simp]
  rw [←h,←h,←h]
  ring

theorem incremental_of_fbm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ → Ω → ℝ} {H:ℝ} (hH : 0 < H) (hg : IsGaussianProcess (fun t : Set.Ici (0:ℝ) => B t) P)
    (hm : ∀ t ≥ 0, ∫ ω, B t ω ∂P = 0)
    (hcov : ∀ s ≥ 0, ∀ t ≥ 0, cov[B s,B t;P] = fbCov H s t) :
    IncrementLaws H B P := by
  intro e s t he hs ht
  have hG (x : ℝ) (hx : 0 ≤ x) : HasGaussianLaw (B x) P := hg.hasGaussianLaw_eval ⟨x,hx⟩
  have hLp (x : ℝ) (hx : 0 ≤ x) := (hG x hx).memLp_two
  have hc (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
      cov[normalized H B e s, normalized H B e t;P] = rho H (|t-s|/e) := by
    change cov[fun ω => (B (s+e) ω - B s ω)/e^H,fun ω => (B (t+e) ω - B t ω)/e^H;P] = _
    simp only [covariance_fun_div_left,covariance_fun_div_right,
      covariance_fun_sub_fun_sub (hLp _ (add_nonneg hs he.le)) (hLp _ hs) (hLp _ (add_nonneg ht he.le)) (hLp _ ht),
      hcov _ (add_nonneg hs he.le) _ (add_nonneg ht he.le),
      hcov _ (add_nonneg hs he.le) _ ht,hcov _ hs _ (add_nonneg ht he.le),hcov _ hs _ ht]
    exact cov_diff_scaled H e s t he
  have hμ (s : ℝ) (hs : 0 ≤ s) : ∫ ω, normalized H B e s ω ∂P = 0 := by
    simp [normalized,inc,integral_div,integral_sub ((hG _ (add_nonneg hs he.le)).integrable) ((hG _ hs).integrable),
      hm _ (add_nonneg hs he.le),hm _ hs]
  have hv (s : ℝ) (hs : 0 ≤ s) : Var[normalized H B e s;P] = 1 := by
    have ha := (hG _ (add_nonneg hs he.le)).aemeasurable.sub (hG s hs).aemeasurable
    have hnorm : AEMeasurable (normalized H B e s) P := ha.div_const (e^H)
    rw [←covariance_self hnorm]
    simpa [rho,Real.zero_rpow (by positivity : (2:ℝ)*H ≠ 0)] using hc s s hs hs
  refine hasLaw_normalPair ?_ (hμ _ hs) (hμ _ ht) (hv _ hs) (hv _ ht) (hc s t hs ht)
  classical
  let se : Set.Ici (0:ℝ) := ⟨s+e,add_nonneg hs he.le⟩
  let s₀ : Set.Ici (0:ℝ) := ⟨s,hs⟩
  let te : Set.Ici (0:ℝ) := ⟨t+e,add_nonneg ht he.le⟩
  let t₀ : Set.Ici (0:ℝ) := ⟨t,ht⟩
  let I : Finset (Set.Ici (0:ℝ)) := {se,s₀,te,t₀}
  let L : (I → ℝ) →L[ℝ] ℝ×ℝ :=
    { toFun := fun f => ((f ⟨se,by simp [I]⟩-f ⟨s₀,by simp [I]⟩)/e^H,
        (f ⟨te,by simp [I]⟩-f ⟨t₀,by simp [I]⟩)/e^H)
      map_add' := by intro x y; ext <;> simp <;> ring
      map_smul' := by intro c x; ext <;> simp <;> ring }
  exact (hg.hasGaussianLaw I).map L

end OMA.S_mo_286295
end

section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace OMA.S_mo_286295
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem measurable_inc_joint {Y : ℝ → Ω → ℝ}
    (hm : Measurable (Function.uncurry Y)) (e : ℝ) :
    Measurable (Function.uncurry (inc Y e)) :=
  (hm.comp ((measurable_fst.add_const e).prodMk measurable_snd)).sub hm

private theorem integralSign_bound_diff {Y : ℝ → Ω → ℝ}
    (hm : Measurable (Function.uncurry Y)) (e : ℝ) (ω : Ω) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |integralSign Y e t ω - integralSign Y e s ω| ≤ |t-s| := by
  let f (u : ℝ) := signum (inc Y e u ω)
  have hf : Measurable f := measurable_signum.comp ((measurable_inc_joint hm e).comp
    (measurable_id.prodMk measurable_const))
  have hfi (a b : ℝ) : IntervalIntegrable f volume a b := by
    let : IsFiniteMeasure (volume.restrict (uIoc a b)) := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    rw [intervalIntegrable_iff]
    exact Integrable.of_bound hf.aestronglyMeasurable 1 (.of_forall fun _ => norm_signum_le _)
  unfold integralSign
  rw [←intervalIntegral.integral_of_le ht,←intervalIntegral.integral_of_le hs]
  rw [intervalIntegral.integral_interval_sub_left (hfi 0 t) (hfi 0 s)]
  simpa only [Real.norm_eq_abs,one_mul] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (a := s) (b := t)
      (C := (1:ℝ)) (fun u _ => norm_signum_le _))

theorem uniform_probability {Y : ℝ → Ω → ℝ}
    (hm : Measurable (Function.uncurry Y))
    (hlim : ∀ t : ℝ, Tendsto (fun e => ∫ ω, (integralSign Y e t ω)^2 ∂P) (𝓝[>] 0) (𝓝 0))
    (T η : ℝ) (_hT : 0 ≤ T) (hη : 0 < η) :
    Tendsto (fun e => P.real {ω | ∃ t ∈ Icc 0 T, η ≤ |integralSign Y e t ω|}) (𝓝[>] 0) (𝓝 0) := by
  classical
  obtain ⟨net,hsub,hfin,hcov⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_Icc (α := ℝ) (a := 0) (b := T)).totallyBounded (η/2) (by positivity)
  let M (e t : ℝ) := ∫ ω, (integralSign Y e t ω)^2 ∂P
  let S (e t : ℝ) := {ω | (η/2)^2 ≤ (integralSign Y e t ω)^2}
  have hmark (e t : ℝ) (h0 : 0 ≤ t) : P.real (S e t) ≤ M e t / (η/2)^2 := by
    have hb (ω : Ω) : |integralSign Y e t ω| ≤ t := by
      simpa [integralSign,abs_of_nonneg h0] using integralSign_bound_diff hm e ω (s:=0) (t:=t) le_rfl h0
    have hme : Measurable (Function.uncurry (fun u ω => signum (inc Y e u ω))) :=
      measurable_signum.comp (measurable_inc_joint hm e)
    have hi : Integrable (fun ω => (integralSign Y e t ω)^2) P := by
      refine Integrable.of_bound ((hme.stronglyMeasurable.integral_prod_left (μ:=volume.restrict (Ioc 0 t))).measurable.pow_const (2:ℕ)).aestronglyMeasurable (t^2) ?_
      filter_upwards with ω
      simpa [Real.norm_eq_abs,abs_pow] using pow_le_pow_left₀ (abs_nonneg _) (hb ω) 2
    have h := mul_meas_ge_le_integral_of_nonneg (μ:=P) (.of_forall fun ω => sq_nonneg (integralSign Y e t ω)) hi ((η/2)^2)
    apply (le_div_iff₀ (by positivity)).mpr
    simpa [mul_comm] using h
  have ht : Tendsto (fun e => ∑ t ∈ hfin.toFinset, M e t / (η/2)^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finsetSum hfin.toFinset (fun t _ => (hlim t).div_const ((η/2)^2))
  apply squeeze_zero (fun e => measureReal_nonneg) _ ht
  intro e
  apply le_trans (measureReal_mono (s₂ := ⋃ t ∈ hfin.toFinset, S e t) ?_ (measure_ne_top P _))
    ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun t ht =>
      hmark e t (hsub (hfin.mem_toFinset.mp ht)).1))
  rintro ω ⟨u,hu,hv⟩
  obtain ⟨t,ht,hmem⟩ := mem_iUnion₂.mp (hcov hu)
  apply mem_iUnion₂.mpr
  refine ⟨t,hfin.mem_toFinset.mpr ht,?_⟩
  have hdiff := integralSign_bound_diff hm e ω (hsub ht).1 hu.1
  have htri := abs_sub_abs_le_abs_sub (integralSign Y e u ω) (integralSign Y e t ω)
  have hd : |u-t| < η/2 := hmem
  have ha : η/2 ≤ |integralSign Y e t ω| := by linarith
  change (η/2)^2 ≤ (integralSign Y e t ω)^2
  simpa using pow_le_pow_left₀ (by positivity : 0 ≤ η/2) ha 2
end OMA.S_mo_286295
end

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped Topology

namespace OMA.S_mo_286295

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private noncomputable def smallPart (δ x : ℝ) : ℝ := if |x| ≤ δ then 1 else 0
private noncomputable def largePart (x : ℝ) : ℝ := if 1 ≤ |x| then 1 else 0

private theorem small_meas (δ : ℝ) : Measurable (smallPart δ) :=
  Measurable.ite (measurableSet_le measurable_id.abs measurable_const) measurable_const measurable_const

private theorem large_meas : Measurable largePart :=
  Measurable.ite (measurableSet_le measurable_const measurable_id.abs) measurable_const measurable_const

private theorem small_bd (δ x : ℝ) : ‖smallPart δ x‖ ≤ 1 := by
  unfold smallPart
  split_ifs <;> norm_num

private theorem large_bd (x : ℝ) : ‖largePart x‖ ≤ 1 := by
  unfold largePart
  split_ifs <;> norm_num

private theorem small_prob {a : ℝ} (ha : 0 < a) :
    Tendsto (fun e : ℝ => ∫ z, smallPart (e^a) z ∂normal) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ:=normal) (l:=𝓝[>] (0:ℝ))
    (F:=fun e z => smallPart (e^a) z) (f:=fun _ => (0:ℝ)) (fun _ => (1:ℝ))
    (.of_forall fun _ => (small_meas _).aestronglyMeasurable)
    (.of_forall fun _ => .of_forall (small_bd _)) (integrable_const 1) ?_
  · simpa using h
  · filter_upwards [normal.ae_ne (0:ℝ)] with x hx
    have hz : Tendsto (fun e : ℝ => e^a) (𝓝[>] 0) (𝓝 0) := by
      simpa [zero_rpow ha.ne'] using ((continuous_rpow_const ha.le).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    apply tendsto_const_nhds.congr'
    filter_upwards [hz.eventually_lt_const (abs_pos.mpr hx)] with e he
    simp [smallPart,not_le.mpr he]

omit [MeasurableSpace Ω] in
private theorem smooth_scaled {R : ℝ → Ω → ℝ} {s b : ℝ} {ω : Ω} (hb : b < 1)
    (h : DifferentiableAt ℝ (fun t => R t ω) s) :
    Tendsto (fun e => inc R e s ω/e^b) (𝓝[>] 0) (𝓝 0) := by
  have h₁ := h.hasDerivAt.tendsto_slope_zero_right
  have h₂ : Tendsto (fun e : ℝ => e^(1-b)) (𝓝[>] 0) (𝓝 0) := by
    have hb' : 0 < 1-b := by linarith
    simpa [zero_rpow hb'.ne'] using ((continuous_rpow_const hb'.le).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have ht := h₁.mul h₂
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  have he' : 0 < e := he
  simp [inc,Real.rpow_sub he',div_eq_mul_inv, smul_eq_mul]
  field_simp

private theorem large_prob {b : ℝ} (hb : b < 1) {R : ℝ → Ω → ℝ}
    (hR : Measurable (Function.uncurry R)) (s : ℝ)
    (hD : ∀ᵐ ω ∂P, DifferentiableAt ℝ (fun t => R t ω) s) :
    Tendsto (fun e : ℝ => ∫ ω, largePart (inc R e s ω/e^b) ∂P) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ:=P) (l:=𝓝[>] (0:ℝ))
    (F:=fun e ω => largePart (inc R e s ω/e^b)) (f:=fun _ => (0:ℝ)) (fun _ => (1:ℝ))
    (.of_forall fun e => (large_meas.comp (((joint_inc hR e).comp
      (measurable_const.prodMk measurable_id)).div_const _)).aestronglyMeasurable)
    (.of_forall fun _ => .of_forall fun _ => large_bd _) (integrable_const 1) ?_
  · simpa using h
  · filter_upwards [hD] with ω hω
    have hz := (smooth_scaled hb hω).abs
    rw [abs_zero] at hz
    apply tendsto_const_nhds.congr'
    filter_upwards [hz.eventually_lt_const zero_lt_one] with e he
    simp [largePart,not_le.mpr he]

private theorem diff_bound (x y d k : ℝ) (hd : 0 < d) (hk : 0 < k) :
    |signum (x+y)-signum x| ≤ 2*(smallPart k (x/d) + largePart (y/(k*d))) := by
  have hx := norm_signum_le x
  have hxy := norm_signum_le (x+y)
  rw [Real.norm_eq_abs, abs_le] at hx hxy
  unfold smallPart largePart
  split_ifs with h₁ h₂ h₃
  · exact (abs_le.mpr ⟨by linarith, by linarith⟩)
  · exact (abs_le.mpr ⟨by linarith, by linarith⟩)
  · exact (abs_le.mpr ⟨by linarith, by linarith⟩)
  · rw [abs_div, abs_of_pos hd, not_le, lt_div_iff₀ hd] at h₁
    rw [abs_div,abs_of_pos (mul_pos hk hd),not_le,div_lt_iff₀ (mul_pos hk hd),one_mul] at h₃
    have hy := abs_lt.mp h₃
    rcases le_or_gt x 0 with hx₀|hx₀
    · rw [abs_of_nonpos hx₀] at h₁
      have hx' : x < 0 := by nlinarith [mul_pos hk hd]
      have hxy' : x+y < 0 := by linarith
      simp [signum,hx',hxy',not_lt.mpr hx'.le,not_lt.mpr hxy'.le]
    · rw [abs_of_pos hx₀] at h₁
      have hxy' : 0 < x+y := by linarith
      simp [signum,hx₀,hxy']


theorem pert_sign_diff {H : ℝ} (h₁ : H < 1)
    {B R : ℝ → Ω → ℝ} (hB : IncrementLaws H B P)
    (hm : Measurable (Function.uncurry B)) (hR : Measurable (Function.uncurry R))
    (s : ℝ) (hs : 0 ≤ s) (hD : ∀ᵐ ω ∂P, DifferentiableAt ℝ (fun t => R t ω) s) :
    Tendsto (fun e => ∫ ω, |signum (inc B e s ω + inc R e s ω) - signum (inc B e s ω)| ∂P)
      (𝓝[>] 0) (𝓝 0) := by
  let a := (1-H)/2
  have ha : 0 < a := by dsimp [a]; linarith
  have hab : a+H < 1 := by dsimp [a]; linarith
  have hub := ((small_prob ha).add (large_prob (P:=P) hab hR s hD)).const_mul 2
  simp only [add_zero,mul_zero] at hub
  apply squeeze_zero' (.of_forall fun e => integral_nonneg fun ω => abs_nonneg _) _ hub
  filter_upwards [self_mem_nhdsWithin] with e he
  have he' : 0 < e := he
  let S := fun ω => smallPart (e^a) (inc B e s ω/e^H)
  let L := fun ω => largePart (inc R e s ω/e^(a+H))
  have mb (Z : ℝ → Ω → ℝ) (hZ : Measurable (Function.uncurry Z)) : Measurable (inc Z e s) := (joint_inc hZ e).comp (measurable_const.prodMk measurable_id)
  have hS : Integrable S P := Integrable.of_bound ((small_meas _).comp ((mb _ hm).div_const _)).aestronglyMeasurable 1 (.of_forall fun _ => small_bd _ _)
  have hL : Integrable L P := Integrable.of_bound (large_meas.comp ((mb _ hR).div_const _)).aestronglyMeasurable 1 (.of_forall fun _ => large_bd _)
  have heq := (normalized_law hB he' hs).integral_comp (small_meas (e^a)).aestronglyMeasurable
  change (∫ ω, S ω ∂P) = _ at heq
  rw [←heq]
  change _ ≤ 2 * ((∫ ω, S ω ∂P) + ∫ ω, L ω ∂P)
  rw [←integral_add hS hL, ←integral_const_mul]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) ((hS.add hL).const_mul 2)
  filter_upwards with ω
  simpa only [S,L,Pi.add_apply,Real.rpow_add he'] using diff_bound (inc B e s ω) (inc R e s ω) (e^H) (e^a) (Real.rpow_pos_of_pos he' _) (Real.rpow_pos_of_pos he' _)

theorem perturbed_second_moment {H : ℝ} (hH : 0 < H) (h₁ : H < 1)
    {B R : ℝ → Ω → ℝ} (hB : IncrementLaws H B P) (hm : Measurable (Function.uncurry B))
    (hR : Measurable (Function.uncurry R))
    (hD : ∀ s ≥ (0:ℝ), ∀ᵐ ω ∂P, DifferentiableAt ℝ (fun t => R t ω) s) (T : ℝ) :
    Tendsto (fun e => ∫ ω, (integralSign (fun t ω => B t ω + R t ω) e T ω)^2 ∂P)
      (𝓝[>] 0) (𝓝 0) := by
  let Y := fun t ω => B t ω + R t ω
  have hY : Measurable (Function.uncurry Y) := hm.add hR
  apply second_moment_tendsto (f := fun e s ω => signum (inc Y e s ω)) T (fun e => measurable_signum.comp (joint_inc hY e)) (fun _ _ _ => norm_signum_le _)
  intro s t hs ht hst
  let b := fun e s ω => signum (inc B e s ω)
  let y := fun e s ω => signum (inc Y e s ω)
  let diff := fun e s ω => |y e s ω - b e s ω|
  have hdiff : ∀ u ≥ (0:ℝ), Tendsto (fun e => ∫ ω, diff e u ω ∂P) (𝓝[>] 0) (𝓝 0) := by
    intro u hu
    have h := pert_sign_diff h₁ hB hm hR u hu (hD u hu)
    have heq (e) (ω) : inc Y e u ω = inc B e u ω + inc R e u ω := by simp only [inc,Y]; ring
    simpa only [diff,b,y,heq] using h
  have hi {g : Ω → ℝ} (hg : Measurable g) : Integrable (fun ω => signum (g ω)) P :=
    Integrable.of_bound (measurable_signum.comp hg).aestronglyMeasurable 1 (.of_forall fun _ => norm_signum_le _)
  have hb e u : Integrable (b e u) P := hi ((joint_inc hm e).comp (measurable_const.prodMk measurable_id))
  have hy e u : Integrable (y e u) P := hi ((joint_inc hY e).comp (measurable_const.prodMk measurable_id))
  have hpair {Z : ℝ → Ω → ℝ} (hZ : Measurable (Function.uncurry Z)) (e) :
      Integrable (fun ω => signum (inc Z e s ω)*signum (inc Z e t ω)) P := by
    refine Integrable.of_bound ?_ 1 ?_
    · exact ((measurable_signum.comp ((joint_inc hZ e).comp (measurable_const.prodMk measurable_id))).mul
        (measurable_signum.comp ((joint_inc hZ e).comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
    · filter_upwards with ω
      rw [norm_mul]
      simpa using mul_le_mul (norm_signum_le _) (norm_signum_le _) (norm_nonneg _) zero_le_one
  have hdlim : Tendsto (fun e => (∫ ω, y e s ω * y e t ω ∂P) - ∫ ω, b e s ω * b e t ω ∂P) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm (a := fun e => (∫ ω, diff e s ω ∂P) + ∫ ω, diff e t ω ∂P) ?_ (by simpa using (hdiff s hs).add (hdiff t ht))
    intro e
    have hiD (u) : Integrable (diff e u) P := ((hy e u).sub (hb e u)).abs
    rw [←integral_sub (hpair hY e) (hpair hm e), ←integral_add (hiD s) (hiD t)]
    apply le_trans (norm_integral_le_integral_norm _)
    apply integral_mono_ae ((hpair hY e).sub (hpair hm e)).norm (((hy e s).sub (hb e s)).abs.add ((hy e t).sub (hb e t)).abs)
    filter_upwards with ω
    change |y e s ω*y e t ω-b e s ω*b e t ω| ≤ |y e s ω-b e s ω|+|y e t ω-b e t ω|
    rw [show y e s ω*y e t ω-b e s ω*b e t ω = (y e s ω-b e s ω)*y e t ω + b e s ω*(y e t ω-b e t ω) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (norm_signum_le _))
      (mul_le_of_le_one_left (abs_nonneg _) (norm_signum_le _))
  simpa [b,y,Y] using hdlim.add (pure_pair_tendsto hH h₁ hB s t hs ht hst)

end OMA.S_mo_286295
end

section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Interval

namespace OMA.S_mo_286295

def stepWave (p u v x : ℝ) : ℝ := if Int.fract x < p then u else v

theorem stepWave_periodic (p u v : ℝ) : Function.Periodic (stepWave p u v) 1 :=
  fun x => by simp [stepWave]

theorem stepWave_integrable (p u v a b : ℝ) : IntervalIntegrable (stepWave p u v) volume a b := by
  apply intervalIntegrable_iff.mpr
  apply Measure.integrableOn_of_bounded (M := max ‖u‖ ‖v‖) (by simp [uIoc, Real.volume_Ioc])
  · exact (Measurable.ite (measurableSet_lt measurable_fract measurable_const)
      measurable_const measurable_const).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => by
      unfold stepWave
      split <;> simp

theorem stepWave_integral (p u v : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ x in (0:ℝ)..1, stepWave p u v x = p*u+(1-p)*v := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (stepWave_integrable p u v 0 p) (stepWave_integrable p u v p 1)]
  have h1 : (∫ x in (0:ℝ)..p, stepWave p u v x) = ∫ _ in (0:ℝ)..p, u :=
    intervalIntegral.integral_congr_Ioo_of_le hp fun x hx => by
      simp [stepWave, Int.fract_eq_self.mpr ⟨hx.1.le,hx.2.trans_le hp1⟩, hx.2]
  have h2 : (∫ x in p..1, stepWave p u v x) = ∫ _ in p..(1:ℝ), v :=
    intervalIntegral.integral_congr_Ioo_of_le hp1 fun x hx => by
      simp [stepWave, Int.fract_eq_self.mpr ⟨hp.trans hx.1.le,hx.2⟩, not_lt.mpr hx.1.le]
  simp [h1,h2]

theorem stepWave_scaled (p u v : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (N : ℕ) (hN : 0 < N) :
    ∫ x in (0:ℝ)..1, stepWave p u v (N * x) = p*u+(1-p)*v := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [intervalIntegral.integral_comp_mul_left _ hn]
  have h := (stepWave_periodic p u v).intervalIntegral_add_zsmul_eq (N:ℤ) 0
    (stepWave_integrable p u v)
  simp only [zsmul_eq_mul, Int.cast_natCast, mul_one, zero_add] at h
  simp [h,stepWave_integral p u v hp hp1,hn]

def cutPos (b : Bool) : ℝ := if b then 3/4 else 1/2
def fallRate (b : Bool) : ℝ := if b then -3 else -1
def tent (b : Bool) (x : ℝ) := ∫ t in (0:ℝ)..x, stepWave (cutPos b) 1 (fallRate b) t

theorem tent_periodic (b : Bool) : Function.Periodic (tent b) 1 := by
  intro x
  unfold tent
  rw [(stepWave_periodic (cutPos b) 1 (fallRate b)).intervalIntegral_add_eq_add 0 x
    (stepWave_integrable _ _ _)]
  have h := stepWave_integral (cutPos b) 1 (fallRate b) (by cases b <;> norm_num [cutPos])
    (by cases b <;> norm_num [cutPos])
  simp only [zero_add]
  rw [h]
  cases b <;> norm_num [cutPos,fallRate]

theorem tent_diff (b : Bool) (x y : ℝ) :
    tent b y - tent b x = ∫ t in x..y, stepWave (cutPos b) 1 (fallRate b) t := by
  unfold tent
  rw [← intervalIntegral.integral_add_adjacent_intervals (stepWave_integrable _ _ _ 0 x)
    (stepWave_integrable _ _ _ x y)]
  abel

theorem tent_lip (b : Bool) (x y : ℝ) : |tent b y - tent b x| ≤ 3*|y-x| := by
  rw [tent_diff, ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t _
  cases b <;> unfold stepWave <;> split <;> norm_num [fallRate]

theorem tent_add_int (b : Bool) (x : ℝ) (n : ℤ) : tent b (x+n) = tent b x := by
  simpa using (tent_periodic b).zsmul n x

theorem tent_fract (b : Bool) (x : ℝ) : tent b x = tent b (Int.fract x) := by
  have h := tent_add_int b (Int.fract x) ⌊x⌋
  rwa [Int.fract_add_floor] at h

theorem tent_bound (b : Bool) (x : ℝ) : |tent b x| ≤ 3 := by
  rw [tent_fract]
  have h := tent_lip b 0 (Int.fract x)
  have h' : |tent b (Int.fract x)| ≤ 3 * Int.fract x := by
    simpa [tent,abs_of_nonneg (Int.fract_nonneg x)] using h
  linarith [Int.fract_lt_one x]

theorem tent_slope (b : Bool) (x h : ℝ) (hh : 0 ≤ h)
    (h1 : Int.fract x+h ≤ 1)
    (hs : Int.fract x+h ≤ cutPos b ∨ cutPos b ≤ Int.fract x) :
    tent b (x+h)-tent b x = h * (if Int.fract x < cutPos b then 1 else fallRate b) := by
  by_cases hz : h=0
  · simp [hz]
  have he : tent b (x+h) = tent b (Int.fract x+h) := by
    rw [← tent_add_int b (Int.fract x+h) ⌊x⌋]
    congr 1
    linarith [Int.fract_add_floor x]
  rw [he,tent_fract b x,tent_diff]
  have hconst : ∀ z ∈ Ioo (Int.fract x) (Int.fract x+h),
      stepWave (cutPos b) 1 (fallRate b) z = (if Int.fract x < cutPos b then 1 else fallRate b) := by
    intro z hz'
    rw [stepWave,Int.fract_eq_self.mpr ⟨(Int.fract_nonneg x).trans hz'.1.le, hz'.2.trans_le h1⟩]
    rcases hs with hs|hs
    · rw [if_pos (hz'.2.trans_le hs),if_pos (by linarith [hz'.1,hz'.2])]
    · rw [if_neg (not_lt.mpr (hs.trans hz'.1.le)),if_neg (not_lt.mpr hs)]
  rw [intervalIntegral.integral_congr_Ioo_of_le (by linarith) hconst]
  simp

end OMA.S_mo_286295
end

section
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology Interval
namespace OMA.S_mo_286295

def freq : ℕ → ℕ
  | 0 => 1
  | n+1 => freq n * (256*(n+1))

theorem freq_lower (n : ℕ) : 256^n ≤ freq n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, freq]
    exact Nat.mul_le_mul ih (by omega)

theorem freq_pos (n : ℕ) : 0 < freq n := (by positivity : 0 < 256^n).trans_le (freq_lower n)

theorem freq_dvd {i j : ℕ} (h : i ≤ j) : freq i ∣ freq j := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j _ ih => exact ih.trans ⟨_,rfl⟩

def amplitude (n : ℕ) : ℝ := 8^n / freq n
def skew (n : ℕ) : Bool := decide (n % 2 = 1)
def term (n : ℕ) (x : ℝ) := amplitude n * tent (skew n) (freq n*x)
def profile (x : ℝ) := ∑' n, term n x
def mesh (n : ℕ) : ℝ := 1 / freq (n+1)
def delta (n : ℕ) : ℝ := 1 / (256*((n:ℝ)+1))

theorem amplitude_pos (n : ℕ) : 0 < amplitude n := div_pos (by positivity) (by exact_mod_cast freq_pos n)

theorem amplitude_freq (n : ℕ) : amplitude n * (freq n : ℝ) = 8^n := by
  exact div_mul_cancel₀ _ (by exact_mod_cast (freq_pos n).ne')

theorem amplitude_slope (n : ℕ) : amplitude n * 8^n ≤ ((1/2:ℝ)^n)^2 := by
  have hl : (256:ℝ)^n ≤ freq n := by exact_mod_cast freq_lower n
  have hn : (0:ℝ) < freq n := by exact_mod_cast freq_pos n
  rw [amplitude,div_mul_eq_mul_div,div_le_iff₀ hn]
  calc
    (8:ℝ)^n * 8^n = ((1/2:ℝ)^n)^2 * 256^n := by
      rw [sq,← mul_pow,← mul_pow,← mul_pow]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (sq_nonneg _)

theorem amplitude_bound (n : ℕ) : amplitude n ≤ (1/2:ℝ)^n := by
  have h8 := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 8) (n:=n)
  have hh := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1) (n:=n)
  have h1 := mul_le_mul_of_nonneg_left h8 (amplitude_pos n).le
  have h2 := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (1/2:ℝ)^n)
  linarith [amplitude_slope n, show ((1/2:ℝ)^n)^2=(1/2:ℝ)^n*(1/2:ℝ)^n by ring]

theorem term_summable (x : ℝ) : Summable (fun n => term n x) := by
  apply Summable.of_norm_bounded (g := fun n => (1/2:ℝ)^n * 3)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right 3)
  intro n
  rw [term,Real.norm_eq_abs,abs_mul,abs_of_pos (amplitude_pos n)]
  exact mul_le_mul (amplitude_bound n) (tent_bound ..) (abs_nonneg _) (by positivity)

theorem term_lip (n : ℕ) (x y : ℝ) : |term n y-term n x| ≤ (3*8^n)*|y-x| := by
  simp only [term,← mul_sub,abs_mul,abs_of_pos (amplitude_pos n)]
  have h := tent_lip (skew n) (freq n*x) (freq n*y)
  simp only [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg (freq n) : (0:ℝ) ≤ freq n)] at h
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left h (amplitude_pos n).le
    _ = _ := by rw [← amplitude_freq n]; ring

theorem term_holder (n : ℕ) (x y : ℝ) :
    |term n y-term n x| ≤ (1/2:ℝ)^n * (6*Real.sqrt |y-x|) := by
  let D := |term n y-term n x|
  have h0 : 0 ≤ D := abs_nonneg _
  have hu : D ≤ amplitude n*6 := by
    change |amplitude n * _ - amplitude n * _| ≤ _
    rw [← mul_sub,abs_mul,abs_of_pos (amplitude_pos n)]
    apply mul_le_mul_of_nonneg_left _ (amplitude_pos n).le
    exact (abs_sub _ _).trans (by linarith [tent_bound (skew n) (freq n*y),tent_bound (skew n) (freq n*x)])
  have hp := mul_le_mul hu (term_lip n x y) h0 (mul_nonneg (amplitude_pos n).le (by norm_num : (0:ℝ) ≤ 6))
  have hs := mul_le_mul_of_nonneg_right (amplitude_slope n) (abs_nonneg (y-x))
  have hsqrt := Real.sq_sqrt (abs_nonneg (y-x))
  have hg : D^2 ≤ 18 * (((1/2:ℝ)^n)^2 * |y-x|) := by
    change D * D ≤ _ at hp
    nlinarith only [hp,hs]
  have hsq : D^2 ≤ ((1/2:ℝ)^n * (6*Real.sqrt |y-x|))^2 := by
    rw [mul_pow,mul_pow,hsqrt]
    nlinarith [mul_nonneg (sq_nonneg ((1/2:ℝ)^n)) (abs_nonneg (y-x))]
  exact le_of_sq_le_sq hsq (by positivity)

theorem profile_holder (x y : ℝ) : |profile y-profile x| ≤ 12*Real.sqrt |y-x| := by
  rw [profile, profile, ← (term_summable y).tsum_sub (term_summable x), ← Real.norm_eq_abs]
  have hh : HasSum (fun n : ℕ => (1/2:ℝ)^n) 2 := by
    convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1) using 1
    norm_num
  convert (tsum_of_norm_bounded (f := fun n => term n y-term n x) (hh.mul_right (6*Real.sqrt |y-x|))
    (fun n => by simpa only [Real.norm_eq_abs] using term_holder n x y)) using 1
  ring

theorem mesh_pos (n : ℕ) : 0 < mesh n := one_div_pos.mpr (by exact_mod_cast freq_pos (n+1))
theorem delta_pos (n : ℕ) : 0 < delta n := by unfold delta; positivity
theorem delta_small (n : ℕ) : delta n ≤ 1/8 := by
  rw [delta,div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<8)]
  linarith [Nat.cast_nonneg (α:=ℝ) n]
theorem freq_mesh (n : ℕ) : (freq n : ℝ)*mesh n = delta n := by
  have hn : (freq n:ℝ) ≠ 0 := by exact_mod_cast (freq_pos n).ne'
  unfold mesh delta
  rw [freq, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  push_cast
  field_simp
theorem delta_zero : Tendsto delta atTop (𝓝 0) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  change Tendsto (fun n : ℕ => 1 / (256* ((n:ℝ)+1))) _ _
  simpa [div_eq_mul_inv,mul_comm] using
    (h.const_mul (256:ℝ)⁻¹)
theorem mesh_zero : Tendsto mesh atTop (𝓝 0) := by
  apply squeeze_zero (fun n => (mesh_pos n).le) _ delta_zero
  intro n
  rw [← freq_mesh]
  exact le_mul_of_one_le_left (mesh_pos n).le (by exact_mod_cast freq_pos n)

theorem term_still (n j : ℕ) (hj : n<j) (x : ℝ) : term j (x+mesh n) = term j x := by
  obtain ⟨m, hm⟩ := freq_dvd (show n+1 ≤ j from hj)
  have hn : (freq (n+1):ℝ) ≠ 0 := by exact_mod_cast (freq_pos (n+1)).ne'
  have h : (freq j:ℝ)*mesh n = m := by
    rw [hm,mesh,Nat.cast_mul]
    field_simp
  unfold term
  rw [mul_add,h]
  congr 1
  simpa using (tent_periodic (skew j)).nsmul m (freq j * x)

theorem profile_increment (n : ℕ) (x : ℝ) :
    profile (x+mesh n) - profile x =
      (∑ j ∈ range n, (term j (x+mesh n)-term j x)) + (term n (x+mesh n)-term n x) := by
  rw [profile,profile,← (term_summable _).tsum_sub (term_summable _), ← Finset.sum_range_succ]
  apply tsum_eq_sum
  intro j hj
  rw [term_still n j (by simpa using hj) x,sub_self]

theorem prior_bound (n : ℕ) (x : ℝ) :
    |∑ j ∈ range n, (term j (x+mesh n)-term j x)| < 8^n*mesh n := by
  have hg := geom_sum_mul (8:ℝ) n
  have hlt : 3*(∑ i ∈ range n, (8:ℝ)^i) < 8^n := by
    nlinarith [Finset.sum_nonneg (s:=range n) (fun i _ => (by positivity : 0 ≤ (8:ℝ)^i))]
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range n, (3*8^j)*mesh n := Finset.sum_le_sum fun j _ => by
      simpa [abs_of_pos (mesh_pos n)] using term_lip j x (x+mesh n)
    _ = (3*∑ j ∈ range n, (8:ℝ)^j)*mesh n := by rw [← Finset.sum_mul, Finset.mul_sum]
    _ < _ := mul_lt_mul_of_pos_right hlt (mesh_pos n)

end OMA.S_mo_286295
end

section
noncomputable section
open MeasureTheory Set Filter
open scoped Interval Topology
namespace OMA.S_mo_286295

def meanProfile (e : ℝ) := ∫ x in (0:ℝ)..1, signum (profile (x+e)-profile x)

theorem profile_continuous : Continuous profile := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨(ε/12)^2, by positivity, ?_⟩
  intro y hy
  rw [Real.dist_eq] at hy ⊢
  have h := Real.sqrt_lt_sqrt (abs_nonneg _) hy
  rw [Real.sqrt_sq (by positivity : 0 ≤ ε/12)] at h
  linarith [profile_holder x y]

private def sawSign (n : ℕ) (x : ℝ) :=
  stepWave (cutPos (skew n)) 1 (-1) (freq n * x)

private def errStep (n : ℕ) (x : ℝ) :=
  2 * (stepWave (cutPos (skew n)) 1 0 (freq n*x) -
    stepWave (cutPos (skew n)-delta n) 1 0 (freq n*x) +
    stepWave (1-delta n) 0 1 (freq n*x))

private theorem posSlope (n : ℕ) (x : ℝ) (h1 : Int.fract (freq n*x)+delta n ≤ 1)
    (hs : Int.fract (freq n*x)+delta n ≤ cutPos (skew n) ∨ cutPos (skew n) ≤ Int.fract (freq n*x)) :
    signum (profile (x+mesh n)-profile x) = sawSign n x := by
  have he : term n (x+mesh n) - term n x =
      (8:ℝ)^n * mesh n * (if Int.fract (freq n*x) < cutPos (skew n) then 1 else fallRate (skew n)) := by
    rw [term, term, ← mul_sub, mul_add, freq_mesh, tent_slope _ _ _ (delta_pos n).le h1 hs,←freq_mesh,←amplitude_freq n]
    ring
  rw [profile_increment,he]
  have h := (abs_lt.mp (prior_bound n x))
  unfold sawSign stepWave
  by_cases hb : Int.fract ((freq n:ℝ)*x) < cutPos (skew n)
  · simp only [if_pos hb,mul_one]
    rw [signum,if_pos (by linarith [h.1])]
  · simp only [if_neg hb]
    have hneg : (∑ j ∈ Finset.range n, (term j (x+mesh n)-term j x)) +
        8^n*mesh n*fallRate (skew n) < 0 := by
      cases hc : skew n <;> simp only [fallRate,Bool.false_eq_true,↓reduceIte] <;>
        nlinarith [h.2, show 0 < (8:ℝ)^n*mesh n from mul_pos (by positivity) (mesh_pos n)]
    rw [signum,if_neg (not_lt.mpr hneg.le),if_pos hneg]

private theorem error_le (n : ℕ) (x : ℝ) :
    |signum (profile (x+mesh n)-profile x)-sawSign n x| ≤ errStep n x := by
  let s := Int.fract ((freq n:ℝ)*x)
  let p := cutPos (skew n)
  have hΔ := delta_pos n
  have a : |signum (profile (x+mesh n)-profile x)-sawSign n x| ≤ 2 := by
    apply (abs_sub _ _).trans
    have hσ := norm_signum_le (profile (x+mesh n)-profile x)
    rw [Real.norm_eq_abs] at hσ
    have hw : |sawSign n x|=1 := by unfold sawSign stepWave; split <;> norm_num
    linarith
  change _ ≤ 2*((if s<p then 1 else 0)-(if s<p-delta n then 1 else 0)+(if s<1-delta n then 0 else 1))
  by_cases ht : s < p-delta n
  · have hp : s < p := by linarith
    rw [if_pos hp,if_pos ht]
    by_cases hz : s<1-delta n
    · rw [if_pos hz,posSlope n x (by change s+_ ≤ _; linarith) (Or.inl (by change s+_ ≤ p; linarith))]
      norm_num
    · rw [if_neg hz]; linarith
  · rw [if_neg ht]
    by_cases hp : s<p
    · rw [if_pos hp]; split <;> linarith
    · rw [if_neg hp]
      by_cases hz : s<1-delta n
      · rw [if_pos hz,posSlope n x (by change s+_ ≤ _; linarith) (Or.inr (not_lt.mp hp))]
        norm_num
      · rw [if_neg hz]; linarith

private theorem wave_scaled_int (p u v : ℝ) (n : ℕ) :
    IntervalIntegrable (fun x : ℝ => stepWave p u v (freq n*x)) volume 0 1 := by
  have hn : (freq n : ℝ) ≠ 0 := by exact_mod_cast (freq_pos n).ne'
  simpa [hn] using (stepWave_integrable p u v 0 (freq n)).comp_mul_left (c:=(freq n:ℝ))

private theorem sign_scaled_int (n : ℕ) : IntervalIntegrable
    (fun x => signum (profile (x+mesh n)-profile x)) volume 0 1 := by
  rw [intervalIntegrable_iff]
  apply Measure.integrableOn_of_bounded (M:=1) (by simp [uIoc,Real.volume_Ioc])
  · exact (measurable_signum.comp ((profile_continuous.comp (continuous_id.add_const _)).sub
      profile_continuous).measurable).aestronglyMeasurable
  · exact .of_forall fun _ => norm_signum_le _

theorem mean_error (n : ℕ) :
    |meanProfile (mesh n) - (2*cutPos (skew n)-1)| ≤ 4*delta n := by
  let p := cutPos (skew n)
  have hp : 1/2 ≤ p ∧ p ≤ 1 := by dsimp [p,cutPos]; split <;> norm_num
  have hd := delta_pos n
  have hd8 := delta_small n
  have hp' : 0≤p-delta n ∧ p-delta n≤1 := by constructor <;> linarith
  have he' : 0≤1-delta n ∧ 1-delta n≤1 := by constructor <;> linarith
  have hf : IntervalIntegrable (sawSign n) volume 0 1 := wave_scaled_int p 1 (-1) n
  have hs := sign_scaled_int n
  have hi1 := wave_scaled_int p 1 0 n
  have hi2 := wave_scaled_int (p-delta n) 1 0 n
  have hi3 := wave_scaled_int (1-delta n) 0 1 n
  have herr : IntervalIntegrable (errStep n) volume 0 1 := ((hi1.sub hi2).add hi3).const_mul _
  have hw : (∫ x in (0:ℝ)..1, sawSign n x) = 2*p-1 := by
    change (∫ x in (0:ℝ)..1, stepWave p 1 (-1) (freq n*x)) = _
    rw [stepWave_scaled p 1 (-1) (by linarith [hp.1]) hp.2 _ (freq_pos _)]
    ring
  have hi : (∫ x in (0:ℝ)..1, errStep n x) = 4*delta n := by
    unfold errStep
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (hi1.sub hi2) hi3,
      intervalIntegral.integral_sub hi1 hi2,stepWave_scaled p 1 0 (by linarith [hp.1]) hp.2 _ (freq_pos _),
      stepWave_scaled _ 1 0 hp'.1 hp'.2 _ (freq_pos _),stepWave_scaled _ 0 1 he'.1 he'.2 _ (freq_pos _)]
    ring
  change |meanProfile (mesh n) - (2*p-1)| ≤ _
  rw [←hw,meanProfile,←intervalIntegral.integral_sub hs hf,←hi]
  apply (intervalIntegral.abs_integral_le_integral_abs (by norm_num : (0:ℝ)≤1)).trans
  exact intervalIntegral.integral_mono_on (by norm_num) (hs.sub hf).abs herr (fun x _ => error_le n x)

theorem meanProfile_even : Tendsto (fun n : ℕ => meanProfile (mesh (2*n))) atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => 2*n) atTop atTop := tendsto_atTop_atTop.mpr fun b => ⟨b,fun a ha => by omega⟩
  have hd := (delta_zero.comp hl).const_mul 4
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hd.eventually_lt_const (show (4:ℝ)*0<ε by simpa using hε)] with n hn
  have h := mean_error (2*n)
  have hh : (2*n)%2=0 := by omega
  simpa [Real.dist_eq,skew,cutPos,hh] using lt_of_le_of_lt h hn

theorem meanProfile_odd : Tendsto (fun n : ℕ => meanProfile (mesh (2*n+1))) atTop (𝓝 (1/2:ℝ)) := by
  have hl : Tendsto (fun n : ℕ => 2*n+1) atTop atTop := tendsto_atTop_atTop.mpr fun b => ⟨b,fun a ha => by omega⟩
  have hd := (delta_zero.comp hl).const_mul 4
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hd.eventually_lt_const (show (4:ℝ)*0<ε by simpa using hε)] with n hn
  have h := mean_error (2*n+1)
  have hh : (2*n+1)%2=1 := by omega
  norm_num [Real.dist_eq,skew,cutPos,hh] at h ⊢
  exact h.trans_lt hn

end OMA.S_mo_286295
end

section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Interval BoundedContinuousFunction
namespace OMA.S_mo_286295

def counterProcess (t z : ℝ) := z*(10+profile t)

theorem counter_gauss : IsGaussianProcess counterProcess normal := by
  let : IsGaussian normal := inferInstanceAs (IsGaussian (gaussianReal 0 1))
  constructor
  intro I
  let L : ℝ →L[ℝ] I → ℝ :=
    { toFun := fun z i => z*(10+profile i)
      map_add' := by intro x y; ext i; simp [add_mul]
      map_smul' := by intro c x; ext i; simp [mul_assoc] }
  exact IsGaussian.hasGaussianLaw_id.map L

theorem counter_centered (t : ℝ) : ∫ z, counterProcess t z ∂normal = 0 := by
  simp [counterProcess,integral_mul_const,normal]

theorem counter_holder (z x y : ℝ) :
    |counterProcess y z-counterProcess x z| ≤ (12*|z|)*Real.sqrt |y-x| := by
  rw [show counterProcess y z-counterProcess x z = z*(profile y-profile x) by unfold counterProcess; ring,abs_mul]
  simpa [mul_left_comm,mul_assoc,mul_comm] using mul_le_mul_of_nonneg_left (profile_holder x y) (abs_nonneg z)

private theorem signum_mul (x y : ℝ) : signum (x*y) = signum x * signum y := by
  rcases lt_trichotomy x 0 with hx|rfl|hx <;> rcases lt_trichotomy y 0 with hy|rfl|hy <;>
    simp_all [signum,mul_pos_iff,mul_neg_iff] <;> grind

theorem counter_integral (e z : ℝ) :
    integralSign counterProcess e 1 z = signum z * meanProfile e := by
  unfold integralSign meanProfile
  rw [intervalIntegral.integral_of_le zero_le_one,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [show inc counterProcess e t z = z*(profile (t+e)-profile t) by simp only [inc,counterProcess]; ring,
    signum_mul]

def counterDist (e : ℝ) : ProbabilityMeasure ℝ :=
  ProbabilityMeasure.map (⟨normal,inferInstance⟩ : ProbabilityMeasure ℝ) (f := integralSign counterProcess e 1) (by
    change AEMeasurable (fun z => integralSign counterProcess e 1 z) normal
    simp_rw [counter_integral]; exact (measurable_signum.mul_const _).aemeasurable)

private def testAbs : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ℝ => min 1 |x|)
    (continuous_const.min continuous_abs) 1 (fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]
      exact min_le_left _ _)

private theorem integral_test (e : ℝ) :
    ∫ z, testAbs z ∂(counterDist e : Measure ℝ) = min 1 |meanProfile e| := by
  have hm : Measurable (fun z => integralSign counterProcess e 1 z) := by
    simp_rw [counter_integral]; exact measurable_signum.mul_const _
  change (∫ z, testAbs z ∂(normal.map (integralSign counterProcess e 1))) = _
  rw [integral_map hm.aemeasurable testAbs.continuous.aestronglyMeasurable]
  change (∫ z, min 1 |integralSign counterProcess e 1 z| ∂normal) = _
  apply (integral_congr_ae (g := fun _ => min 1 |meanProfile e|) ?_).trans
  · simp
  · filter_upwards [normal.ae_ne (0:ℝ)] with z hz
    rw [counter_integral,abs_mul]
    have hsign : |signum z|=1 := by
      rcases lt_or_gt_of_ne hz with h|h
      · simp [signum,h,not_lt.mpr h.le]
      · simp [signum,h]
    rw [hsign,one_mul]

theorem counter_no_weak_limit : ¬ ∃ ν : ProbabilityMeasure ℝ,
    Tendsto counterDist (𝓝[>] (0:ℝ)) (𝓝 ν) := by
  rintro ⟨ν,hν⟩
  have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν) testAbs
  simp only [integral_test] at ht
  have hm : Tendsto mesh atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨mesh_zero,.of_forall mesh_pos⟩
  have h2 : Tendsto (fun n : ℕ => 2*n) atTop atTop := tendsto_atTop_atTop.mpr fun b =>
    ⟨b,fun n hn => by omega⟩
  have h3 : Tendsto (fun n : ℕ => 2*n+1) atTop atTop := tendsto_atTop_atTop.mpr fun b =>
    ⟨b,fun n hn => by omega⟩
  have h0 := tendsto_nhds_unique (ht.comp (hm.comp h2)) ((tendsto_const_nhds (x := (1:ℝ))).min meanProfile_even.abs)
  have h1 := tendsto_nhds_unique (ht.comp (hm.comp h3)) ((tendsto_const_nhds (x := (1:ℝ))).min meanProfile_odd.abs)
  norm_num at h0 h1
  linarith

end OMA.S_mo_286295
end

section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory Topology
namespace OMA.S_mo_286295





theorem source_solution : perturbationLimit ∧ gaussianCounterexample := by
  constructor
  · intro Ω mΩ P hP H hH h₁ B R hm hR hg hμ hc hD
    have hlim := perturbed_second_moment hH h₁ (incremental_of_fbm hH hg hμ hc) hm hR hD
    exact ⟨hlim,fun T hT η hη => uniform_probability (Y := fun t ω => B t ω+R t ω) (hm.add hR) hlim T η hT hη⟩
  · refine ⟨counterProcess,?_,counter_gauss,counter_centered,?_,?_,?_⟩
    · exact measurable_snd.mul (measurable_const.add (profile_continuous.measurable.comp measurable_fst))
    · exact fun z => ⟨12*|z|,by positivity,counter_holder z⟩
    · intro e
      change AEMeasurable (fun z => integralSign counterProcess e 1 z) normal
      simp_rw [counter_integral]
      exact (measurable_signum.mul_const _).aemeasurable
    · exact counter_no_weak_limit
end OMA.S_mo_286295
end

theorem OMA.solution : type_of% @OMA.S_mo_286295.main := OMA.S_mo_286295.source_solution
