import OMAStatements.S_mo_448357

/-!
# Uniform exponential moments for the greedy runner

This disproves Nate River’s proposed quadratic logarithmic survival-time bound.
The conjecture and the definition of admissible strategies are formalized by
Sudharsan Rajendiran. The probabilistic argument and formal disproof were
contributed by Felix Graeber.
-/

section
open MeasureTheory Filter Real
open OMA.S_mo_448357

noncomputable section

namespace FelixRunner

def sq (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2 ^ 2
def dot (p : ℝ × ℝ) (t : ℝ) : ℝ := p.1 * cos t + p.2 * sin t
def sign (p : ℝ × ℝ) (t : ℝ) : ℝ := if dot p t ≤ 0 then 1 else -1
def step (p : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (p.1 + sign p t * cos t, p.2 + sign p t * sin t)

theorem step_sq (p : ℝ × ℝ) (t : ℝ) :
    sq (step p t) = sq p + 1 - 2 * |dot p t| := by
  rcases le_or_gt (dot p t) 0 with h|h
  · simp only [sq, step, sign, if_pos h, one_mul, abs_of_nonpos h]
    unfold dot
    nlinarith [Real.sin_sq_add_cos_sq t]
  · simp only [sq, step, sign, if_neg (not_le.mpr h), neg_one_mul, abs_of_pos h]
    unfold dot
    nlinarith [Real.sin_sq_add_cos_sq t]

def hist : (n : ℕ) → (Fin n → ℝ) → ℝ × ℝ
  | 0, _ => (0,0)
  | n+1, v => step (hist n (fun i => v i.castSucc)) (v (Fin.last n))

theorem dot_cont : Continuous (fun (s : (ℝ × ℝ) × ℝ) => dot s.1 s.2) := by
  unfold dot
  fun_prop

theorem step_meas : Measurable (fun (s : (ℝ × ℝ) × ℝ) => step s.1 s.2) := by
  have hsign : Measurable (fun (s : (ℝ × ℝ) × ℝ) => sign s.1 s.2) :=
    Measurable.ite (measurableSet_le dot_cont.measurable measurable_const) measurable_const measurable_const
  unfold step
  fun_prop

theorem hist_meas (n : ℕ) : Measurable (hist n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact step_meas.comp ((ih.comp (measurable_pi_lambda _ fun _ => measurable_pi_apply _)).prodMk
      (measurable_pi_apply _))

def greedy : Strategy where
  choice n v := decide (dot (hist n (fun i => v i.castSucc)) (v (Fin.last n)) ≤ 0)
  meas n := by
    apply measurable_to_bool
    change MeasurableSet {v : Fin (n+1) → ℝ | decide _ = true}
    simp only [decide_eq_true_eq]
    exact measurableSet_le (dot_cont.measurable.comp (((hist_meas n).comp
      (measurable_pi_lambda _ fun _ => measurable_pi_apply _)).prodMk (measurable_pi_apply _))) measurable_const

theorem pos_greedy (θ : ℕ → ℝ) (n : ℕ) : pos greedy θ n = hist n (fun i => θ i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pos, ih]
    simp [hist, step, sign, greedy]

instance : IsProbabilityMeasure unifAngle := by
  constructor
  simp only [unifAngle, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    Real.volume_Ico, sub_zero]
  rw [← ENNReal.ofReal_mul (by positivity)]
  rw [one_div, inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

abbrev μ (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi (fun _ => unifAngle)

end FelixRunner
end

section
open MeasureTheory Real Filter
open scoped ENNReal
open OMA.S_mo_448357

noncomputable section
namespace FelixRunner

private def profile (z t : ℝ) := exp (-z * |sin t|)

private theorem profile_cont (z : ℝ) : Continuous (profile z) := by
  change Continuous (fun t : ℝ => exp (-z * |sin t|))
  fun_prop

private theorem profile_integral {z : ℝ} (hz : 0<z) (w : ℝ) :
    (∫ t, profile z (t+w) ∂unifAngle) ≤ 1/z := by
  let f := profile z
  have cont := profile_cont z
  have integ (s t : ℝ) : IntervalIntegrable f volume s t := cont.intervalIntegrable _ _
  have per : Function.Periodic f π := by
    intro t
    simp [f,profile,Real.sin_add_pi]
  have per₂ : Function.Periodic f (2*π) := by simpa [two_nsmul,two_mul] using per.nsmul 2
  have rot : (∫ t in 0..2*π, f (t+w)) = ∫ t in 0..2*π, f t := by
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (2*π)]
    simpa using per₂.intervalIntegral_add_eq w 0
  have doub := per.intervalIntegral_add_zsmul_eq (2 : ℤ) 0 integ
  have half : (∫ t in π/2..π, f t) = ∫ t in 0..π/2, f t := by
    have idf : (fun t => f (π-t)) = f := by funext t; simp [f,profile,Real.sin_pi_sub]
    have h := intervalIntegral.integral_comp_sub_left (a:=π/2) (b:=π) f π
    rw [idf,sub_self,show π-π/2=π/2 by ring] at h
    exact h
  have four : (∫ t in 0..2*π, f t) = 4*∫ t in 0..π/2, f t := by
    have h := intervalIntegral.integral_add_adjacent_intervals (integ 0 (π/2)) (integ (π/2) π)
    rw [half] at h
    simpa [two_zsmul,two_mul,←h,show (4:ℝ)=2+2 by norm_num,add_mul] using doub
  let c := z*(2/π)
  have hc : 0<c := by dsimp [c]; positivity
  have major : (∫ t in 0..π/2, f t) ≤ ∫ t in 0..π/2, exp ((-c)*t) := by
    apply intervalIntegral.integral_mono_on (by positivity) (integ _ _)
      ((by fun_prop : Continuous (fun t : ℝ => exp ((-c)*t))).intervalIntegrable _ _)
    intro t ht
    apply exp_le_exp.mpr
    have h := (Real.mul_le_sin ht.1 ht.2).trans (le_abs_self (sin t))
    dsimp [c]
    nlinarith [mul_le_mul_of_nonneg_left h hz.le]
  have ub : (∫ t in 0..π/2, exp ((-c)*t)) ≤ 1/c := by
    rw [intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hc.ne'),integral_exp]
    simp only [mul_zero,exp_zero,smul_eq_mul,inv_neg]
    rw [one_div]
    nlinarith [mul_nonneg (inv_nonneg.mpr hc.le) (exp_pos ((-c)*(π/2))).le]
  unfold unifAngle
  rw [integral_smul_measure, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : 0≤2*π)]
  change (ENNReal.ofReal (1/(2*π))).toReal * (∫ t in 0..2*π, f (t+w)) ≤ 1/z
  rw [ENNReal.toReal_ofReal (by positivity),rot,four]
  calc (1/(2*π))*(4*∫ t in 0..π/2, f t) ≤ (1/(2*π))*(4*(1/c)) := by
         gcongr
         exact major.trans ub
       _ = 1/z := by dsimp [c]; field_simp; ring

private theorem radial_angle (p : ℝ × ℝ) :
    ∃ ρ w : ℝ, 0 ≤ ρ ∧ ρ^2 = sq p ∧ ∀ t : ℝ, |dot p t| = ρ * |sin (t+w)| := by
  let x : ℂ := ⟨p.1,p.2⟩
  refine ⟨‖x‖,π/2-x.arg,norm_nonneg _,?_,?_⟩
  · rw [Complex.sq_norm, Complex.normSq_apply]
    change p.1 * p.1 + p.2 * p.2 = _
    simp [sq,pow_two]
  · intro t
    rw [← abs_of_nonneg (norm_nonneg x) ,← abs_mul]
    congr 1
    rw [show t+(π/2-x.arg)=π/2-(x.arg-t) by ring,Real.sin_pi_div_two_sub,Real.cos_sub]
    change p.1*cos t + p.2*sin t = _
    rw [← show ‖x‖*cos x.arg=p.1 from Complex.norm_mul_cos_arg x,
      ← show ‖x‖*sin x.arg=p.2 from Complex.norm_mul_sin_arg x]
    ring

private theorem profile_integrable (z w : ℝ) : Integrable (fun t => profile z (t+w)) unifAngle := by
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  have h : Continuous (fun t => profile z (t+w)) := (profile_cont z).comp (continuous_id.add continuous_const)
  exact (h.continuousOn.integrableOn_compact (K:=Set.Icc (0:ℝ) (2*π)) isCompact_Icc).mono_set
    Set.Ico_subset_Icc_self

theorem step_drift {a : ℝ} (ha : 0<a) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ p : ℝ × ℝ,
      (∫⁻ t, ENNReal.ofReal (Real.exp (a*sq (step p t))) ∂unifAngle) ≤
      (2:ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.exp (a*sq p)) + K := by
  let b := exp a / a
  have hb : 0<b := div_pos (exp_pos a) ha
  refine ⟨ENNReal.ofReal (exp (a*(b^2+1))),ENNReal.ofReal_ne_top,?_⟩
  intro p
  obtain ⟨ρ,w,hρ,hsq,hw⟩ := radial_angle p
  rcases lt_or_ge ρ b with small | large
  · have low : sq p ≤ b^2 := hsq ▸ (pow_le_pow_left₀ hρ small.le 2)
    calc
      _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (exp (a*(b^2+1))) ∂unifAngle := by
        apply lintegral_mono
        intro t
        apply ENNReal.ofReal_le_ofReal
        apply exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left _ ha.le
        rw [step_sq]
        linarith [abs_nonneg (dot p t)]
      _ ≤ _ := by simp
  · let z := 2*a*ρ
    have hz : 0<z := mul_pos (by positivity) (hb.trans_le large)
    have coeff : exp a/z ≤ 1/2 := by
      apply (div_le_iff₀ hz).mpr
      have h := (div_le_iff₀ ha).mp (show exp a/a ≤ ρ from large)
      dsimp [z]
      linarith
    let C := exp (a*sq p) * exp a
    have idf (t : ℝ) : exp (a*sq (step p t)) = C*profile z (t+w) := by
      rw [step_sq,hw]
      dsimp [C,profile,z]
      rw [← exp_add,← exp_add]
      congr 1
      ring
    have he := ENNReal.ofReal_le_ofReal (profile_integral hz w)
    rw [ofReal_integral_eq_lintegral_ofReal (profile_integrable z w)
      (Eventually.of_forall fun t => (exp_pos _).le)] at he
    have hc : 0 ≤ C := mul_nonneg (exp_pos _).le (exp_pos _).le
    calc
      _ = ENNReal.ofReal C * ∫⁻ t, ENNReal.ofReal (profile z (t+w)) ∂unifAngle := by
        simp_rw [idf,ENNReal.ofReal_mul hc]
        exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
          (((profile_cont z).comp (continuous_id.add continuous_const)).measurable))
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal (1/z) := by gcongr
      _ ≤ (2:ℝ≥0∞)⁻¹ * ENNReal.ofReal (exp (a*sq p)) := by
        rw [← ENNReal.ofReal_mul hc]
        have hreal : C*(1/z) ≤ (1/2)*exp (a*sq p) := by
          calc _ = exp (a*sq p)*(exp a/z) := by dsimp [C]; ring
               _ ≤ _ := by simpa [mul_comm] using mul_le_mul_of_nonneg_left coeff (exp_pos (a*sq p)).le
        have h := ENNReal.ofReal_le_ofReal hreal
        rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/2), ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)] at h
        norm_num at h ⊢
        exact h
      _ ≤ _ := le_self_add

end FelixRunner
end

section
open MeasureTheory Real Set
open scoped ENNReal
open OMA.S_mo_448357
noncomputable section
namespace FelixRunner

def potential (a : ℝ) (p : ℝ × ℝ) := ENNReal.ofReal (exp (a*sq p))

theorem measurable_potential (a : ℝ) : Measurable (potential a) := by
  unfold potential sq
  fun_prop

def moment (a : ℝ) (k : ℕ) := ∫⁻ h, potential a (hist k h) ∂(μ k)

private theorem split_hist (n : ℕ) (x : ℝ × (Fin n → ℝ)) :
    hist (n+1) ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)).symm x)
      = step (hist n x.2) x.1 := by
  change hist (n+1) (Fin.insertNthEquiv _ (Fin.last n) x) = _
  rw [Fin.insertNthEquiv_last]
  simp [hist, Fin.snocEquiv_apply]

theorem moment_step (a : ℝ) (k : ℕ) : moment a (k+1) =
    ∫⁻ h, ∫⁻ t, potential a (step (hist k h) t) ∂unifAngle ∂(μ k) := by
  have hm := (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => unifAngle) (Fin.last k)).symm
  unfold moment
  rw [hm.lintegral_map_equiv]
  simp_rw [split_hist]
  apply lintegral_prod_symm'
  exact (measurable_potential _).comp (step_meas.comp (((hist_meas _).comp measurable_snd).prodMk measurable_fst))

theorem bounded_moment {a : ℝ} {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (h : ∀ p, (∫⁻ t, potential a (step p t) ∂unifAngle) ≤
      (2:ℝ≥0∞)⁻¹ * potential a p + K) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ 0 < M ∧ ∀ k, moment a k ≤ M := by
  refine ⟨2*(K+1), by finiteness, by positivity, ?_⟩
  intro k
  induction k with
  | zero =>
    simp [moment, hist, potential, sq]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (by simp)
  | succ k ih =>
    rw [moment_step]
    calc
      _ ≤ ∫⁻ u, (2:ℝ≥0∞)⁻¹ * potential a (hist k u) + K ∂(μ k) :=
        lintegral_mono (fun v => h _)
      _ = (2:ℝ≥0∞)⁻¹ * moment a k + K := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (show Measurable (fun u => potential a (hist k u)) from (measurable_potential _).comp (hist_meas _))]
        simp [moment]
      _ ≤ (2:ℝ≥0∞)⁻¹ * (2*(K+1)) + K := by gcongr
      _ ≤ 2*(K+1) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul, two_mul]
        gcongr
        simp

def pref {k n : ℕ} (h : k ≤ n) (x : Fin n → ℝ) : Fin k → ℝ := fun i => x (i.castLE h)

theorem preserve_pref {k n : ℕ} (h : k ≤ n) : MeasurePreserving (pref h) (μ n) (μ k) := by
  induction h with
  | refl => exact MeasurePreserving.id _
  | step h ih =>
    rename_i n
    have e := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => unifAngle) (Fin.last n)
    have hp := measurePreserving_snd.comp e
    have eq : Prod.snd ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)) =
        (fun (v : Fin (n+1) → ℝ) i => v i.castSucc) := by
      funext v i
      change v ((Fin.last n).succAbove i) = v i.castSucc
      rw [Fin.succAbove_last]
    rw [eq] at hp
    exact ih.comp hp

def alarm (r : ℝ) (n : ℕ) : Set (Fin n → ℝ) := {x | r^2 ≤ sq (hist n x)}

theorem alarm_meas (r : ℝ) (n : ℕ) : MeasurableSet (alarm r n) := by
  apply measurableSet_le measurable_const
  exact (show Measurable sq by unfold sq; fun_prop).comp (hist_meas _)

theorem alarm_le {a r : ℝ} (ha : 0 < a) (k : ℕ) :
    μ k (alarm r k) ≤ moment a k / ENNReal.ofReal (exp (a*r^2)) := by
  apply le_trans (measure_mono ?_) (meas_ge_le_lintegral_div
    (((measurable_potential _).comp (hist_meas k)).aemeasurable)
    (ENNReal.ofReal_ne_zero_iff.mpr (exp_pos _)) ENNReal.ofReal_ne_top)
  intro x hx
  apply ENNReal.ofReal_le_ofReal
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx ha.le)

theorem failed_eq (r : ℝ) (n : ℕ) : {x | Survives greedy r n x}ᶜ =
    ⋃ i : Fin (n+1), (pref (Nat.le_of_lt_succ i.isLt)) ⁻¹' alarm r i.val := by
  ext x
  simp only [mem_compl_iff, mem_ofPred_eq, Survives, not_forall, not_lt, mem_iUnion, mem_preimage]
  constructor
  · rintro ⟨k,hk,h⟩
    refine ⟨⟨k, Nat.lt_succ_of_le hk⟩, ?_⟩
    rw [pos_greedy] at h
    have e : (fun i : Fin k => if h : (i:ℕ) < n then x ⟨i,h⟩ else 0) = pref hk x := by
      funext i
      simp [pref, lt_of_lt_of_le i.isLt hk]
      rfl
    rw [e] at h
    exact h
  · rintro ⟨i,hi⟩
    have hle := Nat.le_of_lt_succ i.isLt
    refine ⟨i.val, hle, ?_⟩
    rw [pos_greedy]
    have e : (fun j : Fin i.val => if h : (j:ℕ) < n then x ⟨j,h⟩ else 0) = pref hle x := by
      funext j
      simp [pref, lt_of_lt_of_le j.isLt hle]
      rfl
    rw [e]
    exact hi

theorem failure_bound {a M : ℝ} (ha : 0<a) (hM : ∀ k, moment a k ≤ ENNReal.ofReal M)
    (r : ℝ) (n : ℕ) : μ n {x | Survives greedy r n x}ᶜ ≤
      ((n:ℝ≥0∞)+1) * (ENNReal.ofReal M / ENNReal.ofReal (exp (a*r^2))) := by
  rw [failed_eq]
  apply (measure_iUnion_fintype_le _ _).trans
  calc
    _ ≤ ∑ _i : Fin (n+1), ENNReal.ofReal M / ENNReal.ofReal (exp (a*r^2)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [(preserve_pref _).measure_preimage (alarm_meas _ _).nullMeasurableSet]
      exact (alarm_le ha _).trans (by gcongr; exact hM _)
    _ = _ := by simp [nsmul_eq_mul]
theorem exit_lower_of_moments {a M : ℝ} (ha : 0<a) (hM : 0<M)
    (h : ∀ k, moment a k ≤ ENNReal.ofReal M) (r : ℝ) (n : ℕ)
    (hn : ((n:ℝ)+1)*M ≤ exp (a*r^2)/2) :
    ENNReal.ofReal ((n:ℝ)/2) ≤ expectedExit greedy r := by
  have hs (k : ℕ) (hk : k < n) : (2:ℝ≥0∞)⁻¹ ≤ μ k {x | Survives greedy r k x} := by
    have hr : ((k:ℝ)+1)*(M/exp (a*r^2)) ≤ 1/2 := by
      rw [← mul_div_assoc, div_le_iff₀ (exp_pos _)]
      calc
        _ ≤ ((n:ℝ)+1)*M := by gcongr
        _ ≤ _ := by linarith
    have hb := ENNReal.ofReal_le_ofReal hr
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by norm_num),
      ENNReal.ofReal_natCast, ENNReal.ofReal_one, ENNReal.ofReal_div_of_pos (exp_pos _)] at hb
    have hhalf : ENNReal.ofReal (1/2:ℝ) = (2:ℝ≥0∞)⁻¹ := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num [one_div]
    rw [hhalf] at hb
    have hbad : μ k {x | Survives greedy r k x}ᶜ ≤ (2:ℝ≥0∞)⁻¹ := (failure_bound ha h r k).trans hb
    rw [← ENNReal.one_sub_inv_two]
    apply tsub_le_iff_right.mpr
    exact (show 1 ≤ μ k {x | Survives greedy r k x} + μ k {x | Survives greedy r k x}ᶜ from
      (measure_univ (μ := μ k)) ▸ measure_univ_le_add_compl _).trans (add_le_add_right hbad _)
  calc
    _ = ∑ _k ∈ Finset.range n, (2:ℝ≥0∞)⁻¹ := by
      simp [div_eq_mul_inv, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.range n, μ k {x | Survives greedy r k x} :=
      Finset.sum_le_sum (fun k hk => hs k (Finset.mem_range.mp hk))
    _ ≤ _ := ENNReal.sum_le_tsum _
end FelixRunner
end

section
open OMA.S_mo_448357
namespace FelixRunner

theorem disproof_of_survival (σ : Strategy)
    (hσ : ∀ a : ℝ, 0 < a → ∃ K : ℝ, 0 < K ∧ ∀ r : ℝ, 0 < r → ∀ n : ℕ,
      ((n:ℝ)+1)*K ≤ Real.exp (a*r^2)/2 →
        ENNReal.ofReal ((n:ℝ)/2) ≤ expectedExit σ r) :
    ¬ type_of% @OMA.S_mo_448357.main := by
  rintro ⟨c,C,R,hc,hC,hR,hs⟩
  obtain ⟨K,hK,hh⟩ := hσ (C+1) (by linarith)
  let r : ℝ := R+12*K+2
  have hr : R < r := by dsimp [r]; linarith
  have hr1 : 1 < r := by linarith
  have h12 : 12*K ≤ Real.exp (r^2) := by
    have := Real.add_one_le_exp (r^2)
    have h0 : 12*K ≤ r := by dsimp [r]; linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hr1.le) (show 0 ≤ r by linarith)]
  let E := Real.exp (C*r^2)
  have hE : 1 ≤ E := Real.one_le_exp (mul_nonneg hC.le (sq_nonneg _))
  let n : ℕ := ⌈2*E+2⌉₊
  have hnlo : 2*E+2 ≤ (n:ℝ) := Nat.le_ceil _
  have hnhi : (n:ℝ) < 2*E+2+1 := Nat.ceil_lt_add_one (by linarith)
  have hexp : Real.exp ((C+1)*r^2) = E * Real.exp (r^2) := by rw [add_mul, one_mul, Real.exp_add]
  have hfeas : ((n:ℝ)+1)*K ≤ Real.exp ((C+1)*r^2)/2 := by
    rw [hexp]
    have hj : (n:ℝ)+1 ≤ 6*E := by linarith
    have hp := mul_le_mul_of_nonneg_right hj hK.le
    have ht := mul_le_mul_of_nonneg_left h12 (le_trans zero_le_one hE)
    nlinarith
  have hlow := hh r (by linarith) n hfeas
  obtain ⟨hlogmin, hlogmax⟩ := hs r hr
  let V := ⨆ τ : Strategy, expectedExit τ r
  have hV : V ≠ ⊤ := by
    intro hh
    have hv : optTime r = 0 := by change V.toReal=0; rw [hh,ENNReal.toReal_top]
    rw [hv, Real.log_zero] at hlogmin
    nlinarith [mul_pos hc (sq_pos_of_pos (show 0 < r by linarith))]
  have hlarge : (n:ℝ)/2 ≤ optTime r := by
    have he := ENNReal.toReal_mono hV (hlow.trans (le_iSup (fun τ : Strategy => expectedExit τ r) σ))
    simpa [V, optTime, ENNReal.toReal_ofReal (show 0 ≤ (n:ℝ)/2 by positivity)] using he
  have hvpos : 0 < optTime r := by linarith
  have hupper : optTime r ≤ E := (Real.log_le_iff_le_exp hvpos).mp hlogmax
  linarith

end FelixRunner
end

section
open OMA.S_mo_448357 MeasureTheory Real
namespace FelixRunner

theorem disproof : ¬ type_of% @OMA.S_mo_448357.main := by
  apply disproof_of_survival greedy
  intro a ha
  obtain ⟨K,hK,h⟩ := step_drift ha
  obtain ⟨M,hM,hpos,hb⟩ := bounded_moment hK h
  refine ⟨M.toReal, ENNReal.toReal_pos hpos.ne' hM, ?_⟩
  intro r _ n hn
  exact exit_lower_of_moments ha (ENNReal.toReal_pos hpos.ne' hM)
    (by simpa only [ENNReal.ofReal_toReal hM] using hb) r n hn
end FelixRunner
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448357.main) := FelixRunner.disproof
