import OMAStatements.S_mo_448357

/-!
# Sharp survival time for online circle signing

Felix Graeber, answering Nate River’s MathOverflow question 448357. The stochastic
model is the formalization contributed by Sudharsan Rajendiran in PR #129352.
The inward greedy policy controls exponential radial moments. Conversely, for
any policy, a run of nearly perpendicular directions creates a geometric bound
on the exit time. These bounds agree in the leading logarithmic coefficient.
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

theorem step_drift_explicit {a : ℝ} (ha : 0<a) (p : ℝ × ℝ) :
    (∫⁻ t, ENNReal.ofReal (Real.exp (a*sq (step p t))) ∂unifAngle) ≤
      (2:ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.exp (a*sq p)) +
      ENNReal.ofReal (exp (a*((exp a/a)^2+1))) := by
  let b := exp a / a
  have hb : 0<b := div_pos (exp_pos a) ha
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
      _ ≤ _ := by simp [b]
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

theorem step_drift {a : ℝ} (ha : 0<a) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ p : ℝ × ℝ,
      (∫⁻ t, ENNReal.ofReal (Real.exp (a*sq (step p t))) ∂unifAngle) ≤
      (2:ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.exp (a*sq p)) + K := by
  exact ⟨_, ENNReal.ofReal_ne_top, step_drift_explicit ha⟩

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

theorem bounded_moment_explicit {a : ℝ} {K : ℝ≥0∞}
    (h : ∀ p, (∫⁻ t, potential a (step p t) ∂unifAngle) ≤
      (2:ℝ≥0∞)⁻¹ * potential a p + K) :
    ∀ k, moment a k ≤ 2*(K+1) := by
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

theorem bounded_moment {a : ℝ} {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (h : ∀ p, (∫⁻ t, potential a (step p t) ∂unifAngle) ≤
      (2:ℝ≥0∞)⁻¹ * potential a p + K) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ 0 < M ∧ ∀ k, moment a k ≤ M := by
  exact ⟨_, by finiteness, by positivity, bounded_moment_explicit h⟩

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
open MeasureTheory Set Real
open scoped ENNReal
open OMA.S_mo_448357

noncomputable section
namespace FelixRunner

/-- A single perpendicular arc lies inside the chosen coordinate interval. -/
theorem small_dot_mass {r h : ℝ} (hr : 0≤r) (_hh : 0≤h) (hh₁ : h≤1)
    (p : ℝ × ℝ) (hp : sq p ≤ r^2) :
    ENNReal.ofReal (h/π) ≤ unifAngle {t | |dot p t| ≤ r*h} := by
  let x : ℂ := ⟨p.1,p.2⟩
  have hx : ‖x‖ ≤ r := by
    apply (sq_le_sq₀ (norm_nonneg _) hr).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    simpa [sq,pow_two,x] using hp
  have dh (t : ℝ) : dot p t = ‖x‖ * cos (t-x.arg) := by
    change p.1*cos t+p.2*sin t = _
    rw [cos_sub,← show ‖x‖*cos x.arg=p.1 from Complex.norm_mul_cos_arg x,
      ← show ‖x‖*sin x.arg=p.2 from Complex.norm_mul_sin_arg x]
    ring
  let c := if 0 ≤ x.arg then x.arg+π/2 else x.arg+π/2+π
  have hb : π/2≤c ∧ c≤3*π/2 := by
    dsimp [c]
    split_ifs with h <;> constructor <;> linarith [x.arg_le_pi,x.neg_pi_lt_arg]
  have hzero : cos (c-x.arg) = 0 := by
    dsimp [c]
    split_ifs
    · rw [show x.arg+π/2-x.arg=π/2 by ring,cos_pi_div_two]
    · rw [show x.arg+π/2+π-x.arg=π/2+π by ring,cos_add_pi,cos_pi_div_two,neg_zero]
  have hsub : Ico (c-h) (c+h) ⊆ Ico 0 (2*π) := by
    apply Ico_subset_Ico <;> linarith [pi_gt_three]
  have he : Ico (c-h) (c+h) ⊆ {t | |dot p t| ≤ r*h} := by
    intro t ht
    have hh' : |t-c|≤h := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hl := abs_cos_sub_cos_le (t-x.arg) (c-x.arg)
    rw [hzero,sub_zero,show t-x.arg-(c-x.arg)=t-c by ring] at hl
    change |dot p t|≤r*h
    rw [dh,abs_mul,abs_of_nonneg (norm_nonneg _)]
    exact mul_le_mul hx (hl.trans hh') (abs_nonneg _) hr
  apply le_trans _ (measure_mono he)
  unfold unifAngle
  rw [Measure.smul_apply,Measure.restrict_apply measurableSet_Ico,inter_eq_left.mpr hsub,
    smul_eq_mul,Real.volume_Ico,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  field_simp
  linarith

end FelixRunner
end

section
open MeasureTheory Set Real Filter
open scoped ENNReal
open OMA.S_mo_448357
noncomputable section
namespace FelixRunner

private def walk (σ : Strategy) : (k : ℕ) → (Fin k → ℝ) → ℝ × ℝ
  | 0, _ => (0,0)
  | k+1, y =>
    let p := walk σ k (fun i => y i.castSucc)
    let t := y (Fin.last k)
    let s : ℝ := if σ.choice k y then 1 else -1
    (p.1+s*cos t,p.2+s*sin t)

private theorem walk_spec (σ : Strategy) (θ : ℕ → ℝ) (k : ℕ) :
    pos σ θ k = walk σ k (fun i => θ i) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pos,ih]; rfl

private theorem walk_meas (σ : Strategy) (k : ℕ) : Measurable (walk σ k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    let f (x : Fin (k+1) → ℝ) := walk σ k (fun i => x i.castSucc)
    have hf : Measurable f := ih.comp (measurable_pi_lambda _ fun i => measurable_pi_apply _)
    let s (x : Fin (k+1) → ℝ) : ℝ := if σ.choice k x then 1 else -1
    have hsel : Measurable s := Measurable.ite ((σ.meas k) (measurableSet_singleton true))
      measurable_const measurable_const
    change Measurable (fun y => ((f y).1+s y*cos (y (Fin.last k)),(f y).2+s y*sin (y (Fin.last k))))
    fun_prop

private def liveSet (σ : Strategy) (r : ℝ) : (k : ℕ) → Set (Fin k → ℝ)
  | 0 => Set.ofPred (fun _ => 0 < r^2)
  | k+1 => { x | (fun i => x i.castSucc) ∈ liveSet σ r k ∧ sq (walk σ (k+1) x) < r^2 }

private theorem live_meas (σ : Strategy) (r : ℝ) (k : ℕ) : MeasurableSet (liveSet σ r k) := by
  induction k with
  | zero => by_cases he : 0 < r^2 <;> simp [liveSet,he]
  | succ k ih =>
    exact ((measurable_pi_lambda _ fun i => measurable_pi_apply _) ih).inter
      (measurableSet_lt ((show Measurable sq by unfold sq; fun_prop).comp (walk_meas σ _)) measurable_const)

private theorem live_spec (σ : Strategy) (r : ℝ) (k : ℕ) (θ : ℕ → ℝ) :
    (fun i : Fin k => θ i) ∈ liveSet σ r k ↔ ∀ j≤k, sq (pos σ θ j)<r^2 := by
  induction k with
  | zero => simp [liveSet,pos,sq]
  | succ k ih =>
    change ((fun i : Fin k => θ i) ∈ liveSet σ r k ∧ _) ↔ _
    rw [ih, ← walk_spec]
    exact ⟨fun ⟨hp,hc⟩ j hj => (Nat.eq_or_lt_of_le hj).elim (fun hh => hh ▸ hc)
      (fun hh => hp j (Nat.le_of_lt_succ hh)),
      fun h => ⟨fun j hj => h j (Nat.le_succ_of_le hj),h _ le_rfl⟩⟩

private theorem live_eq (σ : Strategy) (r : ℝ) (k : ℕ) :
    liveSet σ r k = {x | Survives σ r k x} := by
  ext x
  let θ (j : ℕ) := if h : j<k then x ⟨j,h⟩ else 0
  have e : (fun i : Fin k => θ i) = x := by funext i; simp [θ,i.isLt]
  rw [← e]
  exact live_spec σ r k θ |>.trans (by simp [Survives,θ,sq])

private def good (p : ℝ × ℝ) (r h t : ℝ) : Prop := r^2 ≤ sq p ∨ |dot p t| ≤ r*h

private def runSet (σ : Strategy) (r h : ℝ) (k : ℕ) : (j : ℕ) → Set (Fin (k+j) → ℝ)
  | 0 => liveSet σ r k
  | j+1 => {x | (fun i => x i.castSucc) ∈ runSet σ r h k j ∧
      good (walk σ (k+j) (fun i => x i.castSucc)) r h (x (Fin.last (k+j)))}

private theorem run_meas (σ : Strategy) (r h : ℝ) (k j : ℕ) : MeasurableSet (runSet σ r h k j) := by
  induction j with
  | zero => exact live_meas σ r k
  | succ j ih =>
    let f (x : Fin (k+j+1) → ℝ) := walk σ (k+j) (fun i => x i.castSucc)
    have hf : Measurable f := (walk_meas σ _).comp (measurable_pi_lambda _ fun i => measurable_pi_apply _)
    exact ((measurable_pi_lambda _ fun i => measurable_pi_apply _) ih).inter
      ((measurableSet_le measurable_const ((show Measurable sq by unfold sq; fun_prop).comp hf)).union
        (measurableSet_le ((dot_cont.measurable.comp (hf.prodMk (measurable_pi_apply _))).abs) measurable_const))

private theorem fiber_mass {k : ℕ} {S : Set (Fin (k+1) → ℝ)} (hs : MeasurableSet S) :
    μ (k+1) S = ∫⁻ y, unifAngle {t | Fin.snoc y t ∈ S} ∂μ k := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) (Fin.last k)
  have hm := (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => unifAngle) (Fin.last k)).symm
  rw [← hm.measure_preimage hs.nullMeasurableSet, Measure.prod_apply_symm (e.symm.measurable hs)]
  apply lintegral_congr
  intro y
  congr 1
  ext t
  change Fin.insertNthEquiv _ (Fin.last k) (t,y) ∈ S ↔ _
  rw [Fin.insertNthEquiv_last]
  rfl

private theorem run_mass (σ : Strategy) {r h : ℝ} (hr : 0 ≤ r) (hh : 0≤h) (hh₁ : h≤1)
    (k j : ℕ) : (ENNReal.ofReal (h/π))^j * μ k (liveSet σ r k) ≤ μ (k+j) (runSet σ r h k j) := by
  induction j with
  | zero => simp [runSet]
  | succ j ih =>
    let p := ENNReal.ofReal (h/π)
    let S := runSet σ r h k j
    have hm := run_meas σ r h k j
    change _ ≤ μ (k+j+1) _
    rw [pow_succ']
    apply le_trans _ (fiber_mass (k:=k+j) (S:=runSet σ r h k (j+1)) (run_meas σ r h k (j+1))).symm.le
    calc
      _ ≤ p * μ (k+j) S := by rw [mul_assoc]; gcongr
      _ = ∫⁻ y, S.indicator (fun _ => p) y ∂μ (k+j) := (lintegral_indicator_const hm p).symm
      _ ≤ _ := by
        apply lintegral_mono
        intro y
        by_cases hy : y∈S
        · rw [indicator_of_mem hy]
          have hf : {t | Fin.snoc y t ∈ runSet σ r h k (j+1)} = {t | good (walk σ _ y) r h t} := by
            ext t
            change (((fun i : Fin (k+j) => (Fin.snoc y t : Fin (k+j+1) → ℝ) i.castSucc) ∈ S ∧ good (walk σ (k+j) _) r h _) ↔ _)
            simp only [Fin.snoc_castSucc,hy,true_and]
            change good (walk σ (k+j) y) r h ((Fin.snoc y t : Fin (k+j+1) → ℝ) (Fin.last (k+j))) ↔ good (walk σ (k+j) y) r h t
            rw [show (Fin.snoc y t : Fin (k+j+1) → ℝ) (Fin.last (k+j)) = t from @Fin.snoc_last (k+j) (fun _ => ℝ) t y]
          change p ≤ unifAngle {t | Fin.snoc y t ∈ runSet σ r h k (j+1)}
          rw [hf]
          by_cases hs : r^2 ≤ sq (walk σ _ y)
          · simp [good,hs,p]
            exact (div_le_one pi_pos).mpr (hh₁.trans (by linarith [pi_gt_three]))
          · apply (small_dot_mass hr hh hh₁ _ (le_of_not_ge hs)).trans
            exact measure_mono (fun t ht => Or.inr ht)
        · simp [indicator_of_notMem hy]

private def initial {k : ℕ} (S : Set (Fin k → ℝ)) : (j : ℕ) → Set (Fin (k+j) → ℝ)
  | 0 => S
  | j+1 => (fun x i => x i.castSucc) ⁻¹' initial S j

private theorem initial_meas {k : ℕ} {S : Set (Fin k → ℝ)} (hS : MeasurableSet S) (j : ℕ) :
    MeasurableSet (initial S j) := by
  induction j with
  | zero => exact hS
  | succ j ih => exact (measurable_pi_lambda _ fun _ => measurable_pi_apply _) ih

private theorem initial_mass {k : ℕ} {S : Set (Fin k → ℝ)} (hS : MeasurableSet S) (j : ℕ) :
    (μ (k+j)).real (initial S j) = (μ k).real S := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (μ (k+j+1)).real (pref (Nat.le_succ _) ⁻¹' initial S j) = _
    rw [measureReal_def, (preserve_pref _).measure_preimage (initial_meas hS j).nullMeasurableSet]
    exact ih

private theorem live_initial (σ : Strategy) (r : ℝ) (k j : ℕ) :
    liveSet σ r (k+j) ⊆ initial (liveSet σ r k) j := by
  induction j with
  | zero => exact fun _ h => h
  | succ j ih => exact fun _ h => ih h.1

private theorem run_initial (σ : Strategy) (r h : ℝ) (k j : ℕ) :
    runSet σ r h k j ⊆ initial (liveSet σ r k) j := by
  induction j with
  | zero => exact fun _ h => h
  | succ j ih => exact fun _ h => ih h.1

private theorem live_in (σ : Strategy) (r : ℝ) (k : ℕ) {x : Fin k → ℝ}
    (hx : x ∈ liveSet σ r k) : sq (walk σ k x) < r^2 := by
  cases k with
  | zero => simpa [walk,sq,liveSet] using hx
  | succ k => exact hx.2

private theorem walk_gain (σ : Strategy) (k : ℕ) (y : Fin (k+1) → ℝ) :
    sq (walk σ k (fun i => y i.castSucc))+1-2*|dot (walk σ k (fun i => y i.castSucc)) (y (Fin.last k))|
      ≤ sq (walk σ (k+1) y) := by
  let p := walk σ k (fun i => y i.castSucc)
  let t := y (Fin.last k)
  change sq p+1-2*|dot p t| ≤ _
  rw [walk]
  change _ ≤ sq (p.1+(if σ.choice k y then 1 else -1)*cos t,
    p.2+(if σ.choice k y then 1 else -1)*sin t)
  have h₁ := neg_abs_le (dot p t)
  have h₂ := le_abs_self (dot p t)
  unfold dot at h₁ h₂ ⊢
  split_ifs <;> simp only [sq,one_mul,neg_one_mul] <;> nlinarith [sin_sq_add_cos_sq t]

private theorem run_growth (σ : Strategy) (r h : ℝ) (k j : ℕ) {x : Fin (k+j) → ℝ}
    (hx : x∈runSet σ r h k j) (hl : x∈liveSet σ r (k+j)) :
    (j:ℝ)*(1-2*r*h) ≤ sq (walk σ (k+j) x) := by
  induction j with
  | zero => simp [sq]; positivity
  | succ j ih =>
    let y : Fin (k+j) → ℝ := fun i => x i.castSucc
    have hpre : y∈liveSet σ r (k+j) := hl.1
    have hprev := ih hx.1 hpre
    have hp := live_in σ r (k+j) hpre
    have hg := hx.2.resolve_left hp.not_ge
    have hu := walk_gain σ (k+j) x
    change |dot (walk σ (k+j) y) (x (Fin.last (k+j)))|≤r*h at hg
    change sq (walk σ (k+j) y)+1-2*|dot (walk σ (k+j) y) (x (Fin.last (k+j)))| ≤ _ at hu
    change (j:ℝ)*(1-2*r*h) ≤ sq (walk σ (k+j) y) at hprev
    change ((j+1:ℕ):ℝ)*(1-2*r*h) ≤ sq (walk σ (k+j+1) x)
    rw [Nat.cast_add_one]
    linarith

private def survival (σ : Strategy) (r : ℝ) (k : ℕ) := (μ k).real (liveSet σ r k)

private theorem survival_mono (σ : Strategy) (r : ℝ) (k j : ℕ) :
    survival σ r (k+j) ≤ survival σ r k :=
  (measureReal_mono (live_initial σ r k j)).trans_eq (initial_mass (live_meas σ r k) j)

private theorem survival_block (σ : Strategy) {r h : ℝ} (hr : 0≤r) (hh : 0≤h) (hh₁ : h≤1)
    (k m : ℕ) (hm : r^2≤(m:ℝ)*(1-2*r*h)) :
    survival σ r (k+m) ≤ (1-(h/π)^m)*survival σ r k := by
  have hd : Disjoint (liveSet σ r (k+m)) (runSet σ r h k m) := by
    apply Set.disjoint_left.mpr
    intro x hl hg
    exact (live_in σ r (k+m) hl).not_ge (hm.trans (run_growth σ r h k m hg hl))
  have hun := measureReal_mono (μ:=μ (k+m))
    (union_subset (live_initial σ r k m) (run_initial σ r h k m))
  rw [measureReal_union hd (run_meas σ r h k m),initial_mass (live_meas σ r k) m] at hun
  have hg := ENNReal.toReal_mono (measure_ne_top _ _) (run_mass σ hr hh hh₁ k m)
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity)] at hg
  change (h/π)^m * survival σ r k ≤ (μ (k+m)).real (runSet σ r h k m) at hg
  change survival σ r (k+m)+(μ (k+m)).real (runSet σ r h k m) ≤ survival σ r k at hun
  linarith

private theorem exit_upper (σ : Strategy) {r h : ℝ} (hr : 0≤r) (hh : 0<h) (hh₁ : h≤1)
    (m : ℕ) (hm0 : 0 < m) (hm : r^2≤(m:ℝ)*(1-2*r*h)) :
    expectedExit σ r ≤ ENNReal.ofReal ((m:ℝ)/(h/π)^m) := by
  let P := (h/π)^m
  have hP : 0<P := pow_pos (div_pos hh pi_pos) _
  have hP₁ : P≤1 := pow_le_one₀ (by positivity) ((div_le_one pi_pos).mpr (hh₁.trans (by linarith [pi_gt_three])))
  let d := 1-P
  have hd : 0≤d := sub_nonneg.mpr hP₁
  have block (j : ℕ) : survival σ r (j*m) ≤ d^j := by
    induction j with
    | zero => rw [Nat.zero_mul,pow_zero]; exact measureReal_le_one
    | succ j ih =>
      rw [Nat.succ_mul,pow_succ']
      exact (survival_block σ hr hh.le hh₁ _ m hm).trans (mul_le_mul_of_nonneg_left ih hd)
  let : NeZero m := ⟨hm0.ne'⟩
  let f (i : ℕ) := μ i {x | Survives σ r i x}
  have obs (i : ℕ) : f i = ENNReal.ofReal (survival σ r i) := by
    dsimp [f,survival]
    rw [←live_eq,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  change ∑' i, f i ≤ _
  rw [← (Nat.divModEquiv m).symm.tsum_eq f, ENNReal.tsum_prod']
  have val : 1-ENNReal.ofReal d = ENNReal.ofReal P := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hd]
    congr 1
    dsimp [d]
    ring
  calc
    _ ≤ ∑' j : ℕ, ∑' _i : Fin m, ENNReal.ofReal d ^ j := by
      apply ENNReal.tsum_le_tsum
      intro j
      apply ENNReal.tsum_le_tsum
      intro i
      change f (j*m+i.val) ≤ _
      rw [obs, ← ENNReal.ofReal_pow hd]
      exact ENNReal.ofReal_le_ofReal ((survival_mono σ r (j*m) i.val).trans (block j))
    _ = (m:ℝ≥0∞) * (1-ENNReal.ofReal d)⁻¹ := by
      simp [tsum_fintype, nsmul_eq_mul, ENNReal.tsum_mul_left]
    _ = _ := by
      rw [val, ENNReal.ofReal_div_of_pos hP, ENNReal.ofReal_natCast, div_eq_mul_inv]

theorem opt_finite {r h : ℝ} (hr : 0≤r) (hh : 0<h) (hh₁ : h≤1)
    (m : ℕ) (hm0 : 0 < m) (hm : r^2≤(m:ℝ)*(1-2*r*h)) :
    (⨆ σ : Strategy, expectedExit σ r) ≠ ⊤ :=
  (lt_of_le_of_lt (iSup_le (fun σ => exit_upper σ hr hh hh₁ m hm0 hm)) ENNReal.ofReal_lt_top).ne

theorem opt_upper {r h : ℝ} (hr : 0≤r) (hh : 0<h) (hh₁ : h≤1)
    (m : ℕ) (hm0 : 0 < m) (hm : r^2≤(m:ℝ)*(1-2*r*h)) :
    optTime r ≤ (m:ℝ)/(h/π)^m := by
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (iSup_le (fun σ => exit_upper σ hr hh hh₁ m hm0 hm))
  simpa [optTime,ENNReal.toReal_ofReal (show 0≤(m:ℝ)/(h/π)^m by positivity)] using hle

end FelixRunner
end

section
open OMA.S_mo_448357 MeasureTheory Real Filter Set
open scoped ENNReal
noncomputable section
namespace FelixRunner

theorem exit_at_least_one (r : ℝ) (hr : 0<r) : 1 ≤ expectedExit greedy r := by
  have hs : {x | Survives greedy r 0 x} = Set.univ := by
    ext x
    simp [Survives, pos, sq_pos_of_pos hr]
  calc
    (1:ℝ≥0∞) = μ 0 {x | Survives greedy r 0 x} := by rw [hs,measure_univ]
    _ ≤ _ := ENNReal.le_tsum 0

theorem exit_lower_explicit {a r : ℝ} (ha : 0<a) (hr : 0<r) :
    ENNReal.ofReal (exp (a*r^2 - a*((exp a/a)^2+1) - log 64)) ≤ expectedExit greedy r := by
  let K := exp (a*((exp a/a)^2+1))
  let T := exp (a*r^2) / (64*K)
  have hK : 0<K := exp_pos _
  have hK1 : 1≤K := one_le_exp (by positivity)
  have eqT : exp (a*r^2 - a*((exp a/a)^2+1) - log 64) = T := by
    dsimp [K,T]
    rw [exp_sub, exp_sub, exp_log (by norm_num)]
    ring
  rw [eqT]
  by_cases hT : T ≤ 1
  · exact (ENNReal.ofReal_le_ofReal hT).trans (by simpa using exit_at_least_one r hr)
  let n := ⌈2*T⌉₊
  have hn : 2*T ≤ (n:ℝ) := Nat.le_ceil _
  have hTpos := lt_of_le_of_lt (by norm_num : (0:ℝ) ≤ 1) (lt_of_not_ge hT)
  have hceil : (n:ℝ) < 2*T+1 := Nat.ceil_lt_add_one (by positivity)
  have hnT : (n:ℝ)+1 ≤ 4*T := by linarith
  have eqE : T*(64*K) = exp (a*r^2) := div_mul_cancel₀ _ (by positivity)
  have hthreshold : ((n:ℝ)+1)*(4*K) ≤ exp (a*r^2)/2 := by
    calc
      _ ≤ (4*T)*(4*K) := by gcongr
      _ ≤ _ := by rw [← eqE]; nlinarith [mul_nonneg hTpos.le hK.le]
  have hm : ∀ k, moment a k ≤ ENNReal.ofReal (4*K) := by
    intro k
    have he := bounded_moment_explicit (K:=ENNReal.ofReal K) (a:=a) (step_drift_explicit ha) k
    apply he.trans
    have ha' : ENNReal.ofReal (2*(K+1)) = 2*(ENNReal.ofReal K+1) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add hK.le (by norm_num)]
      norm_num
    rw [← ha']
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact (ENNReal.ofReal_le_ofReal (show T ≤ (n:ℝ)/2 by linarith)).trans
    (exit_lower_of_moments ha (by positivity) hm r n hthreshold)

theorem lower_greedy (r : ℝ) (hr : 1 < r) :
    ENNReal.ofReal (exp (log r*r^2 - log r*((r/log r)^2+1) - log 64)) ≤ expectedExit greedy r := by
  simpa only [exp_log (by linarith : 0<r)] using
    (exit_lower_explicit (a:=log r) (r:=r) (log_pos hr) (by linarith))

theorem lower_optTime (hfin : ∀ᶠ r : ℝ in atTop, (⨆ σ : Strategy, expectedExit σ r) ≠ ⊤) :
    ∀ᶠ r : ℝ in atTop, exp (log r*r^2 - log r*((r/log r)^2+1) - log 64) ≤ optTime r := by
  filter_upwards [hfin, eventually_gt_atTop (1:ℝ)] with r hr h
  have he := ENNReal.toReal_mono hr ((lower_greedy r h).trans (le_iSup (fun σ => expectedExit σ r) greedy))
  simpa only [optTime, ENNReal.toReal_ofReal (exp_pos _).le] using he
end FelixRunner
end

section
open Filter
open scoped Topology
namespace FelixRunner

theorem sharp_rate_lower (V : ℝ → ℝ)
    (hV : ∀ᶠ r : ℝ in atTop,
      Real.exp (Real.log r*r^2 - Real.log r*((r/Real.log r)^2+1) - Real.log 64) ≤ V r) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop, 1-ε ≤ Real.log (V r)/(r^2*Real.log r) := by
  have hlog := Real.tendsto_log_atTop
  have hr : Tendsto (fun r : ℝ => r^2) atTop atTop := tendsto_pow_atTop (by decide)
  have h₁ : Tendsto (fun r : ℝ => ((Real.log r)^2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hlog)
  have h₂ : Tendsto (fun r : ℝ => (r^2)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hr
  have h₃ : Tendsto (fun r : ℝ => Real.log 64 / (r^2 * Real.log r)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hr.atTop_mul_atTop₀ hlog)
  have hlim : Tendsto (fun r : ℝ => ((Real.log r)^2)⁻¹ + (r^2)⁻¹ + Real.log 64/(r^2*Real.log r)) atTop (𝓝 0) := by
    simpa using (h₁.add h₂).add h₃
  intro ε hε
  filter_upwards [hV,hlim.eventually_lt_const hε, eventually_gt_atTop (1:ℝ)] with r hv herr hr1
  have hl : 0 < Real.log r := Real.log_pos hr1
  have hr0 : 0 < r := lt_trans zero_lt_one hr1
  have hvlog := (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hv)).mpr hv
  have hfrac := div_le_div_of_nonneg_right hvlog (mul_pos (sq_pos_of_pos hr0) hl).le
  apply le_trans _ hfrac
  have heq : (Real.log r*r^2 - Real.log r*((r/Real.log r)^2+1) - Real.log 64)/(r^2*Real.log r) =
      1-(((Real.log r)^2)⁻¹ + (r^2)⁻¹ + Real.log 64/(r^2*Real.log r)) := by
    field_simp [ne_of_gt hl, ne_of_gt hr0]
    ring
  rw [heq]
  linarith

end FelixRunner
end

section
open Filter Real OMA.S_mo_448357
open scoped Topology
noncomputable section
namespace FelixRunner

private theorem ceil_ratio (β : ℝ) (hβ : 0<β) :
    Tendsto (fun r : ℝ => (⌈β*r^2⌉₊:ℝ)/r^2) atTop (𝓝 β) := by
  have hr : Tendsto (fun r : ℝ => r^2) atTop atTop := tendsto_pow_atTop (by decide)
  have hz : Tendsto (fun r : ℝ => 1/r^2) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ : ℝ => β) (h:=fun r : ℝ => β+1/r^2)
    tendsto_const_nhds (by simpa using tendsto_const_nhds.add hz)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with r h
    exact (le_div_iff₀ (sq_pos_of_pos h)).mpr (Nat.le_ceil _)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with r h
    rw [div_le_iff₀ (sq_pos_of_pos h), add_mul, div_mul_cancel₀ _ (sq_pos_of_pos h).ne']
    exact (Nat.ceil_lt_add_one (by positivity)).le

private theorem upper_comparison_limit (β D : ℝ) (hβ : 0<β) :
    Tendsto (fun r : ℝ => (1+ (⌈β*r^2⌉₊:ℝ)*(log D+log r))/(r^2*log r)) atTop (𝓝 β) := by
  have h₁ : Tendsto (fun r : ℝ => 1/(r^2*log r)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2≠0)).atTop_mul_atTop₀ tendsto_log_atTop)
  have h₂ : Tendsto (fun r : ℝ => log D/log r) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_log_atTop
  have he := h₁.add ((ceil_ratio β hβ).mul (h₂.add (tendsto_const_nhds (x:=1))))
  apply (show Tendsto (fun r : ℝ => 1/(r^2*log r) + ((⌈β*r^2⌉₊:ℝ)/r^2)*(log D/log r+1)) atTop (𝓝 β) by simpa using he).congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
  have hr₀ : r ≠ 0 := by linarith
  have hl := (log_pos hr).ne'
  field_simp

private theorem upper_log_ceil (β : ℝ) (hβ : 0<β) :
    Tendsto (fun r : ℝ => log (⌈β*r^2⌉₊:ℝ)/(r^2*log r)) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun r : ℝ => 1/log r) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_log_atTop
  have h₂ := (ceil_ratio β hβ).mul h₁
  apply squeeze_zero' _ _ (by simpa using h₂)
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
    have : 0 < β*r^2 := by positivity
    have hm : 0 < ⌈β*r^2⌉₊ := Nat.ceil_pos.mpr this
    exact div_nonneg (log_nonneg (by exact_mod_cast hm)) (mul_nonneg (sq_nonneg _) (log_pos hr).le)
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
    have hp : 0 < β*r^2 := by positivity
    have hm : 0 < (⌈β*r^2⌉₊:ℝ) := by exact_mod_cast Nat.ceil_pos.mpr hp
    rw [← one_div (log r)]
    rw [div_mul_div_comm,mul_one]
    exact div_le_div_of_nonneg_right (by linarith [log_le_sub_one_of_pos hm]) (mul_nonneg (sq_nonneg _) (log_pos hr).le)

theorem upper_rate_quant (V : ℝ → ℝ)
    (hV : ∀ {r h : ℝ}, 0 ≤ r → 0 < h → h ≤ 1 → ∀ m : ℕ, 0 < m →
      r^2 ≤ (m:ℝ)*(1-2*r*h) → V r ≤ (m:ℝ)/(h/π)^m)
    (hpos : ∀ᶠ r : ℝ in atTop, 0 < V r) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ r : ℝ in atTop, log (V r)/(r^2*log r) ≤ 1+ε := by
  intro ε hε
  let β := 1+ε/2
  have hb : 1<β := by dsimp [β]; linarith
  have hb0 : 0<β := by linarith
  let d := (1-1/β)/2
  have hd : 0<d := by dsimp [d]; have := (div_lt_one hb0).mpr hb; linarith
  have hd1 : d≤1 := by dsimp [d]; have := one_div_pos.mpr hb0; linarith
  let D := π/d
  have hD : 0<D := div_pos pi_pos hd
  have hc := upper_comparison_limit β D hb0
  have hv := (upper_log_ceil β hb0).add hc
  have ht : ∀ᶠ r : ℝ in atTop,
      log (⌈β*r^2⌉₊:ℝ)/(r^2*log r) + (1+(⌈β*r^2⌉₊:ℝ)*(log D+log r))/(r^2*log r) < 1+ε :=
    hv.eventually_lt_const (by dsimp [β]; linarith)
  filter_upwards [ht,hpos,eventually_gt_atTop (1:ℝ)] with r hlim hpositive hr
  have hr0 : 0<r := by linarith
  let m := ⌈β*r^2⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hz : 1-2*r*(d/r) = 1/β := by dsimp [d]; field_simp; ring
  have hlen : r^2 ≤ (m:ℝ)*(1-2*r*(d/r)) := by
    rw [hz, ← div_eq_mul_one_div, le_div_iff₀ hb0, mul_comm]
    exact Nat.le_ceil _
  have hh₁ : d/r ≤ 1 := (div_le_one hr0).mpr (by linarith)
  have hup := hV hr0.le (div_pos hd hr0) hh₁ m hm hlen
  have heq : (d/r/π) = (D*r)⁻¹ := by dsimp [D]; field_simp
  rw [heq,inv_pow,div_inv_eq_mul] at hup
  have hl := log_le_log hpositive hup
  rw [log_mul (by exact_mod_cast hm.ne') (pow_pos (mul_pos hD hr0) m).ne',log_pow,log_mul hD.ne' hr0.ne'] at hl
  have hden := mul_pos (sq_pos_of_pos hr0) (log_pos hr)
  apply le_trans (div_le_div_of_nonneg_right hl hden.le)
  apply le_trans _ hlim.le
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hden.le
  dsimp [m]
  linarith

theorem upper_finite_eventually
    (H : ∀ {r h : ℝ}, 0 ≤ r → 0 < h → h ≤ 1 → ∀ m : ℕ, 0 < m →
      r^2 ≤ (m:ℝ)*(1-2*r*h) → (⨆ σ : Strategy, expectedExit σ r) ≠ ⊤) :
    ∀ᶠ r : ℝ in atTop, (⨆ σ : Strategy, expectedExit σ r) ≠ ⊤ := by
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
  have hr0 : 0 < r := by linarith
  let m := ⌈2*r^2⌉₊
  apply H hr0.le (show 0 < 1/(4*r) by positivity) ((div_le_one (by positivity)).mpr (by linarith)) m (Nat.ceil_pos.mpr (by positivity))
  have he : 1-2*r*(1/(4*r)) = 1/2 := by field_simp; ring
  rw [he]
  have hm : 2*r^2 ≤ (m:ℝ) := Nat.le_ceil _
  linarith

end FelixRunner
end

section
open Filter OMA.S_mo_448357 Real
open scoped Topology
noncomputable section
namespace FelixRunner

private theorem limit_of_sides (f : ℝ → ℝ)
    (h₁ : ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop, 1-ε ≤ f r)
    (h₂ : ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop, f r ≤ 1+ε) :
    Tendsto f atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h₁ (ε/2) (by positivity),h₂ (ε/2) (by positivity)] with r hr₁ hr₂
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem sharp_limit
    (H : ∀ {r h : ℝ}, 0 ≤ r → 0 < h → h ≤ 1 → ∀ m : ℕ, 0 < m →
      r^2 ≤ (m:ℝ)*(1-2*r*h) → (⨆ σ : Strategy, expectedExit σ r) ≠ ⊤)
    (hu : ∀ {r h : ℝ}, 0 ≤ r → 0 < h → h ≤ 1 → ∀ m : ℕ, 0 < m →
      r^2 ≤ (m:ℝ)*(1-2*r*h) → optTime r ≤ (m:ℝ)/(h/π)^m) :
    Tendsto (fun r : ℝ => log (optTime r)/(r^2*log r)) atTop (𝓝 1) ∧
    ∃ σ : Strategy, Tendsto (fun r : ℝ => log (expectedExit σ r).toReal/(r^2*log r)) atTop (𝓝 1) := by
  have hf := upper_finite_eventually H
  have hop := lower_optTime hf
  have hu' := upper_rate_quant optTime hu (by filter_upwards [hop] with r hr; exact (exp_pos _).trans_le hr)
  refine ⟨limit_of_sides _ (sharp_rate_lower _ hop) hu',greedy,?_⟩
  apply limit_of_sides
  · apply sharp_rate_lower
    filter_upwards [hf,eventually_gt_atTop (1:ℝ)] with r hr h
    have hg := (lt_of_le_of_lt (le_iSup (fun σ => expectedExit σ r) greedy) (lt_top_iff_ne_top.mpr hr)).ne
    simpa only [ENNReal.toReal_ofReal (exp_pos _).le] using ENNReal.toReal_mono hg (lower_greedy r h)
  · intro ε hε
    filter_upwards [hu' ε hε,hf,eventually_gt_atTop (1:ℝ)] with r hup hr h
    have hs := ENNReal.toReal_mono hr (le_iSup (fun σ => expectedExit σ r) greedy)
    have hf' := (lt_of_le_of_lt (le_iSup (fun σ => expectedExit σ r) greedy) (lt_top_iff_ne_top.mpr hr)).ne
    have hpos : 0 < (expectedExit greedy r).toReal := ENNReal.toReal_pos
      ((zero_lt_one.trans_le (exit_at_least_one r (by linarith))).ne') hf'
    exact (div_le_div_of_nonneg_right (log_le_log hpos hs) (mul_pos (by positivity) (log_pos h)).le).trans hup
end FelixRunner
end

theorem OMA.solution : type_of% @OMA.S_mo_448357.main :=
  FelixRunner.sharp_limit (fun hr hh hh₁ m => FelixRunner.opt_finite hr hh hh₁ m)
    (fun hr hh hh₁ m => FelixRunner.opt_upper hr hh hh₁ m)
