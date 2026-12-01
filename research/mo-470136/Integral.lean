import Mathlib

open MeasureTheory Set Real
namespace ComplexTriangle

noncomputable def oscillation (k u : ℝ) : ℝ :=
  Real.log (max 1 ‖(1 : ℂ) + (Real.exp (-u) : ℂ) * Complex.exp (((k * u : ℝ) : ℂ) * Complex.I)‖)

private theorem continuous_oscillation (k : ℝ) : Continuous (oscillation k) := by
  unfold oscillation
  apply Continuous.log
  · fun_prop
  · intro u
    exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _))

private theorem zero_frequency (u : ℝ) : oscillation 0 u = Real.log (1 + Real.exp (-u)) := by
  unfold oscillation
  simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one]
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity), max_eq_right (by linarith [Real.exp_pos (-u)])]

private theorem lower (k u : ℝ) : 0 ≤ oscillation k u := Real.log_nonneg (le_max_left _ _)

private theorem upper (k u : ℝ) : oscillation k u ≤ oscillation 0 u := by
  rw [zero_frequency]
  unfold oscillation
  apply Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  apply max_le (by linarith [Real.exp_pos (-u)])
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

private theorem integrable_oscillation (k : ℝ) : IntegrableOn (oscillation k) (Ioi 0) := by
  apply (integrableOn_exp_neg_Ioi 0).mono' (continuous_oscillation k).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro u
  rw [Real.norm_eq_abs, abs_of_nonneg (lower _ _)]
  refine (upper k u).trans ?_
  rw [zero_frequency]
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.exp (-u))]

private theorem phase_pi {k : ℝ} (hk : 0 < k) :
    oscillation k (π / k) = 0 := by
  have hp : 0 < π / k := div_pos Real.pi_pos hk
  have he : Real.exp (-(π / k)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  unfold oscillation
  rw [show k * (π / k) = π by field_simp, Complex.exp_pi_mul_I, mul_neg_one,
    ← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_add, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by linarith), max_eq_left (by linarith [Real.exp_pos (-(π/k))]),
    Real.log_one]

/-- At every positive frequency, the integral over positive log side ratios is strictly smaller
than its zero-frequency value. -/
theorem integral_strict {k : ℝ} (hk : 0 < k) :
    (∫ u in Ioi (0 : ℝ), oscillation k u) < ∫ u in Ioi (0 : ℝ), oscillation 0 u := by
  let f := fun u => oscillation 0 u - oscillation k u
  have hc : Continuous f := (continuous_oscillation 0).sub (continuous_oscillation k)
  have hi : IntegrableOn f (Ioi 0) := (integrable_oscillation 0).sub (integrable_oscillation k)
  have hne : f (π / k) ≠ 0 := by
    dsimp [f]
    rw [phase_pi hk, sub_zero, zero_frequency]
    exact ne_of_gt (Real.log_pos (by linarith [Real.exp_pos (-(π / k))]))
  have ho := hc.isOpen_support
  have hμ : 0 < (volume.restrict (Ioi 0)) (Function.support f) := by
    rw [Measure.restrict_apply ho.measurableSet]
    apply (ho.inter isOpen_Ioi).measure_pos (volume : Measure ℝ)
    exact ⟨π / k, hne, div_pos Real.pi_pos hk⟩
  have hp := (integral_pos_iff_support_of_nonneg (fun u => sub_nonneg.mpr (upper k u)) hi).mpr hμ
  change 0 < ∫ u in Ioi (0 : ℝ), oscillation 0 u - oscillation k u at hp
  rwa [integral_sub (integrable_oscillation 0) (integrable_oscillation k), sub_pos] at hp

end ComplexTriangle
