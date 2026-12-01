import OMAStatements.S_mo_488945

/-! Translated smooth compactly supported test functions contradict the proposed pointwise Littlewood–Paley inequality at every fixed scale. -/

section
open MeasureTheory FourierTransform Real Set Filter
open scoped SchwartzMap Topology ComplexConjugate ContDiff
open OMA.S_mo_488945
noncomputable section
namespace FelixBracket

lemma weight_con (d : ℕ) (a : ℝ) : Continuous (bracket (d:=d) a) := by
  unfold bracket
  apply Continuous.rpow_const
  · fun_prop
  · intro z; left
    exact (Real.sqrt_pos.mpr (by positivity)).ne'

lemma weight_large {d : ℕ} (a : ℝ) (ha : 0 < a) (c : V d) (H : ℝ) :
    ∃ x : V d, ∀ y ∈ Metric.ball c 2, H+1 ≤ bracket a (x-y) := by
  have he := (tendsto_rpow_atTop ha).eventually_ge_atTop (H+1)
  obtain ⟨t,ht⟩ := eventually_atTop.1 he
  obtain ⟨x,hx⟩ := exists_norm_eq (V d) (show 0 ≤ max 0 t + ‖c‖ + 2 by positivity)
  refine ⟨x,fun y hy => ht _ ?_⟩
  have hy' : ‖y-c‖ < 2 := by simpa [dist_eq_norm] using hy
  have h2 : ‖x‖ ≤ ‖x-y‖+‖y‖ := by simpa using norm_add_le (x-y) y
  have h3 : ‖y‖ ≤ ‖y-c‖+‖c‖ := by simpa using norm_add_le (y-c) c
  apply le_trans (b:=‖x-y‖)
  · linarith [le_max_right 0 t]
  · apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
    linarith

lemma fail {d : ℕ} (m : 𝓢(V d,ℂ)) (hm : m ≠ 0) {a : ℝ} (ha : 0 < a) (H : ℝ) (hH : 0 ≤ H) :
    ∃ f : 𝓢(V d,ℂ), HasCompactSupport (f : V d → ℂ) ∧ ∃ x : V d,
    H*‖block m f x‖ < ‖block m (fun z => (bracket a z : ℂ)*f z) x‖ := by
  let k : 𝓢(V d,ℂ) := 𝓕⁻ m
  obtain ⟨c,hc⟩ : ∃ c, k c ≠ 0 := by
    by_contra! hh
    have hk : k = 0 := by ext y; simpa using hh y
    apply hm
    simpa [k] using congrArg (fun v : 𝓢(V d,ℂ) => 𝓕 v) hk
  let χ : ContDiffBump c := ⟨1,2,by norm_num,by norm_num⟩
  let g := fun y => ‖k y‖^2 * χ y
  have hgc : Continuous g := (k.continuous.norm.pow 2).mul χ.continuous
  have hgs : HasCompactSupport g := χ.hasCompactSupport.mul_left
  have hgp (y) : 0≤g y := mul_nonneg (sq_nonneg _) χ.nonneg
  have hp : 0 < ∫ y, g y := hgc.integral_pos_of_hasCompactSupport_nonneg_nonzero hgs hgp (x:=c) (by
    simp only [g,χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le),mul_one]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hc))
  obtain ⟨x,hx⟩ := weight_large a ha c H
  let v := fun y => conj (k y) * (χ y : ℂ)
  have hvc : ContDiff ℝ ∞ v := by
    apply ContDiff.mul
    · exact Complex.conjCLE.contDiff.comp (k.smooth _)
    · exact Complex.ofRealCLM.contDiff.comp χ.contDiff
  have hvs : HasCompactSupport v :=
    (χ.hasCompactSupport.comp_left (g:=Complex.ofReal) (by simp)).mul_left
  let f := fun z => v (x-z)
  have hfs : HasCompactSupport f := hvs.comp_homeomorph (Homeomorph.subLeft x)
  have hfc : ContDiff ℝ ∞ f := hvc.comp (by fun_prop)
  refine ⟨hfs.toSchwartzMap hfc,hfs,x,?_⟩
  have hfg (y) : k y * f (x-y) = (g y:ℂ) := by
    simp only [f, sub_sub_cancel, v, g, ←mul_assoc,Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  let w := fun y => bracket a (x-y)
  have hw : Continuous w := (weight_con d a).comp (by fun_prop)
  have hwg : Integrable (fun y => w y*g y) := (hw.mul hgc).integrable_of_hasCompactSupport hgs.mul_left
  have hlower (y) : (H+1)*g y ≤ w y*g y := by
    by_cases h : y ∈ Metric.ball c 2
    · exact mul_le_mul_of_nonneg_right (hx y h) (hgp _)
    · have : χ y = 0 := χ.zero_of_le_dist (by simpa [Metric.mem_ball] using h)
      simp [g,this]
  have hh := integral_mono ((hgc.integrable_of_hasCompactSupport hgs).const_mul (H+1)) hwg hlower
  rw [integral_const_mul] at hh
  have hb1 : block m (hfs.toSchwartzMap hfc) x = ((∫ y, g y):ℝ) := by
    change (∫ y, k y*f (x-y)) = _
    simp_rw [hfg]; exact integral_complex_ofReal
  have hb2 : block m (fun z => (bracket a z:ℂ)*hfs.toSchwartzMap hfc z) x = ((∫ y, w y*g y):ℝ) := by
    change (∫ y, k y*((w y:ℂ)*f (x-y))) = _
    simp_rw [mul_left_comm (k _),hfg,←Complex.ofReal_mul]; exact integral_complex_ofReal
  rw [hb1,hb2,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hp,abs_of_nonneg (le_trans (mul_nonneg (by linarith) hp.le) hh)]
  linarith

lemma complete : type_of% @OMA.S_mo_488945.main := by
  intro d j a ha m hm C hC
  exact fail m hm ha _ (by positivity)

end FelixBracket
end

theorem OMA.solution : type_of% @OMA.S_mo_488945.main := FelixBracket.complete
