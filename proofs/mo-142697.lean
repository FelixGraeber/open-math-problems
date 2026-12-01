import OMAStatements.S_mo_142697

/-! Positivity of the full cutoff integral in MO-142697, for all admissible
parameters. The statement is by matthewalbert-tech (PR #132267). The proof
computes the angular integral first. Its primitive is strictly positive
and bounded, as seen from two elementary sine-integral barriers; integration
by parts against the decreasing radial weight then gives a positive limit.
Source: https://mathoverflow.net/questions/142697
-/

open MeasureTheory Real Set intervalIntegral
namespace FelixKernel

private noncomputable def si (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, Real.sinc t

private theorem si_deriv (x : ℝ) : HasDerivAt si (sinc x) x :=
  integral_hasDerivAt_right (continuous_sinc.intervalIntegrable _ _)
    continuous_sinc.stronglyMeasurable.stronglyMeasurableAtFilter continuous_sinc.continuousAt

theorem sinc_minus_cos_pos {x : ℝ} (hx : 0 < x) (hxpi : x ≤ π) :
    0 < sinc x - cos x := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => sin t - t*cos t) (t*sin t) t := by
    convert (hasDerivAt_sin t).sub ((hasDerivAt_id' t).mul (hasDerivAt_cos t)) using 1 <;> first | rfl | ring
  have hi := integral_eq_sub_of_hasDerivAt (a:=0) (b:=x) (fun t _ => hd t)
    ((continuous_id.mul continuous_sin).intervalIntegrable _ _)
  have pos : 0 < ∫ t in (0:ℝ)..x, t*sin t := by
    apply integral_pos hx (continuous_id.mul continuous_sin).continuousOn
    · intro t ht
      exact mul_nonneg ht.1.le (sin_nonneg_of_nonneg_of_le_pi ht.1.le (ht.2.trans hxpi))
    · refine ⟨x/2, ⟨by linarith, by linarith⟩, mul_pos (show 0<x/2 by linarith) (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))⟩
  rw [hi] at pos
  simp at pos
  rw [sinc_of_ne_zero hx.ne']
  apply sub_pos.mpr
  apply (lt_div_iff₀ hx).mpr
  linarith

private theorem first_half : π/2 - π^3/144 ≤ si (π/2) := by
  have hl (t : ℝ) (ht : t ∈ Icc 0 (π/2)) : 1-t^2/6 ≤ sinc t := by
    rcases ht.1.eq_or_lt with h|h
    · simp [← h]
    · rw [sinc_of_ne_zero h.ne']
      apply (le_div_iff₀ h).mpr
      linarith [sin_gt_sub_cube h, show (1-t^2/6)*t = t-t^3/6 by ring]
  have h := integral_mono_on (μ:=volume) (show 0 ≤ π/2 by positivity)
    ((by fun_prop : Continuous (fun t : ℝ => 1-t^2/6)).intervalIntegrable _ _)
    (continuous_sinc.intervalIntegrable _ _) hl
  have hpoly : (∫ t in (0:ℝ)..π/2, 1-t^2/6) = π/2 - π^3/144 := by
    have hd (t : ℝ) : HasDerivAt (fun u : ℝ => u-u^3/18) (1-t^2/6) t := by
      convert (hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 3).div_const 18) using 1 <;> first | rfl | ring
    rw [integral_eq_sub_of_hasDerivAt (fun t _ => hd t) ((by fun_prop : Continuous (fun t : ℝ => 1-t^2/6)).intervalIntegrable _ _)]
    ring
  rwa [hpoly] at h

theorem sine_pi_bound : 1+2/π < ∫ t in (0:ℝ)..π, sinc t := by
  have h := integral_mono_on (μ:=volume) (show π/2 ≤ π by linarith [pi_pos])
    ((continuous_sin.div_const π).intervalIntegrable _ _) (continuous_sinc.intervalIntegrable _ _)
    (fun t (ht : t ∈ Icc (π/2) π) => by
      have hp : 0<t := lt_of_lt_of_le (by positivity : (0:ℝ)<π/2) ht.1
      rw [sinc_of_ne_zero hp.ne']; exact div_le_div_of_nonneg_left (sin_nonneg_of_nonneg_of_le_pi hp.le ht.2) hp ht.2)
  rw [intervalIntegral.integral_div, integral_sin, cos_pi_div_two, cos_pi] at h
  have sum := integral_add_adjacent_intervals (continuous_sinc.intervalIntegrable 0 (π/2)) (continuous_sinc.intervalIntegrable (π/2) π) (μ:=volume)
  have rhs : 1+2/π < π/2-π^3/144+1/π := by
    have p3 : π^3 < (3.15:ℝ)^3 := pow_lt_pow_left₀ pi_lt_d2 pi_pos.le (by norm_num)
    have inv : 1/π < 1/(3.14:ℝ) := one_div_lt_one_div_of_lt (by norm_num) pi_gt_d2
    rw [show 2/π = 2*(1/π) by ring]
    norm_num at p3 inv ⊢
    linarith [pi_gt_d2]
  have lo := first_half
  unfold si at lo
  linarith

end FelixKernel


open MeasureTheory Set Real intervalIntegral
namespace FelixTail

noncomputable def si (x : ℝ) := ∫ t in (0:ℝ)..x, sinc t

private theorem si_deriv (x : ℝ) : HasDerivAt si (sinc x) x :=
  (continuous_sinc.integral_hasStrictDerivAt 0 x).hasDerivAt

private theorem comparison_deriv (a x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => si t + (cos t + a)/t) (-(cos x+a)/x^2) x := by
  have h := (si_deriv x).add (((hasDerivAt_cos x).add_const a).div (hasDerivAt_id x) hx.ne')
  apply h.congr_deriv
  rw [sinc_of_ne_zero hx.ne']
  dsimp
  field_simp
  ring

theorem si_tail (x : ℝ) (hx : π ≤ x) :
    si π - 2/π ≤ si x ∧ si x ≤ si π := by
  let F (a t : ℝ) := si t + (cos t + a)/t
  have hder (a y : ℝ) (hy : 0 < y) := comparison_deriv a y hy
  have cont (a : ℝ) : ContinuousOn (F a) (Ici π) :=
    fun y hy => (hder a y (pi_pos.trans_le hy)).continuousAt.continuousWithinAt
  have hm : MonotoneOn (F (-1)) (Ici π) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) (cont _)
      (f' := fun y => -(cos y + -1)/y^2)
    · intro y hy
      apply (hder _ _ (pi_pos.trans_le (interior_subset hy))).hasDerivWithinAt
    · intro y _
      apply div_nonneg _ (sq_nonneg _)
      linarith [cos_le_one y]
  have ha : AntitoneOn (F 1) (Ici π) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) (cont _)
      (f' := fun y => -(cos y + 1)/y^2)
    · intro y hy
      apply (hder _ _ (pi_pos.trans_le (interior_subset hy))).hasDerivWithinAt
    · intro y _
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      linarith [neg_one_le_cos y]
  have lo := hm (mem_Ici.mpr (le_refl π)) (mem_Ici.mpr hx) hx
  have hi := ha (mem_Ici.mpr (le_refl π)) (mem_Ici.mpr hx) hx
  dsimp [F] at lo hi
  rw [cos_pi] at lo hi
  rw [show (-1:ℝ) + -1 = -2 by norm_num, neg_div] at lo
  norm_num at hi
  have hx₀ := pi_pos.trans_le hx
  have hr₁ : (cos x + -1)/x ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith [cos_le_one x]) hx₀.le
  have hr₂ : 0 ≤ (cos x + 1)/x :=
    div_nonneg (by linarith [neg_one_le_cos x]) hx₀.le
  constructor
  · linarith
  · linarith

private theorem primitive_eq (x : ℝ) :
    (∫ t in (0:ℝ)..x, sinc t - cos t) = si x - sin x := by
  rw [integral_sub (continuous_sinc.intervalIntegrable _ _) (continuous_cos.intervalIntegrable _ _)]
  simp [si, integral_cos]

private theorem rescale (r x : ℝ) :
    r * (∫ t in (0:ℝ)..x, sinc (r*t) - cos (r*t)) = si (r*x) - sin (r*x) := by
  rw [← primitive_eq]
  simpa only [mul_zero] using
    mul_integral_comp_mul_left (a := 0) (b := x) (f := fun y => sinc y - cos y) r

theorem scaled_primitive (r : ℝ) (hr : 0 < r)
    (hπ : 1+2/π < si π) (hinit : ∀ x : ℝ, 0<x → x≤π → 0 < sinc x - cos x) :
    (∀ x : ℝ, 0 < x → 0 < ∫ t in (0:ℝ)..x, sinc (r*t) - cos (r*t)) ∧
    (∃ K : ℝ, ∀ x : ℝ, 0 ≤ x → (∫ t in (0:ℝ)..x, sinc (r*t) - cos (r*t)) ≤ K) := by
  constructor
  · intro x hx
    have hz : 0 < r*x := mul_pos hr hx
    have hp : 0 < si (r*x) - sin (r*x) := by
      by_cases h : r*x ≤ π
      · rw [← primitive_eq]
        apply integral_pos hz (continuous_sinc.sub continuous_cos).continuousOn
        · intro t ht
          exact (hinit t ht.1 (ht.2.trans h)).le
        · exact ⟨r*x/2, ⟨by linarith, by linarith⟩, hinit _ (by linarith) (by linarith)⟩
      · have hl := (si_tail _ (le_of_not_ge h)).1
        linarith [sin_le_one (r*x)]
    rw [← rescale] at hp
    exact pos_of_mul_pos_right hp hr.le
  · refine ⟨(max π (si π) + 1)/r, ?_⟩
    intro x hx
    have hsi : si (r*x) ≤ max π (si π) := by
      by_cases h : r*x ≤ π
      · have hz := mul_nonneg hr.le hx
        have h₁ := integral_mono_on (μ := volume) hz (continuous_sinc.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) (fun t _ => sinc_le_one t)
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h₁
        exact le_trans (le_trans h₁ h) (le_max_left _ _)
      · exact (si_tail _ (le_of_not_ge h)).2.trans (le_max_right _ _)
    apply (le_div_iff₀ hr).mpr
    rw [mul_comm, rescale]
    linarith [neg_one_le_sin (r*x)]

end FelixTail


open Set MeasureTheory
namespace FelixKernel

/-- The first sine moment on a symmetric interval. -/
theorem sine_moment (u : ℝ) (hu : u ≠ 0) :
    (∫ t in (-1 : ℝ)..1, t * Real.sin (u*t)) =
        2 * (Real.sin u - u * Real.cos u) / u^2 := by
  let F (t : ℝ) := (Real.sin (u*t) - (u*t)*Real.cos (u*t)) / u^2
  have hD (t : ℝ) : HasDerivAt F (t * Real.sin (u*t)) t := by
    have hd : HasDerivAt (fun s : ℝ => u*s) u t := by
      simpa using (hasDerivAt_id t).const_mul u
    have hi := (hd.sin.sub (hd.mul hd.cos)).div_const (u^2)
    convert! hi using 1
    field_simp
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -1) (b := 1) (fun t _ => hD t)
    ((by fun_prop : Continuous (fun t : ℝ => t * Real.sin (u*t))).intervalIntegrable _ _)
  rw [h]
  simp [F]
  ring

/-- First integrate over angles for a continuous radial weight and a finite cutoff. -/
theorem angular_integral (w : ℝ → ℝ) (R r : ℝ) (hR : 0 ≤ R) (hr : 0 < r)
    (hw : ContinuousOn w (Icc 0 R)) :
    (∫ t in (-1 : ℝ)..1, t * ∫ k in (0 : ℝ)..R, w k * (k * Real.sin (k*r*t))) =
      (2/r) * ∫ k in (0 : ℝ)..R, w k * (Real.sinc (r*k) - Real.cos (r*k)) := by
  let F (t k : ℝ) := t * (w k * (k * Real.sin (k*r*t)))
  have hW : ContinuousOn (fun p : ℝ × ℝ => w p.2) (Icc (-1:ℝ) 1 ×ˢ Icc 0 R) :=
    hw.comp continuous_snd.continuousOn (fun _ hp => hp.2)
  have hC : ContinuousOn (Function.uncurry F) (Icc (-1:ℝ) 1 ×ˢ Icc 0 R) := by
    change ContinuousOn (fun p : ℝ × ℝ => p.1 * (w p.2 * (p.2 * Real.sin (p.2*r*p.1)))) _
    exact continuous_fst.continuousOn.mul (hW.mul (continuous_snd.continuousOn.mul
      (by fun_prop)))
  have hI : IntegrableOn (Function.uncurry F) (uIoc (-1:ℝ) 1 ×ˢ uIoc 0 R) := by
    apply (hC.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    rw [Set.uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1),Set.uIoc_of_le hR]
    exact Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  calc
    _ = ∫ t in (-1 : ℝ)..1, ∫ k in (0 : ℝ)..R, F t k := by
      apply intervalIntegral.integral_congr
      intro t _
      exact (intervalIntegral.integral_const_mul _ _).symm
    _ = _ := MeasureTheory.intervalIntegral_intervalIntegral_swap hI
    _ = ∫ k in (0 : ℝ)..R, (2/r) * (w k * (Real.sinc (r*k) - Real.cos (r*k))) := by
      apply intervalIntegral.integral_congr
      intro k _
      by_cases hk : k = 0
      · subst k
        simp [F]
      have hu : k*r ≠ 0 := mul_ne_zero hk hr.ne'
      calc
        (∫ t in (-1:ℝ)..1, F t k) =
            (w k*k) * ∫ t in (-1:ℝ)..1, t * Real.sin (k*r*t) := by
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro t _
          dsimp [F]
          ring
        _ = _ := by
          dsimp only
          rw [sine_moment _ hu, mul_comm r k, Real.sinc_of_ne_zero hu]
          field_simp
    _ = _ := intervalIntegral.integral_const_mul _ _

/-- Angular reduction with the denominator as written in the question. -/
theorem angular_cutoff (R r β α : ℝ) (hR : 0 ≤ R) (hr : 0 < r) (hβ : 0 < β)
    (hα : 0 < α) (hα₁ : α < 1) :
    (∫ t in (-1 : ℝ)..1, t * ∫ k in (0 : ℝ)..R,
      k * Real.sin (k*r*t) / (1+β*k^α)^(2/(1-α))) =
      (2/r) * ∫ k in (0 : ℝ)..R,
        (1/(1+β*k^α)^(2/(1-α))) * (Real.sinc (r*k) - Real.cos (r*k)) := by
  let w := fun k : ℝ => 1/(1+β*k^α)^(2/(1-α))
  have hbase : Continuous (fun k : ℝ => 1+β*k^α) :=
    continuous_const.add (continuous_const.mul (Real.continuous_rpow_const hα.le))
  have hden : Continuous (fun k : ℝ => (1+β*k^α)^(2/(1-α))) :=
    hbase.rpow_const (fun _ => Or.inr (by positivity))
  have hw : ContinuousOn w (Icc 0 R) := by
    refine continuousOn_const.div hden.continuousOn ?_
    intro k hk
    have hk₀ : 0 ≤ k := hk.1
    positivity
  rw [← angular_integral w R r hR hr hw]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  congr 1
  apply intervalIntegral.integral_congr
  intro k _
  dsimp [w]
  ring

end FelixKernel


open Set Filter MeasureTheory
open scoped Topology

namespace FelixKernel

theorem weighted_limit_aux {f w : ℝ → ℝ}
    (hf : Continuous f) (hw : Continuous w)
    (hw0 : ∀ x : ℝ, 0 ≤ x → 0 ≤ w x)
    (hd : ∀ x : ℝ, 0 < x → ∃ d : ℝ, d < 0 ∧ HasDerivAt w d x)
    (ht : Tendsto w atTop (𝓝 0))
    (hpos : ∀ x : ℝ, 0 < x → 0 < ∫ t in 0..x, f t)
    (hbdd : ∃ K : ℝ, ∀ x : ℝ, 0 ≤ x → (∫ t in 0..x, f t) ≤ K) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun R : ℝ => ∫ k in 0..R, w k * f k) atTop (𝓝 L) := by
  obtain ⟨K,hK⟩ := hbdd
  let Q (x : ℝ) := ∫ t in 0..x, f t
  let I (x : ℝ) := ∫ t in 0..x, w t * f t
  let J (x : ℝ) := I x - w x * Q x
  have hQd (x : ℝ) : HasDerivAt Q (f x) x := (hf.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hId (x : ℝ) : HasDerivAt I (w x * f x) x :=
    ((hw.mul hf).integral_hasStrictDerivAt 0 x).hasDerivAt
  have hQc : Continuous Q := continuous_iff_continuousAt.mpr fun x => (hQd x).continuousAt
  have hIc : Continuous I := continuous_iff_continuousAt.mpr fun x => (hId x).continuousAt
  have hJc : Continuous J := hIc.sub (hw.mul hQc)
  have hJd {x d : ℝ} (h : HasDerivAt w d x) : HasDerivAt J (-d * Q x) x := by
    exact ((hId x).sub (h.mul (hQd x))).congr_deriv (by ring)
  have hJ : StrictMonoOn J (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) hJc.continuousOn
    intro x hx
    rw [interior_Ici, mem_Ioi] at hx
    obtain ⟨d,hdn,hdw⟩ := hd x hx
    rw [(hJd hdw).deriv]
    exact mul_pos (neg_pos.mpr hdn) (hpos x hx)
  have hJ0 : J 0 = 0 := by simp [J,I,Q]
  have hK0 : 0 ≤ K := by simpa using hK 0 le_rfl
  have hQ0 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ Q x := by
    rcases hx.eq_or_lt with rfl | h
    · simp [Q]
    · exact (hpos x h).le
  let C (x : ℝ) := -J x - K * w x
  have hCd {x d : ℝ} (h : HasDerivAt w d x) : HasDerivAt C (d * (Q x - K)) x := by
    exact ((hJd h).neg.sub (h.const_mul K)).congr_deriv (by ring)
  have hC : MonotoneOn C (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) ((hJc.neg.sub (continuous_const.mul hw)).continuousOn)
    · intro x hx
      rw [interior_Ici, mem_Ioi] at hx
      obtain ⟨d,_,hdw⟩ := hd x hx
      exact (hCd hdw).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici, mem_Ioi] at hx
      obtain ⟨d,hdn,hdw⟩ := hd x hx
      change 0 ≤ deriv C x
      rw [(hCd hdw).deriv]
      exact mul_nonneg_of_nonpos_of_nonpos hdn.le (sub_nonpos.mpr (hK x hx.le))
  let M (x : ℝ) := J (max x 0)
  have hM : Monotone M := fun a b h => hJ.monotoneOn (show 0 ≤ max a 0 from le_max_right a 0) (show 0 ≤ max b 0 from le_max_right b 0)
    (max_le_max h le_rfl)
  have hB : BddAbove (range M) := by
    refine ⟨K * w 0, ?_⟩
    rintro _ ⟨x,rfl⟩
    have hx : 0 ≤ max x 0 := le_max_right x 0
    have hc := hC (show (0 : ℝ) ∈ Ici 0 by simp) hx hx
    dsimp [C] at hc
    rw [hJ0] at hc
    dsimp [M]
    linarith [mul_nonneg hK0 (hw0 _ hx)]
  have hlim := tendsto_atTop_ciSup hM hB
  have hM1 : 0 < M 1 := by
    change 0 < J (max 1 0)
    rw [max_eq_left (by norm_num : (0:ℝ) ≤ 1), ← hJ0]
    exact hJ (by simp) (by simp) (by norm_num)
  refine ⟨⨆ x, M x, hM1.trans_le (le_ciSup hB 1), ?_⟩
  have htQ : Tendsto (fun x => w x * Q x) atTop (𝓝 0) := by
    apply squeeze_zero' (eventually_atTop.2 ⟨0, fun x hx => mul_nonneg (hw0 x hx) (hQ0 x hx)⟩)
      (eventually_atTop.2 ⟨0, fun x hx => mul_le_mul_of_nonneg_left (hK x hx) (hw0 x hx)⟩)
    simpa using ht.mul_const K
  apply (show Tendsto (fun x => M x + w x * Q x) atTop (𝓝 (⨆ x, M x)) by
    simpa using hlim.add htQ).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  simp [M,max_eq_left hx,J,I]

theorem weighted_limit {f : ℝ → ℝ} (hf : Continuous f) {α β : ℝ}
    (ha : 0 < α) (ha1 : α < 1) (hb : 0 < β)
    (hpos : ∀ x : ℝ, 0 < x → 0 < ∫ t in 0..x, f t)
    (hbdd : ∃ K : ℝ, ∀ x : ℝ, 0 ≤ x → (∫ t in 0..x, f t) ≤ K) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun R : ℝ =>
      ∫ k in 0..R, (1 / (1 + β * k ^ α) ^ (2 / (1 - α))) * f k) atTop (𝓝 L) := by
  let p : ℝ := 2 / (1 - α)
  have hp : 0 < p := div_pos (by norm_num) (sub_pos.mpr ha1)
  let v (x : ℝ) := 1 + β * |x| ^ α
  have hv (x : ℝ) : 0 < v x := by
    dsimp [v]
    positivity
  have hvc : Continuous v := continuous_const.add (continuous_const.mul
    ((Real.continuous_rpow_const ha.le).comp continuous_abs))
  let w (x : ℝ) := v x ^ (-p)
  have hw : Continuous w := hvc.rpow_const (fun x => Or.inl (hv x).ne')
  have hd (x : ℝ) (hx : 0 < x) : ∃ d : ℝ, d < 0 ∧ HasDerivAt w d x := by
    have hxd := ((hasDerivAt_abs_pos hx).rpow_const (p := α) (Or.inl (abs_pos.mpr hx.ne').ne'))
    have hvd := (hxd.const_mul β).const_add 1
    have hwd := hvd.rpow_const (p := -p) (Or.inl (hv x).ne')
    refine ⟨_, ?_, hwd⟩
    have hr : 0 < |x| ^ (α - 1) := Real.rpow_pos_of_pos (abs_pos.mpr hx.ne') _
    have hrv := Real.rpow_pos_of_pos (hv x) (-p-1)
    change _ * -p * v x ^ (-p-1) < 0
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (neg_neg_of_pos hp)) hrv
  have hvtop : Tendsto v atTop atTop := by
    apply (tendsto_atTop_add_const_left atTop 1 ((tendsto_rpow_atTop ha).const_mul_atTop hb)).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    simp [v, abs_of_nonneg hx]
  obtain ⟨L,hL,ht⟩ := weighted_limit_aux hf hw (fun x _ => (Real.rpow_pos_of_pos (hv x) _).le)
    hd ((tendsto_rpow_neg_atTop hp).comp hvtop) hpos hbdd
  refine ⟨L,hL,ht.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  apply intervalIntegral.integral_congr
  intro k hk
  rw [uIcc_of_le hR] at hk
  have hk0 : 0 ≤ k := hk.1
  have hvk : 0 ≤ 1+β*k^α := by positivity
  simp [w,v,p,abs_of_nonneg hk0,Real.rpow_neg hvk,one_div]

end FelixKernel

theorem OMA.solution : type_of% @OMA.S_mo_142697.main := by
  intro r β α hr hβ hα hα₁
  obtain ⟨pos, bdd⟩ := FelixTail.scaled_primitive r hr FelixKernel.sine_pi_bound
    (fun _ hx hπ => FelixKernel.sinc_minus_cos_pos hx hπ)
  have cont : Continuous (fun k : ℝ => Real.sinc (r*k)-Real.cos (r*k)) :=
    (Real.continuous_sinc.comp (continuous_const.mul continuous_id)).sub
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  obtain ⟨L, hL, ht⟩ := FelixKernel.weighted_limit cont hα hα₁ hβ pos bdd
  refine ⟨(2/r)*L, by positivity, (ht.const_mul (2/r)).congr' ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
  exact (FelixKernel.angular_cutoff R r β α hR hr hβ hα hα₁).symm
