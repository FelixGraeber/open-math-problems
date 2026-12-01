import OMAStatements.S_mo_432968

/-! Full proof of the sharp two-regime expected degree sum, including both matching bounds. -/

section
open Set Filter Real
open scoped Topology

namespace FelixTree

noncomputable def h (l x : ℝ) : ℝ := exp x - (exp x - 1 - l) / x
noncomputable def objective (l x : ℝ) : ℝ := min (exp (-x)) (2 / h l x)
noncomputable def cross (x : ℝ) : ℝ := (x + 1) * exp x
noncomputable def turn (x : ℝ) : ℝ := (x^2 - x + 1) * exp x
private noncomputable def num (l x : ℝ) := exp x * (x^3 - x^2 + 2*x - 2) + 2 * (1+l)

private lemma cross_d (x : ℝ) : HasDerivAt cross ((x+2)*exp x) x := by
  unfold cross
  convert (((hasDerivAt_id x).add_const 1).mul (hasDerivAt_exp x)) using 1 <;> first | rfl | (try simp; ring)

private lemma turn_d (x : ℝ) : HasDerivAt turn (exp x * x * (x+1)) x := by
  unfold turn
  convert (((((hasDerivAt_id x).pow 2).sub (hasDerivAt_id x)).add_const 1).mul
    (hasDerivAt_exp x)) using 1 <;> first | rfl | (try simp; ring)

private lemma num_d (l x : ℝ) : HasDerivAt (num l) (exp x * x^2 * (x+2)) x := by
  unfold num
  convert (((hasDerivAt_exp x).mul (((((hasDerivAt_id x).pow 3).sub
    ((hasDerivAt_id x).pow 2)).add ((hasDerivAt_id x).const_mul 2)).sub_const 2)).add_const
    (2*(1+l))) using 1 <;> first | rfl | (try simp; ring)

private lemma cross_mono : StrictMonoOn cross (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun x _ => (cross_d x).continuousAt.continuousWithinAt
  intro x hx
  rw [interior_Ici, mem_Ioi] at hx
  rw [(cross_d x).deriv]
  positivity

private lemma turn_mono : StrictMonoOn turn (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun x _ => (turn_d x).continuousAt.continuousWithinAt
  intro x hx
  rw [interior_Ici, mem_Ioi] at hx
  rw [(turn_d x).deriv]
  positivity

private lemma num_pos {l x : ℝ} (hl : 0 < l) (hx : 0 < x) : 0 < num l x := by
  have hm : StrictMonoOn (num l) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact fun y _ => (num_d l y).continuousAt.continuousWithinAt
    intro y hy
    rw [interior_Ici, mem_Ioi] at hy
    rw [(num_d l y).deriv]
    positivity
  have hh := hm (show (0:ℝ) ∈ Ici 0 by simp) hx.le hx
  have h0 : num l 0 = 2*l := by simp [num]; ring
  rw [h0] at hh
  linarith

private lemma h_d (l : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (h l) ((turn x - 1 - l) / x^2) x := by
  unfold h turn
  convert (hasDerivAt_exp x).sub ((((hasDerivAt_exp x).sub_const 1).sub_const l).div
      (hasDerivAt_id x) hx.ne') using 1 <;> first | rfl | (try simp; field_simp [hx.ne']; ring)

private lemma h_dd (l : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (h l)) (num l x / x^3) x := by
  have he : (fun y => (turn y - 1 - l) / y^2) =ᶠ[𝓝 x] deriv (h l) := by
    filter_upwards [lt_mem_nhds hx] with y hy using (h_d l hy).deriv.symm
  apply HasDerivAt.congr_of_eventuallyEq _ he.symm
  convert ((((turn_d x).sub_const 1).sub_const l).div ((hasDerivAt_id x).pow 2)
    (pow_ne_zero _ hx.ne')) using 1 <;> first | rfl | (simp [num,turn]; field_simp [hx.ne']; ring)

lemma h_strictConvex {l : ℝ} (hl : 0 < l) : StrictConvexOn ℝ (Ioi 0) (h l) := by
  apply strictConvexOn_of_deriv2_pos' (convex_Ioi _)
  · exact fun x hx => (h_d l hx).continuousAt.continuousWithinAt
  intro x hx
  change 0 < deriv (deriv (h l)) x
  rw [(h_dd l hx).deriv]
  exact div_pos (num_pos hl hx) (pow_pos hx 3)

lemma h_pos {l x : ℝ} (hl : 0 < l) (hx : 0 < x) : 0 < h l x := by
  have ht := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at ht
  unfold h
  apply sub_pos.mpr
  apply (div_lt_iff₀ hx).mpr
  linarith

private lemma h_drop {l v x : ℝ} (hx : 0 < x) (hxv : x < v) (hm : turn v ≤ 1+l) :
    h l v < h l x := by
  have hh : StrictAntiOn (h l) (Icc x v) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact fun y hy => (h_d l (hx.trans_le hy.1)).continuousAt.continuousWithinAt
    intro y hy
    rw [interior_Icc] at hy
    have hy0 := hx.trans hy.1
    rw [(h_d l hy0).deriv]
    apply div_neg_of_neg_of_pos _ (pow_pos hy0 2)
    have hi := turn_mono hy0.le (hx.trans hxv).le hy.2
    linarith
  exact hh ⟨le_rfl,hxv.le⟩ ⟨hxv.le,le_rfl⟩ hxv

private lemma h_rise {l v x : ℝ} (hv : 0 < v) (hvx : v < x) (hm : 1+l ≤ turn v) :
    h l v < h l x := by
  have hh : StrictMonoOn (h l) (Icc v x) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun y hy => (h_d l (hv.trans_le hy.1)).continuousAt.continuousWithinAt
    intro y hy
    rw [interior_Icc] at hy
    have hy0 := hv.trans hy.1
    rw [(h_d l hy0).deriv]
    apply div_pos _ (pow_pos hy0 2)
    have hi := turn_mono hv.le hy0.le hy.1
    linarith
  exact hh ⟨le_rfl,hvx.le⟩ ⟨hvx.le,le_rfl⟩ hvx

lemma h_jensen {ι : Type*} {t : Finset ι} {w v : ι → ℝ} {l : ℝ} (hl : 0 < l)
    (hw : ∀ i ∈ t, 0 ≤ w i) (hs : ∑ i ∈ t, w i = 1) (hv : ∀ i ∈ t, 0 < v i) :
    h l (∑ i ∈ t, w i * v i) ≤ ∑ i ∈ t, w i * h l (v i) := by
  exact (h_strictConvex hl).convexOn.map_sum_le hw hs hv

lemma opt_low {l : ℝ} (hl : 0 < l) (hb : l ≤ 3 * exp 2 - 1) :
    ∃ v : ℝ, 0 < v ∧ v ≤ 2 ∧ cross v = 1+l ∧
      (∀ x : ℝ, 0 < x → cross x = 1+l → x=v) ∧ objective l v = exp (-v) ∧
      ∀ x : ℝ, 0 < x → x ≠ v → objective l x < exp (-v) := by
  have h0 : cross 0 < 1+l := by simpa [cross] using hl
  have h2 : 1+l ≤ cross 2 := by unfold cross; linarith
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 2 by norm_num)
    (show ContinuousOn cross _ from fun y _ => (cross_d y).continuousAt.continuousWithinAt)
    (show 1+l ∈ Icc (cross 0) (cross 2) from ⟨h0.le,h2⟩)
  have hvp : 0<v := lt_of_le_of_ne hv.1 (fun h' => h0.ne (h' ▸ he))
  have hh : h l v = 2 * exp v := by
    unfold cross at he
    unfold h
    field_simp [hvp.ne']
    linarith
  have hr : 2 / h l v = exp (-v) := by
    rw [hh, exp_neg]
    field_simp
  refine ⟨v,hvp,hv.2,he,fun x hx h' => cross_mono.injOn hx.le hvp.le (h'.trans he.symm),
    by simp [objective,hr],?_⟩
  intro x hx hne
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · have hvturn : turn v ≤ 1+l := by
      rw [← he]
      unfold turn cross
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      nlinarith [mul_nonneg hvp.le (sub_nonneg.mpr hv.2)]
    have hlt' := h_drop hx hlt hvturn
    apply (min_le_right _ _).trans_lt
    rw [← hr]
    exact div_lt_div_of_pos_left (by norm_num) (h_pos hl hvp) hlt'
  · exact (min_le_left _ _).trans_lt (exp_lt_exp.mpr (neg_lt_neg hgt))

lemma opt_high {l : ℝ} (hl : 3 * exp 2 - 1 ≤ l) :
    ∃ v : ℝ, 2 ≤ v ∧ turn v = 1+l ∧
      (∀ x : ℝ, 0 < x → turn x = 1+l → x=v) ∧ objective l v = 2 / (v * exp v) ∧
      ∀ x : ℝ, 0 < x → x ≠ v → objective l x < 2 / (v * exp v) := by
  have htwo := Real.add_one_le_exp 2
  have hlp : 0 < l := by linarith
  have h2 : turn 2 ≤ 1+l := by unfold turn; linarith
  have he1 := Real.add_one_le_exp (2+l)
  have ha : 1 ≤ (2+l)^2-(2+l)+1 := by nlinarith [sq_nonneg l]
  have hbig : 1+l ≤ turn (2+l) :=
    (by linarith : 1+l ≤ exp (2+l)) |>.trans
      (by simpa [turn] using mul_le_mul_of_nonneg_right ha (exp_pos (2+l)).le)
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc (show (2:ℝ) ≤ 2+l by linarith)
    (show ContinuousOn turn _ from fun y _ => (turn_d y).continuousAt.continuousWithinAt)
    (show 1+l ∈ Icc (turn 2) (turn (2+l)) from ⟨h2,hbig⟩)
  have hvp : 0 < v := lt_of_lt_of_le (by norm_num) hv.1
  have hh : h l v = v * exp v := by
    unfold turn at he
    unfold h
    field_simp [hvp.ne']
    linarith
  have hr : 2 / (v * exp v) ≤ exp (-v) := by
    rw [exp_neg, ← one_div]
    apply (div_le_div_iff₀ (mul_pos hvp (exp_pos v)) (exp_pos v)).2
    nlinarith [mul_le_mul_of_nonneg_right hv.1 (exp_pos v).le]
  refine ⟨v,hv.1,he,fun x hx h' => turn_mono.injOn hx.le hvp.le (h'.trans he.symm),
    by simp [objective,hh,min_eq_right hr],?_⟩
  intro x hx hne
  have hlt : h l v < h l x := by
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · exact h_drop hx hlt he.le
    · exact h_rise hvp hgt he.ge
  apply (min_le_right _ _).trans_lt
  rw [← hh]
  exact div_lt_div_of_pos_left (by norm_num) (h_pos hlp hvp) hlt

end FelixTree
end

section
namespace FelixTree

/-- The positive scalar solving the indicated strictly increasing equation. -/
noncomputable def optParam (l : ℝ) : ℝ :=
  if l ≤ 0 then 0 else Classical.epsilon fun v : ℝ =>
    0 < v ∧ if l ≤ 3 * Real.exp 2 - 1 then (v+1)*Real.exp v = 1+l
            else (v^2-v+1)*Real.exp v = 1+l

/-- The fraction of the excess degree allocated to the high vertices. -/
noncomputable def highFrac (v : ℝ) : ℝ := min 1 (2/v)

/-- The sharp normalized payoff at removal-to-budget ratio l. -/
noncomputable def sharpF (l : ℝ) : ℝ :=
  if l ≤ 0 then 1 else highFrac (optParam l) * Real.exp (-optParam l)

end FelixTree
end

section
open Set Filter Real
open scoped Topology

namespace FelixTree

private lemma chosen_low {l : ℝ} (hl : 0<l) (hb : l ≤ 3*exp 2-1) :
    0 < optParam l ∧ cross (optParam l) = 1+l := by
  obtain ⟨v,hv,_,he,_⟩ := opt_low hl hb
  simpa [optParam,hl.not_ge,hb,cross] using
    (Classical.epsilon_spec (p := fun x : ℝ => 0<x ∧ (x+1)*exp x = 1+l) ⟨v,hv,he⟩)

private lemma chosen_high {l : ℝ} (hb : 3*exp 2-1 < l) :
    0 < optParam l ∧ turn (optParam l) = 1+l := by
  have hl : 0<l := by linarith [Real.add_one_le_exp 2]
  obtain ⟨v,hv,he,_⟩ := opt_high hb.le
  simpa [optParam,hl.not_ge,hb.not_ge,turn] using
    (Classical.epsilon_spec (p := fun x : ℝ => 0<x ∧ (x^2-x+1)*exp x = 1+l)
      ⟨v,(by linarith),he⟩)

lemma param_low {l : ℝ} (hl : 0<l) (hb : l ≤ 3*exp 2-1) :
    0 < optParam l ∧ optParam l ≤ 2 ∧ cross (optParam l) = 1+l ∧
    objective l (optParam l) = sharpF l ∧ ∀ x, 0<x → objective l x ≤ sharpF l := by
  obtain ⟨v,hv,hv2,he,hu,ho,hm⟩ := opt_low hl hb
  obtain ⟨hp,hp'⟩ := chosen_low hl hb
  have hid := hu _ hp hp'
  have hb' : highFrac (optParam l) = 1 :=
    min_eq_left ((le_div_iff₀ hp).2 (by simpa [hid] using hv2))
  rw [sharpF,if_neg hl.not_ge,hb',one_mul,hid]
  refine ⟨hv,hv2,he,ho,fun x hx => ?_⟩
  rcases eq_or_ne x v with rfl|hne
  · exact ho.le
  · exact (hm x hx hne).le

lemma param_high {l : ℝ} (hb : 3*exp 2-1 < l) :
    2 ≤ optParam l ∧ turn (optParam l) = 1+l ∧
    objective l (optParam l) = sharpF l ∧ ∀ x, 0<x → objective l x ≤ sharpF l := by
  have hl : 0<l := by linarith [Real.add_one_le_exp 2]
  obtain ⟨v,hv,he,hu,ho,hm⟩ := opt_high hb.le
  obtain ⟨hp,hp'⟩ := chosen_high hb
  have hid := hu _ hp hp'
  have hb' : highFrac (optParam l) = 2 / optParam l :=
    min_eq_right ((div_le_iff₀ hp).2 (by simpa [hid] using hv))
  have hpay : sharpF l = 2/(v*exp v) := by
    rw [sharpF,if_neg hl.not_ge,hb',hid,exp_neg]; ring
  rw [hpay,hid]
  refine ⟨hv,he,ho,fun x hx => ?_⟩
  rcases eq_or_ne x v with rfl|hne
  · exact ho.le
  · exact (hm x hx hne).le

lemma param_pos {l : ℝ} (hl : 0<l) : 0 < optParam l := by
  by_cases hb : l ≤ 3*exp 2-1
  · exact (chosen_low hl hb).1
  · exact (chosen_high (lt_of_not_ge hb)).1

lemma sharp_optimal {l : ℝ} (hl : 0<l) : objective l (optParam l) = sharpF l ∧
    ∀ x, 0<x → objective l x ≤ sharpF l := by
  by_cases hb : l ≤ 3*exp 2-1
  · exact (param_low hl hb).2.2.2
  · exact (param_high (lt_of_not_ge hb)).2.2

lemma frac_pos {v : ℝ} (hv : 0<v) : 0 < highFrac v :=
  lt_min (by norm_num) (div_pos (by norm_num) hv)

lemma frac_le (v : ℝ) : highFrac v ≤ 1 := min_le_left _ _

lemma sharp_pos {l : ℝ} (hl : 0<l) : 0 < sharpF l := by
  rw [sharpF,if_neg hl.not_ge]
  exact mul_pos (frac_pos (param_pos hl)) (exp_pos _)

lemma param_identity {l : ℝ} (hl : 0<l) :
    exp (optParam l) * ((2 / highFrac (optParam l) - 1) * optParam l + 1 -
      exp (-optParam l)) = l := by
  let v := optParam l
  have hp : 0<v := param_pos hl
  change exp v * ((2 / highFrac v - 1) * v + 1 - exp (-v)) = l
  rw [exp_neg]
  by_cases hb : l ≤ 3*exp 2-1
  · obtain ⟨_,hv,he,_,_⟩ := param_low hl hb
    have hfrac : highFrac v = 1 := min_eq_left ((le_div_iff₀ hp).2 (by simpa using hv))
    change (v+1)*exp v = 1+l at he
    rw [hfrac]
    field_simp
    nlinarith [congrArg (fun z => z*exp v) he]
  · obtain ⟨hv,he,_,_⟩ := param_high (lt_of_not_ge hb)
    have hfrac : highFrac v = 2/v := min_eq_right ((div_le_iff₀ hp).2 (by simpa using hv))
    change (v^2-v+1)*exp v = 1+l at he
    rw [hfrac]
    field_simp [hp.ne']
    nlinarith [congrArg (fun z => z*exp v) he]

lemma param_clock_bound {l : ℝ} (hl : 0<l) :
    exp (optParam l) * (optParam l / highFrac (optParam l)) ≤ l := by
  let v := optParam l
  let b := highFrac v
  have hp : 0<v := param_pos hl
  have hb : 0<b := frac_pos hp
  have hb1 : b ≤ 1 := frac_le _
  have hE : exp (-v) ≤ 1 := by simpa using (exp_le_exp.mpr (neg_nonpos.mpr hp.le))
  apply le_trans _ (param_identity hl).le
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  change v/b ≤ (2/b-1)*v + 1-exp (-v)
  have hh : v ≤ v/b := (le_div_iff₀ hb).2 (by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hb1)])
  have hg : (2/b-1)*v = 2*(v/b)-v := by ring
  linarith

private lemma h_zero_nonneg {x : ℝ} (hx : 0<x) : 0 ≤ h 0 x := by
  have ht := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at ht
  unfold h
  apply sub_nonneg.mpr ((div_le_iff₀ hx).2 ?_)
  linarith

private lemma h_affine (l x : ℝ) : h l x = h 0 x + l/x := by unfold h; ring

lemma sharp_monotone_down {l r : ℝ} (hl : 0<l) (hr : l≤r) : sharpF r ≤ sharpF l := by
  let x := optParam r
  have hrp := hl.trans_le hr
  have hx : 0<x := param_pos hrp
  have hh : h l x ≤ h r x := by
    rw [h_affine l,h_affine r]
    linarith [div_le_div_of_nonneg_right hr hx.le]
  rw [← (sharp_optimal hrp).1]
  apply le_trans _ ((sharp_optimal hl).2 x hx)
  exact min_le_min_left _ (div_le_div_of_nonneg_left (by norm_num) (h_pos hl hx) hh)

lemma sharp_scale {l s : ℝ} (hl : 0<l) (hs : 1 ≤ s) :
    sharpF l / s ≤ sharpF (s*l) := by
  let x := optParam l
  have hx : 0<x := param_pos hl
  have hsp : 0<s := by linarith
  have hh : h (s*l) x ≤ s * h l x := by
    rw [h_affine (s*l),h_affine l]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (h_zero_nonneg hx),
      (show s*(l/x)=(s*l)/x by ring)]
  apply le_trans _ ((sharp_optimal (mul_pos hsp hl)).2 x hx)
  rw [← (sharp_optimal hl).1]
  change min (exp (-x)) (2/h l x)/s ≤ min (exp (-x)) (2/h (s*l) x)
  apply le_min
  · apply (div_le_iff₀ hsp).2
    apply (min_le_left _ _).trans
    simpa using mul_le_mul_of_nonneg_left hs (exp_pos (-x)).le
  · apply (div_le_div_of_nonneg_right (min_le_right _ _) hsp.le).trans
    rw [div_div]
    apply div_le_div_of_nonneg_left (by norm_num) (h_pos (mul_pos hsp hl) hx)
    simpa [mul_comm] using hh

lemma sharp_lower_bound {l : ℝ} (hl : 0<l) : exp (-1)/(1+l) ≤ sharpF l := by
  apply le_trans _ ((sharp_optimal hl).2 1 (by norm_num))
  have hp : 0<1+l := by linarith
  have he : exp (-1) ≤ 1 := by simp
  have hh : h l 1 = 1+l := by unfold h; ring
  unfold objective
  rw [hh]
  apply le_min
  · apply (div_le_iff₀ hp).2
    nlinarith [mul_nonneg (exp_pos (-1)).le hl.le]
  · exact div_le_div_of_nonneg_right (by linarith) hp.le

end FelixTree
end

section
open Set Filter Real
open scoped Topology

namespace FelixTree

noncomputable def highCount (K : ℝ) : ℕ := ⌊K⌋₊
noncomputable def highDegree (N b : ℝ) (k : ℕ) : ℕ := 1 + ⌊b*(N-2)/(k:ℝ)⌋₊

lemma round_budget {N b : ℝ} {k : ℕ} (hN : 2≤N) (hb : 0<b) (hk : 0<k) :
    b*(N-2) ≤ (k:ℝ)*highDegree N b k ∧
    (k:ℝ)*highDegree N b k ≤ b*(N-2)+k := by
  let a := b*(N-2)/(k:ℝ)
  have hkp : 0 < (k:ℝ) := by exact_mod_cast hk
  have ha : 0 ≤ a := div_nonneg (mul_nonneg hb.le (sub_nonneg.mpr hN)) hkp.le
  have hf : (⌊a⌋₊:ℝ) ≤ a := Nat.floor_le ha
  have hg : a < (⌊a⌋₊:ℝ)+1 := Nat.lt_floor_add_one a
  have hid : (k:ℝ)*a = b*(N-2) := by dsimp [a]; field_simp
  have hd : (highDegree N b k : ℝ) = 1+(⌊a⌋₊:ℝ) := by simp [highDegree,a]
  rw [hd]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hg.le hkp.le]
  · nlinarith [mul_le_mul_of_nonneg_left hf hkp.le]

lemma param_lower {r δ : ℝ} (hd : 0<δ) (hr : δ≤r) :
    min 2 (δ/(2*exp 2)) ≤ optParam r := by
  have hrp := hd.trans_le hr
  by_cases hb : r ≤ 3*exp 2-1
  · obtain ⟨hp,h2,he,_,_⟩ := param_low hrp hb
    apply (min_le_right _ _).trans
    apply (div_le_iff₀ (by positivity)).2
    let v := optParam r
    change (v+1)*exp v=1+r at he
    have hE : (1-v)*exp v ≤ 1 := by
      have h' := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-v)) (exp_pos v).le
      rw [← exp_add,neg_add_cancel,exp_zero] at h'
      linarith
    have hm : exp v ≤ exp 2 := exp_le_exp.mpr h2
    nlinarith [mul_le_mul_of_nonneg_left hm hp.le]
  · exact (min_le_left _ _).trans (param_high (lt_of_not_ge hb)).1

/-- A quantitative account of both floor operations, valid for varying allocation fractions. -/
lemma round_limits {N K b v : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) (hK : Tendsto K atTop atTop)
    (hb : ∀ᶠ i in atTop, 0 < b i)
    (hfrac : Tendsto (fun i => K i/(b i*N i)) atTop (𝓝 0))
    (hclock : Tendsto (fun i => v i*K i/(b i*N i)) atTop (𝓝 0)) :
    let k := fun i => highCount (K i)
    let d := fun i => highDegree (N i) (b i) (k i)
    Tendsto (fun i => (k i:ℝ)/K i) atTop (𝓝 1) ∧
    Tendsto (fun i => (k i:ℝ)*d i/(b i*N i)) atTop (𝓝 1) ∧
    Tendsto (fun i => v i/(d i:ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun i => (d i:ℝ)) atTop atTop := by
  let k := fun i => highCount (K i)
  let d := fun i => highDegree (N i) (b i) (k i)
  have eN := hN.eventually_ge_atTop 3
  have eK := hK.eventually_ge_atTop 2
  have ek : ∀ᶠ i in atTop, 0<k i := by
    filter_upwards [eK] with i hi
    exact Nat.floor_pos.mpr (by linarith)
  have k1 : Tendsto (fun i => (k i:ℝ)/K i) atTop (𝓝 1) := tendsto_nat_floor_div_atTop.comp hK
  have k0 : Tendsto (fun i => (k i:ℝ)/(b i*N i)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfrac
    · filter_upwards [hb,eN] with i hi hn using div_nonneg (Nat.cast_nonneg _) (mul_nonneg hi.le (by linarith))
    · filter_upwards [hb,eN,eK] with i hi hn hK'
      exact div_le_div_of_nonneg_right (Nat.floor_le (by linarith)) (mul_nonneg hi.le (by linarith))
  have n0 : Tendsto (fun i => (2:ℝ)/N i) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hN).const_mul 2
  have n1 : Tendsto (fun i => 1-2/N i) atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub n0
  have kd1 : Tendsto (fun i => (k i:ℝ)*d i/(b i*N i)) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' n1 (by simpa using n1.add k0)
    · filter_upwards [hb,eN,ek] with i hi hn hk
      have hn' : 0 < N i := by linarith
      have harr := (round_budget (b:=b i) (by linarith : 2≤N i) hi hk).1
      apply (le_div_iff₀ (mul_pos hi hn')).2
      convert harr using 1 <;> first | rfl | field_simp
    · filter_upwards [hb,eN,ek] with i hi hn hk
      have hn' : 0 < N i := by linarith
      have harr := (round_budget (b:=b i) (by linarith : 2≤N i) hi hk).2
      apply (div_le_iff₀ (mul_pos hi hn')).2
      convert harr using 1 <;> first | rfl | field_simp
  have et : Tendsto (fun i => v i/(d i:ℝ)) atTop (𝓝 0) := by
    have ht := (hclock.mul k1).div kd1 (by norm_num)
    simp only [zero_mul,zero_div] at ht
    apply ht.congr' _
    filter_upwards [hb,eN,eK,ek] with i hi hn hK' hk
    have hn' : 0 < N i := by linarith
    have hKp : 0 < K i := by linarith
    have hkr : (k i:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    simp only [Pi.div_apply]
    field_simp
  have di : Tendsto (fun i => ((d i:ℝ))⁻¹) atTop (𝓝 0) := by
    have ht := k0.div kd1 (by norm_num)
    simp only [zero_div] at ht
    apply ht.congr' _
    filter_upwards [hb,eN,ek] with i hi hn hk
    have hn' : 0 < N i := by linarith
    have hkr : (k i:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    simp only [Pi.div_apply]
    field_simp
  refine ⟨k1,kd1,et,?_⟩
  have dd : ∀ᶠ i in atTop, (0:ℝ) < ((d i:ℝ))⁻¹ :=
    Eventually.of_forall fun i => inv_pos.mpr (by simp only [d,highDegree,Nat.cast_add,Nat.cast_one]; positivity)
  simpa [Function.comp_def,k,d] using tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨di,dd⟩)

end FelixTree
end

section
open Set Filter Real
open scoped Topology

namespace FelixTree

noncomputable def idealCount (m r : ℝ) := m * exp (optParam r)
noncomputable def allocation (r : ℝ) := highFrac (optParam r)
noncomputable def roundedCount (m r : ℝ) := highCount (idealCount m r)
noncomputable def roundedDegree (n m r : ℝ) := highDegree n (allocation r) (roundedCount m r)
noncomputable def clockTime (n m r : ℝ) := optParam r / (roundedDegree n m r : ℝ)

lemma param_count_bound {r : ℝ} (hr : 0<r) :
    exp (optParam r)/allocation r ≤ exp 1+r := by
  let v := optParam r
  let b := allocation r
  have hp : 0<v := param_pos hr
  have hb : 0<b := frac_pos hp
  change exp v/b ≤ exp 1 + r
  by_cases hv : v≤1
  · have h1 : b=1 := min_eq_left ((le_div_iff₀ hp).2 (by linarith))
    rw [h1,div_one]
    linarith [exp_le_exp.mpr hv]
  · have hclock := param_clock_bound hr
    change exp v * (v/b) ≤ r at hclock
    have hh : exp v/b ≤ exp v*(v/b) := by
      calc
        _ = exp v*(1/b) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_of_not_ge hv) hb.le)
          (exp_pos v).le
    linarith [exp_pos 1]

/-- The limits are uniform across the transition and cover ratios going to zero or infinity. -/
lemma construction_limits {N M r : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) (hM : Tendsto M atTop atTop)
    (hr : ∀ᶠ i in atTop, 0<r i)
    (hsmall : Tendsto (fun i => M i/N i) atTop (𝓝 0))
    (hwork : Tendsto (fun i => M i*r i/N i) atTop (𝓝 0)) :
    let K := fun i => idealCount (M i) (r i)
    let k := fun i => roundedCount (M i) (r i)
    let d := fun i => roundedDegree (N i) (M i) (r i)
    let b := fun i => allocation (r i)
    Tendsto K atTop atTop ∧
    Tendsto (fun i => (k i:ℝ)/K i) atTop (𝓝 1) ∧
    Tendsto (fun i => (k i:ℝ)*d i/(b i*N i)) atTop (𝓝 1) ∧
    Tendsto (fun i => clockTime (N i) (M i) (r i)) atTop (𝓝 0) ∧
    Tendsto (fun i => (d i:ℝ)) atTop atTop ∧
    Tendsto (fun i => (d i:ℝ)*M i/(N i*sharpF (r i))) atTop (𝓝 1) ∧
    Tendsto (fun i => (k i:ℝ)/N i) atTop (𝓝 0) := by
  let K := fun i => idealCount (M i) (r i)
  let k := fun i => roundedCount (M i) (r i)
  let d := fun i => roundedDegree (N i) (M i) (r i)
  let b := fun i => allocation (r i)
  let v := fun i => optParam (r i)
  have eM := hM.eventually_gt_atTop 1
  have eN := hN.eventually_gt_atTop 1
  have eK : Tendsto K atTop atTop := by
    apply tendsto_atTop_mono' _ _ hM
    filter_upwards [hr,eM] with i hri hmi
    have hh : 1 ≤ exp (v i) := Real.one_le_exp (param_pos hri).le
    change M i ≤ M i*exp (v i)
    nlinarith [mul_nonneg (by linarith : 0 ≤ M i) (sub_nonneg.mpr hh)]
  have eb : ∀ᶠ i in atTop, 0<b i := hr.mono fun i hi => frac_pos (param_pos hi)
  have smallK : Tendsto (fun i => K i/(b i*N i)) atTop (𝓝 0) := by
    have hh := (hsmall.const_mul (exp 1)).add hwork
    simp only [mul_zero,add_zero] at hh
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    · filter_upwards [eb,eM,eN] with i hi hm hn
      exact div_nonneg (mul_nonneg (by linarith) (exp_pos _).le) (mul_nonneg hi.le (by linarith))
    · filter_upwards [hr,eb,eM,eN] with i hri hbi hmi hni
      have hh' := mul_le_mul_of_nonneg_left (param_count_bound hri) (by linarith : 0≤M i)
      change M i*exp (v i)/(b i*N i) ≤ exp 1*(M i/N i)+ M i*r i/N i
      change M i*(exp (v i)/b i) ≤ M i*(exp 1+r i) at hh'
      field_simp [show N i ≠ 0 by linarith,hbi.ne'] at hh' ⊢
      nlinarith
  have clockK : Tendsto (fun i => v i*K i/(b i*N i)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hwork
    · filter_upwards [hr,eb,eM,eN] with i hri hi hm hn
      exact div_nonneg (mul_nonneg (param_pos hri).le (mul_nonneg (by linarith) (exp_pos _).le))
        (mul_nonneg hi.le (by linarith))
    · filter_upwards [hr,eb,eM,eN] with i hri hbi hmi hni
      have hh' := mul_le_mul_of_nonneg_left (param_clock_bound hri) (by linarith : 0≤M i)
      change v i*(M i*exp (v i))/(b i*N i) ≤ M i*r i/N i
      change M i*(exp (v i)*(v i/b i)) ≤ M i*r i at hh'
      field_simp [show N i ≠ 0 by linarith,hbi.ne'] at hh' ⊢
      linarith
  obtain ⟨hk,hkd,ht,hd⟩ := round_limits hN eK eb smallK clockK
  refine ⟨eK,hk,hkd,ht,hd,?_,?_⟩
  · have hf := hkd.div hk (by norm_num)
    simp only [div_one] at hf
    apply hf.congr' _
    filter_upwards [hr,eb,eM,eN,eK.eventually_ge_atTop 2] with i hri hbi hmi hni hKi
    have hki : 0 < (roundedCount (M i) (r i):ℝ) := by
      exact_mod_cast Nat.floor_pos.mpr (by linarith : 1≤ K i)
    change ((k i:ℝ)*d i/(b i*N i))/((k i:ℝ)/K i) = (d i:ℝ)*M i/(N i*sharpF (r i))
    rw [sharpF,if_neg hri.not_ge,exp_neg]
    change ((k i:ℝ)*d i/(b i*N i))/((k i:ℝ)/(M i*exp (v i))) =
      (d i:ℝ)*M i/(N i*(b i*(exp (v i))⁻¹))
    change 0 < (k i:ℝ) at hki
    field_simp
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds smallK
    · filter_upwards [eN] with i hi using div_nonneg (Nat.cast_nonneg _) (by linarith)
    · filter_upwards [eb,eN,eK.eventually_ge_atTop 2] with i hbi hni hKi
      have hk' : (k i:ℝ) ≤ K i := Nat.floor_le (by linarith)
      have hb' : b i≤1 := frac_le _
      apply (div_le_div_iff₀ (by linarith) (mul_pos hbi (by linarith))).2
      nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg (k i)))
        (show 0 ≤ N i by linarith),mul_le_mul_of_nonneg_right hk' (show 0 ≤ N i by linarith)]

end FelixTree
end

section
namespace FelixTreeClock
open Set MeasureTheory ProbabilityTheory
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The rate attached to each vertex is its degree. -/
def law (d : ι → ℝ) : Measure (ι → ℝ) := Measure.pi fun i => expMeasure (d i)

theorem law_prob {d : ι → ℝ} (hd : ∀ i, 0 < d i) : IsProbabilityMeasure (law d) := by
  let _ (i : ι) : IsProbabilityMeasure (expMeasure (d i)) := isProbabilityMeasure_expMeasure (hd i)
  unfold law
  infer_instance

def countIn (s : ι → Set ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, (s i).indicator (1 : ℝ → ℝ) (x i)

def mean (d : ι → ℝ) (s : ι → Set ℝ) : ℝ := ∑ i, (expMeasure (d i)).real (s i)

omit [Fintype ι] in
private theorem bit_lp {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    {s : ι → Set ℝ} (hs : ∀ i, MeasurableSet (s i)) (i : ι) :
    MemLp ((s i).indicator (1 : ℝ → ℝ)) 2 (expMeasure (d i)) := by
  let _ := isProbabilityMeasure_expMeasure (hd i)
  exact MemLp.indicator (hs i) (memLp_const (1:ℝ))

theorem eval_real {d : ι → ℝ} (hd : ∀ i, 0 < d i) (i : ι)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (law d).real ((fun x : ι → ℝ => x i) ⁻¹' s) = (expMeasure (d i)).real s := by
  let _ (j : ι) : IsProbabilityMeasure (expMeasure (d j)) := isProbabilityMeasure_expMeasure (hd j)
  exact (measurePreserving_eval _ i).measureReal_preimage hs.nullMeasurableSet

private theorem eval_bit {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (i : ι) {s : Set ℝ} (hs : MeasurableSet s) :
    (∫ x : ι → ℝ, s.indicator (1:ℝ → ℝ) (x i) ∂law d) = (expMeasure (d i)).real s := by
  change (∫ x : ι → ℝ, ((fun x : ι → ℝ => x i) ⁻¹' s).indicator 1 x ∂law d) = _
  rw [integral_indicator_one (hs.preimage (measurable_pi_apply i)),eval_real hd i hs]

theorem expectation {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    {s : ι → Set ℝ} (hs : ∀ i, MeasurableSet (s i)) (a : ι → ℝ) :
    (∫ x : ι → ℝ, ∑ i, a i * (s i).indicator (1:ℝ → ℝ) (x i) ∂law d) =
      ∑ i, a i * (expMeasure (d i)).real (s i) := by
  let _ (j : ι) : IsProbabilityMeasure (expMeasure (d j)) := isProbabilityMeasure_expMeasure (hd j)
  let _ := law_prob hd
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, eval_bit hd i (hs i)]
  · intro i _
    exact (((bit_lp hd hs i).comp_measurePreserving (measurePreserving_eval _ i)).integrable
      (by norm_num)).const_mul _

theorem count_lp {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    {s : ι → Set ℝ} (hs : ∀ i, MeasurableSet (s i)) : MemLp (countIn s) 2 (law d) := by
  let _ (j : ι) : IsProbabilityMeasure (expMeasure (d j)) := isProbabilityMeasure_expMeasure (hd j)
  exact memLp_finsetSum _ fun i _ => (bit_lp hd hs i).comp_measurePreserving
    (measurePreserving_eval _ i)

theorem count_mean {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    {s : ι → Set ℝ} (hs : ∀ i, MeasurableSet (s i)) :
    (∫ x, countIn s x ∂law d) = mean d s := by
  simpa [countIn,mean] using expectation hd hs (fun _ => 1)

theorem variance_bound {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    {s : ι → Set ℝ} (hs : ∀ i, MeasurableSet (s i)) :
    variance (countIn s) (law d) ≤ mean d s := by
  let _ (j : ι) : IsProbabilityMeasure (expMeasure (d j)) := isProbabilityMeasure_expMeasure (hd j)
  have hfun : countIn s = ∑ i : ι, fun x : ι → ℝ => (s i).indicator (1:ℝ → ℝ) (x i) := by
    funext x; simp [countIn,Finset.sum_apply]
  rw [hfun,law, variance_sum_pi (bit_lp hd hs)]
  apply Finset.sum_le_sum; intro i _
  refine (variance_le_expectation_sq (bit_lp hd hs i).aestronglyMeasurable).trans_eq ?_
  rw [← integral_indicator_one (hs i)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ s i <;> simp [Set.indicator,hx]

theorem concentration {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    {s : ι → Set ℝ} (hs : ∀ i, MeasurableSet (s i)) {u : ℝ} (hu : 0<u) :
    law d {x | u ≤ |countIn s x - mean d s|} ≤ ENNReal.ofReal (mean d s / u^2) := by
  let _ := law_prob hd
  rw [← count_mean hd hs]
  refine (meas_ge_le_variance_div_sq (count_lp hd hs) hu).trans ?_
  rw [count_mean hd hs]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (variance_bound hd hs) (sq_nonneg _))

theorem early_prob {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    (expMeasure r).real (Iic t) = 1 - Real.exp (-(r*t)) := by
  let _ := isProbabilityMeasure_expMeasure hr
  rw [← cdf_eq_real,cdf_expMeasure_eq hr,if_pos ht]

theorem late_prob {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    (expMeasure r).real (Ioi t) = Real.exp (-(r*t)) := by
  let _ := isProbabilityMeasure_expMeasure hr
  rw [← compl_Iic,measureReal_compl measurableSet_Iic,early_prob hr ht]
  simp

end
end FelixTreeClock
end

section
open Set MeasureTheory ProbabilityTheory

namespace FelixTreeClock
noncomputable section

variable {n : ℕ}

def before (x : Fin n → ℝ) (i j : Fin n) : Prop :=
  x i < x j ∨ x i = x j ∧ i < j

instance (x : Fin n → ℝ) (i j : Fin n) : Decidable (before x i j) := by
  unfold before; infer_instance

def rank (x : Fin n → ℝ) (i : Fin n) : ℕ := (Finset.univ.filter (before x · i)).card

def aliveAfter (q : ℕ) (x : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => q ≤ rank x i)

def aliveAt (t : ℝ) (x : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => t < x i)

def departed (t : ℝ) (x : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i ≤ t)


/-- A finite choice of up to m survivors maximizing the sum of their original degrees. -/
def allowed (m : ℕ) (S : Finset (Fin n)) := S.powerset.filter (fun u => u.card ≤ m)

theorem allowed_nonempty (m : ℕ) (S : Finset (Fin n)) : (allowed m S).Nonempty :=
  ⟨∅,by simp [allowed]⟩

def topSet (m : ℕ) (d : Fin n → ℝ) (S : Finset (Fin n)) : Finset (Fin n) :=
  Classical.choose (Finset.exists_max_image (allowed m S) (fun u => ∑ i ∈ u, d i) (allowed_nonempty m S))

theorem topSet_spec (m : ℕ) (d : Fin n → ℝ) (S : Finset (Fin n)) :
    topSet m d S ∈ allowed m S ∧ ∀ u ∈ allowed m S, (∑ i ∈ u, d i) ≤ ∑ i ∈ topSet m d S, d i :=
  Classical.choose_spec (Finset.exists_max_image (allowed m S) (fun u => ∑ i ∈ u, d i)
    (allowed_nonempty m S))

def rankPayoff (q m : ℕ) (d x : Fin n → ℝ) : ℝ := ∑ i ∈ topSet m d (aliveAfter q x), d i

def timePayoff (t : ℝ) (m : ℕ) (d x : Fin n → ℝ) : ℝ := ∑ i ∈ topSet m d (aliveAt t x), d i

def expected (q m : ℕ) (d : Fin n → ℝ) : ℝ := ∫ x, rankPayoff q m d x ∂law d

end
end FelixTreeClock
end

section
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace FelixTree

/-- Positive integral degree lists of labelled trees with at least two vertices. -/
def treeDegrees (n : ℕ) (d : Fin n → ℕ) : Prop :=
  (∀ i, 0 < d i) ∧ (∑ i, d i) = 2*n - 2

/-- Maximum expected surviving degree sum, using the exponential race for successive
degree-proportional sampling. Zero covers the empty family in degenerate sizes. -/
def optimum (n q m : ℕ) : ℝ :=
  sSup (insert 0 {z : ℝ | ∃ d : Fin n → ℕ, treeDegrees n d ∧
    z = FelixTreeClock.expected q m (fun i => (d i : ℝ))})

/-- The full two-regime asymptotic for arbitrary growing sequences, allowing the
ratio q/m to oscillate and to cross the phase transition. -/
def fullAnswer : Prop :=
  ∀ n q m : ℕ → ℕ,
    Tendsto n atTop atTop → Tendsto q atTop atTop → Tendsto m atTop atTop →
    Tendsto (fun j => (q j : ℝ) / n j) atTop (𝓝 0) →
    Tendsto (fun j => (m j : ℝ) / n j) atTop (𝓝 0) →
    Tendsto (fun j => optimum (n j) (q j) (m j) /
      ((n j : ℝ) * sharpF ((q j : ℝ) / m j))) atTop (𝓝 1)

end FelixTree
end

section
open Set MeasureTheory ProbabilityTheory

namespace FelixTreeClock
noncomputable section

variable {n : ℕ}

private theorem before_irrefl (x : Fin n → ℝ) (i : Fin n) : ¬before x i i := by simp [before]

private theorem before_trans {x : Fin n → ℝ} {i j k : Fin n} :
    before x i j → before x j k → before x i k := by
  rintro (h|⟨h,hi⟩) (h'|⟨h',hj⟩)
  · exact Or.inl (h.trans h')
  · exact Or.inl (h.trans_eq h')
  · exact Or.inl (h.trans_lt h')
  · exact Or.inr ⟨h.trans h',hi.trans hj⟩

private theorem before_total {x : Fin n → ℝ} {i j : Fin n} (hij : i ≠ j) :
    before x i j ∨ before x j i := by
  rcases lt_trichotomy (x i) (x j) with h|h|h
  · exact Or.inl (Or.inl h)
  · rcases lt_or_gt_of_ne hij with h'|h'
    · exact Or.inl (Or.inr ⟨h,h'⟩)
    · exact Or.inr (Or.inr ⟨h.symm,h'⟩)
  · exact Or.inr (Or.inl h)

private theorem rank_lt_of_before {x : Fin n → ℝ} {i j : Fin n} (h : before x i j) :
    rank x i < rank x j := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
  · exact by intro k hk; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,before_trans (Finset.mem_filter.mp hk).2 h⟩
  · intro e
    have hi : i ∈ Finset.univ.filter (before x · j) := by simpa using h
    rw [← e] at hi
    exact before_irrefl x i (Finset.mem_filter.mp hi).2

private theorem rank_lt_n (x : Fin n → ℝ) (i : Fin n) : rank x i < n := by
  suffices hn : rank x i < (Finset.univ : Finset (Fin n)).card by simpa using hn
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,?_⟩
  intro h
  have hi : i ∈ Finset.univ.filter (before x · i) := by rw [h]; exact Finset.mem_univ _
  exact before_irrefl x i (Finset.mem_filter.mp hi).2

/-- Rank permutation of the clocks. Equal clock times are ordered by vertex label. -/
def rankEquiv (x : Fin n → ℝ) : Fin n ≃ Fin n := by
  let f (i : Fin n) : Fin n := ⟨rank x i,rank_lt_n x i⟩
  have hinj : Function.Injective f := by
    intro i j e
    by_contra hn
    rcases before_total (x:=x) hn with h|h
    · exact (rank_lt_of_before h).ne (congrArg Fin.val e)
    · exact (rank_lt_of_before h).ne (congrArg Fin.val e.symm)
  exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)

theorem cast_departed (t : ℝ) (x : Fin n → ℝ) :
    ((departed t x).card : ℝ) = countIn (fun _ => Iic t) x := by
  classical
  simp only [departed,countIn,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Set.indicator,Set.mem_Iic,Pi.one_apply]

theorem aliveAfter_subset {t : ℝ} {q : ℕ} {x : Fin n → ℝ} (h : (departed t x).card ≤ q) :
    aliveAfter q x ⊆ aliveAt t x := by
  intro i hi
  simp only [aliveAfter, Finset.mem_filter,Finset.mem_univ,true_and] at hi
  simp only [aliveAt,Finset.mem_filter,Finset.mem_univ,true_and]
  by_contra! hn
  have hl : rank x i < (departed t x).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
    · intro j hj
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      replace hj := (Finset.mem_filter.mp hj).2
      rcases hj with h'|⟨h',_⟩
      · exact h'.le.trans hn
      · exact h'.le.trans hn
    · intro e
      have hm : i ∈ departed t x := by simpa [departed] using hn
      rw [← e] at hm
      exact before_irrefl x i (Finset.mem_filter.mp hm).2
  omega

theorem aliveAt_subset {t : ℝ} {q : ℕ} {x : Fin n → ℝ} (h : q ≤ (departed t x).card) :
    aliveAt t x ⊆ aliveAfter q x := by
  intro i hi
  simp only [aliveAt, Finset.mem_filter,Finset.mem_univ,true_and] at hi
  simp only [aliveAfter,Finset.mem_filter,Finset.mem_univ,true_and]
  apply h.trans
  apply Finset.card_le_card
  intro j hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl (lt_of_le_of_lt (Finset.mem_filter.mp hj).2 hi)⟩

end
end FelixTreeClock
end

section
open Set MeasureTheory ProbabilityTheory

namespace FelixTreeClock
noncomputable section
variable {n : ℕ}

private theorem measurable_before (i j : Fin n) : MeasurableSet {x : Fin n → ℝ | before x i j} := by
  unfold before
  change MeasurableSet ({x : Fin n → ℝ | x i < x j} ∪ ({x : Fin n → ℝ | x i = x j} ∩ {x : Fin n → ℝ | i < j}))
  exact (measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)).union
    ((measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).inter
      (by by_cases h : i < j <;> simp [h]))

theorem measurable_rank (i : Fin n) : Measurable fun x : Fin n → ℝ => rank x i := by
  simp only [rank,Finset.card_filter]
  exact Finset.measurable_fun_sum _ fun j _ =>
    measurable_const.ite (measurable_before j i) measurable_const

theorem measurable_aliveAfter (q : ℕ) : Measurable (aliveAfter (n:=n) q) := by
  apply measurable_finset_iff.mpr
  intro i
  simp only [aliveAfter,Finset.mem_filter,Finset.mem_univ,true_and]
  exact measurableSet_setOfPred.mp (measurableSet_le measurable_const (measurable_rank i))

theorem measurable_aliveAt (t : ℝ) : Measurable (aliveAt (n:=n) t) := by
  apply measurable_finset_iff.mpr
  intro i
  simp only [aliveAt,Finset.mem_filter,Finset.mem_univ,true_and]
  exact measurableSet_setOfPred.mp (measurableSet_lt measurable_const (measurable_pi_apply i))

theorem top_admissible (m : ℕ) (d : Fin n → ℝ) (S : Finset (Fin n)) :
    topSet m d S ⊆ S ∧ (topSet m d S).card ≤ m := by
  simpa [allowed] using (topSet_spec m d S).1

theorem top_mono (m : ℕ) (d : Fin n → ℝ) {S T : Finset (Fin n)} (h : S ⊆ T) :
    (∑ i ∈ topSet m d S, d i) ≤ ∑ i ∈ topSet m d T, d i :=
  (topSet_spec m d T).2 _ (by
    simpa [allowed] using And.intro ((top_admissible m d S).1.trans h) (top_admissible m d S).2)

private def included (S : (Fin n → ℝ) → Finset (Fin n)) (i : Fin n) :=
  {x | i ∈ S x}

private theorem meas_included {S : (Fin n → ℝ) → Finset (Fin n)} (hS : Measurable S) (i : Fin n) :
    MeasurableSet (included S i) := measurableSet_setOfPred.mpr ((measurable_finset_mem i).comp hS)

private theorem sum_repr (a : Fin n → ℝ) (S : (Fin n → ℝ) → Finset (Fin n)) (x : Fin n → ℝ) :
    (∑ i ∈ S x, a i) = ∑ i, (included S i).indicator (fun _ => a i) x := by
  classical
  calc
    _ = ∑ i, if i ∈ S x then a i else 0 := by rw [← Finset.sum_filter]; simp
    _ = _ := Finset.sum_congr rfl fun i _ => by
      by_cases hi : i ∈ S x <;> simp [included,Set.indicator,hi]

theorem selection_integrable {d : Fin n → ℝ} (hd : ∀ i, 0<d i) (a : Fin n → ℝ)
    {S : (Fin n → ℝ) → Finset (Fin n)} (hS : Measurable S) :
    Integrable (fun x => ∑ i ∈ S x, a i) (law d) := by
  let _ := law_prob hd
  simp_rw [sum_repr a S]
  exact integrable_finsetSum _ fun i _ => (integrable_const _).indicator (meas_included hS i)

theorem selection_expectation {d : Fin n → ℝ} (hd : ∀ i, 0<d i) (a : Fin n → ℝ)
    {S : (Fin n → ℝ) → Finset (Fin n)} (hS : Measurable S) :
    (∫ x, ∑ i ∈ S x, a i ∂law d) = ∑ i, (law d).real {x | i ∈ S x} * a i := by
  let _ := law_prob hd
  simp_rw [sum_repr a S]
  rw [integral_finsetSum _ (fun i _ => (integrable_const _).indicator (meas_included hS i))]
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_indicator (meas_included hS i),setIntegral_const]
    rfl

theorem time_selection {d : Fin n → ℝ} (hd : ∀ i, 0<d i) {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    ∃ p : Fin n → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ Real.exp (-(d i*t))) ∧
      (∑ i, p i) ≤ m ∧ (∫ x, timePayoff t m d x ∂law d) = ∑ i, p i*d i := by
  let _ := law_prob hd
  let S (x : Fin n → ℝ) := topSet m d (aliveAt t x)
  have hS : Measurable S := (measurable_of_finite (topSet m d)).comp (measurable_aliveAt t)
  let p (i : Fin n) := (law d).real {x | i ∈ S x}
  refine ⟨p,fun i => ⟨measureReal_nonneg,?_⟩,?_,selection_expectation hd d hS⟩
  · rw [← late_prob (hd i) ht,← eval_real hd i measurableSet_Ioi]
    apply measureReal_mono (h₂ := measure_ne_top _ _)
    intro x hx
    have := (top_admissible m d (aliveAt t x)).1 hx
    simpa [aliveAt] using this
  · have h := selection_expectation hd (fun _ => 1) hS
    simp only [mul_one,Finset.sum_const, nsmul_eq_mul] at h
    change (∑ i, (law d).real {x | i ∈ S x}) ≤ _
    rw [← h]
    have hc : (∫ _ : Fin n → ℝ, (m:ℝ) ∂law d) = m := by simp
    rw [← hc]
    refine integral_mono ?_ (integrable_const _) ?_
    · simpa using selection_integrable hd (fun _ => 1) hS
    · intro x; simpa [S] using (show ((S x).card:ℝ) ≤ m by exact_mod_cast (top_admissible m d _).2)

end
end FelixTreeClock
end

section
open Set MeasureTheory ProbabilityTheory

namespace FelixTreeClock
noncomputable section

variable {n : ℕ} {d : Fin n → ℝ}

def earlyMean (d : Fin n → ℝ) (t : ℝ) : ℝ := ∑ i, (1-Real.exp (-(d i*t)))

private theorem early_mean (hd : ∀ i, 0<d i) {t : ℝ} (ht : 0 ≤ t) :
    mean d (fun _ => Iic t) = earlyMean d t :=
  Finset.sum_congr rfl (fun i _ => early_prob (hd i) ht)

private theorem measurable_departedCount (t : ℝ) :
    Measurable fun x : Fin n → ℝ => (departed t x).card := by
  simp only [departed,Finset.card_filter]
  exact Finset.measurable_fun_sum _ fun i _ => measurable_const.ite
    (measurableSet_le (measurable_pi_apply i) measurable_const) measurable_const

private theorem real_concentration (hd : ∀ i, 0<d i) {t u : ℝ} (ht : 0≤t) (hu : 0<u) :
    (law d).real {x | u ≤ |((departed t x).card:ℝ) - earlyMean d t|} ≤ earlyMean d t / u^2 := by
  have h := concentration hd (s:=fun _ => Iic t) (fun _ => measurableSet_Iic) hu
  rw [early_mean hd ht] at h
  simp_rw [← cast_departed] at h
  have hμ : 0 ≤ earlyMean d t := by
    rw [← early_mean hd ht]; exact Finset.sum_nonneg fun _ _ => measureReal_nonneg
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg hμ (sq_nonneg _)))

theorem firstq_upper_tail (hd : ∀ i, 0<d i) (q : ℕ) {t : ℝ} (ht : 0≤t)
    (hq : earlyMean d t < q) :
    (law d).real {x | q < (departed t x).card} ≤ earlyMean d t / ((q:ℝ)-earlyMean d t)^2 := by
  let _ := law_prob hd
  apply le_trans _ (real_concentration hd ht (sub_pos.mpr hq))
  apply measureReal_mono (h₂ := measure_ne_top _ _)
  intro x hx
  have hl : (q:ℝ) < (departed t x).card := by exact_mod_cast hx
  exact (sub_le_sub_right hl.le _).trans (le_abs_self _)

theorem firstq_lower_tail (hd : ∀ i, 0<d i) (q : ℕ) {t : ℝ} (ht : 0≤t)
    (hq : (q:ℝ) < earlyMean d t) :
    (law d).real {x | (departed t x).card < q} ≤ earlyMean d t / (earlyMean d t-q)^2 := by
  let _ := law_prob hd
  apply le_trans _ (real_concentration hd ht (sub_pos.mpr hq))
  apply measureReal_mono (h₂ := measure_ne_top _ _)
  intro x hx
  have hl : ((departed t x).card:ℝ) < q := by exact_mod_cast hx
  change earlyMean d t - q ≤ |((departed t x).card:ℝ) - earlyMean d t|
  rw [abs_sub_comm]
  exact (sub_le_sub_left hl.le _).trans (le_abs_self _)

theorem rank_integrable (hd : ∀ i, 0<d i) (q m : ℕ) :
    Integrable (rankPayoff q m d) (law d) :=
  selection_integrable hd d ((measurable_of_finite (topSet m d)).comp (measurable_aliveAfter q))

theorem time_integrable (hd : ∀ i, 0<d i) (t : ℝ) (m : ℕ) :
    Integrable (timePayoff t m d) (law d) :=
  selection_integrable hd d ((measurable_of_finite (topSet m d)).comp (measurable_aliveAt t))

theorem upper_transfer (hd : ∀ i, 0<d i) (q m : ℕ) (t : ℝ) :
    expected q m d ≤ (∫ x, timePayoff t m d x ∂law d) +
      (law d).real {x | q < (departed t x).card} * (∑ i, d i) := by
  let _ := law_prob hd
  let E := {x : Fin n → ℝ | q < (departed t x).card}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (measurable_departedCount t)
  have hp (x : Fin n → ℝ) : rankPayoff q m d x ≤
      timePayoff t m d x + E.indicator (fun _ => ∑ i, d i) x := by
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      have hl : rankPayoff q m d x ≤ ∑ i, d i := by
        apply Finset.sum_le_univ_sum_of_nonneg
        exact fun i => (hd i).le
      have hn : 0 ≤ timePayoff t m d x := Finset.sum_nonneg fun i _ => (hd i).le
      linarith
    · rw [Set.indicator_of_notMem hx,add_zero]
      exact top_mono m d (aliveAfter_subset (le_of_not_gt hx))
  have hi := (integrable_const (μ:=law d) (∑ i, d i)).indicator hE
  have h := integral_mono (rank_integrable hd q m) ((time_integrable hd t m).add hi) hp
  simp only [Pi.add_apply] at h
  rw [integral_add (time_integrable hd t m) hi,integral_indicator hE,setIntegral_const] at h
  exact h

/-- Any bounded lower witness for the deterministic-time payoff is also a lower
bound at rank q after paying at most its bound times the early-shortfall probability. -/
theorem lower_transfer (hd : ∀ i, 0<d i) (q m : ℕ) (t : ℝ) (Y : (Fin n → ℝ) → ℝ)
    (K : ℝ) (hY : Integrable Y (law d)) (hb : ∀ x, Y x ≤ K)
    (hlo : ∀ x, Y x ≤ timePayoff t m d x) :
    (∫ x, Y x ∂law d) ≤ expected q m d +
      (law d).real {x | (departed t x).card < q} * K := by
  let _ := law_prob hd
  let E := {x : Fin n → ℝ | (departed t x).card < q}
  have hE : MeasurableSet E := measurableSet_lt (measurable_departedCount t) measurable_const
  have hp (x : Fin n → ℝ) : Y x ≤ rankPayoff q m d x + E.indicator (fun _ => K) x := by
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      exact (hb x).trans (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => (hd i).le))
    · rw [Set.indicator_of_notMem hx,add_zero]
      exact (hlo x).trans (top_mono m d (aliveAt_subset (le_of_not_gt hx)))
  have hi := (integrable_const (μ:=law d) K).indicator hE
  have h := integral_mono hY ((rank_integrable hd q m).add hi) hp
  simp only [Pi.add_apply] at h
  rw [integral_add (rank_integrable hd q m) hi,integral_indicator hE,setIntegral_const] at h
  exact h

end
end FelixTreeClock
end

section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FelixTreeClock
noncomputable section

theorem exp_tail_measure {r t : ℝ} (hr : 0<r) (ht : 0≤t) :
    expMeasure r (Ioi t) = ENNReal.ofReal (Real.exp (-(r*t))) := by
  let _ := isProbabilityMeasure_expMeasure hr
  rw [← late_prob hr ht]
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

private theorem pdf_meas (r : ℝ) : Measurable (exponentialPDF r) :=
  ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal r)

private theorem tilt {r a t : ℝ} (hr : 0<r) (ha : 0≤a) (ht : 0≤t) :
    (∫⁻ x in Ioi t, ENNReal.ofReal (Real.exp (-(a*x))) ∂expMeasure r) =
      ENNReal.ofReal (r/(r+a)) * ENNReal.ofReal (Real.exp (-((r+a)*t))) := by
  have hR : 0<r+a := by linarith
  change (∫⁻ x in Ioi t, ENNReal.ofReal (Real.exp (-(a*x))) ∂volume.withDensity (exponentialPDF r)) = _
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ (pdf_meas _) (by fun_prop)
    measurableSet_Ioi, ← exp_tail_measure hR ht]
  change _ = ENNReal.ofReal (r/(r+a)) * (volume.withDensity (exponentialPDF (r+a))) (Ioi t)
  rw [withDensity_apply _ measurableSet_Ioi, ← lintegral_const_mul _ (pdf_meas _)]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx' : 0≤x := ht.trans (le_of_lt hx)
  simp only [Pi.mul_apply,exponentialPDF_of_nonneg hx',← ENNReal.ofReal_mul
    (mul_nonneg hr.le (Real.exp_pos _).le),← ENNReal.ofReal_mul (div_nonneg hr.le hR.le)]
  congr 1
  rw [mul_assoc,← Real.exp_add,← mul_assoc,div_mul_cancel₀ _ hR.ne']
  congr 2
  ring

/-- The event that all clocks exceed t and ring in the displayed order. -/
def ordered : (n : ℕ) → ℝ → (Fin n → ℝ) → Prop
  | 0, _, _ => True
  | n+1, t, x => t < x 0 ∧ ordered n (x 0) (fun j => x j.succ)

/-- Product of the sequential probabilities of drawing vertices in label order. -/
def orderProb : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞
  | 0, _ => 1
  | n+1, d => ENNReal.ofReal (d 0 / ∑ i, d i) * orderProb n (fun j => d j.succ)

private theorem meas_ordered (n : ℕ) :
    MeasurableSet {w : ℝ × (Fin n → ℝ) | ordered n w.1 w.2} := by
  induction n with
  | zero => simp [ordered]
  | succ n ih =>
    let f (w : ℝ × (Fin (n+1) → ℝ)) : ℝ × (Fin n → ℝ) := (w.2 0, fun j => w.2 j.succ)
    change MeasurableSet ({w : ℝ × (Fin (n+1) → ℝ) | w.1 < w.2 0} ∩
      f ⁻¹' {w : ℝ × (Fin n → ℝ) | ordered n w.1 w.2})
    exact (measurableSet_lt measurable_fst (by fun_prop)).inter (ih.preimage (by dsimp [f]; fun_prop))

/-- The strict order of independent exponential clocks has exactly the prefix-by-prefix
degree-proportional, without-replacement probabilities. -/
theorem ordered_probability (n : ℕ) (d : Fin n → ℝ) (hd : ∀ i, 0<d i) (t : ℝ) (ht : 0≤t) :
    law d {x | ordered n t x} = ENNReal.ofReal (Real.exp (-((∑ i, d i)*t))) * orderProb n d := by
  induction n generalizing t with
  | zero =>
    let _ := law_prob hd
    simp [ordered,orderProb]
  | succ n ih =>
    let b : Fin n → ℝ := fun j => d j.succ
    let r := d 0
    let a := ∑ j, b j
    have hb : ∀ j, 0<b j := fun j => hd j.succ
    let _ (i : Fin (n+1)) : IsProbabilityMeasure (expMeasure (d i)) := isProbabilityMeasure_expMeasure (hd i)
    let _ := law_prob hb
    let E := {w : ℝ × (Fin n → ℝ) | t < w.1 ∧ ordered n w.1 w.2}
    have hE : MeasurableSet E := (measurableSet_lt measurable_const measurable_fst).inter (meas_ordered n)
    have split : law d {x | ordered (n+1) t x} = ((expMeasure r).prod (law b)) E := by
      have hmap := measurePreserving_piFinSuccAbove (α:=fun _ : Fin (n+1) => ℝ)
        (fun i => expMeasure (d i)) 0
      have hpre := hmap.measure_preimage hE.nullMeasurableSet
      convert hpre using 1
      · congr 1
      · simp [r,b,law,Fin.zero_succAbove]
    rw [split,Measure.prod_apply hE]
    let g (y : ℝ) := ENNReal.ofReal (Real.exp (-(a*y))) * orderProb n b
    have hs (y : ℝ) : law b (Prod.mk y ⁻¹' E) = (Ioi t).indicator g y := by
      by_cases hy : t<y
      · have e : Prod.mk y ⁻¹' E = {x | ordered n y x} := by ext; simp [E,hy]
        rw [e,Set.indicator_of_mem (show y ∈ Ioi t from hy)]
        exact ih b hb y (ht.trans hy.le)
      · have e : Prod.mk y ⁻¹' E = ∅ := by ext; simp [E,hy]
        rw [e,measure_empty,Set.indicator_of_notMem (show y ∉ Ioi t from hy)]
    simp_rw [hs]
    rw [lintegral_indicator measurableSet_Ioi]
    change (∫⁻ y in Ioi t, ENNReal.ofReal (Real.exp (-(a*y))) * orderProb n b ∂expMeasure r) = _
    rw [lintegral_mul_const _ (by fun_prop),tilt (hd 0) (Finset.sum_nonneg fun j _ => (hb j).le) ht,
      orderProb,Fin.sum_univ_succ]
    ac_rfl

/-- For every candidate draw order e, its probability is the product of the
successive ratios of the next vertex degree to the remaining total degree. -/
theorem order_probability {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, 0<d i) (e : Equiv.Perm (Fin n)) :
    law d {x | ordered n 0 (fun j => x (e j))} = orderProb n (fun j => d (e j)) := by
  let _ (i : Fin n) : IsProbabilityMeasure (expMeasure (d i)) := isProbabilityMeasure_expMeasure (hd i)
  let b := fun j => d (e j)
  have he := (measurePreserving_piCongrLeft (α:=fun _ : Fin n => ℝ)
    (fun i => expMeasure (d i)) e).symm
  have hm : MeasurableSet {x : Fin n → ℝ | ordered n 0 x} :=
    (meas_ordered n).preimage (show Measurable (fun x : Fin n → ℝ => ((0:ℝ), x)) by fun_prop)
  have h := he.measure_preimage hm.nullMeasurableSet
  change law d {x | ordered n 0 (fun j => x (e j))} = law b {x | ordered n 0 x} at h
  rw [h,ordered_probability n b (fun i => hd (e i)) 0 le_rfl]
  simp [b]

end
end FelixTreeClock
end

section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FelixTreeClock
noncomputable section
variable {n : ℕ}

private theorem ae_different {d : Fin n → ℝ} (hd : ∀i,0<d i) {i j : Fin n} (hij : i≠j) :
    ∀ᵐ x ∂law d, x i ≠ x j := by
  let μ := fun i => expMeasure (d i)
  let _ (i : Fin n) : IsProbabilityMeasure (μ i) := isProbabilityMeasure_expMeasure (hd i)
  let _ : IsProbabilityMeasure (law d) := law_prob hd
  have hi : iIndepFun (fun (i:Fin n) (x:Fin n→ℝ) => x i) (law d) :=
    iIndepFun_pi (μ:=μ) (X:=fun _ => id) (fun _ => aemeasurable_id)
  have hj := (hi.indepFun hij).map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
  have hmap (k:Fin n) : (law d).map (fun x => x k) = μ k := (measurePreserving_eval μ k).map_eq
  rw [hmap,hmap] at hj
  have hD : MeasurableSet {z:ℝ×ℝ | z.1 ≠ z.2} := (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hP : ∀ᵐ z ∂(μ i).prod (μ j), z.1 ≠ z.2 := by
    apply (Measure.ae_prod_iff_ae_ae hD).2
    apply ae_of_all
    intro a
    let _ : NullSingletonClass (μ j) := by change NullSingletonClass (volume.withDensity _); infer_instance
    rw [ae_iff]
    have hs : {b : ℝ | ¬ (a,b).1 ≠ (a,b).2} = {a} := by ext b; simp [eq_comm]
    rw [hs,measure_singleton]
  rw [← hj] at hP
  exact (ae_map_iff (by fun_prop) hD).mp hP

private theorem ae_good {d : Fin n → ℝ} (hd : ∀i,0<d i) :
    ∀ᵐ x ∂law d, (∀ i, 0<x i) ∧ Function.Injective x := by
  let _ := law_prob hd
  have hp (i : Fin n) : ∀ᵐ x ∂law d, 0 < x i := by
    rw [ae_iff]
    change law d {x | ¬ 0<x i} = 0
    have e : {x : Fin n→ℝ | ¬ 0<x i} = (fun x => x i) ⁻¹' Iic 0 := by ext; simp
    rw [e, ← measureReal_eq_zero_iff, eval_real hd i measurableSet_Iic, early_prob (hd i) le_rfl]
    simp
  have hdif (i j : Fin n) : ∀ᵐ x ∂law d, x i=x j → i=j := by
    by_cases hij : i=j
    · exact ae_of_all _ (fun _ _ => hij)
    · filter_upwards [ae_different hd hij] with x hx using fun e => False.elim (hx e)
  filter_upwards [ae_all_iff.2 hp, ae_all_iff.2 (fun i => ae_all_iff.2 (hdif i))] with x h1 h2
  exact ⟨h1,fun {i j} => h2 i j⟩

private theorem ordered_iff (t : ℝ) (x : Fin n → ℝ) :
    ordered n t x ↔ (∀ i, t < x i) ∧ StrictMono x := by
  induction n generalizing t with
  | zero => exact ⟨fun _ => ⟨fun i => i.elim0,fun {i} => i.elim0⟩,fun _ => trivial⟩
  | succ n ih =>
    change (t<x 0 ∧ ordered n (x 0) (fun j => x j.succ)) ↔ _
    rw [ih]; constructor
    · rintro ⟨h0,ha,hm⟩
      refine ⟨Fin.cases h0 (fun j => h0.trans (ha j)),?_⟩
      intro i
      induction i using Fin.cases with
      | zero =>
        intro j
        induction j using Fin.cases with
        | zero => simp
        | succ j => exact fun _ => ha j
      | succ i =>
        intro j
        induction j using Fin.cases with
        | zero => simp
        | succ j => exact fun h => hm ((Fin.succ_lt_succ_iff).mp h)
    · rintro ⟨h,hm⟩
      exact ⟨h 0,fun i => hm (Fin.succ_pos i),hm.comp Fin.strictMono_succ⟩

private theorem rank_of_sorted {e : Equiv.Perm (Fin n)} {x : Fin n→ℝ}
    (hs : StrictMono (fun i => x (e i))) (i : Fin n) : rank x (e i) = i.val := by
  classical
  have hf : Finset.univ.filter (before x · (e i)) = (Finset.Iio i).map e.toEmbedding := by
    ext j
    obtain ⟨k,rfl⟩ := e.surjective j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map_equiv,Equiv.symm_apply_apply,Finset.mem_Iio]
    constructor
    · rintro (h|⟨h,h'⟩)
      · exact hs.lt_iff_lt.mp h
      · have he : k=i := hs.injective h
        subst k
        exact False.elim ((lt_irrefl _) h')
    · exact fun h => Or.inl (hs h)
  simp [rank,hf]

private theorem sorted_of_rank {e : Equiv.Perm (Fin n)} {x : Fin n→ℝ} (hinj : Function.Injective x)
    (hr : ∀i, rank x (e i)=i.val) : StrictMono (fun i => x (e i)) := by
  intro i j hij
  have hne : x (e i) ≠ x (e j) := fun h => hij.ne (e.injective (hinj h))
  by_contra! h
  have hcard : rank x (e j) ≤ rank x (e i) := by
    apply Finset.card_le_card
    intro k hk
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,Or.inl ?_⟩
    rcases (Finset.mem_filter.mp hk).2 with h'|⟨h',_⟩
    · exact h'.trans (lt_of_le_of_ne h hne.symm)
    · exact h'.trans_lt (lt_of_le_of_ne h hne.symm)
  rw [hr,hr] at hcard
  exact (Nat.not_le_of_lt hij) hcard

/-- The rank permutation used for the payoff has exactly the sequential size-biased law. -/
theorem rank_probability {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, 0<d i) (e : Equiv.Perm (Fin n)) :
    law d {x | ∀ i, rank x (e i) = i.val} = orderProb n (fun j => d (e j)) := by
  rw [← order_probability d hd e]
  apply measure_congr
  filter_upwards [ae_good hd] with x hx
  apply propext
  change (∀i, rank x (e i) = i.val) ↔ ordered n 0 (fun j => x (e j))
  rw [ordered_iff]
  exact ⟨fun h => ⟨fun i => hx.1 (e i),sorted_of_rank hx.2 h⟩,fun h => rank_of_sorted h.2⟩

end
end FelixTreeClock
end

section
namespace FelixTree
variable {n : ℕ}

/-- Among n vertices, the first k have degree d, the next r have degree two,
and the remaining vertices are leaves. -/
def degree (k d r : ℕ) (i : Fin n) : ℕ :=
  if i.val < k then d else if i.val < k+r then 2 else 1

def remainder (n k d : ℕ) := n - 2 - k * (d-1)

def high (n k : ℕ) : Finset (Fin n) := Finset.univ.filter (·.val < k)

@[simp] theorem mem_high {k : ℕ} {i : Fin n} : i ∈ high n k ↔ i.val<k := by simp [high]

theorem high_degree {k d r : ℕ} {i : Fin n} (hi : i ∈ high n k) : degree k d r i = d := by
  simp [degree,mem_high.mp hi]

theorem low_degree {k d r : ℕ} {i : Fin n} (hi : i ∉ high n k) :
    degree k d r i = 1 ∨ degree k d r i = 2 := by
  have h : ¬i.val<k := fun z => hi (mem_high.mpr z)
  by_cases hr : i.val<k+r <;> simp [degree,h,hr]

theorem degree_pos {k d r : ℕ} (hd : 0<d) (i : Fin n) : 0 < degree k d r i := by
  unfold degree
  split <;> (try split) <;> omega

private theorem sum_prefix {M : Type*} [AddCommMonoid M] (k r n : ℕ) (hkr : k+r≤n)
    (a b c : M) :
    (∑ i ∈ Finset.range n, if i<k then a else if i<k+r then b else c) =
      k • a + r • b + (n-k-r) • c := by
  have hn : n=(k+r)+(n-k-r) := by omega
  conv_lhs => rw [hn, Finset.sum_range_add, Finset.sum_range_add]
  calc
    _ = ((∑ _i ∈ Finset.range k, a) + ∑ _i ∈ Finset.range r, b) +
          ∑ _i ∈ Finset.range (n-k-r), c := by
      congr 1
      · congr 1
        · apply Finset.sum_congr rfl
          intro i hi
          exact if_pos (Finset.mem_range.mp hi)
        · apply Finset.sum_congr rfl
          intro i hi
          have h := Finset.mem_range.mp hi
          simp [show ¬k+i<k by omega, show k+i<k+r by omega]
      · apply Finset.sum_congr rfl
        intro i _
        simp [show ¬k+r+i<k by omega,show ¬k+r+i<k+r by omega]
    _ = _ := by simp

theorem sum_degree_map {M : Type*} [AddCommMonoid M] (k d r : ℕ)
    (hkr : k+r≤n) (f : ℕ → M) :
    (∑ i : Fin n, f (degree k d r i)) =
      k • f d + r • f 2 + (n-k-r) • f 1 := by
  have h := sum_prefix k r n hkr (f d) (f 2) (f 1)
  rw [← Fin.sum_univ_eq_sum_range] at h
  simpa only [degree,apply_ite f] using h

theorem high_card (k : ℕ) (hk : k≤n) : (high n k).card=k := by
  have h := sum_prefix k 0 n (by omega) (1:ℕ) 0 0
  rw [← Fin.sum_univ_eq_sum_range] at h
  rw [high, Finset.card_filter]
  simpa only [Nat.add_zero, ite_self, zero_smul, smul_eq_mul, mul_one, mul_zero, add_zero] using h

theorem remainder_fits {n k d : ℕ} (hk : k≤n)
    (hbudget : n-2≤k*(d-1)+(n-k)) : k + remainder n k d ≤ n := by
  unfold remainder
  omega

theorem degree_sum {k d : ℕ} (hn : 2≤n) (hk : k≤n) (hd : 1≤d)
    (hlo : k*(d-1)≤n-2) (hhi : n-2≤k*(d-1)+(n-k)) :
    (∑ i : Fin n, degree k d (remainder n k d) i) = 2*n-2 := by
  have hr := remainder_fits hk hhi
  have h := sum_degree_map k d _ hr id
  simp only [id_eq,smul_eq_mul,mul_one] at h
  rw [h]
  have hd' : d=(d-1)+1 := by omega
  conv_lhs => lhs; lhs; rhs; rw [hd']
  rw [Nat.mul_add, Nat.mul_one]
  unfold remainder at *
  omega

end FelixTree
end

section
open MeasureTheory ProbabilityTheory Set
open FelixTreeClock

namespace FelixTree
noncomputable section
variable {n : ℕ}

abbrev rate (k d r : ℕ) (i : Fin n) : ℝ := degree k d r i

theorem rate_pos {k d r : ℕ} (hd : 0<d) (i : Fin n) : 0 < rate k d r i :=
  Nat.cast_pos.mpr (degree_pos hd i)

theorem clock_mean_three {k d r : ℕ} (hd : 0<d) (hr : k+r≤n) {t : ℝ} (ht : 0≤t) :
    mean (rate (n:=n) k d r) (fun _ => Iic t) =
      k*(1-Real.exp (-(d*t))) + r*(1-Real.exp (-(2*t))) +
        ((n-k-r:ℕ):ℝ)*(1-Real.exp (-t)) := by
  unfold mean
  simp_rw [early_prob (rate_pos hd _) ht]
  simpa only [rate,Nat.cast_ofNat, Nat.cast_one,one_mul,nsmul_eq_mul] using
    sum_degree_map k d r hr (fun a : ℕ => 1-Real.exp (-((a:ℝ)*t)))

def highLate (n k : ℕ) (t : ℝ) (i : Fin n) : Set ℝ := if i∈high n k then Ioi t else ∅

theorem meas_highLate (k : ℕ) (t : ℝ) (i : Fin n) : MeasurableSet (highLate n k t i) := by
  by_cases hi : i∈high n k <;> simp [highLate,hi]

theorem clock_mean_high {k d r : ℕ} (hd : 0<d) (hk : k≤n) {t : ℝ} (ht : 0≤t) :
    mean (rate (n:=n) k d r) (highLate n k t) = k * Real.exp (-(d*t)) := by
  classical
  unfold mean
  calc
    _ = ∑ i : Fin n, if i∈high n k then Real.exp (-(d*t)) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ high n k
      · rw [highLate,if_pos hi,if_pos hi,late_prob (rate_pos hd _) ht]
        rw [rate,high_degree hi]
      · simp [highLate,hi]
    _ = _ := by rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const, high_card k hk,nsmul_eq_mul]

private theorem early_error {x : ℝ} (hx : 0≤x) :
    0 ≤ x-(1-Real.exp (-x)) ∧ x-(1-Real.exp (-x)) ≤ x^2 := by
  constructor
  · linarith [Real.add_one_le_exp (-x)]
  · have he : Real.exp (-x) ≤ 1/(1+x) := by
      rw [Real.exp_neg,one_div]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp x])
    have hz : 1/(1+x) ≤ 1-x+x^2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [pow_nonneg hx 3]
    linarith

theorem clock_mean_error {k d : ℕ} (hn : 2≤n) (hk : k≤n) (hd : 1≤d)
    (hlo : k*(d-1)≤n-2) (hhi : n-2≤k*(d-1)+(n-k)) {t : ℝ} (ht : 0≤t) :
    let Q := mean (rate (n:=n) k d (remainder n k d)) (fun _ => Iic t)
    let low := 2*(n:ℝ)-2-(k:ℝ)*d
    |Q-(k*(1-Real.exp (-(d*t)))+t*low)| ≤ 2*t^2*low := by
  dsimp only
  let r := remainder n k d
  let s := n-k-r
  have hkr : k+r≤n := remainder_fits hk hhi
  have sumNat : k*d+r*2+s = 2*n-2 := by
    have h := sum_degree_map k d r hkr id
    simp only [id_eq,smul_eq_mul,mul_one] at h
    exact h.symm.trans (degree_sum hn hk hd hlo hhi)
  have hlow : 2*(n:ℝ)-2-(k:ℝ)*d = r*2+s := by
    have h' : (k:ℝ)*d+r*2+s+2 = 2*n := by
      exact_mod_cast (show k*d+r*2+s+2=2*n by omega)
    linarith
  rw [clock_mean_three (by omega) hkr ht,hlow]
  change |(k:ℝ)*_+(r:ℝ)*(1-Real.exp (-(2*t))) + (s:ℝ)*(1-Real.exp (-t)) -
    ((k:ℝ)*_+t*((r:ℝ)*2+s))| ≤ _
  have h₁ := early_error ht
  have h₂ := early_error (show 0≤2*t by positivity)
  have hr : 0≤(r:ℝ) := by positivity
  have hs : 0≤(s:ℝ) := by positivity
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg hr (sub_nonneg.mpr h₂.2), mul_nonneg hs (sub_nonneg.mpr h₁.2),
      mul_nonneg hs (sq_nonneg t)]
  · nlinarith [mul_nonneg hr h₂.1, mul_nonneg hs h₁.1, mul_nonneg hs (sq_nonneg t),
      mul_nonneg hr (sq_nonneg t)]

private theorem at_least_high {m k d r : ℕ} (S : Finset (Fin n)) {a : ℝ}
    (ha : a≤ m) (hs : a ≤ ((high n k ∩ S).card:ℝ)) :
    (d:ℝ)*a ≤ ∑ i ∈ topSet m (rate k d r) S, rate k d r i := by
  let z := min m (high n k ∩ S).card
  obtain ⟨A,hA,hz⟩ := Finset.exists_subset_card_eq (min_le_right m (high n k ∩ S).card)
  have hm : A ∈ allowed m S := by
    have hS := hA.trans (Finset.inter_subset_right)
    simpa [allowed,hz] using hS
  have he : ∑ i ∈ A, rate k d r i = (z:ℝ)*d := by
    calc
      _ = ∑ _i ∈ A,(d:ℝ) := Finset.sum_congr rfl fun i hi => by
        rw [rate,high_degree (Finset.mem_inter.mp (hA hi)).1]
      _ = _ := by simp [z,hz]
  have h := (topSet_spec m (rate k d r) S).2 A hm
  rw [he] at h
  apply le_trans _ h
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  simpa [z] using le_min ha hs

private theorem measurable_count {s : Fin n → Set ℝ} (hs : ∀ i, MeasurableSet (s i)) :
    Measurable (countIn s) := by
  unfold countIn
  exact Finset.measurable_fun_sum _ fun i _ =>
    (measurable_const.indicator (hs i)).comp (measurable_pi_apply i)

private theorem bad_count {D : Fin n → ℝ} (hD : ∀ i,0<D i)
    {s : Fin n → Set ℝ} (hs : ∀ i,MeasurableSet (s i)) {a : ℝ} (ha : a< mean D s) :
    (law D).real {x | countIn s x < a} ≤ mean D s / (mean D s-a)^2 := by
  let _ := law_prob hD
  have hm : 0≤ mean D s := Finset.sum_nonneg (fun _ _ => measureReal_nonneg)
  have hc := concentration hD hs (sub_pos.mpr ha)
  have hsub : {x | countIn s x < a} ⊆
      {x | mean D s-a ≤ |countIn s x-mean D s|} := by
    intro x hx
    exact le_trans (by dsimp at hx ⊢; linarith : mean D s-a ≤ -(countIn s x-mean D s))
      (neg_le_abs _)
  have hb := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) ((measure_mono hsub).trans hc)
  rwa [ENNReal.toReal_ofReal (div_nonneg hm (sq_nonneg _))] at hb

private theorem cast_high_at (k : ℕ) (t : ℝ) (x : Fin n → ℝ) :
    ((high n k ∩ aliveAt t x).card : ℝ) = countIn (highLate n k t) x := by
  classical
  change ((high n k ∩ aliveAt t x).card : ℝ) = ∑ i : Fin n, _
  calc
    _ = ∑ i : Fin n, if i ∈ high n k ∩ aliveAt t x then (1:ℝ) else 0 := by
      rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
      simp
    _ = _ := Finset.sum_congr rfl fun i _ => by
      by_cases hi : i ∈ high n k <;> by_cases ht : t<x i <;>
        simp [highLate,Set.indicator,hi,ht,aliveAt,Finset.mem_inter]

private theorem rank_integrable {D : Fin n → ℝ} (hD : ∀ i,0<D i) (q m : ℕ) :
    Integrable (rankPayoff q m D) (law D) :=
  selection_integrable hD D ((measurable_of_finite (topSet m D)).comp (measurable_aliveAfter q))

/-- A simultaneous one-sided Chebyshev bound on early draws and the number of
surviving high-degree vertices gives a finite lower bound for the rank payoff. -/
theorem expected_lower_clock {k d r q m : ℕ} (hd : 0<d) {t a : ℝ}
    (ha₀ : 0≤a) (ham : a≤ m)
    (hq : (q:ℝ)< mean (rate (n:=n) k d r) (fun _ => Iic t))
    (ha : a< mean (rate (n:=n) k d r) (highLate n k t)) :
    let Q := mean (rate (n:=n) k d r) (fun _ => Iic t)
    let H := mean (rate (n:=n) k d r) (highLate n k t)
    (d:ℝ)*a*(1-Q/(Q-q)^2-H/(H-a)^2) ≤ expected q m (rate (n:=n) k d r) := by
  let D := rate (n:=n) k d r
  have hD : ∀ i, 0<D i := rate_pos hd
  let _ := law_prob hD
  let A := {x | countIn (fun _ : Fin n => Iic t) x < (q:ℝ)}
  let B := {x | countIn (highLate n k t) x < a}
  have hA : MeasurableSet A := measurableSet_lt (measurable_count fun _ => measurableSet_Iic) measurable_const
  have hB : MeasurableSet B := measurableSet_lt (measurable_count (meas_highLate k t)) measurable_const
  let good := (A ∪ B)ᶜ
  have hg : MeasurableSet good := (hA.union hB).compl
  have hprob := measureReal_union_le (μ:=law D) A B
  have hbadA := bad_count hD (fun _ => measurableSet_Iic) hq
  have hbadB := bad_count hD (meas_highLate k t) ha
  have hmeasure : 1-mean D (fun _ => Iic t)/(mean D (fun _ => Iic t)-q)^2 -
      mean D (highLate n k t)/(mean D (highLate n k t)-a)^2 ≤ (law D).real good := by
    rw [show good=(A∪B)ᶜ from rfl,measureReal_compl (hA.union hB),probReal_univ]
    change (law D).real A ≤ _ at hbadA
    change (law D).real B ≤ _ at hbadB
    linarith
  have hpoint (x : Fin n → ℝ) : good.indicator (fun _ => (d:ℝ)*a) x ≤ rankPayoff q m D x := by
    by_cases hx : x ∈ good
    · rw [Set.indicator_of_mem hx]
      have hx' : x ∉ A ∧ x ∉ B := by simpa [good] using hx
      have hq' : (q:ℝ) ≤ countIn (fun _ : Fin n => Iic t) x := le_of_not_gt hx'.1
      rw [← cast_departed] at hq'
      have hab := aliveAt_subset (show q≤(departed t x).card by exact_mod_cast hq')
      apply at_least_high _ ham
      have hs : a≤countIn (highLate n k t) x := le_of_not_gt hx'.2
      rw [← cast_high_at] at hs
      exact hs.trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter_left hab)))
    · rw [Set.indicator_of_notMem hx]
      exact Finset.sum_nonneg (fun i _ => (hD i).le)
  have hint := integral_mono ((integrable_const _).indicator hg) (rank_integrable hD q m) hpoint
  rw [integral_indicator_const _ hg,smul_eq_mul,mul_comm] at hint
  exact (mul_le_mul_of_nonneg_left hmeasure (mul_nonneg (Nat.cast_nonneg _) ha₀)).trans hint

/-- Deleting at most q vertices from k marked vertices leaves at least m
whenever m+q≤k. The inequality holds pointwise for every clock outcome. -/
theorem rank_lower_small {k d r q m : ℕ} (hk : k≤n) (hm : m+q≤k) (x : Fin n → ℝ) :
    (d:ℝ)*m ≤ rankPayoff q m (rate (n:=n) k d r) x := by
  apply at_least_high _ le_rfl
  apply Nat.cast_le.mpr
  have hdel : (high n k \ aliveAfter q x).card ≤ (Finset.range q).card := by
    apply Finset.card_le_card_of_injOn (rank x)
    · intro i hi
      have hi' := (Finset.mem_sdiff.mp hi).2
      simpa [aliveAfter] using hi'
    · intro i _ j _ he
      apply (rankEquiv x).injective
      exact Fin.ext he
  rw [Finset.card_range] at hdel
  have hcount := Finset.card_sdiff_add_card_inter (high n k) (aliveAfter q x)
  rw [high_card k hk] at hcount
  omega

theorem expected_lower_small {k d r q m : ℕ} (hd : 0<d) (hk : k≤n) (hm : m+q≤k) :
    (d:ℝ)*m ≤ expected q m (rate (n:=n) k d r) := by
  let _ := law_prob (rate_pos (n:=n) (k:=k) (r:=r) hd)
  have h := integral_mono (integrable_const ((d:ℝ)*m)) (rank_integrable (rate_pos hd) q m)
    (rank_lower_small (r:=r) hk hm)
  simpa [expected] using h

end
end FelixTree
end

section
open Real Finset Set
open scoped BigOperators
noncomputable section
namespace FelixTree

def phi (v : ℝ) : ℝ := (1 - exp (-v)) / v

theorem phi_mem {v : ℝ} (hv : 0 < v) : phi v ∈ Set.Icc 0 1 := by
  constructor
  · exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) hv.le
  · apply (div_le_iff₀ hv).mpr
    linarith [Real.add_one_le_exp (-v)]

private theorem eh_ident {r v : ℝ} (hv : 0 < v) :
    h r v = exp v * (1 - phi v) + r/v := by
  unfold h phi
  field_simp [hv.ne']
  rw [exp_neg]
  field_simp
  ring

/-- Two linear moment constraints on selected excess imply a single scalar bound. -/
theorem two_moments {ι : Type*} [Fintype ι] (u v : ι → ℝ)
    {r : ℝ} (hr : 0 < r) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 < v i)
    (hs : 0 < ∑ i, u i)
    (h₁ : ∑ i, u i * exp (v i) ≤ 1)
    (h₂ : ∑ i, u i * h r (v i) ≤ 2) :
    ∃ x : ℝ, 0 < x ∧ ∑ i, u i ≤ objective r x := by
  let a := ∑ i, u i
  have ha : 0 < a := hs
  let w := fun i => (a⁻¹) * u i
  have hw (i) : 0 ≤ w i := mul_nonneg (inv_nonneg.mpr ha.le) (hu i)
  have hsum : ∑ i, w i = 1 := by simp [w,← Finset.mul_sum,show ∑ i, u i = a from rfl,ha.ne']
  let x := ∑ i, w i * v i
  have hx : 0 < x := by
    have hs' : 0 < ∑ i, w i := by rw [hsum]; norm_num
    obtain ⟨j,_,hj⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => hw i)).1 hs' 
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hw i) (hv i).le)
      ⟨j,Finset.mem_univ j,mul_pos hj (hv j)⟩
  have help (g : ℝ → ℝ) : ∑ i, w i * g (v i) = a⁻¹ * ∑ i, u i * g (v i) := by
    simp only [w,mul_assoc,Finset.mul_sum]
  have hp : exp x ≤ a⁻¹ * ∑ i, u i * exp (v i) := by
    rw [← help]
    apply convexOn_exp.map_sum_le (fun i _ => hw i) hsum
    exact fun _ _ => mem_univ _
  have hh : h r x ≤ a⁻¹ * ∑ i, u i * h r (v i) := by
    rw [← help]
    exact h_jensen hr (fun i _ => hw i) hsum (fun i _ => hv i)
  refine ⟨x,hx,le_min ?_ ?_⟩
  · rw [exp_neg,← one_div]
    apply (le_div_iff₀ (exp_pos _)).mpr
    have hz := mul_le_mul_of_nonneg_left hp ha.le
    rw [← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul] at hz
    exact hz.trans h₁
  · apply (le_div_iff₀ (h_pos hr hx)).mpr
    have hz := mul_le_mul_of_nonneg_left hh ha.le
    rw [← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul] at hz
    exact hz.trans h₂

/-- Fractional top-m selection at time t, in units of the total vertex count. -/
theorem variational_upper {ι : Type*} [Fintype ι] (a p v : ι → ℝ)
    {r s : ℝ} (hr : 0 < r) (ha : ∀ i, 0 ≤ a i) (hp : ∀ i, 0 ≤ p i) (hv : ∀ i, 0 < v i)
    (hMass : ∑ i, a i ≤ 1) (hClock : ∀ i, p i ≤ exp (-(v i)))
    (hDist : s + ∑ i, a i * (1-phi (v i)) ≤ 2)
    (hCount : r * (∑ i, a i * p i / v i) ≤ s) :
    (∑ i, a i * p i) = 0 ∨ ∃ x : ℝ, 0 < x ∧ (∑ i, a i*p i) ≤ objective r x := by
  let u := fun i => a i*p i
  have hu (i) : 0 ≤ u i := mul_nonneg (ha i) (hp i)
  rcases (Finset.sum_nonneg (s := univ) (fun i _ => hu i)).eq_or_lt with hzero|hpos
  · exact Or.inl hzero.symm
  right
  have hcap (i) : u i * exp (v i) ≤ a i := by
    have hb := mul_le_mul_of_nonneg_right (hClock i) (exp_pos (v i)).le
    rw [← exp_add,neg_add_cancel,exp_zero] at hb
    simpa [u,mul_assoc] using mul_le_mul_of_nonneg_left hb (ha i)
  apply two_moments u v hr hu hv hpos ((sum_le_sum (fun i _ => hcap i)).trans hMass)
  have hB : ∑ i, (u i*exp (v i))*(1-phi (v i)) ≤ ∑ i, a i*(1-phi (v i)) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hcap i) (sub_nonneg.mpr (phi_mem (hv i)).2)
  have hex : (∑ i, u i*h r (v i)) =
      (∑ i, (u i*exp (v i))*(1-phi (v i))) + r * (∑ i, u i/v i) := by
    rw [Finset.mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [eh_ident (hv i)]
    ring
  rw [hex]
  exact (add_le_add hB hCount).trans (by linarith)
end FelixTree
end

section
open Finset Real
open scoped BigOperators
noncomputable section
namespace FelixTree

/-- The expected number of expired clocks by the deterministic time t. -/
def arrivals {n : ℕ} (d : Fin n → ℝ) (t : ℝ) : ℝ := ∑ i, (1-Real.exp (-(t*d i)))

theorem phi_cancel {x : ℝ} (hx : 0 < x) : x * phi x = 1 - Real.exp (-x) := by
  unfold phi
  field_simp [hx.ne']

/-- The Jensen reduction at the degrees of an actual n-vertex tree. -/
theorem fixed_budget {n : ℕ} {t m : ℝ} (hn : 0 < n) (ht : 0 < t) (hm : 0 < m)
    (d p : Fin n → ℝ) (hd : ∀ i, 1 ≤ d i) (hdeg : ∑ i, d i ≤ 2*(n:ℝ))
    (hp : ∀ i, 0 ≤ p i) (hc : ∀ i, p i ≤ exp (-(t*d i))) (hmass : ∑ i, p i ≤ m) :
    (∑ i, ((d i-1)/(n:ℝ))*p i) = 0 ∨
    ∃ x : ℝ, 0 < x ∧ (∑ i, ((d i-1)/(n:ℝ))*p i) ≤ objective (arrivals d t / m) x := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hd' (i) : 0 < d i := zero_lt_one.trans_le (hd i)
  have hv (i) : 0 < t*d i := mul_pos ht (hd' i)
  have hnt : 0 < (n:ℝ)*t := mul_pos hn' ht
  let a := fun i => (d i-1)/(n:ℝ)
  have ha (i) : 0 ≤ a i := div_nonneg (sub_nonneg.mpr (hd i)) hn'.le
  have has : ∑ i, a i ≤ 1 := by
    change ∑ i, (d i - 1) / (n:ℝ) ≤ _
    rw [← sum_div,sum_sub_distrib]
    simp only [sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    apply (div_le_iff₀ hn').mpr; linarith
  have hq : 0 < arrivals d t := by
    unfold arrivals
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    exact Finset.sum_pos (fun i _ => sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (hv i)))) univ_nonempty
  apply variational_upper a p (fun i => t*d i) (s := arrivals d t / ((n:ℝ)*t)) (div_pos hq hm) ha hp hv has hc
  · have hs : (∑ i, (1/(n:ℝ)+a i)*phi (t*d i)) = arrivals d t/((n:ℝ)*t) := by
      unfold arrivals
      rw [Finset.sum_div]
      apply sum_congr rfl
      intro i _
      rw [← phi_cancel (hv i)]
      dsimp [a]
      field_simp
      ring
    have hphi : (∑ i, (1/(n:ℝ))*phi (t*d i)) ≤ 1 := by
      calc
        _ ≤ ∑ _i : Fin n, (1/(n:ℝ)) := sum_le_sum (fun i _ =>
          by simpa using mul_le_mul_of_nonneg_left (phi_mem (hv i)).2 (by positivity : 0 ≤ 1/(n:ℝ)))
        _ = 1 := by simp [hn'.ne']
    rw [← hs,← Finset.sum_add_distrib]
    calc
      _ = (∑ i, (1/(n:ℝ))*phi (t*d i)) + ∑ i, a i := by
        rw [← sum_add_distrib]
        apply sum_congr rfl; intro i _; ring
      _ ≤ 2 := by linarith
  · have hsum : (∑ i, a i*p i/(t*d i)) ≤ m / ((n:ℝ)*t) := by
      rw [← mul_one m]
      calc
        _ ≤ ∑ i, p i / ((n:ℝ)*t) := by
          apply sum_le_sum; intro i _
          apply (div_le_div_iff₀ (hv i) hnt).mpr
          dsimp [a]
          field_simp
          nlinarith [mul_nonneg (hp i) ht.le]
        _ ≤ m*1/((n:ℝ)*t) := by simpa [← sum_div] using div_le_div_of_nonneg_right hmass hnt.le
    refine (mul_le_mul_of_nonneg_left hsum (div_pos hq hm).le).trans_eq ?_
    field_simp
end FelixTree
end

section
open MeasureTheory Finset Real Set
noncomputable section
namespace FelixTree
open FelixTreeClock

theorem arrivals_pos {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) {d : Fin n → ℝ}
    (hd : ∀ i, 0 < d i) : 0 < arrivals d t := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact Finset.sum_pos (fun i _ => sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos ht (hd i))))) univ_nonempty

theorem time_exists {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 1 ≤ d i) {q : ℝ}
    (hq : 0 < q) (hhalf : q ≤ (n:ℝ)/2) : ∃ t : ℝ, 0 < t ∧ arrivals d t = q := by
  have hzero : arrivals d 0 = 0 := by simp [arrivals]
  have hone : q ≤ arrivals d 1 := by
    have he : exp (-1) ≤ 1/2 := by
      rw [exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])
    have hb (i : Fin n) : (1/2:ℝ) ≤ 1-exp (-(1*d i)) := by
      have hi : -(1*d i) ≤ -1 := by linarith [hd i]
      linarith [(exp_le_exp.mpr hi).trans he]
    exact hhalf.trans (by simpa [arrivals,div_eq_mul_inv] using sum_le_sum (fun (i : Fin n) (_ : i ∈ Finset.univ) => hb i))
  have hc : Continuous (arrivals d) := by unfold arrivals; fun_prop
  obtain ⟨t,ht,hval⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hc.continuousOn
    (show q ∈ Set.Icc (arrivals d 0) (arrivals d 1) from ⟨hzero.trans_le hq.le,hone⟩)
  refine ⟨t,lt_of_le_of_ne ht.1 ?_,hval⟩
  rintro rfl
  linarith

theorem time_upper {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {d : Fin n → ℝ}
    (hd : ∀ i, 1 ≤ d i) (hdeg : ∑ i, d i ≤ 2*(n:ℝ)) {t : ℝ} (ht : 0 < t) :
    (∫ x, timePayoff t m d x ∂law d) ≤ m+(n:ℝ)*sharpF (arrivals d t / m) := by
  have hd' (i) := zero_lt_one.trans_le (hd i)
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hr := div_pos (arrivals_pos hn ht hd') hm'
  obtain ⟨p,hp,hc,he⟩ := time_selection hd' ht.le m
  have hb := fixed_budget hn ht hm' d p hd hdeg (fun i => (hp i).1)
    (fun i => by simpa [mul_comm t] using (hp i).2) hc
  have hu : (∑ i, ((d i-1)/(n:ℝ))*p i) ≤ sharpF (arrivals d t / m) := by
    rcases hb with hz|⟨x,hx,hu⟩
    · rw [hz]; exact (sharp_pos hr).le
    · exact hu.trans ((sharp_optimal hr).2 x hx)
  have hint : ((n:ℝ) * ∑ i, ((d i-1)/n)*p i) + (∑ i, p i) = ∑ i, p i*d i := by
    rw [Finset.mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by field_simp [Nat.cast_ne_zero.mpr hn.ne']; ring
  rw [he,← hint]
  linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n)]
end FelixTree
end

section
open Finset Real MeasureTheory
open scoped BigOperators
noncomputable section
namespace FelixTree
open FelixTreeClock

theorem degree_sum_le {n : ℕ} {d : Fin n → ℕ} (h : treeDegrees n d) :
    ∑ i, (d i:ℝ) ≤ 2*(n:ℝ) := by
  exact_mod_cast h.2.le.trans (Nat.sub_le _ _)

theorem exp_upper_quant {n q m : ℕ} (hq : 0 < q) (hm : 0 < m) (hqhalf : 2*q ≤ n)
    {ε : ℝ} (hε : 0 < ε) (he1 : ε < 1) (d : Fin n → ℕ) (hdeg : treeDegrees n d) :
    expected q m (fun i => (d i:ℝ)) ≤ m + n * sharpF ((1-ε)*q/m) + 2*n/(ε^2*q) := by
  let g := fun i => (d i:ℝ)
  have hd (i) : 1 ≤ g i := by
    change (1:ℝ) ≤ (d i:ℝ)
    exact_mod_cast (show 1 ≤ d i from hdeg.1 i)
  have hdp (i) : 0 < g i := zero_lt_one.trans_le (hd i)
  have hgs : ∑ i, g i ≤ 2*(n:ℝ) := degree_sum_le hdeg
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hqhalf' : 2*(q:ℝ) ≤ n := by exact_mod_cast hqhalf
  obtain ⟨t,ht,htq⟩ := time_exists hd (mul_pos (sub_pos.mpr he1) hq') (by nlinarith)
  have hEq : earlyMean g t = (1-ε)*q := by simpa [earlyMean,arrivals,mul_comm] using htq
  have heq_lt : earlyMean g t < q := by rw [hEq]; nlinarith
  have hc := firstq_upper_tail hdp q ht.le heq_lt
  rw [hEq] at hc
  have ht0 := time_upper (n := n) (m := m) (by omega) hm hd hgs ht
  rw [htq] at ht0
  have he := upper_transfer hdp q m t
  refine he.trans (add_le_add ht0 ?_)
  have hp := measureReal_nonneg (μ:=law g) (s:={x | q < (departed t x).card})
  have hx := mul_le_mul_of_nonneg_left hgs hp
  refine hx.trans ((mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2*(n:ℝ))).trans ?_)
  rw [show (q:ℝ)-(1-ε)*q = ε*q by ring]
  have hs : (1-ε)*(q:ℝ)/(ε*q)^2 * (2*n) = (1-ε)*(2*n/(ε^2*q)) := by
    field_simp
  rw [hs]
  exact mul_le_of_le_one_left (by positivity) (by linarith)

theorem opt_upper_quant {n q m : ℕ} (hq : 0 < q) (hm : 0 < m) (hqhalf : 2*q ≤ n)
    {ε : ℝ} (hε : 0 < ε) (he1 : ε < 1) :
    optimum n q m ≤ m + n*sharpF ((1-ε)*q/m) + 2*n/(ε^2*q) := by
  unfold optimum
  apply csSup_le (Set.insert_nonempty _ _)
  intro z hz
  rcases Set.mem_insert_iff.mp hz with rfl|⟨d,hdeg,rfl⟩
  · have hf := (sharp_pos (show 0 < (1-ε)*(q:ℝ)/m from by
      exact div_pos (mul_pos (sub_pos.mpr he1) (by positivity)) (by positivity))).le
    positivity
  · exact exp_upper_quant hq hm hqhalf hε he1 d hdeg
end FelixTree
end

section
open Filter Real
open scoped Topology
noncomputable section
namespace FelixTree

theorem normalized_upper {n q m : ℕ} (hq : 0 < q) (hm : 0 < m) (hqhalf : 2*q ≤ n)
    {ε : ℝ} (hε : 0 < ε) (he1 : ε < 1) :
    optimum n q m / ((n:ℝ)*sharpF ((q:ℝ)/m)) ≤
      1/(1-ε) + exp 1 * (((m:ℝ)/n + (q:ℝ)/n) + 2/ε^2*(1/(q:ℝ)+1/(m:ℝ))) := by
  have hn : 0 < n := by omega
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  let l := (q:ℝ)/m
  have hl : 0 < l := div_pos hq' hm'
  have hf := sharp_pos hl
  have hd := sub_pos.mpr he1
  have hs : 1 ≤ (1-ε)⁻¹ := by rw [le_inv_comm₀ (by norm_num) hd]; simpa using (sub_le_self 1 hε.le)
  have hh := sharp_scale (mul_pos hd hl) hs
  have hc : (1-ε)⁻¹*((1-ε)*l) = l := by field_simp
  rw [hc] at hh
  have hsc : sharpF ((1-ε)*l) / sharpF l ≤ 1/(1-ε) := by
    apply (div_le_div_iff₀ hf hd).mpr
    simpa [div_eq_mul_inv, mul_comm] using hh
  have hi : 1/sharpF l ≤ exp 1*(1+l) := by
    have lo := sharp_lower_bound hl
    have hp : 0 < exp (-1)/(1+l) := div_pos (exp_pos _) (by linarith)
    refine (one_div_le_one_div_of_le hp lo).trans_eq ?_
    rw [exp_neg]; field_simp
  have ho := opt_upper_quant hq hm hqhalf hε he1
  have hr : (1-ε)*(q:ℝ)/m = (1-ε)*l := by dsimp [l]; ring
  rw [hr] at ho
  apply (div_le_div_of_nonneg_right ho (mul_pos hn' hf).le).trans
  calc
    _ = sharpF ((1-ε)*l)/sharpF l +
          ((m:ℝ)/n + 2/(ε^2*q)) * (1/sharpF l) := by field_simp; ring
    _ ≤ 1/(1-ε) + ((m:ℝ)/n + 2/(ε^2*q)) * (exp 1*(1+l)) :=
          add_le_add hsc (mul_le_mul_of_nonneg_left hi (by positivity))
    _ = _ := by dsimp [l]; field_simp

theorem eventual_upper (n q m : ℕ → ℕ)
    (hq : Tendsto q atTop atTop) (hm : Tendsto m atTop atTop)
    (hqn : Tendsto (fun j => (q j:ℝ)/n j) atTop (𝓝 0))
    (hmn : Tendsto (fun j => (m j:ℝ)/n j) atTop (𝓝 0))
    (hn : Tendsto n atTop atTop) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, optimum (n j) (q j) (m j) /
      ((n j:ℝ)*sharpF ((q j:ℝ)/m j)) ≤ 1+δ := by
  let ε := δ/(2+δ)
  have hε : 0 < ε := div_pos hδ (by linarith)
  have hε1 : ε < 1 := by dsimp [ε]; apply (div_lt_one (by linarith)).mpr; linarith
  have hval : 1/(1-ε) = 1+δ/2 := by dsimp [ε]; field_simp; ring
  have ei (f : ℕ → ℕ) (hf : Tendsto f atTop atTop) :
      Tendsto (fun j => 1/(f j:ℝ)) atTop (𝓝 0) := by
    have hh : Tendsto (fun j => (f j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hf
    simpa [Function.comp_def,one_div] using tendsto_inv_atTop_zero.comp hh
  have he : Tendsto (fun j => exp 1 * (((m j:ℝ)/n j + (q j:ℝ)/n j) +
      2/ε^2*(1/(q j:ℝ)+1/(m j:ℝ)))) atTop (𝓝 0) := by
    simpa using (((hmn.add hqn).add (((ei q hq).add (ei m hm)).const_mul (2/ε^2))).const_mul (exp 1))
  filter_upwards [hq.eventually_gt_atTop 0,hm.eventually_gt_atTop 0,hn.eventually_gt_atTop 0,
    hqn.eventually_lt_const (by norm_num : (0:ℝ)<1/2),he.eventually_lt_const (by linarith : 0<δ/2)]
    with j hj hj' hjn hfrac hsmall
  have half : 2*q j ≤ n j := by
    have hn' : 0 < (n j:ℝ) := by exact_mod_cast hjn
    have hb := (div_lt_iff₀ hn').mp hfrac
    exact_mod_cast (by linarith : (2:ℝ)*(q j:ℝ) ≤ (n j:ℝ))
  have hup := normalized_upper hj hj' half hε hε1
  rw [hval] at hup
  linarith
end FelixTree
end

section
open Set Filter Real FelixTreeClock
open scoped Topology

namespace FelixTree

private lemma small_bounded {f g : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    {C : ℝ} (hg : ∀ᶠ i in atTop, |g i| ≤ C) :
    Tendsto (fun i => f i*g i) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero] at hf ⊢
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hf.mul_const C)
  · exact Eventually.of_forall fun i => abs_nonneg _
  · filter_upwards [hg] with i hi
    change |f i * g i| ≤ |f i| * C
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)

private lemma rounded_feasible {n k : ℕ} {b : ℝ} (hn : 2≤n) (hk : 0<k) (hkn : k≤n)
    (hb : 0<b) (hb1 : b ≤ 1) (hd : 2≤highDegree n b k) :
    k*(highDegree n b k-1)≤n-2 ∧ n-2≤k*(highDegree n b k-1)+(n-k) := by
  have hn' : 2≤(n:ℝ) := by exact_mod_cast hn
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  have hf := Nat.floor_le (div_nonneg (mul_nonneg hb.le (by linarith : 0≤(n:ℝ)-2)) hk'.le)
  have hh : (k:ℝ)*(⌊b*((n:ℝ)-2)/(k:ℝ)⌋₊:ℝ) ≤ (n:ℝ)-2 := by
    calc
      _ ≤ (k:ℝ)*(b*((n:ℝ)-2)/(k:ℝ)) := mul_le_mul_of_nonneg_left hf hk'.le
      _ = b*((n:ℝ)-2) := by field_simp
      _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hb1) (sub_nonneg.mpr hn')]
  constructor
  · rw [highDegree,Nat.add_sub_cancel_left]
    exact_mod_cast (show (k:ℝ)*(⌊b*((n:ℝ)-2)/(k:ℝ)⌋₊:ℝ) ≤ (↑(n-2:ℕ):ℝ) by
      simpa [Nat.cast_sub hn] using hh)
  · have h := Nat.mul_le_mul_left k (show 1≤highDegree n b k-1 by omega)
    rw [Nat.mul_one] at h
    omega

noncomputable def builtEarly (n : ℕ) (m r : ℝ) : ℝ :=
  let k := roundedCount m r
  let d := roundedDegree n m r
  mean (rate (n:=n) k d (remainder n k d)) (fun _ => Iic (clockTime n m r))

noncomputable def builtHigh (n : ℕ) (m r : ℝ) : ℝ :=
  let k := roundedCount m r
  let d := roundedDegree n m r
  mean (rate (n:=n) k d (remainder n k d)) (highLate n k (clockTime n m r))

lemma constructed_clocks {n : ℕ → ℕ} {M r : ℕ → ℝ}
    (hN : Tendsto (fun i => (n i:ℝ)) atTop atTop) (hM : Tendsto M atTop atTop)
    (hr : ∀ᶠ i in atTop, 0<r i)
    (hsmall : Tendsto (fun i => M i/n i) atTop (𝓝 0))
    (hwork : Tendsto (fun i => M i*r i/n i) atTop (𝓝 0)) :
    Tendsto (fun i => builtEarly (n i) (M i) (r i)/(M i*r i)) atTop (𝓝 1) ∧
    Tendsto (fun i => builtHigh (n i) (M i) (r i)/M i) atTop (𝓝 1) ∧
    ∀ᶠ i in atTop,
      let k := roundedCount (M i) (r i)
      let d := roundedDegree (n i) (M i) (r i)
      k ≤ n i ∧ 2≤n i ∧ 2≤d ∧ k*(d-1)≤n i-2 ∧ n i-2≤k*(d-1)+(n i-k) := by
  let N := fun i => (n i:ℝ)
  let v := fun i => optParam (r i)
  let b := fun i => allocation (r i)
  let K := fun i => idealCount (M i) (r i)
  let k := fun i => roundedCount (M i) (r i)
  let d := fun i => roundedDegree (n i) (M i) (r i)
  let t := fun i => clockTime (n i) (M i) (r i)
  let W := fun i => M i*r i
  let A := fun i => (k i:ℝ)/K i
  let G := fun i => (k i:ℝ)*d i/(b i*N i)
  let u := fun i => K i*(1-exp (-v i))/W i
  let low := fun i => 2 * N i-2-(k i:ℝ)*d i
  let Q := fun i => (k i:ℝ)*(1-exp (-v i))+t i*low i
  obtain ⟨hK,hA,hG,ht,hd,_,hkn⟩ := construction_limits hN hM hr hsmall hwork
  change Tendsto A atTop (𝓝 1) at hA
  change Tendsto G atTop (𝓝 1) at hG
  change Tendsto t atTop (𝓝 0) at ht
  have eM : ∀ᶠ i in atTop, 0<M i := hM.eventually_gt_atTop 0
  have eN : ∀ᶠ i in atTop, 2≤n i := (hN.eventually_ge_atTop 2).mono fun i hi => by exact_mod_cast hi
  have ek : ∀ᶠ i in atTop, 0<k i := (hK.eventually_ge_atTop 1).mono fun i hi => Nat.floor_pos.mpr hi
  have ed : ∀ᶠ i in atTop, 2≤d i := (hd.eventually_ge_atTop 2).mono fun i hi => by exact_mod_cast hi
  have eb : ∀ᶠ i in atTop, 0<b i := hr.mono fun i hi => frac_pos (param_pos hi)
  have ekn : ∀ᶠ i in atTop, k i≤n i := by
    filter_upwards [hkn.eventually_lt_const (by norm_num : (0:ℝ)<1),eN] with i hi hn
    have hn' : 0<(n i:ℝ) := by exact_mod_cast (by omega : 0<n i)
    have h' : (k i:ℝ)<n i := by simpa using (div_lt_iff₀ hn').mp hi
    exact_mod_cast h'.le
  have ef : ∀ᶠ i in atTop, k i≤n i ∧ 2≤n i ∧ 2≤d i ∧
      k i*(d i-1)≤n i-2 ∧ n i-2≤k i*(d i-1)+(n i-k i) := by
    filter_upwards [ekn,eN,ed,eb,ek] with i hk hn hd hb hk'
    exact ⟨hk,hn,hd,rounded_feasible hn hk' hk hb (frac_le _) hd⟩
  have eWt : ∀ᶠ i in atTop, 0<W i ∧ 0≤t i ∧ (d i:ℝ)*t i=v i := by
    filter_upwards [hr,ed,eM] with i hri hdi hmi
    have hd' : 0<(d i:ℝ) := by exact_mod_cast (by omega : 0<d i)
    exact ⟨mul_pos hmi hri,div_nonneg (param_pos hri).le hd'.le,by change (d i:ℝ)*(v i/d i)=_; field_simp⟩
  have hhigh : Tendsto (fun i => builtHigh (n i) (M i) (r i)/M i) atTop (𝓝 1) := by
    apply hA.congr' _
    filter_upwards [ef,eWt] with i hf hw
    unfold builtHigh
    rw [clock_mean_high (by change 0<d i; omega) hf.1 hw.2.1]
    change (k i:ℝ)/(M i*exp (v i))=(k i:ℝ)*exp (-((d i:ℝ)*t i))/M i
    rw [hw.2.2,exp_neg]; ring
  have ei : ∀ᶠ i in atTop, K i*((2/b i-1)*v i+1-exp (-v i))=W i :=
    hr.mono fun i hi => by exact (mul_assoc _ _ _).trans (congrArg (fun z => M i*z) (param_identity hi))
  have eu : ∀ᶠ i in atTop, 0≤u i ∧ u i≤1 := by
    filter_upwards [ei,eWt,eb,hr,eM] with i he hw hb hri hmi
    have hv' : 0<v i := param_pos hri
    have he' : exp (-v i)≤1 := by simpa using exp_le_exp.mpr (neg_nonpos.mpr hv'.le)
    have hk' : 0<K i := mul_pos hmi (exp_pos _)
    have hb' : 0≤2/b i-1 := by
      apply sub_nonneg.mpr ((le_div_iff₀ hb).2 _)
      have hb1 : b i≤1 := frac_le _
      linarith
    constructor
    · exact div_nonneg (mul_nonneg hk'.le (sub_nonneg.mpr he')) hw.1.le
    · apply (div_le_iff₀ hw.1).2
      change K i*(1-exp (-v i)) ≤ 1*W i
      nlinarith [mul_nonneg hk'.le (mul_nonneg hb' hv'.le)]
  let L := fun i => low i/(N i*(2-b i))
  have eL : ∀ᶠ i in atTop, L i-1=(-2/N i-b i*(G i-1))/(2-b i) := by
    filter_upwards [eb,eN] with i hb hn
    have hN' : 0<N i := Nat.cast_pos.mpr (by omega : 0<n i)
    have hbp : 0<2-b i := by have : b i≤1 := frac_le _; linarith
    dsimp [L,low,G]
    field_simp
    ring
  have hL : Tendsto L atTop (𝓝 1) := by
    have hn0 : Tendsto (fun i => (-2:ℝ)/N i) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hN).const_mul (-2:ℝ)
    have hg0 : Tendsto (fun i => G i-1) atTop (𝓝 0) := by simpa using hG.sub_const 1
    have hbabs : ∀ᶠ i in atTop, |b i|≤1 := eb.mono fun i hi => by rw [abs_of_pos hi]; exact frac_le _
    have hprod := small_bounded hg0 hbabs
    have hnum : Tendsto (fun i => -2/N i-b i*(G i-1)) atTop (𝓝 0) := by
      simpa [mul_comm] using hn0.sub hprod
    have hden : ∀ᶠ i in atTop, |(2-b i)⁻¹|≤1 := Eventually.of_forall fun i => by
      have h : b i≤1 := frac_le _
      rw [abs_of_nonneg (inv_nonneg.mpr (by linarith))]
      exact (inv_le_one₀ (by linarith)).mpr (by linarith)
    have hh := small_bounded hnum hden
    have hh' : Tendsto (fun i => L i-1) atTop (𝓝 0) :=
      hh.congr' (eL.mono fun i hi => by simpa only [div_eq_mul_inv] using hi.symm)
    simpa using hh'.add_const 1
  let B := fun i => A i/G i*L i
  have hB : Tendsto B atTop (𝓝 1) := by simpa [B] using (hA.div hG (by norm_num)).mul hL
  have qrepr : ∀ᶠ i in atTop, Q i/W i=A i*u i + B i*(1-u i) := by
    filter_upwards [ei,eWt,ek,ed,eb,eN,eM] with i he hw hk hd hb hn hm
    have hN' : 0<N i := Nat.cast_pos.mpr (by omega : 0<n i)
    have hk' : 0<(k i:ℝ) := by exact_mod_cast hk
    have hd' : 0<(d i:ℝ) := by exact_mod_cast (by omega : 0<d i)
    have hK' : 0<K i := mul_pos hm (exp_pos _)
    have hbp : 0<2-b i := by have : b i≤1 := frac_le _; linarith
    have ht' : t i=v i/d i := rfl
    have hdiff : 1-u i=(K i*v i*(2-b i))/(b i*W i) := by
      dsimp [u]
      field_simp [hb.ne',hw.1.ne'] at he ⊢
      linarith only [he]
    rw [hdiff]
    dsimp [Q,A,B,L,G,u]
    rw [ht']
    field_simp
  have hQ : Tendsto (fun i => Q i/W i) atTop (𝓝 1) := by
    have hA0 : Tendsto (fun i => A i-B i) atTop (𝓝 0) := by simpa using hA.sub hB
    have hZ := small_bounded hA0 (eu.mono fun i hi => (abs_of_nonneg hi.1).symm ▸ hi.2)
    have h := hZ.add hB
    rw [zero_add] at h
    apply h.congr' _
    filter_upwards [qrepr] with i hi
    rw [hi]; ring
  have herr : ∀ᶠ i in atTop, |builtEarly (n i) (M i) (r i)/W i - Q i/W i| ≤
      2*t i*(Q i/W i) := by
    filter_upwards [ef,eWt,hr] with i hf hw hri
    obtain ⟨hk,hn,hd,hlo,hhi⟩ := hf
    have hh := clock_mean_error hn hk (Nat.le_trans (by decide : 1≤2) hd) hlo hhi hw.2.1
    change |builtEarly (n i) (M i) (r i) - ((k i:ℝ)*(1-exp (-((d i:ℝ)*t i)))+ t i*low i)| ≤ _ at hh
    rw [hw.2.2] at hh
    have hp : 0 ≤ (k i:ℝ)*(1-exp (-v i)) :=
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by simpa using exp_le_exp.mpr (neg_nonpos.mpr (param_pos hri).le)))
    rw [← sub_div,abs_div,abs_of_pos hw.1]
    calc
      _ ≤ (2*t i^2*low i)/W i := div_le_div_of_nonneg_right hh hw.1.le
      _ ≤ _ := by
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ hw.1.le
        change _ ≤ 2*t i*((k i:ℝ)*(1-exp (-v i))+t i*low i)
        nlinarith [mul_nonneg hw.2.1 hp]
  have hz : Tendsto (fun i => builtEarly (n i) (M i) (r i)/W i-Q i/W i) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (ht.const_mul 2).mul hQ) (Eventually.of_forall fun i => abs_nonneg _) herr
  exact ⟨by simpa using hz.add hQ,hhigh,ef⟩

end FelixTree
end

section
open MeasureTheory FelixTreeClock

namespace FelixTree

theorem realizable_le_optimum {n q m : ℕ} (d : Fin n → ℕ) (hd : treeDegrees n d) :
    expected q m (fun i => (d i:ℝ)) ≤ optimum n q m := by
  apply le_csSup
  · refine ⟨((2*n-2:ℕ):ℝ), ?_⟩
    rintro y (rfl|⟨e,he,rfl⟩)
    · exact Nat.cast_nonneg _
    · let r (i : Fin n) := (e i:ℝ)
      have hr (i : Fin n) : 0<r i := by dsimp [r]; exact_mod_cast he.1 i
      let _ := law_prob hr
      have hl : expected q m r ≤ ∫ _ : Fin n → ℝ, (∑ i, r i) ∂law r := by
        refine integral_mono (rank_integrable hr q m) (integrable_const _) (fun x => ?_)
        exact Finset.sum_le_univ_sum_of_nonneg (fun i => (hr i).le)
      simp only [integral_const,probReal_univ,one_smul] at hl
      refine hl.trans_eq ?_
      dsimp [r]; exact_mod_cast he.2
  · exact Or.inr ⟨d,hd,rfl⟩

end FelixTree
end

section
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section

namespace FelixTree

private lemma tail_limit {S X : ℕ → ℝ} {c a : ℝ}
    (hS : Tendsto S atTop atTop) (hX : Tendsto (fun i => X i/S i) atTop (𝓝 c))
    (hca : c ≠ a) : Tendsto (fun i => X i/(X i-a*S i)^2) atTop (𝓝 0) := by
  have h := (hX.div ((hX.sub_const a).pow 2) (pow_ne_zero _ (sub_ne_zero.mpr hca))).mul
    (tendsto_inv_atTop_zero.comp hS)
  simp only [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [hS.eventually_gt_atTop 0] with i hi
  change (X i/S i)/(X i/S i-a)^2*(S i)⁻¹=X i/(X i-a*S i)^2
  by_cases hxr : X i = a*S i
  · rw [hxr,mul_div_cancel_right₀ _ hi.ne',sub_self]
    simp
  · have hd : X i/S i-a ≠ 0 := sub_ne_zero.mpr (fun he => hxr ((div_eq_iff hi.ne').mp he))
    field_simp [sub_ne_zero.mpr hxr]

/-- Uniform transfer from the two mean-count limits and the rounded payoff scale
to an eventual sharp lower bound. The degree construction supplies these hypotheses. -/
private theorem transfer_matching {N Q M L R O X H D : ℕ → ℝ} {c w δ : ℝ}
    (hc : 1<c) (hw : 0<w) (hw1 : w<1) (hδ : 1-δ < w/c)
    (hq : Tendsto Q atTop atTop) (hm : Tendsto M atTop atTop)
    (hX : Tendsto (fun i => X i/Q i) atTop (𝓝 c))
    (hH : Tendsto (fun i => H i/M i) atTop (𝓝 1))
    (hD : Tendsto (fun i => D i*M i/(N i*sharpF (R i))) atTop (𝓝 1))
    (hpos : ∀ᶠ i in atTop, 0<N i ∧ 0<L i ∧ R i=c*L i)
    (hfinite : ∀ᶠ i in atTop, Q i < X i → w*M i < H i →
      D i*(w*M i)*(1-X i/(X i-Q i)^2-H i/(H i-w*M i)^2) ≤ O i) :
    ∀ᶠ i in atTop, 1-δ ≤ O i/(N i*sharpF (L i)) := by
  have hc₀ : 0<c := by linarith
  have hXerr := tail_limit (a:=1) hq hX hc.ne'
  simp only [one_mul] at hXerr
  have hHerr := tail_limit (a:=w) hm hH hw1.ne'
  let S := fun i => 1-X i/(X i-Q i)^2-H i/(H i-w*M i)^2
  have hS : Tendsto S atTop (𝓝 1) := by
    simpa [S] using ((tendsto_const_nhds (x:=(1:ℝ))).sub hXerr).sub hHerr
  let B := fun i => (D i*M i/(N i*sharpF (R i)))*w*S i/c
  have hB : Tendsto B atTop (𝓝 (w/c)) := by
    simpa [B] using (((hD.mul_const w).mul hS).div_const c)
  filter_upwards [hpos,hfinite,hB.eventually_const_lt hδ,
    hB.eventually_const_lt (div_pos hw hc₀),hq.eventually_gt_atTop 0,hm.eventually_gt_atTop 0,
    hX.eventually_const_lt hc,hH.eventually_const_lt hw1] with i hip hfi hlo hbp hqi hmi hx hh
  have hf := sharp_pos hip.2.1
  have hr := sharp_pos (hip.2.2 ▸ mul_pos hc₀ hip.2.1)
  have hx' : Q i<X i := by have := (lt_div_iff₀ hqi).mp hx; linarith
  have hh' : w*M i<H i := (lt_div_iff₀ hmi).mp hh
  have hf' := hfi hx' hh'
  apply hlo.le.trans
  apply (le_div_iff₀ (mul_pos hip.1 hf)).mpr
  have hsc := sharp_scale hip.2.1 hc.le
  rw [← hip.2.2] at hsc
  have hle := (div_le_iff₀ hc₀).mp hsc
  calc
    _ ≤ B i * (N i * (sharpF (R i)*c)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hip.1.le) hbp.le
    _ = D i*(w*M i)*S i := by dsimp [B]; field_simp [hip.1.ne']
    _ ≤ O i := hf'

theorem eventual_lower (n q m : ℕ → ℕ)
    (hq : Tendsto q atTop atTop) (hm : Tendsto m atTop atTop)
    (hqn : Tendsto (fun j => (q j:ℝ)/n j) atTop (𝓝 0))
    (hmn : Tendsto (fun j => (m j:ℝ)/n j) atTop (𝓝 0))
    (hn : Tendsto n atTop atTop) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, 1-δ ≤ optimum (n j) (q j) (m j) /
      ((n j:ℝ)*sharpF ((q j:ℝ)/m j)) := by
  let η := min (δ/4) (1/4)
  let c := 1+η
  let w := 1-η
  have he : 0<η := lt_min (by positivity) (by norm_num)
  have he1 : η≤1/4 := min_le_right _ _
  have hed : η≤δ/4 := min_le_left _ _
  have hc : 1<c := by dsimp [c]; linarith
  have hp : 0<c := by linarith
  have hw : 0<w := by dsimp [w]; linarith
  have hw1 : w<1 := by dsimp [w]; linarith
  have hmargin : 1-δ < w/c := by
    apply (lt_div_iff₀ hp).mpr
    dsimp [w,c]
    nlinarith [mul_nonneg hδ.le he.le]
  let N := fun j => (n j:ℝ)
  let Q := fun j => (q j:ℝ)
  let M := fun j => (m j:ℝ)
  let L := fun j => Q j/M j
  let R := fun j => c*L j
  let D := fun j => roundedDegree (N j) (M j) (R j)
  let X := fun j => builtEarly (n j) (M j) (R j)
  let H := fun j => builtHigh (n j) (M j) (R j)
  have hN : Tendsto N atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hQ : Tendsto Q atTop atTop := tendsto_natCast_atTop_atTop.comp hq
  have hM : Tendsto M atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hL : ∀ᶠ i in atTop, 0<L i := by
    filter_upwards [hQ.eventually_gt_atTop 0,hM.eventually_gt_atTop 0] with i h1 h2 using div_pos h1 h2
  have hR := hL.mono (fun i hi => show 0<R i from mul_pos hp hi)
  have hMR : ∀ᶠ i in atTop, M i*R i = c*Q i := by
    filter_upwards [hM.eventually_gt_atTop 0] with i hmi
    dsimp only [R,L]
    field_simp
  have hwork : Tendsto (fun i => M i*R i/N i) atTop (𝓝 0) := by
    have hh := hqn.const_mul c
    rw [mul_zero] at hh
    apply hh.congr' _
    filter_upwards [hMR] with i hi
    rw [hi]
    change c*(Q i/N i)=c*Q i/N i
    ring
  obtain ⟨hX₀,hH,hfeas⟩ := constructed_clocks hN hM hR hmn hwork
  obtain ⟨_,_,_,_,_,hD,_⟩ := construction_limits hN hM hR hmn hwork
  have hX : Tendsto (fun i => X i/Q i) atTop (𝓝 c) := by
    have hh := hX₀.mul_const c
    rw [one_mul] at hh
    apply hh.congr' _
    filter_upwards [hMR] with i hi
    change X i/(M i*R i)*c=X i/Q i
    rw [hi]
    field_simp
  apply transfer_matching (O:=fun i => optimum (n i) (q i) (m i)) (N:=N) (Q:=Q) (M:=M)
    (L:=L) (R:=R) (X:=X) (H:=H) (D:=fun i => (D i:ℝ)) hc hw hw1 hmargin hQ hM hX hH hD
  · filter_upwards [hN.eventually_gt_atTop 0,hL] with i hi hj using ⟨hi,hj,rfl⟩
  · filter_upwards [hfeas,hM.eventually_gt_atTop 0] with i hf hmi
    let k := roundedCount (M i) (R i)
    let d := D i
    let r := remainder (n i) k d
    obtain ⟨hk,hn,hd,hlo,hhi⟩ := hf
    have hd₀ : 0<d := by change 2≤d at hd; omega
    have hag : treeDegrees (n i) (degree k d r) :=
      ⟨fun _ => degree_pos hd₀ _, degree_sum hn hk (by omega) hlo hhi⟩
    intro hq' hh'
    have hu := expected_lower_clock (q:=q i) (m:=m i) (k:=k) (d:=d) (r:=r)
      (t:=clockTime (N i) (M i) (R i)) hd₀ (mul_nonneg hw.le hmi.le)
      (show w*M i ≤ (m i:ℝ) from by simpa [M] using mul_le_mul_of_nonneg_right hw1.le hmi.le) hq' hh'
    exact hu.trans (realizable_le_optimum (degree k d r) hag)

end FelixTree
end

section
namespace FelixTree
open Real Filter
open scoped Topology

lemma param_unbounded : Tendsto optParam atTop atTop := by
  apply tendsto_atTop.2
  intro a
  let A := max a 2
  have ha : a ≤ A := le_max_left _ _
  have ha2 : 2 ≤ A := le_max_right _ _
  filter_upwards [eventually_gt_atTop (3*exp 2-1),eventually_gt_atTop ((A^2+1)*exp A)]
    with r hr hb
  obtain ⟨hp,he,_,_⟩ := param_high hr
  apply ha.trans
  by_contra! hx
  let v := optParam r
  change (v^2-v+1)*exp v = 1+r at he
  have hz : 0 ≤ v := by change 0≤optParam r; linarith
  have hpoly : v^2-v+1 ≤ A^2+1 := by nlinarith [sq_le_sq' (by linarith : -A≤v) hx.le]
  have htot := mul_le_mul hpoly (exp_le_exp.mpr hx.le) (exp_pos _).le (by positivity)
  linarith

/-- The high-removal regime has leading constant two. -/
lemma sharp_large : Tendsto (fun r : ℝ => sharpF r*r/(2*log r)) atTop (𝓝 1) := by
  let v := optParam
  have ev : ∀ᶠ r in atTop, 2≤v r ∧ (v r^2-v r+1)*exp (v r) = 1+r :=
    (eventually_gt_atTop (3*exp 2-1)).mono fun r hr =>
      ⟨(param_high hr).1,(param_high hr).2.1⟩
  have er : ∀ᶠ r in atTop, exp (v r) ≤ r ∧ r ≤ (v r)^2*exp (v r) := by
    filter_upwards [ev] with r h
    have h1 : 1≤ exp (v r) := one_le_exp (by linarith [h.1])
    have hp : 1 ≤ v r^2-v r := by nlinarith [sq_nonneg (v r-2),h.1]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right hp (exp_pos (v r)).le,h.2]
    · nlinarith [mul_nonneg (show 0≤v r-1 by linarith [h.1]) (exp_pos (v r)).le,h.2]
  have eL : ∀ᶠ r in atTop, v r≤log r ∧ log r ≤ v r+2*log (v r) := by
    filter_upwards [ev,er] with r h hh
    have hv : 0 < v r := by linarith [h.1]
    constructor
    · simpa using log_le_log (exp_pos (v r)) hh.1
    · have hh' := log_le_log ((exp_pos _).trans_le hh.1) hh.2
      rwa [log_mul (pow_ne_zero _ hv.ne') (exp_pos _).ne',log_pow, log_exp, Nat.cast_ofNat,add_comm] at hh'
  have hlog : Tendsto (fun r => log r/v r) atTop (𝓝 1) := by
    have hl : Tendsto (fun r => log (v r)/v r) atTop (𝓝 0) := by
      have ha : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
        simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      exact ha.comp param_unbounded
    have hh : Tendsto (fun r => 1+2*(log (v r)/v r)) atTop (𝓝 1) := by
      simpa using (hl.const_mul 2).const_add 1
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    · filter_upwards [ev,eL] with r he h
      exact (le_div_iff₀ (by linarith [he.1])).2 (by simpa using h.1)
    · filter_upwards [ev,eL] with r he h
      have hv : 0<v r := by linarith [he.1]
      apply (div_le_iff₀ hv).2
      convert h.2 using 1 <;> first | rfl | field_simp
  have hinv : Tendsto (fun r => (v r)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp param_unbounded
  have hnum : Tendsto (fun r => r/(v r^2*exp (v r))) atTop (𝓝 1) := by
    have hsmall : Tendsto (fun r => 1-(v r)⁻¹) atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub hinv
    have hbig : Tendsto (fun r => 1-(v r)⁻¹+((v r)⁻¹)^2) atTop (𝓝 1) := by
      simpa using hsmall.add (hinv.pow 2)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hsmall hbig
    · filter_upwards [ev] with r h
      have hv : 0 < v r := by linarith [h.1]
      have he : 1≤exp (v r) := one_le_exp hv.le
      apply (le_div_iff₀ (mul_pos (pow_pos hv _) (exp_pos _))).2
      field_simp
      nlinarith [h.2]
    · filter_upwards [ev] with r h
      have hv : 0 < v r := by linarith [h.1]
      apply (div_le_iff₀ (mul_pos (pow_pos hv _) (exp_pos _))).2
      field_simp
      nlinarith [h.2]
  have H := hnum.div hlog (by norm_num)
  simp only [div_one] at H
  apply H.congr' _
  filter_upwards [ev,eventually_gt_atTop (0:ℝ)] with r h hr
  have hv : 0<v r := by linarith [h.1]
  have hf : highFrac (v r) = 2/v r := min_eq_right ((div_le_iff₀ hv).2 (by simpa using h.1))
  rw [sharpF,if_neg hr.not_ge]
  change (r/(v r^2*exp (v r)))/(log r/v r) = (highFrac (v r)*exp (-v r))*r/(2*log r)
  rw [hf,exp_neg]
  field_simp

end FelixTree
end

section
open Filter
open scoped Topology
namespace FelixTree

theorem full_answer : fullAnswer := by
  intro n q m hn hq hm hqn hmn
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε/2 := half_pos hε
  filter_upwards [eventual_lower n q m hq hm hqn hmn hn he,
    eventual_upper n q m hq hm hqn hmn hn he] with j hl hu
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith
end FelixTree
end

private theorem treeOrderProb_eq (n : ℕ) (d : Fin n → ℝ) :
    OMA.S_mo_432968.orderProb n d = FelixTreeClock.orderProb n d := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [OMA.S_mo_432968.orderProb, FelixTreeClock.orderProb, ih]


theorem OMA.solution : type_of% @OMA.S_mo_432968.main := by
  exact ⟨FelixTree.full_answer, FelixTree.sharp_large, fun _ d hd e => (FelixTreeClock.rank_probability d hd e).trans (treeOrderProb_eq _ _).symm⟩
