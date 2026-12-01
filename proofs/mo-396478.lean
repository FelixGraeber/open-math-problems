import OMAStatements.S_mo_396478
import Mathlib

/-!
# Existence and uniqueness for the Showcase Showdown system

This proof establishes the exact equations printed in MathOverflow 396478 (2021).
For the related game analysis see Bayón, Fortuny Ayuso, Grau, Oller-Marcén and Ruíz,
arXiv:2504.08822 (2025), Lemma 9. The second denominator of their equation (18)
uses y, while the original source uses 1 + exp y * (y - 1). The two integral
identities below retain the original denominator.
-/

namespace Showcase

open Real MeasureTheory
open scoped Interval

noncomputable def H (x t : ℝ) := 1 + Real.exp x * (t - 1)

noncomputable def a (x : ℝ) := H x x

noncomputable def A (m : ℕ) (x y : ℝ) :=
  a y * a x ^ (m - 1) - ∫ t in x..1, H x t ^ (m - 1) * H y (max t y)

noncomputable def B (m : ℕ) (x y : ℝ) :=
  H x y ^ m - a y * a x ^ m - ∫ t in y..1, H x t ^ m

noncomputable def Q (m : ℕ) (x : ℝ) :=
  a x ^ m - ∫ t in x..1, H x t ^ m

end Showcase

namespace Showcase

open Real Set MeasureTheory
open scoped Interval

theorem algebra_cont_A (m : ℕ) : Continuous (fun p : ℝ × ℝ => A m p.1 p.2) := by
  unfold A
  simp_rw [intervalIntegral.integral_symm (a := 1) (b := _)]
  unfold a H
  fun_prop (disch := (unfold Function.uncurry; fun_prop))

theorem algebra_cont_B (m : ℕ) : Continuous (fun p : ℝ × ℝ => B m p.1 p.2) := by
  unfold B
  simp_rw [intervalIntegral.integral_symm (a := 1) (b := _)]
  unfold a H
  fun_prop (disch := (unfold Function.uncurry; fun_prop))

theorem algebra_cont_Q (m : ℕ) : Continuous (Q m) := by
  unfold Q
  simp_rw [intervalIntegral.integral_symm (a := 1) (b := _)]
  unfold a H
  fun_prop (disch := (unfold Function.uncurry; fun_prop))

theorem algebra_H_one (x : ℝ) : H x 1 = 1 := by simp [H]

theorem algebra_Q_one (m : ℕ) : Q m 1 = 1 := by simp [Q, a, H]

theorem algebra_Q_zero {m : ℕ} (hm : 0 < m) : Q m 0 = -(1 / ((m : ℝ) + 1)) := by
  have h (t : ℝ) : H 0 t = t := by simp [H]
  simp [Q, a, h, zero_pow (Nat.ne_of_gt hm), integral_pow]

theorem algebra_B_one (m : ℕ) (x : ℝ) : B m x 1 = 1 - a x ^ m := by
  simp [B, algebra_H_one, a]

theorem algebra_B_diag (m : ℕ) (x : ℝ) : B m x x = Q m x - a x ^ (m+1) := by
  simp only [B, Q, ← show a x = H x x from rfl, pow_succ]
  ring

theorem algebra_int_pow (x l r : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * exp x * (∫ t in l..r, H x t ^ k) = H x r ^ (k+1) - H x l ^ (k+1) := by
  have he (t : ℝ) : H x t = exp x * t + (1 - exp x) := by unfold H; ring
  simp_rw [he]
  rw [mul_assoc, intervalIntegral.mul_integral_comp_mul_add (f := fun z : ℝ => z ^ k)]
  rw [integral_pow]
  field_simp

theorem algebra_mix_split (k : ℕ) {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 1) :
    (∫ t in x..1, H x t ^ k * H y (max t y)) =
      a y * (∫ t in x..y, H x t ^ k) +
      ((1-exp y / exp x) * (∫ t in y..1, H x t ^ k) +
       exp y / exp x * (∫ t in y..1, H x t ^ (k+1))) := by
  have hc : Continuous (fun t : ℝ => H x t ^ k * H y (max t y)) := by unfold H; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable x y) (hc.intervalIntegrable y 1)]
  congr 1
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hxy] at ht
    dsimp only
    rw [max_eq_right ht.2, a, mul_comm]
  · have h₁ : Continuous (fun t => (1 - exp y / exp x) * H x t ^ k) := by unfold H; fun_prop
    have h₂ : Continuous (fun t => (exp y / exp x) * H x t ^ (k+1)) := by unfold H; fun_prop
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (h₁.intervalIntegrable y 1) (h₂.intervalIntegrable y 1)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hy] at ht
    dsimp only
    rw [max_eq_left ht.1, pow_succ]
    have eq : exp x * H y t = exp x - exp y + exp y * H x t := by unfold H; ring
    field_simp
    linear_combination H x t ^ k * eq

theorem algebra_mix (k : ℕ) {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 1) :
    ((k : ℝ)+2)*((k : ℝ)+1)*exp x*exp x * (∫ t in x..1, H x t ^ k * H y (max t y)) =
      ((k : ℝ)+2)*exp x*(1-a y*a x^(k+1)) - exp y*(1-H x y^(k+2)) := by
  rw [algebra_mix_split k hxy hy]
  have h₁ := algebra_int_pow x x y k
  have h₂ := algebra_int_pow x y 1 k
  have h₃ := algebra_int_pow x y 1 (k+1)
  simp only [algebra_H_one, one_pow, Nat.cast_add, Nat.cast_one] at h₂ h₃
  have hc : exp x * a y - exp x + exp y = exp y * H x y := by unfold a H; ring
  change _ = ((k : ℝ)+2)*exp x*(1-a y*H x x^(k+1)) - exp y*(1-H x y^(k+2))
  field_simp
  linear_combination ((k:ℝ)+2)*exp x*a y*h₁ + ((k:ℝ)+2)*(exp x-exp y)*h₂ +
    ((k:ℝ)+1)*exp y*h₃ + ((k:ℝ)+2)*H x y^(k+1)*hc

private theorem algebra_pos_a {y : ℝ} (hy : 0 < y) : 0 < a y := by
  have h := Real.add_one_lt_exp (neg_ne_zero.mpr hy.ne')
  rw [Real.exp_neg] at h
  have hp := mul_lt_mul_of_pos_left h (Real.exp_pos y)
  rw [mul_inv_cancel₀ (Real.exp_ne_zero y)] at hp
  unfold a H
  linarith

theorem algebra_iff (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    OMA.S_mo_396478.IsSol (k+2) (x,y) ↔ A (k+1) x y = 0 ∧ B (k+1) x y = 0 := by
  have hc := algebra_pos_a (hx.trans_lt hxy)
  have he := exp_pos x
  have hn : 0 < (k:ℝ)+2 := by positivity
  have hm : 0 < (k:ℝ)+1 := by positivity
  have ha : 0 ≤ a x := by
    rcases hx.eq_or_lt with h|h
    · simp [← h, a, H]
    · exact (algebra_pos_a h).le
  have hd : 0 < a x + ((k:ℝ)+1)*exp x := add_pos_of_nonneg_of_pos ha (mul_pos hm he)
  have d₂ : 0 < exp x * a y * ((k:ℝ)+2) := by positivity
  have d₁ := mul_pos d₂ hd
  have expr : 1 + exp x * ((k:ℝ) + 2 - 2 + x) = a x + ((k:ℝ)+1)*exp x := by unfold a H; ring
  have link₁ : a x ^ k * (exp x * a y * ((k:ℝ)+2) * (a x + ((k:ℝ)+1)*exp x)) -
      (exp y*(H x y ^ (k+2)-1) + exp x*((k:ℝ)+2)) =
      (((k:ℝ)+2)*((k:ℝ)+1)*exp x*exp x) * A (k+1) x y := by
    unfold A
    simp only [Nat.add_sub_cancel]
    linear_combination algebra_mix k hxy.le hy
  have link₂ : a x ^ (k+1) * (exp x*a y*((k:ℝ)+2)) -
      (H x y^(k+2)-1 + exp x*H x y^(k+1)*((k:ℝ)+2)) =
      -(exp x*((k:ℝ)+2)) * B (k+1) x y := by
    unfold B
    have h := algebra_int_pow x y 1 (k+1)
    simp only [algebra_H_one, one_pow, Nat.cast_add, Nat.cast_one] at h
    linear_combination -h
  unfold OMA.S_mo_396478.IsSol
  simp only [Nat.add_sub_cancel, Nat.add_succ_sub_one, Nat.cast_add, Nat.cast_ofNat, expr]
  change (a x^k = (exp y*(H x y^(k+2)-1)+exp x*((k:ℝ)+2)) /
          (exp x * a y * ((k:ℝ)+2) * (a x + ((k:ℝ)+1)*exp x)) ∧
      a x^(k+1) = (H x y^(k+2)-1+exp x*H x y^(k+1)*((k:ℝ)+2)) /
          (exp x * a y * ((k:ℝ)+2))) ↔ _
  rw [eq_div_iff d₁.ne', eq_div_iff d₂.ne', ← sub_eq_zero, link₁]
  rw [← sub_eq_zero (a := a x^(k+1)*_), link₂]
  simp [he.ne', hn.ne', hm.ne']

end Showcase

namespace Showcase

open Real MeasureTheory Set
open scoped Interval

private theorem ends_strict_a : StrictMonoOn a (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  · unfold a H
    fun_prop
  intro x hx
  rw [interior_Ici] at hx
  have hd : HasDerivAt a (x * exp x) x := by
    unfold a H
    convert! (hasDerivAt_const x 1).add
      ((Real.hasDerivAt_exp x).mul ((hasDerivAt_id x).sub_const 1)) using 1
    simp
    ring
  rw [hd.deriv]
  exact mul_pos hx (exp_pos x)

private theorem ends_pos_a {x : ℝ} (hx : 0 < x) : 0 < a x := by
  have hh := ends_strict_a (show (0:ℝ) ∈ Ici 0 by simp) (show x ∈ Ici 0 from hx.le) hx
  simpa [a,H] using hh

private theorem ends_H_mono (x : ℝ) : StrictMono (H x) := by
  intro s t hst
  unfold H
  exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right hst 1) (exp_pos x)) 1

theorem A_zero_neg (m : ℕ) {y : ℝ} (hy : 0 < y) (hy1 : y < 1) : A m 0 y < 0 := by
  let k := m - 1
  have h0 : a 0 = 0 := by simp [a,H]
  have hypos := ends_pos_a hy
  have hylt : a y < 1 := by
    have e := ends_H_mono y hy1
    simpa [a,H] using e
  have hb (t : ℝ) : a y ≤ H y (max t y) := (ends_H_mono y).monotone (le_max_right t y)
  have hc := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ : ℝ => a y * a 0 ^ k) (g := fun t => H 0 t ^ k * H y (max t y))
    (zero_lt_one : (0:ℝ)<1) continuousOn_const (by unfold H; fun_prop)
    (by
      intro t ht
      by_cases hk : k = 0
      · simpa [hk] using hb t
      · rw [h0, zero_pow hk, mul_zero]
        have ht' : 0 ≤ H 0 t := by simpa [H] using ht.1.le
        exact mul_nonneg (pow_nonneg ht' _) (hypos.le.trans (hb t)))
    (by
      refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      by_cases hk : k = 0
      · simpa [hk, max_eq_left hy1.le, H] using hylt
      · simp [h0, hk, max_eq_left hy1.le, H])
  simpa [A, k] using sub_neg.mpr hc

theorem A_pos_of_Q_zero {m : ℕ} (hm : 1 ≤ m) {u y : ℝ}
    (hu : 0 < u) (huy : u < y) (hy : y < 1) (hq : Q m u = 0) : 0 < A m u y := by
  let k := m - 1
  have hkm : m = k + 1 := by dsimp [k]; omega
  have hau := ends_pos_a hu
  have hay := ends_pos_a (hu.trans huy)
  have hauy : a u < a y := ends_strict_a hu.le (hu.trans huy).le huy
  have huw : u < 1 := huy.trans hy
  have hpoint (t : ℝ) (hut : u < t) (ht1 : t ≤ 1) :
      a u * H y (max t y) < a y * H u t := by
    have hpu : a u < H u t := ends_H_mono u hut
    rcases le_total t y with hty | hyt
    · rw [max_eq_right hty]
      change a u * a y < a y * H u t
      simpa [mul_comm] using mul_lt_mul_of_pos_left hpu hay
    · rw [max_eq_left hyt]
      have hyu : H y t ≤ H u t := by
        unfold H
        exact add_le_add_right (mul_le_mul_of_nonpos_right (exp_le_exp.mpr huy.le)
          (sub_nonpos.mpr ht1)) 1
      exact (mul_le_mul_of_nonneg_left hyu hau.le).trans_lt
        (mul_lt_mul_of_pos_right hauy (hau.trans hpu))
  have hcomp (t : ℝ) (hut : u < t) (ht1 : t ≤ 1) :
      a u * (H u t ^ k * H y (max t y)) < a y * H u t ^ m := by
    have hp : 0 < H u t := hau.trans (ends_H_mono u hut)
    have hh := mul_lt_mul_of_pos_left (hpoint t hut ht1) (pow_pos hp k)
    rw [hkm, pow_succ]
    linarith only [hh]
  have hc := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun t => a u * (H u t ^ k * H y (max t y))) (g := fun t => a y * H u t ^ m)
    huw (by unfold H; fun_prop) (by unfold H; fun_prop)
    (fun t ht => (hcomp t ht.1 ht.2).le) ⟨1, ⟨huw.le, le_rfl⟩, hcomp 1 huw le_rfl⟩
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hc
  have hint : (∫ t in u..1, H u t ^ m) = a u ^ m := by
    exact (sub_eq_zero.mp hq).symm
  rw [hint, hkm, pow_succ] at hc
  unfold A
  change 0 < a y * a u ^ k - _
  apply sub_pos.mpr
  apply lt_of_mul_lt_mul_left (a := a u) _ hau.le
  linarith only [hc]

end Showcase

namespace Showcase

open Real MeasureTheory Set
open scoped Interval

noncomputable def U (x t : ℝ) := H x t / a x
noncomputable def V (y t : ℝ) := U y (max t y)
noncomputable def I (m : ℕ) (x y : ℝ) := ∫ t in x..1, U x t ^ (m-1) * V y t

private noncomputable def denom (x : ℝ) := exp (-x) + x - 1

private theorem a_eq_exp_denom (x : ℝ) : a x = exp x * denom x := by
  unfold a H denom
  have hf : exp x * exp (-x) = 1 := by rw [← Real.exp_add]; simp
  nlinarith

theorem pos_a {x : ℝ} (hx : 0 < x) : 0 < a x := by
  rw [a_eq_exp_denom]
  apply mul_pos (Real.exp_pos _)
  unfold denom
  linarith [Real.add_one_lt_exp (show -x ≠ 0 by linarith)]

private theorem nonneg_a {x : ℝ} (hx : 0 ≤ x) : 0 ≤ a x := by
  rcases hx.eq_or_lt with rfl | h
  · simp [a,H]
  · exact (pos_a h).le

private theorem denom_mono : MonotoneOn denom (Ici 0) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => 1 - exp (-x)) (convex_Ici _)
  · unfold denom; fun_prop
  · intro x hx
    apply HasDerivAt.hasDerivWithinAt
    unfold denom
    convert ((((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg).add (hasDerivAt_id x)).sub_const 1) using 1
    all_goals try simp [id, Function.comp_def]
    all_goals ring
  · intro x hx
    have h : 0 ≤ x := interior_subset hx
    simpa using (show exp (-x) ≤ exp 0 from Real.exp_le_exp.mpr (by linarith))

private theorem denom_pos {x : ℝ} (hx : 0 < x) : 0 < denom x := by
  unfold denom
  linarith [Real.add_one_lt_exp (show -x ≠ 0 by linarith)]

private theorem U_eq (x t : ℝ) (hx : 0 < x) : U x t = 1 + (t-x) / denom x := by
  unfold U
  rw [a_eq_exp_denom]
  have hf : exp x * exp (-x) = 1 := by rw [← Real.exp_add]; simp
  field_simp [ne_of_gt (denom_pos hx), ne_of_gt (Real.exp_pos x)]
  unfold H denom
  nlinarith

theorem one_le_U {x t : ℝ} (hx : 0 < x) (ht : x ≤ t) : 1 ≤ U x t := by
  rw [U_eq x t hx]
  have := div_nonneg (sub_nonneg.mpr ht) (denom_pos hx).le
  linarith

theorem U_mono_base {x z t : ℝ} (hx : 0 < x) (hxz : x ≤ z) (hzt : z ≤ t) :
    U z t ≤ U x t := by
  rw [U_eq z t (hx.trans_le hxz), U_eq x t hx]
  apply add_le_add_right
  exact div_le_div₀ (by linarith) (by linarith) (denom_pos hx) (denom_mono hx.le (hx.le.trans hxz) hxz)

theorem V_mono_base {y z : ℝ} (hy : 0 < y) (hyz : y ≤ z) (t : ℝ) :
    V z t ≤ V y t := by
  unfold V
  rw [U_eq z _ (hy.trans_le hyz), U_eq y _ hy]
  apply add_le_add_right
  apply div_le_div₀ (by have := le_max_right t y; linarith) _ (denom_pos hy)
      (denom_mono hy.le (hy.le.trans hyz) hyz)
  rcases le_total t z with ht | ht
  · rw [max_eq_right ht]; have := le_max_right t y; linarith
  · rw [max_eq_left ht,max_eq_left (hyz.trans ht)]; linarith

theorem A_scaled (m : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    A m x y = (a y * a x ^ (m-1))*(1-I m x y) := by
  unfold A I
  rw [mul_sub,mul_one, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  unfold U V
  unfold U
  dsimp only
  rw [div_pow]
  field_simp [(pos_a hx).ne',(pos_a hy).ne']

private theorem cont_U (x : ℝ) : Continuous (U x) := by unfold U H; fun_prop
private theorem cont_V (y : ℝ) : Continuous (V y) := by unfold V U H; fun_prop

theorem A_sign_move (m : ℕ) {x z y w : ℝ} (hx : 0 < x) (hxz : x < z) (hzw : z ≤ w)
    (hw : w ≤ 1) (hxy : x ≤ y) (hyw : y ≤ w) (hA : A m x y = 0) : 0 < A m z w := by
  have hz := hx.trans hxz
  have hy := hx.trans_le hxy
  have hw0 := hz.trans_le hzw
  have hc₁ : Continuous (fun t => U x t ^ (m-1) * V y t) := ((cont_U x).pow _).mul (cont_V y)
  have hc₂ : Continuous (fun t => U z t ^ (m-1) * V w t) := ((cont_U z).pow _).mul (cont_V w)
  have hn : ∀ t, x ≤ t → 0 < U x t ^ (m-1) * V y t := by
    intro t ht
    exact mul_pos (pow_pos (lt_of_lt_of_le zero_lt_one (one_le_U hx ht)) _)
      (lt_of_lt_of_le zero_lt_one (one_le_U hy (le_max_right t y)))
  have hs : 0 < ∫ t in x..z, U x t ^ (m-1) * V y t :=
    intervalIntegral.integral_pos hxz hc₁.continuousOn (fun t ht => (hn t ht.1.le).le)
      ⟨x, ⟨le_rfl,hxz.le⟩,hn x le_rfl⟩
  have hm : I m z w ≤ ∫ t in z..1, U x t ^ (m-1) * V y t := by
    apply intervalIntegral.integral_mono_on (hzw.trans hw) (hc₂.intervalIntegrable ..)
      (hc₁.intervalIntegrable ..)
    intro t ht
    have hUz := (one_le_U hz ht.1).trans' zero_le_one
    have hVw := (one_le_U hw0 (le_max_right t w)).trans' zero_le_one
    exact mul_le_mul (pow_le_pow_left₀ hUz (U_mono_base hx hxz.le ht.1) _) (V_mono_base hy hyw t)
      hVw (pow_nonneg (zero_le_one.trans (one_le_U hx (hxz.le.trans ht.1))) _)
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hc₁.intervalIntegrable (μ := volume) x z)
    (hc₁.intervalIntegrable (μ := volume) z 1)
  rw [A_scaled _ hx hy] at hA
  rw [A_scaled _ hz hw0]
  have hI : I m x y = 1 := by
    have ha : 0 < a y * a x^(m-1) := mul_pos (pos_a hy) (pow_pos (pos_a hx) _)
    rcases mul_eq_zero.mp hA with h|h
    · exact (ha.ne' h).elim
    · linarith
  unfold I at hI
  exact mul_pos (mul_pos (pos_a hw0) (pow_pos (pos_a hz) _)) (by linarith)

private theorem hasDeriv_a (y : ℝ) : HasDerivAt a (y * exp y) y := by
  unfold a H
  apply (((Real.hasDerivAt_exp y).mul ((hasDerivAt_id y).sub_const 1)).const_add 1).congr_deriv
  dsimp
  ring

private theorem hasDeriv_H (x y : ℝ) : HasDerivAt (H x) (exp x) y := by
  unfold H
  apply ((((hasDerivAt_id y).sub_const 1).const_mul (exp x)).const_add 1).congr_deriv
  simp

private theorem exp_bound (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) : exp 1 * a x ≤ exp x := by
  rw [a_eq_exp_denom]
  have h := denom_mono hx (show (1:ℝ) ∈ Ici 0 by norm_num) hx1
  have h1 : denom 1 = exp (-1) := by unfold denom; ring
  rw [h1] at h
  have he : exp 1 * exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
  have hd : exp 1 * denom x ≤ 1 := by simpa [he] using mul_le_mul_of_nonneg_left h (Real.exp_pos 1).le
  nlinarith [mul_le_mul_of_nonneg_right hd (Real.exp_pos x).le]

private theorem h_diff {x y : ℝ} : H x y = a x + exp x*(y-x) := by unfold H a; unfold H; ring

theorem B_strictMono (m : ℕ) (hm : 1 ≤ m) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    StrictMonoOn (B m x) (Icc x 1) := by
  have hc : Continuous (fun t => H x t ^ m) := by unfold H; fun_prop
  have hd (y : ℝ) : HasDerivAt (B m x)
      ((m:ℝ) * H x y ^ (m-1) * exp x - y * exp y * a x ^ m + H x y ^ m) y := by
    have hi := intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable (a := y) (b := 1))
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    unfold B
    apply ((((hasDeriv_H x y).pow m).sub ((hasDeriv_a y).mul_const (a x ^ m))).sub hi).congr_deriv
    ring
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) (fun y _ => (hd y).continuousAt.continuousWithinAt)
  intro y hy
  rw [interior_Icc] at hy
  rw [(hd y).deriv]
  have hay := nonneg_a hx
  have hHp : 0 < H x y := by rw [h_diff]; nlinarith [mul_pos (Real.exp_pos x) (sub_pos.mpr hy.1)]
  have hHa : a x ≤ H x y := by rw [h_diff]; nlinarith [mul_nonneg (Real.exp_pos x).le (sub_nonneg.mpr hy.1.le)]
  have hE : y * exp y ≤ exp 1 := by
    calc y * exp y ≤ 1 * exp 1 := mul_le_mul hy.2.le (Real.exp_le_exp.mpr hy.2.le) (Real.exp_pos y).le zero_le_one
         _ = _ := one_mul _
  have hM : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hN : a x ^ m = a x ^ (m - 1) * a x := by
    conv_lhs => rw [show m = m - 1 + 1 by omega]
    rw [pow_succ]
  have hcmp : y * exp y * a x ^ m ≤ (m:ℝ) * H x y ^ (m-1) * exp x := by
    calc y * exp y * a x ^ m ≤ exp 1 * a x ^ m := mul_le_mul_of_nonneg_right hE (pow_nonneg hay _)
         _ = a x ^ (m-1) * (exp 1 * a x) := by rw [hN]; ring
         _ ≤ H x y^(m-1) * exp x := mul_le_mul (pow_le_pow_left₀ hay hHa _) (exp_bound x hx hx1)
            (mul_nonneg (Real.exp_pos _).le hay) (pow_nonneg hHp.le _)
         _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hM (mul_nonneg (pow_nonneg hHp.le (m-1)) (Real.exp_pos x).le)]
  linarith [pow_pos hHp m]

end Showcase

namespace Showcase

open Real Set MeasureTheory
open scoped Interval

private theorem move_a_mono : StrictMonoOn a (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  · unfold a H; fun_prop
  intro x hx
  rw [interior_Ici] at hx
  have hd : HasDerivAt a (x * exp x) x := by
    unfold a H
    convert! (hasDerivAt_const x 1).add
      ((Real.hasDerivAt_exp x).mul ((hasDerivAt_id x).sub_const 1)) using 1
    simp
    ring
  rw [hd.deriv]
  exact mul_pos hx (exp_pos x)

private theorem move_pos_a {x : ℝ} (hx : 0 < x) : 0 < a x := by
  have := move_a_mono (show (0:ℝ) ∈ Ici 0 by simp) (show x ∈ Ici 0 from hx.le) hx
  simpa [a,H] using this

private theorem move_pos_H {x t : ℝ} (hx : 0 < x) (hxt : x ≤ t) : 0 < H x t := by
  have h := move_pos_a hx
  unfold a H at *
  nlinarith [mul_nonneg (exp_pos x).le (sub_nonneg.mpr hxt)]

private noncomputable def moveJ (m : ℕ) (x y : ℝ) :=
  a y * (a x / H x y)^m + ∫ t in y..1, (H x t / H x y)^m

private theorem moveB_eq (m : ℕ) {x y : ℝ} (h : H x y ≠ 0) :
    B m x y = H x y ^ m * (1 - moveJ m x y) := by
  unfold B moveJ
  rw [mul_sub, mul_one, mul_add, ← intervalIntegral.integral_const_mul]
  have hF : (fun t : ℝ => H x y ^ m * (H x t / H x y) ^ m) = fun t => H x t ^ m := by
    funext t
    rw [← mul_pow]
    field_simp
  rw [hF, div_pow]
  field_simp
  ring

theorem B_sign_move (m : ℕ) {x z y : ℝ} (hx : 0 < x) (hxz : x ≤ z)
    (hzy : z ≤ y) (hy : y ≤ 1) (hB : B m x y < 0) : B m z y < 0 := by
  have hz := hx.trans_le hxz
  have hxy := hxz.trans hzy
  have h₁ := move_pos_H hx hxy
  have h₂ := move_pos_H hz hzy
  have hexp := exp_le_exp.mpr hxz
  have hbase : H z y ≤ H x y := by
    unfold H
    exact add_le_add_right (mul_le_mul_of_nonpos_right hexp (sub_nonpos.mpr hy)) 1
  have hrat : a x / H x y ≤ a z / H z y := by
    apply div_le_div₀ (move_pos_a hz).le (move_a_mono.monotoneOn hx.le hz.le hxz) h₂ hbase
  have hnum : 0 ≤ a x / H x y := div_nonneg (move_pos_a hx).le h₁.le
  have hfirst := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnum hrat m)
    (move_pos_a (hz.trans_le hzy)).le
  have hr (t : ℝ) (ht : y ≤ t) : H x t / H x y ≤ H z t / H z y := by
    apply (div_le_div_iff₀ h₁ h₂).mpr
    unfold H
    nlinarith [mul_nonneg (sub_nonneg.mpr hexp) (sub_nonneg.mpr ht)]
  have hint : (∫ t in y..1, (H x t / H x y)^m) ≤ ∫ t in y..1, (H z t / H z y)^m := by
    apply intervalIntegral.integral_mono_on hy
    · exact (show Continuous (fun t => (H x t / H x y)^m) by unfold H; fun_prop).intervalIntegrable ..
    · exact (show Continuous (fun t => (H z t / H z y)^m) by unfold H; fun_prop).intervalIntegrable ..
    intro t ht
    apply pow_le_pow_left₀ (div_nonneg (move_pos_H hx (hxy.trans ht.1)).le h₁.le) (hr t ht.1)
  have hJ : moveJ m x y ≤ moveJ m z y := add_le_add hfirst hint
  rw [moveB_eq m h₁.ne'] at hB
  rw [moveB_eq m h₂.ne']
  have hneg : 1 - moveJ m x y < 0 := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonneg (pow_pos h₁ m).le h)) hB
  apply mul_neg_of_pos_of_neg (pow_pos h₂ m)
  linarith

end Showcase

namespace FelixCurve

open Set

/-- A uniquely determined point of a compact fibre varies continuously if its graph
is closed. This formulation permits the admissible fibre interval to vary. -/
theorem continuous_of_closed_unique {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] (R : X → Y → Prop)
    (hclosed : IsClosed {p : X × Y | R p.1 p.2}) (f : X → Y)
    (hf : ∀ x y, R x y ↔ f x = y) : Continuous f := by
  refine continuous_iff_isClosed.mpr (fun s hs => ?_)
  have closedImage := isClosedMap_fst_of_compactSpace _
    (hclosed.inter (hs.preimage (continuous_snd : Continuous (Prod.snd : X × Y → Y))))
  convert closedImage using 1
  ext x
  constructor
  · intro hx
    exact ⟨(x, f x), ⟨(hf _ _).2 rfl, hx⟩, rfl⟩
  · rintro ⟨⟨x', y⟩, ⟨hr, hys⟩, rfl⟩
    change f x' ∈ s
    rw [(hf x' y).1 hr]
    exact hys

/-- Endpoint signs and strict monotonicity give the unique zero on one fibre. -/
theorem unique_zero_interval (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hm : StrictMonoOn f (Icc a b))
    (ha : f a ≤ 0) (hb : 0 ≤ f b) : ∃! y, y ∈ Icc a b ∧ f y = 0 := by
  obtain ⟨y, hy, he⟩ := intermediate_value_Icc hab hc ⟨ha, hb⟩
  exact ⟨y, ⟨hy, he⟩, fun z hz => hm.injOn hz.1 hy (hz.2.trans he.symm)⟩


/-- First crossing from a negative to a positive value. -/
theorem first_zero {Q : ℝ → ℝ} (hc : Continuous Q) (h0 : Q 0 < 0)
    (h1 : 0 < Q 1) : ∃ u ∈ Ioo (0 : ℝ) 1, Q u = 0 ∧ ∀ x ∈ Icc 0 u, Q x ≤ 0 := by
  let Z := Icc (0 : ℝ) 1 ∩ Q ⁻¹' {0}
  have hcomp : IsCompact Z := isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  obtain ⟨w, hw, he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    hc.continuousOn ⟨h0.le, h1.le⟩
  have hne : Z.Nonempty := ⟨w, hw, he⟩
  obtain ⟨u, hu, hmin⟩ := hcomp.exists_isMinOn hne (f := id) continuous_id.continuousOn
  obtain ⟨⟨hu0, hu1⟩, heq : Q u = 0⟩ := hu
  have hu0' : 0 < u := lt_of_le_of_ne hu0 (fun h => by rw [← h] at heq; linarith)
  have hu1' : u < 1 := lt_of_le_of_ne hu1 (fun h => by rw [h] at heq; linarith)
  refine ⟨u, ⟨hu0',hu1'⟩, heq, fun x hx => ?_⟩
  by_contra! hn
  obtain ⟨v, hv, he⟩ := intermediate_value_Ioo hx.1 hc.continuousOn ⟨h0, hn⟩
  have hvz : v ∈ Z := ⟨⟨hv.1.le, hv.2.le.trans (hx.2.trans hu1)⟩, he⟩
  have hle : u ≤ v := hmin hvz
  linarith [hv.2, hx.2]

/-- Continuous zero of the increasing vertical sections in the triangle cut off at u,
and a common zero when the second function changes sign along it. -/
theorem exists_common_zero (A B : ℝ → ℝ → ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hA : Continuous (fun p : ℝ × ℝ => A p.1 p.2))
    (hB : Continuous (fun p : ℝ × ℝ => B p.1 p.2))
    (hleft : ∀ x ∈ Icc 0 u, B x x < 0) (hright : ∀ x ∈ Icc 0 u, 0 < B x 1)
    (hmono : ∀ x ∈ Icc 0 u, StrictMonoOn (B x) (Icc x 1))
    (hstart : ∀ y ∈ Ioo (0 : ℝ) 1, B 0 y = 0 → A 0 y < 0)
    (hend : ∀ y ∈ Ioo u 1, B u y = 0 → 0 < A u y) :
    ∃ x ∈ Ioo (0 : ℝ) u, ∃ y ∈ Ioo x 1, A x y = 0 ∧ B x y = 0 := by
  classical
  let X := Icc (0 : ℝ) u
  let Y := Icc (0 : ℝ) 1
  have root (x : X) : ∃! y : ℝ, y ∈ Icc (x : ℝ) 1 ∧ B x y = 0 := by
    apply unique_zero_interval (B x) (x.2.2.trans hu.2.le)
    · exact (hB.comp (continuous_const.prodMk continuous_id)).continuousOn
    · exact hmono x x.2
    · exact (hleft x x.2).le
    · exact (hright x x.2).le
  choose g hg hguniq using root
  let f (x : X) : Y := ⟨g x, x.2.1.trans (hg x).1.1, (hg x).1.2⟩
  have strict (x : X) : g x ∈ Ioo (x : ℝ) 1 := by
    obtain ⟨⟨lo, hi⟩, eqn⟩ := hg x
    refine ⟨lt_of_le_of_ne lo ?_, lt_of_le_of_ne hi ?_⟩
    · intro he
      rw [← he] at eqn
      exact (hleft x x.2).ne eqn
    · intro he
      rw [he] at eqn
      exact (hright x x.2).ne' eqn
  have hxf : Continuous (fun p : X × Y => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hyf : Continuous (fun p : X × Y => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hf : Continuous f := by
    apply continuous_of_closed_unique
      (fun (x : X) (y : Y) => (x : ℝ) ≤ (y : ℝ) ∧ B x y = 0)
    · exact (isClosed_le hxf hyf).inter (isClosed_eq (hB.comp (hxf.prodMk hyf)) continuous_const)
    · intro x y
      constructor
      · intro h
        apply Subtype.ext
        exact (hguniq x y ⟨⟨h.1,y.2.2⟩, h.2⟩).symm
      · rintro rfl
        exact ⟨(hg x).1.1, (hg x).2⟩
  let value (x : ℝ) := if hx : x ∈ X then A x (f ⟨x,hx⟩) else 0
  have atX (x : X) : value x = A x (g x) := dif_pos x.2
  have hc : ContinuousOn value X := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert hA.comp (continuous_subtype_val.prodMk (continuous_subtype_val.comp hf)) using 1
    funext x
    exact atX x
  let x0 : X := ⟨0, le_rfl, hu.1.le⟩
  let xu : X := ⟨u, hu.1.le,le_rfl⟩
  have h0 : value 0 < 0 := (atX x0).trans_lt (hstart (g x0) (strict x0) (hg x0).2)
  have h1 : 0 < value u := (hend (g xu) (strict xu) (hg xu).2).trans_eq (atX xu).symm
  obtain ⟨x, hx, he⟩ := intermediate_value_Ioo hu.1.le hc ⟨h0,h1⟩
  let z : X := ⟨x, hx.1.le,hx.2.le⟩
  exact ⟨x,hx,g z,strict z,(atX z).symm.trans he,(hg z).2⟩


/-- Two different horizontal coordinates force opposite comparisons of the two
vertical coordinates, using the normalized integral inequalities. -/
theorem common_zero_unique (A B : ℝ → ℝ → ℝ)
    (hinc : ∀ x ∈ Ioo (0 : ℝ) 1, StrictMonoOn (B x) (Icc x 1))
    (ha : ∀ {x₁ x₂ y₁ y₂ : ℝ}, 0 < x₁ → x₁ < x₂ → x₁ < y₁ → x₂ < y₂ →
      y₁ ≤ y₂ → y₂ ≤ 1 → A x₁ y₁ = 0 → 0 < A x₂ y₂)
    (hb : ∀ {x₁ x₂ y : ℝ}, 0 < x₁ → x₁ < x₂ → x₂ < y → y ≤ 1 →
      B x₁ y < 0 → B x₂ y < 0)
    {x₁ x₂ y₁ y₂ : ℝ} (hx₁ : 0 < x₁) (hxy₁ : x₁ < y₁) (hy₁ : y₁ ≤ 1)
    (hx₂ : 0 < x₂) (hxy₂ : x₂ < y₂) (hy₂ : y₂ ≤ 1)
    (ha₁ : A x₁ y₁ = 0) (hb₁ : B x₁ y₁ = 0)
    (ha₂ : A x₂ y₂ = 0) (hb₂ : B x₂ y₂ = 0) : x₁ = x₂ ∧ y₁ = y₂ := by
  have notLess {x X y Y : ℝ} (hx : 0 < x) (hxy : x < y) (hY : y ≤ 1)
      (hxY : X < Y) (hYY : Y ≤ 1) (hA : A x y = 0) (hB : B x y = 0)
      (hA' : A X Y = 0) (hB' : B X Y = 0) (hlt : x < X) : False := by
    by_cases hc : y ≤ Y
    · have h := ha hx hlt hxy hxY hc hYY hA
      linarith
    · have h := hinc x ⟨hx,hxy.trans_le hY⟩
        (show Y ∈ Icc x 1 from ⟨(hlt.trans hxY).le,hYY⟩)
        (show y ∈ Icc x 1 from ⟨hxy.le,hY⟩) (lt_of_not_ge hc)
      have h' := hb hx hlt hxY hYY (h.trans_eq hB)
      linarith
  obtain lt | eq | gt := lt_trichotomy x₁ x₂
  · exact (notLess hx₁ hxy₁ hy₁ hxy₂ hy₂ ha₁ hb₁ ha₂ hb₂ lt).elim
  · subst x₂
    exact ⟨rfl, (hinc _ ⟨hx₁,hxy₁.trans_le hy₁⟩).injOn
      ⟨hxy₁.le,hy₁⟩ ⟨hxy₂.le,hy₂⟩ (hb₁.trans hb₂.symm)⟩
  · exact (notLess hx₂ hxy₂ hy₂ hxy₁ hy₁ ha₂ hb₂ ha₁ hb₁ gt).elim

end FelixCurve

namespace Showcase

open Set

private theorem solution_at (k : ℕ) :
    ∃! p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧ p.1 < p.2 ∧
      OMA.S_mo_396478.IsSol (k + 2) p := by
  let m := k + 1
  have hm : 1 ≤ m := Nat.le_add_left 1 k
  have hq0 : Q m 0 < 0 := by
    rw [algebra_Q_zero (by omega : 0 < m)]
    exact neg_neg_of_pos (by positivity)
  have hq1 : 0 < Q m 1 := by rw [algebra_Q_one]; norm_num
  obtain ⟨u, hu, hQu, hQu'⟩ := FelixCurve.first_zero (algebra_cont_Q m) hq0 hq1
  have topright {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) : 0 < B m t 1 := by
    rw [algebra_B_one]
    have hn : 0 ≤ a t := by
      rcases ht.eq_or_lt with he | hp
      · rw [← he]; simp [a, H]
      · exact (pos_a hp).le
    have hlt : a t < 1 := by
      unfold a H
      linarith [mul_neg_of_pos_of_neg (Real.exp_pos t) (sub_neg.mpr ht1)]
    exact sub_pos.mpr (pow_lt_one₀ hn hlt (by omega : m ≠ 0))
  have diag (t : ℝ) (ht : t ∈ Icc 0 u) : B m t t < 0 := by
    rw [algebra_B_diag]
    rcases ht.1.eq_or_lt with h | h
    · rw [← h]
      simp [a, H]
      exact hq0
    · exact sub_neg.mpr ((hQu' t ht).trans_lt (pow_pos (pos_a h) _))
  obtain ⟨x, hx, y, hy, hAx, hBx⟩ := FelixCurve.exists_common_zero (A m) (B m) hu
    (algebra_cont_A m) (algebra_cont_B m) diag (fun t ht => topright ht.1 (ht.2.trans_lt hu.2))
    (fun t ht => B_strictMono m hm ht.1 (ht.2.trans hu.2.le))
    (fun t ht _ => A_zero_neg m ht.1 ht.2)
    (fun t ht _ => A_pos_of_Q_zero hm hu.1 ht.1 ht.2 hQu)
  have hx1 := hx.2.trans hu.2
  refine ⟨(x,y), ⟨⟨hx.1.le,hx1.le⟩,⟨(hx.1.trans hy.1).le,hy.2.le⟩,hy.1,
    (algebra_iff k hx.1.le hy.1 hy.2.le).mpr ⟨hAx,hBx⟩⟩, ?_⟩
  rintro ⟨z,w⟩ ⟨hz,hw,hzw,hs⟩
  obtain ⟨hAz,hBz⟩ := (algebra_iff k hz.1 hzw hw.2).mp hs
  have hw' : w < 1 := lt_of_le_of_ne hw.2 (fun he => by
    subst w
    exact (topright hz.1 hzw).ne' hBz)
  have hz' : 0 < z := lt_of_le_of_ne hz.1 (fun he => by
    subst z
    exact (A_zero_neg m hzw hw').ne hAz)
  have h := FelixCurve.common_zero_unique (A m) (B m)
    (fun t ht => B_strictMono m hm ht.1.le ht.2.le)
    (fun h₁ h₂ h₃ h₄ h₅ h₆ => A_sign_move m h₁ h₂ h₄.le h₆ h₃.le h₅)
    (fun h₁ h₂ h₃ h₄ => B_sign_move m h₁ h₂.le h₃.le h₄)
    hz' hzw hw.2 hx.1 hy.1 hy.2.le hAz hBz hAx hBx
  exact Prod.ext h.1 h.2

end Showcase

theorem OMA.solution : type_of% @OMA.S_mo_396478.main := by
  rintro (_ | _ | k) hn
  · omega
  · omega
  · exact Showcase.solution_at k
