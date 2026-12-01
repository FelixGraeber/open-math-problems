import OMAStatements.S_mo_480882
import Mathlib

/-!
# Equality of normalized Newton expansions

At the common base point 1, the Taylor coefficients are elementary symmetric
polynomials in the reciprocal node shifts. The first differing node separates
the two diagonal coefficients uniformly relative to the larger leading product.
The other coefficients are controlled by binomial multiples of that product.
A factorial weight turns the resulting upper-triangular estimate into a strict
contraction, forcing the expansion to terminate.

The original question is due to Deepti. Aryan-Poonacha recorded the affirmative
answer in the merged statement. This is an independent proof by coefficient
comparison. Parton69 reported a concurrent proof using roots of unity.
-/

section

open scoped BigOperators
namespace FelixNewton

noncomputable def e (x : ℕ → ℝ) (k n : ℕ) : ℝ :=
  ∑ s ∈ (Finset.range k).powersetCard n, ∏ j ∈ s, x j

end FelixNewton

end

section

open scoped BigOperators
open Finset

namespace FelixNewton

theorem prod_eq_sum_e (x : ℕ → ℝ) (k : ℕ) (w : ℂ) :
    (∏ j ∈ range k, (1 + (x j : ℂ) * w)) =
      ∑ n ∈ range (k+1), (e x k n : ℂ) * w ^ n := by
  classical
  rw [Finset.prod_one_add, Finset.sum_powerset, card_range]
  apply sum_congr rfl
  intro n hn
  simp only [e, Complex.ofReal_sum, Complex.ofReal_prod, Finset.sum_mul]
  apply sum_congr rfl
  intro s hs
  rw [prod_mul_distrib, prod_const, (mem_powersetCard.mp hs).2]

theorem e_mono {x y : ℕ → ℝ} (hy : ∀ j, 0 ≤ y j) (hxy : ∀ j, y j ≤ x j) (k n : ℕ) :
    e y k n ≤ e x k n :=
  sum_le_sum fun _ _ => prod_le_prod (fun j _ => hy j) (fun j _ => hxy j)

theorem e_nonneg {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j) (k n : ℕ) : 0 ≤ e x k n :=
  sum_nonneg fun _ _ => prod_nonneg fun j _ => hx j

theorem e_vanish (x : ℕ → ℝ) {k n : ℕ} (h : k<n) : e x k n = 0 := by
  simp [e, powersetCard_eq_empty.mpr (by simpa using h : (range k).card < n)]

theorem hasSum_e (x : ℕ → ℝ) (k : ℕ) (w : ℂ) :
    HasSum (fun n : ℕ => (e x k n : ℂ) * w ^ n) (∏ j ∈ range k, (1+(x j : ℂ)*w)) := by
  rw [prod_eq_sum_e]
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  simp only [mem_range, not_lt] at hn
  simp [e_vanish x (show k < n by omega)]

theorem e_diag (x : ℕ → ℝ) (n : ℕ) : e x n n = ∏ j ∈ range n, x j := by
  have h : (range n).powersetCard n = {range n} := by simpa using powersetCard_self (range n)
  simp [e,h]

private theorem point_min {n : ℕ} (f : Fin n ↪o ℕ) (i : Fin n) : i.val ≤ f i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt (by simpa using ih) (f.strictMono Fin.castSucc_lt_succ))

theorem e_upper {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j) (hm : Antitone x) (k n : ℕ) :
    e x k n ≤ (k.choose n : ℝ) * ∏ j ∈ range n, x j := by
  classical
  calc
    e x k n ≤ ∑ _s ∈ (range k).powersetCard n, ∏ j ∈ range n, x j := by
      apply sum_le_sum
      intro s hs
      have hc := (mem_powersetCard.mp hs).2
      let f := s.orderEmbOfFin hc
      calc
        (∏ j ∈ s, x j) = ∏ i : Fin n, x (f i) := by
          rw [← s.map_orderEmbOfFin_univ hc, prod_map]
          rfl
        _ ≤ ∏ i : Fin n, x i := prod_le_prod (fun i _ => hx _) (fun i _ => hm (point_min f i))
        _ = _ := Fin.prod_univ_eq_prod_range x n
    _ = _ := by simp [nsmul_eq_mul]

theorem diag_gap {x y : ℕ → ℝ} (hx : ∀ j, 0 < x j) (hy : ∀ j, 0 ≤ y j)
    (hxy : ∀ j, y j ≤ x j) {m n : ℕ} (hm : m < n) :
    (1-y m/x m) * (∏ j ∈ range n, x j) ≤ e x n n - e y n n := by
  rw [e_diag, e_diag]
  have hmem : m ∈ range n := mem_range.mpr hm
  rw [← (range n).mul_prod_erase x hmem, ← (range n).mul_prod_erase y hmem]
  have hp := prod_le_prod (s := (range n).erase m) (fun i _ => hy i) (fun i _ => hxy i)
  have ht := mul_le_mul_of_nonneg_left hp (hy m)
  have h0 := hx m
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right ht h0.le]

end FelixNewton

end

section

open Filter Set
open scoped Topology

namespace FelixNewton

private theorem weighted_bound (c : ℕ → ℂ) (q C R : ℝ) (hq : q ∈ Ioo 0 1) (hR : 0 < R)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ C * q ^ ((n : ℝ)^2 / 3)) :
    ∀ᶠ n : ℕ in atTop, (n.factorial : ℝ) * R^n * ‖c n‖ ≤ C := by
  let r : ℝ := q ^ (1/3:ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos hq.1 _
  have hr' : r < 1 := Real.rpow_lt_one hq.1.le hq.2 (by norm_num)
  have H := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (by rwa [abs_of_pos hr] :
    |r| < 1)).mul_const R
  simp only [pow_one, zero_mul] at H
  have hc0 := hc 0
  norm_num at hc0
  have hC : 0 ≤ C := (norm_nonneg _).trans hc0
  filter_upwards [H.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with n hn
  have hfac : (n.factorial : ℝ) ≤ (n:ℝ)^n := by exact_mod_cast n.factorial_le_pow
  have hpow : q ^ ((n:ℝ)^2 / 3) = (r^n)^n := by
    simp only [r, ← Real.rpow_mul_natCast hq.1.le]
    congr 1; ring
  calc
    _ ≤ (n:ℝ)^n * R^n * (C * (r^n)^n) := by rw [← hpow]; gcongr; apply hc
    _ = C * ((n:ℝ) * r^n * R)^n := by rw [mul_pow,mul_pow]; ring
    _ ≤ C * 1 := by gcongr; exact pow_le_one₀ (by positivity) hn.le
    _ = C := mul_one _

theorem summable_norm_two_pow (c : ℕ → ℂ) (q C : ℝ) (hq : q ∈ Ioo 0 1)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ C * q ^ ((n : ℝ)^2 / 3)) :
    Summable (fun k : ℕ => ‖c k‖ * (2:ℝ)^k) := by
  have hs := (summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).mul_left C
  apply hs.of_norm_bounded_eventually_nat
  filter_upwards [weighted_bound c q C 4 hq (by norm_num) hc] with n hn
  rw [Real.norm_of_nonneg (by positivity)]
  have hfac : (1:ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  have ha : (4:ℝ)^n * ‖c n‖ ≤ C :=
    (show (4:ℝ)^n * ‖c n‖ ≤ (n.factorial : ℝ) * 4^n * ‖c n‖ by
      gcongr; exact le_mul_of_one_le_left (by positivity) hfac).trans hn
  calc
    _ = (4^n * ‖c n‖) * (1/2:ℝ)^n := by rw [mul_right_comm, ← mul_pow]; norm_num [mul_comm]
    _ ≤ _ := by gcongr

theorem tail_vanish (c : ℕ → ℂ) (q C δ : ℝ) (hq : q ∈ Ioo 0 1) (hd : 0 < δ)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ C * q ^ ((n : ℝ)^2 / 3))
    (hrow : ∀ᶠ n : ℕ in atTop, δ * ‖c n‖ ≤
      ∑' t : ℕ, ((n+t+1).choose n : ℝ) * ‖c (n+t+1)‖) :
    ∀ᶠ n : ℕ in atTop, c n = 0 := by
  let R := 1 + 2 / δ
  have hr : 1 < R := by dsimp [R]; linarith [show 0 < 2 / δ by positivity]
  have hr0 := zero_lt_one.trans hr
  let w := fun n : ℕ => (n.factorial : ℝ) * R^n * ‖c n‖
  have hw (n : ℕ) : 0 ≤ w n := by dsimp [w]; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((weighted_bound c q C R hq hr0 hc).and hrow)
  let S := w '' Ici N
  have hS : S.Nonempty := ⟨w N, N, mem_Ici.mpr le_rfl, rfl⟩
  have hb : BddAbove S := ⟨C, by rintro _ ⟨n,hn,rfl⟩; exact (hN n hn).1⟩
  let M := sSup S
  have hM (n : ℕ) (hn : N ≤ n) : w n ≤ M := le_csSup hb ⟨n,hn,rfl⟩
  have hM0 : 0 ≤ M := (hw N).trans (hM N le_rfl)
  have hey (n : ℕ) (hn : N ≤ n) : δ * w n ≤ (δ/2)*M := by
    let A := (n.factorial : ℝ) * R^n
    have hA : 0 < A := by dsimp [A]; positivity
    have hterm (t : ℕ) :
        A * (((n+t+1).choose n : ℝ) * ‖c (n+t+1)‖) ≤ (R⁻¹)^t * (R⁻¹*M) := by
      have hf : ((n+t+1).choose n : ℝ) * (n.factorial : ℝ) * ((t+1).factorial : ℝ) =
          ((n+t+1).factorial : ℝ) := by
        exact_mod_cast (show (n+t+1).choose n * n.factorial * (t+1).factorial = _ from
          by simpa [Nat.add_assoc] using Nat.choose_mul_factorial_mul_factorial (show n ≤ n+t+1 by omega))
      have h1 : (1:ℝ) ≤ (t+1).factorial := by exact_mod_cast Nat.factorial_pos (t+1)
      have hle : ((n+t+1).choose n : ℝ) * (n.factorial : ℝ) ≤ ((n+t+1).factorial : ℝ) := by
        rw [← hf]; exact le_mul_of_one_le_right (by positivity) h1
      have hz := hM (n+t+1) (by omega)
      calc
        _ ≤ (R⁻¹)^t * (R⁻¹ * w (n+t+1)) := by
          simp only [w, pow_succ, pow_add, inv_pow, A]
          field_simp
          nlinarith [mul_le_mul_of_nonneg_right hle (show 0 ≤ R^n * ‖c (n+t+1)‖ by positivity)]
        _ ≤ _ := by gcongr
    have hg := (summable_geometric_of_lt_one (inv_nonneg.mpr hr0.le) (inv_lt_one_of_one_lt₀ hr)).mul_right (R⁻¹*M)
    have hs := Summable.of_nonneg_of_le (fun t : ℕ => show 0 ≤ A * (((n+t+1).choose n : ℝ) * ‖c (n+t+1)‖) by positivity) hterm hg
    calc
      δ * w n = A * (δ * ‖c n‖) := by dsimp [w,A]; ring
      _ ≤ A * ∑' t : ℕ, ((n+t+1).choose n : ℝ) * ‖c (n+t+1)‖ := by gcongr; exact (hN n hn).2
      _ = _ := (tsum_mul_left).symm
      _ ≤ ∑' t : ℕ, (R⁻¹)^t * (R⁻¹*M) := hs.tsum_le_tsum hterm hg
      _ = (δ/2)*M := by
        rw [tsum_mul_right, tsum_geometric_of_lt_one (inv_nonneg.mpr hr0.le) (inv_lt_one_of_one_lt₀ hr)]
        dsimp [R]; field_simp; ring
  have hsup : M ≤ M/2 := by
    apply csSup_le hS
    rintro _ ⟨n,hn,rfl⟩
    have h := hey n hn
    nlinarith
  filter_upwards [eventually_ge_atTop N] with n hn
  have hzero : w n = 0 := by have := hM n hn; have := hw n; linarith
  simpa [w, Nat.factorial_ne_zero, hr0.ne'] using hzero

end FelixNewton

end

section

open Filter Finset
open scoped Topology BigOperators
open OMA.S_mo_480882

namespace FelixNewton

private theorem majorant (c : ℕ → ℂ) (x : ℕ → ℝ)
    (hc : Summable (fun k : ℕ => ‖c k‖ * (2 : ℝ)^k))
    (hx : ∀ j, 0 ≤ x j) (hx' : ∀ j, x j ≤ 1) :
    Summable (fun p : ℕ × ℕ => ‖c p.1‖ * e x p.1 p.2) := by
  have hrow (k : ℕ) : HasSum (fun n => e x k n) (∏ j ∈ range k, (1+x j)) := by
    apply Complex.hasSum_ofReal.mp
    simpa using hasSum_e x k 1
  apply (summable_prod_of_nonneg fun p => mul_nonneg (norm_nonneg _) (e_nonneg hx _ _)).mpr
  refine ⟨fun k => ((hrow k).mul_left ‖c k‖).summable, ?_⟩
  apply Summable.of_nonneg_of_le (fun k => tsum_nonneg fun n => mul_nonneg (norm_nonneg _) (e_nonneg hx _ _)) _ hc
  intro k
  rw [((hrow k).mul_left ‖c k‖).tsum_eq]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ∏ _j ∈ range k, (2 : ℝ) := by
      apply prod_le_prod (fun j _ => by linarith [hx j])
      intro j _
      linarith [hx' j]
    _ = _ := by simp

private noncomputable def coef (c : ℕ → ℂ) (x : ℕ → ℝ) (n : ℕ) :=
  ∑' k : ℕ, c k * (e x k n : ℂ)

set_option maxHeartbeats 850000 in
private theorem series (c : ℕ → ℂ) (a : ℕ → ℝ)
    (hc : Summable (fun k : ℕ => ‖c k‖ * (2 : ℝ)^k)) (ha : ∀ j, 0 ≤ a j) :
    HasFPowerSeriesAt (fun w : ℂ => expansion c a (1+w))
      (FormalMultilinearSeries.ofScalars ℂ (coef c (fun j => 1/(1+a j)))) 0 := by
  let x : ℕ → ℝ := fun j => 1/(1+a j)
  have hx (j) : 0 ≤ x j := by dsimp [x]; positivity [ha j]
  have hx' (j) : x j ≤ 1 := by dsimp [x]; apply (div_le_one (by linarith [ha j])).mpr; linarith [ha j]
  have major := majorant c x hc hx hx'
  have hnorm (k n : ℕ) : ‖c k * (e x k n : ℂ)‖ = ‖c k‖ * e x k n := by
    simp [Real.norm_eq_abs, abs_of_nonneg (e_nonneg hx k n)]
  have hcol (n : ℕ) : Summable (fun k => ‖c k * (e x k n : ℂ)‖) := by
    simpa only [hnorm, Prod.swap_prod_mk] using major.prod_symm.prod_factor n
  have hcoef : Summable (fun n => ‖coef c x n‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ major.prod_symm.prod
    intro n
    simpa only [hnorm, coef, Prod.swap_prod_mk] using norm_tsum_le_tsum_norm (hcol n)
  refine ⟨1, ?_, by norm_num, ?_⟩
  · have hs : Summable (fun n => ‖(FormalMultilinearSeries.ofScalars ℂ (coef c x)) n‖ * ((1 : NNReal) : ℝ)^n) := by
      simpa only [FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one] using hcoef
    exact (FormalMultilinearSeries.ofScalars ℂ (coef c x)).le_radius_of_summable_norm hs
  · intro w hw
    have hw' : ‖w‖ ≤ 1 := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one] at hw
      exact hw.le
    let f (k n : ℕ) := c k * (e x k n : ℂ) * w^n
    have hf : Summable (Function.uncurry f) := by
      apply major.of_norm_bounded
      intro ⟨k,n⟩
      change ‖(c k * (e x k n : ℂ)) * w ^ n‖ ≤ _
      rw [norm_mul, norm_pow, hnorm]
      exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (e_nonneg hx _ _))
        (pow_le_one₀ (norm_nonneg _) hw')
    have hsum (n : ℕ) : ∑' k, f k n = coef c x n * w^n := by
      exact tsum_mul_right
    have hprod (k : ℕ) :
        ∑' n, f k n = c k * ∏ j ∈ range k, (1+w+(a j:ℂ))/(1+(a j:ℂ)) := by
      rw [show (fun n => f k n) = (fun n => c k * ((e x k n : ℂ)*w^n)) by funext n; dsimp [f]; ring,
        ((hasSum_e x k w).mul_left (c k)).tsum_eq]
      congr 1
      apply prod_congr rfl
      intro j _
      have hne : (1+(a j : ℂ)) ≠ 0 := by exact_mod_cast (show (1+a j) ≠ 0 by linarith [ha j])
      dsimp [x]
      push_cast
      field_simp
      ring
    have heq := hf.tsum_comm
    change (∑' n : ℕ, ∑' k : ℕ, f k n) = ∑' k : ℕ, ∑' n : ℕ, f k n at heq
    simp only [hsum, hprod] at heq
    have hconv : Summable (fun n => coef c x n * w^n) := by
      simpa only [← hsum, Prod.swap_prod_mk, Function.uncurry_apply_pair] using hf.prod_symm.prod
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add,
      expansion] using heq ▸ hconv.hasSum

theorem hequality (c : ℕ → ℂ) (a b : ℕ → ℝ)
    (hc : Summable (fun k : ℕ => ‖c k‖ * (2 : ℝ)^k))
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    (he : ∀ z : ℂ, expansion c a z = expansion c b z) (n : ℕ) :
    HasSum (fun k => c k * ((e (fun j => 1/(1+b j)) k n -
      e (fun j => 1/(1+a j)) k n : ℝ) : ℂ)) 0 := by
  have hp := (series c a hc ha).eq_formalMultilinearSeries_of_eventually (series c b hc hb)
    (Filter.Eventually.of_forall fun w => he (1+w))
  have hsame := congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ hp) n
  have H (v : ℕ → ℝ) (hv : ∀ j, 0 ≤ v j) : HasSum
      (fun k => c k * (e (fun j => 1/(1+v j)) k n : ℂ))
      (coef c (fun j => 1/(1+v j)) n) := by
    let x : ℕ → ℝ := fun j => 1/(1+v j)
    have hx (j) : 0 ≤ x j := by dsimp [x]; positivity [hv j]
    have hx' (j) : x j ≤ 1 := by dsimp [x]; apply (div_le_one (by linarith [hv j])).mpr; linarith [hv j]
    have h := (majorant c x hc hx hx').prod_symm.prod_factor n
    apply Summable.hasSum
    apply h.of_norm_bounded
    intro k
    change ‖c k * (e x k n : ℂ)‖ ≤ ‖c k‖ * e x k n
    simp [Real.norm_eq_abs, abs_of_nonneg (e_nonneg hx k n)]
  simpa only [Complex.ofReal_sub, mul_sub, hsame, sub_self] using (H b hb).sub (H a ha)

end FelixNewton

end

section

open scoped BigOperators Topology
open Finset Filter
namespace FelixNewton

theorem row_bound {c : ℕ → ℂ} {x y : ℕ → ℝ} (hx : ∀ j, 0 < x j) (hy : ∀ j, 0 ≤ y j)
    (hxy : ∀ j, y j ≤ x j) (hm : Antitone x) {m n : ℕ} (hmn : m<n)
    (hs : Summable (fun k : ℕ => ‖c k‖ * (2:ℝ)^k))
    (he : HasSum (fun k : ℕ => c k * ((e x k n - e y k n : ℝ) : ℂ)) 0) :
    (1-y m/x m) * ‖c n‖ ≤ ∑' t : ℕ, ((n+t+1).choose n : ℝ) * ‖c (n+t+1)‖ := by
  let P := ∏ j ∈ range n, x j
  let f := fun k : ℕ => c k * ((e x k n - e y k n : ℝ) : ℂ)
  have hP : 0 < P := prod_pos fun i _ => hx i
  have hf : Summable f := he.summable
  have hcoef (k : ℕ) : 0 ≤ e x k n - e y k n := sub_nonneg.mpr (e_mono hy hxy k n)
  have hnorm (k : ℕ) : ‖f k‖ = ‖c k‖ * (e x k n - e y k n) := by
    simp only [f, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hcoef k)]
  have hchoose : Summable (fun k : ℕ => (k.choose n : ℝ) * ‖c k‖) := by
    apply hs.of_nonneg_of_le (fun k => by positivity)
    intro k
    rw [mul_comm ‖c k‖]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact_mod_cast Nat.choose_le_two_pow k n
  have hnach : Summable (fun t : ℕ => ((n+t+1).choose n : ℝ) * ‖c (n+t+1)‖) := by
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using (summable_nat_add_iff (n+1)).2 hchoose
  have hfn : Summable (fun t : ℕ => f (n+t+1)) := by
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using (summable_nat_add_iff (n+1)).2 hf
  have hfin : ∑ k ∈ range n, f k = 0 := by
    apply sum_eq_zero
    intro k hk
    simp [f, e_vanish _ (mem_range.mp hk)]
  have heq := hf.sum_add_tsum_nat_add (n+1)
  rw [sum_range_succ, hfin, zero_add, show ∑' k, f k = 0 from he.tsum_eq] at heq
  have hfns : f n = -(∑' t : ℕ, f (n+t+1)) := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using heq
  apply le_of_mul_le_mul_right _ hP
  calc
    (1-y m / x m) * ‖c n‖ * P ≤ ‖f n‖ := by
      rw [hnorm, mul_right_comm, mul_comm ‖c n‖]
      exact mul_le_mul_of_nonneg_right (diag_gap hx hy hxy hmn) (norm_nonneg _)
    _ = ‖∑' t : ℕ, f (n+t+1)‖ := by rw [hfns, norm_neg]
    _ ≤ ∑' t : ℕ, ‖f (n+t+1)‖ := norm_tsum_le_tsum_norm hfn.norm
    _ ≤ ∑' t : ℕ, (((n+t+1).choose n : ℝ) * ‖c (n+t+1)‖) * P := by
      apply hfn.norm.tsum_le_tsum _ (hnach.mul_right P)
      intro t
      rw [hnorm, mul_right_comm, mul_comm _ ‖c _‖]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (sub_le_self _ (e_nonneg hy _ _)).trans (e_upper (fun j => (hx j).le) hm _ _)
    _ = _ := tsum_mul_right

theorem polynomial_of_vanish (c : ℕ → ℂ) (a : ℕ → ℝ) (hc : ∀ᶠ n : ℕ in atTop, c n = 0) :
    ∃ p : Polynomial ℂ, ∀ z : ℂ, OMA.S_mo_480882.expansion c a z = p.eval z := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hc
  refine ⟨∑ k ∈ range N, Polynomial.C (c k) * ∏ j ∈ range k,
    (Polynomial.X + Polynomial.C (a j : ℂ)) * Polynomial.C ((1+(a j : ℂ))⁻¹), ?_⟩
  intro z
  unfold OMA.S_mo_480882.expansion
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_add,
    Polynomial.eval_X, ← div_eq_mul_inv]
  apply tsum_eq_sum
  intro k hk
  simp [hN k (by simpa using hk)]

end FelixNewton

end

section

open scoped Topology
open Filter FelixNewton

theorem OMA.solution : type_of% @OMA.S_mo_480882.main := by
  intro q C hq c hc a b ha hb _hma hmb _hca _hcb hba heq
  by_cases hsame : ∀ k, a k = b k
  · exact Or.inr hsame
  push Not at hsame
  obtain ⟨m,hd⟩ := hsame
  have habm : b m < a m := lt_of_le_of_ne (hba m) (Ne.symm hd)
  let x := fun j => 1 / (1 + b j)
  let y := fun j => 1 / (1 + a j)
  have hx (j : ℕ) : 0 < x j := by dsimp [x]; positivity [hb j]
  have hy (j : ℕ) : 0 ≤ y j := by dsimp [y]; positivity [ha j]
  have hxy (j : ℕ) : y j ≤ x j :=
    one_div_le_one_div_of_le (by linarith [hb j]) (by linarith [hba j])
  have ham : Antitone x := fun i j hij =>
    one_div_le_one_div_of_le (by linarith [hb i]) (by linarith [hmb hij])
  have hgap : y m < x m := one_div_lt_one_div_of_lt (by linarith [hb m]) (by linarith)
  have hdelta : 0 < 1 - y m / x m := sub_pos.mpr ((div_lt_one (hx m)).mpr hgap)
  have hs := summable_norm_two_pow c q C hq hc
  apply Or.inl
  apply polynomial_of_vanish
  apply tail_vanish c q C (1 - y m / x m) hq hdelta hc
  filter_upwards [eventually_gt_atTop m] with n hn
  exact row_bound hx hy hxy ham hn hs (hequality c a b hs ha hb heq n)

end

