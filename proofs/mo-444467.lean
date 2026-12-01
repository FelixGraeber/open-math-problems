import OMAStatements.S_mo_444467
import Mathlib

/-!
# Fourier ordering for variance-one exponential-power densities

Tanya Vladi's question compares two shape parameters at every real frequency.
Korolev's exponential-power scale-mixture theorem (Mathematics, 2020, Proposition 1,
equation (10), and Corollary 1; DOI 10.3390/math8111918) gives a probabilistic
proof by Jensen's inequality. We prove the comparison directly in Lean by
approximating each stretched exponential by positive discrete mixtures.
The binomial series of 1 - (1-z)^u provides the weights. An integrable
envelope controls their masses, second moments, and cosine transforms.
-/

noncomputable section
open MeasureTheory

namespace FelixEP

def ker (q x : ℝ) : ℝ := Real.exp (- |x| ^ q)
def mass (q : ℝ) : ℝ := ∫ x : ℝ, ker q x
def second (q : ℝ) : ℝ := ∫ x : ℝ, x ^ 2 * ker q x
def cosInt (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x : ℝ, f x * Real.cos (t*x)
def rawCF (q t : ℝ) : ℝ := cosInt (ker q) t / mass q

end FelixEP

end

noncomputable section
open MeasureTheory Set Real OMA.S_mo_444467
open scoped FourierTransform

namespace FelixEP

theorem mass_gamma {q : ℝ} (hq : 0 < q) : mass q = 2 / q * Real.Gamma (1/q) := by
  change (∫ x : ℝ, Real.exp (- |x| ^ q)) = _
  rw [integral_comp_abs (f := fun x : ℝ => Real.exp (-x ^ q))]
  rw [integral_exp_neg_rpow hq, Real.Gamma_add_one (one_div_pos.mpr hq).ne']
  ring

theorem second_gamma {q : ℝ} (hq : 0 < q) : second q = 2 / q * Real.Gamma (3/q) := by
  have h := integral_comp_abs (f := fun x : ℝ => x ^ (2:ℝ) * Real.exp (-x ^ q))
  simp only [Real.rpow_two, sq_abs] at h
  change (∫ x : ℝ, x^2 * Real.exp (- |x| ^ q)) = _
  rw [h]
  have h' := integral_rpow_mul_exp_neg_rpow (q := (2:ℝ)) hq (by norm_num)
  norm_num only [Real.rpow_two, show (2:ℝ)+1=3 by norm_num] at h'
  rw [h']
  ring

theorem mass_pos {q : ℝ} (hq : 0 < q) : 0 < mass q := by
  rw [mass_gamma hq]
  exact mul_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity))

theorem second_pos {q : ℝ} (hq : 0 < q) : 0 < second q := by
  rw [second_gamma hq]
  exact mul_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity))

theorem ker_integrable {q : ℝ} (hq : 0 < q) : Integrable (ker q) :=
  Integrable.of_integral_ne_zero (mass_pos hq).ne'

theorem second_integrable {q : ℝ} (hq : 0 < q) : Integrable (fun x : ℝ => x^2 * ker q x) :=
  Integrable.of_integral_ne_zero (second_pos hq).ne'

def scale (q : ℝ) : ℝ := Real.sqrt (mass q / second q)

theorem scale_pos {q : ℝ} (hq : 0 < q) : 0 < scale q :=
  Real.sqrt_pos.2 (div_pos (mass_pos hq) (second_pos hq))

theorem scale_gamma {q : ℝ} (hq : 0 < q) :
    scale q = Real.sqrt (Real.Gamma (1/q) / Real.Gamma (3/q)) := by
  rw [scale, mass_gamma hq, second_gamma hq, mul_div_mul_left _ _ (by positivity : (2:ℝ)/q ≠ 0)]

theorem density_scaled {q : ℝ} (hq : 0 < q) (x : ℝ) :
    density q x = (scale q * mass q)⁻¹ * ker q (x / scale q) := by
  have h1 := Real.Gamma_pos_of_pos (show 0 < 1 / q by positivity)
  have h3 := Real.Gamma_pos_of_pos (show 0 < 3 / q by positivity)
  have hS := scale_pos hq
  have hpow : scale q ^ q = (Real.Gamma (1 / q) / Real.Gamma (3 / q)) ^ (q / 2) := by
    rw [scale_gamma hq, Real.sqrt_eq_rpow, ← Real.rpow_mul (div_pos h1 h3).le]
    congr 1
    ring
  have h32 : Real.Gamma (1/q) ^ (3/2:ℝ) =
      Real.Gamma (1/q) * Real.sqrt (Real.Gamma (1/q)) := by
    rw [Real.sqrt_eq_rpow, show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add h1, Real.rpow_one]
  dsimp only [density, ker]
  rw [abs_div, abs_of_pos hS, Real.div_rpow (abs_nonneg _) hS.le, hpow, neg_div, h32]
  congr 1
  rw [scale_gamma hq, Real.sqrt_div h1.le, mass_gamma hq]
  field_simp [hq.ne', h1.ne', h3.ne', (Real.sqrt_pos.2 h1).ne', (Real.sqrt_pos.2 h3).ne']

theorem density_integrable {q : ℝ} (hq : 0 < q) : Integrable (density q) := by
  change Integrable (fun x : ℝ => density q x)
  simpa only [density_scaled hq] using
    (((ker_integrable hq).comp_div (scale_pos hq).ne').const_mul (scale q * mass q)⁻¹)

theorem transform_cos {q : ℝ} (hq : 0 < q) (ω : ℝ) :
    transform q ω = cosInt (density q) (2 * Real.pi * ω) := by
  let phase (v : ℝ) := Complex.exp (((-2 * Real.pi * v * ω : ℝ) : ℂ) * Complex.I)
  have hf : Integrable (fun v : ℝ => phase v * (density q v : ℂ)) := by
    refine (density_integrable hq).ofReal.bdd_mul (c := 1) ?_ ?_
    · exact (show Continuous phase by unfold phase; fun_prop).aestronglyMeasurable
    · filter_upwards with v
      simp only [phase, Complex.norm_exp_ofReal_mul_I, le_refl]
  unfold transform cosInt
  rw [Real.fourier_real_eq_integral_exp_smul]
  change RCLike.re (∫ v : ℝ, phase v * (density q v : ℂ)) = _
  rw [← integral_re hf]
  apply integral_congr_ae
  filter_upwards with v
  change (phase v * (density q v : ℂ)).re = _
  simp only [phase, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re]
  rw [show -2 * Real.pi * v * ω = -((2*Real.pi*ω)*v) by ring, Real.cos_neg]
  ring

theorem transform_rawCF {q : ℝ} (hq : 0 < q) (ω : ℝ) :
    transform q ω = rawCF q ((2*Real.pi*ω)*Real.sqrt (mass q / second q)) := by
  rw [transform_cos hq]
  let t := 2 * Real.pi * ω
  have hs := scale_pos hq
  have hm := mass_pos hq
  change (∫ x : ℝ, density q x * Real.cos (t*x)) =
    (∫ x : ℝ, ker q x * Real.cos ((t*scale q)*x)) / mass q
  have eq (x : ℝ) : density q x * Real.cos (t*x) =
      (scale q * mass q)⁻¹ * (ker q (x/scale q) * Real.cos ((t*scale q)*(x/scale q))) := by
    rw [density_scaled hq, show (t*scale q)*(x/scale q) = t*x by field_simp, mul_assoc]
  simp_rw [eq]
  rw [integral_const_mul, Measure.integral_comp_div
    (fun x : ℝ => ker q x * Real.cos ((t*scale q)*x)) (scale q), abs_of_pos hs, smul_eq_mul]
  field_simp

end FelixEP

end

noncomputable section
open MeasureTheory Set Real

namespace FelixEP

theorem rawCF_even (q t : ℝ) : rawCF q (-t) = rawCF q t := by
  simp only [rawCF, cosInt, neg_mul, Real.cos_neg]

private def osc (t x : ℝ) : ℂ := Complex.exp (((t*x : ℝ) : ℂ) * Complex.I)

private theorem mul_gauss_integral (t : ℝ) :
    ∫ x : ℝ, osc t x * (ker 2 x : ℂ) =
        ((Real.pi : ℂ) ^ (1/2:ℂ)) * (Real.exp (-(t^2)/4) : ℂ) := by
  have h := fourierIntegral_gaussian (b := (1:ℂ)) (by norm_num) (t:ℂ)
  simpa only [div_one, mul_one, Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_pow, Complex.ofReal_ofNat] using (show
      ∫ x : ℝ, osc t x * (ker 2 x : ℂ) =
        ((Real.pi : ℂ)/1) ^ (1/2:ℂ) * Complex.exp (-(t:ℂ)^2/(4*1)) by
    rw [← h]
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [osc, ker]
    simp only [Real.rpow_two, sq_abs, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_pow, Complex.ofReal_mul, neg_one_mul]
    congr 2
    ring)

private theorem cosInt_gauss_re (t : ℝ) :
    cosInt (ker 2) t = (∫ x : ℝ, osc t x * (ker 2 x : ℂ)).re := by
  have hi : Integrable (fun x : ℝ => osc t x * (ker 2 x : ℂ)) := by
    refine (ker_integrable (by norm_num : (0:ℝ) < 2)).ofReal.bdd_mul (c := 1) ?_ ?_
    · exact (show Continuous (osc t) by unfold osc; fun_prop).aestronglyMeasurable
    · filter_upwards with x
      simp only [osc, Complex.norm_exp_ofReal_mul_I, le_refl]
  change _ = RCLike.re (∫ x : ℝ, osc t x * (ker 2 x : ℂ))
  rw [← integral_re hi]
  apply integral_congr_ae
  filter_upwards with x
  change ker 2 x * Real.cos (t*x) = (osc t x * (ker 2 x : ℂ)).re
  simp only [osc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re]
  ring

theorem rawCF_two (t : ℝ) : rawCF 2 t = Real.exp (-(t^2)/4) := by
  have hzero : cosInt (ker 2) 0 = mass 2 := by simp [cosInt, mass]
  have hcoef := cosInt_gauss_re 0
  rw [hzero, mul_gauss_integral] at hcoef
  simp only [zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero,
    Complex.ofReal_one, mul_one] at hcoef
  rw [rawCF, cosInt_gauss_re, mul_gauss_integral, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, ← hcoef]
  field_simp [(mass_pos (by norm_num : (0:ℝ) < 2)).ne']

theorem sqCF_two_convex :
    ConvexOn ℝ (Set.Ici 0) (fun u : ℝ => rawCF 2 (Real.sqrt u)) := by
  refine ⟨convex_Ici _, ?_⟩
  intro u hu v hv a b ha hb hab
  change 0 ≤ u at hu
  change 0 ≤ v at hv
  simp only [smul_eq_mul, rawCF_two, Real.sq_sqrt hu, Real.sq_sqrt hv,
    Real.sq_sqrt (add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv))]
  have h := convexOn_exp.2 (Set.mem_univ (-u/4)) (Set.mem_univ (-v/4)) ha hb hab
  simpa only [smul_eq_mul, show -(a*u+b*v)/4 = a*(-u/4)+b*(-v/4) by ring] using h

end FelixEP

end

noncomputable section
namespace FelixEP
open Filter Finset Real
open scoped Topology BigOperators

def sqCF (q u : ℝ) : ℝ := rawCF q (Real.sqrt u)

/-- A convergent sequence of discrete mixtures of rescalings of the q-law.
The mass weights are normalized. v is the squared scale. -/
structure DiscreteMix (p q : ℝ) where
  w : ℕ → ℕ → ℝ
  v : ℕ → ℕ → ℝ
  V : ℕ → ℝ
  F : ℕ → ℝ → ℝ
  wnonneg : ∀ n j, 0 ≤ w n j
  vnonneg : ∀ n j, 0 ≤ v n j
  wsum : ∀ n, HasSum (w n) 1
  vsum : ∀ n, HasSum (fun j => w n j * v n j) (V n)
  fsum : ∀ n u, 0 ≤ u → HasSum (fun j => w n j * sqCF q (u * v n j)) (F n u)
  vlim : Tendsto V atTop (𝓝 ((second p / mass p) / (second q / mass q)))
  flim : ∀ u, 0 ≤ u → Tendsto (fun n => F n u) atTop (𝓝 (sqCF p u))

/-- Jensen for a probability-weighted sum, derived by finite truncation with
its omitted mass placed at zero. -/
theorem jensen_series {w x : ℕ → ℝ} {h : ℝ → ℝ} {m z : ℝ}
    (hc : ConvexOn ℝ (Set.Ici 0) h) (ht : Continuous h)
    (hw : ∀ j, 0 ≤ w j) (hx : ∀ j, 0 ≤ x j)
    (h1 : HasSum w 1) (hm : HasSum (fun j => w j * x j) m)
    (hz : HasSum (fun j => w j * h (x j)) z) : h m ≤ z := by
  have finite_sum (N : ℕ) :
      h (∑ j ∈ range N, w j*x j) ≤
      (1 - ∑ j ∈ range N, w j) * h 0 + ∑ j ∈ range N, w j*h (x j) := by
    have hle : ∑ j ∈ range N, w j ≤ 1 := by
      simpa only [h1.tsum_eq] using (h1.summable.sum_le_tsum (range N) (fun j _ => hw j))
    have hh := hc.map_add_sum_le (t:=range N) (w:=w) (p:=x) (q:=0)
      (fun j _ => hw j) (sub_add_cancel 1 _) (fun j _ => hx j) (sub_nonneg.mpr hle) (by exact (le_refl (0 : ℝ)))
    simpa [smul_eq_mul] using hh
  have hconv := ((tendsto_const_nhds (x:=1)).sub h1.tendsto_sum_nat).mul_const (h 0)
  have hlim := hconv.add hz.tendsto_sum_nat
  apply le_of_tendsto_of_tendsto' (ht.continuousAt.tendsto.comp hm.tendsto_sum_nat) _ finite_sum
  simpa using hlim

theorem DiscreteMix.convex {p q : ℝ} (D : DiscreteMix p q)
    (h : ConvexOn ℝ (Set.Ici 0) (sqCF q)) : ConvexOn ℝ (Set.Ici 0) (sqCF p) := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy a b ha hb hab
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  simp only [smul_eq_mul]
  have hh : 0 ≤ a*x+b*y := by positivity
  have hN (n : ℕ) : D.F n (a*x+b*y) ≤ a*D.F n x + b*D.F n y := by
    have hl := D.fsum n _ hh
    have hr := ((D.fsum n x hx).mul_left a).add ((D.fsum n y hy).mul_left b)
    apply hasSum_le _ hl hr
    intro j
    have hv := D.vnonneg n j
    have hi := h.2 (show x * D.v n j ∈ Set.Ici 0 by exact mul_nonneg hx hv)
      (show y * D.v n j ∈ Set.Ici 0 by exact mul_nonneg hy hv) ha hb hab
    simp only [smul_eq_mul] at hi
    calc
      _ = D.w n j * sqCF q (a * (x * D.v n j) + b * (y * D.v n j)) := by ring_nf
      _ ≤ D.w n j * (a * sqCF q (x * D.v n j) + b * sqCF q (y * D.v n j)) :=
        mul_le_mul_of_nonneg_left hi (D.wnonneg n j)
      _ = _ := by ring
  exact le_of_tendsto_of_tendsto' (D.flim _ hh)
    (((D.flim x hx).const_mul a).add ((D.flim y hy).const_mul b)) hN

theorem DiscreteMix.compare {p q : ℝ} (D : DiscreteMix p q)
    (h : ConvexOn ℝ (Set.Ici 0) (sqCF q)) (hcont : Continuous (sqCF q)) {u : ℝ} (hu : 0 ≤ u) :
    sqCF q (u * ((second p / mass p) / (second q / mass q))) ≤ sqCF p u := by
  have hN (n : ℕ) : sqCF q (u*D.V n) ≤ D.F n u := by
    apply jensen_series h hcont (D.wnonneg n) (fun j => mul_nonneg hu (D.vnonneg n j))
      (D.wsum n) _ (D.fsum n u hu)
    convert! (D.vsum n).mul_left u using 1
    ext j
    ring
  exact le_of_tendsto_of_tendsto' (hcont.continuousAt.tendsto.comp (D.vlim.const_mul u))
    (D.flim u hu) hN

end FelixEP

end

namespace FelixEP
open Filter Topology
open Real

noncomputable def H (u z : ℝ) := 1 - (1-z)^u

noncomputable def L (u : ℝ) (n : ℕ) (t : ℝ) :=
  H u (exp (-(t / (n : ℝ)^(1/u)))) ^ n

private theorem basic_bounds {x : ℝ} (hx : 0 ≤ x) :
    x/(1+x) ≤ 1-exp (-x) ∧ 1-exp (-x) ≤ x := by
  have h := add_one_le_exp x
  have h' := add_one_le_exp (-x)
  constructor
  · rw [exp_neg, le_sub_comm, sub_div' (by positivity : 1+x ≠ 0)]
    convert! inv_anti₀ (by positivity : 0 < 1+x) (by linarith : 1+x ≤ exp x) using 1
    field_simp
    ring
  · linarith

theorem H_nonneg {u z : ℝ} (hu : 0 ≤ u) (h₀ : 0 ≤ z) (h₁ : z ≤ 1) : 0 ≤ H u z := by
  exact sub_nonneg.mpr (rpow_le_one (by linarith) (by linarith) hu)

theorem H_exp_bound {u x : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1) (hx : 0 ≤ x) :
    H u (exp (-x)) ≤ exp (-(x^u)/2) := by
  have hx' : exp (-x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  by_cases h : x ≤ 1
  · have h₀ : x / 2 ≤ 1 - exp (-x) :=
      (div_le_div_of_nonneg_left hx (by positivity) (by linarith : 1+x ≤ 2)).trans (basic_bounds hx).1
    have h₁ := rpow_le_rpow (by positivity : 0 ≤ x/2) h₀ hu.le
    rw [div_rpow hx (by norm_num)] at h₁
    have h₂ := rpow_le_self_of_one_le (by norm_num : (1:ℝ) ≤ 2) hu₁
    have h₃ := div_le_div_of_nonneg_left (rpow_nonneg hx u) (rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _) h₂
    have h₄ := add_one_le_exp (-(x^u)/2)
    dsimp [H]
    linarith
  · have h₁ := self_le_rpow_of_le_one (sub_nonneg.mpr hx') (by linarith [exp_pos (-x)] : 1-exp (-x) ≤ 1) hu₁
    have h₂ := rpow_le_self_of_one_le (by linarith : 1 ≤ x) hu₁
    exact (show H u (exp (-x)) ≤ exp (-x) by dsimp [H]; linarith).trans
      (exp_le_exp.mpr (by linarith))

private theorem scale_pow {u : ℝ} (hu : 0 < u) (n : ℕ) :
    ((n : ℝ)^(1/u))^u = n := by
  rw [←rpow_mul (by positivity),one_div_mul_cancel (ne_of_gt hu),rpow_one]

theorem L_nonneg {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) (n : ℕ) : 0 ≤ L u n t := by
  apply pow_nonneg
  apply H_nonneg hu (exp_pos _).le
  exact exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg ht (rpow_nonneg (by positivity) _)))

theorem L_bound {u t : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1) (ht : 0 ≤ t) {n : ℕ} (hn : 0 < n) :
    L u n t ≤ exp (-(t^u)/2) := by
  let a := (n:ℝ)^(1/u)
  have ha : 0 < a := rpow_pos_of_pos (by exact_mod_cast hn) _
  have ha' : a^u = n := scale_pow hu n
  have h := H_exp_bound hu hu₁ (div_nonneg ht ha.le)
  calc
    L u n t ≤ (exp (-(t/a)^u/2))^n :=
      pow_le_pow_left₀ (H_nonneg hu.le (exp_pos _).le (exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg ht ha.le)))) h n
    _ = _ := by
      rw [←exp_nat_mul,div_rpow ht ha.le,ha']
      congr 1
      field_simp

theorem tendsto_L {u t : ℝ} (hu : 0 < u) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => L u n t) atTop (𝓝 (exp (-(t^u)))) := by
  let a := fun n : ℕ => (n:ℝ)^(1/u)
  let x := fun n : ℕ => t / a n
  have ha : Tendsto a atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 1/u)).comp tendsto_natCast_atTop_atTop
  have hx : Tendsto x atTop (𝓝 0) := tendsto_const_nhds.div_atTop ha
  have h₁ : Tendsto (fun n => t/(1+x n)) atTop (𝓝 t) := by
    simpa [Pi.div_def,Pi.add_def] using (tendsto_const_nhds (x:=t)).div (tendsto_const_nhds.add hx) (by norm_num : (1:ℝ)+0 ≠ 0)
  have lim : Tendsto (fun n => a n*(1-exp (-(x n)))) atTop (𝓝 t) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ tendsto_const_nhds
    all_goals filter_upwards [eventually_gt_atTop 0] with n hn
    all_goals have ha₀ : 0 < a n := rpow_pos_of_pos (by exact_mod_cast hn) _
    all_goals have hx₀ : 0 ≤ x n := div_nonneg ht ha₀.le
    all_goals have he : a n * x n = t := by dsimp [x]; field_simp
    · calc
        t/(1+x n) = a n * (x n/(1+x n)) := by rw [←mul_div_assoc,he]
        _ ≤ _ := mul_le_mul_of_nonneg_left (basic_bounds hx₀).1 ha₀.le
    · exact (mul_le_mul_of_nonneg_left (basic_bounds hx₀).2 ha₀.le).trans_eq he
  have hp := ((continuousAt_rpow_const t u (Or.inr hu.le)).tendsto.comp lim).neg
  have hh : Tendsto (fun n : ℕ => (n:ℝ) * -((1-exp (-(x n)))^u)) atTop (𝓝 (-(t^u))) := by
    apply hp.congr
    intro n
    have h₀ : 0 ≤ a n := rpow_nonneg (by positivity) _
    have h₁ : 0 ≤ x n := div_nonneg ht h₀
    have h₂ : 0 ≤ 1-exp (-(x n)) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
    simp only [Function.comp_apply,mul_rpow h₀ h₂,show (a n)^u=n from scale_pow hu n,mul_neg]
  exact (Real.tendsto_one_add_pow_exp_of_tendsto hh).congr (fun n => by simp only [L,H,x,a,sub_eq_add_neg])


/-- The probability weight of the positive integer k+1 in the Sibuya expansion. -/
noncomputable def weight (u : ℝ) (k : ℕ) := (-1:ℝ)^k * Ring.choose u (k+1)

private theorem choose_rec (u : ℝ) (k : ℕ) :
    ((k:ℝ)+1) * Ring.choose u (k+1) = Ring.choose u k * (u-k) := by
  have h := Ring.choose_smul_choose u (n:=k+1) (k:=k) (by omega)
  simpa [nsmul_eq_mul] using h

theorem weight_nonneg {u : ℝ} (hu : 0 ≤ u) (hu₁ : u ≤ 1) (k : ℕ) :
    0 ≤ weight u k := by
  induction k with
  | zero => simpa [weight] using hu
  | succ k ih =>
    have he : ((k:ℝ)+2)*weight u (k+1) = weight u k * ((k:ℝ)+1-u) := by
      have h := choose_rec u (k+1)
      push_cast at h
      unfold weight
      rw [pow_succ]
      linear_combination -((-1:ℝ)^k)*h
    have h := mul_nonneg ih (show 0 ≤ (k:ℝ)+1-u by linarith [Nat.cast_nonneg (α:=ℝ) k])
    rw [←he] at h
    exact nonneg_of_mul_nonneg_right h (by positivity)

theorem hasSum_weight {u z : ℝ} (hz : 0 ≤ z) (h₁ : z < 1) :
    HasSum (fun k : ℕ => weight u k * z^(k+1)) (H u z) := by
  have ball : -z ∈ Metric.eball (0:ℝ) 1 := by
    rw [←ENNReal.ofReal_one,Metric.eball_ofReal]
    simpa [Real.dist_eq,abs_of_nonneg hz] using h₁
  have h : HasSum (fun k : ℕ => Ring.choose u k * (-z)^k) ((1-z)^u) := by
    simpa [binomialSeries,smul_eq_mul,sub_eq_add_neg,mul_comm] using
      ((Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a:=u)).hasSum_sub ball)
  have htail := ((hasSum_nat_add_iff' 1).mpr h).neg
  convert! htail using 1
  · ext k
    change weight u k * z^(k+1) = -(Ring.choose u (k+1) * (-z)^(k+1))
    rw [show -z=(-1)*z by ring,mul_pow,pow_succ (-1:ℝ) k]
    unfold weight
    ring
  · simp [H]


/-- Coefficient at degree n+k after n convolutions. -/
noncomputable def W (u : ℝ) : ℕ → ℕ → ℝ
  | 0,k => if k=0 then 1 else 0
  | n+1,k => ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, W u n ij.1 * weight u ij.2

theorem W_nonneg {u : ℝ} (hu : 0 ≤ u) (hu₁ : u ≤ 1) (n k : ℕ) : 0 ≤ W u n k := by
  induction n generalizing k with
  | zero => simp [W]; split <;> norm_num
  | succ n ih =>
    exact Finset.sum_nonneg fun ij _ => mul_nonneg (ih _) (weight_nonneg hu hu₁ _)

theorem hasSum_W {u z : ℝ} (hu : 0 ≤ u) (hu₁ : u ≤ 1) (hz : 0 ≤ z) (h₁ : z < 1) (n : ℕ) :
    HasSum (fun k : ℕ => W u n k * z^(n+k)) ((H u z)^n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    apply (hasSum_ite_eq (0:ℕ) (1:ℝ)).congr_fun
    intro k
    by_cases hk : k = 0 <;> simp [W,hk]
  | succ n ih =>
    let F := fun k : ℕ => W u n k * z^(n+k)
    let G := fun k : ℕ => weight u k * z^(k+1)
    have Hf : HasSum F ((H u z)^n) := ih
    have Hg : HasSum G (H u z) := hasSum_weight hz h₁
    have hsum := Hf.summable.mul_of_nonneg Hg.summable
      (fun k => mul_nonneg (W_nonneg hu hu₁ n k) (pow_nonneg hz _))
      (fun k => mul_nonneg (weight_nonneg hu hu₁ k) (pow_nonneg hz _))
    have eq (k : ℕ) : (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, F ij.1 * G ij.2) = W u (n+1) k * z^(n+1+k) := by
      rw [W, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ij hij
      have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      dsimp [F,G]
      rw [show n+1+k=(n+ij.1)+(ij.2+1) by omega,pow_add]
      ring
    have h := (summable_sum_mul_antidiagonal_of_summable_mul hsum).hasSum
    rw [← Hf.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal Hg.summable hsum,Hf.tsum_eq,Hg.tsum_eq] at h
    simpa only [eq,pow_succ] using h

theorem hasSum_L {u t : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1) (ht : 0 < t) {n : ℕ} (hn : 0 < n) :
    HasSum (fun k : ℕ => W u n k * exp (-(((n+k:ℕ):ℝ) / (n:ℝ)^(1/u))*t)) (L u n t) := by
  let a := (n:ℝ)^(1/u)
  have ha : 0 < a := rpow_pos_of_pos (by exact_mod_cast hn) _
  have hz : exp (-(t/a)) < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos ht ha))
  apply (hasSum_W hu.le hu₁ (exp_pos _).le hz n).congr_fun
  intro k
  rw [←exp_nat_mul]
  congr 2
  dsimp [a]
  ring

/-- The coefficient law has total mass one, including the endpoint exponent u=1. -/
theorem hasSum_W_one {u : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1) (n : ℕ) :
    HasSum (W u n) 1 := by
  let f := fun (z : ℝ) (k : ℕ) => W u n k * z^(n+k)
  have pos := W_nonneg hu.le hu₁ n
  have hnear := Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)
  have hlim (k : ℕ) : Tendsto (fun z => f z k) (𝓝[<] 1) (𝓝 (W u n k)) := by
    have hc : Continuous (fun z : ℝ => f z k) := by dsimp [f]; fun_prop
    simpa [f] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  have hs : Summable (W u n) := by
    apply summable_of_sum_le (c:=1) pos
    intro s
    apply le_of_tendsto (tendsto_finsetSum s fun k _ => hlim k)
    filter_upwards [hnear] with z hz
    have h := hasSum_W hu.le hu₁ hz.1.le hz.2 n
    calc
      ∑ k ∈ s, f z k ≤ ∑' k, f z k := h.summable.sum_le_tsum s (fun k _ => mul_nonneg (pos k) (pow_nonneg hz.1.le _))
      _ = (H u z)^n := h.tsum_eq
      _ ≤ 1 := pow_le_one₀ (H_nonneg hu.le hz.1.le hz.2.le) (by unfold H; exact sub_le_self _ (rpow_nonneg (by linarith [hz.2]) _))
  have hlim' := tendsto_tsum_of_dominated_convergence (f:=f) hs hlim (by
    filter_upwards [hnear] with z hz k
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pos k) (pow_nonneg hz.1.le _))]
    exact mul_le_of_le_one_right (pos k) (pow_le_one₀ hz.1.le hz.2.le))
  have hH : Continuous (fun z : ℝ => (H u z)^n) :=
    (continuous_const.sub ((continuous_rpow_const hu.le).comp (continuous_const.sub continuous_id))).pow n
  have hend : Tendsto (fun z : ℝ => (H u z)^n) (𝓝[<] 1) (𝓝 1) := by
    simpa [H,Real.zero_rpow hu.ne'] using (hH.tendsto 1).mono_left nhdsWithin_le_nhds
  have heq : (fun z : ℝ => ∑' k, f z k) =ᶠ[𝓝[<] 1] (fun z => (H u z)^n) := by
    filter_upwards [hnear] with z hz using (hasSum_W hu.le hu₁ hz.1.le hz.2 n).tsum_eq
  exact (tendsto_nhds_unique hlim' (hend.congr' heq.symm)) ▸ hs.hasSum

theorem hasSum_L_nonneg {u t : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1) (ht : 0 ≤ t) {n : ℕ} (hn : 0 < n) :
    HasSum (fun k : ℕ => W u n k * exp (-(((n+k:ℕ):ℝ) / (n:ℝ)^(1/u))*t)) (L u n t) := by
  rcases ht.eq_or_lt with rfl | h
  · simpa [L,H, Real.zero_rpow hu.ne'] using hasSum_W_one hu hu₁ n
  · exact hasSum_L hu hu₁ h hn

end FelixEP

noncomputable section
open Real MeasureTheory Filter
open scoped Topology
namespace FelixEP

theorem sqCF_continuous {q : ℝ} (hq : 0 < q) : Continuous (sqCF q) := by
  have H : Continuous fun t : ℝ => cosInt (ker q) t := by
    apply continuous_of_dominated (bound:=ker q)
    · intro t
      exact (ker_integrable hq).aestronglyMeasurable.mul (by fun_prop)
    · intro t
      filter_upwards [] with x
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < ker q x from exp_pos _)]
      exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)
    · exact ker_integrable hq
    · filter_upwards [] with x
      fun_prop
  exact (H.div_const _).comp Real.continuous_sqrt

def apKer (p q : ℝ) (n : ℕ) (x : ℝ) := L (p/q) (n+1) (|x|^q)

def envelope (p x : ℝ) := exp (-(|x|^p)/2)

private theorem envelope_integrable {p : ℝ} (hp : 0 < p) :
    Integrable (envelope p) ∧ Integrable (fun x : ℝ => x^2*envelope p x) := by
  have hmass : (∫ x : ℝ, envelope p x) = 2 * ((1/2:ℝ)^(-1/p) * Gamma (1/p+1)) := by
    change (∫ x : ℝ, exp (-(|x|^p)/2)) = _
    rw [show (fun x : ℝ => exp (-(|x|^p)/2)) = (fun x : ℝ => exp (-(1/2:ℝ)*|x|^p)) by
      funext x; congr 1; ring]
    rw [integral_comp_abs (f:=fun x : ℝ => exp (-(1/2:ℝ)*x^p)),
      integral_exp_neg_mul_rpow hp (by norm_num)]
  have hsec : (∫ x : ℝ, x^2*envelope p x) = 2 * ((1/2:ℝ)^(-((2:ℝ)+1)/p) * (1/p) * Gamma ((2+1)/p)) := by
    have hh := integral_comp_abs (f:=fun x : ℝ => x^(2:ℝ) * exp (-(1/2:ℝ)*x^p))
    simp only [Real.rpow_two,sq_abs] at hh
    have hs := integral_rpow_mul_exp_neg_mul_rpow (b:=(1/2:ℝ)) (q:=(2:ℝ)) hp (by norm_num) (by norm_num)
    simp only [Real.rpow_two] at hs
    have ee (x : ℝ) : envelope p x = exp (-(1/2:ℝ)*|x|^p) := by unfold envelope; congr 1; ring
    simp_rw [ee]
    exact hh.trans (congrArg (2*·) hs)
  have h1 : 0 < (1/2:ℝ)^(-1/p) := by positivity
  have h2 : 0 < (1/2:ℝ)^(-((2:ℝ)+1)/p) := by positivity
  have g1 := Gamma_pos_of_pos (show 0 < 1/p+1 by positivity)
  have g2 := Gamma_pos_of_pos (show 0 < (2+1)/p by positivity)
  exact ⟨Integrable.of_integral_ne_zero (hmass ▸ (by positivity : 0 < 2 * ((1/2:ℝ)^(-1/p) * Gamma (1/p+1)))).ne',
    Integrable.of_integral_ne_zero (hsec ▸ (by positivity : 0 < 2 * ((1/2:ℝ)^(-((2:ℝ)+1)/p) * (1/p) * Gamma ((2+1)/p)))).ne'⟩

theorem apKer_props {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    (∀ n, Continuous (apKer p q n)) ∧
    (∀ n x, 0 ≤ apKer p q n x ∧ apKer p q n x ≤ envelope p x) ∧
    ∀ x, Tendsto (fun n => apKer p q n x) atTop (𝓝 (ker p x)) := by
  have hq := hp.trans_le hpq
  have hu := div_pos hp hq
  have hh (x : ℝ) : (|x|^q)^(p/q) = |x|^p := by
    rw [← Real.rpow_mul (abs_nonneg x), show q*(p/q)=p by field_simp]
  refine ⟨?_,?_,?_⟩
  · intro n
    unfold apKer L H
    fun_prop (disch := positivity)
  · intro n x
    exact ⟨L_nonneg hu.le (rpow_nonneg (abs_nonneg x) _) _,
      by simpa only [apKer,envelope,hh] using (L_bound hu ((div_le_one hq).2 hpq) (rpow_nonneg (abs_nonneg x) q) (n:=n+1) (by omega))⟩
  · intro x
    simpa only [apKer,ker,Function.comp_def,hh] using (tendsto_L hu (rpow_nonneg (abs_nonneg x) q)).comp
      (tendsto_add_atTop_nat 1)

theorem apKer_integrable {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (n : ℕ) :
    Integrable (apKer p q n) ∧ Integrable (fun x : ℝ => x^2 * apKer p q n x) := by
  obtain ⟨hC,hB,_⟩ := apKer_props hp hpq
  obtain ⟨h1,h2⟩ := envelope_integrable hp
  refine ⟨h1.mono' (hC n).aestronglyMeasurable (ae_of_all _ fun x => ?_),
    h2.mono' ((by fun_prop : Continuous (fun x : ℝ => x^2)).mul (hC n)).aestronglyMeasurable (ae_of_all _ fun x => ?_)⟩
  · simpa only [Real.norm_eq_abs,abs_of_nonneg (hB n x).1] using (hB n x).2
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg x) (hB n x).1)]
    exact mul_le_mul_of_nonneg_left (hB n x).2 (sq_nonneg x)

theorem apKer_limits {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    Tendsto (fun n => ∫ x, apKer p q n x) atTop (𝓝 (mass p)) ∧
    Tendsto (fun n => ∫ x : ℝ, x^2 * apKer p q n x) atTop (𝓝 (second p)) ∧
    ∀ t, Tendsto (fun n => cosInt (apKer p q n) t) atTop (𝓝 (cosInt (ker p) t)) := by
  obtain ⟨hC,hB,hL⟩ := apKer_props hp hpq
  obtain ⟨h1,h2⟩ := envelope_integrable hp
  refine ⟨?_,?_,?_⟩
  · apply tendsto_integral_of_dominated_convergence (envelope p) (fun n => (hC n).aestronglyMeasurable) h1 _ (ae_of_all _ hL)
    exact fun n => ae_of_all _ fun x => by simpa only [Real.norm_eq_abs,abs_of_nonneg (hB n x).1] using (hB n x).2
  · apply tendsto_integral_of_dominated_convergence _ (fun n => ((by fun_prop : Continuous (fun x : ℝ => x^2)).mul (hC n)).aestronglyMeasurable) h2 _
      (ae_of_all _ fun x => (hL x).const_mul (x^2))
    intro n
    filter_upwards [] with x
    change ‖x^2 * apKer p q n x‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg x) (hB n x).1)]
    exact mul_le_mul_of_nonneg_left (hB n x).2 (sq_nonneg x)
  · intro t
    apply tendsto_integral_of_dominated_convergence _ (fun n => ((hC n).mul (by fun_prop : Continuous (fun x:ℝ => cos (t*x)))).aestronglyMeasurable) h1 _
      (ae_of_all _ fun x => (hL x).mul_const (cos (t*x)))
    intro n
    filter_upwards [] with x
    change ‖apKer p q n x * cos (t*x)‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hB n x).1]
    exact (mul_le_of_le_one_right (hB n x).1 (abs_cos_le_one _)).trans (hB n x).2

theorem apKer_mass_pos {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (n : ℕ) :
    0 < ∫ x, apKer p q n x := by
  obtain ⟨hc,hb,_⟩ := apKer_props hp hpq
  apply integral_pos_of_integrable_nonneg_nonzero (x:=0) (hc n) (apKer_integrable hp hpq n).1 (fun x => (hb n x).1)
  have hq := hp.trans_le hpq
  simp [apKer,L,H,Real.zero_rpow hq.ne',Real.zero_rpow (div_pos hp hq).ne']

end FelixEP

end

noncomputable section
namespace FelixEP
open Real MeasureTheory

def mixRadius (q a : ℝ) : ℝ := a ^ (-(1/q))

theorem mixRadius_pos {q a : ℝ} (ha : 0 < a) : 0 < mixRadius q a :=
  Real.rpow_pos_of_pos ha _

theorem ker_mixRadius {q a : ℝ} (hq : 0 < q) (ha : 0 < a) (x : ℝ) :
    ker q (x / mixRadius q a) = Real.exp (-(a * |x|^q)) := by
  have hr := mixRadius_pos (q := q) ha
  have hrp : mixRadius q a ^ q = a⁻¹ := by
    unfold mixRadius
    rw [← Real.rpow_mul ha.le, show -(1/q)*q = -1 by field_simp, Real.rpow_neg_one]
  rw [ker, abs_div, abs_of_pos hr, Real.div_rpow (abs_nonneg _) hr.le, hrp, div_inv_eq_mul, mul_comm]

private theorem scaled_mass (q : ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ x : ℝ, ker q (x/r)) = r * mass q := by
  rw [Measure.integral_comp_div (ker q) r, abs_of_pos hr, smul_eq_mul, mass]

private theorem scaled_second (q : ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ x : ℝ, x^2 * ker q (x/r)) = r^3 * second q := by
  have eq (x : ℝ) : x^2 * ker q (x/r) = r^2 * ((x/r)^2 * ker q (x/r)) := by
    field_simp
  simp_rw [eq]
  rw [integral_const_mul, Measure.integral_comp_div (fun x : ℝ => x^2 * ker q x) r,
    abs_of_pos hr, smul_eq_mul, second]
  ring

private theorem scaled_cos (q t : ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ x : ℝ, ker q (x/r) * Real.cos (t*x)) = r * cosInt (ker q) (t*r) := by
  have eq (x : ℝ) : t*x = (t*r)*(x/r) := by field_simp
  conv_lhs => arg 2; ext x; rw [eq x]
  rw [Measure.integral_comp_div (fun x : ℝ => ker q x * Real.cos ((t*r)*x)) r,
    abs_of_pos hr, smul_eq_mul, cosInt]

private theorem integrate_mix {F : ℕ → ℝ → ℝ} {g h : ℝ → ℝ}
    (hF : ∀ j, AEStronglyMeasurable (F j) volume)
    (h₀ : ∀ j x, 0 ≤ F j x)
    (hs : ∀ᵐ x : ℝ, HasSum (fun j => F j x) (g x))
    (hm : AEStronglyMeasurable h volume) (hi : Integrable (fun x => g x * |h x|)) :
    HasSum (fun j => ∫ x : ℝ, F j x * h x) (∫ x : ℝ, g x * h x) := by
  apply hasSum_integral_of_dominated_convergence (fun j x => F j x * |h x|)
  · exact fun j => (hF j).mul hm
  · intro j
    filter_upwards with x
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h₀ j x), le_refl]
  · filter_upwards [hs] with x hx
    exact (hx.mul_right |h x|).summable
  · apply hi.congr
    filter_upwards [hs] with x hx
    exact (hx.mul_right |h x|).tsum_eq.symm
  · filter_upwards [hs] with x hx
    exact hx.mul_right (h x)

theorem kernel_mix_sums {q : ℝ} (hq : 0 < q) {c r : ℕ → ℝ} {g : ℝ → ℝ}
    (hc : ∀ j, 0 ≤ c j) (hr : ∀ j, 0 < r j)
    (hs : ∀ᵐ x : ℝ, HasSum (fun j => c j * ker q (x/r j)) (g x))
    (hg : Integrable g) (hg₂ : Integrable (fun x : ℝ => x^2*g x)) :
    HasSum (fun j => c j*r j) ((∫ x : ℝ, g x)/mass q) ∧
    HasSum (fun j => c j*r j^3) ((∫ x : ℝ, x^2*g x)/second q) ∧
    ∀ t, HasSum (fun j => c j*r j * rawCF q (t*r j)) (cosInt g t / mass q) := by
  let F := fun (j : ℕ) (x : ℝ) => c j * ker q (x / r j)
  have hF (j : ℕ) : AEStronglyMeasurable (F j) volume :=
    (((ker_integrable hq).comp_div (hr j).ne').const_mul (c j)).aestronglyMeasurable
  have h₀ (j : ℕ) (x : ℝ) : 0 ≤ F j x := mul_nonneg (hc j) (Real.exp_pos _).le
  have hm := (mass_pos hq).ne'
  have hv := (second_pos hq).ne'
  refine ⟨?_, ?_, ?_⟩
  · have h := integrate_mix (F:=F) (h:=fun _ => (1:ℝ)) hF h₀ hs
      aestronglyMeasurable_const (by simpa using hg)
    simp only [mul_one, F, integral_const_mul, scaled_mass q (hr _)] at h
    convert! h.div_const (mass q) using 1
    ext j
    field_simp
  · have h := integrate_mix (F:=F) (h:=fun x : ℝ => x^2) hF h₀ hs
      (by fun_prop) (by
        apply hg₂.congr
        filter_upwards with x
        rw [abs_of_nonneg (sq_nonneg x), mul_comm])
    have eq (j : ℕ) : (∫ x : ℝ, F j x * x^2) = c j * (r j^3 * second q) := by
      have e (x : ℝ) : F j x * x^2 = c j * (x^2 * ker q (x/r j)) := by dsimp [F]; ring
      simp_rw [e]
      rw [integral_const_mul, scaled_second q (hr j)]
    simp only [eq] at h
    convert! h.div_const (second q) using 1
    · ext j
      field_simp
    · congr 1
      apply integral_congr_ae
      filter_upwards with x
      ring
  · intro t
    have h := integrate_mix (F:=F) (h:=fun x => Real.cos (t*x)) hF h₀ hs
      (by fun_prop) (by
        apply hg.mul_bdd (c := 1) (by fun_prop)
        filter_upwards with x
        simpa using Real.abs_cos_le_one (t*x))
    have eq (j : ℕ) : (∫ x : ℝ, F j x * Real.cos (t*x)) =
        c j * (r j * cosInt (ker q) (t*r j)) := by
      simp_rw [F, mul_assoc]
      rw [integral_const_mul, scaled_cos q t (hr j)]
    simp only [eq] at h
    convert! h.div_const (mass q) using 1
    ext j
    unfold rawCF
    ring

end FelixEP

end

noncomputable section
namespace FelixEP
open MeasureTheory Real

def lineC (p q : ℝ) (n j : ℕ) : ℝ := W (p/q) (n+1) j

def lineA (p q : ℝ) (n j : ℕ) : ℝ :=
  ((n+1+j : ℕ) : ℝ) / ((n+1 : ℕ) : ℝ)^(1/(p/q))

def lineR (p q : ℝ) (n j : ℕ) : ℝ := mixRadius q (lineA p q n j)

theorem lineC_nonneg {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (n j : ℕ) :
    0 ≤ lineC p q n j :=
  W_nonneg (div_nonneg hp.le (hp.le.trans hpq)) ((div_le_one (hp.trans_le hpq)).2 hpq) _ _

private theorem lineA_pos (p q : ℝ) (n j : ℕ) : 0 < lineA p q n j := by
  unfold lineA
  positivity

theorem lineR_pos {p q : ℝ} (_hp : 0 < p) (_hpq : p ≤ q) (n j : ℕ) :
    0 < lineR p q n j := mixRadius_pos (lineA_pos _ _ _ _)

theorem line_mix_sums {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (n : ℕ)
    (hg : Integrable (fun x : ℝ => L (p/q) (n+1) (|x|^q)))
    (hg₂ : Integrable (fun x : ℝ => x^2 * L (p/q) (n+1) (|x|^q))) :
    HasSum (fun j => lineC p q n j * lineR p q n j)
      ((∫ x : ℝ, L (p/q) (n+1) (|x|^q)) / mass q) ∧
    HasSum (fun j => lineC p q n j * lineR p q n j ^ 3)
      ((∫ x : ℝ, x^2 * L (p/q) (n+1) (|x|^q)) / second q) ∧
    ∀ t, HasSum (fun j => lineC p q n j * lineR p q n j * rawCF q (t * lineR p q n j))
      (cosInt (fun x : ℝ => L (p/q) (n+1) (|x|^q)) t / mass q) := by
  have hq := hp.trans_le hpq
  refine kernel_mix_sums hq (lineC_nonneg hp hpq n) (lineR_pos hp hpq n) ?_ hg hg₂
  filter_upwards [volume.ae_ne (0:ℝ)] with x hx
  have hs := hasSum_L (div_pos hp hq) ((div_le_one hq).2 hpq)
    (rpow_pos_of_pos (abs_pos.mpr hx) q) (Nat.succ_pos n)
  apply hs.congr_fun
  intro j
  dsimp only [lineC,lineR]
  rw [ker_mixRadius hq (lineA_pos p q n j)]
  simp only [lineA,neg_mul]

end FelixEP

end

noncomputable section
open Filter Real
open scoped Topology

namespace FelixEP

noncomputable def discreteMix_of_sums {p q : ℝ} (hp : 0<p) (hq : 0<q)
    (c r : ℕ → ℕ → ℝ) (A B : ℕ → ℝ) (C : ℕ → ℝ → ℝ)
    (hc : ∀ n j, 0 ≤ c n j) (hr : ∀ n j, 0 < r n j) (hA : ∀ n, 0 < A n)
    (hs1 : ∀ n, HasSum (fun j => c n j*r n j) (A n / mass q))
    (hs2 : ∀ n, HasSum (fun j => c n j*(r n j)^3) (B n / second q))
    (hs3 : ∀ n t, HasSum (fun j => c n j*r n j*rawCF q (t*r n j)) (C n t/mass q))
    (limA : Tendsto A atTop (𝓝 (mass p))) (limB : Tendsto B atTop (𝓝 (second p)))
    (limC : ∀ t, Tendsto (fun n => C n t) atTop (𝓝 (cosInt (ker p) t))) :
    DiscreteMix p q := by
  have mq := mass_pos hq
  have sq := second_pos hq
  have mp := mass_pos hp
  refine {
    w := fun n j => (c n j*r n j)*(mass q/A n)
    v := fun n j => (r n j)^2
    V := fun n => (B n / second q) * (mass q / A n)
    F := fun n u => C n (Real.sqrt u) / A n
    wnonneg := fun n j => mul_nonneg (mul_nonneg (hc n j) (hr n j).le) (div_pos mq (hA n)).le
    vnonneg := fun n j => sq_nonneg _
    wsum := ?_
    vsum := ?_
    fsum := ?_
    vlim := ?_
    flim := ?_ }
  · intro n
    have h := (hs1 n).mul_right (mass q/A n)
    simpa only [show A n / mass q * (mass q / A n) = 1 by field_simp [mq.ne', (hA n).ne']] using h
  · intro n
    apply ((hs2 n).mul_right (mass q/A n)).congr_fun
    intro j
    ring
  · intro n u hu
    have h := (hs3 n (Real.sqrt u)).mul_right (mass q/A n)
    rw [show C n (Real.sqrt u)/mass q * (mass q/A n) = C n (Real.sqrt u)/A n by
      field_simp [mq.ne', (hA n).ne']] at h
    apply h.congr_fun
    intro j
    rw [sqCF, Real.sqrt_mul hu, Real.sqrt_sq (hr n j).le]
    ring
  · have h := (limB.div_const (second q)).mul
      ((tendsto_const_nhds (x := mass q)).div limA mp.ne')
    convert h using 1
    congr 1
    field_simp [mq.ne', sq.ne', mp.ne']
  · intro u hu
    exact (limC (Real.sqrt u)).div limA mp.ne'

end FelixEP

end

noncomputable section
open Real Set OMA.S_mo_444467

namespace FelixEP

theorem sqCF_sq (q t : ℝ) : sqCF q (t^2) = rawCF q t := by
  rw [sqCF, Real.sqrt_sq_eq_abs]
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, rawCF_even]

theorem scaled_square {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (t : ℝ) :
    (t * scale p)^2 * ((second p / mass p) / (second q / mass q)) =
      (t * scale q)^2 := by
  have hmp := mass_pos hp
  have hmq := mass_pos hq
  have hsp := second_pos hp
  have hsq := second_pos hq
  rw [mul_pow, mul_pow, scale, scale, Real.sq_sqrt (div_pos hmp hsp).le,
    Real.sq_sqrt (div_pos hmq hsq).le]
  field_simp

theorem transform_order_of_mix {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (Dpq : DiscreteMix p q) (Dq : DiscreteMix q 2) (hcont : Continuous (sqCF q)) (ω : ℝ) :
    transform q ω ≤ transform p ω := by
  have hq := hp.trans_le hpq
  let t := 2 * Real.pi * ω
  have hc : ConvexOn ℝ (Set.Ici 0) (sqCF q) := Dq.convex sqCF_two_convex
  have hh := Dpq.compare hc hcont (sq_nonneg (t*scale p))
  rw [scaled_square hp hq, sqCF_sq, sqCF_sq] at hh
  simpa only [transform_rawCF hp, transform_rawCF hq, scale, t] using hh

theorem all_transform_order
    (mix : ∀ {p q : ℝ}, 0 < p → p ≤ q → DiscreteMix p q)
    (continuous_sqCF : ∀ {q : ℝ}, 0 < q → Continuous (sqCF q)) :
    ∀ p q : ℝ, 0 < p → p ≤ q → q ≤ 2 → ∀ ω : ℝ, transform q ω ≤ transform p ω := by
  intro p q hp hpq hq2 ω
  have hq := hp.trans_le hpq
  exact transform_order_of_mix hp hpq (mix hp hpq) (mix hq hq2) (continuous_sqCF hq) ω

end FelixEP

end

noncomputable section
open MeasureTheory

namespace FelixEP

def discreteMix {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) : DiscreteMix p q := by
  have sums (n : ℕ) := line_mix_sums hp hpq n (apKer_integrable hp hpq n).1 (apKer_integrable hp hpq n).2
  obtain ⟨limA,limB,limC⟩ := apKer_limits hp hpq
  exact discreteMix_of_sums hp (hp.trans_le hpq) (lineC p q) (lineR p q)
    (fun n => ∫ x, apKer p q n x) (fun n => ∫ x : ℝ, x^2 * apKer p q n x)
    (fun n => cosInt (apKer p q n)) (lineC_nonneg hp hpq) (lineR_pos hp hpq) (apKer_mass_pos hp hpq)
    (fun n => (sums n).1) (fun n => (sums n).2.1) (fun n => (sums n).2.2) limA limB limC

end FelixEP

theorem OMA.solution : type_of% @OMA.S_mo_444467.main :=
  FelixEP.all_transform_order FelixEP.discreteMix FelixEP.sqCF_continuous

end

