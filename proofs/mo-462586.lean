import OMAStatements.S_mo_462586

/-!
The renewal/log-convex sequence criterion goes back to Kaluza (1928).
The probabilistic consequence is discussed in Sapatinas, Shanbhag and
Gupta, https://arxiv.org/abs/1109.5600. Here all the necessary
coefficient-positivity and square-root identities are proved directly.
The residue lift and its application to the cyclic Zipf question are
explained in https://github.com/lefttosolve2/open-math-agents/pull/127304#issuecomment-7305842929.
-/

section
namespace FelixZipf
open Finset PowerSeries
open scoped BigOperators PowerSeries

private theorem coeff_product (f g : PowerSeries ℝ) (n : ℕ) :
    coeff n (f*g) = ∑ i ∈ range (n+1), coeff i f * coeff (n-i) g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private theorem coeff_der (f : PowerSeries ℝ) (n : ℕ) :
    coeff n (derivative ℝ f) = ((n:ℝ)+1)*coeff (n+1) f := by
  rw [coeff_derivative]
  ring

/-- Log-convexity of positive coefficients makes the logarithmic derivative coefficientwise positive. -/
theorem log_derivative_pos (a : ℕ → ℝ) (ha : ∀ n, 0<a n)
    (hr : Monotone (fun n => a (n+1)/a n)) :
    ∃ D : PowerSeries ℝ, D * mk a = derivative ℝ (mk a) ∧ ∀ i, 0 < coeff i D := by
  let A : PowerSeries ℝ := mk a
  let D := derivative ℝ A * A⁻¹
  have hc : constantCoeff A ≠ 0 := by simpa [A,←coeff_zero_eq_constantCoeff] using (ha 0).ne'
  have he : D*A = derivative ℝ A := by
    dsimp [D]; rw [mul_assoc,PowerSeries.inv_mul_cancel A hc,mul_one]
  have hec (n : ℕ) : (∑ i ∈ range (n+1), coeff i D * a (n-i)) = ((n:ℝ)+1)*a (n+1) := by
    have h := congrArg (coeff (R:=ℝ) n) he
    simpa [coeff_product,coeff_der,A] using h
  refine ⟨D,he,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      have h := hec 0
      simp at h
      rw [coeff_zero_eq_constantCoeff]; exact pos_of_mul_pos_left (h.symm ▸ ha 1) (ha 0).le
    | succ k =>
      let r := a (k+2)/a (k+1)
      have hcomp : (∑ i ∈ range (k+1), coeff i D * a (k+1-i)) ≤
          r * (∑ i ∈ range (k+1), coeff i D * a (k-i)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i hi
        have hi' := mem_range.mp hi
        have hrat := hr (show k-i ≤ k+1 by omega)
        change a (k-i+1)/a (k-i) ≤ r at hrat
        rw [show k-i+1 = k+1-i by omega] at hrat
        have hratio := (div_le_iff₀ (ha (k-i))).mp hrat
        have hD := (ih i hi').le
        nlinarith [mul_le_mul_of_nonneg_left hratio hD]
      rw [hec k] at hcomp
      have hnew := hec (k+1)
      rw [Finset.sum_range_succ] at hnew
      simp only [Nat.sub_self, Nat.cast_add, Nat.cast_one] at hnew
      have hrel : r * a (k+1) = a (k+2) := div_mul_cancel₀ _ (ha _).ne'
      have hval : r * (((k:ℝ)+1)*a (k+1)) = ((k:ℝ)+1)*a (k+2) := by rw [←hrel];ring
      rw [hval] at hcomp
      exact pos_of_mul_pos_left (by linarith [ha (k+2)] : 0 < coeff (k+1) D*a 0) (ha 0).le

noncomputable def odeCoeffs (D : PowerSeries ℝ) (v : ℝ) : ℕ → ℝ
  | 0 => v
  | n+1 => (∑ i : Fin (n+1), coeff (n-i.val) D * odeCoeffs D v i.val)/((n:ℝ)+1)
termination_by n => n
decreasing_by exact i.isLt

private theorem ode (D : PowerSeries ℝ) (v : ℝ) :
    derivative ℝ (mk (odeCoeffs D v)) = mk (odeCoeffs D v)*D := by
  ext n
  rw [coeff_der,coeff_product,coeff_mk,odeCoeffs]
  simp only [coeff_mk]
  rw [mul_div_cancel₀ _ (by positivity),← Fin.sum_univ_eq_sum_range (fun i => odeCoeffs D v i * coeff (n-i) D)]
  apply sum_congr rfl
  intro i _
  ring

private theorem ode_unique (D F G : PowerSeries ℝ) (h0 : coeff 0 F = coeff 0 G)
    (hF : derivative ℝ F = F*D) (hG : derivative ℝ G = G*D) : F=G := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact h0
    | succ k =>
      have hf := congrArg (coeff (R:=ℝ) k) hF
      have hg := congrArg (coeff (R:=ℝ) k) hG
      rw [coeff_der,coeff_product] at hf hg
      have he : (∑ i ∈ range (k+1), coeff i F*coeff (k-i) D) =
          ∑ i ∈ range (k+1), coeff i G*coeff (k-i) D := by
        apply sum_congr rfl
        intro i hi
        rw [ih i (mem_range.mp hi)]
      exact (mul_right_inj' (by positivity : (k:ℝ)+1≠0)).mp (hf.trans (he.trans hg.symm))

/-- Every normalized positive log-convex sequence has a positive formal convolution square root. -/
theorem convolution_square_root (a : ℕ → ℝ) (ha : ∀ n, 0<a n)
    (hr : Monotone (fun n => a (n+1)/a n)) :
    ∃ b : ℕ → ℝ, (∀ n, 0 < b n) ∧ (∀ n, ∑ i ∈ range (n+1), b i*b (n-i) = a n) := by
  obtain ⟨D,hD,hd⟩ := log_derivative_pos a ha hr
  let E := C (1/2 : ℝ)*D
  let b := odeCoeffs E (Real.sqrt (a 0))
  let B : PowerSeries ℝ := mk b
  have hb : ∀ n, 0 < b n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => simpa [b,odeCoeffs] using (Real.sqrt_pos.mpr (ha 0))
      | succ k =>
        change 0 < odeCoeffs E (Real.sqrt (a 0)) (k+1)
        rw [odeCoeffs]
        apply div_pos _ (by positivity)
        apply Finset.sum_pos
        · intro i _
          have he : coeff (k-i.val) E = (1/2)*coeff (k-i.val) D := by simp [E]
          rw [he]
          exact mul_pos (mul_pos (by norm_num) (hd _)) (ih i i.isLt)
        · exact univ_nonempty
  have hB : derivative ℝ B = B*E := ode E (Real.sqrt (a 0))
  have h2 : E+E=D := by
    dsimp [E]; rw [←add_mul,←map_add]; norm_num
  have hsq : B*B = mk a := by
    apply ode_unique D
    · rw [coeff_product]
      simp [B,b,odeCoeffs,Real.mul_self_sqrt (ha 0).le]
    · rw [Derivation.leibniz,hB]
      change B*(B*E) + B*(B*E) = B*B*D
      rw [←h2]
      ring
    · rw [← hD, mul_comm]
  refine ⟨b,hb,fun n => ?_⟩
  have h := congrArg (coeff (R:=ℝ) n) hsq
  simpa [coeff_product,B] using h

end FelixZipf
end

section
namespace FelixZipf
open Set MeasureTheory Real

noncomputable def weight (β : ℝ) (n : ℕ) := (1 / ((n:ℝ)+1))^β
noncomputable def lifted (p : ℕ) (β : ℝ) (n : ℕ) := weight β n - weight β (n+p)

theorem lifted_pos {p : ℕ} (hp : 0<p) {β : ℝ} (hβ : 0<β) (n : ℕ) : 0 < lifted p β n := by
  apply sub_pos.mpr
  apply Real.rpow_lt_rpow (by positivity) _ hβ
  apply one_div_lt_one_div_of_lt (by positivity)
  exact_mod_cast (show n+1 < n+p+1 by omega)

private noncomputable def kern (β : ℝ) (n : ℕ) (x : ℝ) :=
  x^(β-1)*Real.exp (-(((n:ℝ)+1)*x))
private noncomputable def dk (p : ℕ) (β : ℝ) (n : ℕ) (x : ℝ) :=
  kern β n x - kern β (n+p) x

private theorem kern_int {β : ℝ} (hβ : 0<β) (n : ℕ) :
    IntegrableOn (kern β n) (Ioi 0) := by
  change IntegrableOn (fun x : ℝ => x^(β-1)*Real.exp (-(((n:ℝ)+1)*x))) (Ioi 0)
  simpa only [Real.rpow_one, neg_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow
    (b := (n:ℝ)+1) (p := (1:ℝ)) (s := β-1) (by linarith) zero_lt_one (by positivity)

private theorem dk_step (p : ℕ) (β : ℝ) (n : ℕ) (x : ℝ) :
    dk p β (n+1) x = Real.exp (-x) * dk p β n x := by
  have h (j : ℕ) : kern β (j+1) x = Real.exp (-x)*kern β j x := by
    unfold kern
    rw [show -(((↑(j+1:ℕ):ℝ)+1)*x) = -x + -(((j:ℝ)+1)*x) by push_cast; ring,Real.exp_add]
    ring
  unfold dk
  rw [h,show n+1+p=n+p+1 by omega,h]
  ring

private theorem dk_nonneg (p : ℕ) (β : ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ Ioi 0) :
    0 ≤ dk p β n x := by
  apply sub_nonneg.mpr
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hx.le _)
  apply Real.exp_le_exp.mpr
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) p) hx.le]

private theorem dk_integral {β : ℝ} (hβ : 0<β) (p n : ℕ) :
    ∫ x in Ioi (0:ℝ), dk p β n x = lifted p β n * Real.Gamma β := by
  change (∫ x in Ioi (0:ℝ), kern β n x - kern β (n+p) x) = _
  rw [integral_sub (kern_int hβ n) (kern_int hβ (n+p))]
  unfold kern lifted weight
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hβ (by positivity),
    Real.integral_rpow_mul_exp_neg_mul_Ioi hβ (by positivity)]
  ring

theorem lifted_ratios {p : ℕ} (hp : 0<p) {β : ℝ} (hβ : 0<β) :
    Monotone (fun n => lifted p β (n+1) / lifted p β n) := by
  apply monotone_nat_of_le_succ
  intro n
  let a := lifted p β
  let s := a (n+1) / a n
  have hi (j : ℕ) : IntegrableOn (dk p β j) (Ioi 0) := (kern_int hβ j).sub (kern_int hβ (j+p))
  have hquad : 0 ≤ ∫ x in Ioi (0:ℝ), dk p β (n+2) x - (2*s)*dk p β (n+1) x + s^2*dk p β n x := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro x hx
    rw [dk_step p β (n+1),dk_step p β n]
    nlinarith [mul_nonneg (dk_nonneg p β n hx) (sq_nonneg (Real.exp (-x)-s))]
  have hsub : IntegrableOn (fun x => dk p β (n+2) x - (2*s)*dk p β (n+1) x) (Ioi 0) := (hi _).sub ((hi _).const_mul _)
  rw [integral_add hsub ((hi n).const_mul (s^2)),
    integral_sub (hi (n+2)) ((hi (n+1)).const_mul (2*s)),integral_const_mul,integral_const_mul,
    dk_integral hβ,dk_integral hβ,dk_integral hβ] at hquad
  change 0 ≤ a (n+2)*Real.Gamma β-2*s*(a (n+1)*Real.Gamma β)+s^2*(a n*Real.Gamma β) at hquad
  have hq : 0 ≤ (a (n+2)-2*s*a (n+1)+s^2*a n)*Real.Gamma β := by linarith only [hquad]
  have hq' := nonneg_of_mul_nonneg_left hq (Real.Gamma_pos_of_pos hβ)
  have hr : s*a n=a (n+1) := div_mul_cancel₀ _ (lifted_pos hp hβ _).ne'
  change s ≤ a (n+2)/a (n+1)
  apply (le_div_iff₀ (lifted_pos hp hβ _)).mpr
  nlinarith [congrArg (fun z => s*z) hr]

end FelixZipf
end

section
namespace FelixZipf
open Filter Finset Real
open scoped Topology

private theorem diff_sum (u : ℕ → ℝ) (p : ℕ) (hpos : ∀ n, 0 ≤ u n - u (n+p))
    (hu : Tendsto u atTop (𝓝 0)) :
    HasSum (fun n => u n - u (n+p)) (∑ i ∈ range p, u i) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg hpos _).mpr
  have hlim : Tendsto (fun n => ∑ i ∈ range p, u (n+i)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (range p) (fun i _ => hu.comp (tendsto_add_atTop_nat i))
  have h := (tendsto_const_nhds (x:=∑ i ∈ range p, u i)).sub hlim
  simp only [sub_zero] at h
  refine h.congr fun n => ?_
  rw [sum_sub_distrib]
  have h1 := sum_range_add u n p
  have h2 := sum_range_add u p n
  rw [Nat.add_comm p n] at h2
  simp only [Nat.add_comm p] at h2
  linarith

private theorem weight_tendsto {β : ℝ} (hβ : 0<β) :
    Tendsto (weight β) atTop (𝓝 0) := by
  have h := (Real.continuous_rpow_const hβ.le).continuousAt.tendsto.comp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  change Tendsto (fun n : ℕ => (1 / ((n:ℝ)+1))^β) atTop (𝓝 0)
  simpa [Real.zero_rpow hβ.ne',Function.comp_def] using h

noncomputable def part {p : ℕ} [NeZero p] (z : ZMod p) (a : ℕ → ℝ) (n : ℕ) :=
  if (n : ZMod p) = z then a n else 0

private theorem part_bounds {p : ℕ} [NeZero p] (z : ZMod p) {a : ℕ → ℝ} (ha : ∀ n,0 ≤ a n) (n : ℕ) :
    0 ≤ part z a n ∧ part z a n ≤ a n := by
  unfold part; split_ifs <;> simp [ha]

private theorem lift_residue {p : ℕ} [NeZero p] {β : ℝ} (hβ : 0<β) (z : ZMod p) :
    HasSum (part z (lifted p β)) (weight β z.val) := by
  have hpos : ∀ n,0 ≤ weight β n := fun n => by unfold weight; positivity
  have hlim : Tendsto (part z (weight β)) atTop (𝓝 0) :=
    squeeze_zero (fun n => (part_bounds z hpos n).1) (fun n => (part_bounds z hpos n).2) (weight_tendsto hβ)
  have hd (n : ℕ) : part z (weight β) n - part z (weight β) (n+p) = part z (lifted p β) n := by
    unfold part lifted
    simp only [Nat.cast_add,ZMod.natCast_self,add_zero]
    split_ifs <;> simp
  have hh := diff_sum (part z (weight β)) p (fun n => hd n ▸
    (part_bounds z (fun i => (lifted_pos (NeZero.pos p) hβ i).le) n).1) hlim
  simp_rw [hd] at hh
  have hz : ∑ i ∈ range p, part z (weight β) i = weight β z.val := by
    rw [sum_eq_single_of_mem z.val (mem_range.mpr z.val_lt)]
    · simp [part]
    · intro i hi hn
      have he : (i : ZMod p) ≠ z := by
        intro h
        exact hn ((ZMod.val_natCast_of_lt (mem_range.mp hi)).symm.trans (congrArg ZMod.val h))
      simp [part,he]
  rwa [hz] at hh

private theorem folded_conv {p : ℕ} [NeZero p] (b : ℕ → ℝ) (hb : ∀ n, 0≤b n)
    (hs : Summable b) (z : ZMod p) :
    (∑ x : ZMod p, (∑' n, part x b n)*(∑' n, part (z-x) b n)) =
      ∑' n, part z (fun j => ∑ i ∈ range (j+1), b i*b (j-i)) n := by
  have hsum (x : ZMod p) : Summable (part x b) :=
    Summable.of_nonneg_of_le (fun n => (part_bounds x hb n).1) (fun n => (part_bounds x hb n).2) hs
  let W (x : ZMod p) (n : ℕ) := ∑ i ∈ range (n+1), part x b i * part (z-x) b (n-i)
  have hsingle (x : ZMod p) : (∑' n, part x b n)*(∑' n, part (z-x) b n) = ∑' n, W x n :=
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (hsum x).norm (hsum _).norm
  simp_rw [hsingle]
  rw [←Summable.tsum_finsetSum (fun x _ => (summable_norm_sum_mul_range_of_summable_norm
    (hsum x).norm (hsum (z-x)).norm).of_norm)]
  apply tsum_congr
  intro n
  change (∑ x : ZMod p, ∑ i ∈ range (n+1), part x b i * part (z-x) b (n-i)) = _
  rw [sum_comm]
  have he (i : ℕ) (hi : i ∈ range (n+1)) :
      (∑ x : ZMod p, part x b i * part (z-x) b (n-i)) =
        if (n : ZMod p) = z then b i*b (n-i) else 0 := by
    rw [sum_eq_single_of_mem (i : ZMod p) (mem_univ _)]
    · have hcast : ((n-i:ℕ) : ZMod p) = (n:ZMod p)-i := Nat.cast_sub (by have := mem_range.mp hi;omega)
      simp [part,hcast,sub_left_inj]
    · intro x _ hx
      simp [part,Ne.symm hx]
  simp_rw [sum_congr rfl he]
  unfold part
  split_ifs <;> simp

/-- A probability square root of the cyclic Zipf law, for every positive exponent. -/
theorem cyclic_zipf_sqrt (p : ℕ) [NeZero p] {β : ℝ} (hβ : 0 < β) :
    ∃ d : ZMod p → ℝ, (∀ x, 0 ≤ d x) ∧ (∑ x, d x) = 1 ∧
      ∀ z, ∑ x, d x*d (z-x) = weight β z.val / (∑ y : ZMod p, weight β y.val) := by
  let a := lifted p β
  have hp := NeZero.pos p
  have hs : Summable a := (diff_sum (weight β) p (fun n => (lifted_pos hp hβ n).le) (weight_tendsto hβ)).summable
  obtain ⟨b,hb,hconv⟩ := convolution_square_root a (lifted_pos hp hβ) (lifted_ratios hp hβ)
  have hsb : Summable b := by
    have hle (n : ℕ) : b n ≤ (1/b 0)*a n := by
      have h := single_le_sum (f:=fun i => b i*b (n-i)) (fun i _ => (mul_pos (hb _) (hb _)).le)
        (show 0∈range (n+1) by simp)
      rw [hconv] at h
      simp only [Nat.sub_zero] at h
      rw [one_div_mul_eq_div,le_div_iff₀ (hb _)]
      linarith
    exact Summable.of_nonneg_of_le (fun n => (hb n).le) hle (hs.mul_left _)
  let v (x : ZMod p) := ∑' n, part x b n
  have hv (x : ZMod p) : 0 ≤ v x := tsum_nonneg (fun n => (part_bounds x (fun i => (hb i).le) n).1)
  have he (z : ZMod p) : ∑ x, v x*v (z-x) = weight β z.val := by
    rw [show (∑ x, v x*v (z-x)) = _ from folded_conv b (fun n => (hb n).le) hsb z]
    simp_rw [hconv]
    exact (lift_residue hβ z).tsum_eq
  let H := ∑ y : ZMod p, weight β y.val
  let S := ∑ x, v x
  have hS : S*S = H := by
    change (∑ x, v x)*(∑ x, v x) = ∑ y : ZMod p, weight β y.val
    simp_rw [← he]
    rw [sum_comm,sum_mul]
    apply sum_congr rfl
    intro x _
    rw [←mul_sum]
    congr 1
    exact ((Equiv.subRight x).sum_comp v).symm
  have hH : 0 < H := Finset.sum_pos (fun j _ => by unfold weight; positivity) univ_nonempty
  have hS0 : 0 ≤ S := sum_nonneg (fun x _ => hv x)
  have hSp : 0 < S := by nlinarith
  refine ⟨fun x => v x/S,fun x => div_nonneg (hv x) hSp.le,?_,fun z => ?_⟩
  · rw [←sum_div]; exact div_self hSp.ne'
  · simp_rw [div_mul_div_comm,←sum_div,he,hS]
    rfl

end FelixZipf
end

theorem OMA.solution : type_of% @OMA.S_mo_462586.main := by
  intro p _ _ β hβ
  exact FelixZipf.cyclic_zipf_sqrt p hβ
