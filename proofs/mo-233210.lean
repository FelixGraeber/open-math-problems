import OMAStatements.S_mo_233210

/-!
# Uniform bounds by occupation times in a harmonic coordinate

This independent proof of Snoop Catt’s question uses the drift of the absolute
displacement in harmonic coordinates to recover the cumulative return mass.
Second and fourth moments bound this mass above and below. Reversibility and
contraction then pass from partial sums to the individual even-time diagonal
terms. A separate classical route uses the heat kernel estimates of Thierry
Delmotte, DOI 10.4171/RMI/254, on the two parity chains.
-/

section
namespace FelixDrift
noncomputable section

/-- Backward transition operator for nearest-neighbor steps on the integers. -/
def trans (p : ℤ → ℝ) (f : ℤ → ℝ) (x : ℤ) : ℝ :=
  p x*f (x+1) + (1-p x)*f (x-1)

/-- Expected terminal payoff after n transitions from the given state. -/
def ev (p : ℤ → ℝ) : ℕ → (ℤ → ℝ) → ℤ → ℝ
  | 0, f => f
  | n+1, f => trans p (ev p n f)

def kernel (p : ℤ → ℝ) (n : ℕ) (x y : ℤ) : ℝ :=
  ev p n (fun j => if j=y then 1 else 0) x

theorem ev_step (p : ℤ → ℝ) (n : ℕ) (f : ℤ → ℝ) :
    ev p (n+1) f = ev p n (trans p f) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (trans p) ih

theorem ev_const (p : ℤ → ℝ) (n : ℕ) (c : ℝ) (x : ℤ) : ev p n (fun _ => c) x = c := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [ev, trans, ih]; ring

theorem ev_lin (p : ℤ → ℝ) (n : ℕ) (a b : ℝ) (f g : ℤ → ℝ) (x : ℤ) :
    ev p n (fun j => a*f j+b*g j) x = a*ev p n f x+b*ev p n g x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [ev,trans,ih]; ring

theorem ev_add (p : ℤ → ℝ) (n : ℕ) (f g : ℤ → ℝ) (x : ℤ) :
    ev p n (fun j => f j+g j) x = ev p n f x+ev p n g x := by
  simpa only [one_mul] using ev_lin p n 1 1 f g x

theorem ev_smul (p : ℤ → ℝ) (n : ℕ) (c : ℝ) (f : ℤ → ℝ) (x : ℤ) :
    ev p n (fun j => c*f j) x = c*ev p n f x := by
  simpa only [zero_mul,add_zero] using ev_lin p n c 0 f f x

theorem ev_mono {p : ℤ → ℝ} (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (n : ℕ) {f g : ℤ → ℝ}
    (h : ∀ j, f j ≤ g j) (x : ℤ) : ev p n f x ≤ ev p n g x := by
  induction n generalizing x with
  | zero => exact h x
  | succ n ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _) (hp x).1)
      (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr (hp x).2))

theorem kernel_rec (p : ℤ → ℝ) (n : ℕ) (x y : ℤ) :
    kernel p (n+1) x y = p x*kernel p n (x+1) y + (1-p x)*kernel p n (x-1) y := rfl

theorem kernel_nonneg {p : ℤ → ℝ} (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (n : ℕ) (x y : ℤ) :
    0 ≤ kernel p n x y := by
  rw [← ev_const p n 0 x]
  exact ev_mono hp n (fun j => by split <;> norm_num) x

theorem kernel_unreachable (p : ℤ → ℝ) (n : ℕ) (x y : ℤ) (h : (x+y+n)%2 ≠ 0) :
    kernel p n x y = 0 := by
  induction n generalizing x with
  | zero =>
    change (if x=y then (1:ℝ) else 0) = 0
    split <;> (first | omega | rfl)
  | succ n ih =>
    rw [kernel_rec,ih (x+1) (by omega),ih (x-1) (by omega)]
    ring

theorem kernel_odd (p : ℤ → ℝ) (n : ℕ) (z : ℤ) : kernel p (2*n+1) z z = 0 :=
  kernel_unreachable p _ _ _ (by omega)

end
end FelixDrift
end

section
open Filter
namespace FelixDrift

noncomputable def bias (z : ℤ) : ℝ := if z=0 then 0 else Real.exp (-|(z:ℝ)|)
noncomputable def probUp (z : ℤ) : ℝ := 1/2 + bias z

private theorem bias_range (z : ℤ) : 0 ≤ bias z ∧ bias z ≤ Real.exp (-1) := by
  by_cases hz : z=0
  · simp [bias,hz,(Real.exp_pos _).le]
  · have hi : (1:ℤ) ≤ |z| := by have h := abs_pos.mpr hz; omega
    have h : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast hi
    simp [bias,hz,(Real.exp_pos _).le,h]

private theorem mass_bounds : 0 < 1/2-Real.exp (-1) := by
  have h := Real.add_one_lt_exp (one_ne_zero (α:=ℝ))
  rw [Real.exp_neg]
  have hh : 2 < Real.exp 1 := by linarith
  exact sub_pos.mpr ((inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)).mpr (by linarith))

private theorem bias_summable : Summable bias := by
  have h0 : Real.exp (-1) < 1 := by simp
  have hs := summable_geometric_of_lt_one (Real.exp_pos (-1)).le h0
  have hgeo : Summable (fun z : ℤ => Real.exp (-|(z:ℝ)|)) := by
    apply summable_int_iff_summable_nat_and_neg.mpr
    constructor <;> apply hs.congr <;> intro n <;>
      simp [← Real.exp_nat_mul]
  exact Summable.of_nonneg_of_le (fun z => (bias_range z).1)
    (fun z => by by_cases hz : z=0 <;> simp [bias,hz]) hgeo

private noncomputable def odds (z : ℤ) := Real.log (probUp z/(1-probUp z))

private theorem odds_est (z : ℤ) :
    0 ≤ odds z ∧ odds z ≤ (2/(1/2-Real.exp (-1)))*bias z := by
  have hb := bias_range z
  have he := mass_bounds
  have h1 : (1/2:ℝ) ≤ probUp z := by unfold probUp; linarith
  have h2 : 1/2-Real.exp (-1) ≤ 1-probUp z := by unfold probUp; linarith
  have hd : 0 < 1-probUp z := he.trans_le h2
  have hp : 0 < probUp z := by linarith
  constructor
  · exact Real.log_nonneg ((one_le_div hd).mpr (by linarith))
  · apply (Real.log_le_sub_one_of_pos (div_pos hp hd)).trans
    rw [div_sub_one hd.ne']
    have hm : probUp z-(1-probUp z)=2*bias z := by unfold probUp; ring
    rw [hm]
    calc
      _ ≤ 2*bias z/(1/2-Real.exp (-1)) :=
        div_le_div_of_nonneg_left (by linarith) he h2
      _ = _ := by ring

private theorem odds_summable : Summable odds :=
  Summable.of_nonneg_of_le (fun z => (odds_est z).1) (fun z => (odds_est z).2)
    (bias_summable.mul_left _)

private noncomputable def accum (i : ℤ) : ℝ := ∑' j : ℤ, if j ≤ i then odds j else 0

private theorem accum_summable (i : ℤ) : Summable (fun j : ℤ => if j ≤ i then odds j else 0) :=
  Summable.of_nonneg_of_le (fun j => by split <;> first | exact (odds_est j).1 | rfl)
    (fun j => by split <;> first | rfl | exact (odds_est j).1) odds_summable

private theorem accum_range (i : ℤ) : 0 ≤ accum i ∧ accum i ≤ ∑' j, odds j := by
  constructor
  · exact tsum_nonneg (fun j => by split <;> first | exact (odds_est j).1 | rfl)
  · apply Summable.tsum_le_tsum _ _ odds_summable
    · intro j; split <;> first | rfl | exact (odds_est j).1
    · exact accum_summable i

private theorem accum_succ (i : ℤ) : accum (i+1) = accum i + odds (i+1) := by
  have hs : Summable (fun j : ℤ => if j ≤ i then odds j else 0) := by
    exact accum_summable i
  let single (j : ℤ) : ℝ := if j=i+1 then odds (i+1) else 0
  have ht : HasSum single (odds (i+1)) := by
    simpa [single] using (hasSum_single (f:=single) (i+1) (fun j hj => by simp [single,hj]))
  unfold accum
  rw [← ht.tsum_eq, ← hs.tsum_add ht.summable]
  apply tsum_congr; intro j
  dsimp only [single]
  split_ifs <;> simp_all <;> omega

private noncomputable def coordinate (s : ℤ → ℝ) : ℤ → ℝ
  | .ofNat n => ∑ j ∈ Finset.range n, s j
  | .negSucc n => -(∑ j ∈ Finset.range (n+1), s (Int.negSucc j))

private theorem coordinate_step (s : ℤ → ℝ) (i : ℤ) : coordinate s (i+1) - coordinate s i = s i := by
  cases i with
  | ofNat n =>
    change (∑ j ∈ Finset.range (n+1), s j) - (∑ j ∈ Finset.range n, s j) = _
    rw [Finset.sum_range_succ]; change _ = s (n:ℤ); ring
  | negSucc n =>
    cases n with
    | zero => simp [coordinate]
    | succ n =>
      change -(∑ j ∈ Finset.range (n+1), s (Int.negSucc j)) -
        -(∑ j ∈ Finset.range ((n+1)+1), s (Int.negSucc j)) = _
      rw [Finset.sum_range_succ _ (n+1)]; ring

/-- Uniform ellipticity, the harmonic coordinate, and a reversible measure
for the concrete summable drift in the source. -/
theorem weights :
    ∃ (e d D : ℝ) (H ρ : ℤ → ℝ), 0<e ∧ 0<d ∧ 0<D ∧
      (∀ i, e ≤ probUp i ∧ e ≤ 1-probUp i) ∧
      (∀ i, d ≤ H (i+1)-H i ∧ H (i+1)-H i ≤ D) ∧
      (∀ i, probUp i*(H (i+1)-H i) = (1-probUp i)*(H i-H (i-1))) ∧
      (∀ i, 0<ρ i) ∧ (∀ i, ρ i * probUp i = ρ (i+1)*(1-probUp (i+1))) := by
  let e := 1/2-Real.exp (-1)
  have ell (i : ℤ) : e ≤ probUp i ∧ e ≤ 1-probUp i := by
    have hb := bias_range i
    dsimp [e,probUp]
    constructor <;> linarith [Real.exp_pos (-1)]
  let s (i : ℤ) := Real.exp (-(accum i))
  have hspos (i : ℤ) : 0 < s i := Real.exp_pos _
  have he : 0 < e := mass_bounds
  have hrec (i : ℤ) : probUp (i+1)*s (i+1) = (1-probUp (i+1))*s i := by
    have hb := ell (i+1)
    have hp : 0<probUp (i+1) := he.trans_le hb.1
    have hq : 0<1-probUp (i+1) := he.trans_le hb.2
    dsimp only [s]
    rw [accum_succ,neg_add,Real.exp_add,Real.exp_neg (odds _), odds, Real.exp_log (div_pos hp hq)]
    field_simp
  let H := coordinate s
  let ρ (i : ℤ) := (probUp i * s i)⁻¹
  refine ⟨e,Real.exp (-(∑' j, odds j)),1,H,ρ,he,Real.exp_pos _,zero_lt_one,ell,?_,?_,?_,?_⟩
  · intro i
    rw [show H (i+1)-H i=s i from coordinate_step _ _]
    exact ⟨Real.exp_le_exp.mpr (neg_le_neg (accum_range i).2),Real.exp_le_one_iff.mpr (neg_nonpos.mpr (accum_range i).1)⟩
  · intro i
    have h := hrec (i-1)
    simp only [sub_add_cancel] at h
    have hback := coordinate_step s (i-1)
    simp only [sub_add_cancel] at hback
    simpa only [H,coordinate_step,hback] using h
  · intro i
    exact inv_pos.mpr (mul_pos (he.trans_le (ell i).1) (hspos i))
  · intro i
    have hp := he.trans_le (ell i).1
    have hq := he.trans_le (ell (i+1)).1
    dsimp only [ρ]
    field_simp [hp.ne', hq.ne', (hspos _).ne']
    linear_combination hrec i

end FelixDrift
end

section
namespace FelixDrift
noncomputable section

structure Scale (p : ℤ → ℝ) where
  H : ℤ → ℝ
  d : ℝ
  D : ℝ
  hd : 0 < d
  inc : ∀ j, d ≤ H (j+1)-H j ∧ H (j+1)-H j ≤ D
  harm : ∀ j, p j*(H (j+1)-H j) = (1-p j)*(H j-H (j-1))

private theorem bounds {p : ℤ → ℝ} (s : Scale p) (j : ℤ) :
    s.d ≤ s.H j-s.H (j-1) ∧ s.H j-s.H (j-1) ≤ s.D := by
  simpa using s.inc (j-1)

private theorem Dpos {p : ℤ → ℝ} (s : Scale p) : 0<s.D :=
  s.hd.trans_le ((s.inc 0).1.trans (s.inc 0).2)

private theorem second_step {p : ℤ → ℝ} (s : Scale p) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (z j : ℤ) :
    (s.H j-s.H z)^2+s.d^2 ≤ trans p (fun i => (s.H i-s.H z)^2) j ∧
    trans p (fun i => (s.H i-s.H z)^2) j ≤ (s.H j-s.H z)^2+s.D^2 := by
  let u := s.H (j+1)-s.H j
  let v := s.H j-s.H (j-1)
  let X := s.H j-s.H z
  have h : p j*u = (1-p j)*v := s.harm j
  have hu := s.inc j
  have hv := bounds s j
  have e : trans p (fun i => (s.H i-s.H z)^2) j = X^2 + p j*u^2+(1-p j)*v^2 := by
    simp only [trans]
    rw [show s.H (j+1)-s.H z=X+u by dsimp [u,X];ring,
        show s.H (j-1)-s.H z=X-v by dsimp [v,X];ring]
    linear_combination 2*X*h
  rw [e]
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s.hd.le hu.1 2) (hp j).1
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s.hd.le hv.1 2) (sub_nonneg.mpr (hp j).2)
  have c := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (s.hd.le.trans hu.1) hu.2 2) (hp j).1
  have d := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (s.hd.le.trans hv.1) hv.2 2) (sub_nonneg.mpr (hp j).2)
  dsimp [u,v,X]
  constructor <;> linarith

theorem ev_second {p : ℤ → ℝ} (s : Scale p) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (z : ℤ) (n : ℕ) :
    (n:ℝ)*s.d^2 ≤ ev p n (fun i => (s.H i-s.H z)^2) z ∧
    ev p n (fun i => (s.H i-s.H z)^2) z ≤ (n:ℝ)*s.D^2 := by
  induction n with
  | zero => simp [ev]
  | succ n ih =>
    rw [ev_step]
    have lo := ev_mono hp n (fun j => (second_step s hp z j).1) z
    have hi := ev_mono hp n (fun j => (second_step s hp z j).2) z
    rw [ev_add,ev_const] at lo hi
    push_cast
    constructor <;> linarith [ih.1,ih.2]

private theorem fourth_bound (x w D : ℝ) (hw : w^2 ≤ D^2) :
    (x+w)^4 ≤ x^4+4*x^3*w+8*D^2*x^2+3*D^4 := by
  have h₁ := mul_le_mul_of_nonneg_right hw (sq_nonneg x)
  have h₂ := pow_le_pow_left₀ (sq_nonneg w) hw 2
  nlinarith [sq_nonneg (x*w-w^2)]

private theorem fourth_step {p : ℤ → ℝ} (s : Scale p) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (z j : ℤ) :
    trans p (fun i => (s.H i-s.H z)^4) j ≤ (s.H j-s.H z)^4 +
      8*s.D^2*(s.H j-s.H z)^2+3*s.D^4 := by
  let X := s.H j-s.H z
  let u := s.H (j+1)-s.H j
  let v := s.H j-s.H (j-1)
  have h : p j*u = (1-p j)*v := s.harm j
  have hu := s.inc j
  have hv := bounds s j
  have h₁ := fourth_bound X u s.D (pow_le_pow_left₀ (s.hd.le.trans hu.1) hu.2 2)
  have h₂ := fourth_bound X (-v) s.D (by rw [neg_sq]; exact pow_le_pow_left₀ (s.hd.le.trans hv.1) hv.2 2)
  have a := mul_le_mul_of_nonneg_left h₁ (hp j).1
  have b := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr (hp j).2)
  change p j*(s.H (j+1)-s.H z)^4+(1-p j)*(s.H (j-1)-s.H z)^4 ≤ X^4+8*s.D^2*X^2+3*s.D^4
  rw [show s.H (j+1)-s.H z=X+u by dsimp [u,X];ring,
      show s.H (j-1)-s.H z=X+ -v by dsimp [v,X];ring]
  calc
    _ ≤ _ := add_le_add a b
    _ = _ := by linear_combination 4*X^3*h

theorem ev_fourth {p : ℤ → ℝ} (s : Scale p) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (z : ℤ) (n : ℕ) :
    ev p n (fun i => (s.H i-s.H z)^4) z ≤ 4*(n:ℝ)^2*s.D^4 := by
  induction n with
  | zero => simp [ev]
  | succ n ih =>
    rw [ev_step]
    have h := ev_mono hp n (fourth_step s hp z) z
    rw [ev_add,ev_const,ev_add,ev_smul] at h
    have h' := mul_le_mul_of_nonneg_left (ev_second s hp z n).2 (show 0 ≤ 8*s.D^2 by positivity)
    push_cast
    nlinarith [sq_nonneg (s.D^2)]

private theorem hmono {p : ℤ → ℝ} (s : Scale p) : StrictMono s.H :=
  strictMono_int_of_lt_succ (fun j => by linarith [(s.inc j).1,s.hd])

private theorem abs_step {p : ℤ → ℝ} (s : Scale p) (z j : ℤ) :
    trans p (fun i => |s.H i-s.H z|) j = |s.H j-s.H z| +
      2*p z*(s.H (z+1)-s.H z)*(if j=z then 1 else 0) := by
  have h := s.harm j
  simp only [trans]
  rcases lt_trichotomy j z with hj|rfl|hj
  · rw [if_neg hj.ne,abs_of_nonpos (sub_nonpos.mpr ((hmono s).monotone (by omega : j+1 ≤ z))),
      abs_of_nonpos (sub_nonpos.mpr ((hmono s).monotone (by omega : j-1 ≤ z))),
      abs_of_nonpos (sub_nonpos.mpr ((hmono s).monotone hj.le))]
    linarith
  · simp only [sub_self,abs_zero,if_true,mul_one,zero_add]
    rw [abs_of_nonneg (by linarith [(s.inc j).1,s.hd]),abs_of_nonpos (by linarith [(bounds s j).1,s.hd])]
    linarith
  · rw [if_neg hj.ne',abs_of_nonneg (sub_nonneg.mpr ((hmono s).monotone (by omega : z ≤ j+1))),
      abs_of_nonneg (sub_nonneg.mpr ((hmono s).monotone (by omega : z ≤ j-1))),
      abs_of_nonneg (sub_nonneg.mpr ((hmono s).monotone hj.le))]
    linarith

theorem occupation {p : ℤ → ℝ} (s : Scale p) (z : ℤ) (n : ℕ) :
    ev p n (fun i => |s.H i-s.H z|) z = 2*p z*(s.H (z+1)-s.H z)*
    ∑ k ∈ Finset.range n, kernel p k z z := by
  induction n with
  | zero => simp [ev]
  | succ n ih =>
    rw [ev_step,show trans p (fun i => |s.H i-s.H z|) = _ from funext (abs_step s z),ev_add,ev_smul,ih,Finset.sum_range_succ]
    rw [mul_add]
    rfl

end
end FelixDrift
end

section
namespace FelixDrift
noncomputable section

private theorem lin_quartic (x b : ℝ) (hb : 0<b) :
    b^2*x^2 ≤ b^3*|x|+x^4 := by
  have hx := abs_nonneg x
  rw [← sq_abs x, show x^4 = |x|^4 by rw [show (4:ℕ)=2*2 by decide, pow_mul,pow_mul,sq_abs]]
  rcases le_total |x| b with h|h
  · nlinarith [mul_nonneg (show 0 ≤ b^2*|x| by positivity) (sub_nonneg.mpr h), pow_nonneg hx 4]
  · nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le h 2) (sq_nonneg |x|), pow_nonneg hx 4,
      mul_nonneg (pow_nonneg hb.le 3) hx]

theorem abs_bounds {p : ℤ → ℝ} (s : Scale p) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (z : ℤ) (n : ℕ) :
    (s.d^3/(27*s.D^2))*Real.sqrt n ≤ ev p n (fun i => |s.H i-s.H z|) z ∧
    ev p n (fun i => |s.H i-s.H z|) z ≤ s.D*Real.sqrt n := by
  rcases eq_or_ne n 0 with rfl|hn
  · simp [ev]
  have hD := s.hd.trans_le ((s.inc 0).1.trans (s.inc 0).2)
  let t := Real.sqrt (n:ℝ)
  have ht : 0<t := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hn)
  have hsq : t^2 = (n:ℝ) := Real.sq_sqrt (by positivity)
  have h₂ := ev_second s hp z n
  have h₄ := ev_fourth s hp z n
  let b := 3*s.D^2*t/s.d
  have hb : 0<b := div_pos (by positivity) s.hd
  have point := ev_mono hp n (fun i => lin_quartic (s.H i-s.H z) b hb) z
  rw [ev_smul,ev_add,ev_smul] at point
  constructor
  · have hmult := mul_le_mul_of_nonneg_left h₂.1 (sq_nonneg b)
    apply (mul_le_mul_iff_right₀ (show 0 < b^3 by positivity)).mp
    change b^3*((s.d^3/(27*s.D^2))*t) ≤ _
    have e₁ : b^2*((n:ℝ)*s.d^2) = 9*s.D^4*(n:ℝ)^2 := by
      rw [← hsq]; dsimp [b]; field_simp [s.hd.ne']; ring
    have e₂ : b^3*((s.d^3/(27*s.D^2))*t) = s.D^4*(n:ℝ)^2 := by
      rw [← hsq]; dsimp [b]; field_simp [s.hd.ne',hD.ne']; ring
    rw [e₂]
    nlinarith [mul_nonneg (pow_nonneg hD.le 4) (sq_nonneg (n:ℝ))]
  · let B := s.D*t
    have hB : 0<B := mul_pos hD ht
    have point' (j : ℤ) : (2*B)*|s.H j-s.H z| ≤ (s.H j-s.H z)^2+B^2 := by
      nlinarith [sq_nonneg (|s.H j-s.H z|-B), sq_abs (s.H j-s.H z)]
    have h := ev_mono hp n point' z
    rw [ev_smul,ev_add,ev_const] at h
    have e : B^2 = (n:ℝ)*s.D^2 := by dsimp [B];rw [mul_pow,hsq,mul_comm]
    change _ ≤ B
    exact (mul_le_mul_iff_right₀ (show 0<2*B by positivity)).mp (by nlinarith [h₂.2])

theorem uniform_sums {p : ℤ → ℝ} (s : Scale p) {e : ℝ} (he : 0<e)
    (hp : ∀ x, e ≤ p x ∧ e ≤ 1-p x) :
    ∃ a b : ℝ, 0<a ∧ 0<b ∧ ∀ (z : ℤ) (n : ℕ),
      a*Real.sqrt n ≤ ∑ k ∈ Finset.range n, kernel p k z z ∧
      ∑ k ∈ Finset.range n, kernel p k z z ≤ b*Real.sqrt n := by
  have hD := s.hd.trans_le ((s.inc 0).1.trans (s.inc 0).2)
  have hd := s.hd
  have hp' (x : ℤ) : 0 ≤ p x ∧ p x ≤ 1 := ⟨he.le.trans (hp x).1,by linarith [(hp x).2]⟩
  refine ⟨(s.d^3/(27*s.D^2))/(2*s.D), s.D/(2*e*s.d), by positivity, by positivity, ?_⟩
  intro z n
  have ⟨lo,hi⟩ := abs_bounds s hp' z n
  rw [occupation] at lo hi
  have hl : 2*e*s.d ≤ 2*p z*(s.H (z+1)-s.H z) := by
    exact mul_le_mul (by linarith [(hp z).1]) (s.inc z).1 hd.le (by linarith [(hp z).1])
  have hu : 2*p z*(s.H (z+1)-s.H z) ≤ 2*s.D := by
    calc _ ≤ 2*1*s.D := by
           exact mul_le_mul (by linarith [(hp' z).2]) (s.inc z).2 (hd.le.trans (s.inc z).1) (by norm_num)
         _ = _ := by ring
  have hn : 0 ≤ ∑ k ∈ Finset.range n, kernel p k z z :=
    Finset.sum_nonneg (fun k _ => kernel_nonneg hp' k z z)
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hu hn]
  · rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hl hn]

end
end FelixDrift
end

section
namespace FelixDrift
noncomputable section

/-- A payoff vanishing beyond a finite interval. -/
def BoundedPayoff (f : ℤ → ℝ) : Prop :=
  ∃ K : ℤ, ∀ x, x < -K ∨ K < x → f x = 0

theorem BoundedPayoff.mul {f : ℤ → ℝ} (hf : BoundedPayoff f) (a : ℤ → ℝ) :
    BoundedPayoff (fun x => a x * f x) := by
  obtain ⟨K,hK⟩ := hf
  exact ⟨K, fun x hx => by simp [hK x hx]⟩

theorem BoundedPayoff.shift {f : ℤ → ℝ} (hf : BoundedPayoff f) (i : ℤ) :
    BoundedPayoff (fun x => f (x+i)) := by
  obtain ⟨K,hK⟩ := hf
  refine ⟨K+|i|, fun x hx => hK _ ?_⟩
  have := le_abs_self i
  have := neg_le_abs i
  omega

theorem BoundedPayoff.trans {f : ℤ → ℝ} (hf : BoundedPayoff f) (p : ℤ → ℝ) :
    BoundedPayoff (FelixDrift.trans p f) := by
  obtain ⟨K,hK⟩ := hf
  exact ⟨K+1, fun x hx => by
    simp [FelixDrift.trans, hK (x+1) (by omega), hK (x-1) (by omega)]⟩

theorem BoundedPayoff.ev {f : ℤ → ℝ} (hf : BoundedPayoff f) (p : ℤ → ℝ) (n : ℕ) :
    BoundedPayoff (FelixDrift.ev p n f) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact ih.trans p

theorem BoundedPayoff.summable {f : ℤ → ℝ} (hf : BoundedPayoff f) : Summable f := by
  obtain ⟨K,hK⟩ := hf
  apply summable_of_hasFiniteSupport
  apply (Set.finite_Icc (-K) K).subset
  intro x hx
  by_contra h
  apply hx
  apply hK
  simp only [Set.mem_Icc] at h
  omega

/-- The reversible inner product, also defined for a general first factor. -/
def pairing (ρ f g : ℤ → ℝ) : ℝ := ∑' x, ρ x*f x*g x

theorem pairing_trans {p ρ : ℤ → ℝ}
    (hbal : ∀ x, ρ x*p x = ρ (x+1)*(1-p (x+1)))
    (f g : ℤ → ℝ) (hg : BoundedPayoff g) :
    pairing ρ f (trans p g) = pairing ρ (trans p f) g := by
  let u (x : ℤ) := ρ x*(1-p x)*f (x-1)*g x
  let v (x : ℤ) := ρ x*p x*f (x+1)*g x
  have hu : BoundedPayoff u := hg.mul _
  have hv : BoundedPayoff v := hg.mul _
  have h : pairing ρ f (trans p g) = ∑' x, (u (x+1) + v (x+(-1))) := by
    apply tsum_congr
    intro x
    have h1 := hbal x
    have h2 := hbal (x-1)
    simp only [sub_add_cancel] at h2
    dsimp [trans,u,v]
    simp only [add_sub_cancel_right, ← sub_eq_add_neg, sub_add_cancel]
    linear_combination (f x*g (x+1))*h1 - (f x*g (x-1))*h2
  have sh (w : ℤ → ℝ) (a : ℤ) : (∑' x, w (x+a)) = ∑' x, w x :=
    (Equiv.addRight a).tsum_eq w
  rw [h, (hu.shift 1).summable.tsum_add (hv.shift (-1)).summable,
    sh u 1, sh v (-1),
    ← hu.summable.tsum_add hv.summable]
  apply tsum_congr
  intro x
  dsimp [u,v,trans]
  ring

theorem pairing_ev {p ρ : ℤ → ℝ}
    (hbal : ∀ x, ρ x*p x = ρ (x+1)*(1-p (x+1)))
    (n : ℕ) (f g : ℤ → ℝ) (hg : BoundedPayoff g) :
    pairing ρ f (ev p n g) = pairing ρ (ev p n f) g := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [show ev p (n+1) g = trans p (ev p n g) from rfl,
      pairing_trans hbal f _ (hg.ev p n), ih, ← ev_step]

theorem ev_compose (p : ℤ → ℝ) (k n : ℕ) (f : ℤ → ℝ) :
    ev p (k+n) f = ev p k (ev p n f) := by
  induction k with
  | zero => simp [ev]
  | succ k ih => rw [Nat.succ_add]; exact congrArg (trans p) ih

private def deltaZ (z x : ℤ) : ℝ := if x=z then 1 else 0

private theorem bounded_delta (z : ℤ) : BoundedPayoff (deltaZ z) := by
  refine ⟨|z|, fun x hx => if_neg ?_⟩
  have := le_abs_self z
  have := neg_le_abs z
  omega

private theorem energy_even {p ρ : ℤ → ℝ}
    (hbal : ∀ x, ρ x*p x = ρ (x+1)*(1-p (x+1))) (n : ℕ) (z : ℤ) :
    ρ z * kernel p (2*n) z z =
      pairing ρ (ev p n (deltaZ z)) (ev p n (deltaZ z)) := by
  calc
    _ = pairing ρ (deltaZ z) (ev p (2*n) (deltaZ z)) := by
      unfold pairing
      rw [tsum_eq_single z]
      · rw [show deltaZ z z = 1 by simp [deltaZ], mul_one]; rfl
      · intro i hi
        simp [deltaZ,hi]
    _ = _ := by
      rw [two_mul,ev_compose,pairing_ev hbal n _ _ ((bounded_delta z).ev p n)]

theorem energy_contract {p ρ : ℤ → ℝ} (hp : ∀ x, 0≤p x ∧ p x≤1)
    (hρ : ∀ x, 0<ρ x) (hbal : ∀ x, ρ x*p x = ρ (x+1)*(1-p (x+1)))
    (f : ℤ → ℝ) (hf : BoundedPayoff f) :
    pairing ρ (trans p f) (trans p f) ≤ pairing ρ f f := by
  let g (x : ℤ) := f x * f x
  have hg : BoundedPayoff g := hf.mul f
  calc
    _ ≤ pairing ρ (fun _ => 1) (trans p g) := by
      apply Summable.tsum_le_tsum
      · intro x
        dsimp [trans,g]
        rw [mul_one,mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (hρ x).le
        have hn := mul_nonneg (mul_nonneg (hp x).1 (sub_nonneg.mpr (hp x).2))
          (sq_nonneg (f (x+1)-f (x-1)))
        linarith only [show 0 ≤ (p x * (1-p x))*(f (x+1)-f (x-1))^2 from hn]
      · exact ((hf.trans p).mul _).summable
      · exact ((hg.trans p).mul _).summable
    _ = _ := by
      rw [pairing_trans hbal _ g hg]
      apply tsum_congr
      intro x
      dsimp [trans,g]
      ring

/-- Even-time return probabilities for a reversible birth-death kernel decrease. -/
theorem kernel_even_antitone {p ρ : ℤ→ℝ} (hp : ∀ x, 0≤p x ∧ p x≤1)
    (hρ : ∀ x, 0<ρ x) (hbal : ∀ x, ρ x*p x = ρ (x+1)*(1-p (x+1))) (z : ℤ) :
    Antitone (fun n : ℕ => kernel p (2*n) z z) := by
  apply antitone_nat_of_succ_le
  intro n
  apply le_of_mul_le_mul_left _ (hρ z)
  rw [energy_even hbal,energy_even hbal]
  exact energy_contract hp hρ hbal _ ((bounded_delta z).ev p n)

end
end FelixDrift
end

section
open Finset Real
namespace FelixDrift

theorem density_of_sqrt_sums (L U : ℝ) (hL : 0<L) (hU : 0<U) :
    ∃ l : ℝ, 0<l ∧ ∀ (a : ℕ → ℝ), Antitone a → (∀ k, 0≤a k) →
      (∀ n : ℕ, 0<n → L*sqrt n ≤ ∑ k ∈ range n, a k ∧ ∑ k ∈ range n, a k ≤ U*sqrt n) →
      ∀ n : ℕ, 0<n → l/sqrt n ≤ a n ∧ a n ≤ U/sqrt n := by
  obtain ⟨m,hm⟩ := exists_nat_gt (U/L+2)
  have hmR : 1 < (m:ℝ) := by linarith [div_pos hU hL]
  have hmnat : 1 < m := by exact_mod_cast hmR
  have hmcoef : L ≤ L*(m:ℝ)-U := by
    have := (div_lt_iff₀ hL).mp (show U/L < (m:ℝ)-1 by linarith)
    linarith
  refine ⟨L/((m:ℝ)^2),div_pos hL (by positivity),?_⟩
  intro a ha h0 hs n hn
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hr : 0 < sqrt (n:ℝ) := sqrt_pos.mpr hnR
  have hnr := Real.sq_sqrt hnR.le
  let k := m^2*n
  have hnk : n≤k := Nat.le_mul_of_pos_left _ (by positivity)
  have hkn : 0<k := lt_of_lt_of_le hn hnk
  have hkr : sqrt (k:ℝ)=(m:ℝ)*sqrt (n:ℝ) := by
    simp [k,Real.sqrt_mul,Real.sqrt_sq]
  have htail : ∑ i ∈ Ico n k, a i ≤ (k:ℝ) * a n := by
    calc
      _ ≤ ∑ _i ∈ Ico n k, a n := sum_le_sum fun i hi => ha (mem_Ico.mp hi).1
      _ = ((k-n:ℕ):ℝ)*a n := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le k n) (h0 _)
  have hsum := Finset.sum_range_add_sum_Ico a hnk
  have hhigh := (hs n hn).2
  have hlow := (hs k hkn).1
  rw [hkr] at hlow
  have hlower : L*sqrt (n:ℝ) ≤ (k:ℝ)*a n := by
    linarith [mul_le_mul_of_nonneg_right hmcoef hr.le]
  have hupper : (n:ℝ)*a n ≤ U*sqrt (n:ℝ) := by
    apply le_trans _ hhigh
    calc
      _ = ∑ _i ∈ range n, a n := by simp
      _ ≤ _ := sum_le_sum fun i hi => ha (mem_range.mp hi).le
  constructor
  · rw [div_div, div_le_iff₀ (mul_pos (sq_pos_of_pos (lt_trans zero_lt_one hmR)) hr)]
    dsimp [k] at hlower
    push_cast at hlower
    apply le_of_mul_le_mul_right (a:=sqrt (n:ℝ)) _ hr
    calc
      _ ≤ _ := hlower
      _ = _ := by linear_combination -(m:ℝ)^2 * a n * hnr
  · rw [le_div_iff₀ hr]
    apply le_of_mul_le_mul_right (a:=sqrt (n:ℝ)) _ hr
    calc
      _ = (n:ℝ)*a n := by linear_combination a n * hnr
      _ ≤ _ := hupper

end FelixDrift
end

section
open Real Finset
namespace FelixDrift

theorem even_sum (p : ℤ → ℝ) (z : ℤ) (n : ℕ) :
    ∑ k ∈ range (2*n), kernel p k z z = ∑ k ∈ range n, kernel p (2*k) z z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,sum_range_succ,sum_range_succ, kernel_odd,ih,add_zero]
    rw [sum_range_succ]

theorem profile (p ρ : ℤ → ℝ) (s : Scale p) {e : ℝ} (he : 0<e)
    (hel : ∀ x, e ≤ p x ∧ e ≤ 1-p x) (hρ : ∀ x, 0 < ρ x)
    (hbal : ∀ x, ρ x*p x = ρ (x+1)*(1-p (x+1))) :
    ∃ l u : ℝ, 0<l ∧ 0<u ∧ ∀ (z : ℤ) (n : ℕ), 0<n →
      l/sqrt n ≤ kernel p (2*n) z z ∧ kernel p (2*n) z z ≤ u/sqrt n := by
  obtain ⟨L,U,hL,hU,hs⟩ := uniform_sums s he hel
  have hs₂ : 0<sqrt 2 := by positivity
  obtain ⟨l,hl,h⟩ := density_of_sqrt_sums (L*sqrt 2) (U*sqrt 2) (mul_pos hL hs₂) (mul_pos hU hs₂)
  refine ⟨l,U*sqrt 2,hl,mul_pos hU hs₂,?_⟩
  intro z
  have hp (x : ℤ) : 0 ≤ p x ∧ p x ≤ 1 := ⟨he.le.trans (hel x).1,by linarith [(hel x).2]⟩
  apply h _ (kernel_even_antitone hp hρ hbal z) (fun k => kernel_nonneg hp _ _ _)
  intro n _
  have hb := hs z (2*n)
  rw [even_sum] at hb
  push_cast at hb
  rwa [Real.sqrt_mul (by norm_num : (0:ℝ)≤2),← mul_assoc,← mul_assoc] at hb

theorem compare {p : ℤ → ℝ} {l u : ℝ} (hl : 0<l) (hu : 0<u)
    (hpro : ∀ (z : ℤ) (n : ℕ), 0<n →
      l/sqrt n ≤ kernel p (2*n) z z ∧ kernel p (2*n) z z ≤ u/sqrt n) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ (z : ℤ) (t : ℕ),
      c*kernel p t z z ≤ kernel p t 0 0 ∧ kernel p t 0 0 ≤ C*kernel p t z z := by
  refine ⟨min 1 (l/u),max 1 (u/l),lt_min zero_lt_one (div_pos hl hu),
    lt_max_of_lt_left zero_lt_one,?_⟩
  intro z t
  rcases Nat.even_or_odd t with ⟨n,ht⟩|⟨n,ht⟩
  · have ht' : t=2*n := by omega
    rw [ht']
    rcases eq_or_ne n 0 with rfl|hn
    · simp [kernel,ev]
    have hn' := Nat.pos_of_ne_zero hn
    have h₀ := hpro 0 n hn'
    have hz := hpro z n hn'
    have hpos : 0≤kernel p (2*n) z z := (div_nonneg hl.le (sqrt_nonneg _)).trans hz.1
    constructor
    · calc
        _ ≤ (l/u)*(u/sqrt n) := mul_le_mul (min_le_right _ _) hz.2 hpos (div_pos hl hu).le
        _ = l/sqrt n := by field_simp
        _ ≤ _ := h₀.1
    · calc
        _ ≤ u/sqrt n := h₀.2
        _ = (u/l)*(l/sqrt n) := by field_simp
        _ ≤ _ := mul_le_mul (le_max_right _ _) hz.1 (div_nonneg hl.le (sqrt_nonneg _)) (le_max_of_le_left zero_le_one)
  · have ht' : t=2*n+1 := by omega
    simp [ht',kernel_odd]

theorem answer :
    (∃ l u : ℝ, 0<l ∧ 0<u ∧ ∀ (z : ℤ) (n : ℕ), 0<n →
      l/sqrt n ≤ kernel probUp (2*n) z z ∧ kernel probUp (2*n) z z ≤ u/sqrt n) ∧
    (∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ (z : ℤ) (t : ℕ),
      c*kernel probUp t z z ≤ kernel probUp t 0 0 ∧ kernel probUp t 0 0 ≤ C*kernel probUp t z z) := by
  obtain ⟨e,d,D,H,ρ,he,hd,_,hel,hinc,hh,hρ,hbal⟩ := weights
  obtain ⟨l,u,hl,hu,hpro⟩ := profile probUp ρ ⟨H,d,D,hd,hinc,hh⟩ he hel hρ hbal
  exact ⟨⟨l,u,hl,hu,hpro⟩,compare hl hu hpro⟩

end FelixDrift
end

private theorem felix_drift_model (n : ℕ) (x y : ℤ) :
    OMA.S_mo_233210.transition n x y = FelixDrift.kernel FelixDrift.probUp n x y := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [OMA.S_mo_233210.transition, FelixDrift.kernel_rec, ih, ih]
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_233210.main := by
  simpa only [felix_drift_model] using FelixDrift.answer
