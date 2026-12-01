import OMAStatements.S_mo_392036
import Mathlib

/-!
# Rotational maximum of the exponentially weighted mean of the roots of unity

Original question: https://mathoverflow.net/q/392036 .
Aryan-Poonacha's formal statement records the affirmative answer.
This proof compares all real projections with the unrotated one. On two parity
grids, the difference is the quadratic form of a positive semidefinite
exponential kernel. Its power series has a sum of squares at each order.
The comparison is also related to the classical Ginibre inequalities (Messager, Miracle-Solé and Pfister, 1978).
-/

section

open scoped BigOperators
namespace FelixClock

/-- Each Taylor coefficient of the quadratic form is a nonnegative multiple of a square. -/
theorem exp_kernel_psd {ι : Type*} [Fintype ι] (a : ℝ) (ha : 0 ≤ a) (x A : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, A i * A j * Real.exp (a * x i * x j) := by
  have h (i j : ι) : HasSum (fun k : ℕ => (A i*A j) * ((a*x i*x j)^k / k.factorial))
      (A i*A j * Real.exp (a*x i*x j)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (a*x i*x j)).mul_left (A i*A j)
  have H := hasSum_sum (s := Finset.univ) fun (i : ι) _ =>
    hasSum_sum (s := Finset.univ) fun (j : ι) _ => h i j
  rw [← H.tsum_eq]
  apply tsum_nonneg
  intro k
  have he : (∑ i, ∑ j, (A i * A j) * ((a*x i*x j)^k / (k.factorial:ℝ))) =
      (a^k / (k.factorial:ℝ)) * (∑ i, A i * x i^k)^2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [mul_pow]
    ring
  rw [he]
  positivity

end FelixClock

end

section

namespace FelixClock
open Finset OMA.S_mo_392036

private theorem sum_shift_one (n : ℕ) (f : ℤ → ℝ) (hf : Function.Periodic f n) (z : ℤ) :
    (∑ i ∈ range n, f (z + i + 1)) = ∑ i ∈ range n, f (z + i) := by
  have h₁ := Finset.sum_range_succ' (fun i : ℕ => f (z + i)) n
  have h₂ := Finset.sum_range_succ (fun i : ℕ => f (z + i)) n
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero] at h₁ h₂
  have h₃ := hf z
  simp only [← add_assoc] at h₁
  linarith

private theorem sum_shift (n : ℕ) (f : ℤ → ℝ) (hf : Function.Periodic f n) (a : ℕ) :
    (∑ i ∈ range n, f ((a : ℤ) + i)) = ∑ i ∈ range n, f i := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [← ih]
    convert sum_shift_one n f hf a using 2
    push_cast
    ring_nf

private theorem adjacent_pairs (n : ℕ) (f : ℕ → ℝ) :
    (∑ a ∈ range n, (f (2*a) + f (2*a+1))) = ∑ i ∈ range (n+n), f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n+1+(n+1) = (n+n+1)+1 by omega, sum_range_succ, sum_range_succ,
      sum_range_succ, ih]
    simp only [two_mul]
    ring

theorem parity_grid (n : ℕ) (F : ℤ → ℤ → ℝ)
    (hF₁ : ∀ k, Function.Periodic (fun j => F j k) n)
    (hF₂ : ∀ j, Function.Periodic (F j) n) :
    (∑ a ∈ range n, ∑ b ∈ range n, F ((b:ℤ)-a) (b+a)) +
      (∑ a ∈ range n, ∑ b ∈ range n, F ((b:ℤ)-a) (b+a+1)) =
      2 * ∑ j ∈ range n, ∑ k ∈ range n, F j k := by
  have shift (a : ℕ) (h : ℤ) :
      (∑ b ∈ range n, F ((b:ℤ)-a) (b+a+h)) =
        ∑ j ∈ range n, F j ((j:ℤ)+2*a+h) := by
    let f (b : ℤ) := F (b-a) (b+a+h)
    have hp : Function.Periodic f n := by
      intro b
      dsimp [f]
      rw [show b + n - a = (b-a) + n by ring,
        show b + n + a + h = (b + a + h) + n by ring, hF₂ _ _]
      exact hF₁ _ _
    have hs := (sum_shift n f hp a).symm
    simpa only [f, add_sub_cancel_left] using hs.trans (by
      apply sum_congr rfl
      intro i _
      dsimp [f]
      congr 1 <;> ring)
  have h₀ (a : ℕ) :
      (∑ b ∈ range n, F ((b:ℤ)-a) (b+a)) =
      ∑ j ∈ range n, F j ((j:ℤ)+2*a) := by simpa using shift a 0
  simp_rw [h₀, shift _ 1]
  rw [sum_comm, sum_comm (f := fun a j : ℕ => F j ((j:ℤ)+2*a+1)), ← sum_add_distrib]
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← sum_add_distrib]
  have hp := adjacent_pairs n (fun i : ℕ => F j ((j:ℤ)+i))
  push_cast at hp
  simp only [← add_assoc] at hp
  rw [hp, sum_range_add]
  have hs₁ := sum_shift n (F j) (hF₂ j) j
  have hs₂ : (∑ i ∈ range n, F j ((j:ℤ) + ((n+i:ℕ):ℤ))) =
      ∑ i ∈ range n, F j ((j:ℤ)+i) := by
    apply sum_congr rfl
    intro i _
    push_cast
    rw [show (j:ℤ) + (n+i) = (j+i) + n by ring, hF₂ _ _]
  rw [hs₂, hs₁]
  ring

end FelixClock

end

section

namespace FelixClock
open Finset OMA.S_mo_392036

private theorem paired_trig (s v d θ φ r : ℝ) :
    (Real.cos (s-v) - Real.cos (s+v+d-φ)) *
      Real.exp (r*Real.cos (s-v) + r*Real.cos (s+v+d+θ)) =
    2 * (Real.sin (v+(d-φ)/2) * Real.sin (s+(d-φ)/2) *
      Real.exp ((2*r)*Real.cos (v+(d+θ)/2)*Real.cos (s+(d+θ)/2))) := by
  rw [← mul_add, Real.cos_add_cos, Real.cos_sub_cos]
  rw [show (s-v+(s+v+d-φ))/2 = s+(d-φ)/2 by ring,
    show (s-v-(s+v+d-φ))/2 = -(v+(d-φ)/2) by ring,
    show (s-v+(s+v+d+θ))/2 = s+(d+θ)/2 by ring,
    show (s-v-(s+v+d+θ))/2 = -(v+(d+θ)/2) by ring,
    Real.sin_neg, Real.cos_neg]
  rw [show r * (2 * Real.cos (s+(d+θ)/2) * Real.cos (v+(d+θ)/2)) =
    2*r*Real.cos (v+(d+θ)/2)*Real.cos (s+(d+θ)/2) by ring]
  ring

private noncomputable def gap (n : ℕ) (r θ φ : ℝ) (j k : ℤ) : ℝ :=
  (Real.cos (angle n j) - Real.cos (angle n k - φ)) *
    Real.exp (r*Real.cos (angle n j) + r*Real.cos (angle n k + θ))

private theorem angle_period (n : ℕ) (hn : 0 < n) (j : ℤ) :
    angle n (j+n) = angle n j + 2*Real.pi := by
  simp only [angle, Int.cast_add, Int.cast_natCast, mul_add]
  field_simp

private theorem grid_pos (n : ℕ) (r θ φ : ℝ) (hr : 0 ≤ r) (h : ℤ) :
    0 ≤ ∑ a ∈ range n, ∑ b ∈ range n, gap n r θ φ ((b:ℤ)-a) (b+a+h) := by
  let x (i : ℕ) := Real.cos (angle n i + (angle n h + θ)/2)
  let A (i : ℕ) := Real.sin (angle n i + (angle n h - φ)/2)
  have eqn (a b : ℕ) : gap n r θ φ ((b:ℤ)-a) (b+a+h) =
      2 * (A a * A b * Real.exp ((2*r)*x a*x b)) := by
    unfold gap
    rw [show angle n ((b:ℤ)-a) = angle n b-angle n a by simp [angle, mul_sub],
      show angle n ((b:ℤ)+a+h) = angle n b+angle n a+angle n h by simp [angle, mul_add]]
    exact paired_trig _ _ _ _ _ _
  simp_rw [eqn, ← Finset.mul_sum]
  apply mul_nonneg (by norm_num)
  have hp := exp_kernel_psd (2*r) (by positivity) (fun i : Fin n => x i) (fun i : Fin n => A i)
  simp_rw [← Fin.sum_univ_eq_sum_range]
  exact hp

theorem projection (n : ℕ) (hn : 0 < n) (r θ φ : ℝ) (hr : 0 ≤ r) :
    (∑ k ∈ range n, Real.cos (angle n k - φ) * weight n r θ k) * denom n r 0 ≤
      (∑ j ∈ range n, Real.cos (angle n j) * weight n r 0 j) * denom n r θ := by
  have h₁ (k : ℤ) : Function.Periodic (fun j => gap n r θ φ j k) n := by
    intro j
    simp only [gap, angle_period n hn, Real.cos_add_two_pi]
  have h₂ (j : ℤ) : Function.Periodic (gap n r θ φ j) n := by
    intro k
    simp only [gap, angle_period n hn]
    rw [show angle n k + 2*Real.pi - φ = (angle n k - φ)+2*Real.pi by ring,
      show angle n k + 2*Real.pi + θ = (angle n k + θ)+2*Real.pi by ring]
    simp only [Real.cos_add_two_pi]
  have hpar := parity_grid n (gap n r θ φ) h₁ h₂
  have hp₀ : 0 ≤ ∑ a ∈ range n, ∑ b ∈ range n, gap n r θ φ ((b:ℤ)-a) (b+a) := by
    simpa using grid_pos n r θ φ hr 0
  have hp₁ := grid_pos n r θ φ hr 1
  have hp : 0 ≤ ∑ j ∈ range n, ∑ k ∈ range n, gap n r θ φ j k := by linarith
  have eqn (j k : ℕ) : gap n r θ φ j k =
      (Real.cos (angle n j)*weight n r 0 j)*weight n r θ k -
      weight n r 0 j*(Real.cos (angle n k-φ)*weight n r θ k) := by
    simp only [gap, weight, add_zero, Real.exp_add]
    ring
  simp_rw [eqn, sum_sub_distrib, ← Finset.mul_sum] at hp
  rw [← sum_mul, ← sum_mul] at hp
  unfold denom
  nlinarith only [hp]

end FelixClock

end

section

open OMA.S_mo_392036

namespace FelixClock

theorem denom_pos (n : ℕ) (hn : 0 < n) (r θ : ℝ) : 0 < denom n r θ := by
  exact Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨0, Finset.mem_range.mpr hn⟩

theorem rotated_proj (n : ℕ) (r θ φ : ℝ) :
    (num n r θ * Complex.exp (-((φ : ℂ) * Complex.I))).re =
      ∑ j ∈ Finset.range n, Real.cos (angle n j - φ) * weight n r θ j := by
  simp only [num, Finset.sum_mul, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_right_comm, ← Complex.exp_add]
  have he : (angle n j : ℂ) * Complex.I + -((φ : ℂ) * Complex.I) =
      ((angle n j - φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  simp [he, Complex.mul_re, Complex.exp_re, Complex.mul_im]

theorem arg_proj (z : ℂ) : (z * Complex.exp (-((z.arg : ℂ) * Complex.I))).re = ‖z‖ := by
  calc
    _ = ((‖z‖ : ℂ) * (Complex.exp ((z.arg : ℂ) * Complex.I) *
      Complex.exp (-((z.arg : ℂ) * Complex.I)))).re := by rw [← mul_assoc, Complex.norm_mul_exp_arg_mul_I]
    _ = _ := by simp [← Complex.exp_add]

theorem from_projection
    (proj : ∀ (n : ℕ), 0 < n → ∀ (r θ φ : ℝ), 0 ≤ r →
      (∑ k ∈ Finset.range n, Real.cos (angle n k - φ) * weight n r θ k) * denom n r 0 ≤
      (∑ j ∈ Finset.range n, Real.cos (angle n j) * weight n r 0 j) * denom n r θ) :
    type_of% @OMA.S_mo_392036.main := by
  intro n hn r hr θ _
  have h := proj n hn r θ (num n r θ).arg hr
  rw [← rotated_proj, arg_proj] at h
  have hzero := rotated_proj n r 0 0
  simp at hzero
  rw [← hzero] at h
  exact (div_le_div_iff₀ (denom_pos n hn r θ) (denom_pos n hn r 0)).mpr
    (h.trans (mul_le_mul_of_nonneg_right (Complex.re_le_norm _) (denom_pos n hn r θ).le))

end FelixClock

end

theorem OMA.solution : type_of% @OMA.S_mo_392036.main :=
  FelixClock.from_projection FelixClock.projection
