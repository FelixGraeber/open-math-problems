import OMAReductions.R_opg_quartic_rationally_derived_polynomials_R1
import Mathlib

open Polynomial

/-- Infinite descent at 2 for the Eisenstein norm form. -/
private theorem no_integral_norm_six (d : ℕ) (hd : 0 < d) :
    ∀ a b : ℤ, a ^ 2 + a * b + b ^ 2 ≠ 6 * (d : ℤ) ^ 2 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a b h
    have parity (z : ℤ) : ∃ t : ℤ, z = 2 * t ∨ z = 2 * t + 1 := ⟨z / 2, by omega⟩
    obtain ⟨x, hx | hx⟩ := parity a <;> obtain ⟨y, hy | hy⟩ := parity b
    all_goals rw [hx, hy] at h
    case inl.inl =>
      have he : d = 2 * (d / 2) := by
        by_contra hn
        have hodd : (d : ℤ) = 2 * (↑(d / 2) : ℤ) + 1 := by omega
        rw [hodd] at h
        ring_nf at h
        omega
      have he' : (d : ℤ) = 2 * (↑(d / 2) : ℤ) := by exact_mod_cast he
      apply ih (d / 2) (by omega) (by omega) x y
      rw [he'] at h
      nlinarith only [h]
    all_goals (ring_nf at h; omega)

private theorem no_rational_norm_six (u v : ℚ) : u^2 + u*v + v^2 ≠ 6 := by
  intro h
  let d := u.den * v.den
  let a := u.num * (v.den : ℤ)
  let b := v.num * (u.den : ℤ)
  apply no_integral_norm_six d (Nat.mul_pos u.pos v.pos) a b
  have edu : (u.den : ℚ) ≠ 0 := by exact_mod_cast u.den_nz
  have edv : (v.den : ℚ) ≠ 0 := by exact_mod_cast v.den_nz
  have ha : (a : ℚ) = u * (d : ℚ) := by
    dsimp [a,d]
    push_cast
    conv_rhs => lhs; rw [← u.num_div_den]
    field_simp
  have hb : (b : ℚ) = v * (d : ℚ) := by
    dsimp [b,d]
    push_cast
    conv_rhs => lhs; rw [← v.num_div_den]
    field_simp
  have ht : (a : ℚ)^2 + (a : ℚ)*(b : ℚ) + (b : ℚ)^2 = 6 * (d : ℚ)^2 := by
    rw [ha,hb]
    linear_combination (d : ℚ)^2 * h
  exact_mod_cast ht

theorem OMA.solution : OMA.R_opg_quartic_rationally_derived_polynomials_R1.H1 := by
  rintro ⟨p, hm, hdeg, h3, _, h0, hcard, hrd⟩
  let A := p.coeff 2
  let B := p.coeff 1
  have hp : p = X^4 + C A * X^2 + C B * X := by
    ext n
    rcases n with _ | _ | _ | _ | _ | n
    · simp [h0, coeff_X_pow]
    · simp [B, coeff_X_pow]
    · simp [A, coeff_X_pow]
    · simp [h3, coeff_X_pow]
    · have h4 : p.coeff 4 = 1 := by rw [← hdeg, ← leadingCoeff, hm.leadingCoeff]
      simp [h4, coeff_X_pow]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n+5)]
      simp [coeff_X_pow]
  let S := p.roots.toFinset
  have hS : S.card = 4 := hcard
  obtain ⟨a, ha, ha0⟩ := Finset.exists_mem_ne (s := S) (by omega) 0
  have hSa : (S.erase a).card = 3 := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb', hb0⟩ := Finset.exists_mem_ne (s := S.erase a) (by omega) 0
  obtain ⟨hba, hb⟩ := Finset.mem_erase.mp hb'
  have heval (t : ℚ) (ht : t ∈ S) (hn : t ≠ 0) : t^3 + A*t + B = 0 := by
    have e := (mem_roots hm.ne_zero).mp (Multiset.mem_toFinset.mp ht)
    change p.eval t = 0 at e
    rw [hp] at e
    simp only [eval_add, eval_pow, eval_X, eval_C, eval_mul] at e
    apply (mul_eq_zero.mp (show t * (t^3 + A*t + B) = 0 by nlinarith only [e])).resolve_left hn
  have heq : a^2 + a*b + b^2 = -A := by
    have e : (b-a)*(a^2+a*b+b^2+A) = 0 := by
      linear_combination heval b hb hb0 - heval a ha ha0
    have e' := (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hba)
    linarith
  let q : ℚ[X] := C 12 * X^2 + C (2*A)
  have hq : (derivative^[2]) p = q := by
    change derivative (derivative p) = _
    rw [hp]
    simp [q, derivative_add, derivative_X, map_mul, map_ofNat]
    ring
  have hqd : q.natDegree = 2 := by dsimp [q]; compute_degree!
  have hqn : q ≠ 0 := by intro hz; simp [hz] at hqd
  have hs : q.Splits := hq ▸ hrd 2 (hq ▸ hqn)
  obtain ⟨y, hy⟩ := hs.exists_eval_eq_zero (by rw [degree_eq_natDegree hqn, hqd]; decide)
  dsimp [q] at hy
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at hy
  have hh : a^2 + a*b + b^2 = 6*y^2 := by linarith
  have hyn : y ≠ 0 := by
    intro hz
    rw [hz] at hh
    apply ha0
    nlinarith [sq_nonneg (a+b), sq_nonneg b, sq_nonneg a]
  apply no_rational_norm_six (a/y) (b/y)
  field_simp
  nlinarith only [hh]
