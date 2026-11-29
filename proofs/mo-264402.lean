import OMAStatements.S_mo_264402

/-! T. Amdeberhan supplied the four-term seed (42,18,5,5) on MathOverflow 264402.
Normalize by the sum of the tuple. For an equal pair of weights r,r, set
u = r/(3-r) and replace the pair by u,u,2r-2u. This preserves both the total
weight and the sum of x/(1-x). The proof below clears denominators at each
step so that every tuple consists of positive integers. -/
namespace NesbittFamily

open OMA.S_mo_264402 Finset

private def entries {k : ℕ} (r : ℕ) (a : Fin k → ℕ) : Fin (k+2) → ℕ :=
  Fin.cons r (Fin.cons r a)

private def fraction (S x : ℚ) : ℚ := x / (S-x)

private lemma split_lhs {k : ℕ} (r : ℕ) (a : Fin k → ℕ) :
    lhs (entries r a) =
      2 * fraction (2*r + ((∑ i, a i : ℕ) : ℚ)) r +
      ∑ i, fraction (2*r + ((∑ j, a j : ℕ) : ℚ)) (a i) := by
  simp only [lhs, entries, fraction, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Nat.cast_sum, two_mul, add_assoc]

private lemma fraction_scale {d : ℚ} (hd : d ≠ 0) (S x : ℚ) :
    fraction (d*S) (d*x) = fraction S x := by
  unfold fraction
  rw [← mul_sub, mul_div_mul_left _ _ hd]

private lemma replace_pair {r s : ℚ} (hr : 0 < r) (hs : 0 ≤ s) :
    let S := 2*r+s
    let D := 5*r+3*s
    let u := r*S
    let v := 2*r*(3*r+2*s)
    2 * fraction (D*S) u + fraction (D*S) v = 2 * fraction S r := by
  dsimp only [fraction]
  rw [show (5*r+3*s)*(2*r+s)-r*(2*r+s) = (2*r+s)*(4*r+3*s) by ring,
      show (5*r+3*s)*(2*r+s)-2*r*(3*r+2*s) = (r+s)*(4*r+3*s) by ring,
      show 2*r+s-r = r+s by ring]
  have h1 : 0 < 2*r+s := by positivity
  have h2 : 0 < 4*r+3*s := by positivity
  have h3 : 0 < r+s := by positivity
  field_simp
  ring

private def Good (k : ℕ) : Prop :=
  ∃ (r : ℕ) (a : Fin k → ℕ), 0 < r ∧ (∀ i, 0 < a i) ∧ lhs (entries r a) = 2

private lemma extend {k : ℕ} (h : Good k) : Good (k+1) := by
  obtain ⟨r, a, hr, ha, hj⟩ := h
  let s := ∑ i, a i
  let S := 2*r+s
  let D := 5*r+3*s
  let u := r*S
  let v := 2*r*(3*r+2*s)
  let b : Fin (k+1) → ℕ := Fin.cons v (fun i => D*a i)
  have hS : 0 < S := by dsimp [S]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hu : 0 < u := Nat.mul_pos hr hS
  have hv : 0 < v := by dsimp [v]; positivity
  refine ⟨u, b, hu, ?_, ?_⟩
  · intro i
    refine Fin.cases hv (fun j => ?_) i
    exact Nat.mul_pos hD (ha j)
  · have htot : 2*u + ∑ i, b i = D*S := by
      simp only [b, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum]
      change 2*u + (v + D*s) = D*S
      dsimp only [u,v,D,S]
      ring
    have htotQ : 2*(u : ℚ) + ((∑ i, b i : ℕ) : ℚ) = (D : ℚ)*S := by
      exact_mod_cast htot
    have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
    have hrq : (0 : ℚ) < r := by exact_mod_cast hr
    have hsq : (0 : ℚ) ≤ s := by positivity
    have hpair : 2 * fraction ((D : ℚ)*S) u + fraction ((D : ℚ)*S) v =
        2 * fraction S r := by
      simpa [D,S,u,v] using replace_pair hrq hsq
    rw [split_lhs, htotQ, Fin.sum_univ_succ]
    simp only [b, Fin.cons_zero, Fin.cons_succ, Nat.cast_mul, fraction_scale hDq]
    rw [← add_assoc, hpair]
    rw [split_lhs] at hj
    simpa [S,s] using hj

private lemma seed : Good 2 := by
  refine ⟨5, ![18,42], by decide, ?_, ?_⟩
  · decide
  · decide +kernel

private lemma every (t : ℕ) : Good (t+2) := by
  induction t with
  | zero => exact seed
  | succ t ih => exact extend ih

end NesbittFamily

open NesbittFamily in
theorem OMA.solution : type_of% @OMA.S_mo_264402.main := by
  intro m hm
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, m = (t+2)+2 := ⟨m-4, by omega⟩
  obtain ⟨r,a,hr,ha,hj⟩ := every t
  refine ⟨entries r a, ?_, 2, hj⟩
  intro i
  exact Fin.cases hr (fun j => Fin.cases hr ha j) i
