import OMAStatements.S_mo_490705

namespace OMA.MO490705

open OMA.S_mo_490705

/-!
Choose positive integer nodes and interpolate each prescribed rank ordering. For a polynomial
with integer coefficients, realize each coefficient by a block of exponents of the desired
parity. As the spacing between blocks tends to infinity the resulting evaluations at negative
sample points converge to the polynomial values at the positive nodes. A single spacing works
for all orderings because there are only finitely many of them.
-/
open Filter Finset Polynomial
open scoped Topology BigOperators Polynomial


noncomputable def sample (y : ℝ) (m : ℕ) : ℝ :=
  -Real.exp (Real.log y / (2 * (m : ℝ)))

private def atom (m j t : ℕ) (c : ℤ) : ℕ :=
  2 * (m * j + (t+1)) + (if c < 0 then 1 else 0)

private def terms (P : ℤ[X]) := P.support.sigma (fun j => Finset.range (P.coeff j).natAbs)

noncomputable def exponents (P : ℤ[X]) (m : ℕ) : Finset ℕ :=
  (terms P).image (fun u => atom m u.1 u.2 (P.coeff u.1))

theorem exp_pos (P : ℤ[X]) (m k : ℕ) (h : k ∈ exponents P m) : 1 ≤ k := by
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h
  unfold atom
  omega

private theorem atom_inj (P : ℤ[X]) (m : ℕ) (hm : P.support.sup (fun j => (P.coeff j).natAbs) ≤ m) :
    Set.InjOn (fun u : Σ _ : ℕ, ℕ => atom m u.1 u.2 (P.coeff u.1)) (↑(terms P)) := by
  rintro ⟨i,t⟩ hit ⟨j,s⟩ hjs heq
  obtain ⟨hi,ht⟩ := Finset.mem_sigma.mp hit
  obtain ⟨hj,hs⟩ := Finset.mem_sigma.mp hjs
  simp only [Finset.mem_range] at ht hs
  have ht' := lt_of_lt_of_le ht ((Finset.le_sup hi).trans hm)
  have hs' := lt_of_lt_of_le hs ((Finset.le_sup hj).trans hm)
  change atom m i t _ = atom m j s _ at heq
  dsimp [atom] at heq
  have hij : i = j := by
    by_contra h
    rcases lt_or_gt_of_ne h with h|h
    · have w := Nat.mul_le_mul_left m (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at w
      split at heq <;> split at heq <;> omega
    · have w := Nat.mul_le_mul_left m (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at w
      split at heq <;> split at heq <;> omega
  subst j
  have : t = s := by omega
  subst s
  rfl

private theorem atom_lim (y : ℝ) (hy : 0 < y) (j t : ℕ) (c : ℤ) :
    Tendsto (fun m => sample y m ^ atom m j t c) atTop
      (𝓝 ((if c < 0 then -1 else 1 : ℝ) * y^j)) := by
  have h0 : Tendsto (fun m : ℕ => Real.log y / (2 * (m : ℝ))) atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have hsign : Tendsto (fun m : ℕ => sample y m) atTop (𝓝 (-1)) := by
    simpa [sample] using (Real.continuous_exp.continuousAt.tendsto.comp h0).neg
  have hmain (m : ℕ) (hm : 0 < m) :
      sample y m ^ (2 * (m * j)) = y^j := by
    have hb : sample y m ^ (2*m) = y := by
      calc
        _ = Real.exp ((m : ℝ) * ((2 : ℝ) * (Real.log y / (2*(m:ℝ))))) := by
          rw [pow_mul, sample, neg_sq, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
          norm_num
        _ = Real.exp (Real.log y) := by
          congr 1
          field_simp
        _ = y := Real.exp_log hy
    rw [← Nat.mul_assoc, pow_mul, hb]
  apply Tendsto.congr' (f₁ := fun m : ℕ => (y^j) * sample y m ^ (2*(t+1)+(if c<0 then 1 else 0)))
  · filter_upwards [eventually_gt_atTop 0] with m hm
    rw [← hmain m hm, ← pow_add]
    congr 1
    dsimp [atom]
    omega
  · have hparity : (-1 : ℝ) ^ (2*(t+1)+(if c<0 then 1 else 0)) =
        (if c<0 then -1 else 1) := by
      rw [pow_add, pow_mul]
      split_ifs <;> norm_num
    simpa only [hparity, mul_comm (y^j) (if c<0 then -1 else 1 : ℝ)] using
      (tendsto_const_nhds (x:=y^j)).mul (hsign.pow (2*(t+1)+(if c<0 then 1 else 0)))

theorem encode_lim (P : ℤ[X]) (y : ℤ) (hy : 0 < y) :
    Tendsto (fun m => ∑ k ∈ exponents P m, sample (y : ℝ) m ^ k) atTop
      (𝓝 ((P.eval y : ℤ) : ℝ)) := by
  have hsum := tendsto_finsetSum (terms P) (fun u _ => atom_lim (y : ℝ) (by exact_mod_cast hy) u.1 u.2 (P.coeff u.1))
  have hval : (∑ u ∈ terms P,
        (if P.coeff u.1 < 0 then -1 else 1 : ℝ) * (y : ℝ)^u.1) = (P.eval y : ℤ) := by
    rw [terms, Finset.sum_sigma, Polynomial.eval_eq_sum, Polynomial.sum_def, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro j hj
    change (∑ _t ∈ Finset.range (P.coeff j).natAbs, (if P.coeff j < 0 then -1 else 1 : ℝ) * (y : ℝ)^j) = _
    rw [Finset.sum_const]
    simp only [ Finset.card_range, nsmul_eq_mul, Int.cast_mul, Int.cast_pow]
    have hc : (((P.coeff j).natAbs : ℕ) : ℝ) = |(P.coeff j : ℝ)| := by
      simp
    rw [hc]
    split_ifs with h
    · rw [abs_of_neg (by exact_mod_cast h)]
      ring
    · rw [abs_of_nonneg (by exact_mod_cast le_of_not_gt h)]
      ring
  rw [hval] at hsum
  apply hsum.congr'
  filter_upwards [eventually_ge_atTop (P.support.sup (fun j => (P.coeff j).natAbs))] with m hm
  rw [exponents, Finset.sum_image (atom_inj P m hm)]



private theorem integer_interpolation (N : ℕ) (r : Fin N → ℕ) :
    ∃ P : ℤ[X], ∃ D : ℤ, 0 < D ∧
      ∀ i : Fin N, P.eval ((i.val : ℤ) + 2) = D * r i := by
  classical
  let nodes (i : Fin N) : ℤ := i.val + 2
  let basis (i : Fin N) : ℤ[X] :=
    ∏ j ∈ Finset.univ.erase i, (X - C (nodes j)) ^ 2
  let diag (i : Fin N) : ℤ := (basis i).eval (nodes i)
  have hdiag (i : Fin N) : 0 < diag i := by
    simp only [diag, basis, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
    apply Finset.prod_pos
    intro j hj
    apply sq_pos_of_ne_zero
    have hij : j ≠ i := (Finset.mem_erase.mp hj).1
    dsimp [nodes]
    omega
  have hzero (i j : Fin N) (hij : i ≠ j) : (basis i).eval (nodes j) = 0 := by
    simp only [basis, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩)
    simp
  let scale (i : Fin N) := ∏ j ∈ Finset.univ.erase i, diag j
  refine ⟨∑ i, C ((r i : ℤ) * scale i) * basis i, ∏ i, diag i,
    Finset.prod_pos (fun i _ => hdiag i), ?_⟩
  intro i
  change (∑ j, C ((r j : ℤ) * scale j) * basis j).eval (nodes i) = _
  simp only [eval_finsetSum, eval_mul, eval_C]
  rw [Finset.sum_eq_single i]
  · change (r i : ℤ) * scale i * diag i = (∏ i, diag i) * r i
    have hprod : scale i * diag i = ∏ j, diag j := by
      rw [mul_comm]
      exact Finset.mul_prod_erase _ _ (Finset.mem_univ i)
    rw [← hprod]
    ring
  · intro j _ hji
    rw [hzero j i hji, mul_zero]
  · simp

private theorem transfer (N : ℕ)
    (sample : ℝ → ℕ → ℝ) (exponents : ℤ[X] → ℕ → Finset ℕ)
    (hpos : ∀ P m k, k ∈ exponents P m → 1 ≤ k)
    (hlim : ∀ (P : ℤ[X]) (y : ℤ), 0 < y →
      Tendsto (fun m => ∑ k ∈ exponents P m, sample (y : ℝ) m ^ k) atTop (𝓝 ((P.eval y : ℤ) : ℝ))) :
    ∃ s : Fin N → ℝ, Function.Injective s ∧
      ∀ σ : Equiv.Perm (Fin N), ∃ K : Finset ℕ, (∀ k ∈ K, 1 ≤ k) ∧
        ∀ i j : Fin N, evalP K (s i) < evalP K (s j) ↔ σ i < σ j := by
  classical
  let s (m : ℕ) (i : Fin N) := sample (((i.val : ℤ) + 2 : ℤ) : ℝ) m
  have evσ (σ : Equiv.Perm (Fin N)) :
      ∀ᶠ m in atTop, ∃ K : Finset ℕ, (∀ k ∈ K, 1 ≤ k) ∧
        ∀ i j : Fin N, evalP K (s m i) < evalP K (s m j) ↔ σ i < σ j := by
    obtain ⟨P, D, hD, hP⟩ := integer_interpolation N (fun i => (σ i).val)
    let v (m : ℕ) (i : Fin N) := evalP (exponents P m) (s m i)
    have hv (i : Fin N) :
        Tendsto (fun m => v m i) atTop (𝓝 (((D * (σ i).val : ℤ) : ℝ))) := by
      simpa only [v, evalP, s, hP] using hlim P (i.val + 2) (by omega)
    have hpair (i j : Fin N) : ∀ᶠ m in atTop, σ i < σ j → v m i < v m j := by
      by_cases hij : σ i < σ j
      · have hlt : (((D * (σ i).val : ℤ) : ℝ)) < (((D * (σ j).val : ℤ) : ℝ)) := by
          exact_mod_cast mul_lt_mul_of_pos_left (Int.ofNat_lt.mpr hij) hD
        exact ((hv i).eventually_lt (hv j) hlt).mono fun _ hm _ => hm
      · exact Eventually.of_forall fun _ h => False.elim (hij h)
    have hall : ∀ᶠ m in atTop, ∀ i j, σ i < σ j → v m i < v m j :=
      eventually_all.mpr fun i => eventually_all.mpr (hpair i)
    filter_upwards [hall] with m hm
    refine ⟨exponents P m, hpos P m, fun i j => ⟨?_, hm i j⟩⟩
    intro hij
    rcases lt_trichotomy (σ i) (σ j) with h | h | h
    · exact h
    · have heq : i = j := σ.injective h
      subst j
      exact False.elim ((lt_irrefl _) hij)
    · exact False.elim ((not_lt_of_gt (hm j i h)) hij)
  obtain ⟨m, hm⟩ := (eventually_all.mpr evσ).exists
  refine ⟨s m, ?_, hm⟩
  obtain ⟨K, _, hK⟩ := hm (Equiv.refl _)
  intro i j hij
  apply le_antisymm
  · apply le_of_not_gt
    intro hlt
    have := (hK j i).2 hlt
    simp [hij] at this
  · apply le_of_not_gt
    intro hlt
    have := (hK i j).2 hlt
    simp [hij] at this

end OMA.MO490705

theorem OMA.solution : type_of% @OMA.S_mo_490705.main :=
  fun N => OMA.MO490705.transfer N OMA.MO490705.sample OMA.MO490705.exponents
    OMA.MO490705.exp_pos OMA.MO490705.encode_lim
