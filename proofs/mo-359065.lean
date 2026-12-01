import OMAStatements.S_mo_359065
import Mathlib

/-!
# Parity obstruction to the proposed conditional expectation estimate

For odd n with q=1/2, no perturbation, and a conditioning total of n, clear
the binomial and Poisson denominators. The resulting mass at zero is odd
and all other masses are even. The conditional mean therefore has odd
denominator and cannot equal n/2 as the asserted estimate would require.

Dieter Kadelka identified the zero-error special case and provided numerical
evidence in his comment on the original question.
-/

open OMA.S_mo_359065
open Filter Topology

namespace FelixConditional

private def W (n k : ℕ) := n.choose k * n^(n-k) * n.descFactorial k * 2^k

private theorem weight_scaled {n k : ℕ} (hk : k ≤ n) :
    weight n n k (1/2) 0 * ((2:ℝ)^n * 2^n * n.factorial) = W n k := by
  have hf : ((n-k).factorial : ℝ) * (n.descFactorial k : ℝ) = n.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial hk
  have ht : (2:ℝ)^(n-k) * 2^k = 2^n := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  unfold weight W
  rw [show (1:ℝ)-1/2=1/2 by norm_num]
  simp only [add_zero,
    mul_pow, one_div, inv_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← hf, ← ht]
  have hp : (2:ℝ)^k ≠ 0 := by positivity
  have hp' : (2:ℝ)^(n-k) ≠ 0 := by positivity
  have hg : ((n-k).factorial : ℝ) ≠ 0 := by positivity
  field_simp

private theorem mass_odd {n : ℕ} (hn : Odd n) :
    Odd (∑ k ∈ Finset.range (n+1), W n k) := by
  rw [Finset.sum_range_succ']
  apply Even.add_odd
  · apply Finset.even_sum
    intro k _
    exact ⟨n.choose (k+1) * n^(n-(k+1)) * n.descFactorial (k+1) * 2^k, by
      simp [W, pow_succ]; ring⟩
  · simpa [W] using hn.pow (n := n)

private theorem mean_ne {n : ℕ} (hn : Odd n) : conditionalMean n n (1/2) 0 ≠ n/2 := by
  let S := ∑ k ∈ Finset.range (n+1), W n k
  let T := ∑ k ∈ Finset.range (n+1), k * W n k
  let a := (2:ℝ)^n * 2^n * n.factorial
  have ha : a ≠ 0 := by dsimp [a]; positivity
  have hs : (∑ k ∈ Finset.range (n+1), weight n n k (1/2) 0) * a = S := by
    rw [Finset.sum_mul, Nat.cast_sum]
    exact Finset.sum_congr rfl (fun k hk => weight_scaled (by
      have := Finset.mem_range.mp hk; omega))
  have ht : (∑ k ∈ Finset.range (n+1), (k:ℝ)*weight n n k (1/2) 0) * a = T := by
    rw [Finset.sum_mul, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Nat.cast_mul, mul_assoc, weight_scaled (by have := Finset.mem_range.mp hk; omega)]
  have oddS : Odd S := mass_odd hn
  have sn : (S:ℝ) ≠ 0 := by exact_mod_cast (show S ≠ 0 by obtain ⟨s,hs⟩ := oddS; omega)
  have ms : conditionalMean n n (1/2) 0 = (T:ℝ)/S := by
    unfold conditionalMean
    rw [min_self, ← ht, ← hs, mul_div_mul_right _ _ ha]
  intro bad
  rw [ms] at bad
  have rr : 2 * (T:ℝ) = n * S := by
    field_simp at bad
    linarith
  have nn : 2*T = n*S := by exact_mod_cast rr
  exact (Nat.not_even_iff_odd.mpr (hn.mul oddS)) (nn ▸ (show Even (2*T) from ⟨T, by omega⟩))

end FelixConditional

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359065.main) := by
  intro hyp
  have lim : Tendsto (fun n : ℕ => (n:ℝ)/n) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (div_self (by positivity : (n:ℝ) ≠ 0)).symm
  obtain ⟨C, _, hc⟩ := hyp (1/2) (fun _ => 0) id (by constructor <;> norm_num)
    (fun _ => by norm_num) tendsto_const_nhds lim
  obtain ⟨N, hN⟩ := eventually_atTop.mp hc
  let n := 2*N+1
  have hn : Odd n := ⟨N,rfl⟩
  have pos : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by dsimp [n]; omega)
  have hb := hN n (by dsimp [n]; omega)
  simp at hb
  apply FelixConditional.mean_ne hn
  have hh := (div_eq_iff pos).mp (show conditionalMean n n (1/2) 0 / (n:ℝ) = 1/2 by
    rw [one_div]
    linarith)
  linarith
