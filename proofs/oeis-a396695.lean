import OMAStatements.S_oeis_a396695
import Mathlib

/-!
A Lean proof of Alessandro Munari's convergence theorem for the prime LCM matrix,
arXiv:2607.01265, Theorems 3.1 and 5.8. The project board's Air-crypto identified
the published result. We use the secular weights to estimate the top eigenvalue
directly by finite quadratic forms. The rounding error is bounded using harmonic
sums; no prime number theorem is necessary for this proof.
-/

open Matrix Finset Set
open scoped Pointwise
namespace PrimeLcmSpectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : Matrix ι ι ℝ}

theorem shift_psd_iff (hA : A.IsHermitian) (c : ℝ) :
    ((algebraMap ℝ (Matrix ι ι ℝ)) c - A).PosSemidef ↔
    ∀ t ∈ spectrum ℝ A, t ≤ c := by
  rw [Matrix.posSemidef_iff_isHermitian_and_spectrum_nonneg]
  have h : ((algebraMap ℝ (Matrix ι ι ℝ)) c - A).IsHermitian := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Matrix.isHermitian_one.smul (show IsSelfAdjoint c by rfl)).sub hA
  rw [and_iff_right h, ← spectrum.singleton_sub_eq, Set.singleton_sub]
  simp [Set.subset_def]

theorem rayleigh_bound (hA : A.IsHermitian) (v : ι → ℝ) :
    v ⬝ᵥ (A *ᵥ v) ≤ sSup (spectrum ℝ A) * (v ⬝ᵥ v) := by
  have hb : BddAbove (spectrum ℝ A) := by
    rw [hA.spectrum_real_eq_range_eigenvalues]
    exact (Set.finite_range _).bddAbove
  have hp := ((shift_psd_iff hA _).2 (fun t ht => le_csSup hb ht)).dotProduct_mulVec_nonneg v
  simpa [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_smul, sub_nonneg] using hp

theorem weighted_upper [Nonempty ι] (hA : A.IsHermitian) (ha : ∀ i j, 0 ≤ A i j)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (c : ℝ) (hc : ∀ i, (A *ᵥ w) i ≤ c*w i) :
    sSup (spectrum ℝ A) ≤ c := by
  have hq (v : ι → ℝ) : v ⬝ᵥ (A *ᵥ v) ≤ c * (v ⬝ᵥ v) := by
    have hterm (i j : ι) :
        2 * (v i * (A i j * v j)) ≤
        A i j * (w j * (v i ^ 2 / w i) + w i * (v j ^ 2 / w j)) := by
      have h := sq_nonneg (w j * v i - w i * v j)
      have h' : 2 * (v i * v j) ≤ w j * (v i ^ 2 / w i) + w i * (v j ^ 2 / w j) := by
        field_simp [hw i, hw j]
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h' (ha i j)]
    have hs (i j : ι) : A i j = A j i := by simpa using hA.apply j i
    have hsum : ∑ i, ∑ j, A i j * w j * (v i ^ 2 / w i) ≤ c * (v ⬝ᵥ v) := by
      rw [dotProduct, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.sum_mul]
      calc
        _ ≤ (c * w i) * (v i ^ 2 / w i) :=
          mul_le_mul_of_nonneg_right (hc i) (div_nonneg (sq_nonneg (v i)) (hw i).le)
        _ = _ := by field_simp [(hw i).ne']
    have ht := Finset.sum_le_sum (s := (Finset.univ : Finset ι))
      (fun i _ => Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (fun j _ => hterm i j))
    simp only [mul_add, ← mul_assoc (A _ _), Finset.sum_add_distrib] at ht
    have heq : (∑ i, ∑ j, A i j * w i * (v j ^ 2 / w j)) =
        ∑ i, ∑ j, A i j * w j * (v i ^ 2 / w i) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by rw [hs j i]))
    rw [heq] at ht
    simp_rw [← Finset.mul_sum] at ht
    change 2 * (v ⬝ᵥ (A *ᵥ v)) ≤ _ at ht
    linarith
  have hscalar : ((algebraMap ℝ (Matrix ι ι ℝ)) c - A).IsHermitian := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Matrix.isHermitian_one.smul (show IsSelfAdjoint c by rfl)).sub hA
  have hpsd := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hscalar (fun v => by
    simpa [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_smul, sub_nonneg] using hq v)
  apply csSup_le _ ((shift_psd_iff hA c).1 hpsd)
  rw [hA.spectrum_real_eq_range_eigenvalues]
  exact Set.range_nonempty _
end PrimeLcmSpectral

open OMA.S_oeis_a396695 Matrix Finset Filter Topology
namespace PrimeLcmModel

noncomputable def u (i : ℕ) : ℝ := 1 / (p i : ℝ)
noncomputable def d (i : ℕ) : ℝ := ((p i : ℝ)-1)/(p i : ℝ)^2
noncomputable def w (x : ℝ) (i : ℕ) : ℝ := u i / (x - d i)
noncomputable def kern (i j : ℕ) : ℝ := (if i = j then d i else 0) + u i * u j

theorem pp (i : ℕ) : Nat.Prime (p i) := Nat.prime_nth_prime i
theorem pp_pos (i : ℕ) : 0 < (p i : ℝ) := by exact_mod_cast (pp i).pos
theorem u_pos (i : ℕ) : 0 < u i := one_div_pos.mpr (pp_pos _)
theorem d_le (i : ℕ) : d i ≤ 1/4 := by
  rw [d, div_le_iff₀ (sq_pos_of_pos (pp_pos i))]
  nlinarith [sq_nonneg ((p i : ℝ) - 2)]
theorem w_pos {x : ℝ} (hx : 1/4 < x) (i : ℕ) : 0 < w x i :=
  div_pos (u_pos _) (sub_pos.mpr ((d_le i).trans_lt hx))
theorem mass_eq {x : ℝ} (hx : 1/4 < x) (i : ℕ) :
    u i * w x i = 1 / (x * (p i : ℝ)^2 - (p i : ℝ) + 1) := by
  have hd : x - d i ≠ 0 := ((d_le i).trans_lt hx).ne' |> sub_ne_zero.mpr
  have hp := (pp_pos i).ne'
  have hq : 0 < x * (p i : ℝ)^2 - (p i : ℝ) + 1 := by
    have ht := mul_lt_mul_of_pos_right ((d_le i).trans_lt hx) (sq_pos_of_pos (pp_pos i))
    unfold d at ht
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hp)] at ht
    linarith
  unfold w u
  unfold d at *
  field_simp
  ring
theorem dw (x : ℝ) (hx : 1/4 < x) (i : ℕ) :
    d i * w x i + u i = x * w x i := by
  have hw : (x - d i) * w x i = u i := by
    unfold w
    field_simp [sub_ne_zero.mpr ((d_le i).trans_lt hx).ne']
  linarith

theorem kernel_eq (i j : ℕ) : kern i j = 1 / (Nat.lcm (p i) (p j) : ℝ) := by
  by_cases h : i = j
  · subst j
    simp [kern, u, d, field]
  · have hij : p i ≠ p j := fun eq => h ((Nat.nth_injective Nat.infinite_setOfPred_prime) eq)
    have hpq : (p i).Coprime (p j) := (Nat.coprime_primes (pp i) (pp j)).mpr hij
    simp [kern, h, u, hpq.lcm_eq_mul, mul_comm]
theorem floor_upper (N : ℕ) (i j : Fin (Nat.primeCounting N)) :
    W N i j ≤ N * kern i j := by
  rw [kernel_eq]
  let l := Nat.lcm (p i) (p j)
  have hl : 0 < l := Nat.lcm_pos (pp i).pos (pp j).pos
  change (↑(N/l) : ℝ) ≤ N * (1 / (l:ℝ))
  rw [mul_one_div, le_div_iff₀ (by exact_mod_cast hl)]
  exact_mod_cast (Nat.div_mul_le_self N l)
theorem floor_lower (N : ℕ) (i j : Fin (Nat.primeCounting N)) :
    N * kern i j - 1 ≤ W N i j := by
  rw [kernel_eq]
  let l := Nat.lcm (p i) (p j)
  have hl : 0 < l := Nat.lcm_pos (pp i).pos (pp j).pos
  change (N:ℝ) * (1 / (l:ℝ)) - 1 ≤ ↑(N/l)
  rw [mul_one_div, sub_le_iff_le_add, div_le_iff₀ (by exact_mod_cast hl)]
  exact_mod_cast (show N ≤ (N / l + 1) * l by
    have hh := Nat.lt_div_mul_add (a := N) hl
    simpa [Nat.add_mul] using hh.le)
end PrimeLcmModel

open Finset Filter Topology OMA.S_oeis_a396695

namespace PrimeLcmModel

private theorem primeCounting_le_arg (n : ℕ) : Nat.primeCounting n ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    change Nat.count Nat.Prime (n + 1 + 1) ≤ n + 1
    change Nat.count Nat.Prime (n + 1) ≤ n at ih
    rw [Nat.count_succ]
    split <;> omega

private theorem sum_w_harmonic (x : ℝ) (hx : 1/4 < x) (N : ℕ) :
    (∑ i : Fin (Nat.primeCounting N), w x i) ≤ (harmonic N : ℝ) / (x - 1/4) := by
  have hpos : 0 < x - 1/4 := sub_pos.mpr hx
  have hu (i : ℕ) : u i ≤ ((i + 1 : ℕ) : ℝ)⁻¹ := by
    rw [u, one_div]
    apply inv_anti₀ (by positivity)
    exact_mod_cast (show i + 1 ≤ p i from (Nat.le_succ _).trans (Nat.add_two_le_nth_prime i))
  rw [Fin.sum_univ_eq_sum_range (fun i => w x i)]
  calc
    ∑ i ∈ range (Nat.primeCounting N), w x i
      ≤ ∑ i ∈ range (Nat.primeCounting N), ((i + 1 : ℕ) : ℝ)⁻¹ / (x - 1/4) := by
        apply sum_le_sum
        intro i _
        exact div_le_div₀ (by positivity) (hu i) hpos (sub_le_sub_left (d_le i) x)
    _ ≤ ∑ i ∈ range N, ((i + 1 : ℕ) : ℝ)⁻¹ / (x - 1/4) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (primeCounting_le_arg N))
        (fun i _ _ => by positivity)
    _ = (harmonic N : ℝ) / (x - 1/4) := by
      simp [harmonic, sum_div]

theorem tendsto_rounding_error {x : ℝ} (hx : 1/4 < x) :
    Tendsto (fun N : ℕ => (∑ i : Fin (Nat.primeCounting N), w x i)^2 / (N : ℝ))
      atTop (𝓝 0) := by
  have hpos : 0 < x - 1/4 := sub_pos.mpr hx
  have hlim : Tendsto (fun N : ℕ => Real.log (N : ℝ)^2 / (N : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
  have hbound := hlim.const_mul ((2 / (x - 1/4))^2)
  rw [mul_zero] at hbound
  apply squeeze_zero' _ _ hbound
  · exact Eventually.of_forall fun N => div_nonneg (sq_nonneg _) (Nat.cast_nonneg N)
  · have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1 : ℝ))
    filter_upwards [hlog] with N hN
    change 1 ≤ Real.log (N : ℝ) at hN
    have hs : 0 ≤ ∑ i : Fin (Nat.primeCounting N), w x i :=
      sum_nonneg (fun i _ => (w_pos hx i).le)
    have h := sum_w_harmonic x hx N
    have h' : (∑ i : Fin (Nat.primeCounting N), w x i) ≤
        (2 / (x-1/4)) * Real.log N := by
      calc
        _ ≤ (harmonic N : ℝ) / (x - 1/4) := h
        _ ≤ (2 * Real.log N) / (x - 1/4) :=
          div_le_div_of_nonneg_right (by linarith [harmonic_le_one_add_log N]) hpos.le
        _ = _ := by ring
    have hsquare := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hs h' 2) (Nat.cast_nonneg (α := ℝ) N)
    change _ ≤ (2 / (x - 1/4))^2 * (Real.log (N : ℝ)^2 / (N : ℝ))
    calc
      _ ≤ _ := hsquare
      _ = _ := by ring

end PrimeLcmModel

open OMA.S_oeis_a396695 Matrix Finset Filter Topology
namespace PrimeLcmModel

private theorem herm_W (N : ℕ) : (W N).IsHermitian := by
  ext i j
  simp [W, Matrix.conjTranspose_apply, Nat.lcm_comm]

private theorem row (k : ℕ) (x : ℝ) (i : Fin k) :
    (∑ j : Fin k, kern i j * w x j) =
      d i * w x i + u i * ∑ j : Fin k, u j * w x j := by
  simp only [kern, add_mul, Finset.sum_add_distrib]
  congr 1
  · simp only [ite_mul, zero_mul, Fin.val_inj]
    simp
  · simp [Finset.mul_sum, mul_assoc]

private theorem mass_bounds {x : ℝ} (hx : 1/4 < x)
    (hs : HasSum (fun i : ℕ => 1 / (x*(p i : ℝ)^2 - (p i:ℝ) + 1)) 1) (k : ℕ) :
    (∑ i : Fin k, u i * w x i) ≤ 1 := by
  have hs' : HasSum (fun i => u i * w x i) 1 := by
    simpa only [mass_eq hx] using hs
  rw [Fin.sum_univ_eq_sum_range (fun i => u i * w x i)]
  rw [← hs'.tsum_eq]
  exact hs'.summable.sum_le_tsum _ (fun i _ => (mul_pos (u_pos i) (w_pos hx i)).le)

theorem upper_ineq {x : ℝ} (hx : 1/4 < x)
    (hs : HasSum (fun i : ℕ => 1 / (x*(p i : ℝ)^2 - (p i:ℝ) + 1)) 1)
    (N : ℕ) (hN : 2 ≤ N) : lamMax N ≤ (N : ℝ)*x := by
  have : Nonempty (Fin (Nat.primeCounting N)) := Fin.pos_iff_nonempty.mp (by
    have hh := Nat.monotone_primeCounting hN
    have : Nat.primeCounting 2 = 1 := by decide
    omega)
  apply PrimeLcmSpectral.weighted_upper (herm_W N) (fun i j => by simp [W]) (fun i => w x i)
    (fun i => w_pos hx i)
  intro i
  calc
    _ ≤ ∑ j : Fin (Nat.primeCounting N), ((N:ℝ) * kern i j) * w x j :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (floor_upper N i j) (w_pos hx j).le)
    _ = (N:ℝ) * (d i*w x i + u i * ∑ j : Fin (Nat.primeCounting N), u j*w x j) := by
      rw [← row]; simp [Finset.mul_sum, mul_assoc]
    _ ≤ (N:ℝ) * (d i*w x i + u i) := by
      gcongr
      simpa using mul_le_mul_of_nonneg_left (mass_bounds hx hs (Nat.primeCounting N)) (u_pos i).le
    _ = _ := by rw [dw x hx]; ring

theorem lower_ineq {x : ℝ} (hx : 1/4 < x) (N : ℕ) (_hN : 2 ≤ N) :
    ((N:ℝ)*x - lamMax N) * (∑ i : Fin (Nat.primeCounting N), (w x i)^2) ≤
      N * (1 - (∑ i : Fin (Nat.primeCounting N), u i * w x i)) *
        (∑ i : Fin (Nat.primeCounting N), u i * w x i) + (∑ i : Fin (Nat.primeCounting N), w x i)^2 := by
  let m := ∑ i : Fin (Nat.primeCounting N), u i * w x i
  let s := ∑ i : Fin (Nat.primeCounting N), w x i
  let Q := ∑ i : Fin (Nat.primeCounting N), (w x i)^2
  let v : Fin (Nat.primeCounting N) → ℝ := fun i => w x i
  have hr (i : Fin (Nat.primeCounting N)) :
      (N:ℝ) * x * v i - (N:ℝ)*(1-m)*u i - s ≤ (W N *ᵥ v) i := by
    calc
      _ = (N:ℝ) * (d i * w x i + u i * m) - s := by
        change _ * _ * w x i - _ - _ = _
        nlinarith only [congrArg ((N:ℝ) * ·) (dw x hx i)]
      _ = ∑ j : Fin (Nat.primeCounting N), ((N:ℝ)*kern i j - 1) * w x j := by
        unfold m s
        rw [← row]
        simp [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
      _ ≤ _ := Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (floor_lower N i j) (w_pos hx j).le)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (Nat.primeCounting N))))
    (fun i _ => mul_le_mul_of_nonneg_right (hr i) (w_pos hx i).le)
  have hrewrite : (∑ i : Fin (Nat.primeCounting N),
      ((N:ℝ)*x*v i - (N:ℝ)*(1-m)*u i - s)*w x i) =
      (N:ℝ)*x*Q - (N:ℝ)*(1-m)*m - s^2 := by
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc]
    unfold Q
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    simp [m, s, v, sq]
    simp only [← Finset.mul_sum]
  rw [hrewrite] at hsum
  have hquad := PrimeLcmSpectral.rayleigh_bound (herm_W N) v
  have hQ : v ⬝ᵥ v = Q := by simp [dotProduct, Q, v, sq]
  rw [hQ] at hquad
  have hswap : (∑ i, (W N *ᵥ v) i * w x i) = v ⬝ᵥ (W N *ᵥ v) := by
    simp [dotProduct, v, mul_comm]
  rw [hswap] at hsum
  change ((N:ℝ)*x - lamMax N)*Q ≤ N*(1-m)*m + s^2
  change v ⬝ᵥ (W N *ᵥ v) ≤ lamMax N * Q at hquad
  linarith
end PrimeLcmModel

open Finset Filter Topology OMA.S_oeis_a396695

namespace PrimeLcmModel

set_option maxHeartbeats 800000 in
theorem finish_limit (x : ℝ) (hx : 1/4 < x)
    (hsum : HasSum (fun i : ℕ => 1 / (x * (p i : ℝ)^2 - (p i : ℝ) + 1)) 1)
    (upper : ∀ N : ℕ, 2 ≤ N → lamMax N ≤ (N : ℝ) * x)
    (lower : ∀ N : ℕ, 2 ≤ N →
      ((N : ℝ) * x - lamMax N) * (∑ i : Fin (Nat.primeCounting N), (w x i)^2) ≤
        (N : ℝ) * (1 - ∑ i : Fin (Nat.primeCounting N), u i * w x i) *
          (∑ i : Fin (Nat.primeCounting N), u i * w x i) +
          (∑ i : Fin (Nat.primeCounting N), w x i)^2) :
    Tendsto (fun N : ℕ => lamMax N / (N : ℝ)) atTop (𝓝 x) := by
  let mass (N : ℕ) := ∑ i : Fin (Nat.primeCounting N), u i * w x i
  let err (N : ℕ) := (∑ i : Fin (Nat.primeCounting N), w x i)^2 / (N : ℝ)
  have hm : Tendsto mass atTop (𝓝 1) := by
    have h := hsum.tendsto_sum_nat.comp Nat.tendsto_primeCounting
    have heq (N : ℕ) : mass N = ∑ i ∈ range (Nat.primeCounting N),
        1 / (x * (p i : ℝ)^2 - (p i : ℝ) + 1) := by
      unfold mass
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => u i * w x i)]
      simp_rw [mass_eq hx]
    exact h.congr fun N => (heq N).symm
  have herr : Tendsto err atTop (𝓝 0) := tendsto_rounding_error hx
  have hden : 0 < (w x 0)^2 := sq_pos_of_pos (w_pos hx 0)
  have hmaj : Tendsto (fun N => ((1 - mass N) * mass N + err N) / (w x 0)^2)
      atTop (𝓝 0) := by
    simpa using ((((tendsto_const_nhds (x := (1 : ℝ))).sub hm).mul hm).add herr).div_const ((w x 0)^2)
  have hgap : Tendsto (fun N : ℕ => x - lamMax N / (N : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hmaj
    · filter_upwards [eventually_ge_atTop 2] with N hN
      have hn : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      exact sub_nonneg.mpr ((div_le_iff₀ hn).mpr (by simpa [mul_comm] using upper N hN))
    · filter_upwards [eventually_ge_atTop 2] with N hN
      have hn : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hpi : 0 < Nat.primeCounting N := Nat.pos_of_ne_zero
        (fun eq => by have := Nat.primeCounting_eq_zero_iff.mp eq; omega)
      let j : Fin (Nat.primeCounting N) := ⟨0, hpi⟩
      have hq : (w x 0)^2 ≤ ∑ i : Fin (Nat.primeCounting N), (w x i)^2 :=
        calc
          _ = (w x j)^2 := rfl
          _ ≤ _ := single_le_sum (f := fun i : Fin (Nat.primeCounting N) => (w x i)^2)
            (fun i _ => sq_nonneg _) (mem_univ j)
      have hscaled := (mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr (upper N hN))).trans (lower N hN)
      apply (le_div_iff₀ hden).mpr
      apply (mul_le_mul_iff_right₀ hn).mp
      dsimp only [mass, err]
      calc
        _ = ((N : ℝ) * x - lamMax N) * (w x 0)^2 := by field_simp
        _ ≤ _ := hscaled
        _ = _ := by field_simp
  simpa using (tendsto_const_nhds (x := x)).sub hgap

end PrimeLcmModel

theorem OMA.solution : type_of% @OMA.S_oeis_a396695.main := by
  intro x hx hs
  exact PrimeLcmModel.finish_limit x hx hs (PrimeLcmModel.upper_ineq hx hs) (PrimeLcmModel.lower_ineq hx)
