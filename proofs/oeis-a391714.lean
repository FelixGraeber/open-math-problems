import OMAStatements.S_oeis_a391714
import Mathlib

/-!
# The Lévy constant for the numerators of the concatenated Euclidean fractions

The earlier reduction by @perturbedmuffin (PR #126313) isolates the classical mean Euclidean
length and formally reduces the numerator assertion to its lower and upper bounds. Here the
length is proved by finite Euclidean-state counting, lattice triangle estimates and Möbius
inversion. The denominator calculation is shared with our companion A391715 proof. Comparing
the actual numerator and denominator recurrences at every digit gives the stated limit.
The classical mean length is due to Heilbronn and Dixon. Adler, Keane and Smorodinsky
proved continued-fraction normality for this ordering of the rational blocks.
-/

namespace LevyDenSource

/-- Continued fraction terms (after the leading 0) of the rational a/b with a < b, by Euclid. -/
def cfList (a b : ℕ) : List ℕ :=
  if _h : a = 0 then [] else (b / a) :: cfList (b % a) a
termination_by a
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero _h)

/-- Concatenation of the rows for denominators n = 2, ..., N+1. -/
def L (N : ℕ) : List ℕ :=
  (List.range' 2 N).flatMap (fun n => (List.range' 1 (n - 1)).flatMap (fun k => cfList k n))

/-- A072193 with offset 1. -/
def c (i : ℕ) : ℕ := (L (i + 2)).getD (i - 1) 0

/-- Continuant denominators of [0; c 1, ..., c m]. -/
def q : ℕ → ℕ
  | 0 => 1
  | 1 => c 1
  | (m + 2) => c (m + 2) * q (m + 1) + q m

/-- A391715 with offset 1. -/
def a (n : ℕ) : ℕ := q n

end LevyDenSource

section

namespace LevyMean
open Finset
noncomputable def inner (a : ℕ) : ℝ :=
  ∑ b ∈ Ioo 0 a, (1 : ℝ) / ((a : ℝ) + b)
noncomputable def mass (N : ℕ) : ℝ :=
  ∑ i ∈ range N, inner (i+1) * (((i : ℝ)+1)⁻¹)
end LevyMean

end

section

open Filter Topology Finset Real
open scoped ArithmeticFunction.Moebius

namespace LevyMean

/-- In the triangular mean, the coprimality sieve contributes the reciprocal Basel sum. -/
theorem moebius_basel :
    HasSum (fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)^2)
      (6 / Real.pi^2) := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  have h := (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs).LSeriesHasSum
  have hi := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs, riemannZeta_two] at hi
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hh : LSeries (fun d : ℕ => (ArithmeticFunction.moebius d : ℂ)) 2 =
      6 / (Real.pi : ℂ)^2 := by
    apply (eq_div_iff (pow_ne_zero 2 hpi)).mpr
    linear_combination 6 * hi
  rw [hh] at h
  apply Complex.hasSum_ofReal.mp
  unfold LSeriesHasSum at h
  simp only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_pow, Complex.ofReal_intCast, Complex.ofReal_natCast]
  apply h.congr_fun
  intro d
  by_cases hd : d = 0 <;> simp [hd, LSeries.term_def, Complex.cpow_ofNat]

/-- The mass of a single harmonic window approaches log 2. -/
theorem harmonic_window : Tendsto (fun n : ℕ =>
    (harmonic (2*n) : ℝ) - harmonic n) atTop (𝓝 (Real.log 2)) := by
  have h2 : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id
  have h := (Real.tendsto_harmonic_sub_log.comp h2).sub Real.tendsto_harmonic_sub_log
  have he : (fun n : ℕ => (harmonic (2*n) : ℝ) - harmonic n) =ᶠ[atTop]
      (fun n : ℕ => ((harmonic (2*n) : ℝ) - Real.log (2*n) -
        (harmonic n - Real.log n)) + Real.log 2) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Real.log_mul (by norm_num) (by exact_mod_cast hn.ne')]
    ring
  apply Tendsto.congr' he.symm
  simpa [Function.comp_def] using h.add_const (Real.log 2)

open Asymptotics

noncomputable def weight (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹

theorem sum_weight (N : ℕ) : ∑ i ∈ range N, weight i = harmonic N := by
  simp [harmonic, weight]

theorem harmonic_grows : Tendsto (fun n : ℕ => (harmonic n : ℝ)) atTop atTop := by
  have h := Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  exact tendsto_atTop_mono log_add_one_le_harmonic h

theorem harmonic_log_ratio :
    Tendsto (fun n : ℕ => (harmonic n : ℝ) / Real.log n) atTop (𝓝 1) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := Real.tendsto_harmonic_sub_log.div_atTop hlog
  have he : (fun n : ℕ => (harmonic n : ℝ) / Real.log n) =ᶠ[atTop]
      (fun n : ℕ => ((harmonic n : ℝ) - Real.log n) / Real.log n + 1) := by
    filter_upwards [hlog.eventually_ne_atTop 0] with n hn
    change Real.log (n : ℝ) ≠ 0 at hn
    field_simp [hn]
    ring
  apply Tendsto.congr' he.symm
  simpa using h.add_const 1

theorem harmonic_average {f : ℕ → ℝ} {c : ℝ} (hf : Tendsto f atTop (𝓝 c)) :
    Tendsto (fun N : ℕ => (∑ i ∈ range N, f i * weight i) / Real.log N)
      atTop (𝓝 c) := by
  have hf0 := tendsto_sub_nhds_zero_iff.mpr hf
  have h0 : (fun i => (f i - c) * weight i) =o[atTop] weight := by
    apply isLittleO_of_tendsto (fun n hn => by simp [hn])
    simpa [weight, mul_div_cancel_right₀, show ∀ n : ℕ, (n : ℝ)+1 ≠ 0 from fun _ => by positivity] using hf0
  have h1 := (h0.sum_range (fun i => by dsimp [weight]; positivity)
    (by simpa only [sum_weight] using harmonic_grows)).tendsto_div_nhds_zero
  simp only [sum_weight] at h1
  have he : (fun N : ℕ => (∑ i ∈ range N, f i * weight i) / Real.log N) =ᶠ[atTop]
      (fun N : ℕ => ((∑ i ∈ range N, (f i - c) * weight i) / harmonic N + c) *
        ((harmonic N : ℝ) / Real.log N)) := by
    filter_upwards [harmonic_grows.eventually_ne_atTop 0] with N hn
    rw [show (∑ i ∈ range N, (f i - c) * weight i) =
      (∑ i ∈ range N, f i * weight i) - c * harmonic N by
        simp only [sub_mul, sum_sub_distrib, ← mul_sum, sum_weight]]
    field_simp
    ring
  apply Tendsto.congr' he.symm
  simpa using (h1.add_const c).mul harmonic_log_ratio

theorem inner_succ (k : ℕ) : inner (k+1) =
    (harmonic (2*(k+1)) : ℝ) - harmonic (k+1) - (((2*(k+1) : ℕ) : ℝ)⁻¹) := by
  have hcut : Ioo 0 (k+1) = Ico 1 (k+1) := by ext b; simp; omega
  have he : 2*(k+1) = (k+1+k)+1 := by omega
  rw [he, harmonic_succ]
  simp only [Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, add_sub_right_comm]
  unfold inner
  rw [hcut, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_right, harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
    sum_range_add (fun i : ℕ => ((i + 1 : ℕ) : ℝ)⁻¹) (k+1) k]
  simp only [Nat.cast_add, Nat.cast_one, one_div]
  convert_to (∑ i ∈ range k, (((k : ℝ) + 1 + (1 + i))⁻¹)) = _
  ring_nf

theorem mass_ratio : Tendsto (fun N : ℕ => mass N / Real.log N) atTop (𝓝 (Real.log 2)) := by
  have h1 := harmonic_window.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun k : ℕ => (((2*(k+1) : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
    apply Filter.Tendsto.inv_tendsto_atTop
    apply tendsto_natCast_atTop_atTop.comp
    exact tendsto_atTop_mono (fun k => by dsimp; omega) tendsto_id
  have hh : Tendsto (fun k => inner (k+1)) atTop (𝓝 (Real.log 2)) := by
    simpa only [inner_succ, Function.comp_apply, sub_zero] using h1.sub h2
  exact harmonic_average hh

theorem log_div_floor_ratio {d : ℕ} (hd : d ≠ 0) :
    Tendsto (fun N : ℕ => Real.log (N / d : ℕ) / Real.log N) atTop (𝓝 1) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hn : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hx := hn.atTop_div_const hd'
  have hl := Real.tendsto_log_atTop.comp hx
  have hf := (isEquivalent_nat_floor (R := ℝ)).comp_tendsto hx
  have h := hf.log (by simpa [Function.comp_def] using hx)
  have hr := (isEquivalent_iff_tendsto_one (hl.eventually_ne_atTop 0)).mp h
  have ht := Real.tendsto_log_atTop.comp hn
  have hc := (tendsto_const_nhds (x := Real.log d)).div_atTop ht
  have hlog : Tendsto (fun N : ℕ => Real.log ((N : ℝ)/d) / Real.log N) atTop (𝓝 1) := by
    apply (show Tendsto (fun N : ℕ => 1-Real.log d / Real.log N) atTop (𝓝 1) by
      simpa using hc.const_sub 1).congr'
    filter_upwards [hn.eventually_ne_atTop 0, ht.eventually_ne_atTop 0] with N hN hN'
    change (N : ℝ) ≠ 0 at hN
    change Real.log (N : ℝ) ≠ 0 at hN'
    rw [Real.log_div hN hd'.ne', sub_div, div_self hN']
  have hrr : Tendsto (fun N : ℕ => Real.log (N/d : ℕ) / Real.log ((N : ℝ)/d))
      atTop (𝓝 1) := by
    simpa [Function.comp_def, Pi.div_def, Nat.floor_div_natCast] using hr
  apply (show Tendsto _ atTop (𝓝 (1 : ℝ)) by simpa using hrr.mul hlog).congr'
  filter_upwards [hl.eventually_ne_atTop 0] with N hN
  change Real.log ((N : ℝ)/d) ≠ 0 at hN
  field_simp [hN]

theorem mass_div_ratio {d : ℕ} (hd : d ≠ 0) :
    Tendsto (fun N : ℕ => mass (N/d) / Real.log N) atTop (𝓝 (Real.log 2)) := by
  have hdlim := Nat.tendsto_div_const_atTop hd
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hdlim)
  apply (show Tendsto _ atTop (𝓝 (Real.log 2)) by
      simpa using (mass_ratio.comp hdlim).mul (log_div_floor_ratio hd)).congr'
  filter_upwards [hlog.eventually_ne_atTop 0] with N hN
  change Real.log (N/d : ℕ) ≠ 0 at hN
  field_simp [hN]

theorem inner_nonneg (a : ℕ) : 0 ≤ inner a := by unfold inner; positivity

theorem inner_le_one {a : ℕ} (ha : 0 < a) : inner a ≤ 1 := by
  have hpos : (0:ℝ) < a := by positivity
  calc inner a ≤ #(Ioo 0 a) • ((1 : ℝ)/a) := by
        apply sum_le_card_nsmul
        intro b _
        exact one_div_le_one_div_of_le hpos (by linarith [Nat.cast_nonneg (α := ℝ) b])
       _ ≤ (a : ℝ) * (1/a) := by
        rw [nsmul_eq_mul, Nat.card_Ioo]
        gcongr
        exact Nat.sub_le _ _
       _ = 1 := by field_simp

theorem mass_nonneg (N : ℕ) : 0 ≤ mass N := by
  unfold mass
  exact sum_nonneg fun i _ => mul_nonneg (inner_nonneg _) (by positivity)

theorem mass_le_harmonic {k N : ℕ} (hk : k ≤ N) : mass k ≤ harmonic N := by
  rw [← sum_weight]
  calc mass k ≤ ∑ i ∈ range k, weight i := by
         apply sum_le_sum
         intro i _
         apply mul_le_of_le_one_left (by positivity)
         exact inner_le_one (by omega)
       _ ≤ ∑ i ∈ range N, weight i :=
         sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun i _ _ => by dsimp [weight]; positivity)

/-- The full triangular coprimality sieve, normalized by log N. -/
theorem weighted_limit :
    Tendsto (fun N : ℕ => (∑ d ∈ Icc 1 N,
      ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)^2) * mass (N/d)) / Real.log N)
        atTop (𝓝 ((6 / Real.pi^2) * Real.log 2)) := by
  let w : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)^2
  let v : ℕ → ℕ → ℝ := fun N d => w d * (mass (N/d) / Real.log N)
  have ht (d : ℕ) : Tendsto (fun N => v N d) atTop (𝓝 (w d * Real.log 2)) := by
    by_cases hd : d = 0
    · subst d
      simp [v, w]
    · exact (mass_div_ratio hd).const_mul (w d)
  have hb : ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, ‖v N d‖ ≤ 2 * (1 / (d : ℝ)^2) := by
    have ht2 := harmonic_log_ratio.eventually_lt_const (by norm_num : (1:ℝ) < 2)
    have htlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_gt_atTop 0
    filter_upwards [ht2,htlog] with N hN hlog
    change 0 < Real.log (N : ℝ) at hlog
    intro d
    have hm := div_le_div_of_nonneg_right (mass_le_harmonic (Nat.div_le_self N d)) hlog.le
    have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    have hw : |w d| ≤ 1 / (d : ℝ)^2 := by
      simpa [w, abs_div, abs_of_nonneg (sq_nonneg (d : ℝ))] using
        div_le_div_of_nonneg_right hμ (sq_nonneg (d : ℝ))
    rw [Real.norm_eq_abs, show v N d = _ from rfl, abs_mul,
        abs_of_nonneg (div_nonneg (mass_nonneg _) hlog.le), mul_comm (2 : ℝ)]
    exact mul_le_mul hw (hm.trans hN.le) (div_nonneg (mass_nonneg _) hlog.le) (by positivity)
  have hs := tendsto_tsum_of_dominated_convergence
    (hasSum_zeta_two.summable.mul_left (2 : ℝ)) ht hb
  have hts : (∑' d : ℕ, w d * Real.log 2) = (6 / Real.pi^2) * Real.log 2 :=
    (moebius_basel.mul_right _).tsum_eq
  rw [hts] at hs
  apply hs.congr
  intro N
  rw [tsum_eq_sum (s := Icc 1 N), sum_div]
  · exact sum_congr rfl fun d _ => by dsimp [v,w]; ring
  · intro d hd
    by_cases hd0 : d = 0
    · simp [hd0, v, w]
    · have hlt : N < d := by simpa [Finset.mem_Icc, Nat.one_le_iff_ne_zero.mpr hd0] using hd
      simp [v, Nat.div_eq_of_lt hlt, mass]

end LevyMean

end

section

namespace LevyCount
open Finset LevyDenSource

def triangle (N q r : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 N) ×ˢ (Icc 1 N)).filter fun p => p.2 < p.1 ∧ q*p.1+r*p.2 ≤ N

theorem mem_triangle {N q r u v : ℕ} (hq : 0 < q) :
    (u,v) ∈ triangle N q r ↔ 0 < v ∧ v < u ∧ q*u+r*v ≤ N := by
  simp only [triangle, mem_filter, mem_product, mem_Icc]
  have hqu : u ≤ q*u := by simpa using Nat.mul_le_mul_right u hq
  omega

def nodes (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 N) ×ˢ (Icc 1 N)).filter fun p => p.2 < p.1 ∧ p.1.Coprime p.2

theorem mem_nodes {N q r : ℕ} : (q,r) ∈ nodes N ↔ 0 < r ∧ r < q ∧ q ≤ N ∧ q.Coprime r := by
  simp only [nodes, mem_filter, mem_product, mem_Icc]
  omega

def states (N q r : ℕ) : ℕ := ∑ p ∈ triangle N q r, (cfList p.2 p.1).length

private def childStates (N q r : ℕ) :=
  (Icc 1 N).sigma fun d => triangle N (q*d+r) q

private theorem decompose {N q r : ℕ} (hq : 0 < q) :
    ∑ p ∈ (triangle N q r).filter (fun p => p.1 % p.2 ≠ 0), (cfList (p.1 % p.2) p.2).length =
      ∑ d ∈ Icc 1 N, states N (q*d+r) q := by
  unfold states
  rw [Finset.sum_sigma']
  apply sum_nbij' (fun (p : ℕ × ℕ) => ⟨p.1 / p.2, (p.2, p.1 % p.2)⟩)
    (fun (z : Sigma (fun _ : ℕ => ℕ × ℕ)) => (z.2.1*z.1+z.2.2,z.2.1))
  · rintro ⟨u,v⟩ h
    obtain ⟨hm,hn⟩ := mem_filter.mp h
    obtain ⟨hv,hvu,hN⟩ := (mem_triangle hq).mp hm
    have hu : u ≤ q*u := by simpa using Nat.mul_le_mul_right u hq
    have hd := Nat.div_pos hvu.le hv
    have hden : 0 < q*(u/v)+r := by positivity
    refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨hd, (Nat.div_le_self u v).trans (by omega)⟩,
      (mem_triangle hden).mpr ⟨by simpa [Nat.pos_iff_ne_zero] using hn, Nat.mod_lt _ hv, ?_⟩⟩
    calc (q * (u / v) + r) * v + q * (u % v) = q*(v*(u/v)+u%v)+r*v := by ring
         _ ≤ N := by simpa only [Nat.div_add_mod] using hN
  · rintro ⟨d,v,w⟩ h
    obtain ⟨hd,hm⟩ := mem_sigma.mp h
    obtain ⟨hd,_⟩ := mem_Icc.mp hd
    have hden : 0 < q*d+r := by positivity
    obtain ⟨hw,hwv,hN⟩ := (mem_triangle hden).mp hm
    have hv : 0 < v := by omega
    refine mem_filter.mpr ⟨(mem_triangle hq).mpr ⟨hv, ?_, ?_⟩, ?_⟩
    · have : v ≤ v*d := by simpa using Nat.mul_le_mul_left v hd
      dsimp; omega
    · change q*(v*d+w)+r*v ≤ N
      calc q*(v*d+w)+r*v = (q*d+r)*v+q*w := by ring
           _ ≤ N := hN
    · simpa only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hwv] using hw.ne'
  · rintro ⟨u,v⟩ h
    exact Prod.ext (Nat.div_add_mod u v) rfl
  · rintro ⟨d,v,w⟩ h
    obtain ⟨hd,hm⟩ := mem_sigma.mp h
    have hd := (mem_Icc.mp hd).1
    have hden : 0 < q*d+r := by positivity
    obtain ⟨hw,hwv,hN⟩ := (mem_triangle hden).mp hm
    have hv : 0 < v := by omega
    simp [Nat.mul_add_div hv, Nat.div_eq_of_lt hwv, Nat.mul_add_mod_self_left,
      Nat.mod_eq_of_lt hwv]
  · rintro ⟨u,v⟩ h
    rfl

private theorem cf_zero (n : ℕ) : cfList 0 n = [] := by rw [cfList]; simp

theorem one_step {N q r : ℕ} (hq : 0 < q) :
    states N q r = (triangle N q r).card + ∑ d ∈ Icc 1 N, states N (q*d+r) q := by
  rw [← decompose hq, sum_filter]
  unfold states
  conv_rhs => lhs; rw [Finset.card_eq_sum_ones]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨u,v⟩ h
  have hv := ((mem_triangle hq).mp h).1
  rw [cfList]
  simp only [ne_of_gt hv, ↓reduceDIte, List.length_cons]
  by_cases he : u % v = 0
  · simp [he, cf_zero]
  · simp [he, add_comm]

private theorem states_zero {N q r : ℕ} (h : N < q) : states N q r = 0 := by
  apply sum_eq_zero
  rintro ⟨u,v⟩ hm
  obtain ⟨hv,hvu,hN⟩ := (mem_triangle (by omega : 0 < q)).mp hm
  have hu : 1 ≤ u := by omega
  have : q ≤ q*u := by simpa using Nat.mul_le_mul_left q hu
  omega

private theorem descendants (N : ℕ) :
    (∑ p ∈ nodes N, ∑ d ∈ Icc 1 N, states N (p.1*d+p.2) p.1) =
      ∑ p ∈ (nodes N).filter (fun p => 1 < p.2), states N p.1 p.2 := by
  rw [sum_sigma']
  let S := (nodes N).sigma (fun _ => Icc 1 N)
  let ok : (Σ _ : ℕ × ℕ, ℕ) → Prop := fun z => z.1.1*z.2+z.1.2 ≤ N
  change (∑ z ∈ S, states N (z.1.1*z.2+z.1.2) z.1.1) = _
  have cut : (∑ z ∈ S, states N (z.1.1*z.2+z.1.2) z.1.1) =
      ∑ z ∈ S.filter ok, states N (z.1.1*z.2+z.1.2) z.1.1 := by
    symm
    apply sum_subset (filter_subset _ _)
    intro z hz hn
    apply states_zero
    simp only [mem_filter, hz, true_and, ok, not_le] at hn
    exact hn
  rw [cut]
  apply sum_nbij' (fun z => (z.1.1*z.2+z.1.2, z.1.1))
    (fun (p : ℕ × ℕ) => ⟨(p.2, p.1 % p.2),p.1 / p.2⟩)
  · rintro ⟨⟨q,r⟩,d⟩ h
    obtain ⟨hz,hqd⟩ := mem_filter.mp h
    obtain ⟨hp,hd⟩ := mem_sigma.mp hz
    obtain ⟨hr,hrq,hqN,hc⟩ := mem_nodes.mp hp
    have hd := (mem_Icc.mp hd).1
    have hq : 1 ≤ q := by omega
    have hqle : q ≤ q*d := by simpa using Nat.mul_le_mul_left q hd
    refine mem_filter.mpr ⟨mem_nodes.mpr ⟨hq, by change q < q*d+r; omega, hqd, ?_⟩, by dsimp; omega⟩
    exact (show Nat.Coprime (q*d+r) q by simpa [Nat.Coprime, Nat.gcd_comm _ q] using hc)
  · rintro ⟨q,r⟩ h
    obtain ⟨hz,hr2⟩ := mem_filter.mp h
    obtain ⟨hr,hrq,hqN,hc⟩ := mem_nodes.mp hz
    change 1 < r at hr2
    have hd := Nat.div_pos hrq.le hr
    have hmod := Nat.mod_lt q hr
    have hc' : Nat.Coprime r (q%r) := by
      change Nat.gcd r (q%r) = 1
      rw [Nat.gcd_comm r (q%r), ← Nat.gcd_rec, Nat.gcd_comm r q]
      exact hc
    have hmodpos : 0 < q%r := by
      by_contra! e
      have hm : q%r = 0 := by omega
      simp [hm] at hc'
      omega
    apply mem_filter.mpr
    refine ⟨mem_sigma.mpr ⟨mem_nodes.mpr ⟨hmodpos, hmod, by omega, hc'⟩,
      mem_Icc.mpr ⟨hd, (Nat.div_le_self _ _).trans hqN⟩⟩, ?_⟩
    change r*(q/r)+q%r ≤ N
    rwa [Nat.div_add_mod]
  · rintro ⟨⟨q,r⟩,d⟩ h
    have hp := (mem_sigma.mp (mem_filter.mp h).1).1
    obtain ⟨hr,hrq,_,_⟩ := mem_nodes.mp hp
    have hq : 0 < q := by omega
    simp [Nat.mul_add_div hq, Nat.div_eq_of_lt hrq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hrq]
  · rintro ⟨q,r⟩ h
    exact Prod.ext (Nat.div_add_mod _ _) rfl
  · intro _ _; rfl

private theorem small_children (N : ℕ) :
    (∑ d ∈ Icc 2 N, states N d 1) =
      ∑ p ∈ (nodes N).filter (fun p => ¬1 < p.2), states N p.1 p.2 := by
  apply sum_nbij' (fun d => (d,1)) Prod.fst
  · intro d hd
    obtain ⟨_,_⟩ := mem_Icc.mp hd
    exact mem_filter.mpr ⟨mem_nodes.mpr ⟨by decide, by omega, by omega, by simp⟩, by simp⟩
  · rintro ⟨q,r⟩ h
    obtain ⟨hm,hn⟩ := mem_filter.mp h
    obtain ⟨hr,hrq,hq,_⟩ := mem_nodes.mp hm
    exact mem_Icc.mpr ⟨by omega, hq⟩
  · intro _ _; rfl
  · rintro ⟨q,r⟩ h
    obtain ⟨hm,hn⟩ := mem_filter.mp h
    obtain ⟨hr,_,_,_⟩ := mem_nodes.mp hm
    change ¬1<r at hn
    exact Prod.ext rfl (by omega)
  · intro _ _; rfl

private theorem shifted_children {N : ℕ} (hN : 0 < N) :
    (∑ d ∈ Icc 1 N, states N (d+1) 1) = ∑ d ∈ Icc 2 N, states N d 1 := by
  have h : (∑ d ∈ Icc 1 N, states N (d+1) 1) = ∑ d ∈ Icc 2 (N+1), states N d 1 := by
    apply sum_nbij' (fun d => d+1) (fun d => d-1)
    · intro d hd; simp only [mem_Icc] at *; omega
    · intro d hd; simp only [mem_Icc] at *; omega
    · intro d _; omega
    · intro d hd; simp only [mem_Icc] at *; omega
    · intro _ _; rfl
  rw [h, sum_Icc_succ_top (by omega), states_zero (by omega : N < N+1), add_zero]

theorem exact_states (N : ℕ) (hN : 0 < N) :
    states N 1 0 = (triangle N 1 0).card + (triangle N 1 1).card +
      2 * ∑ p ∈ nodes N, (triangle N p.1 p.2).card := by
  have hbatch : (∑ p ∈ nodes N, states N p.1 p.2) =
      (∑ p ∈ nodes N, (triangle N p.1 p.2).card) +
      (∑ p ∈ (nodes N).filter (fun p => 1<p.2), states N p.1 p.2) := by
    rw [← descendants, ← sum_add_distrib]
    apply sum_congr rfl
    rintro ⟨q,r⟩ h
    have hr := mem_nodes.mp h
    exact one_step (by omega : 0 < q)
  have hsplit := sum_filter_add_sum_filter_not (nodes N) (fun p => 1 < p.2)
    (fun p => states N p.1 p.2)
  have hsmall := small_children N
  have hsum : (∑ d ∈ Icc 1 N, states N d 1) = states N 1 1 + ∑ d ∈ Icc 2 N, states N d 1 := by
    have he : Icc 1 N = insert 1 (Icc 2 N) := by
      ext d
      simp only [mem_Icc, mem_insert]
      omega
    rw [he, sum_insert (by simp)]
  have hroot := one_step (N := N) (q := 1) (r := 0) (by decide)
  have hextra := one_step (N := N) (q := 1) (r := 1) (by decide)
  simp only [one_mul, add_zero] at hroot hextra
  rw [shifted_children hN] at hextra
  omega

private theorem sum_range_list (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n h => simp [List.range_succ, sum_range_succ, h]

private theorem sum_range'_list (f : ℕ → ℕ) (a n : ℕ) :
    ((List.range' a n).map f).sum = ∑ i ∈ Ico a (a+n), f i := by
  rw [List.range'_eq_map_range, List.map_map, sum_range_list, sum_Ico_eq_sum_range]
  simp

theorem length_states (N : ℕ) : (L N).length = states (N+1) 1 0 := by
  unfold L states
  rw [List.length_flatMap, sum_range'_list]
  simp_rw [List.length_flatMap, sum_range'_list]
  rw [sum_sigma']
  apply sum_nbij' (fun (z : Σ _ : ℕ, ℕ) => (z.1,z.2))
    (fun p => ⟨p.1,p.2⟩)
  · rintro ⟨u,v⟩ hz
    obtain ⟨hu,hv⟩ := mem_sigma.mp hz
    obtain ⟨hu,huN⟩ := mem_Ico.mp hu
    obtain ⟨hv,hvu⟩ := mem_Ico.mp hv
    dsimp at hu huN hv hvu
    apply (mem_triangle (by decide : 0 < 1)).mpr
    simp only [one_mul, zero_mul, add_zero]
    omega
  · rintro ⟨u,v⟩ hm
    obtain ⟨hv,hvu,hN⟩ := (mem_triangle (by decide : 0 < 1)).mp hm
    simp only [one_mul,zero_mul,add_zero] at hN
    apply mem_sigma.mpr
    simp only [mem_Ico]
    omega
  · rintro ⟨u,v⟩ _; rfl
  · rintro ⟨u,v⟩ _; rfl
  · intro _ _; rfl

theorem exact_count (N : ℕ) : (L N).length =
    (triangle (N+1) 1 0).card + (triangle (N+1) 1 1).card +
      2 * ∑ p ∈ nodes (N+1), (triangle (N+1) p.1 p.2).card :=
  (length_states N).trans (exact_states _ (by omega))

end LevyCount

end

section

namespace LevyCount
open Finset ArithmeticFunction

private def pairs (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 N) ×ˢ (Icc 1 N)).filter fun p => p.2 < p.1

private theorem mem_pairs {N q r : ℕ} : (q,r) ∈ pairs N ↔ 0 < r ∧ r < q ∧ q ≤ N := by
  simp only [pairs, mem_filter, mem_product, mem_Icc]
  omega

private noncomputable def weight (p : ℕ × ℕ) : ℝ :=
  1 / ((p.1 : ℝ) * ((p.1 : ℝ) + p.2))

private theorem mass_pairs (N : ℕ) : LevyMean.mass N = ∑ p ∈ pairs N, weight p := by
  unfold LevyMean.mass LevyMean.inner
  simp_rw [Finset.sum_mul]
  rw [sum_sigma']
  apply sum_nbij' (fun (z : Σ _ : ℕ, ℕ) => (z.1+1,z.2)) (fun p => ⟨p.1-1,p.2⟩)
  · rintro ⟨i,b⟩ hz
    obtain ⟨hi,hb⟩ := mem_sigma.mp hz
    have hi := mem_range.mp hi
    obtain ⟨hb,hbi⟩ := mem_Ioo.mp hb
    dsimp at hi hb hbi
    exact mem_pairs.mpr ⟨hb,hbi,by dsimp; omega⟩
  · rintro ⟨q,r⟩ hz
    obtain ⟨hr,hrq,hqN⟩ := mem_pairs.mp hz
    apply mem_sigma.mpr
    simp only [mem_Ioo, mem_range]
    omega
  · rintro ⟨i,b⟩ _; simp
  · rintro ⟨q,r⟩ hz
    obtain ⟨hr,hrq,_⟩ := mem_pairs.mp hz
    exact Prod.ext (by dsimp; omega) rfl
  · rintro ⟨i,b⟩ _
    simp [weight, mul_inv_rev, mul_comm]

private theorem moebius_sum (g : ℕ) :
    ∑ d ∈ g.divisors, (moebius d : ℝ) = if g=1 then 1 else 0 := by
  have hz : ∑ d ∈ g.divisors, moebius d = if g=1 then 1 else 0 := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]
  rw [← Int.cast_sum, hz]
  split <;> simp

private theorem nodes_as_filter (N : ℕ) : nodes N = (pairs N).filter (fun p => p.1.Coprime p.2) := by
  ext ⟨q,r⟩
  simp [mem_nodes, mem_pairs, and_assoc]

private theorem expanded_nodes (N : ℕ) :
    ∑ p ∈ nodes N, weight p =
    ∑ p ∈ pairs N, ∑ d ∈ (p.1.gcd p.2).divisors, (moebius d : ℝ) * weight p := by
  rw [nodes_as_filter, sum_filter]
  apply sum_congr rfl
  intro p _
  rw [← sum_mul, moebius_sum]
  by_cases h : p.1.Coprime p.2
  · simp [h]
  · simp [h]

private theorem scaled (d : ℕ) (p : ℕ × ℕ) :
    weight (d*p.1,d*p.2) = weight p / (d : ℝ)^2 := by
  simp only [weight, Nat.cast_mul, div_eq_mul_inv, one_mul]
  rw [← mul_add]
  simp only [mul_inv_rev, ← inv_pow]
  ring

private theorem total_mass (N : ℕ) :
    ∑ p ∈ nodes N, weight p = ∑ d ∈ Icc 1 N, ((moebius d : ℝ) / (d : ℝ)^2) * LevyMean.mass (N/d) := by
  rw [expanded_nodes]
  simp_rw [mass_pairs, mul_sum]
  rw [sum_sigma', sum_sigma']
  apply sum_nbij' (fun (z : Σ _ : ℕ × ℕ, ℕ) => ⟨z.2,(z.1.1 / z.2,z.1.2 / z.2)⟩)
    (fun (z : Σ _ : ℕ, ℕ × ℕ) => ⟨(z.1*z.2.1,z.1*z.2.2),z.1⟩)
  · rintro ⟨⟨q,r⟩,d⟩ hz
    obtain ⟨hm,hdv⟩ := mem_sigma.mp hz
    obtain ⟨hr,hrq,hqN⟩ := mem_pairs.mp hm
    obtain ⟨hdv,hg⟩ := Nat.mem_divisors.mp hdv
    change d ∣ q.gcd r at hdv
    obtain ⟨hdq,hdr⟩ := Nat.dvd_gcd_iff.mp hdv
    have hd : 0 < d := Nat.pos_of_dvd_of_pos hdr hr
    have hx := Nat.mul_div_cancel' hdq
    have hy := Nat.mul_div_cancel' hdr
    have hdle := Nat.le_of_dvd hr hdr
    apply mem_sigma.mpr
    refine ⟨mem_Icc.mpr ⟨hd,by change d ≤ N; omega⟩, mem_pairs.mpr ⟨Nat.div_pos hdle hd, ?_, Nat.div_le_div_right hqN⟩⟩
    change r/d < q/d
    by_contra! e
    have := Nat.mul_le_mul_left d e
    omega
  · rintro ⟨d,a,b⟩ hz
    obtain ⟨hd,hp⟩ := mem_sigma.mp hz
    obtain ⟨hd,hdN⟩ := mem_Icc.mp hd
    obtain ⟨hb,hba,haN⟩ := mem_pairs.mp hp
    apply mem_sigma.mpr
    refine ⟨mem_pairs.mpr ⟨Nat.mul_pos hd hb,Nat.mul_lt_mul_of_pos_left hba hd, ?_⟩, ?_⟩
    · exact (Nat.mul_comm _ _).trans_le ((Nat.le_div_iff_mul_le hd).mp haN)
    · apply Nat.mem_divisors.mpr
      exact ⟨Nat.dvd_gcd ⟨a,rfl⟩ ⟨b,rfl⟩, Nat.ne_of_gt (Nat.gcd_pos_of_pos_right _ (Nat.mul_pos hd hb))⟩
  · rintro ⟨⟨q,r⟩,d⟩ hz
    have hdv := (Nat.mem_divisors.mp (mem_sigma.mp hz).2).1
    obtain ⟨hdq,hdr⟩ := Nat.dvd_gcd_iff.mp hdv
    simp [Nat.mul_div_cancel' hdq, Nat.mul_div_cancel' hdr]
  · rintro ⟨d,a,b⟩ hz
    have hd : 0 < d := (mem_Icc.mp (mem_sigma.mp hz).1).1
    simp [Nat.mul_div_cancel_left _ hd]
  · rintro ⟨⟨q,r⟩,d⟩ hz
    have hdv := (Nat.mem_divisors.mp (mem_sigma.mp hz).2).1
    obtain ⟨hdq,hdr⟩ := Nat.dvd_gcd_iff.mp hdv
    change (moebius d : ℝ)*weight (q,r) = (moebius d : ℝ) / (d : ℝ)^2 * weight (q/d,r/d)
    have hw := scaled d (q/d,r/d)
    simp only [Nat.mul_div_cancel' hdq, Nat.mul_div_cancel' hdr] at hw
    rw [hw]
    ring

theorem mobius_reindex (N : ℕ) :
    ∑ p ∈ nodes N, (1 : ℝ) / ((p.1 : ℝ) * ((p.1 : ℝ) + p.2)) =
      ∑ d ∈ Icc 1 N, ((moebius d : ℝ) / (d : ℝ)^2) * LevyMean.mass (N/d) := total_mass N

end LevyCount

end

section

namespace LevyCount

open Finset

private theorem triangle_card_rows {N q r : ℕ} (hq : 0 < q) :
    (triangle N q r).card =
      ∑ v ∈ Icc 1 (N / (q+r)), (N - (q+r)*v) / q := by
  let B := q+r
  have hB : 0 < B := by dsimp [B]; omega
  let S := (Icc 1 (N/B)).sigma fun v => Icc 1 ((N-B*v)/q)
  change _ = ∑ v ∈ Icc 1 (N/B), (N-B*v)/q
  have he : (triangle N q r).card = S.card := by
    apply card_nbij' (fun (p : ℕ × ℕ) => (⟨p.2,p.1-p.2⟩ : Σ _ : ℕ, ℕ))
        (fun (a : Σ _ : ℕ, ℕ) => (a.1+a.2,a.1))
    · rintro ⟨u,v⟩ hm
      obtain ⟨hv,hvu,hN⟩ := (mem_triangle hq).mp hm
      have hu : v+(u-v)=u := by omega
      have he : B*v+(u-v)*q = q*u+r*v := by dsimp [B]; rw [← hu]; simp; ring
      apply mem_sigma.mpr
      change v ∈ Icc 1 (N/B) ∧ u-v ∈ Icc 1 ((N-B*v)/q)
      exact ⟨mem_Icc.mpr ⟨hv,(Nat.le_div_iff_mul_le hB).mpr (by rw [Nat.mul_comm]; omega)⟩,
          mem_Icc.mpr ⟨by omega,(Nat.le_div_iff_mul_le hq).mpr (by omega)⟩⟩
    · rintro ⟨v,w⟩ hm
      obtain ⟨hv,hw⟩ := mem_sigma.mp hm
      change v ∈ Icc 1 (N/B) at hv
      change w ∈ Icc 1 ((N-B*v)/q) at hw
      obtain ⟨hv,hvN⟩ := mem_Icc.mp hv
      obtain ⟨hw,hwN⟩ := mem_Icc.mp hw
      have hs := (Nat.le_div_iff_mul_le hB).mp hvN
      have ht := (Nat.le_div_iff_mul_le hq).mp hwN
      rw [Nat.mul_comm v B] at hs
      apply (mem_triangle hq).mpr
      refine ⟨hv,by dsimp; omega,?_⟩
      change q*(v+w)+r*v ≤ N
      calc q*(v+w)+r*v = B*v+w*q := by dsimp [B]; ring
           _ ≤ N := by omega
    · rintro ⟨u,v⟩ hm
      have h := (mem_triangle hq).mp hm
      dsimp; congr 1; omega
    · rintro ⟨v,w⟩ hm
      simp
  rw [he]; dsimp only [S]; rw [card_sigma]
  simp

private theorem arithmetic_rows (N B m : ℕ) (hm : B*m ≤ N) :
    2 * (∑ v ∈ Icc 1 m, (N-B*v)) + B*m*(m+1) = 2*N*m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : B*m ≤ N := (Nat.mul_le_mul_left B (Nat.le_succ m)).trans hm
    have hs : N - B*(m+1) + B*(m+1) = N := Nat.sub_add_cancel hm
    rw [sum_Icc_succ_top (by omega)]
    nlinarith [ih hm']

private theorem cardinal_scaled {N q r : ℕ} (hq : 0 < q) :
    let B := q+r
    let t := (triangle N q r).card
    2*q*B*t ≤ N^2 ∧ N^2 ≤ 2*q*B*t + 4*B*N := by
  let B := q+r
  let m := N/B
  let h := N%B
  let t := (triangle N q r).card
  let S := ∑ v ∈ Icc 1 m, (N-B*v)
  have hB : 0 < B := by dsimp [B]; omega
  have hh : h < B := Nat.mod_lt _ hB
  have hN : B*m+h = N := Nat.div_add_mod _ _
  have hs := arithmetic_rows N B m (by omega)
  change 2*S+B*m*(m+1) = 2*N*m at hs
  have hl : q*t ≤ S := by
    dsimp only [t,S]; rw [triangle_card_rows hq, mul_sum]
    exact sum_le_sum fun _ _ => Nat.mul_div_le _ _
  have hu : S ≤ q*t+q*m := by
    dsimp only [t,S]; rw [triangle_card_rows hq, mul_sum]
    have hup := sum_le_sum (s := Icc 1 m) (g := fun v => q * ((N-B*v)/q) + q)
      (f := fun v => N-B*v) fun v _ => (by have he := Nat.div_add_mod (N-B*v) q; have hh := Nat.mod_lt (N-B*v) hq; omega)
    simpa [sum_add_distrib, mul_comm] using hup
  have hsq : N^2 = 2*B*S + B*(B*m) + h^2 := by
    calc N^2 = (B*m+h)^2 := by rw [hN]
         _ = 2*B*S + B*(B*m) + h^2 := by
          have he := congrArg (B * ·) hs
          rw [← hN] at he
          nlinarith only [he]
  change 2*q*B*t ≤ N^2 ∧ N^2 ≤ 2*q*B*t + 4*B*N
  have hlo := Nat.mul_le_mul_left (2*B) hl
  have hup := Nat.mul_le_mul_left (2*B) hu
  have hh' := Nat.mul_le_mul_right h hh.le
  have hqm : q*m ≤ B*m := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have hqm' := Nat.mul_le_mul_left (2*B) hqm
  have hN' := congrArg (B * ·) hN
  constructor <;> nlinarith only [hsq,hlo,hup,hh',hqm',hN',Nat.zero_le (B*h)]

theorem triangle_area {N q r : ℕ} (hq : 0 < q) :
    |((triangle N q r).card : ℝ) - (N:ℝ)^2/(2*q*(q+r))| ≤ 2*(N:ℝ)/q := by
  have hh := cardinal_scaled (N := N) (r := r) hq
  dsimp only at hh
  have hl : 2*(q:ℝ)*(q+r)*(triangle N q r).card ≤ (N:ℝ)^2 := by exact_mod_cast hh.1
  have hu : (N:ℝ)^2 ≤ 2*(q:ℝ)*(q+r)*(triangle N q r).card + 4*(q+r)*N := by exact_mod_cast hh.2
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hd : 0 < 2*(q:ℝ)*(q+r) := by positivity
  have ha := (le_div_iff₀ hd).mpr (by nlinarith only [hl] :
    ((triangle N q r).card:ℝ) * (2*q*(q+r)) ≤ (N:ℝ)^2)
  rw [abs_of_nonpos (sub_nonpos.mpr ha)]
  have h := (div_le_iff₀ hd).mpr (by field_simp; nlinarith only [hu] :
    (N:ℝ)^2 ≤ (2*(N:ℝ)/q+(triangle N q r).card)*(2*q*(q+r)))
  linarith

private theorem nodes_recip_error (N : ℕ) :
    ∑ p ∈ nodes N, 2*(N:ℝ)/p.1 ≤ 2*(N:ℝ)^2 := by
  rw [nodes, sum_filter, sum_product]
  calc
    _ ≤ ∑ q ∈ Icc 1 N, 2*(N:ℝ) := by
      apply sum_le_sum
      intro q hq
      have hqpos : 0 < (q:ℝ) := by exact_mod_cast (mem_Icc.mp hq).1
      rw [← sum_filter]
      let A := (Icc 1 N).filter (fun r : ℕ => r<q ∧ q.Coprime r)
      have hA : A ⊆ Icc 1 q := by
        intro r hr
        obtain ⟨hr,h⟩ := mem_filter.mp hr
        exact mem_Icc.mpr ⟨(mem_Icc.mp hr).1,h.1.le⟩
      have hcard : A.card ≤ q := by simpa using Finset.card_le_card hA
      change (∑ _r ∈ A, 2*(N:ℝ)/q) ≤ _
      rw [sum_const, nsmul_eq_mul]
      calc (A.card:ℝ)*(2*N/q) ≤ (q:ℝ)*(2*N/q) :=
             mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
           _ = _ := by field_simp
    _ = _ := by simp; ring

theorem nodes_area (N : ℕ) :
    |(∑ p ∈ nodes N, ((triangle N p.1 p.2).card : ℝ)) -
      (N:ℝ)^2 / 2 * ∑ p ∈ nodes N, (1:ℝ)/((p.1:ℝ)*(p.1+p.2))| ≤ 2*(N:ℝ)^2 := by
  rw [mul_sum, ← sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans _ (nodes_recip_error N)
  apply sum_le_sum
  rintro ⟨q,r⟩ hm
  obtain ⟨hr,hrq,_,_⟩ := mem_nodes.mp hm
  have hq : 0 < q := by omega
  have h := triangle_area (N := N) (r := r) hq
  dsimp only
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hqr : 0 < (q:ℝ)+r := by positivity
  have he : (N:ℝ)^2/2*(1/((q:ℝ)*(q+r))) = (N:ℝ)^2/(2*q*(q+r)) := by
    field_simp
  rwa [he]

theorem nodes_area_scaled (N : ℕ) :
    |2*(∑ p ∈ nodes N, ((triangle N p.1 p.2).card : ℝ)) -
      (N:ℝ)^2 * ∑ p ∈ nodes N, (1:ℝ)/((p.1:ℝ)*(p.1+p.2))| ≤ 4*(N:ℝ)^2 := by
  have h := nodes_area N
  rw [abs_le] at h ⊢
  constructor <;> linarith only [h.1,h.2]

end LevyCount

end

section

namespace LevyBounds
open LevyDenSource

structure Entries where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def mat : List ℕ → Entries
  | [] => ⟨1, 0, 0, 1⟩
  | x :: xs => let t := mat xs
               ⟨x*t.a+t.c, x*t.b+t.d, t.a, t.b⟩

def wordQ (w : List ℕ) := (mat w).a

theorem mat_append (u v : List ℕ) : mat (u ++ v) =
    ⟨(mat u).a*(mat v).a+(mat u).b*(mat v).c, (mat u).a*(mat v).b+(mat u).b*(mat v).d,
     (mat u).c*(mat v).a+(mat u).d*(mat v).c, (mat u).c*(mat v).b+(mat u).d*(mat v).d⟩ := by
  induction u with
  | nil => simp [mat]
  | cons x xs ih => simp [mat, ih]
                    constructor <;> ring

theorem wordQ_append (u v : List ℕ) : wordQ (u++v) =
    wordQ u * wordQ v + (mat u).b*(mat v).c := by
  simp [wordQ,mat_append]

def Positive (w : List ℕ) := ∀ d ∈ w, 0 < d

theorem entries_le {w : List ℕ} (hw : Positive w) :
    (mat w).b ≤ (mat w).a ∧ (mat w).c ≤ (mat w).a ∧ (w ≠ [] → (mat w).d ≤ (mat w).c) := by
  induction w with
  | nil => simp [mat]
  | cons x xs ih =>
    have hx : 1 ≤ x := hw _ (by simp)
    have hs : Positive xs := fun d hd => hw d (by simp [hd])
    obtain ⟨hb,hc,hd⟩ := ih hs
    cases xs with
    | nil => simpa [mat] using hx
    | cons y ys =>
      have ht := hd (by simp)
      simp only [mat, ne_eq, reduceCtorEq, not_false_eq_true, true_implies] at *
      exact ⟨Nat.add_le_add (Nat.mul_le_mul_left _ hb) ht,
        by nlinarith [Nat.mul_le_mul_right (mat ys).a (show 1 ≤ y from hs _ (by simp)),
                      Nat.mul_le_mul_right (y*(mat ys).a + (mat ys).c) hx], hb⟩

theorem append_sandwich {u v : List ℕ} (hu : Positive u) (hv : Positive v) :
    wordQ u * wordQ v ≤ wordQ (u++v) ∧ wordQ (u++v) ≤ 2*(wordQ u*wordQ v) := by
  have h := Nat.mul_le_mul (entries_le hu).1 (entries_le hv).2.1
  rw [wordQ_append]
  unfold wordQ
  omega

theorem cf_scale (a b : ℕ) : (mat (cfList a b)).a * a.gcd b = b ∧
    (mat (cfList a b)).c * a.gcd b = a := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases ha : a = 0
    · subst a
      simp [cfList,mat]
    · obtain ⟨h₁,h₂⟩ := ih (b%a) (Nat.mod_lt _ (Nat.pos_of_ne_zero ha)) a
      rw [cfList, dif_neg ha, Nat.gcd_rec]
      simp only [mat, Nat.add_mul, Nat.mul_assoc, h₁, h₂]
      constructor
      · simpa only [Nat.mul_comm] using Nat.div_add_mod b a
      · trivial

theorem cf_wordQ {a b : ℕ} (ha : 0 < a) : wordQ (cfList a b) = b / a.gcd b := by
  have h := (cf_scale a b).1
  exact (Nat.mul_div_cancel _ (Nat.gcd_pos_of_pos_left b ha)).symm.trans
    (congrArg (fun t => t / a.gcd b) h)

theorem cf_positive {a b : ℕ} (hab : a ≤ b) : Positive (cfList a b) := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases ha : a = 0
    · subst a
      simp [cfList, Positive]
    · have hmod := Nat.mod_lt b (Nat.pos_of_ne_zero ha)
      rw [cfList, dif_neg ha]
      intro d hd
      cases List.mem_cons.mp hd with
      | inl h => exact h ▸ Nat.div_pos hab (Nat.pos_of_ne_zero ha)
      | inr h => exact ih _ hmod hmod.le _ h

theorem flatten_sandwich (ws : List (List ℕ)) (hw : ∀ w ∈ ws, Positive w) :
    (ws.map wordQ).prod ≤ wordQ ws.flatten ∧
    wordQ ws.flatten ≤ 2^ws.length * (ws.map wordQ).prod := by
  induction ws with
  | nil => simp [mat,wordQ]
  | cons w ws ih =>
    have hws : ∀ v ∈ ws, Positive v := fun v hv => hw v (by simp [hv])
    obtain ⟨h₁,h₂⟩ := ih hws
    have hf : Positive ws.flatten := by
      intro d hd
      obtain ⟨v,hv,hd⟩ := List.mem_flatten.mp hd
      exact hws v hv d hd
    obtain ⟨h₃,h₄⟩ := append_sandwich (hw w (by simp)) hf
    simp only [List.map_cons, List.prod_cons, List.flatten_cons, List.length_cons, pow_succ]
    constructor
    · exact (Nat.mul_le_mul_left _ h₁).trans h₃
    · calc
        _ ≤ 2 * (wordQ w * wordQ ws.flatten) := h₄
        _ ≤ 2 * (wordQ w * (2^ws.length * (ws.map wordQ).prod)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₂)
        _ = _ := by ring

def row (n : ℕ) : List ℕ := (List.range' 1 (n-1)).flatMap (fun k => cfList k n)

theorem L_succ (N : ℕ) : L (N+1) = L N ++ row (N+2) := by
  unfold L row
  rw [List.range'_concat,List.flatMap_append]
  simp [Nat.add_comm]

theorem L_prefix {N M : ℕ} (h : N ≤ M) : (L N).IsPrefix (L M) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold L
  rw [← List.range'_append, List.flatMap_append]
  exact ⟨_,rfl⟩

theorem length_row (N : ℕ) : 0 < (row (N+2)).length := by
  have h : N+2-1 = N+1 := by omega
  rw [row, h,List.range'_succ,List.flatMap_cons, List.length_append]
  have hc : cfList 1 (N+2) = [N+2] := by
    rw [cfList]
    simp only [one_ne_zero, ↓reduceDIte, Nat.div_one, Nat.mod_one]
    rw [cfList]
    simp
  simp [hc]

theorem length_bound (N : ℕ) : N ≤ (L N).length := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [L_succ, List.length_append]
    have := length_row N
    omega

theorem c_at (N i : ℕ) (h : i < (L N).length) : c (i+1) = (L N)[i] := by
  unfold c
  simp only [Nat.add_sub_cancel]
  have hi : i < (L (i+1+2)).length := by have := length_bound (i+1+2); omega
  rw [List.getD_eq_getElem _ _ hi]
  rcases le_total (i+1+2) N with h'|h'
  · exact (L_prefix h').getElem hi
  · exact ((L_prefix h').getElem h).symm

def digits (n : ℕ) := (List.range n).map (fun j => c (j+1))

theorem digits_end (N : ℕ) : digits (L N).length = L N := by
  apply List.ext_getElem (by simp [digits])
  intro i _ hi
  simpa [digits,List.getElem_range] using c_at N i hi

theorem digits_succ (n : ℕ) : digits (n+1) = digits n ++ [c (n+1)] := by
  simp [digits,List.range_succ]

theorem b_digits (n : ℕ) : (mat (digits (n+1))).b = wordQ (digits n) := by
  rw [digits_succ,mat_append]
  simp [mat,wordQ]

theorem q_digits (n : ℕ) : q n = wordQ (digits n) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => simp [digits,wordQ,mat,q,List.range_succ]
  | more n h₁ h₂ =>
    rw [q, digits_succ (n+1),wordQ_append,b_digits,h₁,h₂]
    simp [mat,wordQ,Nat.mul_comm]

theorem q_end (N : ℕ) : q (L N).length = wordQ (L N) := by rw [q_digits, digits_end]

def fractionInputs (N : ℕ) : List (ℕ × ℕ) := (List.range' 2 N).flatMap fun n =>
  (List.range' 1 (n-1)).map fun k => (k,n)

def words (N : ℕ) := (fractionInputs N).map fun p => cfList p.1 p.2

theorem flatten_words (N : ℕ) : (words N).flatten = L N := by
  simp [words, fractionInputs, L, ← List.flatMap_id, List.flatMap_assoc, List.flatMap_map]

theorem mem_inputs {N : ℕ} {p : ℕ × ℕ} (hp : p ∈ fractionInputs N) :
    0 < p.1 ∧ p.1 < p.2 := by
  obtain ⟨n, hn, hm⟩ := List.mem_flatMap.mp hp
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hm
  obtain ⟨i,hi,rfl⟩ := List.mem_range'.mp hn
  obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp hk
  simp_all
  omega

theorem positive_words (N : ℕ) (w : List ℕ) (hw : w ∈ words N) : Positive w := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
  exact cf_positive (mem_inputs hp).2.le

def reducedProduct (N : ℕ) :=
  ((fractionInputs N).map fun p => p.2 / p.1.gcd p.2).prod

theorem end_sandwich (N : ℕ) : reducedProduct N ≤ q (L N).length ∧
    q (L N).length ≤ 2^(fractionInputs N).length * reducedProduct N := by
  have h := flatten_sandwich (words N) (positive_words N)
  rw [flatten_words, ← q_end] at h
  have hr : (words N).map wordQ =
      (fractionInputs N).map (fun p => p.2 / p.1.gcd p.2) := by
    rw [words,List.map_map]
    apply List.map_congr_left
    intro p hp
    exact cf_wordQ (mem_inputs hp).1
  rw [hr] at h
  simpa only [words,List.length_map,reducedProduct] using h

theorem input_den_pos {N : ℕ} {p : ℕ × ℕ} (hp : p ∈ fractionInputs N) :
    0 < p.2 / p.1.gcd p.2 := by
  obtain ⟨h₁,h₂⟩ := mem_inputs hp
  exact Nat.div_pos (Nat.gcd_le_right _ (by omega)) (Nat.gcd_pos_of_pos_left _ h₁)

theorem reduced_pos (N : ℕ) : 0 < reducedProduct N := by
  apply List.prod_pos
  intro d hd
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hd
  exact input_den_pos hp

theorem log_product (l : List ℕ) (h : ∀ d ∈ l, 0<d) :
    Real.log l.prod = (l.map fun (d : ℕ) => Real.log (d : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ d ∈ xs, 0<d := fun d hd => h d (by simp [hd])
    have hp := List.prod_pos ht
    simp only [List.prod_cons, Nat.cast_mul, List.map_cons, List.sum_cons]
    rw [Real.log_mul (by exact_mod_cast hx.ne') (by exact_mod_cast hp.ne'),ih ht]

noncomputable def logDenSum (N : ℕ) : ℝ :=
  ((fractionInputs N).map fun p => Real.log (p.2 : ℝ) - Real.log (p.1.gcd p.2 : ℝ)).sum

theorem log_reduced (N : ℕ) : Real.log (reducedProduct N : ℝ) = logDenSum N := by
  unfold reducedProduct logDenSum
  rw [log_product]
  · rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro p hp
    obtain ⟨ha,hab⟩ := mem_inputs hp
    have hb : 0 < (p.2 : ℝ) := by exact_mod_cast (lt_trans ha hab)
    have hg : 0 < (p.1.gcd p.2 : ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_left _ ha
    simp [Nat.cast_div (Nat.gcd_dvd_right _ _) hg.ne',Real.log_div hb.ne' hg.ne']
  · intro d hd
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hd
    exact input_den_pos hp

theorem log_end_sandwich (N : ℕ) : logDenSum N ≤ Real.log (q (L N).length : ℝ) ∧
    Real.log (q (L N).length : ℝ) ≤
      (fractionInputs N).length * Real.log 2 + logDenSum N := by
  obtain ⟨h₁,h₂⟩ := end_sandwich N
  have hp : (0 : ℝ) < reducedProduct N := by exact_mod_cast reduced_pos N
  have hq : (0 : ℝ) < q (L N).length := by exact_mod_cast lt_of_lt_of_le (reduced_pos N) h₁
  rw [← log_reduced]
  refine ⟨Real.log_le_log hp (by exact_mod_cast h₁), ?_⟩
  have hh := Real.log_le_log hq (show (q (L N).length : ℝ) ≤
      (2:ℝ) ^ (fractionInputs N).length * reducedProduct N by exact_mod_cast h₂)
  rwa [Real.log_mul (by positivity) hp.ne',Real.log_pow] at hh

theorem positive_L (N : ℕ) : Positive (L N) := by
  rw [←flatten_words]
  intro d hd
  obtain ⟨w,hw,hd⟩ := List.mem_flatten.mp hd
  exact positive_words N w hw d hd

theorem c_pos (n : ℕ) : 0 < c (n+1) := by
  have h : n < (L (n+1)).length := (Nat.lt_succ_self n).trans_le (length_bound _)
  rw [c_at _ _ h]
  exact positive_L _ _ (List.getElem_mem h)

theorem q_mono : Monotone q := by
  apply monotone_nat_of_le_succ
  intro n
  cases n with
  | zero => exact c_pos 0
  | succ n =>
    change q (n+1) ≤ c (n+2) * q (n+1) + q n
    exact (show q (n+1) ≤ c (n+2) * q (n+1) by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (q (n+1)) (c_pos (n+1))).trans
      (Nat.le_add_right _ _)

theorem q_pos (n : ℕ) : 0 < q n := by
  have := q_mono (Nat.zero_le n)
  change 1 ≤ q n at this
  omega

theorem prefix_sandwich {j N : ℕ} (h₀ : 0 < (L N).length)
    (h₁ : (L N).length ≤ j) (h₂ : j ≤ (L (N+1)).length) :
    Real.log (q (L N).length : ℝ) / (L (N+1)).length ≤ Real.log (q j : ℝ) / j ∧
    Real.log (q j : ℝ) / j ≤ Real.log (q (L (N+1)).length : ℝ) / (L N).length := by
  have hi : (0:ℝ) < j := by exact_mod_cast h₀.trans_le h₁
  have hj : (0:ℝ) < (L N).length := by exact_mod_cast h₀
  have hlog (n : ℕ) : 0 ≤ Real.log (q n : ℝ) := Real.log_nonneg (by exact_mod_cast q_pos n)
  have hm {a b : ℕ} (h : a ≤ b) : Real.log (q a : ℝ) ≤ Real.log (q b : ℝ) :=
    Real.log_le_log (by exact_mod_cast q_pos a) (by exact_mod_cast q_mono h)
  exact ⟨div_le_div_of_nonneg_right (hm h₁) (by exact_mod_cast Nat.zero_le _) |>.trans
    (div_le_div_of_nonneg_left (hlog j) hi (by exact_mod_cast h₂)),
    (div_le_div_of_nonneg_right (hm h₂) hi.le).trans
    (div_le_div_of_nonneg_left (hlog _) hj (by exact_mod_cast h₁))⟩

theorem end_exceeds (j : ℕ) : ∃ n, j < (L (n+1)).length :=
  ⟨j, (Nat.lt_succ_self j).trans_le (length_bound _)⟩

def rowIndex (j : ℕ) := Nat.find (end_exceeds j)

theorem rowIndex_spec (j : ℕ) :
    (L (rowIndex j)).length ≤ j ∧ j < (L (rowIndex j+1)).length := by
  refine ⟨?_,Nat.find_spec (end_exceeds j)⟩
  generalize h : rowIndex j = n
  cases n with
  | zero => simp [L]
  | succ n =>
    have hn : n < Nat.find (end_exceeds j) := by change n < rowIndex j; omega
    exact le_of_not_gt (Nat.find_min (end_exceeds j) hn)

open Filter

theorem rowIndex_tendsto : Tendsto rowIndex atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro n
  refine ⟨(L n).length,?_⟩
  intro j hj
  by_contra! h
  have hm := (L_prefix (show rowIndex j + 1 ≤ n by omega)).length_le
  have := (rowIndex_spec j).2
  omega

theorem root_limit {k : ℝ}
    (hEnd : Tendsto (fun N => Real.log (q (L N).length : ℝ) / (L N).length) atTop (nhds k))
    (hStep : Tendsto (fun N => ((L (N+1)).length : ℝ) / (L N).length) atTop (nhds 1)) :
    Tendsto (fun n : ℕ => ((a n : ℝ)) ^ ((1 : ℝ) / n)) atTop (nhds (Real.exp k)) := by
  have he : ∀ᶠ N : ℕ in atTop, 0 < (L N).length :=
    (eventually_ge_atTop 1).mono fun n hn => lt_of_lt_of_le (by omega) (length_bound n)
  have he' : ∀ N, 0 < (L (N+1)).length := fun n => (Nat.zero_lt_succ n).trans_le (length_bound _)
  have low : Tendsto (fun N => Real.log (q (L N).length : ℝ) / (L (N+1)).length) atTop (nhds k) := by
    have h := hEnd.div hStep (by norm_num)
    rw [div_one] at h
    refine h.congr' (he.mono ?_)
    intro N hN
    dsimp
    have hN' := he' N
    field_simp
  have high : Tendsto (fun N => Real.log (q (L (N+1)).length : ℝ) / (L N).length) atTop (nhds k) := by
    have h := (hEnd.comp (tendsto_add_atTop_nat 1)).mul hStep
    rw [mul_one] at h
    refine h.congr' (he.mono ?_)
    intro N hN
    dsimp [Function.comp_def]
    have hN' := he' N
    field_simp
  have hj : ∀ᶠ j : ℕ in atTop, 0 < (L (rowIndex j)).length := rowIndex_tendsto.eventually he
  have hh : Tendsto (fun j : ℕ => Real.log (q j : ℝ) / j) atTop (nhds k) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (low.comp rowIndex_tendsto)
      (high.comp rowIndex_tendsto)
      (hj.mono fun j h => (prefix_sandwich h (rowIndex_spec j).1 (rowIndex_spec j).2.le).1)
      (hj.mono fun j h => (prefix_sandwich h (rowIndex_spec j).1 (rowIndex_spec j).2.le).2)
  apply (Real.continuous_exp.continuousAt.tendsto.comp hh).congr
  intro j
  simp [a,Real.rpow_def_of_pos (show (0:ℝ)<q j by exact_mod_cast q_pos j),div_eq_mul_inv]

end LevyBounds

end

section

namespace LevyBounds

open Filter Topology LevyDenSource

/-- A quadratic remainder vanishes after the additional logarithmic normalization. -/
theorem tendsto_normalized_of_quadratic_error (f : ℕ → ℝ) (c C : ℝ)
    (h : ∀ N : ℕ, 1 ≤ N → |f N - (N:ℝ)^2*c*Real.log N| ≤ C*(N:ℝ)^2) :
    Tendsto (fun N : ℕ => f N / ((N:ℝ)^2*Real.log N)) atTop (𝓝 c) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(tendsto_atTop.mp hlog) (|C|/ε+1), eventually_ge_atTop 2] with N hN hN2
  have hpos : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hNpos : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hεlog : C < ε * Real.log N := by
    have ht : |C|/ε < Real.log N := by linarith
    have he := (div_lt_iff₀ hε).mp ht
    linarith [le_abs_self C]
  have hd : 0 < (N:ℝ)^2*Real.log N := by positivity
  rw [Real.dist_eq, abs_lt]
  obtain ⟨hlo,hhi⟩ := abs_le.mp (h N (by omega))
  have hbig := mul_lt_mul_of_pos_right hεlog (sq_pos_of_pos hNpos)
  constructor
  · apply (lt_sub_iff_add_lt).mpr
    apply (lt_div_iff₀ hd).mpr
    nlinarith only [hlo,hbig]
  · apply (sub_lt_iff_lt_add).mpr
    apply (div_lt_iff₀ hd).mpr
    nlinarith only [hhi,hbig]

theorem tendsto_log_q_normalized_of_bound (C : ℝ)
    (h : ∀ N : ℕ, 1 ≤ N →
      |Real.log (q (L N).length : ℝ) - (N:ℝ)^2 / 2 * Real.log N| ≤ C*(N:ℝ)^2) :
    Tendsto (fun N : ℕ => Real.log (q (L N).length : ℝ) /
      ((N:ℝ)^2*Real.log N)) atTop (𝓝 (1/2 : ℝ)) := by
  apply tendsto_normalized_of_quadratic_error _ _ C
  intro N hN
  simpa [div_eq_mul_inv] using h N hN

end LevyBounds

end

section

namespace LevyBounds
open LevyDenSource

theorem mem_inputs_iff {p : ℕ × ℕ} {N : ℕ} :
    p ∈ fractionInputs N ↔ 0 < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ N+1 := by
  obtain ⟨k,n⟩ := p
  simp only [fractionInputs,List.mem_flatMap,List.mem_map,List.mem_range',one_mul,Prod.mk.injEq]
  constructor
  · rintro ⟨_,⟨i,hi,rfl⟩,_,⟨j,hj,rfl⟩,rfl,rfl⟩
    omega
  · rintro ⟨hk,hkn,hn⟩
    exact ⟨n,⟨n-2,by omega,by omega⟩,k,⟨k-1,by omega,by omega⟩,rfl,rfl⟩

theorem inputs_nodup (N : ℕ) : (fractionInputs N).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro n _
    apply List.Nodup.map _ (List.nodup_range')
    exact fun _ _ h => congrArg Prod.fst h
  · apply List.Pairwise.imp (l:=List.range' 2 N) (R:=(· ≠ ·)) _ (List.nodup_range')
    intro n m h
    apply List.disjoint_iff_ne.mpr
    intro a ha b hb hab
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    exact h (congrArg Prod.snd hab)

def inputSet (N : ℕ) := (fractionInputs N).toFinset

theorem mem_inputSet {p : ℕ × ℕ} {N : ℕ} :
    p ∈ inputSet N ↔ 0 < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ N+1 := by
  simp [inputSet,mem_inputs_iff]

theorem gcd_card (N d : ℕ) (hd : 0 < d) :
    ((inputSet N).filter (fun p => p.1.gcd p.2 = d)).card ≤ ((N+1)/d)^2 := by
  let I := Finset.Icc 1 ((N+1)/d)
  have hcard := Finset.card_le_card_of_injOn
    (s:=(inputSet N).filter (fun p => p.1.gcd p.2 = d)) (t:=I ×ˢ I)
    (fun p : ℕ × ℕ => (p.1/d, p.2/d))
  have hh : ∀ p ∈ (inputSet N).filter (fun p => p.1.gcd p.2 = d),
      d ∣ p.1 ∧ d ∣ p.2 := by
    intro p hp
    rw [←(Finset.mem_filter.mp hp).2]
    exact ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩
  apply le_trans (hcard ?_ ?_)
  · simp [I,Nat.card_Icc,pow_two]
  · intro p hp
    obtain ⟨hk,hkn,hn⟩ := mem_inputSet.mp (Finset.mem_filter.mp hp).1
    obtain ⟨h₁,h₂⟩ := hh p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hk h₁) hd,Nat.div_le_div_right (by omega)⟩,
      Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) h₂) hd,Nat.div_le_div_right hn⟩⟩
  · intro p hp q hq hpq
    obtain ⟨h₁,h₂⟩ := hh p hp
    obtain ⟨h₃,h₄⟩ := hh q hq
    have h := congrArg (fun z : ℕ × ℕ => (z.1*d,z.2*d)) hpq
    simpa [Nat.div_mul_cancel h₁,Nat.div_mul_cancel h₂,Nat.div_mul_cancel h₃,Nat.div_mul_cancel h₄] using h

noncomputable def logWeight (d : ℕ) : ℝ := Real.log d / (d : ℝ)^2

theorem weight_nonneg (d : ℕ) : 0 ≤ logWeight d := by
  cases d with
  | zero => simp [logWeight]
  | succ d =>
    apply div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 d)) (sq_nonneg _)

theorem weight_summable : Summable logWeight := by
  have hs := (Real.summable_nat_rpow.mpr (by norm_num : (-3/2:ℝ) < -1)).mul_left 2
  apply Summable.of_nonneg_of_le weight_nonneg _ hs
  intro n
  cases n with
  | zero => simp [logWeight,Real.zero_rpow]
  | succ n =>
    let x : ℝ := (n+1:ℕ)
    have hx : 0 < x := by dsimp [x]; positivity
    have hs := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (1/2))
    rw [Real.log_rpow hx] at hs
    change Real.log x / x^2 ≤ 2*x^(-3/2:ℝ)
    have hg : Real.log x ≤ 2*x^(1/2:ℝ) := by linarith
    have hr : x^(-3/2:ℝ) = x^(1/2:ℝ)/x^2 := by
      rw [show (-3/2:ℝ)=1/2-2 by norm_num,Real.rpow_sub hx,Real.rpow_two]
    rw [hr]
    calc _ ≤ (2*x^(1/2:ℝ))/x^2 := div_le_div_of_nonneg_right hg (sq_nonneg _)
         _ = _ := by ring

theorem gcd_log_bound (N : ℕ) :
    (∑ p ∈ inputSet N, Real.log (p.1.gcd p.2 : ℝ)) ≤
      (N+1:ℝ)^2 * ∑' d : ℕ, logWeight d := by
  let D := Finset.Icc 1 (N+1)
  have hd : ∀ p ∈ inputSet N, p.1.gcd p.2 ∈ D := by
    intro p hp
    obtain ⟨hk,hkn,hn⟩ := mem_inputSet.mp hp
    exact Finset.mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ hk, (Nat.gcd_le_right _ (by omega)).trans hn⟩
  rw [←Finset.sum_fiberwise_of_maps_to hd]
  calc _ ≤ ∑ d ∈ D, (N+1:ℝ)^2 * logWeight d := by
          apply Finset.sum_le_sum
          intro d hd
          have h1 : 0 < d := (Finset.mem_Icc.mp hd).1
          have hl : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast h1)
          let F := (inputSet N).filter (fun p => p.1.gcd p.2 = d)
          calc
            _ = ∑ _p ∈ F, Real.log (d:ℝ) := Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
            _ = F.card * Real.log (d:ℝ) := by simp
            _ ≤ ((N+1:ℝ)/d)^2 * Real.log (d:ℝ) := by
              apply mul_le_mul_of_nonneg_right _ hl
              calc (F.card:ℝ) ≤ (((N+1)/d:ℕ):ℝ)^2 := by exact_mod_cast gcd_card N d h1
                   _ ≤ _ := by gcongr; exact_mod_cast Nat.cast_div_le (α:=ℝ) (m:=N+1) (n:=d)
            _ = _ := by unfold logWeight; ring
       _ = _ := by rw [←Finset.mul_sum]
       _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          exact weight_summable.sum_le_tsum _ (fun d _ => weight_nonneg d)

theorem snd_card (N b : ℕ) : ((inputSet N).filter (fun p => p.2=b)).card ≤ b := by
  calc _ ≤ (Finset.Icc 1 b).card := by
         apply Finset.card_le_card_of_injOn Prod.fst
         · intro p hp
           obtain ⟨hm,hb⟩ := Finset.mem_filter.mp hp
           obtain ⟨hk,hkn,hn⟩ := mem_inputSet.mp hm
           exact Finset.mem_Icc.mpr ⟨hk,by omega⟩
         · intro p hp q hq hf
           exact Prod.ext hf ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
       _ = b := by simp [Nat.card_Icc]

theorem denom_gap (N : ℕ) :
    (∑ p ∈ inputSet N, (Real.log (N+1:ℝ) - Real.log (p.2:ℝ))) ≤ (N+1:ℝ)^2 := by
  let D := Finset.Icc 1 (N+1)
  have hd : ∀ p ∈ inputSet N, p.2 ∈ D := by
    intro p hp
    obtain ⟨hk,hkn,hn⟩ := mem_inputSet.mp hp
    exact Finset.mem_Icc.mpr ⟨by omega,hn⟩
  rw [← Finset.sum_fiberwise_of_maps_to hd]
  calc _ ≤ ∑ _b ∈ D, (N+1:ℝ) := by
          apply Finset.sum_le_sum
          intro b hb
          obtain ⟨hb₁,hb₂⟩ := Finset.mem_Icc.mp hb
          have hb' : 0 < (b:ℝ) := by exact_mod_cast hb₁
          have hb'' : (b:ℝ) ≤ (N+1:ℝ) := by exact_mod_cast hb₂
          have hg : 0 ≤ Real.log (N+1:ℝ) - Real.log b := sub_nonneg.mpr (Real.log_le_log hb' hb'')
          let F := (inputSet N).filter (fun p => p.2=b)
          calc _ = ∑ _p ∈ F, (Real.log (N+1:ℝ) - Real.log (b:ℝ)) :=
                    Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
               _ = F.card * (Real.log (N+1:ℝ) - Real.log (b:ℝ)) := by simp only [Finset.sum_const,nsmul_eq_mul]
               _ ≤ b * (Real.log (N+1:ℝ) - Real.log (b:ℝ)) :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast snd_card N b) hg
               _ ≤ b * ((N+1:ℝ) / b) := by
                    apply mul_le_mul_of_nonneg_left _ hb'.le
                    rw [←Real.log_div (by positivity) hb'.ne']
                    linarith [Real.log_le_sub_one_of_pos (div_pos (show (0:ℝ)<N+1 by positivity) hb')]
               _ = _ := by field_simp
       _ = _ := by simp [D,Nat.card_Icc,pow_two]; ring

theorem fractionInputs_succ (N : ℕ) : fractionInputs (N+1) =
    fractionInputs N ++ (List.range' 1 (N+1)).map (fun k => (k,N+2)) := by
  unfold fractionInputs
  rw [List.range'_concat,List.flatMap_append]
  simp [Nat.add_comm]

theorem input_count (N : ℕ) : 2*(fractionInputs N).length = N*(N+1) := by
  induction N with
  | zero => simp [fractionInputs]
  | succ N ih =>
    rw [fractionInputs_succ,List.length_append,List.length_map,List.length_range']
    nlinarith

noncomputable def errorC := 8 + 4*(∑' d : ℕ, logWeight d) + 4*Real.log 2

theorem log_q_error (N : ℕ) (hN : 1 ≤ N) :
    |Real.log (q (L N).length : ℝ) - (N:ℝ)^2/2 * Real.log N| ≤ errorC * (N:ℝ)^2 := by
  have hm : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 < (N:ℝ) := by linarith
  have hcount : 2*((fractionInputs N).length:ℝ) = (N:ℝ)*(N+1) := by exact_mod_cast input_count N
  have hc' : ((inputSet N).card:ℝ) = (fractionInputs N).length := by
    exact_mod_cast List.toFinset_card_of_nodup (inputs_nodup N)
  have hsum : logDenSum N =
      (∑ p ∈ inputSet N, Real.log (p.2:ℝ)) - ∑ p ∈ inputSet N, Real.log (p.1.gcd p.2:ℝ) := by
    rw [←Finset.sum_sub_distrib]
    exact (List.sum_toFinset _ (inputs_nodup N)).symm
  have hlogs := log_end_sandwich N
  rw [hsum] at hlogs
  obtain ⟨hlo,hhi⟩ := hlogs
  have hgap := denom_gap N
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,hc'] at hgap
  have hgcd := gcd_log_bound N
  have hl : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg hm
  have hloN : Real.log (N:ℝ) ≤ Real.log (N+1:ℝ) :=
    Real.log_le_log hpos (by linarith)
  have hhiN : Real.log (N+1:ℝ) ≤ Real.log (N:ℝ) + 1 := by
    have ht : (N+1:ℝ)/N ≤ 2 := (div_le_iff₀ hpos).mpr (by linarith)
    have hl := Real.log_le_sub_one_of_pos (div_pos (show (0:ℝ)<N+1 by positivity) hpos)
    rw [Real.log_div (by positivity) hpos.ne'] at hl
    linarith
  have hden : (∑ p ∈ inputSet N, Real.log (p.2:ℝ)) ≤
      (fractionInputs N).length * Real.log (N+1:ℝ) := by
    rw [←hc']
    simpa only [Finset.sum_const,nsmul_eq_mul] using
      Finset.sum_le_sum (s:=inputSet N) (g:=fun _ => Real.log (N+1:ℝ)) (fun p hp => by
        obtain ⟨hk,hkn,hn⟩ := mem_inputSet.mp hp
        exact Real.log_le_log (by exact_mod_cast lt_trans hk hkn) (by exact_mod_cast hn))
  have hg0 : 0 ≤ ∑ p ∈ inputSet N, Real.log (p.1.gcd p.2:ℝ) := by
    apply Finset.sum_nonneg
    intro p hp
    exact Real.log_nonneg (by exact_mod_cast Nat.gcd_pos_of_pos_left _ (mem_inputSet.mp hp).1)
  have hc0 : 0 ≤ ∑' d : ℕ, logWeight d := tsum_nonneg weight_nonneg
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hsq : (N+1:ℝ)^2 ≤ 4*(N:ℝ)^2 := by nlinarith [sq_nonneg (N-1:ℝ)]
  have hcn : ((fractionInputs N).length:ℝ) ≤ (N:ℝ)^2 := by nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr hm)]
  have hcn0 : (N:ℝ)^2/2 ≤ ((fractionInputs N).length:ℝ) := by nlinarith
  have hln := Real.log_le_sub_one_of_pos hpos
  rw [abs_le]
  constructor
  · have h₁ := mul_le_mul_of_nonneg_right hcn0 hl
    have h₂ := mul_le_mul_of_nonneg_left hloN (show (0:ℝ) ≤ (fractionInputs N).length by positivity)
    have h₃ := mul_le_mul_of_nonneg_right hsq hc0
    have h₄ := mul_nonneg (sq_nonneg (N:ℝ)) hlog2
    unfold errorC
    nlinarith
  · have hh := mul_le_mul_of_nonneg_left hhiN (show (0:ℝ) ≤ (fractionInputs N).length by positivity)
    have h₁ := mul_le_mul_of_nonneg_right hcn hlog2
    have h₂ := mul_le_mul_of_nonneg_left (show Real.log (N:ℝ) ≤ N by linarith) hpos.le
    have h₃ := mul_nonneg (sq_nonneg (N:ℝ)) hc0
    have h₄ := mul_nonneg (sq_nonneg (N:ℝ)) hlog2
    have hcL := congrArg (· * Real.log (N:ℝ)) hcount
    unfold errorC
    nlinarith

open Filter in
theorem tendsto_log_q_normalized :
    Tendsto (fun N : ℕ => Real.log (q (L N).length : ℝ) / ((N:ℝ)^2 * Real.log N))
      atTop (nhds (1/2 : ℝ)) :=
  tendsto_log_q_normalized_of_bound errorC log_q_error

end LevyBounds

end

section

namespace LevyLength
open Finset Filter LevyDenSource LevyCount
open scoped Topology

noncomputable def scale (n : ℕ) : ℝ := (n : ℝ)^2 * Real.log n

noncomputable def mainTerm (N : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 N, ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)^2) * LevyMean.mass (N/d)

private theorem square_bound (N q r : ℕ) : (triangle N q r).card ≤ N^2 := by
  calc (triangle N q r).card ≤ ((Icc 1 N) ×ˢ (Icc 1 N)).card := card_le_card (filter_subset _ _)
       _ = N^2 := by simp [Nat.card_Icc, pow_two]

theorem length_error (N : ℕ) :
    |((L N).length : ℝ) - ((N+1 : ℕ) : ℝ)^2 * mainTerm (N+1)| ≤ 6 * ((N+1 : ℕ) : ℝ)^2 := by
  have hh := nodes_area_scaled (N+1)
  rw [mobius_reindex] at hh
  change |2 * (∑ p ∈ nodes (N+1), ((triangle (N+1) p.1 p.2).card : ℝ)) -
    ((N+1 : ℕ):ℝ)^2 * mainTerm (N+1)| ≤ _ at hh
  obtain ⟨hl,hu⟩ := abs_le.mp hh
  have h₁ : ((triangle (N+1) 1 0).card : ℝ) ≤ ((N+1:ℕ):ℝ)^2 := by exact_mod_cast square_bound (N+1) 1 0
  have h₂ : ((triangle (N+1) 1 1).card : ℝ) ≤ ((N+1:ℕ):ℝ)^2 := by exact_mod_cast square_bound (N+1) 1 1
  have h₁' : 0 ≤ ((triangle (N+1) 1 0).card:ℝ) := by positivity
  have h₂' : 0 ≤ ((triangle (N+1) 1 1).card:ℝ) := by positivity
  have hs := sq_nonneg (((N+1:ℕ):ℝ))
  rw [exact_count]
  push_cast at *
  apply abs_le.mpr
  constructor <;> linarith

private theorem cast_step : Tendsto (fun n : ℕ => ((n+1 : ℕ):ℝ)/(n:ℝ)) atTop (𝓝 1) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have h := (tendsto_const_nhds (x := (1:ℝ))).div_atTop hn
  have h' := h.const_add 1
  simp only [add_zero] at h'
  apply h'.congr'
  filter_upwards [eventually_ge_atTop 1] with n hpos
  have hz : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  push_cast; field_simp

private theorem log_grows : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))

private theorem log_step : Tendsto (fun n : ℕ => Real.log (n+1:ℕ) / Real.log n) atTop (𝓝 1) := by
  have hr := (Real.continuousAt_log (by norm_num : (1:ℝ) ≠ 0)).tendsto.comp cast_step
  simp only [Real.log_one] at hr
  have h := (hr.div_atTop log_grows).const_add 1
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hN : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hz := (Real.log_pos hN).ne'
  dsimp
  rw [Real.log_div (by positivity) (by linarith)]
  field_simp; ring

theorem scale_step : Tendsto (fun n => scale (n+1) / scale n) atTop (𝓝 1) := by
  have h := (cast_step.pow 2).mul log_step
  simp only [one_pow, one_mul] at h
  apply h.congr
  intro n
  simp only [scale, div_pow, div_mul_div_comm]

private theorem scale_pos {n : ℕ} (h : 1 < n) : 0 < scale n := by
  have h' : (1:ℝ) < n := by exact_mod_cast h
  unfold scale
  exact mul_pos (by positivity) (Real.log_pos h')

private theorem normalized_at_end {c : ℝ}
    (hmodel : Tendsto (fun N => mainTerm N / Real.log N) atTop (𝓝 c))
    (herr : ∀ N : ℕ, |((L N).length : ℝ) - ((N+1:ℕ):ℝ)^2 * mainTerm (N+1)| ≤ 6 * ((N+1:ℕ):ℝ)^2) :
    Tendsto (fun N : ℕ => ((L N).length : ℝ) / scale (N+1)) atTop (𝓝 c) := by
  have hN := log_grows.comp (tendsto_add_atTop_nat 1)
  have hsmall := (tendsto_const_nhds (x := (6:ℝ))).div_atTop hN
  have hzero : Tendsto (fun N : ℕ => ((L N).length : ℝ)/scale (N+1) - mainTerm (N+1)/Real.log (N+1:ℕ)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hsmall
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 1 < n+1 := by omega
    have hsp := scale_pos hn'
    have hx : (0:ℝ) < (n+1:ℕ) := by positivity
    have hl : 0 < Real.log ((n+1:ℕ):ℝ) := Real.log_pos (by exact_mod_cast hn')
    change |((L n).length:ℝ)/scale (n+1)-mainTerm (n+1)/Real.log (n+1:ℕ)| ≤ 6 / Real.log (n+1:ℕ)
    have he : ((L n).length:ℝ)/scale (n+1)-mainTerm (n+1)/Real.log (n+1:ℕ) =
        (((L n).length:ℝ) - ((n+1:ℕ):ℝ)^2 * mainTerm (n+1))/scale (n+1) := by
      dsimp [scale]; field_simp
    rw [he,abs_div,abs_of_pos hsp,div_le_div_iff₀ hsp hl]
    unfold scale
    nlinarith [mul_le_mul_of_nonneg_right (herr n) hl.le]
  have hend := hmodel.comp (tendsto_add_atTop_nat 1)
  have h := hzero.add hend
  simpa [Function.comp_def] using h

theorem normalized {c : ℝ}
    (hmodel : Tendsto (fun N => mainTerm N / Real.log N) atTop (𝓝 c))
    (herr : ∀ N : ℕ, |((L N).length : ℝ) - ((N+1:ℕ):ℝ)^2 * mainTerm (N+1)| ≤ 6 * ((N+1:ℕ):ℝ)^2) :
    Tendsto (fun N : ℕ => ((L N).length : ℝ) / scale N) atTop (𝓝 c) := by
  have h := (normalized_at_end hmodel herr).mul scale_step
  simp only [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  field_simp [(scale_pos (by omega : 1<n+1)).ne']

theorem length_step {c : ℝ} (hc : c ≠ 0)
    (hnorm : Tendsto (fun N : ℕ => ((L N).length : ℝ) / scale N) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ => ((L (N+1)).length : ℝ) / (L N).length) atTop (𝓝 1) := by
  have h := ((hnorm.comp (tendsto_add_atTop_nat 1)).mul scale_step).div hnorm hc
  simp only [mul_one, div_self hc] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hs := (scale_pos (by omega : 1<n)).ne'
  have hs' := (scale_pos (by omega : 1<n+1)).ne'
  dsimp [Function.comp_def]
  field_simp [hs,hs']

theorem root_of_models
    (hmodel : Tendsto (fun N => mainTerm N / Real.log N) atTop (𝓝 ((6 / Real.pi^2)*Real.log 2)))
    (hnum : Tendsto (fun N : ℕ => Real.log (q (L N).length : ℝ) / scale N) atTop (𝓝 (1/2 : ℝ))) :
    Tendsto (fun n : ℕ => ((a n : ℝ)) ^ ((1 : ℝ) / n)) atTop
      (𝓝 (Real.exp (Real.pi^2/(12*Real.log 2)))) := by
  have den := normalized hmodel length_error
  have hc : (6 / Real.pi^2)*Real.log 2 ≠ 0 := by positivity
  apply LevyBounds.root_limit _ (length_step hc den)
  have h := hnum.div den hc
  have he : (1/2 : ℝ) / ((6 / Real.pi^2)*Real.log 2) = Real.pi^2/(12*Real.log 2) := by
    field_simp; ring
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  change (Real.log (q (L n).length : ℝ)/scale n)/(((L n).length : ℝ)/scale n) = _
  field_simp [(scale_pos (by omega : 1<n)).ne']

end LevyLength

end

namespace LevyNumerator
open Filter LevyBounds
open scoped Topology
namespace Num
export OMA.S_oeis_a391714 (cfList prefixList c hp a levy)
end Num
namespace Den
export LevyDenSource (cfList L c q a)
end Den

private theorem cf_eq (a b : ℕ) : Num.cfList a b = Den.cfList a b := by
  rw [Num.cfList, Den.cfList]
  split
  · rfl
  · congr 1
    exact cf_eq (b % a) a
termination_by a
decreasing_by apply Nat.mod_lt; omega

private theorem row_eq (n : ℕ) : ((List.range' 1 (n-1)).flatMap fun k => Num.cfList k n) = row n := by
  simp [row, cf_eq]

private theorem prefix_eq (n : ℕ) : Num.prefixList n = Den.L n := by
  unfold Num.prefixList
  simp_rw [row_eq]
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [show n+1+2 = (n+2)+1 by omega, List.range_succ, List.flatMap_append, L_succ, ih]
    simp

private theorem digit_eq (n : ℕ) : Num.c (n+1) = Den.c (n+1) := by
  have hx : n < (Den.L (n+1)).length := (Nat.lt_succ_self n).trans_le (length_bound _)
  rw [Num.c, prefix_eq, Nat.add_sub_cancel, List.getD_eq_getElem _ _ hx, ← c_at _ _ hx]

private theorem num_succ (n : ℕ) : Num.a (n+2) = Den.c (n+2)*Num.a (n+1)+Num.a n := by
  rw [Num.a, Num.hp, digit_eq]
  rfl

private theorem compare (n : ℕ) : Num.a (n+1) ≤ Den.q (n+1) ∧ Den.q (n+1) ≤ 3*Num.a (n+1) := by
  induction n using Nat.twoStepInduction with
  | zero => decide +kernel
  | one => decide +kernel
  | more n h₀ h₁ =>
    rw [num_succ (n+1), show n+2+1=n+1+2 by omega, Den.q]
    obtain ⟨h₀l,h₀u⟩ := h₀
    obtain ⟨h₁l,h₁u⟩ := h₁
    exact ⟨Nat.add_le_add (Nat.mul_le_mul_left _ h₁l) h₀l, by
      have h := Nat.add_le_add (Nat.mul_le_mul_left (Den.c (n+1+2)) h₁u) h₀u
      nlinarith only [h]⟩

theorem numerator_of_denominator
    (hd : Tendsto (fun n : ℕ => ((Den.a n : ℝ)) ^ ((1 : ℝ) / n)) atTop (𝓝 Num.levy)) :
    Tendsto (fun n : ℕ => ((Num.a n : ℝ)) ^ ((1 : ℝ) / n)) atTop (𝓝 Num.levy) := by
  have hrecip := (tendsto_const_nhds (x := (1:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have hthree : Tendsto (fun n : ℕ => (3:ℝ)^((1:ℝ)/n)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (3:ℝ))).rpow hrecip (Or.inl (by norm_num))
  have lo := hd.div hthree (by norm_num)
  rw [div_one] at lo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hd
  · filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    have hc : (Den.a (j+1) : ℝ) ≤ 3 * (Num.a (j+1):ℝ) := by exact_mod_cast (compare j).2
    change (Den.a (j+1):ℝ)^((1:ℝ)/(j+1:ℕ))/(3:ℝ)^((1:ℝ)/(j+1:ℕ)) ≤ _
    apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_comm, ← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hc (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    exact_mod_cast (compare j).1

end LevyNumerator

theorem OMA.solution : type_of% @OMA.S_oeis_a391714.main :=
  LevyNumerator.numerator_of_denominator
    (LevyLength.root_of_models LevyMean.weighted_limit LevyBounds.tendsto_log_q_normalized)
