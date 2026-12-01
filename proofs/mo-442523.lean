import OMAStatements.S_mo_442523

/-! Monomial coefficient bounds for all Lipschitz functions. The exponential obstruction is related to the earlier restricted-power theorem of L. N. Trefethen (2022), DOI 10.1007/s44007-022-00039-6. -/

section
open Finset Polynomial Real
open scoped Polynomial fwdDiff

noncomputable section
namespace FelixApprox

def coeffNorm (p : ℝ[X]) : ℝ := ∑ j ∈ range (p.natDegree+1), |p.coeff j|

lemma high_tail (p : ℝ[X]) (k : ℕ) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    |p.eval x - ∑ j ∈ range k, p.coeff j * x^j| ≤ coeffNorm p * (1/2:ℝ)^k := by
  let N := max k (p.natDegree+1)
  have hN : p.natDegree < N := lt_of_lt_of_le (by omega) (le_max_right _ _)
  have hk : k≤N := le_max_left _ _
  rw [p.eval_eq_sum_range' hN, ←sum_Ico_eq_sub _ hk]
  calc
    _ ≤ ∑ j ∈ Ico k N, |p.coeff j * x^j| := abs_sum_le_sum_abs ..
    _ ≤ ∑ j ∈ Ico k N, |p.coeff j| * (1/2:ℝ)^k := by
      apply sum_le_sum
      intro j hj
      rw [abs_mul,abs_pow,abs_of_nonneg hx]
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hx hx' j).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_Ico.mp hj).1)) (abs_nonneg _)
    _ ≤ ∑ j ∈ range N, |p.coeff j| * (1/2:ℝ)^k :=
      sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.mpr (mem_Ico.mp hj).2)
        (fun _ _ _ => by positivity)
    _ = _ := by
      rw [←sum_mul,coeffNorm]
      congr 1
      symm
      apply sum_subset_zero_on_sdiff
      · exact range_mono (le_max_right _ _)
      · intro i hi
        have hdeg : p.natDegree < i := by
          have := (mem_sdiff.mp hi).2
          simp only [mem_range,not_lt] at this
          omega
        simp [coeff_eq_zero_of_natDegree_lt hdeg]
      · simp

lemma diff_bound (n : ℕ) (f g : ℝ → ℝ) (x M : ℝ)
    (hg : ∀ j : ℕ, j≤n → |f (x+j) - g (x+j)| ≤ M) :
    |(fwdDiff 1)^[n] f x - (fwdDiff 1)^[n] g x| ≤ (2:ℝ)^n*M := by
  induction n generalizing x with
  | zero => simpa using hg 0 (by omega)
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',fwdDiff,fwdDiff]
    have h1 := ih (x+1) (fun j hj => by
      simpa [Nat.cast_succ,add_assoc,add_comm,add_left_comm] using hg (j+1) (by omega))
    have h0 := ih x (fun j hj => hg j (by omega))
    have ht := add_le_add h1 h0
    calc
      _ = |((fwdDiff 1)^[n] f (x+1) - (fwdDiff 1)^[n] g (x+1)) +
        -((fwdDiff 1)^[n] f x - (fwdDiff 1)^[n] g x)| := by congr 1; ring
      _ ≤ _ := (abs_add_le ..).trans (by rw [abs_neg,pow_succ]; linarith)

def wave (x : ℝ) : ℝ := Real.cos (Real.pi*x)

lemma diff_wave (n : ℕ) (x : ℝ) : (fwdDiff 1)^[n] wave x = (-2:ℝ)^n * wave x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', fwdDiff, ih, ih, pow_succ]
    simp [wave, mul_add, Real.cos_add_pi]
    ring

def hard (k : ℕ) (x : ℝ) : ℝ := Real.cos ((2*Real.pi*k)*x)/(2*Real.pi*k)

lemma hard_bound {k : ℕ} (hk : 1 ≤ k) (x : ℝ) : |hard k x| ≤ 1 := by
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  have ha : (1:ℝ) ≤ 2*Real.pi*k := by nlinarith [Real.pi_gt_three, mul_nonneg (sub_nonneg.mpr h) Real.pi_pos.le]
  rw [hard,abs_div,abs_of_pos (by linarith : 0<2*Real.pi*k),div_le_iff₀ (by linarith)]
  simpa using (Real.abs_cos_le_one _).trans ha

lemma hard_lip {k : ℕ} (hk : 1 ≤ k) (x y : ℝ) : |hard k x - hard k y| ≤ |x-y| := by
  have hp : 0<2*Real.pi*(k:ℝ) := by positivity
  rw [hard, hard, ←sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  calc
    _ ≤ _ := Real.abs_cos_sub_cos_le _ _
    _ = _ := by rw [←mul_sub, abs_mul, abs_of_pos hp, mul_comm]

lemma hard_lower {k : ℕ} (hk : 1≤k) (p : ℝ[X])
    (hp : ∀ x ∈ Set.Icc (0:ℝ) 1, |p.eval x - hard k x| ≤ 1/(4*Real.pi*k)) :
    (2:ℝ)^k/(4*Real.pi*k) ≤ coeffNorm p := by
  let h : ℝ := 1/(2*k)
  let b : ℝ := 1/(2*Real.pi*k)
  let low (x : ℝ) := ∑ j ∈ range k, (p.coeff j*h^j)*x^j
  have hbound (j : ℕ) (hj : j≤k) : 0 ≤ h*j ∧ h*j ≤ 1/2 := by
    have hj' : (j:ℝ)≤k := by exact_mod_cast hj
    dsimp [h]; constructor
    · positivity
    · have hk' : 0<(k:ℝ) := by positivity
      field_simp
      linarith
  have hhard (j : ℕ) : hard k (h*j) = b*wave j := by
    simp only [hard,h,b,wave]
    field_simp
  have hnear (j : ℕ) (hj : j≤k) :
      |low j-b*wave j| ≤ 1/(4*Real.pi*k)+coeffNorm p*(1/2:ℝ)^k := by
    have ht := high_tail p k (h*j) (hbound j hj).1 (hbound j hj).2
    have hsum : low j = ∑ i ∈ range k, p.coeff i * (h*j)^i := by
      simp [low,mul_pow,mul_assoc]
    rw [hsum,←hhard]
    have hiff := hp (h*j) ⟨(hbound j hj).1,(hbound j hj).2.trans (by norm_num)⟩
    rw [abs_sub_comm] at ht
    exact (abs_sub_le _ (p.eval (h*j)) _).trans (by linarith)
  have hdiff := diff_bound k low (b • wave) 0 _ (fun j hj => by simpa using hnear j hj)
  have hzero : (fwdDiff (1:ℝ))^[k] low = 0 := fwdDiff_iter_sum_mul_pow_eq_zero _
  rw [hzero, Pi.zero_apply, zero_sub,abs_neg,fwdDiff_iter_const_smul,Pi.smul_apply,
    smul_eq_mul,diff_wave] at hdiff
  have hb : 0<b := by dsimp [b]; positivity
  simp [wave,abs_mul, abs_of_pos hb,abs_pow] at hdiff
  have hh : (2:ℝ)^k * (1/2:ℝ)^k = 1 := by rw [←mul_pow]; norm_num
  dsimp [b] at hdiff
  have hpos : 0<4*Real.pi*(k:ℝ) := by positivity
  rw [div_le_iff₀ hpos]
  field_simp at hdiff
  nlinarith [congrArg (fun x : ℝ => x * (4*Real.pi*k) * coeffNorm p) hh]

end FelixApprox
end

section
open Finset Real Complex Polynomial
open scoped ComplexConjugate

noncomputable section
namespace FelixApprox

def u (t : ℝ) : ℂ := ⟨1-t^2,t⟩
def S (m : ℕ) (t : ℝ) : ℂ := (∑ j ∈ range m, u t ^ j)/(m:ℂ)
def K (m : ℕ) (t : ℝ) : ℝ := ‖S m t‖^4

lemma unorm {t : ℝ} (ht : |t|≤1) : ‖u t‖ ≤ 1 := by
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one,←Complex.normSq_eq_norm_sq]
  simp only [u,Complex.normSq_apply]
  have hs : t^2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg t) ht 2
  nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hs)]
lemma u_close {t : ℝ} (ht : |t|≤1) : ‖u t - 1‖ ≤ 2*|t| := by
  rw [←sq_le_sq₀ (norm_nonneg _) (by positivity : 0≤2*|t|),←Complex.normSq_eq_norm_sq]
  simp [u,Complex.normSq_apply, mul_pow, sq_abs]
  have hs : t^2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg t) ht 2
  nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hs)]
lemma t_le_u (t : ℝ) : |t| ≤ ‖u t - 1‖ := by
  simpa [u] using Complex.abs_im_le_norm (u t - 1)
lemma S_le_one {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : |t|≤1) : ‖S m t‖≤1 := by
  rw [S,norm_div,Complex.norm_natCast,div_le_one (by positivity)]
  calc
    _ ≤ ∑ j ∈ range m, ‖u t^j‖ := norm_sum_le ..
    _ ≤ ∑ _j ∈ range m, (1:ℝ) := sum_le_sum (fun j _ => by
      simpa only [norm_pow] using pow_le_one₀ (norm_nonneg _) (unorm ht))
    _ = _ := by simp
lemma S_tail {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : |t|≤1) (ht' : 0 < |t|) :
    ‖S m t‖ ≤ 2/((m:ℝ)*|t|) := by
  have hprod : ‖∑ j ∈ range m, u t^j‖ * |t| ≤ 2 := calc
    _ ≤ ‖∑ j ∈ range m, u t^j‖ * ‖u t-1‖ := mul_le_mul_of_nonneg_left (t_le_u _) (norm_nonneg _)
    _ = _ := by rw [←norm_mul,geom_sum_mul]
    ‖u t^m-1‖ ≤ ‖u t‖^m + 1 := by simpa using norm_sub_le (u t^m) 1
    _ ≤ 2 := by linarith [pow_le_one₀ (norm_nonneg _) (unorm ht) (n:=m)]
  rw [S,norm_div,Complex.norm_natCast,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hprod (by positivity : 0≤(m:ℝ))]
lemma near_pow {t : ℝ} (ht : |t|≤1) (j : ℕ) : ‖u t^j-1‖ ≤ (j:ℝ)*(2*|t|) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ht' := u_close ht
    calc
      ‖u t^(j+1)-1‖ = ‖u t^j*(u t-1) + (u t^j-1)‖ := by congr 1;ring
      _ ≤ ‖u t‖^j*‖u t-1‖ + ‖u t^j-1‖ := by simpa using norm_add_le (u t^j*(u t-1)) (u t^j-1)
      _ ≤ _ := by
        have hnorm := mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) (unorm ht) (n:=j)) (norm_nonneg (u t-1))
        push_cast
        linarith
lemma K_lower {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : |t| ≤ 1/(4*m)) : 1/16 ≤ K m t := by
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have ht' : |t| ≤ 1 := ht.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have he : S m t -1 = (∑ j ∈ range m, (u t^j-1))/(m:ℂ) := by
    rw [Finset.sum_sub_distrib,S]; simp only [sum_const,card_range,nsmul_eq_mul,mul_one]; field_simp [show (m:ℂ) ≠ 0 by exact_mod_cast hm.ne']
  have hsn : ‖S m t-1‖ ≤ 1/2 := by
    rw [he,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
    calc
      _ ≤ ∑ j ∈ range m, ‖u t^j-1‖ := norm_sum_le ..
      _ ≤ ∑ _j ∈ range m, (1/2:ℝ) := by
        apply sum_le_sum
        intro j hj
        have hjm : (j:ℝ) ≤ m := by exact_mod_cast (mem_range.mp hj).le
        apply (near_pow ht' j).trans
        have ht'' := (le_div_iff₀ (by positivity)).mp ht
        nlinarith [mul_le_mul_of_nonneg_right hjm (abs_nonneg t)]
      _ = _ := by simp;ring
  have hsn' : 1/2 ≤ ‖S m t‖ := by
    have := norm_sub_norm_le (1:ℂ) (S m t)
    rw [norm_one, norm_sub_rev] at this
    linarith
  exact (by norm_num : (1:ℝ)/16=(1/2:ℝ)^4) ▸ pow_le_pow_left₀ (by norm_num) hsn' 4

end FelixApprox
end

section
open Set Real
noncomputable section
namespace FelixApprox

def clamp (x : ℝ) := max 0 (min 1 x)
def cutoff (x : ℝ) := max 0 (min 1 (min (x+1) (2-x)))

lemma clamp_mem (x : ℝ) : clamp x ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left .., max_le (by norm_num) (min_le_left ..)⟩
lemma cutoff_mem (x : ℝ) : cutoff x ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left .., max_le (by norm_num) (min_le_left ..)⟩
lemma clamp_lip (x y : ℝ) : |clamp x-clamp y|≤|x-y| := by
  apply (abs_max_sub_max_le_max ..).trans
  apply max_le
  · simp
  · simpa using abs_min_sub_min_le_max (1:ℝ) x 1 y
lemma cutoff_lip (x y : ℝ) : |cutoff x-cutoff y|≤|x-y| := by
  apply (abs_max_sub_max_le_max ..).trans
  apply max_le
  · simp
  · apply (abs_min_sub_min_le_max ..).trans
    apply max_le
    · simp
    · apply (abs_min_sub_min_le_max ..).trans
      rw [show (x+1)-(y+1) = x-y by ring,show (2-x)-(2-y)=-(x-y) by ring,abs_neg,max_self]

lemma exists_extension (f : ℝ → ℝ) {N L : ℝ} (hN : 0≤N) (hL : 0≤L)
    (hb : ∀ x ∈ Icc (0:ℝ) 1, |f x|≤N)
    (hlip : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |f x-f y|≤L*|x-y|) :
    ∃ e : ℝ→ℝ, Continuous e ∧ (∀ x, |e x|≤N) ∧
    (∀ x y, |e x-e y|≤(L+N)*|x-y|) ∧
    (∀ x ∈ Icc (0:ℝ) 1, e x=f x) ∧ (∀ x, x ≤ -1 ∨ 2 ≤ x → e x=0) := by
  let e := fun x => cutoff x * f (clamp x)
  have h : ∀ x y, |e x-e y| ≤ (L+N)*|x-y| := by
    intro x y
    have e' : e x-e y = cutoff x*(f (clamp x)-f (clamp y)) +
      (cutoff x-cutoff y)*f (clamp y) := by dsimp [e];ring
    rw [e']
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul, abs_of_nonneg (cutoff_mem x).1,add_mul]
    apply add_le_add
    · calc _ ≤ 1*(L*|x-y|) := mul_le_mul (cutoff_mem x).2
              ((hlip _ (clamp_mem x) _ (clamp_mem y)).trans (mul_le_mul_of_nonneg_left (clamp_lip x y) hL))
              (abs_nonneg _) zero_le_one
           _ = _ := one_mul _
    · simpa [mul_comm] using mul_le_mul (cutoff_lip x y) (hb _ (clamp_mem y))
        (abs_nonneg _) (abs_nonneg _)
  refine ⟨e,(LipschitzWith.of_dist_le_mul (K:=⟨L+N,by positivity⟩) (fun x y => ?_)).continuous,
    ?_,h,?_,?_⟩
  · change |e x - e y| ≤ (L+N) * |x-y|; exact h x y
  · intro x
    simpa only [e,abs_mul,abs_of_nonneg (cutoff_mem x).1,one_mul] using
      mul_le_mul (cutoff_mem x).2 (hb _ (clamp_mem x)) (abs_nonneg _) zero_le_one
  · intro x hx
    have hmin : 1 ≤ min (x+1) (2-x) := le_min (by linarith [hx.1]) (by linarith [hx.2])
    simp [e,cutoff,clamp,min_eq_left hmin,min_eq_right hx.2,max_eq_right hx.1]
  · intro x hx
    have hmin : min 1 (min (x+1) (2-x)) ≤ 0 := by
      rcases hx with h|h
      · exact (min_le_right ..).trans ((min_le_left ..).trans (by linarith))
      · exact (min_le_right ..).trans ((min_le_right ..).trans (by linarith))
    simp [e,cutoff,max_eq_left hmin]

end FelixApprox
end

section
open Real Finset Filter MeasureTheory Set
open scoped Interval
noncomputable section
namespace FelixApprox

lemma continuous_K (m : ℕ) : Continuous (K m) := by
  have eu : u = fun t : ℝ => (1-(t:ℂ)^2) + (t:ℂ)*Complex.I := by
    funext t; apply Complex.ext <;> simp [u, pow_two]
  have hu : Continuous u := by rw [eu]; fun_prop
  unfold K S
  fun_prop

lemma K_nonneg (m : ℕ) (t : ℝ) : 0 ≤ K m t := by unfold K; positivity

def mass (m : ℕ) : ℝ := ∫ t in -1..1, K m t

lemma mass_lower {m : ℕ} (hm : 0 < m) : 1/(32*(m:ℝ)) ≤ mass m := by
  let d := 1/(4*(m:ℝ))
  have hd : 0 < d := by dsimp [d]; positivity
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hd' : d ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  calc
    _ = ∫ _t : ℝ in -d..d, (1/16:ℝ) := by simp [d];ring
    _ ≤ ∫ t in -d..d, K m t := intervalIntegral.integral_mono_on (by linarith)
      intervalIntegrable_const ((continuous_K m).intervalIntegrable _ _) (fun t ht =>
        K_lower hm (abs_le.mpr ht))
    _ ≤ _ := intervalIntegral.integral_mono_interval (by linarith) (by linarith) hd'
      (ae_of_all _ fun _ => K_nonneg ..) ((continuous_K m).intervalIntegrable _ _)

lemma K_even (m : ℕ) (t : ℝ) : K m (-t) = K m t := by
  have hu : u (-t) = star (u t) := by apply Complex.ext <;> simp [u]
  have hs : S m (-t) = star (S m t) := by simp [S,hu]
  simp [K, hs]

lemma moment_upper {m : ℕ} (hm : 2 ≤ m) :
    (∫ t in -1..1, |t| * K m t) ≤ 16/(m:ℝ)^2 := by
  let d := 2/(m:ℝ)
  have hm' : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hm0 : 0 < m := by omega
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hc : Continuous (fun t : ℝ => |t| * K m t) := continuous_abs.mul (continuous_K m)
  have hleft : (∫ t in -1..0, |t| * K m t) = (∫ t in 0..1, |t| * K m t) := by
    have e := intervalIntegral.integral_comp_neg (a:=0) (b:=1) (fun t : ℝ => |t| * K m t)
    simpa [K_even] using e.symm
  have hsmall : (∫ t in 0..d, |t| * K m t) ≤ d^2/2 := by
    calc
      _ ≤ ∫ t in 0..d, t := intervalIntegral.integral_mono_on hd.le (hc.intervalIntegrable _ _)
        (continuous_id.intervalIntegrable _ _) (fun t ht => by
          rw [abs_of_nonneg ht.1]
          exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) (S_le_one hm0
            (by rw [abs_of_nonneg ht.1]; exact ht.2.trans hd1)) (n:=4)) ht.1).trans_eq (mul_one _))
      _ = _ := by simp [integral_id]
  have hi : IntervalIntegrable (fun t : ℝ => d^3/t^2) volume d 1 :=
    (continuousOn_const.div (continuous_id.pow 2).continuousOn (fun t ht => by
      rw [uIcc_of_le hd1] at ht
      exact pow_ne_zero _ (hd.trans_le ht.1).ne')).intervalIntegrable
  have hlarge : (∫ t in d..1, |t| * K m t) ≤ d^2 := by
    calc
      _ ≤ ∫ t in d..1, d^3/t^2 := intervalIntegral.integral_mono_on hd1 (hc.intervalIntegrable _ _) hi
        (fun t ht => by
          have ht0 := hd.trans_le ht.1
          have hst := S_tail hm0 (by rw [abs_of_pos ht0]; exact ht.2) (by rw [abs_of_pos ht0]; exact ht0)
          rw [abs_of_pos ht0] at hst ⊢
          have he : 2/((m:ℝ)*t) = d/t := by dsimp [d];ring
          rw [he] at hst
          have h1 : d/t ≤ 1 := (div_le_one ht0).mpr ht.1
          have hpow := (pow_le_pow_left₀ (norm_nonneg _) hst 4).trans
            (pow_le_pow_of_le_one (by positivity) h1 (show 3≤4 by decide))
          calc
            _ ≤ t*(d/t)^3 := mul_le_mul_of_nonneg_left hpow ht0.le
            _ = _ := by field_simp)
      _ = -d^3/1 - (-d^3/d) := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        · intro x hx
          rw [uIcc_of_le hd1] at hx
          have hx0 := (hd.trans_le hx.1).ne'
          have hh := (hasDerivAt_const x (-d^3)).div (hasDerivAt_id x) hx0
          have heq : (0*x-(-d^3)*1)/x^2=d^3/x^2 := by ring
          simpa only [heq, id_eq, Pi.div_def] using hh
        · exact hi
      _ ≤ _ := by field_simp; nlinarith [sq_nonneg d]
  rw [←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    (b:=0),hleft]
  rw [←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    (b:=d) (a:=0) (c:=1)]
  dsimp [d] at hlarge hsmall ⊢
  ring_nf at hsmall hlarge ⊢
  linarith [sq_nonneg ((m:ℝ)⁻¹)]

end FelixApprox
end

section
open Real Finset Filter MeasureTheory Set
open scoped Interval
noncomputable section
namespace FelixApprox

lemma convolution_eq {m : ℕ} {e : ℝ → ℝ} (he : Continuous e)
    (hs : ∀ x, x ≤ -1 ∨ 2 ≤ x → e x=0) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (∫ s in (-1:ℝ)..2, e s*K m ((x-s)/2)) =
      2* ∫ t in (-1:ℝ)..1, e (x-2*t)*K m t := by
  let g := fun s => e s*K m ((x-s)/2)
  have hg : Continuous g := he.mul ((continuous_K m).comp (by fun_prop))
  have hL : (∫ s in (x-2)..(-1:ℝ), g s) = 0 := by
    apply intervalIntegral.integral_zero_ae
    filter_upwards with t ht
    rw [uIoc_of_le (by linarith [hx.2])] at ht
    simp [g,hs _ (.inl ht.2)]
  have hR : (∫ s in (2:ℝ)..(x+2), g s) = 0 := by
    apply intervalIntegral.integral_zero_ae
    filter_upwards with t ht
    rw [uIoc_of_le (by linarith [hx.1])] at ht
    simp [g,hs _ (.inr ht.1.le)]
  have hraw : (∫ s in (-1:ℝ)..2, g s) = ∫ s in x-2..x+2, g s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (a:=x-2) (b:=2) (c:=x+2) (hg.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _), ← intervalIntegral.integral_add_adjacent_intervals (a:=x-2) (b:=-1) (c:=2)
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _),hR,hL,zero_add,add_zero]
  have hcu := intervalIntegral.smul_integral_comp_mul_add (a:=(-1:ℝ)) (b:=1) g (-2) x
  simp only [smul_eq_mul] at hcu
  have ez : (fun t => g (-2*t+x)) = fun t => e (x-2*t)*K m t := by
    funext t
    simp only [g,show -2*t+x=x-2*t by ring,show (x-(x-2*t))/2=t by ring]
  rw [ez, show -2*(-1)+x=x+2 by ring,show -2*1+x=x-2 by ring,
    intervalIntegral.integral_symm (a:=x-2) (b:=x+2)] at hcu
  change (∫ s in (-1:ℝ)..2,g s) = _
  linarith

lemma convolution_error {m : ℕ} (hm : 2 ≤ m) {e : ℝ → ℝ} (he : Continuous e) {L : ℝ}
    (hL : 0≤L) (hlip : ∀ x y, |e x-e y|≤L*|x-y|)
    (hs : ∀ x, x ≤ -1 ∨ 2 ≤ x → e x=0) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |(∫ s in (-1:ℝ)..2, e s*K m ((x-s)/2))/(2*mass m)-e x| ≤ 1024*L/m := by
  have hm0 : 0 < m := by omega
  have hmass := mass_lower hm0
  have hpos : 0 < mass m := lt_of_lt_of_le (by positivity) hmass
  have he' : Continuous (fun t : ℝ => e (x-2*t)) := he.comp (by fun_prop)
  let F := fun t => e (x-2*t)*K m t
  let G := fun t => e x*K m t
  have hF : Continuous F := he'.mul (continuous_K m)
  have hG : Continuous G := continuous_const.mul (continuous_K m)
  have hGint : (∫ t in (-1:ℝ)..1, G t)=e x*mass m :=
    intervalIntegral.integral_const_mul .. 
  rw [convolution_eq he hs hx]
  change |2*(∫ t in (-1:ℝ)..1,F t)/(2*mass m)-e x| ≤ _
  rw [show 2*(∫ t in (-1:ℝ)..1,F t)/(2*mass m)-e x =
      ((∫ t in (-1:ℝ)..1,F t) - e x*mass m)/(mass m) by field_simp]
  rw [abs_div,abs_of_pos hpos,div_le_iff₀ hpos,←hGint,
    ←intervalIntegral.integral_sub (hF.intervalIntegrable _ _) (hG.intervalIntegrable _ _)]
  calc
    _ ≤ ∫ t in (-1:ℝ)..1, |F t-G t| := intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ t in (-1:ℝ)..1, (2*L)*(|t| *K m t) := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        ((hF.sub hG).abs.intervalIntegrable _ _)
        ((continuous_const.mul (continuous_abs.mul (continuous_K m))).intervalIntegrable _ _)
      intro t _
      change |e (x-2*t)*K m t - e x * K m t| ≤ (2*L)*(|t| * K m t)
      rw [←sub_mul, abs_mul, abs_of_nonneg (K_nonneg ..)]
      have h := hlip (x-2*t) x
      rw [show (x-2*t)-x=-(2*t) by ring, abs_neg,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))] at h
      simpa only [mul_assoc,mul_left_comm,mul_comm] using mul_le_mul_of_nonneg_right h (K_nonneg m t)
    _ = 2*L*(∫ t in (-1:ℝ)..1, |t| *K m t) := intervalIntegral.integral_const_mul ..
    _ ≤ 2*L*(16/(m:ℝ)^2) := mul_le_mul_of_nonneg_left (moment_upper hm) (by positivity)
    _ ≤ _ := by
      calc
        _ = (1024*L/(m:ℝ)) * (1/(32*(m:ℝ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by positivity)

end FelixApprox
end

section
open Polynomial Finset Complex Real MeasureTheory Set
open scoped ComplexConjugate
noncomputable section
namespace FelixApprox

def shifted (s : ℝ) : ℂ[X] := (X-C (s:ℂ))*C (1/2)
def quad (a : ℂ) (s : ℝ) : ℂ[X] := 1-(shifted s)^2 + C a * shifted s
def polyS (m : ℕ) (a : ℂ) (s : ℝ) : ℂ[X] := C ((m:ℂ)⁻¹) * ∑ j∈Finset.range m, (quad a s)^j
def polyK (m : ℕ) (s : ℝ) : ℂ[X] := (polyS m I s * polyS m (-I) s)^2

lemma shifted_eval (z : ℂ) (s : ℝ) : (shifted s).eval z=(z-s)/2 := by simp [shifted];ring
lemma quad_eval (a z : ℂ) (s : ℝ) : (quad a s).eval z=1-((z-s)/2)^2+a*((z-s)/2) := by
  simp [quad,shifted_eval]
lemma eval_polyS (m : ℕ) (a z : ℂ) (s : ℝ) :
    (polyS m a s).eval z = (∑ j∈Finset.range m,((quad a s).eval z)^j)/(m:ℂ) := by
  simp [polyS,div_eq_inv_mul,Polynomial.eval_finsetSum]

lemma eval_polyK_real (m : ℕ) (s x : ℝ) : (polyK m s).eval (x:ℂ) = (K m ((x-s)/2):ℂ) := by
  let t := (x-s)/2
  have hu : (quad I s).eval (x:ℂ)=u t := by
    rw [quad_eval]
    apply Complex.ext <;> simp [u,t,Complex.div_ofNat_re,Complex.div_ofNat_im, pow_two]
  have hv : (quad (-I) s).eval (x:ℂ)=conj (u t) := by
    rw [quad_eval]
    apply Complex.ext <;> simp [u,t,Complex.div_ofNat_re,Complex.div_ofNat_im,pow_two]
  have h1 : (polyS m I s).eval (x:ℂ)=S m t := by simp only [eval_polyS,hu,S]
  have h2 : (polyS m (-I) s).eval (x:ℂ)=conj (S m t) := by simp [eval_polyS,hv,S]
  simp only [polyK,eval_pow,eval_mul,h1,h2,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  change ((‖S m t‖ ^ 2 : ℝ):ℂ)^2= ((‖S m t‖^4:ℝ):ℂ)
  push_cast;ring

lemma polyK_degree (m : ℕ) (s : ℝ) : (polyK m s).natDegree ≤ 8*m := by
  have ht : (shifted s).natDegree≤1 := by unfold shifted; compute_degree
  have hq (a) : (quad a s).natDegree≤2 := by
    unfold quad
    apply (natDegree_add_le _ _).trans (max_le _ _)
    · apply (natDegree_sub_le _ _).trans (max_le (by simp) _)
      exact (natDegree_pow_le).trans (by omega)
    · exact natDegree_mul_le.trans (by simp;omega)
  have hs (a) : (polyS m a s).natDegree≤2*m := by
    unfold polyS
    apply natDegree_mul_le.trans
    simp only [natDegree_C,zero_add]
    apply natDegree_sum_le_of_forall_le
    intro j hj
    exact natDegree_pow_le.trans (by have := hq a;have := Finset.mem_range.mp hj;nlinarith)
  unfold polyK
  exact natDegree_pow_le.trans (by have h := natDegree_mul_le (p:=polyS m I s) (q:=polyS m (-I) s);have := hs I;have := hs (-I);omega)

lemma polyK_unit_bound {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : s∈Icc (-1:ℝ) 2) {z : ℂ} (hz : ‖z‖=1) :
    ‖(polyK m s).eval z‖≤(5:ℝ)^(4*m) := by
  have hsn : |s| ≤ 2 := abs_le.mpr ⟨by linarith [hs.1],hs.2⟩
  let t := (z-(s:ℂ))/2
  have ht : ‖t‖ ≤ 3/2 := by
    dsimp [t]
    rw [norm_div,Complex.norm_ofNat]
    have h := norm_sub_le z (s:ℂ);rw [hz,Complex.norm_real,Real.norm_eq_abs] at h
    linarith
  have hq (a : ℂ) (ha : ‖a‖=1) : ‖(quad a s).eval z‖≤5 := by
    rw [quad_eval]
    change ‖1-t^2+a*t‖≤5
    calc
      _ ≤ ‖1-t^2‖ + ‖a*t‖ := norm_add_le ..
      _ ≤ (‖(1:ℂ)‖+‖t^2‖)+‖a*t‖ := by gcongr; exact norm_sub_le ..
      _ ≤ _ := by rw [norm_one,norm_pow,norm_mul,ha,one_mul]; nlinarith [sq_nonneg (‖t‖-3/2), mul_nonneg (sub_nonneg.mpr ht) (show 0≤3/2+‖t‖ by positivity)]
  have hS (a : ℂ) (ha : ‖a‖=1) : ‖(polyS m a s).eval z‖≤(5:ℝ)^m := by
    rw [eval_polyS,norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast hm : (0:ℝ) < m)]
    calc
      _ ≤ ∑ j∈Finset.range m, ‖((quad a s).eval z)^j‖ := norm_sum_le ..
      _ ≤ ∑ _j∈Finset.range m, (5:ℝ)^m := by
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_pow]
        exact (pow_le_pow_left₀ (norm_nonneg _) (hq a ha) _).trans (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hj).le)
      _ = _ := by simp [mul_comm]
  simp only [polyK,eval_pow,eval_mul,norm_pow,norm_mul]
  calc
    _ ≤ ((5:ℝ)^m * 5^m)^2 := by gcongr <;> apply hS <;> simp
    _ = _ := by rw [←pow_add,←pow_mul];congr 1;omega

lemma polyK_coeff_bound {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : s∈Icc (-1:ℝ) 2) (j : ℕ) :
    ‖(polyK m s).coeff j‖≤(5:ℝ)^(4*m) := by
  let p := polyK m s
  change ‖p.coeff j‖≤_
  by_cases hj : j∈p.support
  · have h1 := Finset.single_le_sum (f:=fun i => ‖p.coeff i‖^2) (fun i _ => sq_nonneg _) hj
    rw [p.sum_sq_norm_coeff_eq_circleAverage] at h1
    have h2 : circleAverage (fun z => ‖p.eval z‖^2) 0 1 ≤ ((5:ℝ)^(4*m))^2 := by
      apply circleAverage_mono_on_of_le_circle
      · exact (p.continuous.norm.pow 2).continuousOn.circleIntegrable'
      · intro z hz
        exact pow_le_pow_left₀ (norm_nonneg _) (polyK_unit_bound hm hs (by simpa using hz)) _
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (h1.trans h2)
  · simp [notMem_support_iff.mp hj]

end FelixApprox
end

section
open Polynomial Finset Complex Real MeasureTheory Set
open scoped Interval
noncomputable section
namespace FelixApprox

private def CoeffCont (P : ℝ → ℂ[X]) : Prop := ∀ j, Continuous (fun s => (P s).coeff j)
private lemma cc_const (p : ℂ[X]) : CoeffCont (fun _ => p) := fun _ => continuous_const
private lemma cc_C {f : ℝ → ℂ} (hf : Continuous f) : CoeffCont (fun s => C (f s)) := by
  intro j; by_cases h : j=0 <;> simp [coeff_C,h,hf,continuous_const]
private lemma cc_add {P Q : ℝ → ℂ[X]} (hP : CoeffCont P) (hQ : CoeffCont Q) :
    CoeffCont (fun s => P s+Q s) := by intro j; simpa only [coeff_add] using (hP j).fun_add (hQ j)
private lemma cc_sub {P Q : ℝ → ℂ[X]} (hP : CoeffCont P) (hQ : CoeffCont Q) :
    CoeffCont (fun s => P s-Q s) := by intro j; simpa only [coeff_sub] using (hP j).fun_sub (hQ j)
private lemma cc_mul {P Q : ℝ → ℂ[X]} (hP : CoeffCont P) (hQ : CoeffCont Q) :
    CoeffCont (fun s => P s*Q s) := by
  intro j
  simp only [coeff_mul]
  exact continuous_finsetSum _ (fun p _ => (hP p.1).mul (hQ p.2))
private lemma cc_pow {P : ℝ → ℂ[X]} (hp : CoeffCont P) (j : ℕ) : CoeffCont (fun s => (P s)^j) := by
  induction j with
  | zero => simpa using cc_const 1
  | succ j ih => simpa only [pow_succ] using cc_mul ih hp

lemma continuous_coeff_polyK (m j : ℕ) : Continuous (fun s => (polyK m s).coeff j) := by
  have ht : CoeffCont shifted := cc_mul (cc_sub (cc_const _) (cc_C Complex.continuous_ofReal)) (cc_const _)
  have hq (a : ℂ) : CoeffCont (quad a) := cc_add (cc_sub (cc_const _) (cc_pow ht 2)) (cc_mul (cc_const _) ht)
  have hS (a : ℂ) : CoeffCont (polyS m a) := by
    apply cc_mul (cc_const _)
    intro n
    simp only [finsetSum_coeff]
    exact continuous_finsetSum _ (fun k _ => cc_pow (hq a) k n)
  exact (cc_pow (cc_mul (hS I) (hS (-I))) 2) j

theorem exists_poly_kernel {m : ℕ} (hm : 2 ≤ m) (e : ℝ → ℝ) (he : Continuous e)
    (N : ℝ) (hN : 0 ≤ N) (heN : ∀ y∈Set.Icc (-1:ℝ) 2, |e y|≤N) :
    ∃ p : ℝ[X], (∀ x : ℝ, p.eval x = ∫ s in (-1:ℝ)..2, e s * K m ((x-s)/2)) ∧
      coeffNorm p ≤ (8*(m:ℝ)+1)*3*N*5^(4*m) := by
  let D := 8*m+1
  let a (j : ℕ) (s : ℝ) := e s * ((polyK m s).coeff j).re
  have ha (j) : Continuous (a j) := he.mul (Complex.continuous_re.comp (continuous_coeff_polyK m j))
  let b (j : ℕ) := ∫ s in (-1:ℝ)..2,a j s
  let p : ℝ[X] := ∑ j∈Finset.range D, C (b j)*X^j
  refine ⟨p,?_,?_⟩
  · intro x
    have evalK (s : ℝ) : K m ((x-s)/2) = ∑ j∈Finset.range D, ((polyK m s).coeff j).re*x^j := by
      have h := congrArg Complex.re ((eval_polyK_real m s x).symm.trans
        ((polyK m s).eval_eq_sum_range' (x:= (x:ℂ)) (lt_of_le_of_lt (polyK_degree m s) (Nat.lt_succ_self _))))
      simpa [D,←Complex.ofReal_pow] using h
    calc
      _ = ∑ j∈Finset.range D,b j*x^j := by simp [p,eval_finsetSum]
      _ = ∫ s in (-1:ℝ)..2, ∑ j∈Finset.range D,a j s*x^j := by
        rw [intervalIntegral.integral_finsetSum (f:=fun j s => a j s*x^j) (fun j _ => ((ha j).mul continuous_const).intervalIntegrable _ _)]
        simp only [b,intervalIntegral.integral_mul_const]
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro s _
        dsimp only
        rw [evalK,mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        dsimp [a]; ring
  · have hD : p.natDegree ≤ 8*m := by
      apply natDegree_sum_le_of_forall_le
      intro j hj
      exact (natDegree_C_mul_X_pow_le _ _).trans (by have := Finset.mem_range.mp hj;dsimp [D] at this;omega)
    have hb (j : ℕ) : |b j|≤3*N*5^(4*m) := by
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const (f:=a j) (a:= -1) (b:=2)
        (C:=N*5^(4*m)) (fun s hs => by
          rw [Set.uIoc_of_le (by norm_num : (-1:ℝ)≤2)] at hs
          have hh := Set.Ioc_subset_Icc_self hs
          rw [Real.norm_eq_abs,show a j s=_ from rfl,abs_mul]
          exact mul_le_mul (heN s hh) ((Complex.abs_re_le_norm _).trans (polyK_coeff_bound (by omega) hh j))
            (abs_nonneg _) hN)
      norm_num only [show |(2:ℝ)- -1|=3 by norm_num] at hi
      simpa [b,Real.norm_eq_abs,mul_assoc,mul_comm,mul_left_comm] using hi
    have hc (j : ℕ) : p.coeff j = if j∈Finset.range D then b j else 0 := by
      simp [p,finsetSum_coeff]
    unfold coeffNorm
    calc
      _ ≤ ∑ _j∈Finset.range (p.natDegree+1),3*N*5^(4*m) := by
        apply Finset.sum_le_sum
        intro j _
        rw [hc]; split
        next => exact hb j
        next => simp; positivity
      _ = ((p.natDegree:ℝ)+1)*(3*N*5^(4*m)) := by simp
      _ ≤ (8*(m:ℝ)+1)*(3*N*5^(4*m)) := by
        gcongr
        exact_mod_cast hD
      _ = _ := by ring

end FelixApprox
end

section
open Polynomial Real Set Finset

noncomputable section
namespace FelixApprox

lemma upper_at (f : ℝ → ℝ) {N L : ℝ} (hN : 0≤N) (hL : 0≤L)
    (hb : ∀ x ∈ Icc (0:ℝ) 1, |f x|≤N)
    (hlip : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |f x-f y|≤L*|x-y|)
    {m : ℕ} (hm : 2 ≤ m) : ∃ p : ℝ[X],
    (∀ x ∈ Icc (0:ℝ) 1, |p.eval x-f x|≤1024*(L+N)/m) ∧
      coeffNorm p ≤ 48*(m:ℝ)*(8*m+1)*N*5^(4*m) := by
  obtain ⟨e,he,heN,heL,hef,hs⟩ := exists_extension f hN hL hb hlip
  obtain ⟨q,hq,hqN⟩ := exists_poly_kernel hm e he N hN (fun y _ => heN y)
  have hm0 : 0 < m := by omega
  have hmass := mass_lower hm0
  have hpos : 0 < mass m := lt_of_lt_of_le (by positivity) hmass
  let a := (2*mass m)⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨C a * q,?_,?_⟩
  · intro x hx
    rw [eval_mul,eval_C,hq,←hef x hx]
    simpa only [a,div_eq_inv_mul] using convolution_error hm he (add_nonneg hL hN) heL hs hx
  · have heq : coeffNorm (C a*q) = a*coeffNorm q := by
      simp [coeffNorm,natDegree_C_mul ha.ne',coeff_C_mul,abs_mul,abs_of_pos ha,Finset.mul_sum]
    have hle : a ≤ 16*m := by
      dsimp [a]
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have hh := (div_le_iff₀ (by positivity)).mp hmass
      linarith only [hh]
    rw [heq]
    calc
      _ ≤ (16*m)*((8*(m:ℝ)+1)*3*N*5^(4*m)) := mul_le_mul hle hqN
        (sum_nonneg (fun _ _ => abs_nonneg _)) (by positivity)
      _ = _ := by ring

lemma complete : type_of% @OMA.S_mo_442523.main := by
  constructor
  · intro N L n hN hL hn f hb hlip
    let m := OMA.S_mo_442523.resolution N L n
    have hm : 2 ≤ m := by dsimp [m,OMA.S_mo_442523.resolution]; omega
    obtain ⟨p,hp,hc⟩ := upper_at f hN hL hb hlip hm
    have hmn : 1024*(L+N)*(n:ℝ) < (m:ℝ) := by
      have := Nat.le_ceil (1024*(L+N)*(n:ℝ))
      dsimp [m,OMA.S_mo_442523.resolution]
      push_cast; linarith
    refine ⟨p,fun x hx => (hp x hx).trans_lt ?_,?_⟩
    · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    · change coeffNorm p < 1+48*(m:ℝ)*(8*m+1)*N*5^(4*m)
      linarith
  · intro k hk
    exact ⟨hard k, fun x _ => hard_bound hk x, fun x _ y _ => hard_lip hk x y,
      fun p hp => hard_lower hk p hp⟩

end FelixApprox
end

theorem OMA.solution : type_of% @OMA.S_mo_442523.main := FelixApprox.complete
