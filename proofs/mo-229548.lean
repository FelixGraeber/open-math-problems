import OMAStatements.S_mo_229548

/-!
# The precise exponential rate of the minimum covering family

Original question by Mark Lewko. Will Sawin supplied the fixed-layer counting
lower bound and Fedor Petrov the random covering construction. Brendan McKay
identified the covering-design formulation. The registered two-block result is
from @jaredwilder. This proof derives the sharp finite lower bound by summing
product weights, constructs a family on every layer with a finite tuple count,
and evaluates the uniform binomial bound to compute the precise exponential
rate for every fixed c in (0,1).

Original discussion: https://mathoverflow.net/questions/229548
-/

namespace FelixCover
open Finset

private theorem sample_bound (n X Y m : ℕ) (hy : 0 < Y) (hyx : Y ≤ X)
    (hm : ((n : ℝ) + 1) * X / Y ≤ m) :
    2^n * (X-Y)^m < X^m := by
  have hY : (0:ℝ) < Y := by exact_mod_cast hy
  have hX : (0:ℝ) < X := by exact_mod_cast (hy.trans_le hyx)
  have hYX : (Y:ℝ) ≤ X := by exact_mod_cast hyx
  have hprod : ((n:ℝ)+1) * X ≤ (m:ℝ) * Y := (div_le_iff₀ hY).mp hm
  have harg : (m:ℝ) * (-(Y / (X:ℝ))) ≤ -((n:ℝ)+1) := by
    rw [mul_neg, neg_le_neg_iff, ← mul_div_assoc]
    exact (le_div_iff₀ hX).mpr hprod
  have hfrac : ((((X:ℝ)-Y) / X)^m) ≤ Real.exp (-((n:ℝ)+1)) := by
    have heq : ((X:ℝ)-Y) / X = 1 - Y / (X:ℝ) := by field_simp
    calc
      _ ≤ (Real.exp (-(Y / (X:ℝ))))^m := by
        apply pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hYX) hX.le)
        rw [heq]; exact Real.one_sub_le_exp_neg _
      _ = _ := (Real.exp_nat_mul _ m).symm
      _ ≤ _ := Real.exp_le_exp.mpr harg
  have hexp : (2:ℝ)^n ≤ Real.exp (n:ℝ) := by
    calc _ ≤ (Real.exp 1)^n := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)]) _
         _ = _ := by rw [← Real.exp_nat_mul, mul_one]
  have hfinal : (2:ℝ)^n * ((((X:ℝ)-Y)/X)^m) < 1 := by
    calc _ ≤ Real.exp (n:ℝ) * Real.exp (-((n:ℝ)+1)) :=
            mul_le_mul hexp hfrac (pow_nonneg (div_nonneg (sub_nonneg.mpr hYX) hX.le) _) (Real.exp_pos _).le
         _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
         _ < 1 := by rw [Real.exp_lt_one_iff]; norm_num
  rw [div_pow, ← mul_div_assoc, div_lt_one (pow_pos hX m)] at hfinal
  exact_mod_cast (show (2:ℝ)^n * (((X-Y:ℕ):ℝ)^m) < (X:ℝ)^m by simpa [Nat.cast_sub hyx] using hfinal)

/-- A family of k-sets contained in every b-set somewhere, with an explicit size bound. -/
theorem layer_cover {n b k : ℕ} (hb : b ≤ n) (hk : k ≤ b) :
    ∃ S : Finset (Finset (Fin n)), (∀ B ∈ S, B.card = k) ∧
      (∀ A : Finset (Fin n), A.card = b → ∃ B ∈ S, B ⊆ A) ∧
      (S.card : ℝ) ≤ ((n : ℝ)+1) * (n.choose k : ℝ) / (b.choose k : ℝ) + 1 := by
  classical
  let X := n.choose k
  let Y := b.choose k
  let size : ℝ := ((n : ℝ)+1) * X / Y
  let m := ⌈size⌉₊
  let layer (q : ℕ) := (univ : Finset (Fin n)).powersetCard q
  let trials (K : Finset (Finset (Fin n))) := Fintype.piFinset (fun _ : Fin m => K)
  let misses (A : Finset (Fin n)) := trials (layer k \ A.powersetCard k)
  have card_layer (q : ℕ) : (layer q).card = n.choose q := by simp [layer]
  have card_trials (K : Finset (Finset (Fin n))) : (trials K).card = K.card^m := by
    simp [trials, Fintype.card_piFinset]
  have hc (A : Finset (Fin n)) (ha : A ∈ layer b) : (misses A).card = (X-Y)^m := by
    have hab := (Finset.mem_powersetCard.mp ha).2
    have hs : A.powersetCard k ⊆ layer k := by
      intro B hB
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(Finset.mem_powersetCard.mp hB).2⟩
    dsimp only [misses]
    rw [card_trials,Finset.card_sdiff_of_subset hs,card_layer,Finset.card_powersetCard,hab]
  have hbad : ((layer b).biUnion misses).card < (trials (layer k)).card := by
    calc _ ≤ (layer b).card * (X-Y)^m :=
             card_biUnion_le_card_mul _ _ _ (fun A ha => (hc A ha).le)
         _ ≤ 2^n * (X-Y)^m := by rw [card_layer]; gcongr; exact Nat.choose_le_two_pow _ _
         _ < X^m := sample_bound n X Y m (Nat.choose_pos hk) (Nat.choose_le_choose k hb) (Nat.le_ceil size)
         _ = _ := by rw [card_trials,card_layer]
  obtain ⟨f,hf,hgood⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad
  refine ⟨univ.image f, ?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hB
    exact (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hf i)).2
  · intro A ha
    have hl : A ∈ layer b := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,ha⟩
    by_contra! h
    apply hgood
    refine Finset.mem_biUnion.mpr ⟨A,hl,Fintype.mem_piFinset.mpr (fun i => ?_)⟩
    refine Finset.mem_sdiff.mpr ⟨Fintype.mem_piFinset.mp hf i,fun hi => ?_⟩
    exact h (f i) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (Finset.mem_powersetCard.mp hi).1
  · have hsize : 0 ≤ size := by dsimp [size]; positivity
    calc ((univ.image f).card : ℝ) ≤ m := by exact_mod_cast (show (univ.image f).card ≤ m by simpa using Finset.card_image_le (s:=univ) (f:=f))
         _ ≤ _ := (Nat.ceil_lt_add_one hsize).le

end FelixCover


namespace FelixCover
open Finset
open scoped BigOperators

private noncomputable def rWeight (b j : ℕ) (c : ℝ) : ℝ :=
  (b.choose j : ℝ) * c^j * (1-c)^(b-j)

private theorem rWeight_nonneg {c : ℝ} (hc : 0 < c) (hu : c < 1) (b j : ℕ) :
    0 ≤ rWeight b j c := by
  unfold rWeight
  positivity

private theorem rWeight_step {c : ℝ} {b j : ℕ} (hj : j < b) :
    rWeight b (j+1) c * (((j : ℝ)+1)*(1-c)) =
    rWeight b j c * (((b : ℝ)-j)*c) := by
  have bin : (b.choose (j+1) : ℝ) * ((j:ℝ)+1) = (b.choose j : ℝ) * ((b:ℝ)-j) := by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hj.le] using
      congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq b j)
  unfold rWeight
  rw [show b-j = b-(j+1)+1 by omega, pow_succ (1-c), pow_succ c]
  linear_combination bin * (c^j * c * (1-c)^(b-(j+1)) * (1-c))

private theorem rounded_mass {c : ℝ} (hc : 0<c) (hu : c<1) {b : ℕ} (hb : 0<b) :
    c ≤ ((b:ℝ)+1)^2 * rWeight b (⌊c*b⌋₊+1) c := by
  let l := ⌊c*b⌋₊
  have hb' : (0:ℝ)<b := by exact_mod_cast hb
  have hfloor : (l:ℝ) ≤ c*b := Nat.floor_le (by positivity)
  have hceil : c*b < (l:ℝ)+1 := Nat.lt_floor_add_one _
  have hreal : (l:ℝ) < b := hfloor.trans_lt (by nlinarith)
  have hl : l < b := by exact_mod_cast hreal
  let w (j : ℕ) := rWeight b j c
  have hpos (j : ℕ) : 0 ≤ w j := rWeight_nonneg hc hu b j
  have inc : MonotoneOn w (Set.Iic l) := by
    apply monotoneOn_of_le_succ Set.ordConnected_Iic
    intro j _ _ hj
    change j+1 ≤ l at hj
    change w j ≤ w (j+1)
    have he := rWeight_step (c:=c) (j:=j) (b:=b) (by omega)
    change w (j+1)*_ = w j*_ at he
    have hj' : (j:ℝ)+1 ≤ l := by exact_mod_cast hj
    have he' : ((j:ℝ)+1)*(1-c) ≤ ((b:ℝ)-j)*c := by nlinarith
    apply (mul_le_mul_iff_left₀ (show 0 < ((j:ℝ)+1)*(1-c) by positivity)).mp
    rw [he]
    exact mul_le_mul_of_nonneg_left he' (hpos j)
  have dec : AntitoneOn w (Set.Icc (l+1) b) := by
    apply antitoneOn_of_succ_le Set.ordConnected_Icc
    intro j _ hj hj'
    have j₀ : l+1 ≤ j := hj.1
    have j₁ : j+1 ≤ b := hj'.2
    have j₂ : (l:ℝ)+1 ≤ j := by exact_mod_cast j₀
    have he := rWeight_step (c:=c) (j:=j) (b:=b) (by omega)
    change w (j+1)*_ = w j*_ at he
    have he' : ((b:ℝ)-j)*c ≤ ((j:ℝ)+1)*(1-c) := by nlinarith
    change w (j+1) ≤ w j
    apply (mul_le_mul_iff_left₀ (show 0 < ((j:ℝ)+1)*(1-c) by positivity)).mp
    rw [he]
    exact mul_le_mul_of_nonneg_left he' (hpos j)
  have edge : w l*c ≤ w (l+1)*((b:ℝ)+1) := by
    have he := rWeight_step (c:=c) hl
    change w (l+1)*_ = w l*_ at he
    have hl' : (l:ℝ)+1 ≤ b := by exact_mod_cast hl
    calc w l*c ≤ w l*(((b:ℝ)-l)*c) := by
          apply mul_le_mul_of_nonneg_left _ (hpos l)
          nlinarith
      _ = _ := he.symm
      _ ≤ w (l+1)*((b:ℝ)+1) := by
          apply mul_le_mul_of_nonneg_left _ (hpos _)
          nlinarith [mul_nonneg (show 0 ≤ (l:ℝ)+1 by positivity) hc.le]
  have point (j : ℕ) (hj : j ∈ range (b+1)) : w j*c ≤ w (l+1)*((b:ℝ)+1) := by
    have hj' : j ≤ b := by simpa using mem_range.mp hj
    by_cases h : j ≤ l
    · exact (mul_le_mul_of_nonneg_right (inc h (le_refl l) h) hc.le).trans edge
    · exact mul_le_mul (dec (show l+1 ∈ Set.Icc (l+1) b from ⟨le_rfl,hl⟩)
        ⟨by omega,hj'⟩ (by omega)) (by linarith) hc.le (hpos _)
  have sum1 : ∑ j ∈ range (b+1), w j = 1 := by
    simpa [w,rWeight, mul_comm, mul_left_comm, mul_assoc] using (add_pow c (1-c) b).symm
  have h := sum_le_sum point
  rw [← sum_mul, sum1, one_mul, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h
  change c ≤ ((b:ℝ)+1)^2*w (l+1)
  linarith only [h, show ((b:ℝ)+1)*(w (l+1)*((b:ℝ)+1)) = ((b:ℝ)+1)^2*w (l+1) by ring]

theorem choose_ratio_bound {c : ℝ} (hc : 0 < c) (hu : c < 1) {b n : ℕ}
    (hb : 0 < b) (hbn : b ≤ n) :
    (n.choose (⌊c*b⌋₊+1) : ℝ) / (b.choose (⌊c*b⌋₊+1) : ℝ) ≤
      (1+c*(1-c)^((1-c)/c))^n * ((b:ℝ)+1)^2 / (c*(1-c)^(1/c)) := by
  let k := ⌊c*b⌋₊+1
  let p := 1-c
  let t := c*p^((1-c)/c)
  have hp : 0<p := by dsimp [p]; linarith
  have hp1 : p ≤ 1 := by dsimp [p]; linarith
  have ht : 0<t := by dsimp [t]; positivity
  have hr : (k:ℝ) ≤ c*b+1 := by
    dsimp [k]
    rw [Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (a:=c*b) (by positivity)]
  have hl : (⌊c*b⌋₊:ℝ) < b :=
    (Nat.floor_le (by positivity)).trans_lt (mul_lt_of_lt_one_left (by exact_mod_cast hb) hu)
  have hk : k ≤ b := by exact_mod_cast (show ⌊c*b⌋₊ < b by exact_mod_cast hl)
  have hd : 0 < (b.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hden : 0 < c*p^(1/c) := by positivity
  have hmass := rounded_mass hc hu hb
  change c ≤ ((b:ℝ)+1)^2*((b.choose k:ℝ)*c^k*p^(b-k)) at hmass
  have ex : (1-c)/c*(k:ℝ) ≤ ((b:ℝ)-k)+1/c := by
    apply (mul_le_mul_iff_left₀ hc).mp
    field_simp
    nlinarith
  have pows : p^(b-k)*p^(1/c) ≤ (p^((1-c)/c))^k := by
    rw [←Real.rpow_natCast p (b-k), Nat.cast_sub hk, ←Real.rpow_add hp,
      ←Real.rpow_mul_natCast hp.le]
    exact Real.rpow_le_rpow_of_exponent_ge hp hp1 ex
  have dscale : c*p^(1/c) ≤ ((b:ℝ)+1)^2*(b.choose k:ℝ)*t^k := by
    calc c*p^(1/c) ≤ _ := mul_le_mul_of_nonneg_right hmass (by positivity)
      _ = ((b:ℝ)+1)^2*(b.choose k:ℝ)*c^k*(p^(b-k)*p^(1/c)) := by ring
      _ ≤ _ := by
        dsimp [t]
        rw [mul_pow]
        calc _ ≤ _ := mul_le_mul_of_nonneg_left pows (by positivity)
             _ = _ := by ring
  have nbound : (n.choose k:ℝ)*t^k ≤ (1+t)^n := by
    rw [add_comm,add_pow]
    have hin : k ∈ range (n+1) := mem_range.mpr (by omega)
    simpa [mul_comm] using (single_le_sum (f:=fun j : ℕ => t^j * (1:ℝ)^(n-j)*(n.choose j:ℝ))
      (fun j _ => by positivity) hin)
  change (n.choose k : ℝ)/(b.choose k:ℝ) ≤ (1+t)^n*((b:ℝ)+1)^2/(c*p^(1/c))
  apply (div_le_div_iff₀ hd hden).mpr
  calc (n.choose k : ℝ)*(c*p^(1/c)) ≤ _ := mul_le_mul_of_nonneg_left dscale (by positivity)
    _ = ((n.choose k : ℝ)*t^k)*(((b:ℝ)+1)^2*(b.choose k:ℝ)) := by ring
    _ ≤ _ := by
      calc _ ≤ _ := mul_le_mul_of_nonneg_right nbound (by positivity)
           _ = _ := by ring

end FelixCover

namespace FelixCover
open Finset
open scoped BigOperators

def Covers {n : ℕ} (c : ℝ) (S : Finset (Finset (Fin n))) : Prop :=
  ∀ A : Finset (Fin n), A.Nonempty → ∃ B ∈ S, B ⊆ A ∧ c * A.card < B.card

private noncomputable def mass {n : ℕ} (t : ℝ) (B A : Finset (Fin n)) : ℝ :=
  (∏ i ∈ A, if i ∈ B then 1 else t) * (∏ i ∈ Aᶜ, if i ∈ B then 0 else 1-t)

private theorem mass_total {n : ℕ} (t : ℝ) (B : Finset (Fin n)) : ∑ A, mass t B A = 1 := by
  classical
  unfold mass
  rw [← Fintype.prod_add]
  apply Finset.prod_eq_one
  intro i _
  by_cases hi : i ∈ B <;> simp [hi]

private theorem mass_nonneg {n : ℕ} {t : ℝ} (ht : t ∈ Set.Icc 0 1) (B A : Finset (Fin n)) :
    0 ≤ mass t B A := by
  unfold mass
  apply mul_nonneg <;> apply Finset.prod_nonneg <;> intro i _ <;> split <;> linarith [ht.1, ht.2]

private theorem mass_eq {n : ℕ} (t : ℝ) {B A : Finset (Fin n)} (h : B ⊆ A) :
    mass t B A = t^(A.card-B.card) * (1-t)^(n-A.card) := by
  classical
  have h₁ : (∏ i ∈ A, if i ∈ B then (1:ℝ) else t) = t^(A.card-B.card) := by
    rw [← Finset.prod_sdiff h (f := fun i => if i ∈ B then (1:ℝ) else t)]
    have out : (∏ i ∈ A \ B, if i ∈ B then (1:ℝ) else t) = ∏ _i ∈ A \ B, t := by
      apply Finset.prod_congr rfl
      intro i hi
      exact if_neg (Finset.mem_sdiff.mp hi).2
    have inner : (∏ x ∈ B, if x ∈ B then (1:ℝ) else t) = 1 := by
      exact Finset.prod_eq_one (fun i hi => if_pos hi)
    rw [out,inner,mul_one]
    simp [Finset.card_sdiff_of_subset h]
  have h₂ : (∏ i ∈ Aᶜ, if i ∈ B then (0:ℝ) else 1-t) = (1-t)^(n-A.card) := by
    calc _ = ∏ _i ∈ Aᶜ, (1-t) := by
          apply Finset.prod_congr rfl
          intro i hi
          exact if_neg (fun hb => (Finset.mem_compl.mp hi) (h hb))
         _ = _ := by simp [Finset.card_compl]
  exact congrArg₂ (· * ·) h₁ h₂

theorem finite_lower {n : ℕ} {c t : ℝ} (ht : 0 < t) (hu : t ≤ 1)
    (S : Finset (Finset (Fin n))) (hS : Covers c S) :
    (t^(1-c) + (1-t))^n - (1-t)^n ≤ (S.card : ℝ) := by
  classical
  let W (A : Finset (Fin n)) := (t^(1-c))^A.card * (1-t)^(n-A.card)
  have per (A : Finset (Fin n)) : W A ≤ (if A=∅ then (1-t)^n else 0) + ∑ B ∈ S, mass t B A := by
    by_cases ha : A=∅
    · subst A
      simp only [W,card_empty,pow_zero,one_mul,Nat.sub_zero,if_true,le_add_iff_nonneg_right]
      exact Finset.sum_nonneg fun B _ => mass_nonneg ⟨ht.le,hu⟩ B ∅
    · obtain ⟨B, hb, hsub, hcard⟩ := hS A (Finset.nonempty_iff_ne_empty.2 ha)
      rw [if_neg ha,zero_add]
      apply le_trans _ (Finset.single_le_sum (f:=fun B => mass t B A)
        (fun B _ => mass_nonneg ⟨ht.le,hu⟩ B A) hb)
      rw [mass_eq t hsub]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith) _)
      have le := Finset.card_le_card hsub
      rw [←Real.rpow_mul_natCast ht.le, ← Real.rpow_natCast t (A.card-B.card), Nat.cast_sub le]
      apply Real.rpow_le_rpow_of_exponent_ge ht hu
      linarith
  have summed := Finset.sum_le_sum (s:=Finset.univ) (fun A _ => per A)
  rw [Finset.sum_add_distrib,Finset.sum_comm (s:=univ) (t:=S)] at summed
  simp only [mass_total,Finset.sum_const,nsmul_eq_mul,mul_one] at summed
  have l : ∑ A, W A = (t^(1-c)+(1-t))^n := by
    simpa [W] using (Fintype.sum_pow_mul_eq_add_pow (Fin n) (t^(1-c):ℝ) (1-t))
  rw [l] at summed
  have hh : (t^(1-c)+(1-t))^n ≤ (1-t)^n + (S.card:ℝ) := by simpa using summed
  linarith
noncomputable def lambda (c : ℝ) : ℝ := c*(1-c)^((1-c)/c)

theorem sharp_finite_lower {n : ℕ} {c : ℝ} (hc : 0<c) (hc1 : c<1)
    (S : Finset (Finset (Fin n))) (hs : Covers c S) :
    (1+lambda c)^n - (1-(1-c)^(1/c : ℝ))^n ≤ (S.card : ℝ) := by
  let t : ℝ := (1-c)^(1/c : ℝ)
  have hpos : 0 < 1-c := by linarith
  have ht : 0 < t := Real.rpow_pos_of_pos hpos _
  have hu : t ≤ 1 := Real.rpow_le_one hpos.le (by linarith) (by positivity)
  have a : t ^ (1-c) = (1-c)^((1-c)/c) := by
    rw [show t=(1-c)^(1/c : ℝ) by rfl, ←Real.rpow_mul hpos.le]
    congr 1; ring
  have b : t = (1-c) * (1-c)^((1-c)/c) := by
    calc t = (1-c)^(1+((1-c)/c) : ℝ) := by dsimp [t]; congr 1; field_simp; ring
         _ = _ := by rw [Real.rpow_add hpos,Real.rpow_one]
  have e : t^(1-c)+(1-t) = 1+lambda c := by rw [a,b,lambda]; ring
  have hh := finite_lower ht hu S hs
  rwa [e] at hh
end FelixCover


namespace FelixCover
open Finset

theorem finite_upper {c : ℝ} (hc : 0 < c) (hu : c < 1) {n : ℕ} (hn : 0 < n) :
    ∃ S : Finset (Finset (Fin n)), Covers c S ∧
      (S.card : ℝ) ≤ (16 / (c*(1-c)^(1/c)) + 2) * (n:ℝ)^4 * (1+lambda c)^n := by
  classical
  let d := c*(1-c)^(1/c)
  let w := (1+lambda c)^n
  have hd : 0 < d := by dsimp [d]; exact mul_pos hc (Real.rpow_pos_of_pos (by linarith) _)
  have hw : 1 ≤ w := by
    apply one_le_pow₀
    dsimp [lambda]
    have h := Real.rpow_pos_of_pos (show (0:ℝ) < 1-c by linarith) ((1-c)/c)
    linarith [mul_pos hc h]
  have hN : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  let sz (i : Fin n) : ℕ := i.val+1
  let k (b : ℕ) := ⌊c * b⌋₊ + 1
  have one_layer (i : Fin n) : ∃ S : Finset (Finset (Fin n)),
      (∀ B ∈ S, B.card = k (sz i)) ∧
      (∀ A : Finset (Fin n), A.card = sz i → ∃ B ∈ S, B ⊆ A) ∧
      (S.card : ℝ) ≤ (2*(n:ℝ))^3 * w/d + 1 := by
    let b := sz i
    have hb : 0 < b := by dsimp [b,sz]; omega
    have hbn : b ≤ n := by dsimp [b,sz]; omega
    have hk : k b ≤ b := by
      have hh : (⌊c*b⌋₊:ℝ) < b := (Nat.floor_le (by positivity)).trans_lt
        (mul_lt_of_lt_one_left (by exact_mod_cast hb) hu)
      exact Nat.succ_le_of_lt (by exact_mod_cast hh)
    obtain ⟨S,h1,h2,h3⟩ := layer_cover hbn hk
    refine ⟨S,h1,h2,?_⟩
    have hr : (n.choose (k b) : ℝ) / (b.choose (k b) : ℝ) ≤ w*((b:ℝ)+1)^2/d :=
      choose_ratio_bound hc hu hb hbn
    have hb2 : (b:ℝ)+1 ≤ 2*(n:ℝ) := by linarith [show (b:ℝ) ≤ n by exact_mod_cast hbn]
    have hn2 : (n:ℝ)+1 ≤ 2*(n:ℝ) := by linarith
    have hscale : ((n:ℝ)+1)*(w*((b:ℝ)+1)^2/d) ≤ (2*(n:ℝ))^3*w/d := by
      calc _ ≤ (2*(n:ℝ))*(w*(2*(n:ℝ))^2/d) := by
             gcongr
           _ = _ := by ring
    calc (S.card : ℝ) ≤ _ := h3
         _ = ((n:ℝ)+1) * ((n.choose (k b) : ℝ)/(b.choose (k b) : ℝ))+1 := by ring
         _ ≤ _ := add_le_add_left ((mul_le_mul_of_nonneg_left hr (by positivity)).trans hscale) _
  choose T hcard hhit hbound using one_layer
  refine ⟨univ.biUnion T,?_,?_⟩
  · intro A ha
    have hap := Finset.card_pos.mpr ha
    have han : A.card ≤ n := by simpa using Finset.card_le_univ A
    let i : Fin n := ⟨A.card-1,by omega⟩
    have hiz : sz i = A.card := by dsimp [sz,i]; omega
    obtain ⟨B,hB,hBA⟩ := hhit i A hiz.symm
    refine ⟨B,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hB⟩,hBA,?_⟩
    rw [hcard i B hB,hiz]
    simpa [k] using (Nat.lt_floor_add_one (c*(A.card:ℝ)))
  · let L := (2*(n:ℝ))^3 * w/d + 1
    have hsum : ∑ i, ((T i).card : ℝ) ≤ (n:ℝ)*L := by
      calc _ ≤ ∑ _i : Fin n, L := Finset.sum_le_sum (fun i _ => hbound i)
           _ = _ := by simp
    have hcards : ((univ.biUnion T).card:ℝ) ≤ ∑ i, ((T i).card:ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s:=univ) (t:=T))
    have hn4 : (n:ℝ) ≤ (n:ℝ)^4 := by
      calc _ = (n:ℝ)*1 := by ring
           _ ≤ (n:ℝ)*(n:ℝ)^3 := mul_le_mul_of_nonneg_left (one_le_pow₀ hN) (by positivity)
           _ = _ := by ring
    have hlast : (n:ℝ) ≤ (n:ℝ)^4*w := hn4.trans (le_mul_of_one_le_right (by positivity) hw)
    change _ ≤ (16/d+2)*(n:ℝ)^4*w
    apply (hcards.trans hsum).trans
    dsimp [L]
    have hpos : 0 ≤ (n:ℝ)^4*w/d := by positivity
    linarith only [hlast,hpos,show (n:ℝ)*((2*(n:ℝ))^3*w/d+1)=8*((n:ℝ)^4*w/d)+n by ring,
      show (16/d+2)*(n:ℝ)^4*w=16*((n:ℝ)^4*w/d)+2*((n:ℝ)^4*w) by ring,
      show 0 ≤ (n:ℝ)^4*w by positivity]

end FelixCover

namespace FelixCover
open Filter Topology

private theorem root_of_power {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 0<n) :
    (x^n)^(1/(n:ℝ)) = x := by
  rw [← Real.rpow_natCast_mul hx]
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  simp [h]

private theorem constant_root {x : ℝ} (hx : 0<x) :
    Tendsto (fun n : ℕ => x^(1/(n:ℝ))) atTop (𝓝 1) := by
  have inv : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using (Real.continuous_const_rpow (a:=x) hx.ne').continuousAt.tendsto.comp inv

theorem root_limit {f : ℕ → ℝ} {x K : ℝ} (hx : 1 < x) (hK : 0<K)
    (low : ∀ n, x^n-1 ≤ f n) (high : ∀ n, 0<n → f n ≤ K*(n:ℝ)^4*x^n) :
    Tendsto (fun n : ℕ => (f n)^(1/(n:ℝ))) atTop (𝓝 x) := by
  have xpos := lt_trans zero_lt_one hx
  have eventuallyTwo : ∀ᶠ n : ℕ in atTop, 2 ≤ x^n :=
    (tendsto_pow_atTop_atTop_of_one_lt hx).eventually_ge_atTop 2
  have pw := (tendsto_rpow_div.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).pow 4
  have l : Tendsto (fun n : ℕ => (1/2:ℝ)^(1/(n:ℝ))*x) atTop (𝓝 x) := by
    simpa using (constant_root (x:=1/2) (by norm_num)).mul_const x
  have u : Tendsto (fun n : ℕ => K^(1/(n:ℝ))*((n:ℝ)^(1/(n:ℝ)))^4*x) atTop (𝓝 x) := by
    simpa [Function.comp_def] using ((constant_root hK).mul pw).mul_const x
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l u
  · filter_upwards [eventually_gt_atTop (0:ℕ), eventuallyTwo] with n hn h2
    have lo : (1/2:ℝ)*x^n ≤ f n := by linarith [low n]
    have z := Real.rpow_le_rpow (show 0 ≤ (1/2:ℝ)*x^n by positivity) lo (show 0≤1/(n:ℝ) by positivity)
    rwa [Real.mul_rpow (by norm_num) (pow_nonneg xpos.le n), root_of_power xpos.le hn] at z
  · filter_upwards [eventually_gt_atTop (0:ℕ), eventuallyTwo] with n hn h2
    have pos : 0 ≤ f n := by linarith [low n]
    have z := Real.rpow_le_rpow pos (high n hn) (show 0 ≤ 1/(n:ℝ) by positivity)
    rwa [Real.mul_rpow (by positivity) (pow_nonneg xpos.le n), root_of_power xpos.le hn,
      Real.mul_rpow hK.le (by positivity), ←Real.rpow_natCast_mul (show 0≤(n:ℝ) by positivity),
      mul_comm ((4:ℕ):ℝ) (1/(n:ℝ)), Real.rpow_mul_natCast (show 0≤(n:ℝ) by positivity)] at z
end FelixCover


namespace FelixCover
open Filter Topology
noncomputable def coveringNumber (c : ℝ) (n : ℕ) : ℕ :=
  sInf {m | ∃ S : Finset (Finset (Fin n)), Covers c S ∧ S.card = m}

private theorem attainable {c : ℝ} (hu : c<1) (n : ℕ) :
    ∃ S : Finset (Finset (Fin n)), Covers c S ∧ S.card = coveringNumber c n := by
  classical
  let all : Finset (Finset (Fin n)) := Finset.univ
  apply Nat.sInf_mem (s:={m | ∃ S : Finset (Finset (Fin n)), Covers c S ∧ S.card = m})
  refine ⟨all.card, all, ?_, rfl⟩
  intro A ha
  refine ⟨A,Finset.mem_univ _,Finset.Subset.rfl,?_⟩
  have pos : (0:ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr ha
  simpa using mul_lt_mul_of_pos_right hu pos

private theorem minimum_le {n : ℕ} {c : ℝ} {S : Finset (Finset (Fin n))} (h : Covers c S) :
    coveringNumber c n ≤ S.card :=
  Nat.sInf_le (s:={m | ∃ S : Finset (Finset (Fin n)), Covers c S ∧ S.card = m}) ⟨S,h,rfl⟩

theorem growth_of_upper {c : ℝ} (hc : 0<c) (hu : c<1) {K : ℝ} (hK : 0<K)
    (hupper : ∀ n : ℕ, 0<n → ∃ S : Finset (Finset (Fin n)), Covers c S ∧
      (S.card : ℝ) ≤ K*(n:ℝ)^4*(1+lambda c)^n) :
    Tendsto (fun n : ℕ => (coveringNumber c n : ℝ) ^ (1/(n:ℝ))) atTop (𝓝 (1+lambda c)) := by
  have hpos : 0 < 1-c := by linarith
  have hlam : 0 < lambda c := mul_pos hc (Real.rpow_pos_of_pos hpos _)
  apply root_limit (by linarith) hK
  · intro n
    obtain ⟨S,hS,eqn⟩ := attainable hu n
    have ht : (1-c)^(1/c : ℝ) ≤ 1 := Real.rpow_le_one hpos.le (by linarith) (by positivity)
    have htpos : 0 < (1-c)^(1/c : ℝ) := Real.rpow_pos_of_pos hpos _
    have hp : (1-(1-c)^(1/c : ℝ))^n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have lower := sharp_finite_lower hc hu S hS
    rw [eqn] at lower
    linarith
  · intro n hn
    obtain ⟨S,hs,hcard⟩ := hupper n hn
    exact le_trans (by exact_mod_cast minimum_le hs) hcard
end FelixCover


namespace FelixCover

/-- The two-block statement registered by @jaredwilder, using the larger of the two projections. -/
theorem two_blocks :
    ∀ (n : ℕ) (c : ℝ), 0 < c → c < 1 / 2 →
      ∃ S : Finset (Finset (Sum (Fin n) (Fin n))),
        (∀ A : Finset (Sum (Fin n) (Fin n)), A.Nonempty →
          ∃ B : Finset (Sum (Fin n) (Fin n)),
            B ∈ S ∧ B ⊆ A ∧ c * (A.card : ℝ) < (B.card : ℝ)) ∧
        S.card ≤ 2 ^ (n + 1) := by
  classical
  intro n c _ hc
  let L : Finset (Fin n ⊕ Fin n) := (Finset.univ : Finset (Fin n)).map .inl
  let R : Finset (Fin n ⊕ Fin n) := (Finset.univ : Finset (Fin n)).map .inr
  refine ⟨L.powerset ∪ R.powerset, ?_, ?_⟩
  · intro A hA
    have hsum : (A.toLeft.card : ℝ) + A.toRight.card = A.card := by
      exact_mod_cast (Finset.card_toLeft_add_card_toRight (u:=A))
    have hpos : (0:ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
    have hhalf : c*(A.card:ℝ) < (A.card:ℝ)/2 := by nlinarith
    by_cases h : c*(A.card:ℝ) < (A.toLeft.card:ℝ)
    · refine ⟨A.toLeft.map .inl, Finset.mem_union_left _ (Finset.mem_powerset.mpr ?_),
        Finset.map_inl_subset_iff_subset_toLeft.mpr (by rfl), ?_⟩
      · exact Finset.map_subset_map.mpr (Finset.subset_univ _)
      · simpa using h
    · refine ⟨A.toRight.map .inr, Finset.mem_union_right _ (Finset.mem_powerset.mpr ?_),
        Finset.map_inr_subset_iff_subset_toRight.mpr (by rfl), ?_⟩
      · exact Finset.map_subset_map.mpr (Finset.subset_univ _)
      · simp only [Finset.card_map]
        linarith
  · calc
      _ ≤ L.powerset.card + R.powerset.card := Finset.card_union_le _ _
      _ = _ := by simp [L,R,pow_succ,Nat.mul_two]

end FelixCover


theorem OMA.solution : type_of% @OMA.S_mo_229548.main := by
  refine ⟨FelixCover.two_blocks, ?_⟩
  intro c hc hu
  have hd : 0 < c*(1-c)^(1/c : ℝ) :=
    mul_pos hc (Real.rpow_pos_of_pos (by linarith) _)
  exact FelixCover.growth_of_upper hc hu (K:=16/(c*(1-c)^(1/c))+2) (by positivity)
    (fun n hn => FelixCover.finite_upper hc hu hn)
