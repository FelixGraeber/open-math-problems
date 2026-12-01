import OMAStatements.S_mo_166303


namespace FelixPower
open Finset Module
open scoped Classical

abbrev Bit := ZMod 2
abbrev Word (n : ℕ) := Fin n → Bit

noncomputable def freq {n : ℕ} (U : Submodule Bit (Word n)) : ℝ :=
  (Nat.card U : ℝ) / 2^n

noncomputable def delta {n : ℕ} (U V : Submodule Bit (Word n)) : ℝ :=
  freq (U ⊓ V) - freq U * freq V

lemma freq_eq {n : ℕ} (U : Submodule Bit (Word n)) :
    freq U = (2:ℝ)^(finrank Bit U) / 2^n := by
  unfold freq
  have h := Module.natCard_eq_pow_finrank (K:=Bit) (V:=U)
  simp [Bit] at h
  rw [Nat.card_eq_fintype_card, h]
  norm_cast

lemma delta_nonneg {n : ℕ} (U V : Submodule Bit (Word n)) : 0 ≤ delta U V := by
  have h₁ := U.finrank_sup_add_finrank_inf_eq V
  have h₂ : finrank Bit (U ⊔ V : Submodule Bit (Word n)) ≤ n := by
    simpa [Word] using (U ⊔ V : Submodule Bit (Word n)).finrank_le
  unfold delta
  simp only [freq_eq]
  rw [sub_nonneg, div_mul_div_comm]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma delta_le {n : ℕ} (U V : Submodule Bit (Word n)) : delta U V ≤ min (freq U) (freq V) := by
  have hU : 0 ≤ freq U := by unfold freq; positivity
  have hV : 0 ≤ freq V := by unfold freq; positivity
  have hm {X Y : Submodule Bit (Word n)} (h : X ≤ Y) : freq X ≤ freq Y := by
    rw [freq_eq,freq_eq]
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Submodule.finrank_mono h))
      (by positivity)
  exact le_min (sub_le_self _ (mul_nonneg hU hV) |>.trans (hm inf_le_left))
    (sub_le_self _ (mul_nonneg hU hV) |>.trans (hm inf_le_right))

end FelixPower

namespace FelixPower
open Finset
open scoped Classical

structure Fixture (n : ℕ) where
  dep : Finset (Fin n)
  root : Fin n → Fin n
  outside : ∀ i ∈ dep, root i ∉ dep

def Fixture.space {n : ℕ} (f : Fixture n) : Submodule Bit (Word n) where
  carrier := {w | ∀ i ∈ f.dep, w i = w (f.root i)}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun a b i hi => by simp only [Pi.add_apply, a i hi, b i hi]
  smul_mem' := fun c _ a i hi => by simp only [Pi.smul_apply, a i hi]

noncomputable def Fixture.freeEquiv {n : ℕ} (f : Fixture n) :
    f.space ≃ ({i : Fin n // i ∉ f.dep} → Bit) where
  toFun w i := w.1 i.1
  invFun z := ⟨fun i => if h : i ∈ f.dep then z ⟨f.root i,f.outside i h⟩ else z ⟨i,h⟩,by
    intro i hi
    simp [hi,f.outside i hi]⟩
  left_inv w := by
    ext i
    by_cases hi : i ∈ f.dep
    · simpa [hi] using (w.2 i hi).symm
    · simp [hi]
  right_inv z := by
    funext i
    simp [i.2]

lemma Fixture.freq {n : ℕ} (f : Fixture n) :
    freq f.space = (2:ℝ)^(n-f.dep.card)/2^n := by
  have H := Nat.card_congr f.freeEquiv
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Bit,
    Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe] at H
  rw [FelixPower.freq,Nat.card_eq_fintype_card,H]
  norm_cast

def Fixture.join {n : ℕ} (f g : Fixture n) (h : Disjoint f.dep g.dep)
    (h₁ : ∀ i ∈ f.dep, f.root i ∉ g.dep) (h₂ : ∀ i ∈ g.dep, g.root i ∉ f.dep) :
    Fixture n where
  dep := f.dep ∪ g.dep
  root i := if i ∈ f.dep then f.root i else g.root i
  outside := by
    intro i hi
    rcases mem_union.mp hi with hf | hg
    · simp [hf,f.outside i hf,h₁ i hf]
    · have hf := Finset.disjoint_right.mp h hg
      simp [hf,g.outside i hg,h₂ i hg]

lemma Fixture.space_join {n : ℕ} (f g : Fixture n) (h : Disjoint f.dep g.dep)
    (h₁ : ∀ i ∈ f.dep, f.root i ∉ g.dep) (h₂ : ∀ i ∈ g.dep, g.root i ∉ f.dep) :
    (f.join g h h₁ h₂).space = f.space ⊓ g.space := by
  ext w
  change (∀ i ∈ f.dep ∪ g.dep, w i = w (if i ∈ f.dep then f.root i else g.root i)) ↔
    (∀ i ∈ f.dep, w i = w (f.root i)) ∧ ∀ i ∈ g.dep, w i = w (g.root i)
  constructor
  · intro H
    refine ⟨fun i hi => ?_,fun i hi => ?_⟩
    · simpa [hi] using H i (mem_union_left _ hi)
    · simpa [Finset.disjoint_right.mp h hi] using H i (mem_union_right _ hi)
  · rintro ⟨hf,hg⟩ i hi
    by_cases H : i ∈ f.dep
    · simpa [H] using hf i H
    · simpa [H] using hg i ((mem_union.mp hi).resolve_left H)

lemma Fixture.delta_zero {n : ℕ} (f g : Fixture n) (h : Disjoint f.dep g.dep)
    (h₁ : ∀ i ∈ f.dep, f.root i ∉ g.dep) (h₂ : ∀ i ∈ g.dep, g.root i ∉ f.dep) :
    delta f.space g.space = 0 := by
  have hj : (f.join g h h₁ h₂).dep.card = f.dep.card+g.dep.card := card_union_of_disjoint h
  have hsum : f.dep.card+g.dep.card ≤ n := by
    simpa [← hj] using (f.join g h h₁ h₂).dep.card_le_univ
  rw [delta,sub_eq_zero,← space_join f g h h₁ h₂,Fixture.freq,Fixture.freq,Fixture.freq,hj,
    div_mul_div_comm,div_eq_div_iff (by positivity) (by positivity)]
  simp only [← pow_add]
  congr 1
  omega
end FelixPower

namespace FelixPower
open Finset
open scoped Classical

/-- A power of exponent a+1 and period p starting at i. -/
structure Window (n a : ℕ) where
  i : ℕ
  p : ℕ
  hp : 0 < p
  fits : i+p+a*p ≤ n

def Window.finish {n a : ℕ} (u : Window n a) := u.i+u.p+a*u.p

def Window.rootPos {n a : ℕ} (u : Window n a) (t : Fin n) : Fin n :=
  ⟨u.i + (t.val-u.i)%u.p,by have := u.fits; have := Nat.mod_lt (t.val-u.i) u.hp; omega⟩

def Window.fixture {n a : ℕ} (u : Window n a) : Fixture n where
  dep := (Ico (u.i+u.p) u.finish).attachFin (fun _ h => (mem_Ico.1 h).2.trans_le u.fits)
  root := u.rootPos
  outside t _ := by
    simp only [mem_attachFin,mem_Ico,rootPos,not_and]
    have := Nat.mod_lt (t.val-u.i) u.hp
    omega

lemma Window.mem_dep {n a : ℕ} (u : Window n a) (t : Fin n) :
    t ∈ u.fixture.dep ↔ u.i+u.p ≤ t.val ∧ t.val < u.finish := by
  simp [fixture]

lemma Window.card_dep {n a : ℕ} (u : Window n a) : u.fixture.dep.card = a*u.p := by
  simp [fixture,finish]

lemma Window.frequency {n a : ℕ} (u : Window n a) :
    freq u.fixture.space = 1/(2:ℝ)^(a*u.p) := by
  rw [Fixture.freq, u.card_dep, div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
  congr 1
  have := u.fits
  omega

lemma Window.disjoint_delta {n a b : ℕ} (u : Window n a) (v : Window n b) (h : u.finish ≤ v.i) :
    delta u.fixture.space v.fixture.space = 0 := by
  apply Fixture.delta_zero
  · apply Finset.disjoint_left.2
    intro t hu hv
    exact (not_le_of_gt (u.mem_dep t |>.mp hu).2) (h.trans ((Nat.le_add_right _ _).trans
      ((v.mem_dep t).mp hv).1))
  · intro i hu hv
    have hd := ((v.mem_dep _).mp hv).1
    change v.i+v.p ≤ u.i+(i.val-u.i)%u.p at hd
    have := Nat.mod_lt (i.val-u.i) u.hp
    unfold finish at h
    omega
  · intro i hv hu
    have hd := ((u.mem_dep _).mp hu).2
    change v.i+(i.val-v.i)%v.p < u.finish at hd
    omega
end FelixPower

namespace FelixPower
open Finset
open scoped Classical

def WinOK (n a : ℕ) (p : ℕ × ℕ) : Prop :=
  0<p.2 ∧ p.1+p.2+a*p.2 ≤ n

def wins (n a : ℕ) : Finset (ℕ × ℕ) :=
  ((range n) ×ˢ (Icc 1 n)).filter (fun p => decide (0<p.2 ∧ p.1+p.2+a*p.2 ≤ n))

lemma mem_wins {n a : ℕ} {p : ℕ × ℕ} : p ∈ wins n a ↔ WinOK n a p := by
  rcases p with ⟨i,p⟩
  simp only [wins, mem_filter, mem_product, mem_range, mem_Icc, decide_eq_true_eq, WinOK]
  omega

noncomputable def windowS (n a : ℕ) (p : ℕ × ℕ) : Submodule Bit (Word n) :=
  if h : WinOK n a p then (Window.mk p.1 p.2 h.1 h.2 : Window n a).fixture.space else ⊥

noncomputable def occurrence (n a : ℕ) (w : Word n) : ℝ :=
  ∑ u ∈ wins n a, if w ∈ windowS n a u then 1 else 0

noncomputable def mean (n a : ℕ) : ℝ :=
  (∑ w : Word n, occurrence n a w)/2^n

noncomputable def covariance (n a b : ℕ) : ℝ :=
  (∑ w : Word n, occurrence n a w * occurrence n b w)/2^n - mean n a * mean n b

lemma sum_indicator (n : ℕ) (U : Submodule Bit (Word n)) :
    ∑ w : Word n, (if w ∈ U then (1:ℝ) else 0) = (Nat.card U : ℝ) := by
  rw [← sum_filter,sum_const,nsmul_one,Nat.card_eq_fintype_card,Fintype.card_subtype]

lemma mean_formula (n a : ℕ) : mean n a = ∑ u ∈ wins n a, freq (windowS n a u) := by
  unfold mean occurrence freq
  rw [sum_comm, sum_div]
  simp_rw [sum_indicator]

lemma pair_formula (n a b : ℕ) :
    covariance n a b = ∑ u ∈ wins n a, ∑ v ∈ wins n b, delta (windowS n a u) (windowS n b v) := by
  have raw : (∑ w : Word n, occurrence n a w * occurrence n b w) =
      ∑ u ∈ wins n a, ∑ v ∈ wins n b, (Nat.card ↥(windowS n a u ⊓ windowS n b v) : ℝ) := by
    simp_rw [occurrence, sum_mul]
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    have H (w : Word n) : (if w ∈ windowS n a u then (1:ℝ) else 0) *
        (if w ∈ windowS n b v then (1:ℝ) else 0) =
        (if w ∈ windowS n a u ⊓ windowS n b v then (1:ℝ) else 0) := by
      by_cases h₁ : w ∈ windowS n a u <;> by_cases h₂ : w ∈ windowS n b v <;>
        simp [h₁,h₂]
    simp_rw [H]
    exact sum_indicator _ _
  unfold covariance
  rw [raw,mean_formula,mean_formula, sum_mul]
  simp_rw [mul_sum, sum_div]
  simp only [delta,freq,sum_sub_distrib]

lemma cov_nonneg (n a b : ℕ) : 0 ≤ covariance n a b := by
  rw [pair_formula]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => delta_nonneg _ _

end FelixPower

namespace FelixPower
open Finset
open scoped Classical

lemma one_space_mono {n a b i : ℕ} (hab : a ≤ b) (h : i+1+b ≤ n) :
    windowS n b (i,1) ≤ windowS n a (i,1) := by
  have A : WinOK n a (i,1) := by simp [WinOK]; omega
  have B : WinOK n b (i,1) := by simp [WinOK]; omega
  rw [windowS,dif_pos B,windowS,dif_pos A]
  intro w hw t ht
  apply hw t
  rw [Window.mem_dep] at ht ⊢
  simp only [Window.finish,mul_one] at ht ⊢
  omega

lemma freq_window {n a : ℕ} {u : ℕ × ℕ} (hu : u ∈ wins n a) :
    freq (windowS n a u) = 1/(2:ℝ)^(a*u.2) := by
  rw [windowS,dif_pos (mem_wins.mp hu)]
  exact Window.frequency _

lemma delta_one {n a b i : ℕ} (hab : a ≤ b) (h : i+1+b ≤ n) :
    delta (windowS n a (i,1)) (windowS n b (i,1)) =
      (1/(2:ℝ)^b)*(1-1/(2:ℝ)^a) := by
  have A : (i,1) ∈ wins n a := by rw [mem_wins]; simp [WinOK]; omega
  have B : (i,1) ∈ wins n b := by rw [mem_wins]; simp [WinOK]; omega
  rw [delta,inf_eq_right.mpr (one_space_mono hab h),freq_window A,freq_window B]
  simp only [mul_one]
  ring

lemma cov_lower {n a b : ℕ} (hab : a ≤ b) :
    (n-b : ℕ)*(1/(2:ℝ)^b)*(1-1/(2:ℝ)^a) ≤ covariance n a b := by
  let f (i : ℕ) : ℕ × ℕ := (i,1)
  let t := (range (n-b)).image f
  have A : t ⊆ wins n a := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    rw [mem_wins]
    have := mem_range.mp hi
    simp [WinOK,f]; omega
  have B : t ⊆ wins n b := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    rw [mem_wins]
    have := mem_range.mp hi
    simp [WinOK,f]; omega
  let D (u v : ℕ × ℕ) := delta (windowS n a u) (windowS n b v)
  have H : (∑ u ∈ t, D u u) ≤ ∑ u ∈ wins n a, ∑ v ∈ wins n b, D u v := by
    calc
      _ ≤ ∑ u ∈ t, ∑ v ∈ wins n b, D u v := by
        apply sum_le_sum
        exact fun u hu => single_le_sum (f:=D u) (fun v _ => delta_nonneg _ _) (B hu)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg A (fun u _ _ => sum_nonneg (fun v _ => delta_nonneg _ _))
  rw [pair_formula]
  convert H using 1
  rw [show t = (range (n-b)).image f from rfl, sum_image (by intro i _ j _ h; exact congrArg Prod.fst h)]
  have HH : ∀ i ∈ range (n-b), D (f i) (f i) = (1/(2:ℝ)^b)*(1-1/(2:ℝ)^a) := by
    intro i hi
    exact delta_one hab (by have := mem_range.mp hi; omega)
  rw [sum_congr rfl HH,sum_const,card_range,nsmul_eq_mul]
  ring
end FelixPower

namespace FelixPower
open Finset
open scoped Classical

noncomputable def rho : ℝ := 3/4

lemma envelope (a b p q : ℕ) (ha : 0<a) (hb : 0<b) :
    min (1/(2:ℝ)^(a*p)) (1/(2:ℝ)^(b*q)) ≤ rho^p*rho^q := by
  have comp (i j e : ℕ) (h : j ≤ i) (he : 0<e) :
      1/(2:ℝ)^(e*i) ≤ rho^i*rho^j := by
    have hpow : i ≤ e*i := by nlinarith
    have hr : 0 ≤ rho := by norm_num [rho]
    calc
      _ ≤ 1/(2:ℝ)^i := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hpow)
      _ = ((1/2:ℝ)^i) := by rw [div_pow,one_pow]
      _ ≤ (rho*rho)^i := pow_le_pow_left₀ (by positivity) (by norm_num [rho]) _
      _ = rho^i*rho^i := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr (by norm_num [rho]) h) (pow_nonneg hr _)
  rcases le_total q p with h | h
  · exact (min_le_left _ _).trans (comp p q a h ha)
  · rw [mul_comm (rho^p)]
    exact (min_le_right _ _).trans (comp q p b h hb)

noncomputable def pairWeight (n a b i p j q : ℕ) : ℝ :=
  if WinOK n a (i,p) ∧ WinOK n b (j,q) then delta (windowS n a (i,p)) (windowS n b (j,q)) else 0

lemma pair_padded (n a b : ℕ) :
  covariance n a b = ∑ i ∈ range n, ∑ p ∈ Icc 1 n, ∑ q ∈ Icc 1 n, ∑ j ∈ range n,
      pairWeight n a b i p j q := by
  rw [pair_formula]
  unfold wins
  simp_rw [sum_filter, sum_product]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro p _
  rw [sum_comm (s:=Icc 1 n) (t:=range n)]
  by_cases hi : WinOK n a (i,p)
  · simp only [decide_eq_true_eq,WinOK] at hi ⊢
    rw [if_pos hi]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro q _
    simp [pairWeight,WinOK,hi]
  · have hnot : ¬(0 < p ∧ i+p+a*p ≤ n) := hi
    simp only [decide_eq_true_eq, hnot, if_false]
    simp [pairWeight,hi]

lemma weight_cap (n a b i p j q : ℕ) (ha : 0<a) (hb : 0<b) :
    pairWeight n a b i p j q ≤ rho^p*rho^q := by
  unfold pairWeight
  split_ifs with h
  · exact (delta_le _ _).trans (by rw [freq_window (mem_wins.mpr h.1),freq_window (mem_wins.mpr h.2)]
                                  ; exact envelope a b p q ha hb)
  · unfold rho; positivity

lemma weight_disjoint (n a b i p j q : ℕ) (h : i+p+a*p ≤ j ∨ j+q+b*q ≤ i) :
    pairWeight n a b i p j q = 0 := by
  unfold pairWeight
  split_ifs with hW
  · obtain ⟨hu,hv⟩ := hW
    let u : Window n a := ⟨i,p,hu.1,hu.2⟩
    let v : Window n b := ⟨j,q,hv.1,hv.2⟩
    rw [windowS,dif_pos hu,windowS,dif_pos hv]
    rcases h with h | h
    · exact u.disjoint_delta v h
    · change delta u.fixture.space v.fixture.space = 0
      simpa only [delta, inf_comm, mul_comm] using v.disjoint_delta u h
  · rfl

lemma offset_bound (n a b i p q : ℕ) (ha : 0<a) (hb : 0<b) :
    ∑ j ∈ range n, pairWeight n a b i p j q ≤
      ((p+a*p+q+b*q:ℕ):ℝ) * (rho^p*rho^q) := by
  let s := Ico (i+1-(q+b*q)) (i+p+a*p)
  have h1 : ∀ j ∉ s, pairWeight n a b i p j q = 0 := by
    intro j hj
    apply weight_disjoint
    simp [s] at hj
    omega
  have hh : ((range n).filter (· ∈ s)).card ≤ p+a*p+q+b*q := by
    have hv : (range n).filter (· ∈ s) ⊆ s := by intro j hj; exact (mem_filter.mp hj).2
    have := card_le_card hv
    rw [show s.card = (i+p+a*p)-(i+1-(q+b*q)) from Nat.card_Ico _ _] at this
    omega
  calc
    _ = ∑ j ∈ (range n).filter (· ∈ s), pairWeight n a b i p j q := by
      apply sum_subset (filter_subset _ _) ?_ |>.symm
      intro j hj h
      exact h1 j (by simpa [hj] using h)
    _ ≤ ∑ _j ∈ (range n).filter (· ∈ s), rho^p*rho^q := sum_le_sum (fun j _ => weight_cap _ _ _ _ _ _ _ ha hb)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (by unfold rho; positivity)

end FelixPower

namespace FelixPower
open Finset
open scoped Classical

noncomputable def weight (p : ℕ) : ℝ := ((p:ℝ)+1)*rho^p
noncomputable def weightSum : ℝ := ∑' p : ℕ, weight p

lemma weight_nonneg (p : ℕ) : 0 ≤ weight p := by unfold weight rho; positivity

lemma weight_total (s : Finset ℕ) : ∑ p ∈ s, weight p ≤ weightSum := by
  have hr : ‖rho‖ < 1 := by norm_num [rho]
  have hw : Summable weight := by
    unfold weight
    simpa [add_mul] using ((summable_pow_mul_geometric_of_norm_lt_one 1 hr).add
      (summable_geometric_of_norm_lt_one hr))
  exact hw.sum_le_tsum s (fun i _ => weight_nonneg i)

lemma weightSum_pos : 0 < weightSum := by
  have H := weight_total {0}
  simpa [weight] using (lt_of_lt_of_le (by norm_num [weight]) H)

lemma cov_upper {n a b : ℕ} (ha : 0<a) (hb : 0<b) :
    covariance n a b ≤ (n:ℝ) * (((a:ℝ)+b+2)*weightSum^2) := by
  have hS := weight_total (Icc 1 n)
  have hnon := weightSum_pos.le
  let C : ℝ := (a:ℝ)+b+2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have step (i p q : ℕ) :
      ∑ j ∈ range n, pairWeight n a b i p j q ≤ C*weight p*weight q := by
    refine (offset_bound _ _ _ _ _ _ ha hb).trans ?_
    simp only [Nat.cast_add,Nat.cast_mul]
    unfold weight
    have hpq : (p:ℝ)+a*p+q+b*q ≤ C*((p:ℝ)+1)*((q:ℝ)+1) := by
      dsimp [C]
      nlinarith [show 0 ≤ (a:ℝ)*p*q by positivity, show 0 ≤ (b:ℝ)*p*q by positivity,
        show 0 ≤ (b:ℝ)*p by positivity, show 0 ≤ (a:ℝ)*q by positivity, show 0 ≤ (p:ℝ)*q by positivity]
    calc
      _ ≤ (C*((p:ℝ)+1)*((q:ℝ)+1))*(rho^p*rho^q) :=
        mul_le_mul_of_nonneg_right hpq (by unfold rho; positivity)
      _ = _ := by ring
  rw [pair_padded]
  calc
    _ ≤ ∑ _i ∈ range n, ∑ p ∈ Icc 1 n, ∑ q ∈ Icc 1 n, C*weight p*weight q :=
      sum_le_sum (fun i _ => sum_le_sum (fun p _ => sum_le_sum (fun q _ => step i p q)))
    _ = (n:ℝ)*(C*(∑ p ∈ Icc 1 n, weight p)^2) := by
      simp_rw [← mul_sum]
      rw [sum_const,card_range,nsmul_eq_mul]
      congr 1
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun p _ => weight_nonneg p) hS 2) hC

lemma mean_upper {n a : ℕ} (ha : 0 < a) : mean n a ≤ (n:ℝ)*weightSum := by
  rw [mean_formula]
  have bound (u : ℕ × ℕ) (hu : u ∈ wins n a) : freq (windowS n a u) ≤ weight u.2 := by
    rw [freq_window hu]
    have h := envelope a a u.2 u.2 ha ha
    rw [min_self] at h
    refine h.trans ?_
    unfold weight
    exact mul_le_mul_of_nonneg_right (by
      have hp : rho ^ u.2 ≤ 1 := pow_le_one₀ (by norm_num [rho]) (by norm_num [rho])
      linarith : rho^u.2 ≤ (u.2:ℝ)+1) (by unfold rho; positivity)
  calc
    _ ≤ ∑ u ∈ wins n a, weight u.2 := sum_le_sum bound
    _ ≤ ∑ u ∈ (range n ×ˢ Icc 1 n), weight u.2 := sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun u _ _ => weight_nonneg _)
    _ ≤ _ := by
      simpa [sum_product,nsmul_eq_mul] using
        (mul_le_mul_of_nonneg_left (weight_total (Icc 1 n)) (Nat.cast_nonneg (α:=ℝ) n))

lemma mean_lower (n a : ℕ) : (n-a:ℕ)/(2:ℝ)^a ≤ mean n a := by
  let f (i : ℕ) : ℕ × ℕ := (i,1)
  have hi : (range (n-a)).image f ⊆ wins n a := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    rw [mem_wins]
    have := mem_range.mp hi
    simp [WinOK,f]; omega
  have H := sum_le_sum_of_subset_of_nonneg (f:=fun u => freq (windowS n a u))
    hi (fun u _ _ => (by unfold freq; positivity))
  rw [mean_formula]
  refine le_trans (le_of_eq ?_) H
  rw [sum_image (by intro i _ j _ h; exact congrArg Prod.fst h)]
  rw [sum_congr rfl (g:=fun _ => 1/(2:ℝ)^a) (fun i h => by
    simpa [f] using freq_window (hi (mem_image_of_mem f h))),sum_const,card_range,nsmul_eq_mul]
  ring
end FelixPower

namespace FelixPower
open Finset Filter
open scoped Classical
open OMA.S_mo_166303

lemma actual_counts {n : ℕ} (w : Word n) (a : ℕ) :
    occurrences w (a+1) = occurrence n a w := by
  rw [occurrences,occurrence,wins,sum_filter]
  apply sum_congr rfl
  intro u hu
  rcases u with ⟨i,p⟩
  have hp := (mem_Icc.mp (mem_product.mp hu).2).1
  have hlen : i+(a+1)*p = i+p+a*p := by ring
  rw [show (i,p).1+(a+1)*(i,p).2 = _ from hlen]
  by_cases h : i+p+a*p ≤ n
  · have hok : WinOK n a (i,p) := ⟨hp,h⟩
    have hs : w ∈ windowS n a (i,p) ↔ repeats w (a+1) (i,p) := by
      let u : Window n a := ⟨i,p,hp,h⟩
      rw [windowS,dif_pos hok]
      change (∀ t ∈ u.fixture.dep, w t = w (u.rootPos t)) ↔ _
      simp only [Window.mem_dep,Window.finish,repeats,hlen,u]
      constructor
      · intro H t ht hlt
        have hroot := (u.rootPos t).isLt
        change i+(t.val-i)%p < n at hroot
        simpa [letter,hroot,Window.rootPos,u] using H t ⟨ht,hlt⟩
      · intro H t ht
        have hroot := (u.rootPos t).isLt
        change i+(t.val-i)%p < n at hroot
        simpa [letter,hroot,Window.rootPos,u] using H t ht.1 ht.2
    have hp0 : p ≠ 0 := by change 1 ≤ p at hp; omega
    simp [h,hp0,hs]
  · simp [h]

lemma actual_mean (n a : ℕ) : expectation n (a+1) = mean n a := by
  simp only [expectation,mean,actual_counts]
lemma actual_cov (n a b : ℕ) : cov n (a+1) (b+1) = covariance n a b := by
  simp only [cov,covariance,actual_counts,actual_mean]

lemma cov_symm (n a b : ℕ) : covariance n a b = covariance n b a := by
  unfold covariance
  simp_rw [mul_comm]

lemma linear_mean (a : ℕ) (ha : 0<a) :
    ∃ l u : ℝ, 0<l ∧ 0<u ∧ ∀ᶠ n : ℕ in atTop,
      l*(n:ℝ) ≤ mean n a ∧ mean n a ≤ u*(n:ℝ) := by
  refine ⟨1/(2*(2:ℝ)^a),weightSum,by positivity,weightSum_pos,?_⟩
  filter_upwards [eventually_ge_atTop (2*a)] with n hn
  refine ⟨le_trans ?_ (mean_lower _ _), by simpa only [mul_comm] using mean_upper (n:=n) ha⟩
  rw [Nat.cast_sub (by omega : a ≤ n)]
  have H : (2:ℝ)*a ≤ n := by exact_mod_cast hn
  field_simp
  linarith

lemma linear_cov_of_le (a b : ℕ) (ha : 0<a) (hb : 0<b) (hab : a≤b) :
    ∃ l u : ℝ, 0<l ∧ 0<u ∧ ∀ᶠ n : ℕ in atTop,
      l*(n:ℝ) ≤ covariance n a b ∧ covariance n a b ≤ u*(n:ℝ) := by
  let L := (1/(2:ℝ)^b)*(1-1/(2:ℝ)^a)
  have hL : 0 < L := by
    dsimp [L]
    apply mul_pos (by positivity)
    rw [sub_pos, div_lt_one (by positivity)]
    exact one_lt_pow₀ (by norm_num) ha.ne'
  have hs := weightSum_pos
  refine ⟨L/2,((a:ℝ)+b+2)*weightSum^2,by positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*b)] with n hn
  refine ⟨le_trans ?_ (cov_lower hab), by simpa only [mul_comm] using cov_upper (n:=n) ha hb⟩
  rw [Nat.cast_sub (by omega : b ≤ n)]
  have H : 2*(b:ℝ) ≤ n := by exact_mod_cast hn
  calc
    _ = L*((n:ℝ)/2) := by ring
    _ ≤ L*((n:ℝ)-b) := mul_le_mul_of_nonneg_left (by linarith) hL.le
    _ = _ := by dsimp [L]; ring

lemma linear_cov (a b : ℕ) (ha : 0<a) (hb : 0<b) :
    ∃ l u : ℝ, 0<l ∧ 0<u ∧ ∀ᶠ n : ℕ in atTop,
      l*(n:ℝ) ≤ covariance n a b ∧ covariance n a b ≤ u*(n:ℝ) := by
  rcases le_total a b with h | h
  · exact linear_cov_of_le a b ha hb h
  · simpa only [cov_symm _ b a] using linear_cov_of_le b a hb ha h

/-- For every fixed pair of exponents the absolute covariance has linear
growth. Relative to a single mean it stays bounded above and away from zero,
whereas relative to both means it decays at least inversely in word length. -/
theorem comparison (k l : ℕ) (hk : 2 ≤ k) (hl : 2 ≤ l) :
    ∃ A B D : ℝ, 0<A ∧ 0<B ∧ 0<D ∧ ∀ᶠ n : ℕ in atTop,
      A*(n:ℝ) ≤ cov n k l ∧ cov n k l ≤ B*(n:ℝ) ∧
      A*expectation n k ≤ cov n k l ∧ cov n k l ≤ B*expectation n k ∧
      cov n k l * n ≤ D*(expectation n k * expectation n l) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
  obtain ⟨L,U,hL,hU,hcov⟩ := linear_cov a b (by omega) (by omega)
  obtain ⟨P,Q,hP,hQ,hm⟩ := linear_mean a (by omega)
  obtain ⟨R,S,hR,_,hlm⟩ := linear_mean b (by omega)
  refine ⟨min L (L/Q),max U (U/P),U/(P*R),lt_min hL (by positivity),
    hU.trans_le (le_max_left _ _),by positivity,?_⟩
  filter_upwards [hcov,hm,hlm] with n hc hk hl
  rw [actual_cov,actual_mean,actual_mean]
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hm0 : 0 ≤ mean n a := (mul_nonneg hP.le hn).trans hk.1
  have hml : 0 ≤ mean n b := (mul_nonneg hR.le hn).trans hl.1
  refine ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hn).trans hc.1,
    hc.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn),?_,?_,?_⟩
  · calc
      _ ≤ (L/Q)*mean n a := mul_le_mul_of_nonneg_right (min_le_right _ _) hm0
      _ ≤ (L/Q)*(Q*n) := mul_le_mul_of_nonneg_left hk.2 (by positivity)
      _ = L*n := by field_simp
      _ ≤ _ := hc.1
  · calc
      _ ≤ U*n := hc.2
      _ = (U/P)*(P*n) := by field_simp
      _ ≤ (U/P)*mean n a := mul_le_mul_of_nonneg_left hk.1 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hm0
  · calc
      _ ≤ (U*n)*n := mul_le_mul_of_nonneg_right hc.2 hn
      _ = (U/(P*R))*((P*n)*(R*n)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul hk.1 hl.1 (mul_nonneg hR.le hn) hm0) (by positivity)
end FelixPower

theorem OMA.solution : type_of% @OMA.S_mo_166303.main := FelixPower.comparison
