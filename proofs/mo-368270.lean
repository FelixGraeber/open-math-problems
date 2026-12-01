import OMAStatements.S_mo_368270

/-! Finite hinge sums determine all budget prices and the changes caused by new or perturbed columns. -/

section
open Finset Set
noncomputable section
namespace FelixPrice
open OMA.S_mo_368270
variable {ι : Type*} [Fintype ι]
lemma reduced (a c : ι → ℝ) (B l : ℝ) :
    Price a c B l ↔ 0≤l ∧ ∀ t, 0≤t → cost a c B l ≤ cost a c B t := by
  have hf {t : ℝ} (ht : 0≤t) : feasible a c t (fun i => hinge (a i) (c i) t) :=
    ⟨ht,fun i => ⟨le_max_right _ _,by have := le_max_left (c i - a i*t) 0; unfold hinge; linarith⟩⟩
  have hb {t : ℝ} {z : ι → ℝ} (h : feasible a c t z) : cost a c B t ≤ B*t+∑ i,z i := by
    unfold cost
    apply add_le_add_right
    exact sum_le_sum fun i _ => max_le (by linarith [(h.2 i).2]) (h.2 i).1
  constructor
  · rintro ⟨z,hz,hm⟩
    exact ⟨hz.1,fun t ht => (hb hz).trans (hm t _ (hf ht))⟩
  · rintro ⟨hl,hm⟩
    exact ⟨_,hf hl,fun t w hw => (hm t hw.1).trans (hb hw)⟩

lemma hinges (a c l : ℝ) (ha : 0≤a) (h : ℝ) (hh : 0≤h) :
    -(if a*l<c then a else 0)*h ≤ hinge a c (l+h)-hinge a c l ∧
    (if a*l≤c then a else 0)*h ≤ hinge a c (l-h)-hinge a c l := by
  unfold hinge
  have hp := mul_nonneg ha hh
  constructor
  · split_ifs with e
    · rw [max_eq_left (by linarith : 0≤c-a*l)]
      linarith [le_max_left (c-a*(l+h)) 0]
    · rw [max_eq_right (by linarith : c-a*l≤0)]
      linarith [le_max_right (c-a*(l+h)) 0]
  · split_ifs with e
    · rw [max_eq_left (by linarith : 0≤c-a*l)]
      linarith [le_max_left (c-a*(l-h)) 0]
    · rw [max_eq_right (by linarith : c-a*l≤0)]
      linarith [le_max_right (c-a*(l-h)) 0]

lemma local_hinges (a c l : ℝ) (ha : 0≤a) : ∃ e : ℝ, 0<e ∧ ∀ h, 0≤h → h≤e →
    hinge a c (l+h)-hinge a c l = -(if a*l<c then a else 0)*h ∧
    hinge a c (l-h)-hinge a c l = (if a*l≤c then a else 0)*h := by
  rcases lt_trichotomy (a*l) c with hlt|he|hgt
  · have hp : 0<a+1 := by linarith
    refine ⟨(c-a*l)/(a+1), div_pos (by linarith) hp, fun h hh he => ?_⟩
    have hb := (le_div_iff₀ hp).mp he
    simp only [hinge, if_pos hlt, if_pos hlt.le, max_eq_left (by linarith : 0≤c-a*l),
      max_eq_left (by nlinarith : 0≤c-a*(l+h)), max_eq_left (by nlinarith [mul_nonneg hh ha] : 0≤c-a*(l-h))]
    constructor <;> ring
  · refine ⟨1,by norm_num,fun h hh _ => ?_⟩
    have hp := mul_nonneg ha hh
    simp only [hinge,if_neg (not_lt.mpr he.ge), if_pos he.le,max_eq_right (by linarith : c-a*l≤0),
      max_eq_right (by nlinarith : c-a*(l+h)≤0),max_eq_left (by nlinarith : 0≤c-a*(l-h))]
    constructor <;> nlinarith
  · have hp : 0<a+1 := by linarith
    refine ⟨(a*l-c)/(a+1), div_pos (by linarith) hp, fun h hh he => ?_⟩
    have hb := (le_div_iff₀ hp).mp he
    simp only [hinge, if_neg hgt.not_gt, if_neg hgt.not_ge, max_eq_right (by linarith : c-a*l≤0),
      max_eq_right (by nlinarith [mul_nonneg hh ha] : c-a*(l+h)≤0),
      max_eq_right (by nlinarith : c-a*(l-h)≤0)]
    constructor <;> ring

lemma characterize (a c : ι → ℝ) (ha : ∀ i, 0≤a i) (B l : ℝ) :
    Price a c B l ↔ 0≤l ∧ demand a c l ≤ B ∧ (l=0 ∨ B≤demandTie a c l) := by
  rw [reduced]
  have ex := fun i => local_hinges (a i) (c i) l (ha i)
  choose e he hel using ex
  let s : Finset ℝ := insert 1 (Finset.univ.image e)
  let δ := s.min' (insert_nonempty ..)
  have hδ : 0<δ := by
    have hz : δ∈s := s.min'_mem _
    rcases mem_insert.mp hz with hδ1|hz
    · rw [hδ1]; norm_num
    · obtain ⟨i,_,hi⟩ := mem_image.mp hz; rw [←hi]; exact he i
  have hsmall (i) : δ≤e i := s.min'_le _ (mem_insert_of_mem (mem_image_of_mem e (mem_univ i)))
  have rightEq (h : ℝ) (hh : 0≤h) (hs : h≤δ) :
      cost a c B (l+h)-cost a c B l = (B-demand a c l)*h := by
    unfold cost demand
    rw [sub_mul,Finset.sum_mul]
    have H := Finset.sum_congr (s₁:=univ) rfl (fun i _ => (hel i h hh (hs.trans (hsmall i))).1)
    simp only [Finset.sum_sub_distrib,neg_mul,Finset.sum_neg_distrib] at H
    linarith
  have leftEq (h : ℝ) (hh : 0≤h) (hs : h≤δ) :
      cost a c B (l-h)-cost a c B l = (demandTie a c l-B)*h := by
    unfold cost demandTie
    rw [sub_mul,Finset.sum_mul]
    have H := Finset.sum_congr (s₁:=univ) rfl (fun i _ => (hel i h hh (hs.trans (hsmall i))).2)
    simp only [Finset.sum_sub_distrib] at H
    linarith
  constructor
  · rintro ⟨hl,hm⟩
    refine ⟨hl,?_,?_⟩
    · have H := rightEq δ hδ.le le_rfl
      have hn := hm (l+δ) (by linarith)
      by_contra! h; nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr h) hδ]
    · by_cases hz : l=0
      · exact Or.inl hz
      right
      let h := min l δ
      have hh : 0<h := lt_min (lt_of_le_of_ne hl (Ne.symm hz)) hδ
      have H := leftEq h hh.le (min_le_right ..)
      have hn := hm (l-h) (sub_nonneg.mpr (min_le_left ..))
      by_contra! h'; nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr h') hh]
  · rintro ⟨hl,hr,hc⟩
    refine ⟨hl,fun t ht => ?_⟩
    by_cases hlt : l≤t
    · have H := Finset.sum_le_sum (s:=univ) (fun i _ => (hinges (a i) (c i) l (ha i) (t-l) (sub_nonneg.mpr hlt)).1)
      simp only [add_sub_cancel,neg_mul,Finset.sum_neg_distrib,←Finset.sum_mul,Finset.sum_sub_distrib] at H
      unfold cost; unfold demand at hr
      nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hlt)]
    · rcases hc with rfl|hc
      · contradiction
      have H := Finset.sum_le_sum (s:=univ) (fun i _ => (hinges (a i) (c i) l (ha i) (l-t) (sub_nonneg.mpr (le_of_not_ge hlt))).2)
      simp only [sub_sub_cancel,←Finset.sum_mul,Finset.sum_sub_distrib] at H
      unfold cost; unfold demandTie at hc
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr (le_of_not_ge hlt))]
end FelixPrice
end

section
open Finset Set
noncomputable section
namespace FelixPrice
open OMA.S_mo_368270

lemma price_exists {ι : Type*} [Fintype ι] (a c : ι → ℝ) {B : ℝ} (hB : 0<B) :
    ∃ l, Price a c B l := by
  let R := cost a c B 0 / B + 1
  have hlow (p : ℝ) : B*p ≤ cost a c B p := by
    unfold cost; exact le_add_of_nonneg_right (sum_nonneg fun i _ => le_max_right _ _)
  have h0 : 0≤cost a c B 0 := by simpa using hlow 0
  have hR : 0≤R := by dsimp [R]; positivity
  have hcont : Continuous (cost a c B) := by unfold cost hinge; fun_prop
  obtain ⟨l,hl,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hR) hcont.continuousOn
  refine ⟨l,(reduced a c B l).mpr ⟨hl.1,fun p hp => ?_⟩⟩
  by_cases he : p≤R
  · exact hm ⟨hp,he⟩
  · apply (hm ⟨le_rfl,hR⟩).trans
    apply le_trans _ (hlow p)
    have ht : cost a c B 0/B ≤ p := by dsimp [R] at he; linarith
    simpa only [mul_comm B p] using (div_le_iff₀ hB).mp ht

lemma compare_demand {ι : Type*} [Fintype ι] (a c : ι → ℝ) (ha : ∀ i,0≤a i)
    {l t : ℝ} (h : l<t) : demandTie a c t ≤ demand a c l := by
  apply sum_le_sum
  intro i _
  split_ifs with e f f
  · rfl
  · have h0 : a i=0 := by
      by_contra hn
      have := mul_lt_mul_of_pos_left h (lt_of_le_of_ne (ha i) (Ne.symm hn))
      linarith
    rw [h0]
  · exact ha i
  · rfl

lemma bracket {ι : Type*} [Fintype ι] (a c : ι → ℝ) (ha : ∀ i,0≤a i)
    {B l t p : ℝ} (hP : Price a c B p) (ht : 0≤t)
    (hL : B < demandTie a c l) (hU : demand a c t < B) : l≤p ∧ p≤t := by
  obtain ⟨hp,h1,h2⟩ := (characterize a c ha B p).mp hP
  constructor
  · by_contra! h
    linarith [compare_demand a c ha h]
  · by_contra! h
    rcases h2 with rfl|hh
    · linarith
    · linarith [compare_demand a c ha h]

lemma noisy_bracket {ι κ : Type*} [Fintype ι] [Fintype κ] (a c : ι → ℝ) (a' c' : κ → ℝ)
    (ha : ∀ i,0≤a' i) {B l t p ε : ℝ} (hp : Price a' c' B p) (ht : 0≤t)
    (lo : demandTie a c l - ε ≤ demandTie a' c' l)
    (hi : demand a' c' t ≤ demand a c t + ε)
    (hL : B+ε < demandTie a c l) (hU : demand a c t + ε < B) : l≤p ∧ p≤t :=
  bracket a' c' ha hp ht (by linarith) (hi.trans_lt hU)

lemma added_bracket {ι κ : Type*} [Fintype ι] [Fintype κ] (a c : ι → ℝ) (a' c' : κ → ℝ)
    (ha : ∀ i,0≤a i) (ha' : ∀ j,0≤a' j) {B l t p : ℝ}
    (hp : Price (Sum.elim a a') (Sum.elim c c') B p) (ht : 0≤t)
    (hL : B < demandTie a c l) (hU : demand a c t+(∑ j,a' j) < B) : l≤p ∧ p≤t := by
  apply bracket (Sum.elim a a') (Sum.elim c c') (fun i => by cases i with
    | inl i => exact ha i
    | inr j => exact ha' j) hp ht
  · have hex : demandTie (Sum.elim a a') (Sum.elim c c') l = demandTie a c l + demandTie a' c' l := by
      unfold demandTie; rw [Fintype.sum_sum_type]
      apply congrArg₂ (·+·) <;> apply Finset.sum_congr rfl <;> intro i _
      · by_cases h : a i*l≤c i <;> simp [h]
      · by_cases h : a' i*l≤c' i <;> simp [h]
    rw [hex]
    apply hL.trans_le (le_add_of_nonneg_right _)
    unfold demandTie; apply sum_nonneg; intro j hj
    split_ifs <;> first | exact ha' j | rfl
  · have hex : demand (Sum.elim a a') (Sum.elim c c') t = demand a c t + demand a' c' t := by
      unfold demand; rw [Fintype.sum_sum_type]
      apply congrArg₂ (·+·) <;> apply Finset.sum_congr rfl <;> intro i _
      · by_cases h : a i*t<c i <;> simp [h]
      · by_cases h : a' i*t<c' i <;> simp [h]
    rw [hex]
    apply lt_of_le_of_lt (add_le_add_right _ _) hU
    unfold demand; apply sum_le_sum; intro j hj
    split_ifs <;> first | rfl | exact ha' j

end FelixPrice
end

section
open Finset
noncomputable section
namespace FelixPrice
open OMA.S_mo_368270

lemma coefficient_bracket {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a a' r r' : ι → ℝ) (b w : κ → ℝ) (ha : ∀ i,0<a i) (ha' : ∀ i,0<a' i)
    (hb : ∀ j,0≤b j) {B l t p δ ε : ℝ}
    (hr : ∀ i, |r' i-r i| ≤ δ) (hw : (∑ i, |a' i-a i|) ≤ ε)
    (hp : Price (Sum.elim a' b) (Sum.elim (fun i => a' i*r' i) w) B p) (ht : 0≤t)
    (hL : B+ε < demandTie a (fun i => a i*r i) (l+δ))
    (hU : demand a (fun i => a i*r i) (t-δ) + ε + (∑ j,b j) < B) : l≤p ∧ p≤t := by
  have down (i : ι) : (if l+δ ≤ r i then a i else 0) ≤
      (if l ≤ r' i then a' i else 0) + |a' i-a i| := by
    have h1 := (abs_le.mp (hr i)).1
    have h2 := neg_le_abs (a' i-a i)
    have h3 := abs_nonneg (a' i-a i)
    split_ifs <;> linarith [ha' i]
  have up (i : ι) : (if t < r' i then a' i else 0) ≤
      (if t-δ < r i then a i else 0) + |a' i-a i| := by
    have h1 := (abs_le.mp (hr i)).2
    have h2 := le_abs_self (a' i-a i)
    have h3 := abs_nonneg (a' i-a i)
    split_ifs <;> linarith [ha i]
  apply added_bracket a' _ b w (fun i => (ha' i).le) hb hp ht
  · have hs := Finset.sum_le_sum (s:=univ) (fun i _ => down i)
    rw [Finset.sum_add_distrib] at hs
    simp [demandTie,mul_le_mul_iff_right₀ (ha _)] at hL
    simp [demandTie,mul_le_mul_iff_right₀ (ha' _)]
    linarith
  · have hs := Finset.sum_le_sum (s:=univ) (fun i _ => up i)
    rw [Finset.sum_add_distrib] at hs
    simp [demand,mul_lt_mul_iff_right₀ (ha _)] at hU
    simp [demand,mul_lt_mul_iff_right₀ (ha' _)]
    linarith
end FelixPrice
end

section
open Finset
noncomputable section
namespace FelixPrice
open OMA.S_mo_368270
lemma shift {ι κ : Type*} [Fintype ι] [Fintype κ] (a c : ι → ℝ) (a' c' : κ → ℝ)
    (ha' : ∀ j,0≤a' j) {B p q : ℝ} (hp : Price a c B p)
    (hq : Price (Sum.elim a a') (Sum.elim c c') B q) (hqp : q≤p) :
    Price a c B q ∧ Price (Sum.elim a a') (Sum.elim c c') B p := by
  have h1 := (reduced _ _ _ _).mp hp
  have h2 := (reduced _ _ _ _).mp hq
  have hr (l : ℝ) : cost (Sum.elim a a') (Sum.elim c c') B l =
      cost a c B l + ∑ i, hinge (a' i) (c' i) l := by
    simp [cost,Fintype.sum_sum_type,add_assoc]
  have h3 := h1.2 q h2.1
  have h4 := h2.2 p h1.1
  rw [hr,hr] at h4
  have h5 : (∑ i, hinge (a' i) (c' i) p) ≤ ∑ i,hinge (a' i) (c' i) q := by
    apply sum_le_sum
    intro i _
    exact max_le_max_right _ (sub_le_sub_left (mul_le_mul_of_nonneg_left hqp (ha' i)) _)
  constructor
  · apply (reduced _ _ _ _).mpr
    exact ⟨h2.1,fun l hl => le_trans (by linarith : cost a c B q ≤ cost a c B p) (h1.2 l hl)⟩
  · apply (reduced _ _ _ _).mpr
    refine ⟨h1.1,fun l hl => le_trans ?_ (h2.2 l hl)⟩
    rw [hr,hr]; linarith
end FelixPrice
end

section
open Finset
noncomputable section
namespace FelixPrice
open OMA.S_mo_368270

lemma flat {ι : Type*} [Fintype ι] (a : ι → ℝ) (ha : ∀ i,0<a i) {B K : ℝ} (hB : 0<B)
    (hK : 0<K) (p : ℝ) :
    ( (∑ i,a i) < B → (Price a (fun i => a i*K) B p ↔ p=0)) ∧
    ( B < (∑ i,a i) → (Price a (fun i => a i*K) B p ↔ p=K)) := by
  rw [characterize a _ (fun i => (ha i).le)]
  have hd : demand a (fun i => a i*K) p = if p<K then ∑ i,a i else 0 := by
    by_cases h : p<K <;> simp [demand, mul_lt_mul_iff_right₀ (ha _),h]
  have ht : demandTie a (fun i => a i*K) p = if p≤K then ∑ i,a i else 0 := by
    by_cases h : p≤K <;> simp [demandTie, mul_le_mul_iff_right₀ (ha _),h]
  rw [hd,ht]
  constructor
  · intro h
    constructor
    · rintro ⟨_,_,he|he⟩
      · exact he
      · split at he <;> linarith
    · rintro rfl; simp [hK,h.le]
  · intro h
    constructor
    · rintro ⟨hp,hh,ht⟩
      by_contra! he
      rcases lt_or_gt_of_ne he with lt|gt
      · rw [if_pos lt] at hh; linarith
      · rw [if_neg gt.not_ge] at ht
        rcases ht with ht|ht <;> linarith
    · rintro rfl; simp [hB.le,hK.le,h.le]

theorem arbitrary_jump (n : ℕ) {η K : ℝ} (hη : 0<η) (hK : 0<K) :
    ∃ (a c : Fin (n+1) → ℝ) (a' c' : ℝ),
      (∀ i, 0<a i ∧ 0<c i) ∧ 0<a' ∧ a'<η ∧ 0<c' ∧ c'<η ∧
      (∀ p, Price a c 1 p ↔ p=0) ∧
      (∀ p, Price (Sum.elim a (fun _ : Unit => a')) (Sum.elim c (fun _ : Unit => c')) 1 p ↔ p=K) := by
  let e : ℝ := min (1/4) (η/(4*(K+1)))
  have he : 0<e := lt_min (by norm_num) (by positivity)
  have he1 : e≤1/4 := min_le_left .. 
  have heη : e*(4*(K+1))≤η := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  let a : Fin (n+1) → ℝ := fun _ => (1-e)/(n+1:ℕ)
  have ha (i) : 0<a i := by dsimp [a]; apply div_pos (by linarith) (by positivity)
  let b := Sum.elim a (fun _ : Unit => 2*e)
  have hb : ∀ i, 0<b i := by
    intro i; cases i with
    | inl i => exact ha i
    | inr i => change 0<2*e; positivity
  have hsum : (∑ i,a i) = 1-e := by
    simp [a, Nat.cast_add]; field_simp
  have hsum' : 1 < ∑ i,b i := by
    unfold b; rw [Fintype.sum_sum_type]; simp [hsum]; linarith
  refine ⟨a,fun i => a i*K,2*e,2*e*K,fun i => ⟨ha i,mul_pos (ha i) hK⟩,by positivity,?_,
    by positivity,?_,fun p => (flat a ha zero_lt_one hK p).1 (by linarith),fun p => ?_⟩
  · nlinarith [mul_pos he hK]
  · nlinarith [mul_pos he hK]
  have hce : Sum.elim (fun i => a i*K) (fun _ : Unit => 2*e*K) = fun i => b i*K := by
    funext i; cases i <;> rfl
  rw [hce]; exact (flat b hb zero_lt_one hK p).2 hsum'
end FelixPrice
end

theorem OMA.solution : type_of% @OMA.S_mo_368270.main :=
  ⟨@FelixPrice.price_exists, @FelixPrice.characterize, @FelixPrice.noisy_bracket, @FelixPrice.added_bracket, @FelixPrice.coefficient_bracket, @FelixPrice.shift, @FelixPrice.arbitrary_jump⟩
