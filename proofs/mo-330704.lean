import OMAStatements.S_mo_330704

/-! Exact negative multinomial marginals, finite inversion, and the two threshold minima. -/
namespace FelixBins330704
open OMA.S_mo_330704
variable {n c : ℕ}

lemma weight_tag (h s : ℕ) {f d : ℚ} (hf : f ≠ 0) (hd : d ≠ 0) :
    weight h s f d = weight (h+1) s f d * d * (h+1) / (h+1+s:ℕ) := by
  unfold weight
  rw [show h+1+s=(h+s)+1 by omega, Nat.factorial_succ (h+s),Nat.factorial_succ h,pow_succ d (h+s+1)]
  push_cast
  have hn : (h:ℚ)+s+1 ≠ 0 := by positivity
  have hc : (h.factorial:ℚ) ≠ 0 := by positivity
  field_simp

lemma weight_other (h s a : ℕ) {f d : ℚ} (hf : f ≠ 0) (hd : d ≠ 0) :
    weight h s f d = weight h (s+1) ((a+1)*f) d * d * (a+1) / (h+(s+1):ℕ) := by
  unfold weight
  rw [← Nat.add_assoc h s 1,Nat.factorial_succ (h+s),pow_succ d (h+s+1)]
  push_cast
  have hn : (h:ℚ)+s+1 ≠ 0 := by positivity
  have hc : (h.factorial:ℚ) ≠ 0 := by positivity
  field_simp

lemma stop_zero {n c : ℕ} (fuel : ℕ) (x : State n c) (g : State n c → ℚ) :
    stop fuel 0 x g = g x := by cases fuel <;> simp [stop]

lemma total_drop {n c : ℕ} (x : State n c) {i : Fin n} (hi : i∈active x) :
    total (drop x i) + 1 = total x := by
  have hi' : 0 < (x i).val := (Finset.mem_filter.mp hi).2
  unfold total
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j => (x j).val) (Finset.mem_univ i)]
  have hh : ∑ j ∈ Finset.univ.erase i, ((drop x i) j).val =
      ∑ j ∈ Finset.univ.erase i, (x j).val := Finset.sum_congr rfl fun j hj => by
        simp [drop,Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [hh]
  simp [drop]
  omega

lemma mark_pos {a : State n c} {i : Fin n} : i∈marked a ↔ 0<(a i).val := by simp [marked,active]

lemma active_pos {x : State n c} {i : Fin n} : i∈active x ↔ 0<(x i).val := by simp [active]

lemma fac_pos (a x : State n c) : 0<facProd a x :=
  Finset.prod_pos fun i _ => by positivity

lemma drop_le (x : State n c) (i j : Fin n) : ((drop x i) j).val ≤ (x j).val := by
  by_cases hh : j=i
  · subst j; simp [drop]
  · simp [drop,Function.update_of_ne hh]

lemma feasible_of_drop {a x : State n c} {i : Fin n} (hh : feasible a (drop x i)) :
    feasible a x := fun j hj => (hh j hj).trans (drop_le x i j)

lemma exact_zero_of_infeasible {a x : State n c} (hh : ¬feasible a x) : exactTest a x=0 := by
  unfold exactTest
  apply if_neg
  intro hf
  exact hh fun j hj => (congrArg Fin.val (hf j (mark_pos.mp hj).ne')).ge

lemma gap_zero_test {a x : State n c} (hf : feasible a x) :
    exactTest a x = if gapSum a x = 0 then 1 else 0 := by
  classical
  have he : (∀ i, (a i).val ≠ 0 → x i = a i) ↔ gapSum a x=0 := by
    rw [gapSum,Finset.sum_eq_zero_iff]
    constructor
    · intro hh i hi
      simp [gap,hh i (mark_pos.mp hi).ne']
    · intro hh i hi
      apply Fin.ext
      have hi' := mark_pos.mpr (Nat.pos_of_ne_zero hi)
      have hx := hf i hi'
      have hz := hh i hi'
      unfold gap at hz
      omega
  unfold exactTest
  simp only [he]

lemma drop_outside {a x : State n c} {i : Fin n} (hu : i∉marked a) (hf : feasible a x) :
    feasible a (drop x i) ∧ gapSum a (drop x i)=gapSum a x ∧ facProd a (drop x i)=facProd a x := by
  have hh : ∀ j∈marked a, drop x i j=x j := fun j hj =>
    Function.update_of_ne (show j ≠ i from fun h => hu (h ▸ hj)) _ _
  refine ⟨fun j hj => by rw [hh j hj]; exact hf j hj,?_,?_⟩
  · exact Finset.sum_congr rfl fun j hj => by simp [gap,hh j hj]
  · exact Finset.prod_congr rfl fun j hj => by simp [gap,hh j hj]

lemma drop_exhausted {a x : State n c} {i : Fin n} (hi : i∈marked a) (hf : feasible a x)
    (hs : gap a x i=0) : ¬feasible a (drop x i) := by
  intro hd
  have he := hd i hi
  have ha := mark_pos.mp hi
  have h := hf i hi
  simp [drop] at he
  unfold gap at hs
  omega

lemma drop_positive {a x : State n c} {i : Fin n} (hi : i∈marked a) (hf : feasible a x)
    (hp : 0<gap a x i) :
    feasible a (drop x i) ∧ gapSum a x=gapSum a (drop x i)+1 ∧
      gap a x i=gap a (drop x i) i+1 ∧
      facProd a x=(gap a x i : ℚ)*facProd a (drop x i) := by
  have hh : gap a x i=gap a (drop x i) i+1 := by simp [gap,drop] at hp ⊢; omega
  have he : ∀ j∈(marked a).erase i, drop x i j=x j := fun j hj =>
    Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
  refine ⟨?_,?_,hh,?_⟩
  · intro j hj
    by_cases e : j=i
    · subst j; simp [gap,drop] at hp ⊢; omega
    · simpa [drop,Function.update_of_ne e] using hf j hj
  · unfold gapSum
    rw [← Finset.add_sum_erase _ _ hi,← Finset.add_sum_erase _ (gap a (drop x i)) hi]
    have hm : ∑ j ∈ (marked a).erase i, gap a (drop x i) j = ∑ j ∈ (marked a).erase i, gap a x j :=
      Finset.sum_congr rfl fun j hj => by simp [gap,he j hj]
    rw [hm,hh]; omega
  · unfold facProd
    rw [← Finset.mul_prod_erase _ _ hi,
      ← Finset.mul_prod_erase _ (fun j => ((gap a (drop x i) j).factorial:ℚ)) hi]
    have hm : ∏ j ∈ (marked a).erase i, ((gap a (drop x i) j).factorial:ℚ) =
        ∏ j ∈ (marked a).erase i, ((gap a x j).factorial:ℚ) :=
      Finset.prod_congr rfl fun j hj => by simp [gap,he j hj]
    rw [hm,hh,Nat.factorial_succ]; push_cast; ring

lemma marginal_infeasible (h : ℕ) {a x : State n c} (hh : ¬feasible a x) : marginal h a x=0 := by
  cases h <;> simp [marginal,hh,exact_zero_of_infeasible hh]

lemma mark_subset {a x : State n c} (hf : feasible a x) : marked a ⊆ active x := fun i hi =>
  active_pos.mpr ((mark_pos.mp hi).trans_le (hf i hi))

lemma remaining_factor {a x : State n c} (hs : gapSum a x=0) : facProd a x=1 := by
  rw [gapSum,Finset.sum_eq_zero_iff] at hs
  exact Finset.prod_eq_one fun i hi => by simp [hs i hi]

lemma marginal_succ (h : ℕ) (a x : State n c) :
    marginal (h+1) a x * ((active x).card+1 : ℚ) =
      marginal h a x + ∑ i ∈ active x, marginal (h+1) a (drop x i) := by
  classical
  by_cases hf : feasible a x
  swap
  · rw [marginal_infeasible _ hf,marginal_infeasible _ hf]
    simp [marginal_infeasible _ (fun hh => hf (feasible_of_drop hh))]
  let s := gapSum a x
  let f := facProd a x
  let d : ℚ := (marked a).card+1
  let w := weight h s f d
  let u := w*d/(h+s:ℕ)
  have hd : 0<d := by dsimp [d]; positivity
  have hw : marginal (h+1) a x=w := by simp [marginal,hf,w,s,f,d]
  have out : ∀ i∈active x \ marked a, marginal (h+1) a (drop x i)=w := by
    intro i hi
    obtain ⟨hz,h1,h2⟩ := drop_outside (Finset.mem_sdiff.mp hi).2 hf
    simp [marginal,hz,h1,h2,w,s,f,d]
  have pin : ∀ i∈marked a, marginal (h+1) a (drop x i) = (gap a x i:ℚ)*u := by
    intro i hi
    by_cases hz : gap a x i=0
    · rw [hz,marginal_infeasible _ (drop_exhausted hi hf hz)]; simp
    obtain ⟨hf',hs,hj,hprod⟩ := drop_positive hi hf (Nat.pos_of_ne_zero hz)
    simp only [marginal,Nat.add_eq_zero_iff,one_ne_zero,and_false,if_false,hf',if_true,Nat.add_sub_cancel]
    dsimp [u,w,s,f]
    rw [hs,hprod,hj]
    push_cast
    have hh := weight_other h (gapSum a (drop x i)) (gap a (drop x i) i)
      (fac_pos a (drop x i)).ne' hd.ne'
    push_cast at hh
    convert hh using 1; ring
  have hout : ∑ i ∈ active x \ marked a, marginal (h+1) a (drop x i) =
      (((active x).card:ℚ)-(marked a).card)*w := by
    rw [Finset.sum_congr rfl out,Finset.sum_const,nsmul_eq_mul,Finset.card_sdiff_of_subset (mark_subset hf),
      Nat.cast_sub (Finset.card_le_card (mark_subset hf))]
  have hin : ∑ i∈marked a, marginal (h+1) a (drop x i) = (s:ℚ)*u := by
    rw [Finset.sum_congr rfl pin,← Finset.sum_mul]
    congr 1
    exact (Nat.cast_sum _ _).symm
  rw [← Finset.sum_sdiff (mark_subset hf),hout,hin,hw]
  by_cases hz : h+s=0
  · obtain ⟨rfl,hs⟩ := Nat.add_eq_zero_iff.mp hz
    have hs' : gapSum a x=0 := hs
    have hh : marginal 0 a x=1 := by simp [marginal,gap_zero_test hf,hs']
    have ww : w=1/d := by simp [w,s,f,hs',remaining_factor hs',weight]
    rw [hh,ww,hs]; simp only [Nat.cast_zero,zero_mul,add_zero]
    dsimp [d]; field_simp; ring
  · have htag : marginal h a x=(h:ℚ)*u := by
      cases h with
      | zero =>
        have hs' : gapSum a x ≠ 0 := by simpa [s] using hz
        simp [marginal,gap_zero_test hf,hs']
      | succ h =>
        have hh := weight_tag h s (fac_pos a x).ne' hd.ne'
        simp only [marginal,Nat.succ_ne_zero,if_false,hf,if_true,Nat.add_sub_cancel]
        dsimp [u,w,f,s]
        push_cast at hh ⊢
        convert hh using 1; ring
    rw [htag]
    have he : ((h:ℚ)+s) ≠ 0 := by exact_mod_cast hz
    have hh : ((h:ℚ)+s)*u = w*d := by dsimp [u]; push_cast; field_simp
    dsimp [d] at hh
    linarith only [hh]

lemma stop_marginal {fuel h : ℕ} (a x : State n c) (hf : h+total x≤fuel) :
    stop fuel h x (exactTest a) = marginal h a x := by
  induction fuel generalizing h x with
  | zero =>
    have hh : h=0 := by omega
    simp [hh,stop,marginal]
  | succ fuel ih =>
    cases h with
    | zero => simp [stop,marginal]
    | succ h =>
      simp only [stop,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
      rw [ih x (by omega)]
      have hd : ∀ i∈active x, stop fuel (h+1) (drop x i) (exactTest a) =
          marginal (h+1) a (drop x i) := fun i hi => ih _ (by have := total_drop x hi; omega)
      rw [Finset.sum_congr rfl hd]
      apply (div_eq_iff (by positivity)).2
      exact (marginal_succ h a x).symm

lemma entry_inverse (b y : Fin (c+1)) :
    ∑ a : Fin (c+1), coefficient b a * testEntry a y = if b=y then 1 else 0 := by
  classical
  by_cases hb : b=0
  · subst b
    by_cases hy : y=0
    · subst y
      have he (a : Fin (c+1)) : coefficient 0 a * testEntry a 0 = if a=0 then 1 else 0 := by
        by_cases h : a=0 <;> simp [coefficient,testEntry,h]
      simp [he]
    · have he (a : Fin (c+1)) : coefficient 0 a * testEntry a y =
          (if a=0 then 1 else 0)-(if a=y then 1 else 0) := by
        by_cases ha : a=0 <;> by_cases hh : a=y <;> simp_all [coefficient,testEntry]
      simp [he,Finset.sum_sub_distrib,Ne.symm hy]
  · have he (a : Fin (c+1)) : coefficient b a * testEntry a y =
        if a=b then (if b=y then 1 else 0) else 0 := by
      by_cases ha : a=b <;> simp_all [coefficient,testEntry]
    simp [he]

lemma full_test (a y : State n c) : exactTest a y = ∏ i, testEntry (a i) (y i) := by
  classical
  unfold exactTest
  split_ifs with ht
  · symm
    apply Finset.prod_eq_one
    intro i _
    by_cases hh : (a i).val=0
    · simp [testEntry,hh]
    · simp [testEntry,(ht i hh)]
  · push Not at ht
    obtain ⟨i,hi,hy⟩ := ht
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [testEntry,hi,hy.symm,or_self,if_false]

lemma atom_inverse (b y : State n c) :
    (if b=y then (1:ℚ) else 0) = ∑ a : State n c, signedCoeff b a * exactTest a y := by
  classical
  have hh : (if b=y then (1:ℚ) else 0) = ∏ i, (if b i=y i then (1:ℚ) else 0) := by
    by_cases he : b=y
    · simp [he]
    · rw [if_neg he]
      obtain ⟨i,hi⟩ : ∃ i,b i≠y i := by
        by_contra! h; exact he (funext h)
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm
  rw [hh]
  simp_rw [← entry_inverse]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [signedCoeff,full_test,Finset.prod_mul_distrib]

lemma stop_sum {ι : Type*} (s : Finset ι) (fuel h : ℕ) (x : State n c)
    (a : ι → ℚ) (g : ι → State n c → ℚ) :
    stop fuel h x (fun y => ∑ j∈s, a j * g j y) =
      ∑ j∈s, a j * stop fuel h x (g j) := by
  induction fuel generalizing h x with
  | zero =>
    by_cases hh : h=0 <;> simp [stop,hh]
  | succ fuel ih =>
    by_cases hh : h=0
    · simp [stop,hh]
    simp only [stop,if_neg hh]
    simp_rw [ih]
    rw [Finset.sum_comm (s:=active x),← Finset.sum_add_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_sum]
    ring

lemma atom_formula (fuel h : ℕ) (x b : State n c) (hf : h+total x≤fuel) :
    stop fuel h x (fun y => if b=y then 1 else 0) = atom h x b := by
  simp_rw [atom_inverse]
  rw [stop_sum]
  simp only [atom,stop_marginal _ _ hf]

lemma law_formula (fuel h : ℕ) (x : State n c) (g : State n c → ℚ) (hf : h+total x≤fuel) :
    stop fuel h x g = ∑ b : State n c, g b * atom h x b := by
  classical
  have hh : g=(fun y => ∑ b : State n c, g b * (if b=y then 1 else 0)) := by
    funext y
    simp [mul_ite]
  conv_lhs => rw [hh]
  rw [stop_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [atom_formula _ _ _ _ hf]

lemma stop_congr (fuel h : ℕ) (x : State n c) {f g : State n c → ℚ}
    (he : ∀ y, total y ≤ total x → f y=g y) : stop fuel h x f = stop fuel h x g := by
  induction fuel generalizing h x with
  | zero => by_cases hh : h=0 <;> simp [stop,hh,he x le_rfl]
  | succ fuel ih =>
    by_cases hh : h=0
    · simp [stop,hh,he x le_rfl]
    simp only [stop,if_neg hh]
    rw [ih _ _ he]
    congr 2
    exact Finset.sum_congr rfl fun i hi => ih _ _ fun y hy => he y
      (hy.trans (by have := total_drop x hi; omega))

lemma stop_zero_fun (fuel h : ℕ) (x : State n c) : stop fuel h x (fun _ => 0)=0 := by
  induction fuel generalizing h x with
  | zero => simp [stop]
  | succ fuel ih => simp [stop,ih]

lemma hit_stop {fuel : ℕ} (t h : ℕ) (x : State n c) (hf : h+total x≤fuel) :
    hit t h x = stop fuel h x (byTime h (total x) t) := by
  induction fuel generalizing t h x with
  | zero =>
    have hh : h=0 := by omega
    subst h
    cases t <;> simp [stop,hit,byTime]
  | succ fuel ih =>
    cases h with
    | zero => cases t <;> simp [hit,stop,byTime]
    | succ h =>
      cases t with
      | zero =>
        rw [hit,if_neg (by omega)]
        apply (stop_zero_fun _ _ _).symm.trans
        apply stop_congr
        intro y hy
        simp [byTime]; omega
      | succ t =>
        simp only [hit,stop,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
        have hbase := ih t h x (by omega)
        have heq : byTime (n:=n) (c:=c) (h+1) (total x) (t+1) = byTime h (total x) t := by
          funext y
          have he : h+1+total x ≤ t+1+total y ↔ h+total x ≤ t+total y := by omega
          simp only [byTime,he]
        rw [heq,hbase]
        congr 2
        apply Finset.sum_congr rfl
        intro i hi
        have hdrop := total_drop x hi
        have IH := ih t (h+1) (drop x i) (by omega)
        rw [IH]
        apply congrArg (stop fuel (h+1) (drop x i))
        funext y
        have he : h+1+total (drop x i) ≤ t+total y ↔ h+total x ≤ t+total y := by omega
        simp only [byTime,he]

lemma hit_closed (t h : ℕ) (x : State n c) : hit t h x=closedHit t h x := by
  rw [hit_stop t h x (le_rfl : h+total x ≤ h+total x),law_formula _ _ _ _ le_rfl]
  rfl

lemma stop_one {fuel h : ℕ} (x : State n c) (hf : h+total x≤fuel) :
    stop fuel h x (fun _ => 1) = 1 := by
  induction fuel generalizing x h with
  | zero =>
    have hh : h=0 := by omega
    simp [stop,hh]
  | succ fuel ih =>
    cases h with
    | zero => simp [stop]
    | succ h =>
      simp only [stop,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
      have he : ∀ i∈active x, stop fuel (h+1) (drop x i) (fun _ => 1) = 1 :=
        fun i hi => ih _ (by have := total_drop x hi; omega)
      rw [ih _ (by omega),Finset.sum_congr rfl he,Finset.sum_const]
      simp [add_comm]; positivity

lemma hit_eventually_full (h : ℕ) (x : State n c) : hit (h+total x) h x=1 := by
  rw [hit_stop _ _ _ le_rfl]
  convert stop_one (h:=h) x le_rfl using 2
  funext y
  simp [byTime]

lemma count_eq (n c h t : ℕ) : expectedCount n c h t=formulaCount n c h t := by
  simp [expectedCount,formulaCount,hit_closed]

lemma empty_total (n c : ℕ) : total (emptyBins n c)=n*c := by simp [total,emptyBins]

lemma cutoff_spec {n c h q : ℕ} (hq : q≤n+1) : correctCutoff n c h q := by
  let B := h+n*c
  let s := (Finset.range B).filter (fun t => (q:ℚ)≤formulaCount n c h t)
  let k := cutoff n c h q
  have hB : expectedCount n c h B = (n+1:ℕ) := by
    have ht := hit_eventually_full h (emptyBins n c)
    rw [empty_total] at ht
    simp [B,expectedCount,ht]
  have hBase : (q:ℚ) ≤ expectedCount n c h B := hB ▸ (by exact_mod_cast hq)
  have hkmem : k∈insert B s := Finset.min'_mem _ _
  have hkB : k≤B := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hk0 : (q:ℚ)≤expectedCount n c h k := by
    rcases Finset.mem_insert.mp hkmem with hh|hh
    · rwa [hh]
    · rw [count_eq]; exact (Finset.mem_filter.mp hh).2
  have hleast : ∀ j : ℕ,(q:ℚ)≤expectedCount n c h j → k≤j := by
    intro j hj
    by_cases hlt : j<B
    · have hjs : j∈s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt,(count_eq n c h j) ▸ hj⟩
      exact Finset.min'_le _ _ (Finset.mem_insert_of_mem hjs)
    · exact hkB.trans (le_of_not_gt hlt)
  exact ⟨hkB,hk0,fun j hj => lt_of_not_ge (fun hh => hj.not_ge (hleast j hh)),
    fun m => ⟨fun hm => ⟨k,hm,hk0⟩,fun ⟨j,hj,hh⟩ => (hleast j hh).trans hj⟩⟩

theorem answer : (∀ n c h t : ℕ, h≤c → expectedCount n c h t=formulaCount n c h t) ∧
    (∀ n c q : ℕ, Even c → 0<q → q≤n+1 →
      correctCutoff n c (c/2) q ∧ correctCutoff n c c q) :=
  ⟨fun n c h t _ => count_eq n c h t,fun _ _ _ _ _ hq => ⟨cutoff_spec hq,cutoff_spec hq⟩⟩

end FelixBins330704

theorem OMA.solution : type_of% @OMA.S_mo_330704.main := by
  refine ⟨?_, FelixBins330704.answer⟩
  intro n c h _ b
  exact FelixBins330704.atom_formula _ _ _ _ le_rfl
