import OMAStatements.S_mo_342932

/-!
Each finite block has one prescribed power sum of absolute value at least one. To cancel
another odd moment of degree j, append the doubled entries and sufficiently many copies of
the negated entries. Scaling down controls every partial sum inside a block and repeating the
block restores the prescribed moment. Concatenating blocks that target each excluded degree
infinitely often gives the required sequence.
-/

namespace OMA.MO342932

open Filter
open scoped Topology BigOperators


def moment (L : List ℝ) (j : ℕ) : ℝ := (L.map (fun x => x^j)).sum

private theorem moment_append (L T : List ℝ) (j : ℕ) :
    moment (L ++ T) j = moment L j + moment T j := by simp [moment]

private theorem moment_scale (L : List ℝ) (t : ℝ) (j : ℕ) :
    moment (L.map (t*·)) j = t^j * moment L j := by
  induction L with
  | nil => simp [moment]
  | cons a l ih =>
    simp only [List.map_cons, moment, List.sum_cons, mul_pow, mul_add] at ih ⊢
    rw [ih]

private theorem moment_repeat (L : List ℝ) (b j : ℕ) :
    moment (List.replicate b L).flatten j = b * moment L j := by
  induction b with
  | zero => simp [moment]
  | succ b ih => rw [List.replicate_succ, List.flatten_cons, moment_append, ih]; push_cast; ring

private theorem repeat_prefix (L : List ℝ) (j : ℕ) (h : moment L j = 0) (b r : ℕ) :
    ∃ q, moment ((List.replicate b L).flatten.take r) j = moment (L.take q) j := by
  induction b generalizing r with
  | zero => exact ⟨0,by simp [moment]⟩
  | succ b ih =>
    rw [List.replicate_succ, List.flatten_cons, List.take_append, moment_append]
    by_cases hr : r ≤ L.length
    · exact ⟨r,by simp [Nat.sub_eq_zero_of_le hr, moment]⟩
    · obtain ⟨q,hq⟩ := ih (r-L.length)
      exact ⟨q,by simpa [List.take_of_length_le (by omega : L.length ≤ r),h] using hq⟩

private theorem raw_exists (k n : ℕ) : ∃ L : List ℝ,
    moment L k ≠ 0 ∧ ∀ j ≤ n, Odd j → j ≠ k → moment L j = 0 := by
  induction n with
  | zero => exact ⟨[1],by simp [moment],by simp⟩
  | succ n ih =>
    obtain ⟨L,hL,hold⟩ := ih
    by_cases hkn : n+1 = k
    · refine ⟨L,hL,?_⟩
      intro j hj ho hne
      exact hold j (by omega) ho hne
    let T := (L.map (2*·)) ++ (List.replicate (2^(n+1)) (L.map ((-1)*·))).flatten
    have hT (j : ℕ) : moment T j =
        ((2:ℝ)^j + (2:ℝ)^(n+1) * (-1)^j) * moment L j := by
      dsimp only [T]
      rw [moment_append, moment_repeat, moment_scale, moment_scale]
      push_cast
      ring
    refine ⟨T,?_,?_⟩
    · rw [hT]; apply mul_ne_zero _ hL
      rcases Nat.even_or_odd k with he|ho
      · rw [he.neg_one_pow]; positivity
      · rw [ho.neg_one_pow, mul_neg_one]
        intro hh
        have neq : (2:ℝ)^k ≠ 2^(n+1) := by
          intro heq
          exact hkn ((pow_right_injective₀ (by norm_num : (0:ℝ)<2) (by norm_num) heq).symm)
        exact neq (by linarith)
    · intro j hj ho hne
      rw [hT]
      by_cases hnew : j = n+1
      · subst j; rw [ho.neg_one_pow]; ring
      · rw [hold j (by omega) ho hne, mul_zero]

theorem stage_exists (n k : ℕ) (_hk₁ : 0 < k) (_hkn : k ≤ n) :
    ∃ L : List ℝ, 1 ≤ |moment L k| ∧
      ∀ j, 0 < j → j ≤ n → Odd j → j ≠ k →
        moment L j = 0 ∧ ∀ r, |moment (L.take r) j| ≤ 1 / ((n : ℝ)+1) := by
  obtain ⟨L,hk,hh⟩ := raw_exists k n
  let f (z : Fin (n+1) × Fin (L.length+1)) : ℝ := |moment (L.take z.2) z.1|
  obtain ⟨C,hC⟩ := Finite.bddAbove_range f
  let M := max 1 C
  have hM : 1 ≤ M := le_max_left _ _
  let E : ℝ := 1 / ((n:ℝ)+1)
  have hE : 0 < E := by dsimp [E]; positivity
  let t := min 1 (E / M)
  have ht : 0 < t := lt_min (by norm_num) (div_pos hE (by linarith))
  have hsmall : t*M ≤ E := (le_div_iff₀ (by linarith : 0 < M)).mp (min_le_right _ _)
  have hb (j : ℕ) (hj : j ≤ n) (r : ℕ) : |moment (L.take r) j| ≤ M := by
    have h := hC (Set.mem_range_self (f := f)
      (⟨j,by omega⟩, ⟨min r L.length,by omega⟩))
    dsimp [f] at h
    rw [List.take_eq_take_min (i:=r)]
    exact h.trans (le_max_right _ _)
  let W := L.map (t*·)
  have hW (j : ℕ) : moment W j = t^j * moment L j := moment_scale ..
  have hWk : 0 < |moment W k| := abs_pos.mpr (by rw [hW]; exact mul_ne_zero (pow_ne_zero _ ht.ne') hk)
  obtain ⟨b,hb₁⟩ := exists_nat_gt (1/|moment W k|)
  refine ⟨(List.replicate b W).flatten,?_,?_⟩
  · rw [moment_repeat, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact ((div_lt_iff₀ hWk).mp hb₁).le
  · intro j hj hjn ho hne
    have hwj : moment W j = 0 := by rw [hW, hh j hjn ho hne, mul_zero]
    refine ⟨by rw [moment_repeat, hwj, mul_zero],?_⟩
    intro r
    obtain ⟨q, hq⟩ := repeat_prefix W j hwj b r
    rw [hq]; dsimp only [W]
    rw [← List.map_take, moment_scale, abs_mul, abs_of_nonneg (pow_nonneg ht.le j)]
    exact (mul_le_mul (pow_le_of_le_one ht.le (min_le_left _ _) hj.ne')
      (hb j hjn q) (abs_nonneg _) ht.le).trans hsmall



private def boundary (L : ℕ → List ℝ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => boundary L n + (L n).length

private theorem glue (moment : List ℝ → ℕ → ℝ)
    (hMom : ∀ l j, moment l j = (l.map (fun x => x ^ j)).sum)
    (L : ℕ → List ℝ) (hL : ∀ n, 0 < (L n).length) :
    ∃ x : ℕ → ℝ, ∀ n r k, r ≤ (L n).length →
      (∑ t ∈ Finset.range (boundary L n + r), x t ^ k) =
        (∑ t ∈ Finset.range (boundary L n), x t ^ k) + moment ((L n).take r) k := by
  classical
  have hmono : StrictMono (boundary L) := strictMono_nat_of_lt_succ fun n => by
    change boundary L n < boundary L n + (L n).length
    have := hL n
    omega
  have hex (t : ℕ) : ∃ n, t < boundary L (n+1) :=
    ⟨t, (Nat.lt_succ_self t).trans_le (hmono.id_le (t+1))⟩
  let loc (t : ℕ) := Nat.find (hex t)
  have which (n r : ℕ) (hr : r < (L n).length) : loc (boundary L n + r) = n := by
    apply Nat.le_antisymm
    · apply Nat.find_min'
      change boundary L n + r < boundary L n + (L n).length
      omega
    · by_contra! bad
      have h := Nat.find_spec (hex (boundary L n + r))
      have h' := hmono.monotone (Nat.succ_le_of_lt bad)
      change boundary L n + r < boundary L (loc (boundary L n + r) + 1) at h
      change boundary L (loc (boundary L n + r) + 1) ≤ boundary L n at h'
      omega
  let x (t : ℕ) := (L (loc t)).getD (t - boundary L (loc t)) 0
  refine ⟨x, ?_⟩
  intro n r k hr
  induction r with
  | zero => simp [hMom]
  | succ r ih =>
    have hh : r < (L n).length := by omega
    rw [Nat.add_succ, Finset.sum_range_succ, ih (by omega), List.take_succ_eq_append_getElem hh]
    simp only [hMom, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, add_zero, ← add_assoc]
    have hget : x (boundary L n + r) = (L n)[r] := by
      simp [x, which n r hh, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hh]
    rw [hget]

private theorem combine_stages (moment : List ℝ → ℕ → ℝ)
    (hMom : ∀ l j, moment l j = (l.map (fun x => x ^ j)).sum)
    (hstage : ∀ n k : ℕ, 0 < k → k ≤ n → ∃ L : List ℝ, 1 ≤ |moment L k| ∧
      ∀ j, 0 < j → j ≤ n → Odd j → j ≠ k →
        moment L j = 0 ∧ ∀ r, |moment (L.take r) j| ≤ 1 / ((n : ℝ) + 1))
    (S : Set ℕ) (hS : ∀ k ∈ S, 0 < k ∧ Odd k) :
    ∃ x : ℕ → ℝ, ∀ k : ℕ, 0 < k →
      ((∃ z : ℝ, Tendsto (fun N => ∑ i ∈ Finset.range N, x i ^ k) atTop (𝓝 z)) ↔ k ∈ S) := by
  classical
  let target (n : ℕ) := if n.unpair.1 + 1 ∈ S then 2 else n.unpair.1 + 1
  have hnot (n : ℕ) : target n ∉ S := by
    dsimp [target]
    split_ifs with h
    · intro htwo
      have := (hS 2 htwo).2
      exact (by decide : ¬Odd 2) this
    · exact h
  have stages (n : ℕ) := hstage (n+2) (target n)
    (by simp [target]; split <;> omega) (by have := Nat.unpair_left_le n; dsimp [target]; split <;> omega)
  choose L htarget hgood using stages
  have hL n : 0 < (L n).length := by
    by_contra! h
    have hn : L n = [] := List.length_eq_zero_iff.mp (by omega)
    have := htarget n
    norm_num [hn, hMom] at this
  obtain ⟨x, hx⟩ := glue moment hMom L hL
  let B := boundary L
  have hmono : StrictMono B := strictMono_nat_of_lt_succ fun n => by
    change boundary L n < boundary L n + (L n).length
    exact Nat.lt_add_of_pos_right (hL n)
  have hbr (t : ℕ) : ∃ n, B n ≤ t ∧ t < B (n+1) := by
    have he : ∃ n, t < B (n+1) := ⟨t, (Nat.lt_succ_self _).trans_le (hmono.id_le _)⟩
    refine ⟨Nat.find he, ?_, Nat.find_spec he⟩
    cases h : Nat.find he with
    | zero => simp [B, boundary]
    | succ d =>
      have hmin := Nat.find_min he (show d < Nat.find he by omega)
      exact Nat.le_of_not_gt hmin
  refine ⟨x, fun k hk => ?_⟩
  let psums (t : ℕ) := ∑ i ∈ Finset.range t, x i ^ k
  have whole (n : ℕ) : psums (B (n+1)) = psums (B n) + moment (L n) k := by
    simpa only [B, boundary, List.take_length] using hx n (L n).length k le_rfl
  constructor
  · rintro ⟨z, hz⟩
    by_contra hbad
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hz) (1/3) (by norm_num)
    let n := Nat.pair (k-1) N
    have htarget' : target n = k := by
      have hpred : k-1+1 = k := by omega
      simp [target, n, Nat.unpair_pair, hpred, hbad]
    have hn : N ≤ n := Nat.right_le_pair _ _
    have h₀ := hN (B n) (hn.trans (hmono.id_le n))
    have h₁ := hN (B (n+1)) (hn.trans ((Nat.le_succ _).trans (hmono.id_le _)))
    have hbig : 1 ≤ |moment (L n) k| := htarget' ▸ htarget n
    change dist (psums (B n)) z < 1/3 at h₀
    change dist (psums (B (n+1))) z < 1/3 at h₁
    have ht := dist_triangle_right (psums (B (n+1))) (psums (B n)) z
    rw [Real.dist_eq, whole, add_sub_cancel_left] at ht
    rw [whole] at h₁
    linarith
  · intro hkin
    have hvan (n : ℕ) (hn : k ≤ n) := hgood n k hk (by omega) (hS k hkin).2
      (fun h => hnot n (h ▸ hkin))
    have constant (n : ℕ) (hn : k ≤ n) : psums (B n) = psums (B k) := by
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ n hn ih => rw [whole, (hvan n hn).1, add_zero, ih]
    refine ⟨psums (B k), Metric.tendsto_atTop.mpr ?_⟩
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨B (max N k), fun t ht => ?_⟩
    obtain ⟨n, hnt, htn⟩ := hbr t
    have hn : max N k ≤ n := by
      by_contra! h
      exact (not_le_of_gt htn) ((hmono.monotone (Nat.succ_le_of_lt h)).trans ht)
    have hr : t - B n ≤ (L n).length := by
      change t < B n + (L n).length at htn
      omega
    have hx' := hx n (t - B n) k hr
    change psums (B n + (t - B n)) = psums (B n) + _ at hx'
    rw [Nat.add_sub_of_le hnt, constant n ((le_max_right _ _).trans hn)] at hx'
    change dist (psums t) (psums (B k)) < ε
    rw [Real.dist_eq, hx', add_sub_cancel_left]
    apply lt_of_le_of_lt ((hvan n ((le_max_right _ _).trans hn)).2 _) _
    apply lt_of_le_of_lt _ hN
    apply one_div_le_one_div_of_le (by positivity)
    have hle : N ≤ n + 2 := by omega
    exact_mod_cast Nat.add_le_add_right hle 1

end OMA.MO342932

theorem OMA.solution : type_of% @OMA.S_mo_342932.main :=
  OMA.MO342932.combine_stages OMA.MO342932.moment (fun _ _ => rfl) OMA.MO342932.stage_exists
