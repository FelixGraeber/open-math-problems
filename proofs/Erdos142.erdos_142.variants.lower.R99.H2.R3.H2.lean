import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H2_R3

-- Step Erdos142.erdos_142.variants.lower.R99.H2.R3.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R99.H2.R3
-- Credit: @dogaozden

namespace ODStep_Erdos142_erdos_142_variants_lower_R99_H2_R3_H2

open EuclideanGeometry 
open scoped BigOperators Classical

/-! Opus-D (@dogaozden): basic facts about `Erdos142.r` (max AP-free subset of `[1, N]`). -/

private lemma od_free_empty (k : ℕ) : ((∅ : Finset ℕ) : Set ℕ).IsAPOfLengthFree (k : ℕ∞) := by
  intro t ht hap
  have h0 : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
  subst h0
  obtain ⟨a, d, hc, -⟩ := hap
  rw [← hc]
  change Set.encard (∅ : Set ℕ) ≤ 1
  simp

private lemma od_free_mono {s t : Set ℕ} {l : ℕ∞} (h : t ⊆ s) (hs : s.IsAPOfLengthFree l) :
    t.IsAPOfLengthFree l :=
  fun u hu hap => hs u (hu.trans h) hap

private lemma od_ap_shift {t : Set ℕ} {l : ℕ∞} (c : ℕ) (h : t.IsAPOfLength l) :
    ((· + c) '' t).IsAPOfLength l := by
  obtain ⟨a, d, hcard, heq⟩ := h
  refine ⟨a + c, d, ?_, ?_⟩
  · rw [← hcard]
    first
    | exact (add_left_injective c).encard_image t
    | exact Function.Injective.encard_image (add_left_injective c) t
    | (change Set.encard _ = Set.encard _; exact (add_left_injective c).encard_image t)
  · rw [heq]
    ext x
    simp only [Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨y, ⟨n, hn, rfl⟩, rfl⟩
      exact ⟨n, hn, by simp only [smul_eq_mul]; ring⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨a + n • d, ⟨n, hn, rfl⟩, by simp only [smul_eq_mul]; ring⟩

private lemma od_r_le {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree (k : ℕ∞)) : S.card ≤ Erdos142.r k N := by
  show S.card ≤ Set.IsAPOfLengthFree.maxCard k N
  unfold Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro x ⟨T, hT, -, rfl⟩
    simpa using Finset.card_le_card hT
  · exact ⟨S, hS, hf, rfl⟩

private lemma od_r_leN (k N : ℕ) : Erdos142.r k N ≤ N := by
  show Set.IsAPOfLengthFree.maxCard k N ≤ _
  unfold Set.IsAPOfLengthFree.maxCard
  apply csSup_le
  · exact ⟨0, ∅, Finset.empty_subset _, od_free_empty k, rfl⟩
  · rintro x ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS

private lemma od_r_mono (k : ℕ) {N N' : ℕ} (h : N ≤ N') : Erdos142.r k N ≤ Erdos142.r k N' := by
  show Set.IsAPOfLengthFree.maxCard k N ≤ _
  conv_lhs => unfold Set.IsAPOfLengthFree.maxCard
  apply csSup_le
  · exact ⟨0, ∅, Finset.empty_subset _, od_free_empty k, rfl⟩
  · rintro x ⟨S, hS, hf, rfl⟩
    exact od_r_le (hS.trans (Finset.Icc_subset_Icc le_rfl h)) hf

private lemma od_r_add (k n m : ℕ) : Erdos142.r k (n + m) ≤ Erdos142.r k n + Erdos142.r k m := by
  show Set.IsAPOfLengthFree.maxCard k (n + m) ≤ _
  conv_lhs => unfold Set.IsAPOfLengthFree.maxCard
  apply csSup_le
  · exact ⟨0, ∅, Finset.empty_subset _, od_free_empty k, rfl⟩
  · rintro x ⟨S, hS, hf, rfl⟩
    have hsplit : (S.filter (fun x => x ≤ n)).card + (S.filter (fun x => ¬ x ≤ n)).card = S.card := by
      first
      | exact Finset.card_filter_add_card_filter_not (s := S) (fun x => x ≤ n)
      | exact Finset.filter_card_add_filter_neg_card_eq_card (fun x => x ≤ n)
      | exact Finset.card_filter_add_card_filter_compl (s := S) (fun x => x ≤ n)
    have h1 : (S.filter (fun x => x ≤ n)).card ≤ Erdos142.r k n := by
      apply od_r_le
      · intro x hx
        obtain ⟨hxS, hxn⟩ := Finset.mem_filter.mp hx
        have := Finset.mem_Icc.mp (hS hxS)
        exact Finset.mem_Icc.mpr ⟨this.1, hxn⟩
      · refine od_free_mono ?_ hf
        intro x hx
        exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
    have h2 : (S.filter (fun x => ¬ x ≤ n)).card ≤ Erdos142.r k m := by
      have hinj : Set.InjOn (fun x => x - n) ((S.filter (fun x => ¬ x ≤ n) : Finset ℕ) : Set ℕ) := by
        intro a ha b hb hab
        have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
        simp only at hab
        omega
      rw [← Finset.card_image_of_injOn hinj]
      apply od_r_le
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        have h := Finset.mem_filter.mp hx
        have := Finset.mem_Icc.mp (hS h.1)
        rw [Finset.mem_Icc]
        omega
      · intro t ht hap
        apply hf ((· + n) '' t)
        · rintro _ ⟨y, hy, rfl⟩
          have hy' := ht hy
          rw [Finset.coe_image] at hy'
          obtain ⟨x, hx, rfl⟩ := hy'
          have h := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
          have hx' : x - n + n = x := by omega
          show x - n + n ∈ (S : Set ℕ)
          rw [hx']
          exact Finset.mem_coe.mpr h.1
        · exact od_ap_shift n hap
    omega

private lemma od_r_mul (k q b : ℕ) : Erdos142.r k (q * b) ≤ q * Erdos142.r k b := by
  induction q with
  | zero => simpa using od_r_leN k 0
  | succ q ih =>
    rw [add_mul, one_mul, add_mul, one_mul]
    exact (od_r_add k _ _).trans (Nat.add_le_add_right ih _)

private lemma od_free_shift {S : Set ℕ} {l : ℕ∞} (c : ℕ) (hS : S.IsAPOfLengthFree l) :
    ((· + c) '' S).IsAPOfLengthFree l := by
  intro u hu hap
  by_contra hl
  rw [not_le] at hl
  obtain ⟨a, d, hcard, heq⟩ := hap
  have hau : a ∈ u := by
    rw [heq]
    exact ⟨0, lt_trans (by norm_num : ((0 : ℕ) : ℕ∞) < 1) hl, by simp⟩
  have hge : ∀ x ∈ u, c ≤ x := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := hu hx
    show c ≤ y + c
    omega
  have hac := hge a hau
  have hinj : Set.InjOn (· - c) u := by
    intro x hx y hy hxy
    have := hge x hx
    have := hge y hy
    simp only at hxy
    omega
  refine absurd (hS ((· - c) '' u) ?_ ⟨a - c, d, ?_, ?_⟩) (not_le.mpr hl)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hu hx
    show y + c - c ∈ S
    rwa [Nat.add_sub_cancel]
  · rw [← hcard]
    first
    | exact hinj.encard_image
    | exact Set.InjOn.encard_image hinj
  · rw [heq]
    ext x
    simp only [Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨y, ⟨n, hn, rfl⟩, rfl⟩
      refine ⟨n, hn, ?_⟩
      simp only [smul_eq_mul]
      generalize n * d = m
      omega
    · rintro ⟨n, hn, rfl⟩
      refine ⟨a + n • d, ⟨n, hn, rfl⟩, ?_⟩
      simp only [smul_eq_mul]
      generalize n * d = m
      omega

private lemma od_r_mem (k N : ℕ) : ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧
    (S : Set ℕ).IsAPOfLengthFree (k : ℕ∞) ∧ S.card = Erdos142.r k N := by
  have hne : Set.Nonempty {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 N)
      (_ : (S : Set ℕ).IsAPOfLengthFree (k : ℕ∞))} := ⟨0, ∅, Finset.empty_subset _, od_free_empty k, rfl⟩
  have hb : BddAbove {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 N)
      (_ : (S : Set ℕ).IsAPOfLengthFree (k : ℕ∞))} := by
    refine ⟨N, ?_⟩
    rintro x ⟨T, hT, -, rfl⟩
    simpa using Finset.card_le_card hT
  obtain ⟨S, hS, hf, h⟩ := Nat.sSup_mem hne hb
  exact ⟨S, hS, hf, h⟩

private lemma od_free_of_shift {A : Set ℕ} {l : ℕ∞} (c : ℕ) (h : ((· + c) '' A).IsAPOfLengthFree l) :
    A.IsAPOfLengthFree l :=
  fun u hu hap => h _ (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hu hx, rfl⟩) (od_ap_shift c hap)

private lemma od_avg (k N : ℕ) (hN : 0 < N) (w : ℕ → ℝ) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ (A : Set ℕ).IsAPOfLengthFree (k : ℕ∞) ∧
      (Erdos142.r k N : ℝ) * (∑ n ∈ Finset.Icc 1 N, w n) ≤ (2 * N : ℝ) * ∑ n ∈ A, w n := by
  classical
  obtain ⟨S, hS, hf, hc⟩ := od_r_mem k N
  obtain ⟨At, hAt⟩ : ∃ At : ℕ → Finset ℕ, At = fun t =>
      (S.filter (fun s => N < s + t ∧ s + t ≤ 2 * N)).image (fun s => s + t - N) := ⟨_, rfl⟩
  have hAsub : ∀ t, At t ⊆ Finset.Icc 1 N := by
    intro t y hy
    rw [hAt] at hy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
    have := (Finset.mem_filter.mp hs).2
    rw [Finset.mem_Icc]
    omega
  have hAfree : ∀ t, ((At t : Finset ℕ) : Set ℕ).IsAPOfLengthFree (k : ℕ∞) := by
    intro t
    apply od_free_of_shift N
    refine od_free_mono ?_ (od_free_shift t hf)
    rintro _ ⟨x, hx, rfl⟩
    have hx' := Finset.mem_coe.mp hx
    rw [hAt] at hx'
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx'
    have h := Finset.mem_filter.mp hs
    refine ⟨s, Finset.mem_coe.mpr h.1, ?_⟩
    show s + t = s + t - N + N
    omega
  have hsumA : ∀ t, ∑ n ∈ At t, w n =
      ∑ s ∈ S, if (N < s + t ∧ s + t ≤ 2 * N) then w (s + t - N) else 0 := by
    intro t
    rw [hAt]
    simp only
    rw [Finset.sum_image, Finset.sum_filter]
    intro a ha b hb hab
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hb).2
    simp only at hab
    omega
  have hinner : ∀ s ∈ S, ∑ t ∈ Finset.range (2 * N),
      (if (N < s + t ∧ s + t ≤ 2 * N) then w (s + t - N) else 0) = ∑ n ∈ Finset.Icc 1 N, w n := by
    intro s hs
    have hs' := Finset.mem_Icc.mp (hS hs)
    rw [← Finset.sum_filter]
    apply Finset.sum_nbij' (fun t => s + t - N) (fun n => n + N - s)
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Finset.mem_coe] at ht ⊢
      omega
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Finset.mem_coe] at hn ⊢
      omega
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Finset.mem_coe] at ht ⊢
      omega
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Finset.mem_coe] at hn ⊢
      omega
    · intro t ht
      rfl
  have htotal : ∑ t ∈ Finset.range (2 * N), ∑ n ∈ At t, w n =
      (Erdos142.r k N : ℝ) * ∑ n ∈ Finset.Icc 1 N, w n := by
    rw [Finset.sum_congr rfl (fun t _ => hsumA t), Finset.sum_comm,
      Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, hc]
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image (Finset.range (2 * N))
    (fun t => ∑ n ∈ At t, w n) ⟨0, Finset.mem_range.mpr (by omega)⟩
  refine ⟨At t, hAsub t, hAfree t, ?_⟩
  calc (Erdos142.r k N : ℝ) * ∑ n ∈ Finset.Icc 1 N, w n
      = ∑ t' ∈ Finset.range (2 * N), ∑ n ∈ At t', w n := htotal.symm
    _ ≤ ∑ t' ∈ Finset.range (2 * N), ∑ n ∈ At t, w n := Finset.sum_le_sum hmax
    _ = (2 * N : ℝ) * ∑ n ∈ At t, w n := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

theorem leaf : OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R3.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R3.H2
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (10 : ℝ)
  filter_upwards [hlog, Filter.eventually_ge_atTop 1] with N hlogN hN1
  have hlN : (10 : ℝ) ≤ Real.log (N : ℝ) := hlogN
  intro k hk
  obtain ⟨B, hB, hf, hineq⟩ := od_avg k N (by omega)
    (fun n => if Nat.sqrt N < n then ((n : ℝ))⁻¹ else 0)
  refine ⟨B.filter (fun n => Nat.sqrt N < n), ?_,
    od_free_mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)) hf, ?_⟩
  · intro x hx
    obtain ⟨hxB, hxs⟩ := Finset.mem_filter.mp hx
    have := Finset.mem_Icc.mp (hB hxB)
    exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
  · have hH : ∀ n : ℕ, ((harmonic n : ℚ) : ℝ) = ∑ i ∈ Finset.Icc 1 n, ((i : ℝ))⁻¹ := by
      intro n
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun n => Nat.sqrt N < n)
      (fun n => ((n : ℝ))⁻¹)
    have hlow : (Finset.Icc 1 N).filter (fun n => ¬ Nat.sqrt N < n) = Finset.Icc 1 (Nat.sqrt N) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc, not_lt]
      have := Nat.sqrt_le_self N
      constructor
      · intro h; omega
      · intro h; omega
    rw [hlow] at hsplit
    have hHN := log_add_one_le_harmonic N
    have hHs := harmonic_le_one_add_log (Nat.sqrt N)
    rw [hH] at hHN hHs
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hlogNN : Real.log (N : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_le_log hNpos (by push_cast; linarith)
    have hls : Real.log (Nat.sqrt N : ℝ) ≤ Real.log (N : ℝ) / 2 := by
      rcases Nat.eq_zero_or_pos (Nat.sqrt N) with h0 | hpos
      · rw [h0]; simp; linarith
      · have hsq : ((Nat.sqrt N : ℝ)) ^ 2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
        have hp : (0 : ℝ) < (Nat.sqrt N : ℝ) := by exact_mod_cast hpos
        have := Real.log_le_log (by positivity) hsq
        rw [Real.log_pow] at this
        push_cast at this
        linarith
    have hw : ∑ n ∈ Finset.Icc 1 N, (if Nat.sqrt N < n then ((n : ℝ))⁻¹ else 0) =
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.sqrt N < n), ((n : ℝ))⁻¹ :=
      (Finset.sum_filter _ _).symm
    have hBsum : ∑ n ∈ B, (if Nat.sqrt N < n then ((n : ℝ))⁻¹ else 0) =
        ∑ a ∈ B.filter (fun n => Nat.sqrt N < n), ((a : ℝ))⁻¹ :=
      (Finset.sum_filter _ _).symm
    have hsum : (2 / 5) * Real.log N ≤
        ∑ n ∈ Finset.Icc 1 N, (if Nat.sqrt N < n then ((n : ℝ))⁻¹ else 0) := by
      rw [hw]; linarith
    rw [← hBsum]
    have hr : (0 : ℝ) ≤ (Erdos142.r k N : ℝ) := Nat.cast_nonneg _
    have hm := mul_le_mul_of_nonneg_left hsum hr
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hm, hineq]

end ODStep_Erdos142_erdos_142_variants_lower_R99_H2_R3_H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R3.H2 := ODStep_Erdos142_erdos_142_variants_lower_R99_H2_R3_H2.leaf
