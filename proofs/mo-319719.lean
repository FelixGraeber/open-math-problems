import OMAStatements.S_mo_319719
import Mathlib

open OMA.S_mo_319719

namespace HarmonicBalance

private lemma mono_h : StrictMono (fun n : ℕ => (harmonic n : ℝ)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [harmonic_succ]
  push_cast
  apply lt_add_of_pos_right
  positivity

private lemma mono_d {c : ℝ} (hc : 0 ≤ c) : StrictMono (discrepancy c) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hm := mono_h (Nat.lt_succ_self n)
  have hd : c / ((n : ℝ) + 1 + 1) ≤ c / (n + 1) :=
    div_le_div_of_nonneg_left hc (by positivity) (by linarith)
  simp only [discrepancy, Nat.cast_succ]
  dsimp at hm
  linarith

private lemma balance (c : ℝ) (n : ℕ) :
    (discrepancy c n + discrepancy c (n+1)) * ((n+1)*(n+2)/(2*n+3) : ℝ) =
    threshold n - c := by
  unfold discrepancy threshold
  push_cast
  field_simp
  ring

private lemma abs_cmp {x y : ℝ} (h : x < y) : (|x| ≤ |y| ↔ 0 ≤ x+y) := by
  rw [← sq_le_sq₀ (abs_nonneg x) (abs_nonneg y), sq_abs, sq_abs]
  constructor
  · contrapose!
    intro hn
    nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr h) hn]
  · intro hn
    nlinarith [mul_nonneg (sub_nonneg.mpr h.le) hn]

private lemma abs_rev {x y : ℝ} (h : x < y) : (|y| ≤ |x| ↔ x+y ≤ 0) := by
  rw [← abs_neg y, ← abs_neg x, abs_cmp (neg_lt_neg h)]
  constructor <;> intro <;> linarith

private lemma comp_next (c : ℝ) (n : ℕ) :
    (0 ≤ discrepancy c n + discrepancy c (n+1)) ↔ c ≤ threshold n := by
  have hp : 0 < ((n+1)*(n+2)/(2*n+3) : ℝ) := by positivity
  rw [← sub_nonneg (b := c) (a := threshold n), ← balance c n]
  exact (mul_nonneg_iff_of_pos_right hp).symm

private lemma comp_prev (c : ℝ) (n : ℕ) :
    (discrepancy c n + discrepancy c (n+1) ≤ 0) ↔ threshold n ≤ c := by
  have hp : 0 < ((n+1)*(n+2)/(2*n+3) : ℝ) := by positivity
  rw [← sub_nonpos (a := threshold n) (b := c), ← balance c n]
  constructor
  · exact fun h => mul_nonpos_of_nonpos_of_nonneg h hp.le
  · intro h
    by_contra! hneg
    exact (not_lt_of_ge h) (mul_pos hneg hp)

/-- Exact threshold test for all minimizers, including ties and k = 0. -/
theorem minimizes_iff {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    (∀ m, |discrepancy c k| ≤ |discrepancy c m|) ↔
      c ≤ threshold k ∧ ∀ j, j+1=k → threshold j ≤ c := by
  have h := mono_d hc
  constructor
  · intro ha
    refine ⟨(comp_next c k).mp ((abs_cmp (h (Nat.lt_succ_self k))).mp (ha _)), ?_⟩
    rintro j rfl
    exact (comp_prev c j).mp ((abs_rev (h (Nat.lt_succ_self j))).mp (ha _))
  · rintro ⟨hnext,hprev⟩ m
    rcases lt_trichotomy k m with hkm | rfl | hmk
    · apply (abs_cmp (h hkm)).mpr
      have hp := (comp_next c k).mpr hnext
      have h₁ := h.monotone (show k+1 ≤ m by omega)
      linarith
    · rfl
    · obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
      apply (abs_rev (h hmk)).mpr
      have hp := (comp_prev c j).mpr (hprev j rfl)
      have h₁ := h.monotone (show m ≤ j by omega)
      linarith

theorem threshold_strictMono : StrictMono threshold := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h0 (m : ℕ) : 0 ≤ (harmonic m : ℝ) := by
    simpa using mono_h.monotone (Nat.zero_le m)
  have ht : 0 ≤ threshold n := by unfold threshold; positivity [h0 n, h0 (n+1)]
  have hm := mono_d ht
  have hsum := (comp_next (threshold n) n).mpr le_rfl
  have hstep₁ := hm (Nat.lt_succ_self n)
  have hstep₂ := hm (Nat.lt_succ_self (n+1))
  by_contra! hn
  have hsum₂ := (comp_prev (threshold n) (n+1)).mpr hn
  linarith

theorem exists_threshold (c : ℝ) : ∃ n : ℕ, c ≤ threshold n := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max 0 c)
  have hc : c < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
  have hkpos : (0 : ℝ) < k := lt_of_le_of_lt (le_max_left _ _) hk
  have hk₁ : 1 ≤ k := by exact_mod_cast (show 0 < k by exact_mod_cast hkpos)
  have hh (m : ℕ) (hm : 1 ≤ m) : (1 : ℝ) ≤ harmonic m := by
    simpa [harmonic_succ] using mono_h.monotone hm
  have hd (m : ℕ) (hm : k ≤ m) : 0 ≤ discrepancy c m := by
    have hm₁ := hh m (hk₁.trans hm)
    have hcm : c ≤ (m : ℝ) := le_trans hc.le (by exact_mod_cast hm)
    have he : c / ((m : ℝ) + 1) ≤ 1 := by
      apply (div_le_iff₀ (by positivity : 0 < (m : ℝ) + 1)).mpr
      linarith
    unfold discrepancy
    linarith
  exact ⟨k, (comp_next c k).mp (add_nonneg (hd k le_rfl) (hd _ (Nat.le_succ _)))⟩

/-- The first threshold at or above c gives the least minimizing index. -/
theorem first_threshold_minimizes {c : ℝ} (hc : 0 ≤ c) :
    IsLeast {k : ℕ | ∀ m, |discrepancy c k| ≤ |discrepancy c m|}
      (Nat.find (exists_threshold c)) := by
  let k := Nat.find (exists_threshold c)
  change IsLeast _ k
  constructor
  · apply (minimizes_iff hc k).mpr
    refine ⟨Nat.find_spec (exists_threshold c), ?_⟩
    rintro j hj
    have hjk : j < k := by omega
    exact (lt_of_not_ge (Nat.find_min (exists_threshold c) hjk)).le
  · intro j hj
    exact Nat.find_min' (exists_threshold c) ((minimizes_iff hc j).mp hj).1

private lemma exact_mono : StrictMono (fun k : ℕ => ((k : ℚ) + 1) * harmonic k) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hn : 0 ≤ harmonic n := by
    exact_mod_cast (show (0 : ℝ) ≤ (harmonic n : ℝ) by simpa using mono_h.monotone (Nat.zero_le n))
  rw [harmonic_succ]
  push_cast
  have h : 0 < ((n : ℚ) + 1)⁻¹ := by positivity
  nlinarith [mul_nonneg (show (0 : ℚ) ≤ n by positivity) h.le]

end HarmonicBalance

theorem OMA.solution : type_of% @OMA.S_mo_319719.main := by
  refine ⟨⟨HarmonicBalance.exact_mono, ?_⟩, HarmonicBalance.threshold_strictMono, ?_⟩
  · intro c n m hn hm
    apply HarmonicBalance.exact_mono.injective
    have hn' := (eq_div_iff (by positivity : (n : ℚ) + 1 ≠ 0)).mp hn
    have hm' := (eq_div_iff (by positivity : (m : ℚ) + 1 ≠ 0)).mp hm
    dsimp
    linarith [mul_comm (harmonic n) ((n : ℚ) + 1), mul_comm (harmonic m) ((m : ℚ) + 1)]
  · intro c hc
    exact ⟨HarmonicBalance.exists_threshold c, HarmonicBalance.minimizes_iff hc.le⟩
