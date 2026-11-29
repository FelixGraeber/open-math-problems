import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1 (mem_pf fac_one single_dvd odd_dvd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul zmod_ne_one)

-- The multiplicative order of 5 modulo P is P - 1.
private theorem prime_witness : Nat.Prime 6279254532097 := by
  refine lucas_primality 6279254532097 (5 : ZMod 6279254532097) ?_ (fun q hq hd => ?_)
  · rw [show 6279254532097 - 1 = 6279254532096 by decide]
    reduce_mod_char
  · rw [show 6279254532097 - 1 = ([2^13, 3^1, 7^1, 13^1, 109^1, 25759^1] : List ℕ).prod by decide] at hd
    obtain ⟨x, hx, hdiv⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hdiv)
      subst hq'
      rw [show (6279254532097 - 1) / 2 = 3139627266048 by decide]
      have hv : (5 : ZMod 6279254532097) ^ 3139627266048 = ((6279254532096 : ℕ) : ZMod 6279254532097) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by decide)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hdiv)
      subst hq'
      rw [show (6279254532097 - 1) / 3 = 2093084844032 by decide]
      have hv : (5 : ZMod 6279254532097) ^ 2093084844032 = ((1475408459794 : ℕ) : ZMod 6279254532097) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by decide)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hdiv)
      subst hq'
      rw [show (6279254532097 - 1) / 7 = 897036361728 by decide]
      have hv : (5 : ZMod 6279254532097) ^ 897036361728 = ((885270046481 : ℕ) : ZMod 6279254532097) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by decide)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hdiv)
      subst hq'
      rw [show (6279254532097 - 1) / 13 = 483019579392 by decide]
      have hv : (5 : ZMod 6279254532097) ^ 483019579392 = ((5998750354137 : ℕ) : ZMod 6279254532097) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by decide)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hdiv)
      subst hq'
      rw [show (6279254532097 - 1) / 109 = 57607839744 by decide]
      have hv : (5 : ZMod 6279254532097) ^ 57607839744 = ((1668662298265 : ℕ) : ZMod 6279254532097) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by decide)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hdiv)
      subst hq'
      rw [show (6279254532097 - 1) / 25759 = 243769344 by decide]
      have hv : (5 : ZMod 6279254532097) ^ 243769344 = ((2358453595967 : ℕ) : ZMod 6279254532097) := by
        push_cast
        reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by decide)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R2.H1 := by
  refine ⟨0, ?_⟩
  intro n h hS _ _ _ _ _ _ hres _ _ _ _ he
  exfalso
  have hn := h.2.ne'
  have h53 : 53 ∈ n.primeFactors := mem_pf hn (by norm_num)
    ((by decide : 53 ∣ 53 ^ 2).trans ((hS 53).mpr rfl).2.2)
  have hroot : 6279254532097 ∣ (1 : ℕ) + 53 ^ 4096 := by decide +kernel
  have hm : 6279254532097 ∣ 2 * n :=
    (hroot.trans (one_add_pow_dvd_of_odd_mul (z := 53) (e0 := 4096) he)).trans
      (single_dvd h h53)
  have hP : 6279254532097 ∈ n.primeFactors :=
    mem_pf hn prime_witness (odd_dvd (by decide) hm)
  have hfactor := single_dvd h hP
  rw [fac_one hn hS hP (by decide) (by decide), pow_one] at hfactor
  have hc : 6761 ∣ 2 * n := (by decide : 6761 ∣ 1 + 6279254532097).trans hfactor
  have hc' : 6761 ∈ n.primeFactors := mem_pf hn (by norm_num) (odd_dvd (by decide) hc)
  exact (by decide : 6761 % 3 ≠ 1) (hres 6761 hc' (by decide) (by decide) (by decide) (by decide)).1
