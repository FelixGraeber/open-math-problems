import OMAStatements.S_oeis_a344409

-- Credit: @FelixGraeber
open OMA.S_oeis_a344409

namespace A344409Proof

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem wide_class_numbers : wideClassNumber 40500 = 3 ∧ wideClassNumber 10125 = 1 := by
  decide +kernel

private theorem disc_five (a b c d : ZMod 5) (h : cubicDisc a b c d = 0) :
    (a = 0 ∧ b = 0) ∨ ∃ t : Fin 5,
      cubicValue a b c d (t.val : ZMod 5) 1 = 0 ∧
      cubicTangent a b c d (t.val : ZMod 5) 1 1 0 = 0 := by
  revert a b c d
  decide +kernel

private theorem leading_five (a b c d : ℤ) (h : (125 : ℤ) ∣ cubicDisc a b c d)
    (hc : (5 : ℤ) ∣ c) (hd : (5 : ℤ) ∣ d)
    (hab : ¬ ((5 : ℤ) ∣ a ∧ (5 : ℤ) ∣ b)) : (25 : ℤ) ∣ d := by
  rcases hc with ⟨C, rfl⟩
  rcases hd with ⟨D, rfl⟩
  obtain ⟨m, hm⟩ := h
  have hp : Prime (5 : ℤ) := by norm_num
  suffices H : (5 : ℤ) ∣ D by
    obtain ⟨n, rfl⟩ := H
    exact ⟨n, by ring⟩
  by_cases hb : (5 : ℤ) ∣ b
  · have ha : ¬ (5 : ℤ) ∣ a := fun h => hab ⟨h,hb⟩
    obtain ⟨B, rfl⟩ := hb
    have h' : (5 : ℤ) ∣ 27 * a^2 * D^2 := by
      refine ⟨5*B^2*C^2 - 4*a*C^3 - 20*B^3*D + 18*a*B*C*D - m, ?_⟩
      dsimp [cubicDisc] at hm
      linarith only [hm]
    exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp h').resolve_left fun h =>
      (hp.dvd_mul.mp h).elim (by norm_num) fun h => ha (hp.dvd_of_dvd_pow h))
  · have h' : (5 : ℤ) ∣ 4*b^3*D := by
      refine ⟨b^2*C^2 - 20*a*C^3 - 27*a^2*D^2 + 18*a*b*C*D - 5*m, ?_⟩
      dsimp [cubicDisc] at hm
      linarith only [hm]
    exact (hp.dvd_mul.mp h').resolve_left fun h =>
      (hp.dvd_mul.mp h).elim (by norm_num) fun h => hb (hp.dvd_of_dvd_pow h)

private theorem shifted_disc (a b c d t : ℤ) :
    cubicDisc a (3*a*t+b) (cubicTangent a b c d t 1 1 0) (cubicValue a b c d t 1) =
      cubicDisc a b c d := by
  unfold cubicDisc cubicTangent cubicValue
  ring

private theorem reversed_disc (a b c d : ℤ) : cubicDisc d c b a = cubicDisc a b c d := by
  unfold cubicDisc
  ring

theorem cubic_not_40500 : ¬ cubicFieldDiscriminant 40500 := by
  rintro ⟨_, a,b,c,d, heq,hmax,_⟩
  have h125 : (125 : ℤ) ∣ cubicDisc a b c d := by rw [heq]; decide
  obtain ⟨hprim, htransform⟩ := hmax 5 (by decide)
  have cast_zero (z : ℤ) : (z : ZMod 5) = 0 ↔ (5 : ℤ) ∣ z :=
    ZMod.intCast_zmod_eq_zero_iff_dvd z 5
  have hd : cubicDisc (a : ZMod 5) b c d = 0 := by
    have := (cast_zero (cubicDisc a b c d)).2 (dvd_trans (by decide : (5 : ℤ) ∣ 125) h125)
    simpa [cubicDisc] using this
  rcases disc_five _ _ _ _ hd with ⟨ha,hb⟩ | ⟨t,hv,ht⟩
  · have Ha := (cast_zero a).1 ha
    have Hb := (cast_zero b).1 hb
    have Hr : (125 : ℤ) ∣ cubicDisc d c b a := (reversed_disc a b c d).symm ▸ h125
    have H := leading_five d c b a Hr Hb Ha (fun ⟨hd,hc⟩ => hprim ⟨Ha,Hb,hc,hd⟩)
    apply htransform 1 0 0 1 (by norm_num)
    simpa [cubicValue,cubicTangent] using And.intro H Hb
  · let T : ℤ := t.val
    have Hv : (5 : ℤ) ∣ cubicValue a b c d T 1 := (cast_zero _).1 (by
      simpa [cubicValue,T] using hv)
    have Ht : (5 : ℤ) ∣ cubicTangent a b c d T 1 1 0 := (cast_zero _).1 (by
      simpa [cubicTangent,T] using ht)
    have Hb : ¬ ((5 : ℤ) ∣ a ∧ (5 : ℤ) ∣ 3*a*T+b) := by
      rintro ⟨Ha,Hb'⟩
      have H₁ := (cast_zero _).2 Ha
      have H₂ := (cast_zero _).2 Hb'
      have H₃ := (cast_zero _).2 Ht
      have H₄ := (cast_zero _).2 Hv
      simp [H₁] at H₂
      simp [cubicTangent,H₁,H₂] at H₃
      simp [cubicValue,H₁,H₂,H₃] at H₄
      exact hprim ⟨Ha,(cast_zero _).1 H₂,(cast_zero _).1 H₃,(cast_zero _).1 H₄⟩
    have Hr : (125 : ℤ) ∣ cubicDisc a (3*a*T+b) (cubicTangent a b c d T 1 1 0)
        (cubicValue a b c d T 1) := (shifted_disc a b c d T).symm ▸ h125
    exact htransform T 1 1 0 (by simp) ⟨leading_five _ _ _ _ Hr Ht Hv Hb, Ht⟩


theorem cubic_conjecture_false : ¬ cubicConjecture := by
  intro h
  have here : classThree 40500 := ⟨by unfold orderDisc; decide +kernel, wide_class_numbers.1⟩
  apply cubic_not_40500
  apply (h 40500 here).2
  rintro ⟨q, hq, _, hclass⟩
  have : q = 10125 := by omega
  rw [this, wide_class_numbers.2] at hclass
  contradiction

end A344409Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a344409.main) :=
  fun h => A344409Proof.cubic_conjecture_false h.2
