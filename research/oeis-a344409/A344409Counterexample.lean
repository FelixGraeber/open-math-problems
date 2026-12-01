import Mathlib

/-!
# OEIS A344409 and the proposed cubic-discriminant criterion

OEIS A344409 poses two conjectures about real quadratic orders of wide class number
three. This statement includes both. Its second clause uses an exact rational
quarter: membership of D/4 in A344409 means D = 4q for some member q.

The two discriminant predicates use classical parametrizations. For ordinary
real-quadratic class numbers count Gauss cycles of primitive reduced quadratic
irrationals. See Kaneko and Mori, “Congruences modulo 4 of calibers of real
quadratic fields”, §1 (2011), https://catalog.lib.kyushu-u.ac.jp/opac_download_md/20485/026.pdf .
For cubic field discriminants use irreducible primitive binary cubic forms which
are maximal at every prime. See Bhargava, Shankar and Tsimerman, “On the
Davenport–Heilbronn theorems and second order terms”, theorems 9 and 14,
https://www.math.toronto.edu/~ila/BST.pdf . Positivity singles out the totally
real cubic fields.

Source https://oeis.org/A344409 . The witness D = 40500 is only in the proof.
-/

namespace A344409Forms


/-- Reduced primitive real quadratic irrationals (b+√D)/(2a). -/
def reduced (D : ℕ) : List (ℕ × ℕ) :=
  let root := Nat.sqrt D
  (List.range root).flatMap fun i =>
    let a := i + 1
    ((List.range (root + 1)).filter fun b =>
      (2*a-b)^2 < D && D < (2*a+b)^2 &&
      (D-b*b) % (4*a) == 0 && (Nat.gcd (Nat.gcd a b) ((D-b*b)/(4*a))) == 1).map
      fun b => (a,b)

/-- Gauss's successor on purely periodic simple continued fractions. -/
def next (D : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  let q := 2*x.1
  let b := ((Nat.sqrt D + x.2) / q) * q - x.2
  ((D - b*b) / (2*q), b)

def cycleMinimum (D : ℕ) (x : ℕ × ℕ) : ℕ → ℕ × ℕ → Bool
  | 0, _ => true
  | n+1, y =>
    if y.1 < x.1 ∨ (y.1 = x.1 ∧ y.2 < x.2) then false else if y = x then true else cycleMinimum D x n (next D y)

/-- The ordinary class number, computed by counting the cycles of reduced primitive
quadratic irrationalities. Omit square/disallowed discriminants from the sequence. -/
def wideClassNumber (D : ℕ) : ℕ :=
  let xs := reduced D
  (xs.filter fun x => cycleMinimum D x xs.length (next D x)).length



def cubicValue {R : Type*} [CommRing R] (a b c d u v : R) : R :=
  a*u^3 + b*u^2*v + c*u*v^2 + d*v^3

def cubicTangent {R : Type*} [CommRing R] (a b c d u v r s : R) : R :=
  3*a*u^2*r + b*(u^2*s+2*u*v*r) + c*(2*u*v*s+v^2*r) + 3*d*v^2*s

def cubicDisc {R : Type*} [CommRing R] (a b c d : R) : R :=
  b^2*c^2 - 4*a*c^3 - 4*b^3*d - 27*a^2*d^2 + 18*a*b*c*d

/-- Local maximality criterion of Davenport and Heilbronn for an integral binary cubic.
For a unimodular pair of columns, the two quantities are the leading coefficients
of the transformed form, up to an invertible sign. -/
def cubicMaximal (a b c d : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime →
    ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ c ∧ (p : ℤ) ∣ d) ∧
    ∀ u v r s : ℤ, (u*s-v*r = 1 ∨ u*s-v*r = -1) →
      ¬ ((p : ℤ)^2 ∣ cubicValue a b c d u v ∧
        (p : ℤ) ∣ cubicTangent a b c d u v r s)

/-- Discriminant-preserving Delone–Faddeev parametrization of totally real cubic fields. -/
def cubicFieldDiscriminant (D : ℕ) : Prop :=
  0 < D ∧ ∃ a b c d : ℤ, cubicDisc a b c d = D ∧ cubicMaximal a b c d ∧
    ∀ u v : ℤ, u ≠ 0 ∨ v ≠ 0 → cubicValue a b c d u v ≠ 0


def orderDisc (D : ℕ) : Prop :=
  0 < D ∧ ¬ IsSquare D ∧ (D % 4 = 0 ∨ D % 4 = 1)

def classThree (D : ℕ) : Prop := orderDisc D ∧ wideClassNumber D = 3

def classOne (D : ℕ) : Prop := orderDisc D ∧ wideClassNumber D = 1

def conductorConjecture : Prop :=
  ∀ D : ℕ, classThree D →
    (D % 16 = 4 → classThree (D / 4) ∨ classOne (D / 4)) ∧
    (D % 16 = 0 → classThree (D / 4))

def cubicConjecture : Prop :=
  ∀ D : ℕ, classThree D →
    (cubicFieldDiscriminant D ↔ ¬ ∃ q : ℕ, D = 4*q ∧ classThree q)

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

theorem original_conjunction_false : ¬ (conductorConjecture ∧ cubicConjecture) :=
  fun h => cubic_conjecture_false h.2

end A344409Forms
