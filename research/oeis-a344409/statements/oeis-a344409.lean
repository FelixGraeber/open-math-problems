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

Source https://oeis.org/A344409 . Credit @FelixGraeber.
-/

namespace OMA.S_oeis_a344409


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

theorem main : conductorConjecture ∧ cubicConjecture := by
  sorry

end OMA.S_oeis_a344409
