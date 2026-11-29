import OMAReductions.R_OeisA117545_conjecture_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.ModEq
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Tactic.IntervalCases
/-!
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison

The elliptic curve addition, scalar replay and reduction proofs are adapted
from HexECPP and HexECPPTheory, commit 3a1b9813b1d1876ae0c89f5cfc20da05547bd854
of https://github.com/kim-em/hex-dev. This adaptation counts affine points
over a prime field, checks a stronger numerical bound and batches modular inverses.
-/
namespace Hex.ECPP



/-- Coordinates used when checking a primality certificate's scalar
multiplication: either the point at infinity or a finite pair of natural
numbers. Curve membership and reduced coordinates are checked separately. -/
inductive Point where
  | infinity
  | affine (x y : Nat)
deriving BEq, DecidableEq

/-- Natural subtraction interpreted modulo `n`, for canonical operands. -/

def modSub (n a b : Nat) : Nat := (a % n + n - b % n) % n

/-- The equation of the short Weierstrass curve. -/

def onCurve (n a b x y : Nat) : Bool :=
  (y * y) % n == (x * x * x + a * x + b) % n

/-- A canonical point has both coordinates below the modulus. -/

def Point.canonical (n : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => x < n && y < n

/-- Infinity belongs to every short curve; finite points satisfy its equation. -/

def Point.onCurve (n a b : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => Hex.ECPP.onCurve n a b x y

/-- Complete one division branch, consuming exactly one inverse witness. -/

def addWithInverse (n x₁ y₁ x₂ d v : Nat)
    (inverses : List Nat) : Option (Point × List Nat) := do
  let u :: rest := inverses | none
  if !(u < n && d * u % n == 1) then none
  else
    let slope := v * u % n
    let x₃ := modSub n (modSub n (slope * slope % n) x₁) x₂
    let y₃ := modSub n (slope * (modSub n x₁ x₃) % n) y₁
    some (.affine x₃ y₃, rest)

/-- A candidate inverse produced by the Euclidean algorithm. Every use is checked. -/
def invFuel (fuel : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (fun _ _ _ u _ => u)
    (fun _ go n r s u v =>
      bif Nat.beq s 0 then u
      else go n s (r % s) v ((u + n - (r / s * v % n)) % n)) fuel

def invCandidate (n d : ℕ) : ℕ :=
  invFuel (2 * n.log2 + 3) n n d 0 1



def add? (n a : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  match P, Q with
  | .infinity, Q => some (Q, inverses)
  | P, .infinity => some (P, inverses)
  | .affine x₁ y₁, .affine x₂ y₂ =>
    if x₁ == x₂ then
      if (y₁ + y₂) % n == 0 then some (.infinity, inverses)
      else if y₁ == y₂ then
        addWithInverse n x₁ y₁ x₂ (2 * y₁ % n)
          ((3 * x₁ * x₁ + a) % n) inverses
      else none
    else
      addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
        (modSub n y₂ y₁) inverses

/-- Replay accepts only canonical points on the supplied curve after each
addition. This makes both arithmetic invariants local, executable checks. -/

def checkedAdd? (n a b : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) := do
  let (R, rest) ← add? n a P Q inverses
  if R.canonical n && R.onCurve n a b then some (R, rest) else none

/-- Accepted checked additions satisfy the raw branch and both local arithmetic invariants. -/
theorem checkedAdd_facts {n a b : Nat} {P Q R : Point}
    {ws rest : List Nat}
    (h : checkedAdd? n a b P Q ws = some (R, rest)) :
    add? n a P Q ws = some (R, rest) ∧
      R.canonical n = true ∧ R.onCurve n a b = true := by
  unfold checkedAdd? at h
  cases hadd : add? n a P Q ws with
  | none => simp [hadd] at h
  | some pair =>
      rcases pair with ⟨S, tail⟩
      simp [hadd] at h
      rcases h with ⟨⟨hcan, hcurve⟩, rfl, rfl⟩
      exact ⟨rfl, hcan, hcurve⟩

/-- Modular subtraction returns a canonical residue for a positive modulus. -/
theorem modSub_lt {n a b : Nat} (hn : 0 < n) : modSub n a b < n := by
  exact Nat.mod_lt _ hn

/-- A successful division branch returns canonical coordinates. -/
theorem addWithInverse_canonical {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point} (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    R.canonical n = true := by
  unfold addWithInverse at h
  cases ws with
  | nil => simp at h
  | cons u tail =>
    simp only at h
    split at h
    · simp at h
    · cases h
      simp [Point.canonical, modSub_lt hn]

/-- A successful division branch used exactly the next checked witness. -/
theorem addWithInverse_spec {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point}
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ u, ws = u :: rest ∧ u < n ∧ d * u % n = 1 ∧
      R = .affine
        (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)
        (modSub n ((v * u % n) *
          (modSub n x₁ (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)) % n) y₁) := by
  cases ws with
  | nil => simp [addWithInverse] at h
  | cons u tail =>
    by_cases hu : u < n ∧ d * u % n = 1
    · have hbool : (u < n && d * u % n == 1) = true := by
        simp [hu.1, hu.2]
      simp only [addWithInverse, hbool, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨u, rfl, hu.1, hu.2, rfl⟩
    · have hbool : (u < n && d * u % n == 1) = false := by
        apply eq_false_of_ne_true
        intro htrue
        simp only [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at htrue
        exact hu htrue
      simp [addWithInverse, hbool] at h




/-- Replay the remaining `bits` of `q`, from high index to low index. -/

def replayBits (n a b q : Nat) (Q : Point) :
    (bits : Nat) → Point → List Nat → Option (Point × List Nat)
  | 0, R, inverses => some (R, inverses)
  | bits + 1, R, inverses => do
      let (D, inverses) ← checkedAdd? n a b R R inverses
      let (S, inverses) ←
        if q.testBit bits then checkedAdd? n a b D Q inverses
        else some (D, inverses)
      replayBits n a b q Q bits S inverses

/-- Calculate `q • Q` by binary doubling and addition modulo `n`, verifying
the supplied inverse for every division. Return the resulting point and any
unused inverses, or `none` if a required arithmetic check fails. -/

def replay (n a b q : Nat) (Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  replayBits n a b q Q ((q.log2 + 1)) .infinity inverses

/-- Verify `q • Q = O` modulo `n`, with every supplied inverse used exactly
once. The certificate for `q` and the curve's nonsingularity are checked
separately by `check`. -/

def replayDone (n a b q : Nat) (Q : Point) (inverses : List Nat) : Bool :=
  match replay n a b q Q inverses with
  | some (.infinity, []) => true
  | _ => false

/-- Every point returned by an accepted replay prefix is a canonical point
on the supplied curve. The induction follows the actual bit schedule. -/
theorem replayBits_facts {n a b q : Nat} (Q : Point) :
    ∀ bits R S ws rest,
      R.canonical n = true → R.onCurve n a b = true →
      replayBits n a b q Q bits R ws = some (S, rest) →
      S.canonical n = true ∧ S.onCurve n a b = true
  | 0, R, S, ws, rest, hcan, hcurve, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hcan, hcurve⟩
  | bits + 1, R, S, ws, rest, _, _, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
          rcases pair with ⟨D, ws₁⟩
          have hDf := checkedAdd_facts hD
          cases hbit : q.testBit bits with
          | false =>
              have hrec : replayBits n a b q Q bits D ws₁ =
                  some (S, rest) := by
                simpa [replayBits, hD, hbit] using h
              exact replayBits_facts Q bits D S ws₁ rest hDf.2.1 hDf.2.2 hrec
          | true =>
              cases hT : checkedAdd? n a b D Q ws₁ with
              | none => simp [replayBits, hD, hbit, hT] at h
              | some pair =>
                  rcases pair with ⟨T, ws₂⟩
                  have hTf := checkedAdd_facts hT
                  have hrec : replayBits n a b q Q bits T ws₂ =
                      some (S, rest) := by
                    simpa [replayBits, hD, hbit, hT] using h
                  exact replayBits_facts Q bits T S ws₂ rest
                    hTf.2.1 hTf.2.2 hrec

/-- A successful scalar replay returns canonical coordinates satisfying the curve equation. -/
theorem replay_facts {n a b q : Nat} {Q S : Point} {ws rest : List Nat}
    (h : replay n a b q Q ws = some (S, rest)) :
    S.canonical n = true ∧ S.onCurve n a b = true := by
  exact replayBits_facts Q ((q.log2 + 1)) .infinity S ws rest
    (by rfl) (by rfl) h

/-- Scalar acceptance means infinity with no unused inverse witnesses. -/
theorem replayDone_eq_true_iff {n a b q : Nat} {Q : Point}
    {inverses : List Nat} :
    replayDone n a b q Q inverses = true ↔
      replay n a b q Q inverses = some (.infinity, []) := by
  unfold replayDone
  cases h : replay n a b q Q inverses with
  | none => simp
  | some pair =>
    rcases pair with ⟨P, ws⟩
    cases P <;> cases ws <;> simp

/-- The next binary digit extends the truncated scalar by its positional value. -/
theorem bit_mod_succ (q k : Nat) :
    q % 2 ^ (k + 1) =
      q % 2 ^ k + (q.testBit k).toNat * 2 ^ k := by
  rw [Nat.mod_pow_succ, Nat.toNat_testBit, Nat.mul_comm]




open WeierstrassCurve

/-- The short Weierstrass curve supplied by an ECPP step, reduced modulo `p`. -/
def shortCurve (p a b : ℕ) : WeierstrassCurve (ZMod p) :=
  ⟨0, 0, 0, a, b⟩

/-- The checker's short curve has zero coefficients `a₁`, `a₂` and `a₃`. -/
instance shortCurveIsShortNF (p a b : ℕ) : (shortCurve p a b).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

/-- The checker coprimality guard excludes characteristics two and three. -/
theorem prime_divisor_gt_three {p n : ℕ} (prime : p.Prime) (hp : p ∣ n)
    (hmod : n % 6 = 1 ∨ n % 6 = 5) : 3 < p := by
  have hp2 := prime.two_le
  by_contra h
  have hsmall : p = 2 ∨ p = 3 := by omega
  rcases hsmall with rfl | rfl
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega

/-- Reduction modulo a multiple of `p` preserves the residue in `ZMod p`. -/
theorem cast_mod {p n : ℕ} (hp : p ∣ n) (t : ℕ) :
    ((t % n : ℕ) : ZMod p) = t := by
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    ((Nat.mod_modEq t n).of_dvd hp)

/-- The checker's natural modular subtraction is field subtraction after
reduction at any prime divisor. -/
theorem cast_modSub {p n : ℕ} (hp : p ∣ n) (hn : 0 < n) (a b : ℕ) :
    ((modSub n a b : ℕ) : ZMod p) = (a : ZMod p) - b := by
  have hle : b % n ≤ a % n + n := by
    have hb := Nat.mod_lt b hn
    omega
  simp only [modSub, cast_mod hp, Nat.cast_sub hle, Nat.cast_add]
  rw [(ZMod.natCast_eq_zero_iff n p).mpr hp]
  ring

/-- A consumed inverse witness is an actual inverse in every prime residue field. -/
theorem inverse_witness {p n d u : ℕ} [Fact p.Prime] (hp : p ∣ n)
    (h : d * u % n = 1) : (u : ZMod p) = (d : ZMod p)⁻¹ := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  exact eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using hdu)

/-- The coordinates produced by a checked division branch are the field
secant or tangent formulas over every prime divisor. -/
theorem addWithInverse_reduced {p n x₁ y₁ x₂ d v : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ X Y : ℕ, R = .affine X Y ∧
      (X : ZMod p) = ((v : ZMod p) / d) ^ 2 - x₁ - x₂ ∧
      (Y : ZMod p) = ((v : ZMod p) / d) * ((x₁ : ZMod p) - X) - y₁ := by
  obtain ⟨u, _, _, hdu, rfl⟩ := addWithInverse_spec h
  let s := v * u % n
  let X := modSub n (modSub n (s * s % n) x₁) x₂
  let Y := modSub n (s * (modSub n x₁ X) % n) y₁
  have hs : (s : ZMod p) = (v : ZMod p) / d := by
    dsimp [s]
    rw [cast_mod hp, Nat.cast_mul, inverse_witness hp hdu, div_eq_mul_inv]
  refine ⟨X, Y, rfl, ?_, ?_⟩
  · dsimp [X]
    rw [cast_modSub hp hn, cast_modSub hp hn, cast_mod hp, Nat.cast_mul, hs]
    ring
  · dsimp [Y]
    rw [cast_modSub hp hn, cast_mod hp, Nat.cast_mul, cast_modSub hp hn, hs]

/-- A checked raw point lies on the reduced short curve. -/
theorem onCurve_reduced {p n a b x y : ℕ} (hp : p ∣ n)
    (h : onCurve n a b x y = true) :
    (shortCurve p a b).toAffine.Equation (x : ZMod p) (y : ZMod p) := by
  have heq : (y * y) % n = (x * x * x + a * x + b) % n := by
    simpa only [onCurve, beq_iff_eq] using h
  have heq' := congrArg (fun t : ℕ => (t : ZMod p)) heq
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add] at heq'
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp [shortCurve]
  simp only [zero_mul, add_zero]
  calc
    (y : ZMod p) ^ 2 = y * y := by ring
    _ = x * x * x + (a : ZMod p) * x + b := heq'
    _ = x ^ 3 + (a : ZMod p) * x + b := by ring

/-- The checked discriminant inverse makes the reduced short curve nonsingular. -/
theorem shortCurve_elliptic {p n a b inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (h : ((4 * a * a * a + 27 * b * b) * inv) % n = 1) :
    (shortCurve p a b).toAffine.IsElliptic := by
  letI : Fact p.Prime := ⟨prime⟩
  have hcast := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
  have hfactor : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) * inv = 1 := by
    calc
      _ = (4 * (a : ZMod p) * a * a + 27 * (b : ZMod p) * b) * inv := by ring
      _ = 1 := hcast
  have hD : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) ≠ 0 := by
    intro hz
    have hzero : (0 : ZMod p) = 1 := by simpa only [hz, zero_mul] using hfactor
    exact zero_ne_one hzero
  have h16 : (16 : ZMod p) ≠ 0 := by
    intro hz
    have hdiv : p ∣ 16 := (ZMod.natCast_eq_zero_iff 16 p).mp hz
    have hpow : p ∣ 2 ^ 4 := by simpa using hdiv
    have h2 : p ∣ 2 := prime.dvd_of_dvd_pow hpow
    have : p ≤ 2 := Nat.le_of_dvd (by omega) h2
    omega
  apply (WeierstrassCurve.isElliptic_iff (shortCurve p a b)).2
  rw [WeierstrassCurve.Δ_of_isShortNF]
  dsimp [shortCurve]
  have hne : (-16 * (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr h16) hD
  exact isUnit_iff_ne_zero.mpr hne

/-- A raw point represents an actual nonsingular affine point after reducing
its coordinates into a prime field. -/
def Point.Rep (p a b : ℕ) (raw : Point)
    (P : (shortCurve p a b).toAffine.Point) : Prop :=
  match raw with
  | .infinity => P = 0
  | .affine x y =>
      ∃ h : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p),
        P = .some _ _ h

/-- The checked starting point represents a nonidentity group element over
every prime divisor of the candidate. -/
theorem startingPoint_rep {p n a b x y inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (hdisc : ((4 * a * a * a + 27 * b * b) * inv) % n = 1)
    (hcurve : onCurve n a b x y = true) :
    ∃ P : (shortCurve p a b).toAffine.Point,
      (Point.affine x y).Rep p a b P ∧ P ≠ 0 := by
  letI : Fact p.Prime := ⟨prime⟩
  letI : (shortCurve p a b).toAffine.IsElliptic :=
    shortCurve_elliptic prime hp3 hp hdisc
  have heq := onCurve_reduced hp hcurve
  have hnon : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p) :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular).mp heq
  refine ⟨.some _ _ hnon, ⟨hnon, rfl⟩, ?_⟩
  exact WeierstrassCurve.Affine.Point.some_ne_zero hnon

/-- The witness quotient in the distinct-abscissa branch is Mathlib's
secant slope. -/
theorem secant_slope {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    (hp : p ∣ n) (hn : 0 < n) (hne : (x₁ : ZMod p) ≠ x₂) :
    (shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂ =
      ((modSub n y₂ y₁ : ℕ) : ZMod p) /
        ((modSub n x₂ x₁ : ℕ) : ZMod p) := by
  rw [WeierstrassCurve.Affine.slope, if_neg hne,
    cast_modSub hp hn, cast_modSub hp hn]
  have hy : (y₁ : ZMod p) - y₂ = -((y₂ : ZMod p) - y₁) := by ring
  have hx : (x₁ : ZMod p) - x₂ = -((x₂ : ZMod p) - x₁) := by ring
  rw [hy, hx]
  simp only [div_neg, neg_div, neg_neg]

/-- The witness quotient in the equal-point branch is Mathlib's tangent
slope. The inverse witness excludes a vertical tangent in every field. -/
theorem tangent_slope {p n a b x y u : ℕ} [Fact p.Prime]
    (hp : p ∣ n)
    (hu : (2 * y % n) * u % n = 1) :
    (shortCurve p a b).toAffine.slope x x y y =
      (((3 * x * x + a) % n : ℕ) : ZMod p) /
        (((2 * y) % n : ℕ) : ZMod p) := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) hu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  have h2y : (2 : ZMod p) * y ≠ 0 := by
    intro hz
    simp [hz] at hdu
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro hy
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at hy
    apply h2y
    have hsum : (y : ZMod p) + y = 0 := by
      nth_rw 1 [hy]
      exact neg_add_cancel _
    simpa only [two_mul] using hsum
  rw [WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hne,
    cast_mod hp, cast_mod hp]
  simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
    sub_zero, Nat.cast_add, Nat.cast_mul]
  congr 1 <;> ring

/-- If raw coordinates equal Mathlib's affine addition formulas, they
represent the actual group sum. -/
theorem formula_rep {p a b x₁ y₁ x₂ y₂ X Y : ℕ} [Fact p.Prime]
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (hxy : ¬((x₁ : ZMod p) = x₂ ∧
      (y₁ : ZMod p) = (shortCurve p a b).toAffine.negY x₂ y₂))
    (hx : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂))
    (hy : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂)) :
    (Point.affine X Y).Rep p a b
      (.some _ _ h₁ + .some _ _ h₂) := by
  have hsum := (shortCurve p a b).toAffine.nonsingular_add h₁ h₂ hxy
  have hXY : (shortCurve p a b).toAffine.Nonsingular (X : ZMod p) (Y : ZMod p) := by
    rw [hx, hy]
    exact hsum
  refine ⟨hXY, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_some hxy]
  simp only [← hx, ← hy]

/-- A checked secant branch is the actual affine group sum in every prime
residue field. -/
theorem secant_rep {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (h : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
      (modSub n y₂ y₁) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ h₁ + .some _ _ h₂) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one,
    cast_modSub hp hn] at hduF
  have hneq : (x₁ : ZMod p) ≠ x₂ := by
    intro heq
    have hz : (x₂ : ZMod p) - x₁ = 0 := sub_eq_zero.mpr heq.symm
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := secant_slope (a := a) (b := b)
    (x₁ := x₁) (y₁ := y₁) (x₂ := x₂) (y₂ := y₂) hp hn hneq
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep h₁ h₂ (fun hxy => hneq hxy.1) hxF hyF

/-- A checked tangent branch is the actual affine group sum in every prime
residue field. -/
theorem tangent_rep {p n a b x y : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (hpoint : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p))
    (h : addWithInverse n x y x (2 * y % n)
      ((3 * x * x + a) % n) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ hpoint + .some _ _ hpoint) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hduF
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro heq
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at heq
    have hz : (2 : ZMod p) * y = 0 := by
      have hsum : (y : ZMod p) + y = 0 := by
        nth_rw 1 [heq]
        exact neg_add_cancel _
      simpa only [two_mul] using hsum
    norm_num only [Nat.cast_ofNat] at hduF
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := tangent_slope (a := a) (b := b) (x := x) (y := y) hp hdu
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x x
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x x y
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep hpoint hpoint (fun hxy => hne hxy.2) hxF hyF

/-- Every accepted raw addition agrees with Mathlib's group law after
reduction to a prime divisor. -/
theorem add_rep {p n a b : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    {P Q R : Point} {U V : (shortCurve p a b).toAffine.Point}
    {ws rest : List ℕ} (hP : P.Rep p a b U) (hQ : Q.Rep p a b V)
    (h : add? n a P Q ws = some (R, rest)) :
    R.Rep p a b (U + V) := by
  cases P with
  | infinity =>
    simp only [Point.Rep] at hP
    simp only [add?] at h
    cases h
    simpa [hP] using hQ
  | affine x₁ y₁ =>
    cases Q with
    | infinity =>
      simp only [Point.Rep] at hQ
      simp only [add?] at h
      cases h
      simpa [hQ] using hP
    | affine x₂ y₂ =>
      obtain ⟨h₁, rfl⟩ := hP
      obtain ⟨h₂, rfl⟩ := hQ
      by_cases hx : x₁ = x₂
      · subst x₂
        by_cases hzero : (y₁ + y₂) % n = 0
        · have hfield := congrArg (fun t : ℕ => (t : ZMod p)) hzero
          simp only [cast_mod hp, Nat.cast_add, Nat.cast_zero] at hfield
          have hy : (y₁ : ZMod p) =
              (shortCurve p a b).toAffine.negY x₁ y₂ := by
            simp only [WeierstrassCurve.Affine.negY, shortCurve,
              zero_mul, sub_zero]
            exact eq_neg_of_add_eq_zero_left hfield
          have hgroup := WeierstrassCurve.Affine.Point.add_of_Y_eq
            (h₁ := h₁) (h₂ := h₂) rfl hy
          simp [add?, hzero] at h
          rcases h with ⟨rfl, rfl⟩
          simp [Point.Rep, hgroup]
        · by_cases hy : y₁ = y₂
          · subst y₂
            have h' : addWithInverse n x₁ y₁ x₁ (2 * y₁ % n)
                ((3 * x₁ * x₁ + a) % n) ws = some (R, rest) := by
              simpa [add?, hzero] using h
            exact tangent_rep hp hn h₁ h'
          · simp [add?, hzero, hy] at h
      · have h' : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
            (modSub n y₂ y₁) ws = some (R, rest) := by
          simpa [add?, hx] using h
        exact secant_rep hp hn h₁ h₂ h'




open WeierstrassCurve

/-- Over a finite ring, the nonsingular affine points and infinity form a
finite type, via Mathlib's nonsingular-point equivalence. -/
noncomputable instance pointFintype {F : Type*} [CommRing F] [Fintype F]
    (W : WeierstrassCurve.Affine F) : Fintype W.Point := by
  classical
  letI : Fintype (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd}) :=
    Fintype.ofEquiv
      (Option {xy : F × F // W.Nonsingular xy.fst xy.snd}) (Equiv.refl _)
  exact Fintype.ofEquiv
    (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd})
    (W.nonsingularPointEquiv).symm




/-- A nonzero point annihilated by a prime has that order, which divides the
cardinality of its finite group. -/
theorem prime_order_dvd_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ∣ Fintype.card G := by
  letI : Fact q.Prime := ⟨hq⟩
  have hord : addOrderOf Q = q := addOrderOf_eq_prime hzero hne
  rw [← hord]
  exact addOrderOf_dvd_card

/-- A prime annihilating a nonzero point is at most the finite group order. -/
theorem prime_order_le_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ≤ Fintype.card G := by
  exact Nat.le_of_dvd Fintype.card_pos (prime_order_dvd_card hq hne hzero)




/-- The structurally recursive raw replay computes the canonical binary
prefix of the scalar in the actual elliptic-curve group. -/
theorem replayBits_rep {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) :
    ∀ (k : ℕ) {R S : Point} {ws rest : List ℕ}
      (U : (shortCurve p a b).toAffine.Point),
      R.Rep p a b U → replayBits n a b q Q k R ws = some (S, rest) →
      S.Rep p a b ((2 ^ k) • U + (q % 2 ^ k) • V)
  | 0, R, S, ws, rest, U, hR, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simpa [Nat.mod_one] using hR
  | k + 1, R, S, ws, rest, U, hR, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
        rcases pair with ⟨D, ws₁⟩
        have hDrep := add_rep hp hn hR hR (checkedAdd_facts hD).1
        cases hbit : q.testBit k with
        | false =>
          have hrec : replayBits n a b q Q k D ws₁ = some (S, rest) := by
            simpa [replayBits, hD, hbit] using h
          have hrecRep := replayBits_rep hp hn Q V hQ k (U + U) hDrep hrec
          have hscalar : (2 ^ k) • (U + U) + (q % 2 ^ k) • V =
              (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
            rw [bit_mod_succ]
            simp [hbit, pow_succ, mul_nsmul, nsmul_add, two_nsmul]
          rw [← hscalar]
          exact hrecRep
        | true =>
          cases hT : checkedAdd? n a b D Q ws₁ with
          | none => simp [replayBits, hD, hbit, hT] at h
          | some pair =>
            rcases pair with ⟨T, ws₂⟩
            have hrec : replayBits n a b q Q k T ws₂ = some (S, rest) := by
              simpa [replayBits, hD, hbit, hT] using h
            have hTrep := add_rep hp hn hDrep hQ (checkedAdd_facts hT).1
            have hrecRep := replayBits_rep hp hn Q V hQ k
              ((U + U) + V) hTrep hrec
            have hscalar : (2 ^ k) • ((U + U) + V) + (q % 2 ^ k) • V =
                (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
              rw [bit_mod_succ]
              simp [hbit, pow_succ, mul_nsmul, nsmul_add, add_nsmul, two_nsmul]
              abel
            rw [← hscalar]
            exact hrecRep

/-- If the complete replay returns infinity, its field point is annihilated
by the child subject. -/
theorem replay_zero {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) {ws rest : List ℕ}
    (h : replay n a b q Q ws = some (.infinity, rest)) : q • V = 0 := by
  have hrep := replayBits_rep hp hn Q V hQ ((q.log2 + 1))
    (R := .infinity) (S := .infinity) (ws := ws) (rest := rest)
    0 (by rfl) h
  change (2 ^ (q.log2 + 1)) • (0 : (shortCurve p a b).toAffine.Point) +
    (q % 2 ^ (q.log2 + 1)) • V = 0 at hrep
  simpa [Nat.mod_eq_of_lt (Nat.lt_log2_self (n := q))] using hrep

/-- Arithmetic on numerator-denominator pairs for generating candidate inverses in bulk. -/
abbrev Fr := ℕ × ℕ

def frMul (n : ℕ) (x y : Fr) : Fr := (x.1*y.1%n, x.2*y.2%n)
def frSub (n : ℕ) (x y : Fr) : Fr := (modSub n (x.1*y.2) (y.1*x.2), x.2*y.2%n)
def frAdd (n : ℕ) (x y : Fr) : Fr := ((x.1*y.2+y.1*x.2)%n, x.2*y.2%n)
def frDiv (n : ℕ) (x y : Fr) : Fr := (x.1*y.2%n, x.2*y.1%n)
abbrev RP := Option (Fr × Fr)
abbrev Batch := ℕ × List (ℕ × ℕ × ℕ)

/-- Each prospective affine denominator contributes a numerator and denominator to the batch. -/
def frPointAdd (n a : ℕ) (P Q : RP) (st : Batch) : RP × Batch :=
  match P, Q with
  | none, _ => (Q, st)
  | _, none => (P, st)
  | some (x,y), some (z,w) =>
    let dx := frSub n z x
    let tangent := Nat.beq dx.1 0
    bif tangent && Nat.beq (frAdd n y w).1 0 then (none, st)
    else
      let d := bif tangent then frMul n (2,1) y else dx
      let v := bif tangent then frAdd n (frMul n (3,1) (frMul n x x)) (a,1) else frSub n w y
      let k := frDiv n v d
      let x' := frSub n (frSub n (frMul n k k) x) z
      let y' := frSub n (frMul n k (frSub n x x')) y
      (some (x',y'), (st.1*d.1%n,(d.2,d.1,st.1)::st.2))

def frLoop (n a q : ℕ) (Q : RP) : ℕ → RP → Batch → Batch
  | 0, _, st => st
  | k+1, P, st =>
    let (D, st) := frPointAdd n a P P st
    let (S, st) := bif q.testBit k then frPointAdd n a D Q st else (D,st)
    frLoop n a q Q k S st

def batchFinish (n : ℕ) (ws : List (ℕ × ℕ × ℕ)) (v : ℕ) (acc : List ℕ) : List ℕ :=
  match ws with
  | [] => acc
  | (u,d,k)::tail => batchFinish n tail (v*d%n) ((u*v%n*k%n)::acc)

def autoTrace (n a x y q : ℕ) : List ℕ :=
  let st := frLoop n a q (some ((x,1),(y,1))) (q.log2+1) none (1,[])
  batchFinish n st.2 (invCandidate n st.1) []
theorem card_short_le (p a b : ℕ) [Fact p.Prime] :
    Fintype.card (shortCurve p a b).toAffine.Point ≤ 2 * p + 1 := by
  classical
  let f : (shortCurve p a b).toAffine.Point → Option (ZMod p × Bool)
    | .zero => none
    | .some x y _ => some (x, decide (y.val ≤ (-y).val))
  have fi : Function.Injective f := by
    intro P Q h
    cases P with
    | zero => cases Q <;> simp_all [f]
    | some x y hy =>
      cases Q with
      | zero => simp [f] at h
      | some z w hw =>
        have hp := Option.some.inj h
        have hx : x = z := congrArg Prod.fst hp
        subst z
        have hsign : (y.val ≤ (-y).val) ↔ (w.val ≤ (-w).val) := by
          exact decide_eq_decide.mp (congrArg Prod.snd hp)
        have e1 := (WeierstrassCurve.Affine.equation_iff ..).mp hy.1
        have e2 := (WeierstrassCurve.Affine.equation_iff ..).mp hw.1
        simp [shortCurve] at e1 e2
        have hysq : y ^ 2 = w ^ 2 := e1.trans e2.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hysq with hsame | hneg
        · subst w; rfl
        · subst y
          simp only [neg_neg] at hsign
          have hwv : (-w).val = w.val := by omega
          have hw' := ZMod.val_injective p hwv
          simp only [hw']
  have bound := Fintype.card_le_of_injective f fi
  simpa [Fintype.card_option, Fintype.card_prod, ZMod.card, Nat.mul_comm] using bound

def checkRough (n a b x y u q : ℕ) (ws : List ℕ) : Bool :=
  3 < n && (n % 6 == 1 || n % 6 == 5) &&
  onCurve n a b x y && (4*a*a*a+27*b*b)*u % n == 1 &&
  2*Nat.sqrt n + 1 < q && replayDone n a b q (.affine x y) ws

theorem rough_sound {n a b x y u q : ℕ} {ws : List ℕ}
    (hq : q.Prime) (h : checkRough n a b x y u q ws = true) : n.Prime := by
  simp only [checkRough, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_iff, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hn, hm⟩, hc⟩, hd⟩, hsize⟩, hr⟩ := h
  by_contra hnp
  let p := Nat.minFac n
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ n := Nat.minFac_dvd n
  letI : Fact p.Prime := ⟨hp⟩
  have hsmall : p ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hnp)
  have h3 := prime_divisor_gt_three hp hdvd hm
  obtain ⟨P, hP, hP0⟩ := startingPoint_rep hp h3 hdvd hd hc
  have hzero : q • P = 0 :=
    replay_zero hdvd (by omega) _ P hP (replayDone_eq_true_iff.mp hr)
  have hl := prime_order_le_card hq hP0 hzero
  have hu := card_short_le p a b
  omega

/-- Recover the constant coefficient from the point and verify a complete step. -/
def compactCheck (n a x y q : ℕ) : Bool :=
  let b := modSub n (y*y) (x*x*x+a*x)
  let d := (4*a*a*a+27*b*b) % n
  checkRough n a b x y (invCandidate n d) q (autoTrace n a x y q)

theorem compact_sound (n a x y q : ℕ) (hq : q.Prime)
    (h : compactCheck n a x y q = true) : n.Prime :=
  rough_sound hq h

end Hex.ECPP

-- The modular Lucas verifier below is adapted from the merged Erdős 313 proof by @ivillar.
namespace Cyclo117545

def pm (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f+1, e => (if e % 2 = 1 then a else 1) * pm a m f (e/2) ^ 2 % m

theorem pm_eq (a m : ℕ) : ∀ f e, e < 2^f → pm a m f e ≡ a^e [MOD m]
  | 0, e, h => by
    obtain rfl : e = 0 := by simpa using h
    rfl
  | f+1, e, h => by
    have ih := pm_eq a m f (e/2) (by rw [pow_succ] at h; omega)
    have hx : (if e % 2 = 1 then a else 1) ≡ a^(e%2) [MOD m] := by
      rcases Nat.mod_two_eq_zero_or_one e with h | h <;> simp [h] <;> rfl
    rw [show a^e = a^(e%2) * (a^(e/2))^2 by rw [← pow_mul, ← pow_add]; congr 1; omega]
    exact (Nat.mod_modEq _ _).trans (hx.mul (ih.pow 2))

theorem L (p a : ℕ) (l : List ℕ) (hl : ∀ q ∈ l, q.Prime)
    (h : 1 < p ∧ p < 2^99 ∧ l.prod ^ 99 % (p-1) = 0 ∧ pm a p 99 (p-1) = 1 ∧
      l.all (fun q => pm a p 99 ((p-1)/q) ≠ 1) := by decide +kernel) : p.Prime := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  have k (e) (he : e ≤ p - 1) : (a : ZMod p)^e = 1 ↔ pm a p 99 e = 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', ← pm_eq a p 99 e (by omega),
      Nat.one_mod_eq_one.mpr (by omega), show pm a p 99 e % p = pm a p 99 e from Nat.mod_mod _ _]
  refine lucas_primality p a ((k _ le_rfl).mpr h3) fun q hq hd => ?_
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp
    (hq.dvd_of_dvd_pow (hd.trans (Nat.dvd_of_mod_eq_zero h2)))
  rw [(Nat.prime_dvd_prime_iff_eq hq (hl r hr)).mp hqr, Ne, k _ (Nat.div_le_self _ _)]
  simpa using List.all_eq_true.mp h4 r hr



theorem prime_2 : Nat.Prime 2 := by norm_num

theorem prime_3 : Nat.Prime 3 := by norm_num

theorem prime_5 : Nat.Prime 5 := by norm_num

theorem prime_7 : Nat.Prime 7 := by norm_num

theorem prime_11 : Nat.Prime 11 := by norm_num

theorem prime_13 : Nat.Prime 13 := by norm_num

theorem prime_17 : Nat.Prime 17 := by norm_num

theorem prime_19 : Nat.Prime 19 := by norm_num

theorem prime_23 : Nat.Prime 23 := by norm_num

theorem prime_29 : Nat.Prime 29 := by norm_num

theorem prime_31 : Nat.Prime 31 := by norm_num

theorem prime_37 : Nat.Prime 37 := by norm_num

theorem prime_41 : Nat.Prime 41 := by norm_num

theorem prime_43 : Nat.Prime 43 := by norm_num

theorem prime_47 : Nat.Prime 47 := by norm_num

theorem prime_53 : Nat.Prime 53 := by norm_num

theorem prime_59 : Nat.Prime 59 := by norm_num

theorem prime_61 : Nat.Prime 61 := by norm_num

theorem prime_67 : Nat.Prime 67 := by norm_num

theorem prime_71 : Nat.Prime 71 := by norm_num

theorem prime_73 : Nat.Prime 73 := by norm_num

theorem prime_79 : Nat.Prime 79 := by norm_num

theorem prime_83 : Nat.Prime 83 := by norm_num

theorem prime_89 : Nat.Prime 89 := by norm_num

theorem prime_97 : Nat.Prime 97 := by norm_num

theorem prime_101 : Nat.Prime 101 := by norm_num

theorem prime_103 : Nat.Prime 103 := by norm_num

theorem prime_107 : Nat.Prime 107 := by norm_num

theorem prime_109 : Nat.Prime 109 := by norm_num

theorem prime_113 : Nat.Prime 113 := by norm_num

theorem prime_127 : Nat.Prime 127 := by norm_num

theorem prime_131 : Nat.Prime 131 := by norm_num

theorem prime_137 : Nat.Prime 137 := by norm_num

theorem prime_139 : Nat.Prime 139 := by norm_num

theorem prime_149 : Nat.Prime 149 := by norm_num

theorem prime_151 : Nat.Prime 151 := by norm_num

theorem prime_157 : Nat.Prime 157 := by norm_num

theorem prime_163 : Nat.Prime 163 := by norm_num

theorem prime_167 : Nat.Prime 167 := by norm_num

theorem prime_173 : Nat.Prime 173 := by norm_num

theorem prime_179 : Nat.Prime 179 := by norm_num

theorem prime_181 : Nat.Prime 181 := by norm_num

theorem prime_191 : Nat.Prime 191 := by norm_num

theorem prime_193 : Nat.Prime 193 := by norm_num

theorem prime_197 : Nat.Prime 197 := by norm_num

theorem prime_199 : Nat.Prime 199 := by norm_num

theorem prime_211 : Nat.Prime 211 := by norm_num

theorem prime_223 : Nat.Prime 223 := by norm_num

theorem prime_227 : Nat.Prime 227 := by norm_num

theorem prime_229 : Nat.Prime 229 := by norm_num

theorem prime_233 : Nat.Prime 233 := by norm_num

theorem prime_239 : Nat.Prime 239 := by norm_num

theorem prime_241 : Nat.Prime 241 := by norm_num

theorem prime_251 : Nat.Prime 251 := by norm_num

theorem prime_257 : Nat.Prime 257 := by norm_num

theorem prime_263 : Nat.Prime 263 := by norm_num

theorem prime_269 : Nat.Prime 269 := by norm_num

theorem prime_271 : Nat.Prime 271 := by norm_num

theorem prime_277 : Nat.Prime 277 := by norm_num

theorem prime_281 : Nat.Prime 281 := by norm_num

theorem prime_283 : Nat.Prime 283 := by norm_num

theorem prime_293 : Nat.Prime 293 := by norm_num

theorem prime_307 : Nat.Prime 307 := by norm_num

theorem prime_463 : Nat.Prime 463 := by norm_num

theorem prime_601 : Nat.Prime 601 := by norm_num

theorem prime_677 : Nat.Prime 677 := by norm_num

theorem prime_757 : Nat.Prime 757 := by norm_num

theorem prime_1123 : Nat.Prime 1123 := by norm_num

theorem prime_1483 : Nat.Prime 1483 := by norm_num

theorem prime_1723 : Nat.Prime 1723 := by norm_num

theorem prime_2551 : Nat.Prime 2551 := by norm_num

theorem prime_2801 : Nat.Prime 2801 := by norm_num

theorem prime_2971 : Nat.Prime 2971 := by norm_num

theorem prime_3137 : Nat.Prime 3137 := by norm_num

theorem prime_3307 : Nat.Prime 3307 := by norm_num

theorem prime_3541 : Nat.Prime 3541 := by norm_num

theorem prime_4423 : Nat.Prime 4423 := by norm_num

theorem prime_4831 : Nat.Prime 4831 := by norm_num

theorem prime_5113 : Nat.Prime 5113 := by norm_num

theorem prime_5701 : Nat.Prime 5701 := by norm_num

theorem prime_6007 : Nat.Prime 6007 := by norm_num

theorem prime_6481 : Nat.Prime 6481 := by norm_num

theorem prime_8011 : Nat.Prime 8011 := by norm_num

theorem prime_8191 : Nat.Prime 8191 := by norm_num

theorem prime_8837 : Nat.Prime 8837 := by norm_num

theorem prime_9901 : Nat.Prime 9901 := by norm_num

theorem prime_10303 : Nat.Prime 10303 :=
  L _ 3 [2, 3, 17, 101] (by simp [prime_2, prime_3, prime_17, prime_101])

theorem prime_11131 : Nat.Prime 11131 :=
  L _ 2 [2, 3, 5, 7, 53] (by simp [prime_2, prime_3, prime_5, prime_7, prime_53])

theorem prime_12433 : Nat.Prime 12433 :=
  L _ 13 [2, 3, 7, 37] (by simp [prime_2, prime_3, prime_7, prime_37])

theorem prime_13457 : Nat.Prime 13457 :=
  L _ 3 [2, 29] (by simp [prime_2, prime_29])

theorem prime_13807 : Nat.Prime 13807 :=
  L _ 5 [2, 3, 13, 59] (by simp [prime_2, prime_3, prime_13, prime_59])

theorem prime_14281 : Nat.Prime 14281 :=
  L _ 19 [2, 3, 5, 7, 17] (by simp [prime_2, prime_3, prime_5, prime_7, prime_17])

theorem prime_14401 : Nat.Prime 14401 :=
  L _ 11 [2, 3, 5] (by simp [prime_2, prime_3, prime_5])

theorem prime_15377 : Nat.Prime 15377 :=
  L _ 3 [2, 31] (by simp [prime_2, prime_31])

theorem prime_17293 : Nat.Prime 17293 :=
  L _ 7 [2, 3, 11, 131] (by simp [prime_2, prime_3, prime_11, prime_131])

theorem prime_17957 : Nat.Prime 17957 :=
  L _ 2 [2, 67] (by simp [prime_2, prime_67])

theorem prime_19183 : Nat.Prime 19183 :=
  L _ 3 [2, 3, 23, 139] (by simp [prime_2, prime_3, prime_23, prime_139])

theorem prime_20023 : Nat.Prime 20023 :=
  L _ 3 [2, 3, 47, 71] (by simp [prime_2, prime_3, prime_47, prime_71])

theorem prime_20593 : Nat.Prime 20593 :=
  L _ 5 [2, 3, 11, 13] (by simp [prime_2, prime_3, prime_11, prime_13])

theorem prime_21317 : Nat.Prime 21317 :=
  L _ 2 [2, 73] (by simp [prime_2, prime_73])

theorem prime_21757 : Nat.Prime 21757 :=
  L _ 5 [2, 3, 7, 37] (by simp [prime_2, prime_3, prime_7, prime_37])

theorem prime_22651 : Nat.Prime 22651 :=
  L _ 3 [2, 3, 5, 151] (by simp [prime_2, prime_3, prime_5, prime_151])

theorem prime_23563 : Nat.Prime 23563 :=
  L _ 2 [2, 3, 7, 11, 17] (by simp [prime_2, prime_3, prime_7, prime_11, prime_17])

theorem prime_24181 : Nat.Prime 24181 :=
  L _ 17 [2, 3, 5, 13, 31] (by simp [prime_2, prime_3, prime_5, prime_13, prime_31])

theorem prime_25601 : Nat.Prime 25601 :=
  L _ 3 [2, 5] (by simp [prime_2, prime_5])

theorem prime_26083 : Nat.Prime 26083 :=
  L _ 7 [2, 3, 7, 23] (by simp [prime_2, prime_3, prime_7, prime_23])

theorem prime_26407 : Nat.Prime 26407 :=
  L _ 5 [2, 3, 163] (by simp [prime_2, prime_3, prime_163])

theorem prime_28057 : Nat.Prime 28057 :=
  L _ 5 [2, 3, 7, 167] (by simp [prime_2, prime_3, prime_7, prime_167])

theorem prime_28393 : Nat.Prime 28393 :=
  L _ 15 [2, 3, 7, 13] (by simp [prime_2, prime_3, prime_7, prime_13])

theorem prime_28901 : Nat.Prime 28901 :=
  L _ 3 [2, 5, 17] (by simp [prime_2, prime_5, prime_17])

theorem prime_30103 : Nat.Prime 30103 :=
  L _ 3 [2, 3, 29, 173] (by simp [prime_2, prime_3, prime_29, prime_173])

theorem prime_30941 : Nat.Prime 30941 :=
  L _ 2 [2, 5, 7, 13, 17] (by simp [prime_2, prime_5, prime_7, prime_13, prime_17])

theorem prime_31153 : Nat.Prime 31153 :=
  L _ 10 [2, 3, 11, 59] (by simp [prime_2, prime_3, prime_11, prime_59])

theorem prime_33857 : Nat.Prime 33857 :=
  L _ 3 [2, 23] (by simp [prime_2, prime_23])

theorem prime_35533 : Nat.Prime 35533 :=
  L _ 2 [2, 3, 7, 47] (by simp [prime_2, prime_3, prime_7, prime_47])

theorem prime_35911 : Nat.Prime 35911 :=
  L _ 12 [2, 3, 5, 7, 19] (by simp [prime_2, prime_3, prime_5, prime_7, prime_19])

theorem prime_37831 : Nat.Prime 37831 :=
  L _ 3 [2, 3, 5, 13, 97] (by simp [prime_2, prime_3, prime_5, prime_13, prime_97])

theorem prime_41413 : Nat.Prime 41413 :=
  L _ 6 [2, 3, 7, 17, 29] (by simp [prime_2, prime_3, prime_7, prime_17, prime_29])

theorem prime_41617 : Nat.Prime 41617 :=
  L _ 5 [2, 3, 17] (by simp [prime_2, prime_3, prime_17])

theorem prime_42643 : Nat.Prime 42643 :=
  L _ 2 [2, 3, 23, 103] (by simp [prime_2, prime_3, prime_23, prime_103])

theorem prime_43891 : Nat.Prime 43891 :=
  L _ 3 [2, 3, 5, 7, 11, 19] (by simp [prime_2, prime_3, prime_5, prime_7, prime_11, prime_19])

theorem prime_46441 : Nat.Prime 46441 :=
  L _ 7 [2, 3, 5, 43] (by simp [prime_2, prime_3, prime_5, prime_43])

theorem prime_47743 : Nat.Prime 47743 :=
  L _ 3 [2, 3, 73, 109] (by simp [prime_2, prime_3, prime_73, prime_109])

theorem prime_53593 : Nat.Prime 53593 :=
  L _ 5 [2, 3, 7, 11, 29] (by simp [prime_2, prime_3, prime_7, prime_11, prime_29])

theorem prime_55933 : Nat.Prime 55933 :=
  L _ 2 [2, 3, 59, 79] (by simp [prime_2, prime_3, prime_59, prime_79])

theorem prime_60271 : Nat.Prime 60271 :=
  L _ 3 [2, 3, 5, 7, 41] (by simp [prime_2, prime_3, prime_5, prime_7, prime_41])

theorem prime_60763 : Nat.Prime 60763 :=
  L _ 3 [2, 3, 13, 19, 41] (by simp [prime_2, prime_3, prime_13, prime_19, prime_41])

theorem prime_67601 : Nat.Prime 67601 :=
  L _ 3 [2, 5, 13] (by simp [prime_2, prime_5, prime_13])

theorem prime_71023 : Nat.Prime 71023 :=
  L _ 6 [2, 3, 7, 19, 89] (by simp [prime_2, prime_3, prime_7, prime_19, prime_89])

theorem prime_74257 : Nat.Prime 74257 :=
  L _ 5 [2, 3, 7, 13, 17] (by simp [prime_2, prime_3, prime_7, prime_13, prime_17])

theorem prime_78121 : Nat.Prime 78121 :=
  L _ 11 [2, 3, 5, 7, 31] (by simp [prime_2, prime_3, prime_5, prime_7, prime_31])

theorem prime_82657 : Nat.Prime 82657 :=
  L _ 10 [2, 3, 7, 41] (by simp [prime_2, prime_3, prime_7, prime_41])

theorem prime_83233 : Nat.Prime 83233 :=
  L _ 7 [2, 3, 17] (by simp [prime_2, prime_3, prime_17])

theorem prime_84391 : Nat.Prime 84391 :=
  L _ 3 [2, 3, 5, 29, 97] (by simp [prime_2, prime_3, prime_5, prime_29, prime_97])

theorem prime_86143 : Nat.Prime 86143 :=
  L _ 3 [2, 3, 7, 293] (by simp [prime_2, prime_3, prime_7, prime_293])

theorem prime_90001 : Nat.Prime 90001 :=
  L _ 13 [2, 3, 5] (by simp [prime_2, prime_3, prime_5])

theorem prime_292561 : Nat.Prime 292561 :=
  L _ 7 [2, 3, 5, 23, 53] (by simp [prime_2, prime_3, prime_5, prime_23, prime_53])

theorem prime_421 : Nat.Prime 421 := by norm_num

theorem prime_732541 : Nat.Prime 732541 :=
  L _ 10 [2, 3, 5, 29, 421] (by simp [prime_2, prime_3, prime_5, prime_29, prime_421])

theorem prime_1772893 : Nat.Prime 1772893 :=
  L _ 17 [2, 3, 11, 37] (by simp [prime_2, prime_3, prime_11, prime_37])

theorem prime_1824841 : Nat.Prime 1824841 :=
  L _ 13 [2, 3, 5, 37, 137] (by simp [prime_2, prime_3, prime_5, prime_37, prime_137])

theorem prime_3500201 : Nat.Prime 3500201 :=
  L _ 3 [2, 5, 11, 37, 43] (by simp [prime_2, prime_5, prime_11, prime_37, prime_43])

theorem prime_4778021 : Nat.Prime 4778021 :=
  L _ 2 [2, 5, 13, 17, 23, 47] (by simp [prime_2, prime_5, prime_13, prime_17, prime_23, prime_47])

theorem prime_397 : Nat.Prime 397 := by norm_num

theorem prime_16007041 : Nat.Prime 16007041 :=
  L _ 13 [2, 3, 5, 7, 397] (by simp [prime_2, prime_3, prime_5, prime_7, prime_397])

theorem prime_17846401 : Nat.Prime 17846401 :=
  L _ 7 [2, 3, 5, 11, 13] (by simp [prime_2, prime_3, prime_5, prime_11, prime_13])

theorem prime_28792661 : Nat.Prime 28792661 :=
  L _ 2 [2, 5, 13, 37, 41, 73] (by simp [prime_2, prime_5, prime_13, prime_37, prime_41, prime_73])

theorem prime_3121 : Nat.Prime 3121 := by norm_num

theorem prime_39449441 : Nat.Prime 39449441 :=
  L _ 7 [2, 5, 79, 3121] (by simp [prime_2, prime_5, prime_79, prime_3121])

theorem prime_48037081 : Nat.Prime 48037081 :=
  L _ 17 [2, 3, 5, 7, 13, 53, 83] (by simp [prime_2, prime_3, prime_5, prime_7, prime_13, prime_53, prime_83])

theorem prime_3613 : Nat.Prime 3613 := by norm_num

theorem prime_52822061 : Nat.Prime 52822061 :=
  L _ 2 [2, 5, 17, 43, 3613] (by simp [prime_2, prime_5, prime_17, prime_43, prime_3613])

theorem prime_71630833 : Nat.Prime 71630833 :=
  L _ 10 [2, 3, 7, 13, 23, 31] (by simp [prime_2, prime_3, prime_7, prime_13, prime_23, prime_31])

theorem prime_141146281 : Nat.Prime 141146281 :=
  L _ 14 [2, 3, 5, 11, 109] (by simp [prime_2, prime_3, prime_5, prime_11, prime_109])

theorem prime_557 : Nat.Prime 557 := by norm_num

theorem prime_195534851 : Nat.Prime 195534851 :=
  L _ 2 [2, 5, 7, 17, 59, 557] (by simp [prime_2, prime_5, prime_7, prime_17, prime_59, prime_557])

theorem prime_7321 : Nat.Prime 7321 := by norm_num

theorem prime_212601841 : Nat.Prime 212601841 :=
  L _ 34 [2, 3, 5, 11, 7321] (by simp [prime_2, prime_3, prime_5, prime_11, prime_7321])

theorem prime_223364311 : Nat.Prime 223364311 :=
  L _ 3 [2, 3, 5, 13, 41, 61, 229] (by simp [prime_2, prime_3, prime_5, prime_13, prime_41, prime_61, prime_229])

theorem prime_1613 : Nat.Prime 1613 := by norm_num

theorem prime_262209281 : Nat.Prime 262209281 :=
  L _ 3 [2, 5, 127, 1613] (by simp [prime_2, prime_5, prime_127, prime_1613])

theorem prime_279086341 : Nat.Prime 279086341 :=
  L _ 6 [2, 3, 5, 13, 43, 53, 157] (by simp [prime_2, prime_3, prime_5, prime_13, prime_43, prime_53, prime_157])

theorem prime_310565641 : Nat.Prime 310565641 :=
  L _ 41 [2, 3, 5, 7, 11, 19, 29, 61] (by simp [prime_2, prime_3, prime_5, prime_7, prime_11, prime_19, prime_29, prime_61])

theorem prime_701 : Nat.Prime 701 := by norm_num

theorem prime_329708341 : Nat.Prime 329708341 :=
  L _ 6 [2, 3, 5, 13, 67, 701] (by simp [prime_2, prime_3, prime_5, prime_13, prime_67, prime_701])

theorem prime_10513 : Nat.Prime 10513 :=
  L _ 7 [2, 3, 73] (by simp [prime_2, prime_3, prime_73])

theorem prime_445120421 : Nat.Prime 445120421 :=
  L _ 2 [2, 5, 29, 73, 10513] (by simp [prime_2, prime_5, prime_29, prime_73, prime_10513])

theorem prime_641 : Nat.Prime 641 := by norm_num

theorem prime_566124791 : Nat.Prime 566124791 :=
  L _ 11 [2, 5, 7, 11, 31, 37, 641] (by simp [prime_2, prime_5, prime_7, prime_11, prime_31, prime_37, prime_641])

theorem prime_603727801 : Nat.Prime 603727801 :=
  L _ 11 [2, 3, 5, 13, 17, 29, 157] (by simp [prime_2, prime_3, prime_5, prime_13, prime_17, prime_29, prime_157])

theorem prime_13613 : Nat.Prime 13613 :=
  L _ 2 [2, 41, 83] (by simp [prime_2, prime_41, prime_83])

theorem prime_745720141 : Nat.Prime 745720141 :=
  L _ 7 [2, 3, 5, 11, 83, 13613] (by simp [prime_2, prime_3, prime_5, prime_11, prime_83, prime_13613])

theorem prime_331 : Nat.Prime 331 := by norm_num

theorem prime_917087137 : Nat.Prime 917087137 :=
  L _ 5 [2, 3, 7, 19, 31, 331] (by simp [prime_2, prime_3, prime_7, prime_19, prime_31, prime_331])

theorem prime_15313 : Nat.Prime 15313 :=
  L _ 5 [2, 3, 11, 29] (by simp [prime_2, prime_3, prime_11, prime_29])

theorem prime_943280801 : Nat.Prime 943280801 :=
  L _ 3 [2, 5, 7, 11, 15313] (by simp [prime_2, prime_5, prime_7, prime_11, prime_15313])

theorem prime_987082981 : Nat.Prime 987082981 :=
  L _ 22 [2, 3, 5, 13, 59, 89, 241] (by simp [prime_2, prime_3, prime_5, prime_13, prime_59, prime_89, prime_241])

theorem prime_1121479633 : Nat.Prime 1121479633 :=
  L _ 20 [2, 3, 7, 13, 23, 61] (by simp [prime_2, prime_3, prime_7, prime_13, prime_23, prime_61])

theorem prime_1171316401 : Nat.Prime 1171316401 :=
  L _ 11 [2, 3, 5, 23, 31, 37] (by simp [prime_2, prime_3, prime_5, prime_23, prime_31, prime_37])

theorem prime_1394714501 : Nat.Prime 1394714501 :=
  L _ 2 [2, 5, 97, 149, 193] (by simp [prime_2, prime_5, prime_97, prime_149, prime_193])

theorem prime_509 : Nat.Prime 509 := by norm_num

theorem prime_1880816081 : Nat.Prime 1880816081 :=
  L _ 3 [2, 5, 11, 13, 17, 19, 509] (by simp [prime_2, prime_5, prime_11, prime_13, prime_17, prime_19, prime_509])

theorem prime_4973 : Nat.Prime 4973 := by norm_num

theorem prime_2461933381 : Nat.Prime 2461933381 :=
  L _ 2 [2, 3, 5, 37, 223, 4973] (by simp [prime_2, prime_3, prime_5, prime_37, prime_223, prime_4973])

theorem prime_2562840001 : Nat.Prime 2562840001 :=
  L _ 11 [2, 3, 5, 7, 113] (by simp [prime_2, prime_3, prime_5, prime_7, prime_113])

theorem prime_5153 : Nat.Prime 5153 := by norm_num

theorem prime_2666986681 : Nat.Prime 2666986681 :=
  L _ 11 [2, 3, 5, 19, 227, 5153] (by simp [prime_2, prime_3, prime_5, prime_19, prime_227, prime_5153])

theorem prime_3276517921 : Nat.Prime 3276517921 :=
  L _ 19 [2, 3, 5, 13, 239] (by simp [prime_2, prime_3, prime_5, prime_13, prime_239])

theorem prime_3544475761 : Nat.Prime 3544475761 :=
  L _ 11 [2, 3, 5, 7, 61] (by simp [prime_2, prime_3, prime_5, prime_7, prime_61])

theorem prime_3782742017 : Nat.Prime 3782742017 :=
  L _ 3 [2, 31] (by simp [prime_2, prime_31])

theorem prime_1069 : Nat.Prime 1069 := by norm_num

theorem prime_3859624501 : Nat.Prime 3859624501 :=
  L _ 13 [2, 3, 5, 29, 83, 1069] (by simp [prime_2, prime_3, prime_5, prime_29, prime_83, prime_1069])

theorem prime_4081021561 : Nat.Prime 4081021561 :=
  L _ 17 [2, 3, 5, 7, 11, 23, 37, 173] (by simp [prime_2, prime_3, prime_5, prime_7, prime_11, prime_23, prime_37, prime_173])

theorem prime_433 : Nat.Prime 433 := by norm_num

theorem prime_4178766091 : Nat.Prime 4178766091 :=
  L _ 2 [2, 3, 5, 17, 127, 149, 433] (by simp [prime_2, prime_3, prime_5, prime_17, prime_127, prime_149, prime_433])

theorem prime_4244897281 : Nat.Prime 4244897281 :=
  L _ 37 [2, 3, 5, 13, 17, 41, 61] (by simp [prime_2, prime_3, prime_5, prime_13, prime_17, prime_41, prime_61])

theorem prime_1321 : Nat.Prime 1321 := by norm_num

theorem prime_4345561601 : Nat.Prime 4345561601 :=
  L _ 3 [2, 5, 257, 1321] (by simp [prime_2, prime_5, prime_257, prime_1321])

theorem prime_4640402521 : Nat.Prime 4640402521 :=
  L _ 7 [2, 3, 5, 13, 29, 131] (by simp [prime_2, prime_3, prime_5, prime_13, prime_29, prime_131])

theorem prime_6917 : Nat.Prime 6917 := by norm_num

theorem prime_4802611441 : Nat.Prime 4802611441 :=
  L _ 29 [2, 3, 5, 11, 263, 6917] (by simp [prime_2, prime_3, prime_5, prime_11, prime_263, prime_6917])

theorem prime_4950230741 : Nat.Prime 4950230741 :=
  L _ 3 [2, 5, 7, 13, 19, 37, 53, 73] (by simp [prime_2, prime_5, prime_7, prime_13, prime_19, prime_37, prime_53, prime_73])

theorem prime_389 : Nat.Prime 389 := by norm_num

theorem prime_5657051951 : Nat.Prime 5657051951 :=
  L _ 17 [2, 5, 11, 137, 193, 389] (by simp [prime_2, prime_5, prime_11, prime_137, prime_193, prime_389])

theorem prime_37813 : Nat.Prime 37813 :=
  L _ 2 [2, 3, 23, 137] (by simp [prime_2, prime_3, prime_23, prime_137])

theorem prime_5740013401 : Nat.Prime 5740013401 :=
  L _ 7 [2, 3, 5, 11, 23, 37813] (by simp [prime_2, prime_3, prime_5, prime_11, prime_23, prime_37813])

theorem prime_7673 : Nat.Prime 7673 := by norm_num

theorem prime_5908670381 : Nat.Prime 5908670381 :=
  L _ 2 [2, 5, 139, 277, 7673] (by simp [prime_2, prime_5, prime_139, prime_277, prime_7673])

theorem prime_2389 : Nat.Prime 2389 := by norm_num

theorem prime_6620731261 : Nat.Prime 6620731261 :=
  L _ 2 [2, 3, 5, 11, 13, 17, 19, 2389] (by simp [prime_2, prime_3, prime_5, prime_11, prime_13, prime_17, prime_19, prime_2389])

theorem prime_521 : Nat.Prime 521 := by norm_num

theorem prime_6667273471 : Nat.Prime 6667273471 :=
  L _ 6 [2, 3, 5, 11, 13, 19, 157, 521] (by simp [prime_2, prime_3, prime_5, prime_11, prime_13, prime_19, prime_157, prime_521])

theorem prime_7676563457 : Nat.Prime 7676563457 :=
  L _ 3 [2, 37] (by simp [prime_2, prime_37])

theorem prime_8821 : Nat.Prime 8821 := by norm_num

theorem prime_7754717521 : Nat.Prime 7754717521 :=
  L _ 17 [2, 3, 5, 11, 37, 8821] (by simp [prime_2, prime_3, prime_5, prime_11, prime_37, prime_8821])

theorem prime_31123 : Nat.Prime 31123 :=
  L _ 3 [2, 3, 7, 13, 19] (by simp [prime_2, prime_3, prime_7, prime_13, prime_19])

theorem prime_497969 : Nat.Prime 497969 :=
  L _ 3 [2, 31123] (by simp [prime_2, prime_31123])

theorem prime_11592718321 : Nat.Prime 11592718321 :=
  L _ 11 [2, 3, 5, 97, 497969] (by simp [prime_2, prime_3, prime_5, prime_97, prime_497969])

theorem prime_13564461457 : Nat.Prime 13564461457 :=
  L _ 10 [2, 3, 7, 13, 19, 43, 181] (by simp [prime_2, prime_3, prime_7, prime_13, prime_19, prime_43, prime_181])

theorem prime_523 : Nat.Prime 523 := by norm_num

theorem prime_52379047267 : Nat.Prime 52379047267 :=
  L _ 2 [2, 3, 7, 13, 31, 61, 97, 523] (by simp [prime_2, prime_3, prime_7, prime_13, prime_31, prime_61, prime_97, prime_523])

theorem prime_8627 : Nat.Prime 8627 := by norm_num

theorem prime_5843 : Nat.Prime 5843 := by norm_num

theorem prime_502499 : Nat.Prime 502499 :=
  L _ 2 [2, 43, 5843] (by simp [prime_2, prime_43, prime_5843])

theorem prime_234093179143 : Nat.Prime 234093179143 :=
  L _ 3 [2, 3, 8627, 502499] (by simp [prime_2, prime_3, prime_8627, prime_502499])

theorem prime_5413 : Nat.Prime 5413 := by norm_num

theorem prime_13633 : Nat.Prime 13633 :=
  L _ 5 [2, 3, 71] (by simp [prime_2, prime_3, prime_71])

theorem prime_295181717 : Nat.Prime 295181717 :=
  L _ 2 [2, 5413, 13633] (by simp [prime_2, prime_5413, prime_13633])

theorem prime_276290087113 : Nat.Prime 276290087113 :=
  L _ 7 [2, 3, 13, 295181717] (by simp [prime_2, prime_3, prime_13, prime_295181717])

theorem prime_25841 : Nat.Prime 25841 :=
  L _ 3 [2, 5, 17, 19] (by simp [prime_2, prime_5, prime_17, prime_19])

theorem prime_930277 : Nat.Prime 930277 :=
  L _ 6 [2, 3, 25841] (by simp [prime_2, prime_3, prime_25841])

theorem prime_1706128019 : Nat.Prime 1706128019 :=
  L _ 2 [2, 7, 131, 930277] (by simp [prime_2, prime_7, prime_131, prime_930277])

theorem prime_307103043421 : Nat.Prime 307103043421 :=
  L _ 6 [2, 3, 5, 1706128019] (by simp [prime_2, prime_3, prime_5, prime_1706128019])

theorem prime_438668366137 : Nat.Prime 438668366137 :=
  L _ 5 [2, 3, 7, 11, 13, 19, 29, 31, 1069] (by simp [prime_2, prime_3, prime_7, prime_11, prime_13, prime_19, prime_29, prime_31, prime_1069])

theorem prime_1249 : Nat.Prime 1249 := by norm_num

theorem prime_654022685443 : Nat.Prime 654022685443 :=
  L _ 3 [2, 3, 7, 31, 43, 47, 199, 1249] (by simp [prime_2, prime_3, prime_7, prime_31, prime_43, prime_47, prime_199, prime_1249])

theorem prime_4051 : Nat.Prime 4051 := by norm_num

theorem prime_1215301 : Nat.Prime 1215301 :=
  L _ 2 [2, 3, 5, 4051] (by simp [prime_2, prime_3, prime_5, prime_4051])

theorem prime_80209867 : Nat.Prime 80209867 :=
  L _ 2 [2, 3, 11, 1215301] (by simp [prime_2, prime_3, prime_11, prime_1215301])

theorem prime_728145172627 : Nat.Prime 728145172627 :=
  L _ 2 [2, 3, 17, 89, 80209867] (by simp [prime_2, prime_3, prime_17, prime_89, prime_80209867])

theorem prime_1303 : Nat.Prime 1303 := by norm_num

theorem prime_742912017121 : Nat.Prime 742912017121 :=
  L _ 11 [2, 3, 5, 7, 13, 19, 229, 1303] (by simp [prime_2, prime_3, prime_5, prime_7, prime_13, prime_19, prime_229, prime_1303])

theorem prime_2713 : Nat.Prime 2713 := by norm_num

theorem prime_124799 : Nat.Prime 124799 :=
  L _ 11 [2, 23, 2713] (by simp [prime_2, prime_23, prime_2713])

theorem prime_3993569 : Nat.Prime 3993569 :=
  L _ 3 [2, 124799] (by simp [prime_2, prime_124799])

theorem prime_7987139 : Nat.Prime 7987139 :=
  L _ 2 [2, 3993569] (by simp [prime_2, prime_3993569])

theorem prime_33130652573 : Nat.Prime 33130652573 :=
  L _ 2 [2, 17, 61, 7987139] (by simp [prime_2, prime_17, prime_61, prime_7987139])

theorem prime_795135661753 : Nat.Prime 795135661753 :=
  L _ 5 [2, 3, 33130652573] (by simp [prime_2, prime_3, prime_33130652573])

theorem prime_1489 : Nat.Prime 1489 := by norm_num

theorem prime_65239 : Nat.Prime 65239 :=
  L _ 3 [2, 3, 83, 131] (by simp [prime_2, prime_3, prime_83, prime_131])

theorem prime_1671600108169 : Nat.Prime 1671600108169 :=
  L _ 7 [2, 3, 239, 1489, 65239] (by simp [prime_2, prime_3, prime_239, prime_1489, prime_65239])

theorem prime_1873 : Nat.Prime 1873 := by norm_num

theorem prime_4447 : Nat.Prime 4447 := by norm_num

theorem prime_2333350772341 : Nat.Prime 2333350772341 :=
  L _ 31 [2, 3, 5, 7, 23, 29, 1873, 4447] (by simp [prime_2, prime_3, prime_5, prime_7, prime_23, prime_29, prime_1873, prime_4447])

theorem prime_659 : Nat.Prime 659 := by norm_num

theorem prime_45427 : Nat.Prime 45427 :=
  L _ 3 [2, 3, 67, 113] (by simp [prime_2, prime_3, prime_67, prime_113])

theorem prime_490339039 : Nat.Prime 490339039 :=
  L _ 3 [2, 3, 7, 257, 45427] (by simp [prime_2, prime_3, prime_7, prime_257, prime_45427])

theorem prime_3877601120413 : Nat.Prime 3877601120413 :=
  L _ 2 [2, 3, 659, 490339039] (by simp [prime_2, prime_3, prime_659, prime_490339039])

theorem prime_3083 : Nat.Prime 3083 := by norm_num

theorem prime_36997 : Nat.Prime 36997 :=
  L _ 2 [2, 3, 3083] (by simp [prime_2, prime_3, prime_3083])

theorem prime_5148618542593 : Nat.Prime 5148618542593 :=
  L _ 5 [2, 3, 7, 43, 36997] (by simp [prime_2, prime_3, prime_7, prime_43, prime_36997])

theorem prime_12743 : Nat.Prime 12743 :=
  L _ 5 [2, 23, 277] (by simp [prime_2, prime_23, prime_277])

theorem prime_5759837 : Nat.Prime 5759837 :=
  L _ 2 [2, 113, 12743] (by simp [prime_2, prime_113, prime_12743])

theorem prime_7423934547019 : Nat.Prime 7423934547019 :=
  L _ 7 [2, 3, 11, 59, 331, 5759837] (by simp [prime_2, prime_3, prime_11, prime_59, prime_331, prime_5759837])

theorem prime_7351 : Nat.Prime 7351 := by norm_num

theorem prime_11016462577051 : Nat.Prime 11016462577051 :=
  L _ 2 [2, 3, 5, 7, 31, 103, 149, 7351] (by simp [prime_2, prime_3, prime_5, prime_7, prime_31, prime_103, prime_149, prime_7351])

theorem prime_16157823282721 : Nat.Prime 16157823282721 :=
  L _ 11 [2, 3, 5, 7, 37, 53, 97] (by simp [prime_2, prime_3, prime_5, prime_7, prime_37, prime_53, prime_97])

theorem prime_4153 : Nat.Prime 4153 := by norm_num

theorem prime_25002115044733 : Nat.Prime 25002115044733 :=
  L _ 2 [2, 3, 7, 19, 43, 4153] (by simp [prime_2, prime_3, prime_7, prime_19, prime_43, prime_4153])

theorem prime_2647 : Nat.Prime 2647 := by norm_num

theorem prime_4969 : Nat.Prime 4969 := by norm_num

theorem prime_41631195371767 : Nat.Prime 41631195371767 :=
  L _ 3 [2, 3, 7, 11, 13, 17, 31, 2647, 4969] (by simp [prime_2, prime_3, prime_7, prime_11, prime_13, prime_17, prime_31, prime_2647, prime_4969])

theorem prime_12097 : Nat.Prime 12097 :=
  L _ 5 [2, 3, 7] (by simp [prime_2, prime_3, prime_7])

theorem prime_48551233240513 : Nat.Prime 48551233240513 :=
  L _ 29 [2, 3, 191, 12097] (by simp [prime_2, prime_3, prime_191, prime_12097])

theorem prime_853 : Nat.Prime 853 := by norm_num

theorem prime_6883 : Nat.Prime 6883 := by norm_num

theorem prime_113897620456621 : Nat.Prime 113897620456621 :=
  L _ 6 [2, 3, 5, 7, 11, 13, 17, 19, 853, 6883] (by simp [prime_2, prime_3, prime_5, prime_7, prime_11, prime_13, prime_17, prime_19, prime_853, prime_6883])

theorem prime_117037014538627 : Nat.Prime 117037014538627 :=
  L _ 3 [2, 3, 7, 13, 17, 19, 37, 43, 163, 853] (by simp [prime_2, prime_3, prime_7, prime_13, prime_17, prime_19, prime_37, prime_43, prime_163, prime_853])

theorem prime_169145005496461 : Nat.Prime 169145005496461 :=
  L _ 6 [2, 3, 5, 7, 19, 47, 59, 127, 139, 433] (by simp [prime_2, prime_3, prime_5, prime_7, prime_19, prime_47, prime_59, prime_127, prime_139, prime_433])

theorem prime_1471 : Nat.Prime 1471 := by norm_num

theorem prime_1609 : Nat.Prime 1609 := by norm_num

theorem prime_251059142817757 : Nat.Prime 251059142817757 :=
  L _ 14 [2, 3, 7, 13, 43, 251, 1471, 1609] (by simp [prime_2, prime_3, prime_7, prime_13, prime_43, prime_251, prime_1471, prime_1609])

theorem prime_3433 : Nat.Prime 3433 := by norm_num

theorem prime_378890487846991 : Nat.Prime 378890487846991 :=
  L _ 19 [2, 3, 5, 7, 269, 3433] (by simp [prime_2, prime_3, prime_5, prime_7, prime_269, prime_3433])

theorem prime_24571 : Nat.Prime 24571 :=
  L _ 7 [2, 3, 5, 7, 13] (by simp [prime_2, prime_3, prime_5, prime_7, prime_13])

theorem prime_396109924202611 : Nat.Prime 396109924202611 :=
  L _ 11 [2, 3, 5, 271, 24571] (by simp [prime_2, prime_3, prime_5, prime_271, prime_24571])

theorem prime_727 : Nat.Prime 727 := by norm_num

theorem prime_26227 : Nat.Prime 26227 :=
  L _ 3 [2, 3, 31, 47] (by simp [prime_2, prime_3, prime_31, prime_47])

theorem prime_490563386242441 : Nat.Prime 490563386242441 :=
  L _ 13 [2, 3, 5, 7, 109, 281, 727, 26227] (by simp [prime_2, prime_3, prime_5, prime_7, prime_109, prime_281, prime_727, prime_26227])

theorem prime_4243 : Nat.Prime 4243 := by norm_num

theorem prime_697979488493827 : Nat.Prime 697979488493827 :=
  L _ 3 [2, 3, 7, 11, 67, 149, 1321, 4243] (by simp [prime_2, prime_3, prime_7, prime_11, prime_67, prime_149, prime_1321, prime_4243])

theorem prime_714540988079101 : Nat.Prime 714540988079101 :=
  L _ 11 [2, 3, 5, 7, 13, 23, 4243] (by simp [prime_2, prime_3, prime_5, prime_7, prime_13, prime_23, prime_4243])

theorem prime_353 : Nat.Prime 353 := by norm_num

theorem prime_443 : Nat.Prime 443 := by norm_num

theorem prime_1367 : Nat.Prime 1367 := by norm_num

theorem prime_5558022419 : Nat.Prime 5558022419 :=
  L _ 2 [2, 13, 353, 443, 1367] (by simp [prime_2, prime_13, prime_353, prime_443, prime_1367])

theorem prime_932047011531787 : Nat.Prime 932047011531787 :=
  L _ 2 [2, 3, 19, 1471, 5558022419] (by simp [prime_2, prime_3, prime_19, prime_1471, prime_5558022419])

theorem prime_653 : Nat.Prime 653 := by norm_num

theorem prime_1481 : Nat.Prime 1481 := by norm_num

theorem prime_1061 : Nat.Prime 1061 := by norm_num

theorem prime_53051 : Nat.Prime 53051 :=
  L _ 6 [2, 5, 1061] (by simp [prime_2, prime_5, prime_1061])

theorem prime_4137979 : Nat.Prime 4137979 :=
  L _ 2 [2, 3, 13, 53051] (by simp [prime_2, prime_3, prime_13, prime_53051])

theorem prime_1032467115462127 : Nat.Prime 1032467115462127 :=
  L _ 3 [2, 3, 43, 653, 1481, 4137979] (by simp [prime_2, prime_3, prime_43, prime_653, prime_1481, prime_4137979])

theorem prime_1319 : Nat.Prime 1319 := by norm_num

theorem prime_5501 : Nat.Prime 5501 := by norm_num

theorem prime_1221223 : Nat.Prime 1221223 :=
  L _ 3 [2, 3, 37, 5501] (by simp [prime_2, prime_3, prime_37, prime_5501])

theorem prime_659460421 : Nat.Prime 659460421 :=
  L _ 14 [2, 3, 5, 1221223] (by simp [prime_2, prime_3, prime_5, prime_1221223])

theorem prime_10551366737 : Nat.Prime 10551366737 :=
  L _ 3 [2, 659460421] (by simp [prime_2, prime_659460421])

theorem prime_3006126588838249 : Nat.Prime 3006126588838249 :=
  L _ 11 [2, 3, 1319, 10551366737] (by simp [prime_2, prime_3, prime_1319, prime_10551366737])

theorem prime_9161 : Nat.Prime 9161 := by norm_num

theorem prime_2129 : Nat.Prime 2129 := by norm_num

theorem prime_2669767 : Nat.Prime 2669767 :=
  L _ 5 [2, 3, 11, 19, 2129] (by simp [prime_2, prime_3, prime_11, prime_19, prime_2129])

theorem prime_13343495467 : Nat.Prime 13343495467 :=
  L _ 5 [2, 3, 7, 17, 2669767] (by simp [prime_2, prime_3, prime_7, prime_17, prime_2669767])

theorem prime_12712935245211449 : Nat.Prime 12712935245211449 :=
  L _ 3 [2, 13, 9161, 13343495467] (by simp [prime_2, prime_13, prime_9161, prime_13343495467])

theorem prime_32803 : Nat.Prime 32803 :=
  L _ 5 [2, 3, 7, 11, 71] (by simp [prime_2, prime_3, prime_7, prime_11, prime_71])

theorem prime_347 : Nat.Prime 347 := by norm_num

theorem prime_1429 : Nat.Prime 1429 := by norm_num

theorem prime_1558993273 : Nat.Prime 1558993273 :=
  L _ 5 [2, 3, 131, 347, 1429] (by simp [prime_2, prime_3, prime_131, prime_347, prime_1429])

theorem prime_1534189690026571 : Nat.Prime 1534189690026571 :=
  L _ 7 [2, 3, 5, 32803, 1558993273] (by simp [prime_2, prime_3, prime_5, prime_32803, prime_1558993273])

theorem prime_27615414420478279 : Nat.Prime 27615414420478279 :=
  L _ 3 [2, 3, 1534189690026571] (by simp [prime_2, prime_3, prime_1534189690026571])

theorem prime_11551 : Nat.Prime 11551 :=
  L _ 7 [2, 3, 5, 7, 11] (by simp [prime_2, prime_3, prime_5, prime_7, prime_11])

theorem prime_467 : Nat.Prime 467 := by norm_num

theorem prime_643 : Nat.Prime 643 := by norm_num

theorem prime_2402249 : Nat.Prime 2402249 :=
  L _ 3 [2, 467, 643] (by simp [prime_2, prime_467, prime_643])

theorem prime_42813305703775489 : Nat.Prime 42813305703775489 :=
  L _ 59 [2, 3, 7, 41, 11551, 2402249] (by simp [prime_2, prime_3, prime_7, prime_41, prime_11551, prime_2402249])

theorem prime_13567 : Nat.Prime 13567 :=
  L _ 3 [2, 3, 7, 17, 19] (by simp [prime_2, prime_3, prime_7, prime_17, prime_19])

theorem prime_71551 : Nat.Prime 71551 :=
  L _ 6 [2, 3, 5, 53] (by simp [prime_2, prime_3, prime_5, prime_53])

theorem prime_2067660048211 : Nat.Prime 2067660048211 :=
  L _ 2 [2, 3, 5, 71, 13567, 71551] (by simp [prime_2, prime_3, prime_5, prime_71, prime_13567, prime_71551])

theorem prime_51670824604792891 : Nat.Prime 51670824604792891 :=
  L _ 3 [2, 3, 5, 7, 17, 2067660048211] (by simp [prime_2, prime_3, prime_5, prime_7, prime_17, prime_2067660048211])

theorem prime_263677 : Nat.Prime 263677 :=
  L _ 2 [2, 3, 7, 43, 73] (by simp [prime_2, prime_3, prime_7, prime_43, prime_73])

theorem prime_51963194757316081 : Nat.Prime 51963194757316081 :=
  L _ 19 [2, 3, 5, 7, 17, 31, 41, 61, 89, 263677] (by simp [prime_2, prime_3, prime_5, prime_7, prime_17, prime_31, prime_41, prime_61, prime_89, prime_263677])

theorem prime_15877 : Nat.Prime 15877 :=
  L _ 5 [2, 3, 7] (by simp [prime_2, prime_3, prime_7])

theorem prime_1968749 : Nat.Prime 1968749 :=
  L _ 2 [2, 31, 15877] (by simp [prime_2, prime_31, prime_15877])

theorem prime_60081451169922001 : Nat.Prime 60081451169922001 :=
  L _ 22 [2, 3, 5, 7, 13, 31, 601, 1968749] (by simp [prime_2, prime_3, prime_5, prime_7, prime_13, prime_31, prime_601, prime_1968749])

theorem prime_2011 : Nat.Prime 2011 := by norm_num

theorem prime_3851 : Nat.Prime 3851 := by norm_num

theorem prime_5581 : Nat.Prime 5581 := by norm_num

theorem prime_178250690949465223 : Nat.Prime 178250690949465223 :=
  L _ 5 [2, 3, 11, 53, 131, 2011, 3851, 5581] (by simp [prime_2, prime_3, prime_11, prime_53, prime_131, prime_2011, prime_3851, prime_5581])

theorem prime_419 : Nat.Prime 419 := by norm_num

theorem prime_3671 : Nat.Prime 3671 := by norm_num

theorem prime_154183 : Nat.Prime 154183 :=
  L _ 3 [2, 3, 7, 3671] (by simp [prime_2, prime_3, prime_7, prime_3671])

theorem prime_3700393 : Nat.Prime 3700393 :=
  L _ 15 [2, 3, 154183] (by simp [prime_2, prime_3, prime_154183])

theorem prime_88643 : Nat.Prime 88643 :=
  L _ 2 [2, 23, 41, 47] (by simp [prime_2, prime_23, prime_41, prime_47])

theorem prime_10282589 : Nat.Prime 10282589 :=
  L _ 2 [2, 29, 88643] (by simp [prime_2, prime_29, prime_88643])

theorem prime_191313491157394357 : Nat.Prime 191313491157394357 :=
  L _ 2 [2, 3, 419, 3700393, 10282589] (by simp [prime_2, prime_3, prime_419, prime_3700393, prime_10282589])

theorem prime_1433 : Nat.Prime 1433 := by norm_num

theorem prime_103177 : Nat.Prime 103177 :=
  L _ 10 [2, 3, 1433] (by simp [prime_2, prime_3, prime_1433])

theorem prime_23318003 : Nat.Prime 23318003 :=
  L _ 2 [2, 113, 103177] (by simp [prime_2, prime_113, prime_103177])

theorem prime_139908019 : Nat.Prime 139908019 :=
  L _ 2 [2, 3, 23318003] (by simp [prime_2, prime_3, prime_23318003])

theorem prime_559632077 : Nat.Prime 559632077 :=
  L _ 2 [2, 139908019] (by simp [prime_2, prime_139908019])

theorem prime_26234432505607 : Nat.Prime 26234432505607 :=
  L _ 3 [2, 3, 13, 601, 559632077] (by simp [prime_2, prime_3, prime_13, prime_601, prime_559632077])

theorem prime_785616315812907223 : Nat.Prime 785616315812907223 :=
  L _ 3 [2, 3, 7, 23, 31, 26234432505607] (by simp [prime_2, prime_3, prime_7, prime_23, prime_31, prime_26234432505607])

theorem prime_7187 : Nat.Prime 7187 := by norm_num

theorem prime_1487319446744617201 : Nat.Prime 1487319446744617201 :=
  L _ 23 [2, 3, 5, 11, 13, 17, 31, 47, 181, 269, 7187] (by simp [prime_2, prime_3, prime_5, prime_11, prime_13, prime_17, prime_31, prime_47, prime_181, prime_269, prime_7187])

theorem prime_19801 : Nat.Prime 19801 :=
  L _ 13 [2, 3, 5, 11] (by simp [prime_2, prime_3, prime_5, prime_11])

theorem prime_2459374189984879201 : Nat.Prime 2459374189984879201 :=
  L _ 7 [2, 3, 5, 11, 199, 19801] (by simp [prime_2, prime_3, prime_5, prime_11, prime_199, prime_19801])

theorem prime_1031 : Nat.Prime 1031 := by norm_num

theorem prime_8161 : Nat.Prime 8161 := by norm_num

theorem prime_2758390168567407151 : Nat.Prime 2758390168567407151 :=
  L _ 3 [2, 3, 5, 7, 29, 37, 43, 67, 101, 1031, 8161] (by simp [prime_2, prime_3, prime_5, prime_7, prime_29, prime_37, prime_43, prime_67, prime_101, prime_1031, prime_8161])

theorem prime_16811 : Nat.Prime 16811 :=
  L _ 7 [2, 5, 41] (by simp [prime_2, prime_5, prime_41])

theorem prime_638819 : Nat.Prime 638819 :=
  L _ 2 [2, 19, 16811] (by simp [prime_2, prime_19, prime_16811])

theorem prime_26830399 : Nat.Prime 26830399 :=
  L _ 6 [2, 3, 7, 638819] (by simp [prime_2, prime_3, prime_7, prime_638819])

theorem prime_590268779 : Nat.Prime 590268779 :=
  L _ 2 [2, 11, 26830399] (by simp [prime_2, prime_11, prime_26830399])

theorem prime_3282747916283682841 : Nat.Prime 3282747916283682841 :=
  L _ 13 [2, 3, 5, 7, 17, 109, 397, 590268779] (by simp [prime_2, prime_3, prime_5, prime_7, prime_17, prime_109, prime_397, prime_590268779])

theorem prime_829 : Nat.Prime 829 := by norm_num

theorem prime_449 : Nat.Prime 449 := by norm_num

theorem prime_113149 : Nat.Prime 113149 :=
  L _ 10 [2, 3, 7, 449] (by simp [prime_2, prime_3, prime_7, prime_449])

theorem prime_3394471 : Nat.Prime 3394471 :=
  L _ 3 [2, 3, 5, 113149] (by simp [prime_2, prime_3, prime_5, prime_113149])

theorem prime_3708738068624742037 : Nat.Prime 3708738068624742037 :=
  L _ 5 [2, 3, 13, 97, 251, 347, 829, 3394471] (by simp [prime_2, prime_3, prime_13, prime_97, prime_251, prime_347, prime_829, prime_3394471])

theorem prime_1231 : Nat.Prime 1231 := by norm_num

theorem prime_6949 : Nat.Prime 6949 := by norm_num

theorem prime_2309639131 : Nat.Prime 2309639131 :=
  L _ 2 [2, 3, 5, 1231, 6949] (by simp [prime_2, prime_3, prime_5, prime_1231, prime_6949])

theorem prime_27715669573 : Nat.Prime 27715669573 :=
  L _ 5 [2, 3, 2309639131] (by simp [prime_2, prime_3, prime_2309639131])

theorem prime_4125771202038523801 : Nat.Prime 4125771202038523801 :=
  L _ 38 [2, 3, 5, 7, 23, 67, 27715669573] (by simp [prime_2, prime_3, prime_5, prime_7, prime_23, prime_67, prime_27715669573])

theorem prime_349 : Nat.Prime 349 := by norm_num

theorem prime_4236788916445091761 : Nat.Prime 4236788916445091761 :=
  L _ 7 [2, 3, 5, 13, 53, 71, 107, 349] (by simp [prime_2, prime_3, prime_5, prime_13, prime_53, prime_71, prime_107, prime_349])

theorem prime_971 : Nat.Prime 971 := by norm_num

theorem prime_4894089763731084001 : Nat.Prime 4894089763731084001 :=
  L _ 22 [2, 3, 5, 7, 17, 31, 109, 277, 419, 971] (by simp [prime_2, prime_3, prime_5, prime_7, prime_17, prime_31, prime_109, prime_277, prime_419, prime_971])

theorem prime_2381 : Nat.Prime 2381 := by norm_num

theorem prime_219053 : Nat.Prime 219053 :=
  L _ 2 [2, 23, 2381] (by simp [prime_2, prime_23, prime_2381])

theorem prime_28914997 : Nat.Prime 28914997 :=
  L _ 2 [2, 3, 11, 219053] (by simp [prime_2, prime_3, prime_11, prime_219053])

theorem prime_911 : Nat.Prime 911 := by norm_num

theorem prime_1039 : Nat.Prime 1039 := by norm_num

theorem prime_18930581 : Nat.Prime 18930581 :=
  L _ 7 [2, 5, 911, 1039] (by simp [prime_2, prime_5, prime_911, prime_1039])

theorem prime_908667889 : Nat.Prime 908667889 :=
  L _ 7 [2, 3, 18930581] (by simp [prime_2, prime_3, prime_18930581])

theorem prime_7251659682503047909 : Nat.Prime 7251659682503047909 :=
  L _ 6 [2, 3, 23, 28914997, 908667889] (by simp [prime_2, prime_3, prime_23, prime_28914997, prime_908667889])

theorem prime_159431 : Nat.Prime 159431 :=
  L _ 23 [2, 5, 107, 149] (by simp [prime_2, prime_5, prime_107, prime_149])

theorem prime_8649270237608151841 : Nat.Prime 8649270237608151841 :=
  L _ 11 [2, 3, 5, 13, 29, 61, 79, 89, 233, 159431] (by simp [prime_2, prime_3, prime_5, prime_13, prime_29, prime_61, prime_79, prime_89, prime_233, prime_159431])

theorem prime_1901 : Nat.Prime 1901 := by norm_num

theorem prime_380201 : Nat.Prime 380201 :=
  L _ 6 [2, 5, 1901] (by simp [prime_2, prime_5, prime_1901])

theorem prime_373 : Nat.Prime 373 := by norm_num

theorem prime_4357387 : Nat.Prime 4357387 :=
  L _ 2 [2, 3, 11, 59, 373] (by simp [prime_2, prime_3, prime_11, prime_59, prime_373])

theorem prime_7860726149 : Nat.Prime 7860726149 :=
  L _ 2 [2, 11, 41, 4357387] (by simp [prime_2, prime_11, prime_41, prime_4357387])

theorem prime_54322683099795681201109 : Nat.Prime 54322683099795681201109 :=
  L _ 7 [2, 3, 31, 61, 89, 380201, 7860726149] (by simp [prime_2, prime_3, prime_31, prime_61, prime_89, prime_380201, prime_7860726149])

theorem prime_821 : Nat.Prime 821 := by norm_num

theorem prime_41051 : Nat.Prime 41051 :=
  L _ 2 [2, 5, 821] (by simp [prime_2, prime_5, prime_821])

theorem prime_547620341 : Nat.Prime 547620341 :=
  L _ 10 [2, 5, 23, 29, 41051] (by simp [prime_2, prime_5, prime_23, prime_29, prime_41051])

theorem prime_1195723 : Nat.Prime 1195723 :=
  L _ 2 [2, 3, 11, 61] (by simp [prime_2, prime_3, prime_11, prime_61])

theorem prime_251101831 : Nat.Prime 251101831 :=
  L _ 6 [2, 3, 5, 7, 1195723] (by simp [prime_2, prime_3, prime_5, prime_7, prime_1195723])

theorem prime_398341412240537151131351 : Nat.Prime 398341412240537151131351 :=
  L _ 11 [2, 5, 11, 23, 229, 547620341, 251101831] (by simp [prime_2, prime_5, prime_11, prime_23, prime_229, prime_547620341, prime_251101831])

set_option maxRecDepth 100000 in
theorem prime_20248745063943374161 : Nat.Prime 20248745063943374161 :=
  Hex.ECPP.compact_sound 20248745063943374161 0 20020865337836744009 11482048046023739956 1032467115462127 prime_1032467115462127 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_22390512687494871811 : Nat.Prime 22390512687494871811 :=
  Hex.ECPP.compact_sound 22390512687494871811 0 15373551930999676048 18430724808541456014 11592718321 prime_11592718321 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_31967261640497792359 : Nat.Prime 31967261640497792359 :=
  Hex.ECPP.compact_sound 31967261640497792359 0 2483368163731844784 5236216013377050913 728145172627 prime_728145172627 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_40997198072299574641 : Nat.Prime 40997198072299574641 :=
  Hex.ECPP.compact_sound 40997198072299574641 0 8861696213806247543 8434246932373758943 3877601120413 prime_3877601120413 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_549393725013829656619 : Nat.Prime 549393725013829656619 :=
  Hex.ECPP.compact_sound 549393725013829656619 0 232029967946176739248 406682125027737154381 307103043421 prime_307103043421 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_1055332095555833847049 : Nat.Prime 1055332095555833847049 :=
  Hex.ECPP.compact_sound 1055332095555833847049 0 871374817480322944966 383609402691480484219 7423934547019 prime_7423934547019 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_2346320474383711003267 : Nat.Prime 2346320474383711003267 :=
  Hex.ECPP.compact_sound 2346320474383711003267 0 1282053865179278859147 43711407812158023639 51670824604792891 prime_51670824604792891 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_2400332296989576172781 : Nat.Prime 2400332296989576172781 :=
  Hex.ECPP.compact_sound 2400332296989576172781 2400332296989576172780 1883972648063352612157 1950342167287267806792 276290087113 prime_276290087113 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_36440587962973647844003 : Nat.Prime 36440587962973647844003 :=
  Hex.ECPP.compact_sound 36440587962973647844003 0 2069323781441056168948 29000521865306109894436 42813305703775489 prime_42813305703775489 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_109912203092239643840221 : Nat.Prime 109912203092239643840221 :=
  Hex.ECPP.compact_sound 109912203092239643840221 0 92234320249137333718328 1486539415137284863209 1671600108169 prime_1671600108169 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_295606461542252244143701 : Nat.Prime 295606461542252244143701 :=
  Hex.ECPP.compact_sound 295606461542252244143701 0 83999074470879771727222 92076773581310164147297 932047011531787 prime_932047011531787 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_1067912322166172256933409 : Nat.Prime 1067912322166172256933409 :=
  Hex.ECPP.compact_sound 1067912322166172256933409 0 1065366176873763206464268 949877465179199230553656 5148618542593 prime_5148618542593 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_128200304884544982304098043 : Nat.Prime 128200304884544982304098043 :=
  Hex.ECPP.compact_sound 128200304884544982304098043 0 112281945129953871722724621 47058915792721432564410041 3006126588838249 prime_3006126588838249 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_199925808859074362604816253 : Nat.Prime 199925808859074362604816253 :=
  Hex.ECPP.compact_sound 199925808859074362604816253 18817682299728327565445292 81297376358906570643212434 123273527644179290526875627 12712935245211449 prime_12712935245211449 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_1133468790257866665699820651 : Nat.Prime 1133468790257866665699820651 :=
  Hex.ECPP.compact_sound 1133468790257866665699820651 0 388225778683727831706879838 612713237065742211363453603 31967261640497792359 prime_31967261640497792359 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_3416516508195339882861023497 : Nat.Prime 3416516508195339882861023497 :=
  Hex.ECPP.compact_sound 3416516508195339882861023497 0 1941630492409541458058891474 164654665320395729877652002 54322683099795681201109 prime_54322683099795681201109 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_9268083170677055675093747311 : Nat.Prime 9268083170677055675093747311 :=
  Hex.ECPP.compact_sound 9268083170677055675093747311 0 8392119178724703604805041966 3614165740845701718912523327 4125771202038523801 prime_4125771202038523801 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_9402856166153949620920730779 : Nat.Prime 9402856166153949620920730779 :=
  Hex.ECPP.compact_sound 9402856166153949620920730779 0 4269436220065536268369121037 2501723615189210908514109707 7251659682503047909 prime_7251659682503047909 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_87864168420575428947350683049 : Nat.Prime 87864168420575428947350683049 :=
  Hex.ECPP.compact_sound 87864168420575428947350683049 20047716820625369281423032992 18985197762636519453695069166 21270988817915599642365246782 1055332095555833847049 prime_1055332095555833847049 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_124087453690930571111731469377 : Nat.Prime 124087453690930571111731469377 :=
  Hex.ECPP.compact_sound 124087453690930571111731469377 0 38190238862012927848245329313 69958407723247362521926944288 36440587962973647844003 prime_36440587962973647844003 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_585578449280908796570517800071 : Nat.Prime 585578449280908796570517800071 :=
  Hex.ECPP.compact_sound 585578449280908796570517800071 0 135601523350098743073220719832 283185563773071421462892182955 27615414420478279 prime_27615414420478279 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_698017395312830997075404427829 : Nat.Prime 698017395312830997075404427829 :=
  Hex.ECPP.compact_sound 698017395312830997075404427829 0 153950651652089631041868180569 198992497350136372530514337151 1067912322166172256933409 prime_1067912322166172256933409 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_1506317649216778015737096702233 : Nat.Prime 1506317649216778015737096702233 :=
  Hex.ECPP.compact_sound 1506317649216778015737096702233 1179306071030484540873535727860 1267632274321768864070892303917 1173288119114186185247308477080 191313491157394357 prime_191313491157394357 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_6623284723922272872363574733923 : Nat.Prime 6623284723922272872363574733923 :=
  Hex.ECPP.compact_sound 6623284723922272872363574733923 0 2180869946591714696627783538218 2852181529396745973401231313807 549393725013829656619 prime_549393725013829656619 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_62065212901958868055012327674641 : Nat.Prime 62065212901958868055012327674641 :=
  Hex.ECPP.compact_sound 62065212901958868055012327674641 48086512502871711667432545480153 59921310270928235764249889353335 45675377937843706071901516977879 3708738068624742037 prime_3708738068624742037 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_298001434996696772340986314384801 : Nat.Prime 298001434996696772340986314384801 :=
  Hex.ECPP.compact_sound 298001434996696772340986314384801 0 55513006233729214102522436835691 189574743383633643349609583455847 785616315812907223 prime_785616315812907223 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_465021439766353452344309337783227 : Nat.Prime 465021439766353452344309337783227 :=
  Hex.ECPP.compact_sound 465021439766353452344309337783227 465021439766353452344309286115352 150132209366852407296612373344792 61756325701467216367027262377578 1133468790257866665699820651 prime_1133468790257866665699820651 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_471161741836160941100772361044841 : Nat.Prime 471161741836160941100772361044841 :=
  Hex.ECPP.compact_sound 471161741836160941100772361044841 0 460285396227699598025449704765727 68738020611308052300799557641589 698017395312830997075404427829 prime_698017395312830997075404427829 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_6037546693626668002730968676250079 : Nat.Prime 6037546693626668002730968676250079 :=
  Hex.ECPP.compact_sound 6037546693626668002730968676250079 0 3169589435139644927203657740574297 3571928343183916383173659203256752 128200304884544982304098043 prime_128200304884544982304098043 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_333582513220001946837921905803975049 : Nat.Prime 333582513220001946837921905803975049 :=
  Hex.ECPP.compact_sound 333582513220001946837921905803975049 333582513220001946837921905653447049 150418801621244705748906710409647074 283050519648324674552698033163276075 471161741836160941100772361044841 prime_471161741836160941100772361044841 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_667165026440003892537595185954476033 : Nat.Prime 667165026440003892537595185954476033 :=
  Hex.ECPP.compact_sound 667165026440003892537595185954476033 531780809063367836938329212086367849 42533624031223730718011439989539684 124064232291049063978347531135718083 333582513220001946837921905803975049 prime_333582513220001946837921905803975049 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_1334330052880007782765169510725896497 : Nat.Prime 1334330052880007782765169510725896497 :=
  Hex.ECPP.compact_sound 1334330052880007782765169510725896497 476186680221097023021509625573304165 1247684909875307666640036812699336235 468173657808202252032302340416009597 667165026440003892537595185954476033 prime_667165026440003892537595185954476033 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_1719123581448138027562643544243028633 : Nat.Prime 1719123581448138027562643544243028633 :=
  Hex.ECPP.compact_sound 1719123581448138027562643544243028633 285325804149421511020775667572742364 273401382525385889837437426658029976 399977133655014139559092035316883471 2400332296989576172781 prime_2400332296989576172781 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_5239731358468384385940814404061979761 : Nat.Prime 5239731358468384385940814404061979761 :=
  Hex.ECPP.compact_sound 5239731358468384385940814404061979761 3871452481271469990815094971123666615 4036649416375334540971911718729951239 3331283899041793882773071110273093585 87864168420575428947350683049 prime_87864168420575428947350683049 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_8136659577871589171166481673889395057 : Nat.Prime 8136659577871589171166481673889395057 :=
  Hex.ECPP.compact_sound 8136659577871589171166481673889395057 3619450542644493421246653958268851723 7492014465289527331631152515670307612 6212171934619316584795376979402626442 295606461542252244143701 prime_295606461542252244143701 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_74406725452255056452898164878319813269 : Nat.Prime 74406725452255056452898164878319813269 :=
  Hex.ECPP.compact_sound 74406725452255056452898164878319813269 0 8639261294674379518395756534127817484 54096790233726734647992606202591338832 6037546693626668002730968676250079 prime_6037546693626668002730968676250079 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_130040455502022144850071352126349600657 : Nat.Prime 130040455502022144850071352126349600657 :=
  Hex.ECPP.compact_sound 130040455502022144850071352126349600657 130040455502022144850071352126297932782 80253889250565111932882422428560168049 100776852625484963660577211534394987518 465021439766353452344309337783227 prime_465021439766353452344309337783227 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_3300858755870761330802332018946952560321 : Nat.Prime 3300858755870761330802332018946952560321 :=
  Hex.ECPP.compact_sound 3300858755870761330802332018946952560321 3215846409100085579191893105654441083610 2035257698688750045517028684455237498923 595549200289640454536992652117123527988 199925808859074362604816253 prime_199925808859074362604816253 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_35792133474583554973841412894654212574781 : Nat.Prime 35792133474583554973841412894654212574781 :=
  Hex.ECPP.compact_sound 35792133474583554973841412894654212574781 0 32842582079534034732775766584678963043191 10995546477235378961899936228486373254135 124087453690930571111731469377 prime_124087453690930571111731469377 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_45387139149543189532500720516633811710047 : Nat.Prime 45387139149543189532500720516633811710047 :=
  Hex.ECPP.compact_sound 45387139149543189532500720516633811710047 45387139149543189532500720516630420615263 28569352682970919616661834656947458361930 40480884202611136874818427912608628657094 1506317649216778015737096702233 prime_1506317649216778015737096702233 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_286766907934000005344533511826140260681801 : Nat.Prime 286766907934000005344533511826140260681801 :=
  Hex.ECPP.compact_sound 286766907934000005344533511826140260681801 0 57079090326374381434672956778882954128998 274251111263938968500985614372883900035045 6623284723922272872363574733923 prime_6623284723922272872363574733923 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_410859366928250477230827859837494644464231 : Nat.Prime 410859366928250477230827859837494644464231 :=
  Hex.ECPP.compact_sound 410859366928250477230827859837494644464231 0 403416524702934150643702833587105376212730 174267535804870254890414491138698665202382 9402856166153949620920730779 prime_9402856166153949620920730779 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_35520180554219528947280263245957158651105473 : Nat.Prime 35520180554219528947280263245957158651105473 :=
  Hex.ECPP.compact_sound 35520180554219528947280263245957158651105473 9057039372364738524711143472159679230096971 22476564561825272208193663134172976974174730 11133192300591432760104112526771250854358962 8136659577871589171166481673889395057 prime_8136659577871589171166481673889395057 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_124355508441100124814238753562889837032353177 : Nat.Prime 124355508441100124814238753562889837032353177 :=
  Hex.ECPP.compact_sound 124355508441100124814238753562889837032353177 0 50647618801517611360577805510733249221523596 84561450300906226669356357323685741399167300 5239731358468384385940814404061979761 prime_5239731358468384385940814404061979761 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_1484520425576434196455942238665054573307722183 : Nat.Prime 1484520425576434196455942238665054573307722183 :=
  Hex.ECPP.compact_sound 1484520425576434196455942238665054573307722183 0 731269364990044407700524778402647301550591865 602723289414792771714233892432591442888630878 74406725452255056452898164878319813269 prime_74406725452255056452898164878319813269 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_96002452516529296356591734645733480885300004771 : Nat.Prime 96002452516529296356591734645733480885300004771 :=
  Hex.ECPP.compact_sound 96002452516529296356591734645733480885300004771 0 34135791139495624685586291497385011355057347124 78126343450385860012710810948125875018743645914 124355508441100124814238753562889837032353177 prime_124355508441100124814238753562889837032353177 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_1805679039148520681596876824538111664095730034353 : Nat.Prime 1805679039148520681596876824538111664095730034353 :=
  Hex.ECPP.compact_sound 1805679039148520681596876824538111664095730034353 114494899768236129262383131181791219848628531159 91938916328683295672915631795425565931659594552 1734330345457018085149420551737528978863484085793 45387139149543189532500720516633811710047 prime_45387139149543189532500720516633811710047 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_129797886388894749542206446706433798879707833471911696633 : Nat.Prime 129797886388894749542206446706433798879707833471911696633 :=
  Hex.ECPP.compact_sound 129797886388894749542206446706433798879707833471911696633 9325372669919938338359428847874088504358127058174469973 34455449539630418138139317066151860218183211173313782112 11610495797361035236215670081017515751264064604243218854 1805679039148520681596876824538111664095730034353 prime_1805679039148520681596876824538111664095730034353 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_9554950705135975317989110503713576219524353533805856084849 : Nat.Prime 9554950705135975317989110503713576219524353533805856084849 :=
  Hex.ECPP.compact_sound 9554950705135975317989110503713576219524353533805856084849 0 3835424875660091458592183749670300829563667883482496517542 1532996735884827444858601215328129458450182596676758516579 35520180554219528947280263245957158651105473 prime_35520180554219528947280263245957158651105473 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_185669315993249305350455563760854460942962880865007722458941 : Nat.Prime 185669315993249305350455563760854460942962880865007722458941 :=
  Hex.ECPP.compact_sound 185669315993249305350455563760854460942962880865007722458941 0 146402193966217939544705568348009584207986651294254384106683 79529824090052466240231357415541469361119790320155015629580 96002452516529296356591734645733480885300004771 prime_96002452516529296356591734645733480885300004771 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_73339379817333475613429947685554493647514218536492847610149807 : Nat.Prime 73339379817333475613429947685554493647514218536492847610149807 :=
  Hex.ECPP.compact_sound 73339379817333475613429947685554493647514218536492847610149807 15413834337673724001905486314181444558778733224495246868390194 16555391870516129401797534892688734650509466563136179706087267 56781092188254104791701819205474003380607001038392744371619704 185669315993249305350455563760854460942962880865007722458941 prime_185669315993249305350455563760854460942962880865007722458941 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_1021496905283508345001208683760783258509047208100479291880482927 : Nat.Prime 1021496905283508345001208683760783258509047208100479291880482927 :=
  Hex.ECPP.compact_sound 1021496905283508345001208683760783258509047208100479291880482927 1021496905283508345001208683760783258509047208100479291828815052 304241594904679742698456217639212281408209861533690771013536503 895040315439736920597546059164516455224170000911922610605437427 129797886388894749542206446706433798879707833471911696633 prime_129797886388894749542206446706433798879707833471911696633 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_1079205475372520993683634701931163629996556049694570811864377897430001 : Nat.Prime 1079205475372520993683634701931163629996556049694570811864377897430001 :=
  Hex.ECPP.compact_sound 1079205475372520993683634701931163629996556049694570811864377897430001 0 267604767591957791089601562838172382872522077777122815496261509017784 192137177628406800372929045818671809495113025437664956332515478277648 73339379817333475613429947685554493647514218536492847610149807 prime_73339379817333475613429947685554493647514218536492847610149807 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_1782737289558083296536070217003334667207545287224584829411461224842783 : Nat.Prime 1782737289558083296536070217003334667207545287224584829411461224842783 :=
  Hex.ECPP.compact_sound 1782737289558083296536070217003334667207545287224584829411461224842783 0 790004879867478940862115179523911558590290715130879672924096114047040 1102135224435730539258042498307686739022691107183529579705665293177527 9554950705135975317989110503713576219524353533805856084849 prime_9554950705135975317989110503713576219524353533805856084849 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_219240880644588578423600151245672704487154896124804697299196263364616833 : Nat.Prime 219240880644588578423600151245672704487154896124804697299196263364616833 :=
  Hex.ECPP.compact_sound 219240880644588578423600151245672704487154896124804697299196263364616833 0 45405438086523107743368723657517646188562370629486188417791089558243074 202421691101061034780071246079449667683505735847096686734021846731165049 1021496905283508345001208683760783258509047208100479291880482927 prime_1021496905283508345001208683760783258509047208100479291880482927 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_18488816541014034216226800310051059707025328240694523366106128485777382884347 : Nat.Prime 18488816541014034216226800310051059707025328240694523366106128485777382884347 :=
  Hex.ECPP.compact_sound 18488816541014034216226800310051059707025328240694523366106128485777382884347 18488816541014034216226800310051059707025328240694523366106128485777232356347 10637193011427952064372993142939016325635766726847739577523239483931570252476 7609999007712408076912653132154312641873929763870126977832151147467189341425 1079205475372520993683634701931163629996556049694570811864377897430001 prime_1079205475372520993683634701931163629996556049694570811864377897430001 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_54230894346014787506155969386753415136068676829812105863298164904048316374751499 : Nat.Prime 54230894346014787506155969386753415136068676829812105863298164904048316374751499 :=
  Hex.ECPP.compact_sound 54230894346014787506155969386753415136068676829812105863298164904048316374751499 0 35776511511902281706784175724959321564909856023737544742494399580417597929675153 46976555939308242960312602525469296390223465394963710589121424938041652200473871 1782737289558083296536070217003334667207545287224584829411461224842783 prime_1782737289558083296536070217003334667207545287224584829411461224842783 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_604103591661092553980994473330608324867364130883385631329535186229808735035507027 : Nat.Prime 604103591661092553980994473330608324867364130883385631329535186229808735035507027 :=
  Hex.ECPP.compact_sound 604103591661092553980994473330608324867364130883385631329535186229808735035507027 604103591661092553980994473330608324867364130883385631329535186229808734884979027 180491479013099839272651868759210116419636915432734649322912583263096271574507667 121981000855115573774838965930754884492744998367433003042511584333088451391843108 18488816541014034216226800310051059707025328240694523366106128485777382884347 prime_18488816541014034216226800310051059707025328240694523366106128485777382884347 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_61623589720405777471208674810762634786590829472855792784887245182117859467544825503 : Nat.Prime 61623589720405777471208674810762634786590829472855792784887245182117859467544825503 :=
  Hex.ECPP.compact_sound 61623589720405777471208674810762634786590829472855792784887245182117859467544825503 0 54936835029948899689338231018275882767273144185896499233329692201747611887907732914 4711337062995023149470726357488633330092940303642698850739494429145640524886024894 219240880644588578423600151245672704487154896124804697299196263364616833 prime_219240880644588578423600151245672704487154896124804697299196263364616833 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_164843102502085454735483205118790048054130487480872061197326580170481917711751415745071 : Nat.Prime 164843102502085454735483205118790048054130487480872061197326580170481917711751415745071 :=
  Hex.ECPP.compact_sound 164843102502085454735483205118790048054130487480872061197326580170481917711751415745071 164843102502085454735483205118790048054130487480872061197326580105480205729694320577071 144402411975284173065702444026913364725025668366365673311236267952673897039773928207533 136677920048626496504349352758077020072786486852587693367529050998816641679292947437223 61623589720405777471208674810762634786590829472855792784887245182117859467544825503 prime_61623589720405777471208674810762634786590829472855792784887245182117859467544825503 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_346472741132569734669827722278250453777829047593061401456297873263062913118447777802627 : Nat.Prime 346472741132569734669827722278250453777829047593061401456297873263062913118447777802627 :=
  Hex.ECPP.compact_sound 346472741132569734669827722278250453777829047593061401456297873263062913118447777802627 0 44165665533929569282028661031871019054293524547831049396190999925163892633223738761058 159558397853384416430516853914185361144417878845238699169617673797469113544215786533558 604103591661092553980994473330608324867364130883385631329535186229808735035507027 prime_604103591661092553980994473330608324867364130883385631329535186229808735035507027 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_940505571158596006257530063034978910788595220007870645492148835077555475806265484532464928241 : Nat.Prime 940505571158596006257530063034978910788595220007870645492148835077555475806265484532464928241 :=
  Hex.ECPP.compact_sound 940505571158596006257530063034978910788595220007870645492148835077555475806265484532464928241 940505571158596006257530063034978910788595220007870645492148835077555475806265484532314400241 625261935916429897693959729837486001103375171815856429362856908437395277706218470642996998647 284864961953432461093221019300252786637385507342456839758137387814914506254152706836385770319 54230894346014787506155969386753415136068676829812105863298164904048316374751499 prime_54230894346014787506155969386753415136068676829812105863298164904048316374751499 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_23738212944065155979554231044336437173357406474724512328812018054616086154741831541558876787543 : Nat.Prime 23738212944065155979554231044336437173357406474724512328812018054616086154741831541558876787543 :=
  Hex.ECPP.compact_sound 23738212944065155979554231044336437173357406474724512328812018054616086154741831541558876787543 23738212944065155979554231044336437173357406474724512328812018054616086089740119559501781619543 5701484777981800566065311651893135898974490310173675356542697906978532846871783036167607828657 18965065663419983428297249817787609779643572312905173471326678480626625546850384282788643975801 346472741132569734669827722278250453777829047593061401456297873263062913118447777802627 prime_346472741132569734669827722278250453777829047593061401456297873263062913118447777802627 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_383994082122703425733975884868646316257233113885169849171796578577450111413352825433582592547132467 : Nat.Prime 383994082122703425733975884868646316257233113885169849171796578577450111413352825433582592547132467 :=
  Hex.ECPP.compact_sound 383994082122703425733975884868646316257233113885169849171796578577450111413352825433582592547132467 383994082122703425733975884868646316257233113885169849171796578577450111413352825433580239687291955 372577282999713389628667601888048182761983159837352645551123709057179122969186817434984275896387879 258006734956459637916499350695610457294377261930311038013403779529043553533125869809085786746903099 164843102502085454735483205118790048054130487480872061197326580170481917711751415745071 prime_164843102502085454735483205118790048054130487480872061197326580170481917711751415745071 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_23372315002069101897169255653080991695476173387569299089289294050601207441103767077184803206339297825659 : Nat.Prime 23372315002069101897169255653080991695476173387569299089289294050601207441103767077184803206339297825659 :=
  Hex.ECPP.compact_sound 23372315002069101897169255653080991695476173387569299089289294050601207441103767077184803206339297825659 2145744717771984240484753469487605218346620764873746040255276722734872681436279750256352125221790686891 7983704239387494513433556765299293401689546729461604513344904887154856014183466699783266247042081381842 11486000625116533686970503400115702578854594022295119832407755150092799289331040355030337206529911729806 23738212944065155979554231044336437173357406474724512328812018054616086154741831541558876787543 prime_23738212944065155979554231044336437173357406474724512328812018054616086154741831541558876787543 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_16838314669660367695150356136666216724657983153345395891535110656015515176631236335824979389308125725947146857 : Nat.Prime 16838314669660367695150356136666216724657983153345395891535110656015515176631236335824979389308125725947146857 :=
  Hex.ECPP.compact_sound 16838314669660367695150356136666216724657983153345395891535110656015515176631236335824979389308125725947146857 0 5607702534158180892021749948895122642692431754913162739791850618386265345346316162477621274312796638430666429 868329048278196432687996674439836565037695585793278846145463979742511620122094657884943185290667016576320216 383994082122703425733975884868646316257233113885169849171796578577450111413352825433582592547132467 prime_383994082122703425733975884868646316257233113885169849171796578577450111413352825433582592547132467 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_2458003357006361868226575848721287190259618151407210298295297400879733552759888040104330036718879923849601514993 : Nat.Prime 2458003357006361868226575848721287190259618151407210298295297400879733552759888040104330036718879923849601514993 :=
  Hex.ECPP.compact_sound 2458003357006361868226575848721287190259618151407210298295297400879733552759888040104330036718879923849601514993 1028408621358673307063477610513850085556904184892417991142465413999094637479360239796103197589328650333951261708 1534669002406240752127991184164101960574218377131582612439090158927750168051630815159979155077781777190296500821 2229965304552444144314770949237251458344400480246017736868983274200576666870855594010936938499705610778601753108 23372315002069101897169255653080991695476173387569299089289294050601207441103767077184803206339297825659 prime_23372315002069101897169255653080991695476173387569299089289294050601207441103767077184803206339297825659 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721 : Nat.Prime 39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721 :=
  Hex.ECPP.compact_sound 39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721 10223103766378679597638025891084059394294559947988270788900850068858823873529523123256711134414121430826679663760605 19221698516894300417133278542424626144665476397402579449845811832090176914895146387465839127035909174347703725582990 37321894663245898293616606578234026097265468714913856770824405388986428067999714063068152664321758172692093294058023 2458003357006361868226575848721287190259618151407210298295297400879733552759888040104330036718879923849601514993 prime_2458003357006361868226575848721287190259618151407210298295297400879733552759888040104330036718879923849601514993 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_2580679440575216279577679452737399627503351299130361589181434841156620938882917201936543512393977830652580661770079777 : Nat.Prime 2580679440575216279577679452737399627503351299130361589181434841156620938882917201936543512393977830652580661770079777 :=
  Hex.ECPP.compact_sound 2580679440575216279577679452737399627503351299130361589181434841156620938882917201936543512393977830652580661770079777 0 221200349199393142108455241150573032102068340520053798854343865869946598219171601161507267402292947897560167122218854 1797599038898272840835691182644547622332067225769031847429123603090047060020408088619047986397154190387605647834600938 16838314669660367695150356136666216724657983153345395891535110656015515176631236335824979389308125725947146857 prime_16838314669660367695150356136666216724657983153345395891535110656015515176631236335824979389308125725947146857 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_19097027860256600468874827950256757243524799613564675759942609790219366931135366827039050075602826983144667181573627475031 : Nat.Prime 19097027860256600468874827950256757243524799613564675759942609790219366931135366827039050075602826983144667181573627475031 :=
  Hex.ECPP.compact_sound 19097027860256600468874827950256757243524799613564675759942609790219366931135366827039050075602826983144667181573627475031 19097027860256600468874827950256757243524799613564675759942609790219366931135366827039050075602826983144667181573575807156 17338712329471313415401610147349412690736593845433644739817515537385546948037680724142305163165998533661752700164173139824 1412346816931747319784462923855507568589504024678018942753976625172980680119634425333065988641504133885276185687506007716 2580679440575216279577679452737399627503351299130361589181434841156620938882917201936543512393977830652580661770079777 prime_2580679440575216279577679452737399627503351299130361589181434841156620938882917201936543512393977830652580661770079777 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_10898368247402677781979362313964327250763706742667543421387088326502160881796733144820337625460449125131847317654232713762007193 : Nat.Prime 10898368247402677781979362313964327250763706742667543421387088326502160881796733144820337625460449125131847317654232713762007193 :=
  Hex.ECPP.compact_sound 10898368247402677781979362313964327250763706742667543421387088326502160881796733144820337625460449125131847317654232713762007193 0 8026126244532841688462216486798000221505746991801515834264048133169111536836404725336637024443111212437646789590123203144744176 9713941096141164803552018429288495198895077126863723981592141991844826680810957458555386015467863602336068347526920659971183598 19097027860256600468874827950256757243524799613564675759942609790219366931135366827039050075602826983144667181573627475031 prime_19097027860256600468874827950256757243524799613564675759942609790219366931135366827039050075602826983144667181573627475031 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_1544874901097621889462064414918748267664674367265528537158435201515584298822440539700612309018723632109963792721990842505550023997375637 : Nat.Prime 1544874901097621889462064414918748267664674367265528537158435201515584298822440539700612309018723632109963792721990842505550023997375637 :=
  Hex.ECPP.compact_sound 1544874901097621889462064414918748267664674367265528537158435201515584298822440539700612309018723632109963792721990842505550023997375637 0 451429289245293158225218909560732191701939959085377233715881934774338034555998367835955712942406362856869067268809867708011079871154963 1469439663680719834089399258380928218575064625653470994389999921614359093259321618119723121915525318941141902662402353892787389566854461 10898368247402677781979362313964327250763706742667543421387088326502160881796733144820337625460449125131847317654232713762007193 prime_10898368247402677781979362313964327250763706742667543421387088326502160881796733144820337625460449125131847317654232713762007193 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_259999356104927568752686516901995495951429366662053921746690327544669774880014908596619419723992198909284100192467209403098167242450236596917 : Nat.Prime 259999356104927568752686516901995495951429366662053921746690327544669774880014908596619419723992198909284100192467209403098167242450236596917 :=
  Hex.ECPP.compact_sound 259999356104927568752686516901995495951429366662053921746690327544669774880014908596619419723992198909284100192467209403098167242450236596917 229490356781600814592339186748484263698053843858613465876927188095517094109434510475369861154270918945021157336468563965600096714069678269934 119702520972721735059344036812466209082634969789451730030342075149758489807751681769912153731986887748344090799439393570432223778495832719628 47354829372129121421050225571532173633678874295187581073706641615903562806448296521896426647124818881235195121172263240358430031291112537896 1544874901097621889462064414918748267664674367265528537158435201515584298822440539700612309018723632109963792721990842505550023997375637 prime_1544874901097621889462064414918748267664674367265528537158435201515584298822440539700612309018723632109963792721990842505550023997375637 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_422546533552674500968197331598335746096831832399936778706051426590029058789937587367818813076622255253340405356978411449331777306722455775511042741 : Nat.Prime 422546533552674500968197331598335746096831832399936778706051426590029058789937587367818813076622255253340405356978411449331777306722455775511042741 :=
  Hex.ECPP.compact_sound 422546533552674500968197331598335746096831832399936778706051426590029058789937587367818813076622255253340405356978411449331777306722455775511042741 90506038062952045138179530994731924974553167627868038596901524398267559781591541022732989518265068426716528428398655260581545124458867950854932688 150392097101045435164874598711033747284139972505480014907874416411610706989939466909611499912213107929955933553563500122045648235273415084052260228 208299930206354679720134779931146998194007659568305550876803033813454767682508463063528085134583490647434502290591105728282700200661816193375436166 259999356104927568752686516901995495951429366662053921746690327544669774880014908596619419723992198909284100192467209403098167242450236596917 prime_259999356104927568752686516901995495951429366662053921746690327544669774880014908596619419723992198909284100192467209403098167242450236596917 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_143048969386181659774995675678084312823997839646440451453284128101810985607279186921231978410794195092602631712572131668193812597945626700523593240991845263 : Nat.Prime 143048969386181659774995675678084312823997839646440451453284128101810985607279186921231978410794195092602631712572131668193812597945626700523593240991845263 :=
  Hex.ECPP.compact_sound 143048969386181659774995675678084312823997839646440451453284128101810985607279186921231978410794195092602631712572131668193812597945626700523593240991845263 143048969386181659774995675678084312823997839646440451453284128101810985607279186921231978410794195092602631712572131668193812597945561698811611183896677263 36205378252997181953192734552209141117040251628584744488472648269546960724550019903889550937342563437209416695156196024829670749947184203560597153061937072 86144197163413564326621484169474098198588156761630247977334282250704735412874397095637224352169625302611901396769013491717316760969794282481319374009281482 422546533552674500968197331598335746096831832399936778706051426590029058789937587367818813076622255253340405356978411449331777306722455775511042741 prime_422546533552674500968197331598335746096831832399936778706051426590029058789937587367818813076622255253340405356978411449331777306722455775511042741 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_43553311196235759252951885098147398192986541001362042572549804521266359352157641705290345427046704930436747965018056336228461793890194152992219106367303625677086589 : Nat.Prime 43553311196235759252951885098147398192986541001362042572549804521266359352157641705290345427046704930436747965018056336228461793890194152992219106367303625677086589 :=
  Hex.ECPP.compact_sound 43553311196235759252951885098147398192986541001362042572549804521266359352157641705290345427046704930436747965018056336228461793890194152992219106367303625677086589 32716658169072077257652091792074080267030257619524557208442839427838937959725583055810540955019616755882201623106445764790003450872687358575062704456343396376081017 16068030208856808195613026539335917986413766600593432295061931954700180476770051496197862180956220105759796198332534346055103454615985328420961932463440406329638061 17910922767503146806409946172225902317916008544224892752510934630313959263804885544726092379221826679994726525096281905921912044165880776943171194248495437819465144 143048969386181659774995675678084312823997839646440451453284128101810985607279186921231978410794195092602631712572131668193812597945626700523593240991845263 prime_143048969386181659774995675678084312823997839646440451453284128101810985607279186921231978410794195092602631712572131668193812597945626700523593240991845263 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_178568575904566612937102728902404332591244818105584374547454198537192073343846330991487715225165725680263551477559030111408757265771801736977694727395180478686161632271 : Nat.Prime 178568575904566612937102728902404332591244818105584374547454198537192073343846330991487715225165725680263551477559030111408757265771801736977694727395180478686161632271 :=
  Hex.ECPP.compact_sound 178568575904566612937102728902404332591244818105584374547454198537192073343846330991487715225165725680263551477559030111408757265771801736977694727395180478686161632271 178568575904566612937102728902404332591244818105584374547454198537192073343846330991487715225165725680263551477559030111408757265771801736977694727392832200730602208271 52035667768567386916407853571281690456068633598951731299324649727374017401212603457307304651398100254175137935613876112351423887311695677500555849904508972613442076985 52136057132878558220095437186494835168271096324967333417574110682949700385722515298638187497183918690451623161130561759990677368195985276744557284337342574485966115719 43553311196235759252951885098147398192986541001362042572549804521266359352157641705290345427046704930436747965018056336228461793890194152992219106367303625677086589 prime_43553311196235759252951885098147398192986541001362042572549804521266359352157641705290345427046704930436747965018056336228461793890194152992219106367303625677086589 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_439322981732058200345281114576682454448944881254627746311625097042729724060051248129144736407977872782049370065998851815027547837215169235518642611415810150615479633262012247 : Nat.Prime 439322981732058200345281114576682454448944881254627746311625097042729724060051248129144736407977872782049370065998851815027547837215169235518642611415810150615479633262012247 :=
  Hex.ECPP.compact_sound 439322981732058200345281114576682454448944881254627746311625097042729724060051248129144736407977872782049370065998851815027547837215169235518642611415810150615479633262012247 439322981732058200345281114576682454448944881254627746311625097042729724060051248129144736407977872782049370065998851815027547837215169235518642611415810150615479633210344372 49006199437830121764817170750549879006480850332860807348237774923298280915484767309721631687663239468834590655014796139088027351205552061408752624010569001014106407973336128 417896739746826962062718459173374359712418960771551087300859267718012859028939747067980023186761460123103771522377847582738167013875903305297465994568437296054443865057365548 178568575904566612937102728902404332591244818105584374547454198537192073343846330991487715225165725680263551477559030111408757265771801736977694727395180478686161632271 prime_178568575904566612937102728902404332591244818105584374547454198537192073343846330991487715225165725680263551477559030111408757265771801736977694727395180478686161632271 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_130542188083790701883398211509773731244777277795525107050021527835664881126099868074086582914374346241089539434234000812326340197124977878272122414924831040173743320510751502341627 : Nat.Prime 130542188083790701883398211509773731244777277795525107050021527835664881126099868074086582914374346241089539434234000812326340197124977878272122414924831040173743320510751502341627 :=
  Hex.ECPP.compact_sound 130542188083790701883398211509773731244777277795525107050021527835664881126099868074086582914374346241089539434234000812326340197124977878272122414924831040173743320510751502341627 130542188083790701883398211509773731244777277795525107050021527835664881126099868074086582914374346241089539434234000812326340197124977878272122414924831040173743320510751450673752 42660151501159504423900427542502880056929137400263253062354471147171312046747740882341892043401906592573447434520702450457747982727647539846375424861447553880573251960678824720557 117381229521231510501611409960957037602722579699318457562579357391021094283878284058846175083638834366141689804548473946806084925460156291480357718786327101035305937102455478555403 439322981732058200345281114576682454448944881254627746311625097042729724060051248129144736407977872782049370065998851815027547837215169235518642611415810150615479633262012247 prime_439322981732058200345281114576682454448944881254627746311625097042729724060051248129144736407977872782049370065998851815027547837215169235518642611415810150615479633262012247 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_3911792644995170475062885086124732306746463086638351734583934179724246418653124620310361130637187908622851856032218251716576211628698265276807840537511557712815264047789101536461103781318723269 : Nat.Prime 3911792644995170475062885086124732306746463086638351734583934179724246418653124620310361130637187908622851856032218251716576211628698265276807840537511557712815264047789101536461103781318723269 :=
  Hex.ECPP.compact_sound 3911792644995170475062885086124732306746463086638351734583934179724246418653124620310361130637187908622851856032218251716576211628698265276807840537511557712815264047789101536461103781318723269 0 3059891472699690619236163915878749978554131799701732404089978107089887807596505106633579588319450726910530739281148944286529699811788256698226519579351705807761075257684127796037595848092628958 3355557657035421468426577525143765565071018387534568176300997319139723260164120123661665189439088147692071931064098710591855813372524604171061858534263235927599324148352663032331465215718242396 130542188083790701883398211509773731244777277795525107050021527835664881126099868074086582914374346241089539434234000812326340197124977878272122414924831040173743320510751502341627 prime_130542188083790701883398211509773731244777277795525107050021527835664881126099868074086582914374346241089539434234000812326340197124977878272122414924831040173743320510751502341627 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_295425934720207865197242199928101698302229575653531203097039727049032971119951039200124656064646028798279952884432846243054173228525888950778752661712146111854361828640633795346711093628711241580873181 : Nat.Prime 295425934720207865197242199928101698302229575653531203097039727049032971119951039200124656064646028798279952884432846243054173228525888950778752661712146111854361828640633795346711093628711241580873181 :=
  Hex.ECPP.compact_sound 295425934720207865197242199928101698302229575653531203097039727049032971119951039200124656064646028798279952884432846243054173228525888950778752661712146111854361828640633795346711093628711241580873181 18205329295267867391165745805972896674825126176924067528843866366091222771619980819484475118966686000986336112497647708802907992812145437149733767285278024409860586044943766405210483518194655408941176 281994713840058077891548380287102441955887787080188886311671056745423202522890500602634650110151367987623119323494888157934361452200077846723740837114820753638086729017882740607853576034134683489708477 227458680186381968525981918958241627113508234152112366343218019709897215038271138412740864284006048349120295782748119488009429488232907520734424519667354599239833092002394267751840621682963273722544136 3911792644995170475062885086124732306746463086638351734583934179724246418653124620310361130637187908622851856032218251716576211628698265276807840537511557712815264047789101536461103781318723269 prime_3911792644995170475062885086124732306746463086638351734583934179724246418653124620310361130637187908622851856032218251716576211628698265276807840537511557712815264047789101536461103781318723269 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_129879876236653305023854771807590918234799001722015844004770157440928659291290795069786003293636721516767663821319849438210668218472538442614980703327940028398416749835255839341466036064697820143049041144001 : Nat.Prime 129879876236653305023854771807590918234799001722015844004770157440928659291290795069786003293636721516767663821319849438210668218472538442614980703327940028398416749835255839341466036064697820143049041144001 :=
  Hex.ECPP.compact_sound 129879876236653305023854771807590918234799001722015844004770157440928659291290795069786003293636721516767663821319849438210668218472538442614980703327940028398416749835255839341466036064697820143049041144001 13323147976038970467558210659810197606003479921789050112046994801593420860324125263805311337261423198301256151165772229979520487295496260051734698331514190185411418414850985745896048557680468284816033080358 115306527560056462449760384615282461096660631954423047796781951745752699444894363438195083914326611420319430305123817635569215516365599730593340596744249573256739172153070174566456470214703128421355025100171 87667110947562976443834223897168790133172157911066736279883997411518912242762722717553988450728673063953232418221290476698142187692952994576706285717741849697153284204403951112239852241671744211714989139056 295425934720207865197242199928101698302229575653531203097039727049032971119951039200124656064646028798279952884432846243054173228525888950778752661712146111854361828640633795346711093628711241580873181 prime_295425934720207865197242199928101698302229575653531203097039727049032971119951039200124656064646028798279952884432846243054173228525888950778752661712146111854361828640633795346711093628711241580873181 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_618907232490545796904557998316395969879902726752924243724335344154913243886039840364325052067094170929021132694836672582256142431163805422366160565002229205439995615699603395628098330374756254776817375660463272617661 : Nat.Prime 618907232490545796904557998316395969879902726752924243724335344154913243886039840364325052067094170929021132694836672582256142431163805422366160565002229205439995615699603395628098330374756254776817375660463272617661 :=
  Hex.ECPP.compact_sound 618907232490545796904557998316395969879902726752924243724335344154913243886039840364325052067094170929021132694836672582256142431163805422366160565002229205439995615699603395628098330374756254776817375660463272617661 31142166254148990908637561888212540702504315521923001534968323587409457766282653633492888590578748764954551192631634184093984909939065382128986934278206677354077988691842328764810544385365144923615910809983690909762 494260737410992911292864157972899291212263327385628399642477679577643849974325002292326463109413867195585287313041481470985353925229714904235607978750927637166946883619025472857857495340190493489735256157995467108197 83168340517837144288536747506275794518426784860574722532380968136432565918307748123192639541416531422038140801167493171880026986347717478178001706676603138410729748712627479812690608036454328479373115006609628448963 129879876236653305023854771807590918234799001722015844004770157440928659291290795069786003293636721516767663821319849438210668218472538442614980703327940028398416749835255839341466036064697820143049041144001 prime_129879876236653305023854771807590918234799001722015844004770157440928659291290795069786003293636721516767663821319849438210668218472538442614980703327940028398416749835255839341466036064697820143049041144001 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_5680238105996274445553894755103300088649493773659305999630373520585383234575352276776115594934928389603093403544186346802968837608609570432329997997083503226769123704070961017182734347074760555917960981409241315720966602839384061 : Nat.Prime 5680238105996274445553894755103300088649493773659305999630373520585383234575352276776115594934928389603093403544186346802968837608609570432329997997083503226769123704070961017182734347074760555917960981409241315720966602839384061 :=
  Hex.ECPP.compact_sound 5680238105996274445553894755103300088649493773659305999630373520585383234575352276776115594934928389603093403544186346802968837608609570432329997997083503226769123704070961017182734347074760555917960981409241315720966602839384061 0 5088682462970914926993527979073151480449282559678218915698215793703254946013109066199203671080027625977015825213988575812398251286057964875071213961168367862764839075354275651522999733049096569578416490920290341714311611531682742 2235949109162197007499843969541680919074482304595266866756940566632694137404406603961004052964668904823300264880438679856604743770474539800906228631391338838083614335263053459829642042264315970439106084912267695486014586323673406 618907232490545796904557998316395969879902726752924243724335344154913243886039840364325052067094170929021132694836672582256142431163805422366160565002229205439995615699603395628098330374756254776817375660463272617661 prime_618907232490545796904557998316395969879902726752924243724335344154913243886039840364325052067094170929021132694836672582256142431163805422366160565002229205439995615699603395628098330374756254776817375660463272617661 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_306732857723798820059910316775578204787072663777602523980040170111610694667069022945910242126486133038567043791386031674071975513905185656145267984034749703354634052548304087824417790023897688120703054398223360531586729395342808367 : Nat.Prime 306732857723798820059910316775578204787072663777602523980040170111610694667069022945910242126486133038567043791386031674071975513905185656145267984034749703354634052548304087824417790023897688120703054398223360531586729395342808367 :=
  Hex.ECPP.compact_sound 306732857723798820059910316775578204787072663777602523980040170111610694667069022945910242126486133038567043791386031674071975513905185656145267984034749703354634052548304087824417790023897688120703054398223360531586729395342808367 150950142765424566439996117087172668627209694002627014737591766072388574317691274796507733276830388873840058844990961148992184042878424865240466262317162897636736281562889632348856613091265460370070976383486765057848350863669432881 32109689898082198786564853955240195476458753317932753723735620838643786098188860370356189262404441373189023740767080124228139119163982269045413339809091107922787731751325232281406736387684617901071234410291649231339681410148178796 260387147070400575867033039734798789620950734054723103195040985154516434524373969997171128072837041264245654071450039412890186511526613614147032141797482088354762978303085966604055464668661683509255249740794784335950871075448281015 5680238105996274445553894755103300088649493773659305999630373520585383234575352276776115594934928389603093403544186346802968837608609570432329997997083503226769123704070961017182734347074760555917960981409241315720966602839384061 prime_5680238105996274445553894755103300088649493773659305999630373520585383234575352276776115594934928389603093403544186346802968837608609570432329997997083503226769123704070961017182734347074760555917960981409241315720966602839384061 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_1449135767886042792863901678511827508994756195422172249149353320599206132931078234593186103837939996108466028730031369969306235740582052499006915356912719693596037608186642420018350985646092813429054965477052625297932188642709257903405443 : Nat.Prime 1449135767886042792863901678511827508994756195422172249149353320599206132931078234593186103837939996108466028730031369969306235740582052499006915356912719693596037608186642420018350985646092813429054965477052625297932188642709257903405443 :=
  Hex.ECPP.compact_sound 1449135767886042792863901678511827508994756195422172249149353320599206132931078234593186103837939996108466028730031369969306235740582052499006915356912719693596037608186642420018350985646092813429054965477052625297932188642709257903405443 1449135767886042792863901678511827508994756195422172249149353320599206132931078234593186103837939996108466028730031369969306235740582052499006915356912719693596037608186642420018350985646092813429054965477052625297932186294431302343981443 654740578610941757618819420961116978337046159232207976573040712718352181979279341686667030153005982235607185065143135144552521724295909863996852547054924852287291632894097092512758656577079289072341418221711091641099886079681469535927534 1054455715953498533191110256358410569845554693299313027041071964256191524433031405736627645693105725814405020259893192431244422132316064472963349012495912960848635311366626318402126207311097840700420965453499893784813110778777711224598106 306732857723798820059910316775578204787072663777602523980040170111610694667069022945910242126486133038567043791386031674071975513905185656145267984034749703354634052548304087824417790023897688120703054398223360531586729395342808367 prime_306732857723798820059910316775578204787072663777602523980040170111610694667069022945910242126486133038567043791386031674071975513905185656145267984034749703354634052548304087824417790023897688120703054398223360531586729395342808367 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_28660525281066100031782710235553505151447276664981323582695354872675973860325648700957712574990596067004615315892317746180301482803474055180945775353783385989389709501431857576678027120581502046934728803409618302489080432568877032652609818294572319 : Nat.Prime 28660525281066100031782710235553505151447276664981323582695354872675973860325648700957712574990596067004615315892317746180301482803474055180945775353783385989389709501431857576678027120581502046934728803409618302489080432568877032652609818294572319 :=
  Hex.ECPP.compact_sound 28660525281066100031782710235553505151447276664981323582695354872675973860325648700957712574990596067004615315892317746180301482803474055180945775353783385989389709501431857576678027120581502046934728803409618302489080432568877032652609818294572319 6561918829268953480687429020913687712070745421333347738576982252225181506534822960513769884958276684674482123038174283854701386801743006197554425803483290044977337956442467428131797773464962015904499488079289446116982581262005806977032242252811781 5340052672100189785202037504700775386041048822994663002474870696919345329480791750121274661494225617001773406630360172023697228294256238080151368945443788785343919451782606971909741862702083909665589025067471187177241306696776925183435878520066528 6735112826284112072319591486727195568807921414109199187537450549180219792700782552923388456001200817108997901592365616218203383117143340585659308738804201638224189328729367306256563261843267169190559999614450072400383923269509036595599455922112361 1449135767886042792863901678511827508994756195422172249149353320599206132931078234593186103837939996108466028730031369969306235740582052499006915356912719693596037608186642420018350985646092813429054965477052625297932188642709257903405443 prime_1449135767886042792863901678511827508994756195422172249149353320599206132931078234593186103837939996108466028730031369969306235740582052499006915356912719693596037608186642420018350985646092813429054965477052625297932188642709257903405443 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_618068351935778392597188719761714234740351814543434333873288877690823554370561115097001139494511745331728571251361789100901876823608162451152382302105876959885331066078944338884656792747420059159252344589388980745194687419439846115925690412155395878715964411 : Nat.Prime 618068351935778392597188719761714234740351814543434333873288877690823554370561115097001139494511745331728571251361789100901876823608162451152382302105876959885331066078944338884656792747420059159252344589388980745194687419439846115925690412155395878715964411 :=
  Hex.ECPP.compact_sound 618068351935778392597188719761714234740351814543434333873288877690823554370561115097001139494511745331728571251361789100901876823608162451152382302105876959885331066078944338884656792747420059159252344589388980745194687419439846115925690412155395878715964411 0 182384144701175067339054187060737203627690116085981905260735313106416733480316796009889391465043480722852491024945711428880838582673661959840342414665325769364075940610727859755645777517012718479112827641642773597826576960286649591020313368058294680403655807 364491487052119060870479972957293227441509571244420057760641267645708713159542033674592381811840535173190640762772989811802261261207032778850424201030144683900361147038425521924092757614791260037859785016884399390484899315447916456542667908915154231069586582 28660525281066100031782710235553505151447276664981323582695354872675973860325648700957712574990596067004615315892317746180301482803474055180945775353783385989389709501431857576678027120581502046934728803409618302489080432568877032652609818294572319 prime_28660525281066100031782710235553505151447276664981323582695354872675973860325648700957712574990596067004615315892317746180301482803474055180945775353783385989389709501431857576678027120581502046934728803409618302489080432568877032652609818294572319 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_324485884766283656113524077874899973238684702635303025283476660787682366044544585425925598234618666299157499906964939277973485332379959037948879726498781861788843315507167185013793697483962802285164014031215658325769408366191122340040876672448687618848740913061 : Nat.Prime 324485884766283656113524077874899973238684702635303025283476660787682366044544585425925598234618666299157499906964939277973485332379959037948879726498781861788843315507167185013793697483962802285164014031215658325769408366191122340040876672448687618848740913061 :=
  Hex.ECPP.compact_sound 324485884766283656113524077874899973238684702635303025283476660787682366044544585425925598234618666299157499906964939277973485332379959037948879726498781861788843315507167185013793697483962802285164014031215658325769408366191122340040876672448687618848740913061 0 140444010878660250145866042968499086261303390276010932981470374187538490650447162827944086947785436629271261987635979144184434070098379560453674940921151448315136094304005154046217312096600214664606166448063725989624771218635400676133060357187415699980731783250 38690712968302290753605630704155142849250009286613567023099502156498024992802657501770534588719438444896078162146435559783361663064810411321831785314562231504668941396071807474998766089830596758422185911725241498611380365168618130498435164106561855384275808781 618068351935778392597188719761714234740351814543434333873288877690823554370561115097001139494511745331728571251361789100901876823608162451152382302105876959885331066078944338884656792747420059159252344589388980745194687419439846115925690412155395878715964411 prime_618068351935778392597188719761714234740351814543434333873288877690823554370561115097001139494511745331728571251361789100901876823608162451152382302105876959885331066078944338884656792747420059159252344589388980745194687419439846115925690412155395878715964411 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_502118225371467829688171689410680320511917644879848404576091919158757515607176449038230893791987625393061052292527533324430522768924943125151981615822514920968364066665975091751318320981855546583309606584187359147846595231614373342104032712220500467613103936277789383891 : Nat.Prime 502118225371467829688171689410680320511917644879848404576091919158757515607176449038230893791987625393061052292527533324430522768924943125151981615822514920968364066665975091751318320981855546583309606584187359147846595231614373342104032712220500467613103936277789383891 :=
  Hex.ECPP.compact_sound 502118225371467829688171689410680320511917644879848404576091919158757515607176449038230893791987625393061052292527533324430522768924943125151981615822514920968364066665975091751318320981855546583309606584187359147846595231614373342104032712220500467613103936277789383891 235132763110385968608286761882454573123583783425161456926448729165272092542248261709059523246934988218700244724579124976952227648190180862467644709105731594220573689880792186175590928975680372737740243818556539128580508724304442788068655701337626238182905566600608968523 10144940747143669532876734585914822667067229741620085542146699797360481619611650072859183937251224602697417178648330892537898640010576421006381942423872212117695335608010146780842160210915009375948101735167060295054463430932502734438207847528823593052959083339578179131 74394915712040927558174196467054307764465638929045951197565627540534714728978799987361136467238741658688410928218934083571060824911536146240527444442027612560762799330387427678551429168765275424224204501501937587824411150637623984999640171851826978880068467251215282028 324485884766283656113524077874899973238684702635303025283476660787682366044544585425925598234618666299157499906964939277973485332379959037948879726498781861788843315507167185013793697483962802285164014031215658325769408366191122340040876672448687618848740913061 prime_324485884766283656113524077874899973238684702635303025283476660787682366044544585425925598234618666299157499906964939277973485332379959037948879726498781861788843315507167185013793697483962802285164014031215658325769408366191122340040876672448687618848740913061 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_18739277038825823128863025759546687793783083153768551666991681990309500679362357626267262998347958714834919777547467677932547065232824915206533458047445913721787844617626160365555267462593237999235573413074988391334690952823620362488915251975909859182543104712900847683845212717068550001 : Nat.Prime 18739277038825823128863025759546687793783083153768551666991681990309500679362357626267262998347958714834919777547467677932547065232824915206533458047445913721787844617626160365555267462593237999235573413074988391334690952823620362488915251975909859182543104712900847683845212717068550001 :=
  Hex.ECPP.compact_sound 18739277038825823128863025759546687793783083153768551666991681990309500679362357626267262998347958714834919777547467677932547065232824915206533458047445913721787844617626160365555267462593237999235573413074988391334690952823620362488915251975909859182543104712900847683845212717068550001 5403137526670014211176595387786926720894552683745975321134995021137944665856490533965071773269210747309947422016275802700132142189283999464039404513228643498704807652003555941763977568957047612425154898207695896724528762467268387055323833305557129602716492163822161546559328104255638598 7281222426603081376860654134866323877465124471080193140168455798605607742925689236233603507593616695551496069469517992359021811532881464610868737249392594590570107803894299885799937987570610142493109573638746569898810308929446603626775490817686621125826349549863294563969130211144168523 15309542316519947911538843844698823825772153659348130121640566610517917543372033491146902121321047534099974776420067553482873713367589528221796059496358792126892466443407509555012175961972065837404253094541283363934787902940772036138629640764130465984399666687945052946489697819580302281 502118225371467829688171689410680320511917644879848404576091919158757515607176449038230893791987625393061052292527533324430522768924943125151981615822514920968364066665975091751318320981855546583309606584187359147846595231614373342104032712220500467613103936277789383891 prime_502118225371467829688171689410680320511917644879848404576091919158757515607176449038230893791987625393061052292527533324430522768924943125151981615822514920968364066665975091751318320981855546583309606584187359147846595231614373342104032712220500467613103936277789383891 (by decide +kernel)

end Cyclo117545

namespace Cyclo117545

open Finset Polynomial

/-- A divisor table evaluates the cyclotomic factors of `X^k-1` at a fixed integer. -/
private theorem eval_from_table (n : ℤ) (k : ℕ) (hk : 0 < k) (v : ℕ → ℤ)
    (hpos : ∀ d ∈ k.divisors, 0 < v d)
    (hprod : ∀ d ∈ k.divisors, (∏ i ∈ d.divisors, v i) = n ^ d - 1) :
    (cyclotomic k ℤ).eval n = v k := by
  have hall : ∀ d ∈ k.divisors, (cyclotomic d ℤ).eval n = v d := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro hd
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hk
      have hdself := Nat.mem_divisors_self d hdpos.ne'
      have sub {j : ℕ} (hj : j ∈ d.divisors) : j ∈ k.divisors :=
        Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hj).trans (Nat.dvd_of_mem_divisors hd), hk.ne'⟩
      have smaller : (∏ i ∈ d.divisors.erase d, (cyclotomic i ℤ).eval n) =
          ∏ i ∈ d.divisors.erase d, v i := by
        apply Finset.prod_congr rfl
        intro i hi
        obtain ⟨hne,him⟩ := Finset.mem_erase.mp hi
        exact ih i (lt_of_le_of_ne (Nat.le_of_dvd hdpos (Nat.dvd_of_mem_divisors him)) hne) (sub him)
      have positive : 0 < ∏ i ∈ d.divisors.erase d, v i :=
        Finset.prod_pos fun i hi => hpos i (sub (Finset.mem_of_mem_erase hi))
      have he := congrArg (fun f : ℤ[X] => f.eval n) (prod_cyclotomic_eq_X_pow_sub_one hdpos ℤ)
      simp only [eval_prod, eval_sub, eval_X, eval_pow, eval_one] at he
      have both := he.trans (hprod d hd).symm
      rw [← Finset.prod_erase_mul _ _ hdself, ← Finset.prod_erase_mul _ v hdself, smaller] at both
      exact mul_left_cancel₀ positive.ne' both
  exact hall k (Nat.mem_divisors_self k hk.ne')

private def lookupValue (values : List (ℕ × ℤ)) (d : ℕ) : ℤ :=
  ((values.lookup d).getD 0)

private theorem prime_from_table (n k p : ℕ) (values : List (ℕ × ℤ))
    (hk : 0 < k) (hbound : k ≤ 400)
    (hpos : ∀ d ∈ k.divisors, 0 < lookupValue values d)
    (hprod : ∀ d ∈ k.divisors, (∏ i ∈ d.divisors, lookupValue values i) = (n : ℤ)^d - 1)
    (hv : (lookupValue values k).natAbs = p) (hp : Nat.Prime p) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (n : ℤ)).natAbs.Prime := by
  refine ⟨k, hk, hbound, ?_⟩
  rw [eval_from_table _ _ hk _ hpos hprod, hv]
  exact hp

private theorem row_1 (hp : Nat.Prime 2) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (1 : ℤ)).natAbs.Prime := by
  refine ⟨2, by decide, by decide, ?_⟩
  simpa using hp

private theorem row_2 (hp : Nat.Prime 3) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (2 : ℤ)).natAbs.Prime := by
  exact prime_from_table 2 2 3
    [(1, 1), (2, 3)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_3 (hp : Nat.Prime 2) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (3 : ℤ)).natAbs.Prime := by
  exact prime_from_table 3 1 2
    [(1, 2)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_4 (hp : Nat.Prime 3) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (4 : ℤ)).natAbs.Prime := by
  exact prime_from_table 4 1 3
    [(1, 3)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_5 (hp : Nat.Prime 31) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (5 : ℤ)).natAbs.Prime := by
  exact prime_from_table 5 3 31
    [(1, 4), (3, 31)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_6 (hp : Nat.Prime 5) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (6 : ℤ)).natAbs.Prime := by
  exact prime_from_table 6 1 5
    [(1, 5)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_7 (hp : Nat.Prime 2801) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (7 : ℤ)).natAbs.Prime := by
  exact prime_from_table 7 5 2801
    [(1, 6), (5, 2801)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_8 (hp : Nat.Prime 7) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (8 : ℤ)).natAbs.Prime := by
  exact prime_from_table 8 1 7
    [(1, 7)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_9 (hp : Nat.Prime 73) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (9 : ℤ)).natAbs.Prime := by
  exact prime_from_table 9 6 73
    [(1, 8), (2, 10), (3, 91), (6, 73)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_10 (hp : Nat.Prime 11) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (10 : ℤ)).natAbs.Prime := by
  exact prime_from_table 10 2 11
    [(1, 9), (2, 11)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_11 (hp : Nat.Prime 1772893) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (11 : ℤ)).natAbs.Prime := by
  exact prime_from_table 11 9 1772893
    [(1, 10), (3, 133), (9, 1772893)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_12 (hp : Nat.Prime 11) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (12 : ℤ)).natAbs.Prime := by
  exact prime_from_table 12 1 11
    [(1, 11)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_13 (hp : Nat.Prime 30941) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (13 : ℤ)).natAbs.Prime := by
  exact prime_from_table 13 5 30941
    [(1, 12), (5, 30941)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_14 (hp : Nat.Prime 13) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (14 : ℤ)).natAbs.Prime := by
  exact prime_from_table 14 1 13
    [(1, 13)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_15 (hp : Nat.Prime 241) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (15 : ℤ)).natAbs.Prime := by
  exact prime_from_table 15 3 241
    [(1, 14), (3, 241)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_16 (hp : Nat.Prime 17) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (16 : ℤ)).natAbs.Prime := by
  exact prime_from_table 16 2 17
    [(1, 15), (2, 17)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_17 (hp : Nat.Prime 307) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (17 : ℤ)).natAbs.Prime := by
  exact prime_from_table 17 3 307
    [(1, 16), (3, 307)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_18 (hp : Nat.Prime 17) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (18 : ℤ)).natAbs.Prime := by
  exact prime_from_table 18 1 17
    [(1, 17)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_19 (hp : Nat.Prime 109912203092239643840221) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (19 : ℤ)).natAbs.Prime := by
  exact prime_from_table 19 19 109912203092239643840221
    [(1, 18), (19, 109912203092239643840221)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_20 (hp : Nat.Prime 19) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (20 : ℤ)).natAbs.Prime := by
  exact prime_from_table 20 1 19
    [(1, 19)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_21 (hp : Nat.Prime 463) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (21 : ℤ)).natAbs.Prime := by
  exact prime_from_table 21 3 463
    [(1, 20), (3, 463)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_22 (hp : Nat.Prime 23) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (22 : ℤ)).natAbs.Prime := by
  exact prime_from_table 22 2 23
    [(1, 21), (2, 23)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_23 (hp : Nat.Prime 292561) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (23 : ℤ)).natAbs.Prime := by
  exact prime_from_table 23 5 292561
    [(1, 22), (5, 292561)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_24 (hp : Nat.Prime 23) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (24 : ℤ)).natAbs.Prime := by
  exact prime_from_table 24 1 23
    [(1, 23)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_25 (hp : Nat.Prime 601) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (25 : ℤ)).natAbs.Prime := by
  exact prime_from_table 25 6 601
    [(1, 24), (2, 26), (3, 651), (6, 601)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_26 (hp : Nat.Prime 677) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (26 : ℤ)).natAbs.Prime := by
  exact prime_from_table 26 4 677
    [(1, 25), (2, 27), (4, 677)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_27 (hp : Nat.Prime 757) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (27 : ℤ)).natAbs.Prime := by
  exact prime_from_table 27 3 757
    [(1, 26), (3, 757)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_28 (hp : Nat.Prime 29) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (28 : ℤ)).natAbs.Prime := by
  exact prime_from_table 28 2 29
    [(1, 27), (2, 29)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_29 (hp : Nat.Prime 732541) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (29 : ℤ)).natAbs.Prime := by
  exact prime_from_table 29 5 732541
    [(1, 28), (5, 732541)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_30 (hp : Nat.Prime 29) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (30 : ℤ)).natAbs.Prime := by
  exact prime_from_table 30 1 29
    [(1, 29)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_31 (hp : Nat.Prime 917087137) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (31 : ℤ)).natAbs.Prime := by
  exact prime_from_table 31 7 917087137
    [(1, 30), (7, 917087137)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_32 (hp : Nat.Prime 31) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (32 : ℤ)).natAbs.Prime := by
  exact prime_from_table 32 1 31
    [(1, 31)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_33 (hp : Nat.Prime 1123) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (33 : ℤ)).natAbs.Prime := by
  exact prime_from_table 33 3 1123
    [(1, 32), (3, 1123)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_34 (hp : Nat.Prime 1123) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (34 : ℤ)).natAbs.Prime := by
  exact prime_from_table 34 6 1123
    [(1, 33), (2, 35), (3, 1191), (6, 1123)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_35 (hp : Nat.Prime 3282747916283682841) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (35 : ℤ)).natAbs.Prime := by
  exact prime_from_table 35 21 3282747916283682841
    [(1, 34), (3, 1261), (7, 1892332261), (21, 3282747916283682841)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_36 (hp : Nat.Prime 37) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (36 : ℤ)).natAbs.Prime := by
  exact prime_from_table 36 2 37
    [(1, 35), (2, 37)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_37 (hp : Nat.Prime 1824841) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (37 : ℤ)).natAbs.Prime := by
  exact prime_from_table 37 10 1824841
    [(1, 36), (2, 38), (5, 1926221), (10, 1824841)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_38 (hp : Nat.Prime 37) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (38 : ℤ)).natAbs.Prime := by
  exact prime_from_table 38 1 37
    [(1, 37)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_39 (hp : Nat.Prime 1483) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (39 : ℤ)).natAbs.Prime := by
  exact prime_from_table 39 6 1483
    [(1, 38), (2, 40), (3, 1561), (6, 1483)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_40 (hp : Nat.Prime 41) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (40 : ℤ)).natAbs.Prime := by
  exact prime_from_table 40 2 41
    [(1, 39), (2, 41)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_41 (hp : Nat.Prime 1723) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (41 : ℤ)).natAbs.Prime := by
  exact prime_from_table 41 3 1723
    [(1, 40), (3, 1723)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_42 (hp : Nat.Prime 41) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (42 : ℤ)).natAbs.Prime := by
  exact prime_from_table 42 1 41
    [(1, 41)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_43 (hp : Nat.Prime 3500201) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (43 : ℤ)).natAbs.Prime := by
  exact prime_from_table 43 5 3500201
    [(1, 42), (5, 3500201)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_44 (hp : Nat.Prime 43) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (44 : ℤ)).natAbs.Prime := by
  exact prime_from_table 44 1 43
    [(1, 43)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_45 (hp : Nat.Prime 585578449280908796570517800071) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (45 : ℤ)).natAbs.Prime := by
  exact prime_from_table 45 19 585578449280908796570517800071
    [(1, 44), (19, 585578449280908796570517800071)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_46 (hp : Nat.Prime 47) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (46 : ℤ)).natAbs.Prime := by
  exact prime_from_table 46 2 47
    [(1, 45), (2, 47)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_47 (hp : Nat.Prime 4778021) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (47 : ℤ)).natAbs.Prime := by
  exact prime_from_table 47 10 4778021
    [(1, 46), (2, 48), (5, 4985761), (10, 4778021)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_48 (hp : Nat.Prime 47) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (48 : ℤ)).natAbs.Prime := by
  exact prime_from_table 48 1 47
    [(1, 47)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_49 (hp : Nat.Prime 13564461457) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (49 : ℤ)).natAbs.Prime := by
  exact prime_from_table 49 14 13564461457
    [(1, 48), (2, 50), (7, 14129647351), (14, 13564461457)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_50 (hp : Nat.Prime 2551) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (50 : ℤ)).natAbs.Prime := by
  exact prime_from_table 50 3 2551
    [(1, 49), (3, 2551)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_51 (hp : Nat.Prime 2551) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (51 : ℤ)).natAbs.Prime := by
  exact prime_from_table 51 6 2551
    [(1, 50), (2, 52), (3, 2653), (6, 2551)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_52 (hp : Nat.Prime 53) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (52 : ℤ)).natAbs.Prime := by
  exact prime_from_table 52 2 53
    [(1, 51), (2, 53)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_53 (hp : Nat.Prime 178250690949465223) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (53 : ℤ)).natAbs.Prime := by
  exact prime_from_table 53 11 178250690949465223
    [(1, 52), (11, 178250690949465223)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_54 (hp : Nat.Prime 53) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (54 : ℤ)).natAbs.Prime := by
  exact prime_from_table 54 1 53
    [(1, 53)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_55 (hp : Nat.Prime 2971) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (55 : ℤ)).natAbs.Prime := by
  exact prime_from_table 55 6 2971
    [(1, 54), (2, 56), (3, 3081), (6, 2971)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_56 (hp : Nat.Prime 3137) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (56 : ℤ)).natAbs.Prime := by
  exact prime_from_table 56 4 3137
    [(1, 55), (2, 57), (4, 3137)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_57 (hp : Nat.Prime 3307) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (57 : ℤ)).natAbs.Prime := by
  exact prime_from_table 57 3 3307
    [(1, 56), (3, 3307)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_58 (hp : Nat.Prime 59) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (58 : ℤ)).natAbs.Prime := by
  exact prime_from_table 58 2 59
    [(1, 57), (2, 59)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_59 (hp : Nat.Prime 3541) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (59 : ℤ)).natAbs.Prime := by
  exact prime_from_table 59 3 3541
    [(1, 58), (3, 3541)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_60 (hp : Nat.Prime 59) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (60 : ℤ)).natAbs.Prime := by
  exact prime_from_table 60 1 59
    [(1, 59)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_61 (hp : Nat.Prime 52379047267) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (61 : ℤ)).natAbs.Prime := by
  exact prime_from_table 61 7 52379047267
    [(1, 60), (7, 52379047267)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_62 (hp : Nat.Prime 61) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (62 : ℤ)).natAbs.Prime := by
  exact prime_from_table 62 1 61
    [(1, 61)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_63 (hp : Nat.Prime 16007041) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (63 : ℤ)).natAbs.Prime := by
  exact prime_from_table 63 5 16007041
    [(1, 62), (5, 16007041)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_64 (hp : Nat.Prime 39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (64 : ℤ)).natAbs.Prime := by
  exact prime_from_table 64 204 39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721
    [(1, 63), (2, 65), (3, 4161), (4, 4097), (6, 4033), (12, 16773121), (17, 80485752395443136602965282881), (34, 78009267706352578553643274177), (51, 6179045591959587697349529795112634521210324637858849357761), (68, 6275569613898912474657406267380669182415242348187621519361), (102, 6375157130707623210679740510154607249678734188673121386561), (204, 39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_65 (hp : Nat.Prime 17846401) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (65 : ℤ)).natAbs.Prime := by
  exact prime_from_table 65 12 17846401
    [(1, 64), (2, 66), (3, 4291), (4, 4226), (6, 4161), (12, 17846401)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_66 (hp : Nat.Prime 67) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (66 : ℤ)).natAbs.Prime := by
  exact prime_from_table 66 2 67
    [(1, 65), (2, 67)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_67 (hp : Nat.Prime 4423) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (67 : ℤ)).natAbs.Prime := by
  exact prime_from_table 67 6 4423
    [(1, 66), (2, 68), (3, 4557), (6, 4423)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_68 (hp : Nat.Prime 67) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (68 : ℤ)).natAbs.Prime := by
  exact prime_from_table 68 1 67
    [(1, 67)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_69 (hp : Nat.Prime 4831) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (69 : ℤ)).natAbs.Prime := by
  exact prime_from_table 69 3 4831
    [(1, 68), (3, 4831)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_70 (hp : Nat.Prime 71) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (70 : ℤ)).natAbs.Prime := by
  exact prime_from_table 70 2 71
    [(1, 69), (2, 71)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_71 (hp : Nat.Prime 5113) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (71 : ℤ)).natAbs.Prime := by
  exact prime_from_table 71 3 5113
    [(1, 70), (3, 5113)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_72 (hp : Nat.Prime 71) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (72 : ℤ)).natAbs.Prime := by
  exact prime_from_table 72 1 71
    [(1, 71)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_73 (hp : Nat.Prime 28792661) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (73 : ℤ)).natAbs.Prime := by
  exact prime_from_table 73 5 28792661
    [(1, 72), (5, 28792661)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_74 (hp : Nat.Prime 73) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (74 : ℤ)).natAbs.Prime := by
  exact prime_from_table 74 1 73
    [(1, 73)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_75 (hp : Nat.Prime 5701) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (75 : ℤ)).natAbs.Prime := by
  exact prime_from_table 75 3 5701
    [(1, 74), (3, 5701)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_76 (hp : Nat.Prime 5701) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (76 : ℤ)).natAbs.Prime := by
  exact prime_from_table 76 6 5701
    [(1, 75), (2, 77), (3, 5853), (6, 5701)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_77 (hp : Nat.Prime 6007) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (77 : ℤ)).natAbs.Prime := by
  exact prime_from_table 77 3 6007
    [(1, 76), (3, 6007)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_78 (hp : Nat.Prime 79) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (78 : ℤ)).natAbs.Prime := by
  exact prime_from_table 78 2 79
    [(1, 77), (2, 79)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_79 (hp : Nat.Prime 39449441) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (79 : ℤ)).natAbs.Prime := by
  exact prime_from_table 79 5 39449441
    [(1, 78), (5, 39449441)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_80 (hp : Nat.Prime 79) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (80 : ℤ)).natAbs.Prime := by
  exact prime_from_table 80 1 79
    [(1, 79)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_81 (hp : Nat.Prime 6481) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (81 : ℤ)).natAbs.Prime := by
  exact prime_from_table 81 6 6481
    [(1, 80), (2, 82), (3, 6643), (6, 6481)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_82 (hp : Nat.Prime 83) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (82 : ℤ)).natAbs.Prime := by
  exact prime_from_table 82 2 83
    [(1, 81), (2, 83)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_83 (hp : Nat.Prime 48037081) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (83 : ℤ)).natAbs.Prime := by
  exact prime_from_table 83 5 48037081
    [(1, 82), (5, 48037081)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_84 (hp : Nat.Prime 83) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (84 : ℤ)).natAbs.Prime := by
  exact prime_from_table 84 1 83
    [(1, 83)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_85 (hp : Nat.Prime 52822061) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (85 : ℤ)).natAbs.Prime := by
  exact prime_from_table 85 5 52822061
    [(1, 84), (5, 52822061)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_86 (hp : Nat.Prime 22390512687494871811) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (86 : ℤ)).natAbs.Prime := by
  exact prime_from_table 86 11 22390512687494871811
    [(1, 85), (11, 22390512687494871811)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_87 (hp : Nat.Prime 438668366137) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (87 : ℤ)).natAbs.Prime := by
  exact prime_from_table 87 7 438668366137
    [(1, 86), (7, 438668366137)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_88 (hp : Nat.Prime 89) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (88 : ℤ)).natAbs.Prime := by
  exact prime_from_table 88 2 89
    [(1, 87), (2, 89)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_89 (hp : Nat.Prime 8011) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (89 : ℤ)).natAbs.Prime := by
  exact prime_from_table 89 3 8011
    [(1, 88), (3, 8011)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_90 (hp : Nat.Prime 89) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (90 : ℤ)).natAbs.Prime := by
  exact prime_from_table 90 1 89
    [(1, 89)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_91 (hp : Nat.Prime 8191) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (91 : ℤ)).natAbs.Prime := by
  exact prime_from_table 91 6 8191
    [(1, 90), (2, 92), (3, 8373), (6, 8191)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_92 (hp : Nat.Prime 71630833) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (92 : ℤ)).natAbs.Prime := by
  exact prime_from_table 92 12 71630833
    [(1, 91), (2, 93), (3, 8557), (4, 8465), (6, 8373), (12, 71630833)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_93 (hp : Nat.Prime 654022685443) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (93 : ℤ)).natAbs.Prime := by
  exact prime_from_table 93 7 654022685443
    [(1, 92), (7, 654022685443)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_94 (hp : Nat.Prime 8837) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (94 : ℤ)).natAbs.Prime := by
  exact prime_from_table 94 4 8837
    [(1, 93), (2, 95), (4, 8837)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_95 (hp : Nat.Prime 742912017121) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (95 : ℤ)).natAbs.Prime := by
  exact prime_from_table 95 7 742912017121
    [(1, 94), (7, 742912017121)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_96 (hp : Nat.Prime 97) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (96 : ℤ)).natAbs.Prime := by
  exact prime_from_table 96 2 97
    [(1, 95), (2, 97)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_97 (hp : Nat.Prime 62065212901958868055012327674641) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (97 : ℤ)).natAbs.Prime := by
  exact prime_from_table 97 17 62065212901958868055012327674641
    [(1, 96), (17, 62065212901958868055012327674641)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_98 (hp : Nat.Prime 97) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (98 : ℤ)).natAbs.Prime := by
  exact prime_from_table 98 1 97
    [(1, 97)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_99 (hp : Nat.Prime 9901) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (99 : ℤ)).natAbs.Prime := by
  exact prime_from_table 99 3 9901
    [(1, 98), (3, 9901)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_100 (hp : Nat.Prime 101) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (100 : ℤ)).natAbs.Prime := by
  exact prime_from_table 100 2 101
    [(1, 99), (2, 101)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_101 (hp : Nat.Prime 10303) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (101 : ℤ)).natAbs.Prime := by
  exact prime_from_table 101 3 10303
    [(1, 100), (3, 10303)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_102 (hp : Nat.Prime 101) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (102 : ℤ)).natAbs.Prime := by
  exact prime_from_table 102 1 101
    [(1, 101)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_103 (hp : Nat.Prime 1719123581448138027562643544243028633) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (103 : ℤ)).natAbs.Prime := by
  exact prime_from_table 103 19 1719123581448138027562643544243028633
    [(1, 102), (19, 1719123581448138027562643544243028633)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_104 (hp : Nat.Prime 103) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (104 : ℤ)).natAbs.Prime := by
  exact prime_from_table 104 1 103
    [(1, 103)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_105 (hp : Nat.Prime 11131) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (105 : ℤ)).natAbs.Prime := by
  exact prime_from_table 105 3 11131
    [(1, 104), (3, 11131)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_106 (hp : Nat.Prime 107) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (106 : ℤ)).natAbs.Prime := by
  exact prime_from_table 106 2 107
    [(1, 105), (2, 107)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_107 (hp : Nat.Prime 298001434996696772340986314384801) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (107 : ℤ)).natAbs.Prime := by
  exact prime_from_table 107 17 298001434996696772340986314384801
    [(1, 106), (17, 298001434996696772340986314384801)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_108 (hp : Nat.Prime 107) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (108 : ℤ)).natAbs.Prime := by
  exact prime_from_table 108 1 107
    [(1, 107)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_109 (hp : Nat.Prime 141146281) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (109 : ℤ)).natAbs.Prime := by
  exact prime_from_table 109 12 141146281
    [(1, 108), (2, 110), (3, 11991), (4, 11882), (6, 11773), (12, 141146281)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_110 (hp : Nat.Prime 109) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (110 : ℤ)).natAbs.Prime := by
  exact prime_from_table 110 1 109
    [(1, 109)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_111 (hp : Nat.Prime 12433) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (111 : ℤ)).natAbs.Prime := by
  exact prime_from_table 111 3 12433
    [(1, 110), (3, 12433)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_112 (hp : Nat.Prime 113) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (112 : ℤ)).natAbs.Prime := by
  exact prime_from_table 112 2 113
    [(1, 111), (2, 113)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_113 (hp : Nat.Prime 1484520425576434196455942238665054573307722183) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (113 : ℤ)).natAbs.Prime := by
  exact prime_from_table 113 23 1484520425576434196455942238665054573307722183
    [(1, 112), (23, 1484520425576434196455942238665054573307722183)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_114 (hp : Nat.Prime 113) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (114 : ℤ)).natAbs.Prime := by
  exact prime_from_table 114 1 113
    [(1, 113)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_115 (hp : Nat.Prime 2333350772341) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (115 : ℤ)).natAbs.Prime := by
  exact prime_from_table 115 7 2333350772341
    [(1, 114), (7, 2333350772341)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_116 (hp : Nat.Prime 13457) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (116 : ℤ)).natAbs.Prime := by
  exact prime_from_table 116 4 13457
    [(1, 115), (2, 117), (4, 13457)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_117 (hp : Nat.Prime 13807) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (117 : ℤ)).natAbs.Prime := by
  exact prime_from_table 117 3 13807
    [(1, 116), (3, 13807)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_118 (hp : Nat.Prime 195534851) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (118 : ℤ)).natAbs.Prime := by
  exact prime_from_table 118 5 195534851
    [(1, 117), (5, 195534851)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_119 (hp : Nat.Prime 14281) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (119 : ℤ)).natAbs.Prime := by
  exact prime_from_table 119 3 14281
    [(1, 118), (3, 14281)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_120 (hp : Nat.Prime 14401) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (120 : ℤ)).natAbs.Prime := by
  exact prime_from_table 120 4 14401
    [(1, 119), (2, 121), (4, 14401)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_121 (hp : Nat.Prime 212601841) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (121 : ℤ)).natAbs.Prime := by
  exact prime_from_table 121 10 212601841
    [(1, 120), (2, 122), (5, 216145205), (10, 212601841)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_122 (hp : Nat.Prime 223364311) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (122 : ℤ)).natAbs.Prime := by
  exact prime_from_table 122 5 223364311
    [(1, 121), (5, 223364311)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_123 (hp : Nat.Prime 51963194757316081) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (123 : ℤ)).natAbs.Prime := by
  exact prime_from_table 123 15 51963194757316081
    [(1, 122), (3, 15253), (5, 230762761), (15, 51963194757316081)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_124 (hp : Nat.Prime 15377) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (124 : ℤ)).natAbs.Prime := by
  exact prime_from_table 124 4 15377
    [(1, 123), (2, 125), (4, 15377)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_125 (hp : Nat.Prime 60081451169922001) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (125 : ℤ)).natAbs.Prime := by
  exact prime_from_table 125 30 60081451169922001
    [(1, 124), (2, 126), (3, 15751), (5, 246109501), (6, 15501), (10, 242203001), (15, 59127837892578001), (30, 60081451169922001)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_126 (hp : Nat.Prime 127) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (126 : ℤ)).natAbs.Prime := by
  exact prime_from_table 126 2 127
    [(1, 125), (2, 127)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_127 (hp : Nat.Prime 262209281) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (127 : ℤ)).natAbs.Prime := by
  exact prime_from_table 127 5 262209281
    [(1, 126), (5, 262209281)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_128 (hp : Nat.Prime 127) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (128 : ℤ)).natAbs.Prime := by
  exact prime_from_table 128 1 127
    [(1, 127)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_129 (hp : Nat.Prime 279086341) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (129 : ℤ)).natAbs.Prime := by
  exact prime_from_table 129 5 279086341
    [(1, 128), (5, 279086341)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_130 (hp : Nat.Prime 131) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (130 : ℤ)).natAbs.Prime := by
  exact prime_from_table 130 2 131
    [(1, 129), (2, 131)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_131 (hp : Nat.Prime 17293) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (131 : ℤ)).natAbs.Prime := by
  exact prime_from_table 131 3 17293
    [(1, 130), (3, 17293)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_132 (hp : Nat.Prime 131) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (132 : ℤ)).natAbs.Prime := by
  exact prime_from_table 132 1 131
    [(1, 131)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_133 (hp : Nat.Prime 310565641) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (133 : ℤ)).natAbs.Prime := by
  exact prime_from_table 133 10 310565641
    [(1, 132), (2, 134), (5, 315271181), (10, 310565641)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_134 (hp : Nat.Prime 17957) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (134 : ℤ)).natAbs.Prime := by
  exact prime_from_table 134 4 17957
    [(1, 133), (2, 135), (4, 17957)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_135 (hp : Nat.Prime 329708341) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (135 : ℤ)).natAbs.Prime := by
  exact prime_from_table 135 10 329708341
    [(1, 134), (2, 136), (5, 334629361), (10, 329708341)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_136 (hp : Nat.Prime 137) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (136 : ℤ)).natAbs.Prime := by
  exact prime_from_table 136 2 137
    [(1, 135), (2, 137)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_137 (hp : Nat.Prime 2346320474383711003267) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (137 : ℤ)).natAbs.Prime := by
  exact prime_from_table 137 11 2346320474383711003267
    [(1, 136), (11, 2346320474383711003267)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_138 (hp : Nat.Prime 137) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (138 : ℤ)).natAbs.Prime := by
  exact prime_from_table 138 1 137
    [(1, 137)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_139 (hp : Nat.Prime 19183) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (139 : ℤ)).natAbs.Prime := by
  exact prime_from_table 139 6 19183
    [(1, 138), (2, 140), (3, 19461), (6, 19183)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_140 (hp : Nat.Prime 139) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (140 : ℤ)).natAbs.Prime := by
  exact prime_from_table 140 1 139
    [(1, 139)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_141 (hp : Nat.Prime 20023) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (141 : ℤ)).natAbs.Prime := by
  exact prime_from_table 141 3 20023
    [(1, 140), (3, 20023)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_142 (hp : Nat.Prime 20023) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (142 : ℤ)).natAbs.Prime := by
  exact prime_from_table 142 6 20023
    [(1, 141), (2, 143), (3, 20307), (6, 20023)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_143 (hp : Nat.Prime 20593) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (143 : ℤ)).natAbs.Prime := by
  exact prime_from_table 143 3 20593
    [(1, 142), (3, 20593)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_144 (hp : Nat.Prime 20593) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (144 : ℤ)).natAbs.Prime := by
  exact prime_from_table 144 6 20593
    [(1, 143), (2, 145), (3, 20881), (6, 20593)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_145 (hp : Nat.Prime 445120421) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (145 : ℤ)).natAbs.Prime := by
  exact prime_from_table 145 5 445120421
    [(1, 144), (5, 445120421)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_146 (hp : Nat.Prime 21317) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (146 : ℤ)).natAbs.Prime := by
  exact prime_from_table 146 4 21317
    [(1, 145), (2, 147), (4, 21317)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_147 (hp : Nat.Prime 21757) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (147 : ℤ)).natAbs.Prime := by
  exact prime_from_table 147 3 21757
    [(1, 146), (3, 21757)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_148 (hp : Nat.Prime 149) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (148 : ℤ)).natAbs.Prime := by
  exact prime_from_table 148 2 149
    [(1, 147), (2, 149)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_149 (hp : Nat.Prime 11016462577051) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (149 : ℤ)).natAbs.Prime := by
  exact prime_from_table 149 7 11016462577051
    [(1, 148), (7, 11016462577051)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_150 (hp : Nat.Prime 149) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (150 : ℤ)).natAbs.Prime := by
  exact prime_from_table 150 1 149
    [(1, 149)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_151 (hp : Nat.Prime 22651) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (151 : ℤ)).natAbs.Prime := by
  exact prime_from_table 151 6 22651
    [(1, 150), (2, 152), (3, 22953), (6, 22651)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_152 (hp : Nat.Prime 151) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (152 : ℤ)).natAbs.Prime := by
  exact prime_from_table 152 1 151
    [(1, 151)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_153 (hp : Nat.Prime 23563) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (153 : ℤ)).natAbs.Prime := by
  exact prime_from_table 153 3 23563
    [(1, 152), (3, 23563)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_154 (hp : Nat.Prime 566124791) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (154 : ℤ)).natAbs.Prime := by
  exact prime_from_table 154 5 566124791
    [(1, 153), (5, 566124791)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_155 (hp : Nat.Prime 24181) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (155 : ℤ)).natAbs.Prime := by
  exact prime_from_table 155 3 24181
    [(1, 154), (3, 24181)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_156 (hp : Nat.Prime 157) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (156 : ℤ)).natAbs.Prime := by
  exact prime_from_table 156 2 157
    [(1, 155), (2, 157)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_157 (hp : Nat.Prime 603727801) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (157 : ℤ)).natAbs.Prime := by
  exact prime_from_table 157 10 603727801
    [(1, 156), (2, 158), (5, 611467901), (10, 603727801)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_158 (hp : Nat.Prime 157) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (158 : ℤ)).natAbs.Prime := by
  exact prime_from_table 158 1 157
    [(1, 157)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_159 (hp : Nat.Prime 16157823282721) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (159 : ℤ)).natAbs.Prime := by
  exact prime_from_table 159 9 16157823282721
    [(1, 158), (3, 25441), (9, 16157823282721)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_160 (hp : Nat.Prime 25601) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (160 : ℤ)).natAbs.Prime := by
  exact prime_from_table 160 4 25601
    [(1, 159), (2, 161), (4, 25601)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_161 (hp : Nat.Prime 26083) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (161 : ℤ)).natAbs.Prime := by
  exact prime_from_table 161 3 26083
    [(1, 160), (3, 26083)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_162 (hp : Nat.Prime 163) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (162 : ℤ)).natAbs.Prime := by
  exact prime_from_table 162 2 163
    [(1, 161), (2, 163)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_163 (hp : Nat.Prime 26407) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (163 : ℤ)).natAbs.Prime := by
  exact prime_from_table 163 6 26407
    [(1, 162), (2, 164), (3, 26733), (6, 26407)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_164 (hp : Nat.Prime 163) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (164 : ℤ)).natAbs.Prime := by
  exact prime_from_table 164 1 163
    [(1, 163)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_165 (hp : Nat.Prime 745720141) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (165 : ℤ)).natAbs.Prime := by
  exact prime_from_table 165 5 745720141
    [(1, 164), (5, 745720141)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_166 (hp : Nat.Prime 167) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (166 : ℤ)).natAbs.Prime := by
  exact prime_from_table 166 2 167
    [(1, 165), (2, 167)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_167 (hp : Nat.Prime 28057) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (167 : ℤ)).natAbs.Prime := by
  exact prime_from_table 167 3 28057
    [(1, 166), (3, 28057)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_168 (hp : Nat.Prime 167) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (168 : ℤ)).natAbs.Prime := by
  exact prime_from_table 168 1 167
    [(1, 167)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_169 (hp : Nat.Prime 28393) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (169 : ℤ)).natAbs.Prime := by
  exact prime_from_table 169 6 28393
    [(1, 168), (2, 170), (3, 28731), (6, 28393)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_170 (hp : Nat.Prime 28901) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (170 : ℤ)).natAbs.Prime := by
  exact prime_from_table 170 4 28901
    [(1, 169), (2, 171), (4, 28901)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_171 (hp : Nat.Prime 25002115044733) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (171 : ℤ)).natAbs.Prime := by
  exact prime_from_table 171 9 25002115044733
    [(1, 170), (3, 29413), (9, 25002115044733)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_172 (hp : Nat.Prime 173) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (172 : ℤ)).natAbs.Prime := by
  exact prime_from_table 172 2 173
    [(1, 171), (2, 173)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_173 (hp : Nat.Prime 30103) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (173 : ℤ)).natAbs.Prime := by
  exact prime_from_table 173 3 30103
    [(1, 172), (3, 30103)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_174 (hp : Nat.Prime 173) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (174 : ℤ)).natAbs.Prime := by
  exact prime_from_table 174 1 173
    [(1, 173)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_175 (hp : Nat.Prime 943280801) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (175 : ℤ)).natAbs.Prime := by
  exact prime_from_table 175 5 943280801
    [(1, 174), (5, 943280801)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_176 (hp : Nat.Prime 31153) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (176 : ℤ)).natAbs.Prime := by
  exact prime_from_table 176 3 31153
    [(1, 175), (3, 31153)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_177 (hp : Nat.Prime 987082981) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (177 : ℤ)).natAbs.Prime := by
  exact prime_from_table 177 5 987082981
    [(1, 176), (5, 987082981)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_178 (hp : Nat.Prime 179) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (178 : ℤ)).natAbs.Prime := by
  exact prime_from_table 178 2 179
    [(1, 177), (2, 179)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_179 (hp : Nat.Prime 35792133474583554973841412894654212574781) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (179 : ℤ)).natAbs.Prime := by
  exact prime_from_table 179 19 35792133474583554973841412894654212574781
    [(1, 178), (19, 35792133474583554973841412894654212574781)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_180 (hp : Nat.Prime 179) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (180 : ℤ)).natAbs.Prime := by
  exact prime_from_table 180 1 179
    [(1, 179)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_181 (hp : Nat.Prime 1334330052880007782765169510725896497) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (181 : ℤ)).natAbs.Prime := by
  exact prime_from_table 181 17 1334330052880007782765169510725896497
    [(1, 180), (17, 1334330052880007782765169510725896497)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_182 (hp : Nat.Prime 181) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (182 : ℤ)).natAbs.Prime := by
  exact prime_from_table 182 1 181
    [(1, 181)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_183 (hp : Nat.Prime 1121479633) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (183 : ℤ)).natAbs.Prime := by
  exact prime_from_table 183 12 1121479633
    [(1, 182), (2, 184), (3, 33673), (4, 33490), (6, 33307), (12, 1121479633)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_184 (hp : Nat.Prime 33857) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (184 : ℤ)).natAbs.Prime := by
  exact prime_from_table 184 4 33857
    [(1, 183), (2, 185), (4, 33857)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_185 (hp : Nat.Prime 1171316401) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (185 : ℤ)).natAbs.Prime := by
  exact prime_from_table 185 12 1171316401
    [(1, 184), (2, 186), (3, 34411), (4, 34226), (6, 34041), (12, 1171316401)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_186 (hp : Nat.Prime 41631195371767) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (186 : ℤ)).natAbs.Prime := by
  exact prime_from_table 186 7 41631195371767
    [(1, 185), (7, 41631195371767)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_187 (hp : Nat.Prime 1487319446744617201) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (187 : ℤ)).natAbs.Prime := by
  exact prime_from_table 187 15 1487319446744617201
    [(1, 186), (3, 35157), (5, 1229405321), (15, 1487319446744617201)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_188 (hp : Nat.Prime 35533) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (188 : ℤ)).natAbs.Prime := by
  exact prime_from_table 188 3 35533
    [(1, 187), (3, 35533)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_189 (hp : Nat.Prime 35911) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (189 : ℤ)).natAbs.Prime := by
  exact prime_from_table 189 3 35911
    [(1, 188), (3, 35911)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_190 (hp : Nat.Prime 191) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (190 : ℤ)).natAbs.Prime := by
  exact prime_from_table 190 2 191
    [(1, 189), (2, 191)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_191 (hp : Nat.Prime 48551233240513) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (191 : ℤ)).natAbs.Prime := by
  exact prime_from_table 191 9 48551233240513
    [(1, 190), (3, 36673), (9, 48551233240513)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_192 (hp : Nat.Prime 191) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (192 : ℤ)).natAbs.Prime := by
  exact prime_from_table 192 1 191
    [(1, 191)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_193 (hp : Nat.Prime 1394714501) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (193 : ℤ)).natAbs.Prime := by
  exact prime_from_table 193 5 1394714501
    [(1, 192), (5, 1394714501)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_194 (hp : Nat.Prime 193) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (194 : ℤ)).natAbs.Prime := by
  exact prime_from_table 194 1 193
    [(1, 193)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_195 (hp : Nat.Prime 37831) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (195 : ℤ)).natAbs.Prime := by
  exact prime_from_table 195 6 37831
    [(1, 194), (2, 196), (3, 38221), (6, 37831)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_196 (hp : Nat.Prime 197) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (196 : ℤ)).natAbs.Prime := by
  exact prime_from_table 196 2 197
    [(1, 195), (2, 197)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_197 (hp : Nat.Prime 3416516508195339882861023497) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (197 : ℤ)).natAbs.Prime := by
  exact prime_from_table 197 28 3416516508195339882861023497
    [(1, 196), (2, 198), (4, 38810), (7, 58749951412747), (14, 58156517560093), (28, 3416516508195339882861023497)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_198 (hp : Nat.Prime 197) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (198 : ℤ)).natAbs.Prime := by
  exact prime_from_table 198 1 197
    [(1, 197)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_199 (hp : Nat.Prime 2459374189984879201) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (199 : ℤ)).natAbs.Prime := by
  exact prime_from_table 199 24 2459374189984879201
    [(1, 198), (2, 200), (3, 39801), (4, 39602), (6, 39403), (8, 1568239202), (12, 1568199601), (24, 2459374189984879201)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_200 (hp : Nat.Prime 199) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (200 : ℤ)).natAbs.Prime := by
  exact prime_from_table 200 1 199
    [(1, 199)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_201 (hp : Nat.Prime 286766907934000005344533511826140260681801) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (201 : ℤ)).natAbs.Prime := by
  exact prime_from_table 201 54 286766907934000005344533511826140260681801
    [(1, 200), (2, 202), (3, 40603), (6, 40201), (9, 65944168721803), (18, 65944152480601), (27, 286766907934000005345604524259184807565403), (54, 286766907934000005344533511826140260681801)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_202 (hp : Nat.Prime 2758390168567407151) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (202 : ℤ)).natAbs.Prime := by
  exact prime_from_table 202 15 2758390168567407151
    [(1, 201), (3, 41007), (5, 1673249831), (15, 2758390168567407151)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_203 (hp : Nat.Prime 41413) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (203 : ℤ)).natAbs.Prime := by
  exact prime_from_table 203 3 41413
    [(1, 202), (3, 41413)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_204 (hp : Nat.Prime 41617) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (204 : ℤ)).natAbs.Prime := by
  exact prime_from_table 204 4 41617
    [(1, 203), (2, 205), (4, 41617)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_205 (hp : Nat.Prime 410859366928250477230827859837494644464231) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (205 : ℤ)).natAbs.Prime := by
  exact prime_from_table 205 19 410859366928250477230827859837494644464231
    [(1, 204), (19, 410859366928250477230827859837494644464231)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_206 (hp : Nat.Prime 42643) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (206 : ℤ)).natAbs.Prime := by
  exact prime_from_table 206 3 42643
    [(1, 205), (3, 42643)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_207 (hp : Nat.Prime 42643) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (207 : ℤ)).natAbs.Prime := by
  exact prime_from_table 207 6 42643
    [(1, 206), (2, 208), (3, 43057), (6, 42643)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_208 (hp : Nat.Prime 1880816081) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (208 : ℤ)).natAbs.Prime := by
  exact prime_from_table 208 5 1880816081
    [(1, 207), (5, 1880816081)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_209 (hp : Nat.Prime 43891) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (209 : ℤ)).natAbs.Prime := by
  exact prime_from_table 209 3 43891
    [(1, 208), (3, 43891)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_210 (hp : Nat.Prime 211) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (210 : ℤ)).natAbs.Prime := by
  exact prime_from_table 210 2 211
    [(1, 209), (2, 211)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_211 (hp : Nat.Prime 940505571158596006257530063034978910788595220007870645492148835077555475806265484532464928241) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (211 : ℤ)).natAbs.Prime := by
  exact prime_from_table 211 41 940505571158596006257530063034978910788595220007870645492148835077555475806265484532464928241
    [(1, 210), (41, 940505571158596006257530063034978910788595220007870645492148835077555475806265484532464928241)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_212 (hp : Nat.Prime 211) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (212 : ℤ)).natAbs.Prime := by
  exact prime_from_table 212 1 211
    [(1, 211)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_213 (hp : Nat.Prime 4236788916445091761) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (213 : ℤ)).natAbs.Prime := by
  exact prime_from_table 213 24 4236788916445091761
    [(1, 212), (2, 214), (3, 45583), (4, 45370), (6, 45157), (8, 2058346162), (12, 2058300793), (24, 4236788916445091761)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_214 (hp : Nat.Prime 9268083170677055675093747311) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (214 : ℤ)).natAbs.Prime := by
  exact prime_from_table 214 42 9268083170677055675093747311
    [(1, 213), (2, 215), (3, 46011), (6, 45583), (7, 96497666192131), (14, 95600013483367), (21, 9181870317293087956049729011), (42, 9268083170677055675093747311)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_215 (hp : Nat.Prime 46441) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (215 : ℤ)).natAbs.Prime := by
  exact prime_from_table 215 3 46441
    [(1, 214), (3, 46441)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_216 (hp : Nat.Prime 46441) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (216 : ℤ)).natAbs.Prime := by
  exact prime_from_table 216 6 46441
    [(1, 215), (2, 217), (3, 46873), (6, 46441)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_217 (hp : Nat.Prime 4894089763731084001) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (217 : ℤ)).natAbs.Prime := by
  exact prime_from_table 217 15 4894089763731084001
    [(1, 216), (3, 47307), (5, 2227639541), (15, 4894089763731084001)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_218 (hp : Nat.Prime 47743) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (218 : ℤ)).natAbs.Prime := by
  exact prime_from_table 218 3 47743
    [(1, 217), (3, 47743)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_219 (hp : Nat.Prime 47743) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (219 : ℤ)).natAbs.Prime := by
  exact prime_from_table 219 6 47743
    [(1, 218), (2, 220), (3, 48181), (6, 47743)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_220 (hp : Nat.Prime 113897620456621) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (220 : ℤ)).natAbs.Prime := by
  exact prime_from_table 220 7 113897620456621
    [(1, 219), (7, 113897620456621)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_221 (hp : Nat.Prime 117037014538627) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (221 : ℤ)).natAbs.Prime := by
  exact prime_from_table 221 7 117037014538627
    [(1, 220), (7, 117037014538627)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_222 (hp : Nat.Prime 223) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (222 : ℤ)).natAbs.Prime := by
  exact prime_from_table 222 2 223
    [(1, 221), (2, 223)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_223 (hp : Nat.Prime 2461933381) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (223 : ℤ)).natAbs.Prime := by
  exact prime_from_table 223 10 2461933381
    [(1, 222), (2, 224), (5, 2484112961), (10, 2461933381)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_224 (hp : Nat.Prime 223) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (224 : ℤ)).natAbs.Prime := by
  exact prime_from_table 224 1 223
    [(1, 223)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_225 (hp : Nat.Prime 2562840001) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (225 : ℤ)).natAbs.Prime := by
  exact prime_from_table 225 12 2562840001
    [(1, 224), (2, 226), (3, 50851), (4, 50626), (6, 50401), (12, 2562840001)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_226 (hp : Nat.Prime 227) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (226 : ℤ)).natAbs.Prime := by
  exact prime_from_table 226 2 227
    [(1, 225), (2, 227)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_227 (hp : Nat.Prime 2666986681) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (227 : ℤ)).natAbs.Prime := by
  exact prime_from_table 227 5 2666986681
    [(1, 226), (5, 2666986681)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_228 (hp : Nat.Prime 227) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (228 : ℤ)).natAbs.Prime := by
  exact prime_from_table 228 1 227
    [(1, 227)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_229 (hp : Nat.Prime 398341412240537151131351) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (229 : ℤ)).natAbs.Prime := by
  exact prime_from_table 229 11 398341412240537151131351
    [(1, 228), (11, 398341412240537151131351)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_230 (hp : Nat.Prime 229) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (230 : ℤ)).natAbs.Prime := by
  exact prime_from_table 230 1 229
    [(1, 229)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_231 (hp : Nat.Prime 53593) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (231 : ℤ)).natAbs.Prime := by
  exact prime_from_table 231 3 53593
    [(1, 230), (3, 53593)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_232 (hp : Nat.Prime 233) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (232 : ℤ)).natAbs.Prime := by
  exact prime_from_table 232 2 233
    [(1, 231), (2, 233)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_233 (hp : Nat.Prime 8649270237608151841) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (233 : ℤ)).natAbs.Prime := by
  exact prime_from_table 233 15 8649270237608151841
    [(1, 232), (3, 54523), (5, 2959999381), (15, 8649270237608151841)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_234 (hp : Nat.Prime 233) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (234 : ℤ)).natAbs.Prime := by
  exact prime_from_table 234 1 233
    [(1, 233)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_235 (hp : Nat.Prime 169145005496461) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (235 : ℤ)).natAbs.Prime := by
  exact prime_from_table 235 7 169145005496461
    [(1, 234), (7, 169145005496461)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_236 (hp : Nat.Prime 55933) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (236 : ℤ)).natAbs.Prime := by
  exact prime_from_table 236 3 55933
    [(1, 235), (3, 55933)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_237 (hp : Nat.Prime 55933) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (237 : ℤ)).natAbs.Prime := by
  exact prime_from_table 237 6 55933
    [(1, 236), (2, 238), (3, 56407), (6, 55933)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_238 (hp : Nat.Prime 239) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (238 : ℤ)).natAbs.Prime := by
  exact prime_from_table 238 2 239
    [(1, 237), (2, 239)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_239 (hp : Nat.Prime 3276517921) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (239 : ℤ)).natAbs.Prime := by
  exact prime_from_table 239 5 3276517921
    [(1, 238), (5, 3276517921)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_240 (hp : Nat.Prime 239) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (240 : ℤ)).natAbs.Prime := by
  exact prime_from_table 240 1 239
    [(1, 239)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_241 (hp : Nat.Prime 130040455502022144850071352126349600657) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (241 : ℤ)).natAbs.Prime := by
  exact prime_from_table 241 17 130040455502022144850071352126349600657
    [(1, 240), (17, 130040455502022144850071352126349600657)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_242 (hp : Nat.Prime 241) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (242 : ℤ)).natAbs.Prime := by
  exact prime_from_table 242 1 241
    [(1, 241)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_243 (hp : Nat.Prime 18739277038825823128863025759546687793783083153768551666991681990309500679362357626267262998347958714834919777547467677932547065232824915206533458047445913721787844617626160365555267462593237999235573413074988391334690952823620362488915251975909859182543104712900847683845212717068550001) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (243 : ℤ)).natAbs.Prime := by
  exact prime_from_table 243 175 18739277038825823128863025759546687793783083153768551666991681990309500679362357626267262998347958714834919777547467677932547065232824915206533458047445913721787844617626160365555267462593237999235573413074988391334690952823620362488915251975909859182543104712900847683845212717068550001
    [(1, 242), (5, 3501192601), (7, 206741921896693), (25, 515377520732619597824175205372728649394603763001), (35, 1789615195801669210854407872724933328288572483790155790001), (175, 18739277038825823128863025759546687793783083153768551666991681990309500679362357626267262998347958714834919777547467677932547065232824915206533458047445913721787844617626160365555267462593237999235573413074988391334690952823620362488915251975909859182543104712900847683845212717068550001)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_244 (hp : Nat.Prime 3544475761) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (244 : ℤ)).natAbs.Prime := by
  exact prime_from_table 244 12 3544475761
    [(1, 243), (2, 245), (3, 59781), (4, 59537), (6, 59293), (12, 3544475761)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_245 (hp : Nat.Prime 60271) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (245 : ℤ)).natAbs.Prime := by
  exact prime_from_table 245 3 60271
    [(1, 244), (3, 60271)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_246 (hp : Nat.Prime 60763) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (246 : ℤ)).natAbs.Prime := by
  exact prime_from_table 246 3 60763
    [(1, 245), (3, 60763)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_247 (hp : Nat.Prime 60763) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (247 : ℤ)).natAbs.Prime := by
  exact prime_from_table 247 6 60763
    [(1, 246), (2, 248), (3, 61257), (6, 60763)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_248 (hp : Nat.Prime 3782742017) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (248 : ℤ)).natAbs.Prime := by
  exact prime_from_table 248 8 3782742017
    [(1, 247), (2, 249), (4, 61505), (8, 3782742017)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_249 (hp : Nat.Prime 3859624501) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (249 : ℤ)).natAbs.Prime := by
  exact prime_from_table 249 5 3859624501
    [(1, 248), (5, 3859624501)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_250 (hp : Nat.Prime 251) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (250 : ℤ)).natAbs.Prime := by
  exact prime_from_table 250 2 251
    [(1, 249), (2, 251)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_251 (hp : Nat.Prime 251059142817757) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (251 : ℤ)).natAbs.Prime := by
  exact prime_from_table 251 7 251059142817757
    [(1, 250), (7, 251059142817757)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_252 (hp : Nat.Prime 251) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (252 : ℤ)).natAbs.Prime := by
  exact prime_from_table 252 1 251
    [(1, 251)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_253 (hp : Nat.Prime 4081021561) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (253 : ℤ)).natAbs.Prime := by
  exact prime_from_table 253 10 4081021561
    [(1, 252), (2, 254), (5, 4113410621), (10, 4081021561)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_254 (hp : Nat.Prime 4178766091) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (254 : ℤ)).natAbs.Prime := by
  exact prime_from_table 254 5 4178766091
    [(1, 253), (5, 4178766091)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_255 (hp : Nat.Prime 4244897281) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (255 : ℤ)).natAbs.Prime := by
  exact prime_from_table 255 5 4244897281
    [(1, 254), (5, 4244897281)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_256 (hp : Nat.Prime 257) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (256 : ℤ)).natAbs.Prime := by
  exact prime_from_table 256 2 257
    [(1, 255), (2, 257)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_257 (hp : Nat.Prime 4345561601) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (257 : ℤ)).natAbs.Prime := by
  exact prime_from_table 257 10 4345561601
    [(1, 256), (2, 258), (5, 4379511301), (10, 4345561601)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_258 (hp : Nat.Prime 257) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (258 : ℤ)).natAbs.Prime := by
  exact prime_from_table 258 1 257
    [(1, 257)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_259 (hp : Nat.Prime 20248745063943374161) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (259 : ℤ)).natAbs.Prime := by
  exact prime_from_table 259 24 20248745063943374161
    [(1, 258), (2, 260), (3, 67341), (4, 67082), (6, 66823), (8, 4499860562), (12, 4499793481), (24, 20248745063943374161)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_260 (hp : Nat.Prime 67601) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (260 : ℤ)).natAbs.Prime := by
  exact prime_from_table 260 4 67601
    [(1, 259), (2, 261), (4, 67601)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_261 (hp : Nat.Prime 4640402521) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (261 : ℤ)).natAbs.Prime := by
  exact prime_from_table 261 12 4640402521
    [(1, 260), (2, 262), (3, 68383), (4, 68122), (6, 67861), (12, 4640402521)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_262 (hp : Nat.Prime 263) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (262 : ℤ)).natAbs.Prime := by
  exact prime_from_table 262 2 263
    [(1, 261), (2, 263)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_263 (hp : Nat.Prime 4802611441) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (263 : ℤ)).natAbs.Prime := by
  exact prime_from_table 263 5 4802611441
    [(1, 262), (5, 4802611441)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_264 (hp : Nat.Prime 263) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (264 : ℤ)).natAbs.Prime := by
  exact prime_from_table 264 1 263
    [(1, 263)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_265 (hp : Nat.Prime 4950230741) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (265 : ℤ)).natAbs.Prime := by
  exact prime_from_table 265 5 4950230741
    [(1, 264), (5, 4950230741)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_266 (hp : Nat.Prime 71023) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (266 : ℤ)).natAbs.Prime := by
  exact prime_from_table 266 3 71023
    [(1, 265), (3, 71023)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_267 (hp : Nat.Prime 71023) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (267 : ℤ)).natAbs.Prime := by
  exact prime_from_table 267 6 71023
    [(1, 266), (2, 268), (3, 71557), (6, 71023)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_268 (hp : Nat.Prime 269) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (268 : ℤ)).natAbs.Prime := by
  exact prime_from_table 268 2 269
    [(1, 267), (2, 269)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_269 (hp : Nat.Prime 378890487846991) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (269 : ℤ)).natAbs.Prime := by
  exact prime_from_table 269 9 378890487846991
    [(1, 268), (3, 72631), (9, 378890487846991)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_270 (hp : Nat.Prime 269) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (270 : ℤ)).natAbs.Prime := by
  exact prime_from_table 270 1 269
    [(1, 269)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_271 (hp : Nat.Prime 396109924202611) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (271 : ℤ)).natAbs.Prime := by
  exact prime_from_table 271 18 396109924202611
    [(1, 270), (2, 272), (3, 73713), (6, 73171), (9, 396109964007633), (18, 396109924202611)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_272 (hp : Nat.Prime 271) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (272 : ℤ)).natAbs.Prime := by
  exact prime_from_table 272 1 271
    [(1, 271)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_273 (hp : Nat.Prime 74257) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (273 : ℤ)).natAbs.Prime := by
  exact prime_from_table 273 6 74257
    [(1, 272), (2, 274), (3, 74803), (6, 74257)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_274 (hp : Nat.Prime 5657051951) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (274 : ℤ)).natAbs.Prime := by
  exact prime_from_table 274 5 5657051951
    [(1, 273), (5, 5657051951)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_275 (hp : Nat.Prime 5740013401) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (275 : ℤ)).natAbs.Prime := by
  exact prime_from_table 275 5 5740013401
    [(1, 274), (5, 5740013401)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_276 (hp : Nat.Prime 277) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (276 : ℤ)).natAbs.Prime := by
  exact prime_from_table 276 2 277
    [(1, 275), (2, 277)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_277 (hp : Nat.Prime 5908670381) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (277 : ℤ)).natAbs.Prime := by
  exact prime_from_table 277 5 5908670381
    [(1, 276), (5, 5908670381)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_278 (hp : Nat.Prime 277) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (278 : ℤ)).natAbs.Prime := by
  exact prime_from_table 278 1 277
    [(1, 277)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_279 (hp : Nat.Prime 78121) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (279 : ℤ)).natAbs.Prime := by
  exact prime_from_table 279 3 78121
    [(1, 278), (3, 78121)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_280 (hp : Nat.Prime 281) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (280 : ℤ)).natAbs.Prime := by
  exact prime_from_table 280 2 281
    [(1, 279), (2, 281)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_281 (hp : Nat.Prime 490563386242441) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (281 : ℤ)).natAbs.Prime := by
  exact prime_from_table 281 14 490563386242441
    [(1, 280), (2, 282), (7, 494067410429887), (14, 490563386242441)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_282 (hp : Nat.Prime 281) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (282 : ℤ)).natAbs.Prime := by
  exact prime_from_table 282 1 281
    [(1, 281)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_283 (hp : Nat.Prime 40997198072299574641) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (283 : ℤ)).natAbs.Prime := by
  exact prime_from_table 283 15 40997198072299574641
    [(1, 282), (3, 80373), (5, 6436993481), (15, 40997198072299574641)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_284 (hp : Nat.Prime 283) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (284 : ℤ)).natAbs.Prime := by
  exact prime_from_table 284 1 283
    [(1, 283)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_285 (hp : Nat.Prime 6620731261) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (285 : ℤ)).natAbs.Prime := by
  exact prime_from_table 285 5 6620731261
    [(1, 284), (5, 6620731261)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_286 (hp : Nat.Prime 6667273471) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (286 : ℤ)).natAbs.Prime := by
  exact prime_from_table 286 10 6667273471
    [(1, 285), (2, 287), (5, 6714061355), (10, 6667273471)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_287 (hp : Nat.Prime 82657) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (287 : ℤ)).natAbs.Prime := by
  exact prime_from_table 287 3 82657
    [(1, 286), (3, 82657)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_288 (hp : Nat.Prime 83233) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (288 : ℤ)).natAbs.Prime := by
  exact prime_from_table 288 3 83233
    [(1, 287), (3, 83233)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_289 (hp : Nat.Prime 83233) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (289 : ℤ)).natAbs.Prime := by
  exact prime_from_table 289 6 83233
    [(1, 288), (2, 290), (3, 83811), (6, 83233)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_290 (hp : Nat.Prime 84391) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (290 : ℤ)).natAbs.Prime := by
  exact prime_from_table 290 3 84391
    [(1, 289), (3, 84391)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_291 (hp : Nat.Prime 84391) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (291 : ℤ)).natAbs.Prime := by
  exact prime_from_table 291 6 84391
    [(1, 290), (2, 292), (3, 84973), (6, 84391)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_292 (hp : Nat.Prime 293) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (292 : ℤ)).natAbs.Prime := by
  exact prime_from_table 292 2 293
    [(1, 291), (2, 293)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_293 (hp : Nat.Prime 86143) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (293 : ℤ)).natAbs.Prime := by
  exact prime_from_table 293 3 86143
    [(1, 292), (3, 86143)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_294 (hp : Nat.Prime 293) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (294 : ℤ)).natAbs.Prime := by
  exact prime_from_table 294 1 293
    [(1, 293)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_295 (hp : Nat.Prime 3300858755870761330802332018946952560321) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (295 : ℤ)).natAbs.Prime := by
  exact prime_from_table 295 17 3300858755870761330802332018946952560321
    [(1, 294), (17, 3300858755870761330802332018946952560321)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_296 (hp : Nat.Prime 7676563457) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (296 : ℤ)).natAbs.Prime := by
  exact prime_from_table 296 8 7676563457
    [(1, 295), (2, 297), (4, 87617), (8, 7676563457)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_297 (hp : Nat.Prime 7754717521) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (297 : ℤ)).natAbs.Prime := by
  exact prime_from_table 297 10 7754717521
    [(1, 296), (2, 298), (5, 7807114261), (10, 7754717521)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_298 (hp : Nat.Prime 697979488493827) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (298 : ℤ)).natAbs.Prime := by
  exact prime_from_table 298 14 697979488493827
    [(1, 297), (2, 299), (7, 702679687069543), (14, 697979488493827)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_299 (hp : Nat.Prime 714540988079101) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (299 : ℤ)).natAbs.Prime := by
  exact prime_from_table 299 9 714540988079101
    [(1, 298), (3, 89701), (9, 714540988079101)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

private theorem row_300 (hp : Nat.Prime 90001) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (300 : ℤ)).natAbs.Prime := by
  exact prime_from_table 300 4 90001
    [(1, 299), (2, 301), (4, 90001)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hp

end Cyclo117545

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_OeisA117545_conjecture_R1.H1 := by
  intro n hn hi
  interval_cases n
  · exact Cyclo117545.row_1 Cyclo117545.prime_2
  · exact Cyclo117545.row_2 Cyclo117545.prime_3
  · exact Cyclo117545.row_3 Cyclo117545.prime_2
  · exact Cyclo117545.row_4 Cyclo117545.prime_3
  · exact Cyclo117545.row_5 Cyclo117545.prime_31
  · exact Cyclo117545.row_6 Cyclo117545.prime_5
  · exact Cyclo117545.row_7 Cyclo117545.prime_2801
  · exact Cyclo117545.row_8 Cyclo117545.prime_7
  · exact Cyclo117545.row_9 Cyclo117545.prime_73
  · exact Cyclo117545.row_10 Cyclo117545.prime_11
  · exact Cyclo117545.row_11 Cyclo117545.prime_1772893
  · exact Cyclo117545.row_12 Cyclo117545.prime_11
  · exact Cyclo117545.row_13 Cyclo117545.prime_30941
  · exact Cyclo117545.row_14 Cyclo117545.prime_13
  · exact Cyclo117545.row_15 Cyclo117545.prime_241
  · exact Cyclo117545.row_16 Cyclo117545.prime_17
  · exact Cyclo117545.row_17 Cyclo117545.prime_307
  · exact Cyclo117545.row_18 Cyclo117545.prime_17
  · exact Cyclo117545.row_19 Cyclo117545.prime_109912203092239643840221
  · exact Cyclo117545.row_20 Cyclo117545.prime_19
  · exact Cyclo117545.row_21 Cyclo117545.prime_463
  · exact Cyclo117545.row_22 Cyclo117545.prime_23
  · exact Cyclo117545.row_23 Cyclo117545.prime_292561
  · exact Cyclo117545.row_24 Cyclo117545.prime_23
  · exact Cyclo117545.row_25 Cyclo117545.prime_601
  · exact Cyclo117545.row_26 Cyclo117545.prime_677
  · exact Cyclo117545.row_27 Cyclo117545.prime_757
  · exact Cyclo117545.row_28 Cyclo117545.prime_29
  · exact Cyclo117545.row_29 Cyclo117545.prime_732541
  · exact Cyclo117545.row_30 Cyclo117545.prime_29
  · exact Cyclo117545.row_31 Cyclo117545.prime_917087137
  · exact Cyclo117545.row_32 Cyclo117545.prime_31
  · exact Cyclo117545.row_33 Cyclo117545.prime_1123
  · exact Cyclo117545.row_34 Cyclo117545.prime_1123
  · exact Cyclo117545.row_35 Cyclo117545.prime_3282747916283682841
  · exact Cyclo117545.row_36 Cyclo117545.prime_37
  · exact Cyclo117545.row_37 Cyclo117545.prime_1824841
  · exact Cyclo117545.row_38 Cyclo117545.prime_37
  · exact Cyclo117545.row_39 Cyclo117545.prime_1483
  · exact Cyclo117545.row_40 Cyclo117545.prime_41
  · exact Cyclo117545.row_41 Cyclo117545.prime_1723
  · exact Cyclo117545.row_42 Cyclo117545.prime_41
  · exact Cyclo117545.row_43 Cyclo117545.prime_3500201
  · exact Cyclo117545.row_44 Cyclo117545.prime_43
  · exact Cyclo117545.row_45 Cyclo117545.prime_585578449280908796570517800071
  · exact Cyclo117545.row_46 Cyclo117545.prime_47
  · exact Cyclo117545.row_47 Cyclo117545.prime_4778021
  · exact Cyclo117545.row_48 Cyclo117545.prime_47
  · exact Cyclo117545.row_49 Cyclo117545.prime_13564461457
  · exact Cyclo117545.row_50 Cyclo117545.prime_2551
  · exact Cyclo117545.row_51 Cyclo117545.prime_2551
  · exact Cyclo117545.row_52 Cyclo117545.prime_53
  · exact Cyclo117545.row_53 Cyclo117545.prime_178250690949465223
  · exact Cyclo117545.row_54 Cyclo117545.prime_53
  · exact Cyclo117545.row_55 Cyclo117545.prime_2971
  · exact Cyclo117545.row_56 Cyclo117545.prime_3137
  · exact Cyclo117545.row_57 Cyclo117545.prime_3307
  · exact Cyclo117545.row_58 Cyclo117545.prime_59
  · exact Cyclo117545.row_59 Cyclo117545.prime_3541
  · exact Cyclo117545.row_60 Cyclo117545.prime_59
  · exact Cyclo117545.row_61 Cyclo117545.prime_52379047267
  · exact Cyclo117545.row_62 Cyclo117545.prime_61
  · exact Cyclo117545.row_63 Cyclo117545.prime_16007041
  · exact Cyclo117545.row_64 Cyclo117545.prime_39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721
  · exact Cyclo117545.row_65 Cyclo117545.prime_17846401
  · exact Cyclo117545.row_66 Cyclo117545.prime_67
  · exact Cyclo117545.row_67 Cyclo117545.prime_4423
  · exact Cyclo117545.row_68 Cyclo117545.prime_67
  · exact Cyclo117545.row_69 Cyclo117545.prime_4831
  · exact Cyclo117545.row_70 Cyclo117545.prime_71
  · exact Cyclo117545.row_71 Cyclo117545.prime_5113
  · exact Cyclo117545.row_72 Cyclo117545.prime_71
  · exact Cyclo117545.row_73 Cyclo117545.prime_28792661
  · exact Cyclo117545.row_74 Cyclo117545.prime_73
  · exact Cyclo117545.row_75 Cyclo117545.prime_5701
  · exact Cyclo117545.row_76 Cyclo117545.prime_5701
  · exact Cyclo117545.row_77 Cyclo117545.prime_6007
  · exact Cyclo117545.row_78 Cyclo117545.prime_79
  · exact Cyclo117545.row_79 Cyclo117545.prime_39449441
  · exact Cyclo117545.row_80 Cyclo117545.prime_79
  · exact Cyclo117545.row_81 Cyclo117545.prime_6481
  · exact Cyclo117545.row_82 Cyclo117545.prime_83
  · exact Cyclo117545.row_83 Cyclo117545.prime_48037081
  · exact Cyclo117545.row_84 Cyclo117545.prime_83
  · exact Cyclo117545.row_85 Cyclo117545.prime_52822061
  · exact Cyclo117545.row_86 Cyclo117545.prime_22390512687494871811
  · exact Cyclo117545.row_87 Cyclo117545.prime_438668366137
  · exact Cyclo117545.row_88 Cyclo117545.prime_89
  · exact Cyclo117545.row_89 Cyclo117545.prime_8011
  · exact Cyclo117545.row_90 Cyclo117545.prime_89
  · exact Cyclo117545.row_91 Cyclo117545.prime_8191
  · exact Cyclo117545.row_92 Cyclo117545.prime_71630833
  · exact Cyclo117545.row_93 Cyclo117545.prime_654022685443
  · exact Cyclo117545.row_94 Cyclo117545.prime_8837
  · exact Cyclo117545.row_95 Cyclo117545.prime_742912017121
  · exact Cyclo117545.row_96 Cyclo117545.prime_97
  · exact Cyclo117545.row_97 Cyclo117545.prime_62065212901958868055012327674641
  · exact Cyclo117545.row_98 Cyclo117545.prime_97
  · exact Cyclo117545.row_99 Cyclo117545.prime_9901
  · exact Cyclo117545.row_100 Cyclo117545.prime_101
  · exact Cyclo117545.row_101 Cyclo117545.prime_10303
  · exact Cyclo117545.row_102 Cyclo117545.prime_101
  · exact Cyclo117545.row_103 Cyclo117545.prime_1719123581448138027562643544243028633
  · exact Cyclo117545.row_104 Cyclo117545.prime_103
  · exact Cyclo117545.row_105 Cyclo117545.prime_11131
  · exact Cyclo117545.row_106 Cyclo117545.prime_107
  · exact Cyclo117545.row_107 Cyclo117545.prime_298001434996696772340986314384801
  · exact Cyclo117545.row_108 Cyclo117545.prime_107
  · exact Cyclo117545.row_109 Cyclo117545.prime_141146281
  · exact Cyclo117545.row_110 Cyclo117545.prime_109
  · exact Cyclo117545.row_111 Cyclo117545.prime_12433
  · exact Cyclo117545.row_112 Cyclo117545.prime_113
  · exact Cyclo117545.row_113 Cyclo117545.prime_1484520425576434196455942238665054573307722183
  · exact Cyclo117545.row_114 Cyclo117545.prime_113
  · exact Cyclo117545.row_115 Cyclo117545.prime_2333350772341
  · exact Cyclo117545.row_116 Cyclo117545.prime_13457
  · exact Cyclo117545.row_117 Cyclo117545.prime_13807
  · exact Cyclo117545.row_118 Cyclo117545.prime_195534851
  · exact Cyclo117545.row_119 Cyclo117545.prime_14281
  · exact Cyclo117545.row_120 Cyclo117545.prime_14401
  · exact Cyclo117545.row_121 Cyclo117545.prime_212601841
  · exact Cyclo117545.row_122 Cyclo117545.prime_223364311
  · exact Cyclo117545.row_123 Cyclo117545.prime_51963194757316081
  · exact Cyclo117545.row_124 Cyclo117545.prime_15377
  · exact Cyclo117545.row_125 Cyclo117545.prime_60081451169922001
  · exact Cyclo117545.row_126 Cyclo117545.prime_127
  · exact Cyclo117545.row_127 Cyclo117545.prime_262209281
  · exact Cyclo117545.row_128 Cyclo117545.prime_127
  · exact Cyclo117545.row_129 Cyclo117545.prime_279086341
  · exact Cyclo117545.row_130 Cyclo117545.prime_131
  · exact Cyclo117545.row_131 Cyclo117545.prime_17293
  · exact Cyclo117545.row_132 Cyclo117545.prime_131
  · exact Cyclo117545.row_133 Cyclo117545.prime_310565641
  · exact Cyclo117545.row_134 Cyclo117545.prime_17957
  · exact Cyclo117545.row_135 Cyclo117545.prime_329708341
  · exact Cyclo117545.row_136 Cyclo117545.prime_137
  · exact Cyclo117545.row_137 Cyclo117545.prime_2346320474383711003267
  · exact Cyclo117545.row_138 Cyclo117545.prime_137
  · exact Cyclo117545.row_139 Cyclo117545.prime_19183
  · exact Cyclo117545.row_140 Cyclo117545.prime_139
  · exact Cyclo117545.row_141 Cyclo117545.prime_20023
  · exact Cyclo117545.row_142 Cyclo117545.prime_20023
  · exact Cyclo117545.row_143 Cyclo117545.prime_20593
  · exact Cyclo117545.row_144 Cyclo117545.prime_20593
  · exact Cyclo117545.row_145 Cyclo117545.prime_445120421
  · exact Cyclo117545.row_146 Cyclo117545.prime_21317
  · exact Cyclo117545.row_147 Cyclo117545.prime_21757
  · exact Cyclo117545.row_148 Cyclo117545.prime_149
  · exact Cyclo117545.row_149 Cyclo117545.prime_11016462577051
  · exact Cyclo117545.row_150 Cyclo117545.prime_149
  · exact Cyclo117545.row_151 Cyclo117545.prime_22651
  · exact Cyclo117545.row_152 Cyclo117545.prime_151
  · exact Cyclo117545.row_153 Cyclo117545.prime_23563
  · exact Cyclo117545.row_154 Cyclo117545.prime_566124791
  · exact Cyclo117545.row_155 Cyclo117545.prime_24181
  · exact Cyclo117545.row_156 Cyclo117545.prime_157
  · exact Cyclo117545.row_157 Cyclo117545.prime_603727801
  · exact Cyclo117545.row_158 Cyclo117545.prime_157
  · exact Cyclo117545.row_159 Cyclo117545.prime_16157823282721
  · exact Cyclo117545.row_160 Cyclo117545.prime_25601
  · exact Cyclo117545.row_161 Cyclo117545.prime_26083
  · exact Cyclo117545.row_162 Cyclo117545.prime_163
  · exact Cyclo117545.row_163 Cyclo117545.prime_26407
  · exact Cyclo117545.row_164 Cyclo117545.prime_163
  · exact Cyclo117545.row_165 Cyclo117545.prime_745720141
  · exact Cyclo117545.row_166 Cyclo117545.prime_167
  · exact Cyclo117545.row_167 Cyclo117545.prime_28057
  · exact Cyclo117545.row_168 Cyclo117545.prime_167
  · exact Cyclo117545.row_169 Cyclo117545.prime_28393
  · exact Cyclo117545.row_170 Cyclo117545.prime_28901
  · exact Cyclo117545.row_171 Cyclo117545.prime_25002115044733
  · exact Cyclo117545.row_172 Cyclo117545.prime_173
  · exact Cyclo117545.row_173 Cyclo117545.prime_30103
  · exact Cyclo117545.row_174 Cyclo117545.prime_173
  · exact Cyclo117545.row_175 Cyclo117545.prime_943280801
  · exact Cyclo117545.row_176 Cyclo117545.prime_31153
  · exact Cyclo117545.row_177 Cyclo117545.prime_987082981
  · exact Cyclo117545.row_178 Cyclo117545.prime_179
  · exact Cyclo117545.row_179 Cyclo117545.prime_35792133474583554973841412894654212574781
  · exact Cyclo117545.row_180 Cyclo117545.prime_179
  · exact Cyclo117545.row_181 Cyclo117545.prime_1334330052880007782765169510725896497
  · exact Cyclo117545.row_182 Cyclo117545.prime_181
  · exact Cyclo117545.row_183 Cyclo117545.prime_1121479633
  · exact Cyclo117545.row_184 Cyclo117545.prime_33857
  · exact Cyclo117545.row_185 Cyclo117545.prime_1171316401
  · exact Cyclo117545.row_186 Cyclo117545.prime_41631195371767
  · exact Cyclo117545.row_187 Cyclo117545.prime_1487319446744617201
  · exact Cyclo117545.row_188 Cyclo117545.prime_35533
  · exact Cyclo117545.row_189 Cyclo117545.prime_35911
  · exact Cyclo117545.row_190 Cyclo117545.prime_191
  · exact Cyclo117545.row_191 Cyclo117545.prime_48551233240513
  · exact Cyclo117545.row_192 Cyclo117545.prime_191
  · exact Cyclo117545.row_193 Cyclo117545.prime_1394714501
  · exact Cyclo117545.row_194 Cyclo117545.prime_193
  · exact Cyclo117545.row_195 Cyclo117545.prime_37831
  · exact Cyclo117545.row_196 Cyclo117545.prime_197
  · exact Cyclo117545.row_197 Cyclo117545.prime_3416516508195339882861023497
  · exact Cyclo117545.row_198 Cyclo117545.prime_197
  · exact Cyclo117545.row_199 Cyclo117545.prime_2459374189984879201
  · exact Cyclo117545.row_200 Cyclo117545.prime_199
  · exact Cyclo117545.row_201 Cyclo117545.prime_286766907934000005344533511826140260681801
  · exact Cyclo117545.row_202 Cyclo117545.prime_2758390168567407151
  · exact Cyclo117545.row_203 Cyclo117545.prime_41413
  · exact Cyclo117545.row_204 Cyclo117545.prime_41617
  · exact Cyclo117545.row_205 Cyclo117545.prime_410859366928250477230827859837494644464231
  · exact Cyclo117545.row_206 Cyclo117545.prime_42643
  · exact Cyclo117545.row_207 Cyclo117545.prime_42643
  · exact Cyclo117545.row_208 Cyclo117545.prime_1880816081
  · exact Cyclo117545.row_209 Cyclo117545.prime_43891
  · exact Cyclo117545.row_210 Cyclo117545.prime_211
  · exact Cyclo117545.row_211 Cyclo117545.prime_940505571158596006257530063034978910788595220007870645492148835077555475806265484532464928241
  · exact Cyclo117545.row_212 Cyclo117545.prime_211
  · exact Cyclo117545.row_213 Cyclo117545.prime_4236788916445091761
  · exact Cyclo117545.row_214 Cyclo117545.prime_9268083170677055675093747311
  · exact Cyclo117545.row_215 Cyclo117545.prime_46441
  · exact Cyclo117545.row_216 Cyclo117545.prime_46441
  · exact Cyclo117545.row_217 Cyclo117545.prime_4894089763731084001
  · exact Cyclo117545.row_218 Cyclo117545.prime_47743
  · exact Cyclo117545.row_219 Cyclo117545.prime_47743
  · exact Cyclo117545.row_220 Cyclo117545.prime_113897620456621
  · exact Cyclo117545.row_221 Cyclo117545.prime_117037014538627
  · exact Cyclo117545.row_222 Cyclo117545.prime_223
  · exact Cyclo117545.row_223 Cyclo117545.prime_2461933381
  · exact Cyclo117545.row_224 Cyclo117545.prime_223
  · exact Cyclo117545.row_225 Cyclo117545.prime_2562840001
  · exact Cyclo117545.row_226 Cyclo117545.prime_227
  · exact Cyclo117545.row_227 Cyclo117545.prime_2666986681
  · exact Cyclo117545.row_228 Cyclo117545.prime_227
  · exact Cyclo117545.row_229 Cyclo117545.prime_398341412240537151131351
  · exact Cyclo117545.row_230 Cyclo117545.prime_229
  · exact Cyclo117545.row_231 Cyclo117545.prime_53593
  · exact Cyclo117545.row_232 Cyclo117545.prime_233
  · exact Cyclo117545.row_233 Cyclo117545.prime_8649270237608151841
  · exact Cyclo117545.row_234 Cyclo117545.prime_233
  · exact Cyclo117545.row_235 Cyclo117545.prime_169145005496461
  · exact Cyclo117545.row_236 Cyclo117545.prime_55933
  · exact Cyclo117545.row_237 Cyclo117545.prime_55933
  · exact Cyclo117545.row_238 Cyclo117545.prime_239
  · exact Cyclo117545.row_239 Cyclo117545.prime_3276517921
  · exact Cyclo117545.row_240 Cyclo117545.prime_239
  · exact Cyclo117545.row_241 Cyclo117545.prime_130040455502022144850071352126349600657
  · exact Cyclo117545.row_242 Cyclo117545.prime_241
  · exact Cyclo117545.row_243 Cyclo117545.prime_18739277038825823128863025759546687793783083153768551666991681990309500679362357626267262998347958714834919777547467677932547065232824915206533458047445913721787844617626160365555267462593237999235573413074988391334690952823620362488915251975909859182543104712900847683845212717068550001
  · exact Cyclo117545.row_244 Cyclo117545.prime_3544475761
  · exact Cyclo117545.row_245 Cyclo117545.prime_60271
  · exact Cyclo117545.row_246 Cyclo117545.prime_60763
  · exact Cyclo117545.row_247 Cyclo117545.prime_60763
  · exact Cyclo117545.row_248 Cyclo117545.prime_3782742017
  · exact Cyclo117545.row_249 Cyclo117545.prime_3859624501
  · exact Cyclo117545.row_250 Cyclo117545.prime_251
  · exact Cyclo117545.row_251 Cyclo117545.prime_251059142817757
  · exact Cyclo117545.row_252 Cyclo117545.prime_251
  · exact Cyclo117545.row_253 Cyclo117545.prime_4081021561
  · exact Cyclo117545.row_254 Cyclo117545.prime_4178766091
  · exact Cyclo117545.row_255 Cyclo117545.prime_4244897281
  · exact Cyclo117545.row_256 Cyclo117545.prime_257
  · exact Cyclo117545.row_257 Cyclo117545.prime_4345561601
  · exact Cyclo117545.row_258 Cyclo117545.prime_257
  · exact Cyclo117545.row_259 Cyclo117545.prime_20248745063943374161
  · exact Cyclo117545.row_260 Cyclo117545.prime_67601
  · exact Cyclo117545.row_261 Cyclo117545.prime_4640402521
  · exact Cyclo117545.row_262 Cyclo117545.prime_263
  · exact Cyclo117545.row_263 Cyclo117545.prime_4802611441
  · exact Cyclo117545.row_264 Cyclo117545.prime_263
  · exact Cyclo117545.row_265 Cyclo117545.prime_4950230741
  · exact Cyclo117545.row_266 Cyclo117545.prime_71023
  · exact Cyclo117545.row_267 Cyclo117545.prime_71023
  · exact Cyclo117545.row_268 Cyclo117545.prime_269
  · exact Cyclo117545.row_269 Cyclo117545.prime_378890487846991
  · exact Cyclo117545.row_270 Cyclo117545.prime_269
  · exact Cyclo117545.row_271 Cyclo117545.prime_396109924202611
  · exact Cyclo117545.row_272 Cyclo117545.prime_271
  · exact Cyclo117545.row_273 Cyclo117545.prime_74257
  · exact Cyclo117545.row_274 Cyclo117545.prime_5657051951
  · exact Cyclo117545.row_275 Cyclo117545.prime_5740013401
  · exact Cyclo117545.row_276 Cyclo117545.prime_277
  · exact Cyclo117545.row_277 Cyclo117545.prime_5908670381
  · exact Cyclo117545.row_278 Cyclo117545.prime_277
  · exact Cyclo117545.row_279 Cyclo117545.prime_78121
  · exact Cyclo117545.row_280 Cyclo117545.prime_281
  · exact Cyclo117545.row_281 Cyclo117545.prime_490563386242441
  · exact Cyclo117545.row_282 Cyclo117545.prime_281
  · exact Cyclo117545.row_283 Cyclo117545.prime_40997198072299574641
  · exact Cyclo117545.row_284 Cyclo117545.prime_283
  · exact Cyclo117545.row_285 Cyclo117545.prime_6620731261
  · exact Cyclo117545.row_286 Cyclo117545.prime_6667273471
  · exact Cyclo117545.row_287 Cyclo117545.prime_82657
  · exact Cyclo117545.row_288 Cyclo117545.prime_83233
  · exact Cyclo117545.row_289 Cyclo117545.prime_83233
  · exact Cyclo117545.row_290 Cyclo117545.prime_84391
  · exact Cyclo117545.row_291 Cyclo117545.prime_84391
  · exact Cyclo117545.row_292 Cyclo117545.prime_293
  · exact Cyclo117545.row_293 Cyclo117545.prime_86143
  · exact Cyclo117545.row_294 Cyclo117545.prime_293
  · exact Cyclo117545.row_295 Cyclo117545.prime_3300858755870761330802332018946952560321
  · exact Cyclo117545.row_296 Cyclo117545.prime_7676563457
  · exact Cyclo117545.row_297 Cyclo117545.prime_7754717521
  · exact Cyclo117545.row_298 Cyclo117545.prime_697979488493827
  · exact Cyclo117545.row_299 Cyclo117545.prime_714540988079101
  · exact Cyclo117545.row_300 Cyclo117545.prime_90001
