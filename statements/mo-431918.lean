import Mathlib

/-!
# No uniform exponential decorrelation for zonal harmonics in the degree

Source: Jarosław Błasiok, https://mathoverflow.net/questions/431918 .
Take two orthogonal coordinate axes, s=2, δ=1/√d, in any d≥5. The frequency
on each axis is k=4l; the total degree is 2k. A positive prefactor is allowed.
For any proposed exponential rate, all sufficiently large such degrees violate
the one-sided estimate.

The first two coordinates of uniform sphere measure in polar coordinates are
cos θ and sin θ cos φ. Their independent angle weights are sin(θ)^(d-2) and
sin(φ)^(d-3). A monic zonal polynomial is orthogonal to all lower degrees in
the first marginal. Its positive L² norm is used for both axes. Thus pairCorr
is the expectation of the product of the source's normalized zonal harmonics.
The theorem additionally proves the zonal Gegenbauer differential equation
and identifies the correlation with the stated equatorial moment.

Coordinate and Gegenbauer conventions: Dai and Xu, Spherical Harmonics,
sections 2 and 5, https://arxiv.org/abs/1304.2585 .
-/

noncomputable section
open MeasureTheory Set Polynomial
open scoped Interval
namespace OMA.S_mo_431918

def angleInt (a : ℕ) (g : ℝ → ℝ) : ℝ :=
  ∫ θ in (0:ℝ)..Real.pi, (Real.sin θ)^a * g θ

def angleMass (a : ℕ) : ℝ := angleInt a (fun _ => 1)

def angleMoment (a k : ℕ) : ℝ := angleInt a (fun θ => Real.cos θ ^ k) / angleMass a

def gramVal (a : ℕ) (p q : ℝ[X]) : ℝ :=
  angleInt a (fun θ => p.eval (Real.cos θ) * q.eval (Real.cos θ))

def isZonal (a k : ℕ) (p : ℝ[X]) : Prop :=
  p.Monic ∧ p.natDegree = k ∧ (∀ q : ℝ[X], q.degree < (k:WithBot ℕ) → gramVal a p q = 0)
    ∧ 0 < gramVal a p p

def pairCorr (d : ℕ) (p : ℝ[X]) : ℝ :=
  angleInt (d-2) (fun θ => p.eval (Real.cos θ) *
    angleInt (d-3) (fun φ => p.eval (Real.sin θ * Real.cos φ))) /
    (gramVal (d-2) p p * angleMass (d-3))


def zonalOp (a : ℕ) (p : ℝ[X]) : ℝ[X] :=
  p.derivative.derivative - X^2 * p.derivative.derivative - C ((a:ℝ)+1) * (X * p.derivative)

open Filter
def failsUniformBound : Prop :=
  ∀ (d : ℕ), 5 ≤ d → ∀ (A c : ℝ), 0 < A → 0 < c →
    ∀ᶠ l : ℕ in atTop, ∃ p : ℝ[X], isZonal (d-2) (4*l) p ∧
      zonalOp (d-2) p + C (((4*l:ℕ):ℝ)*((4*l:ℕ)+(d-2:ℕ):ℝ)) * p = 0 ∧
      pairCorr d p = angleMoment (d-3) (4*l) ∧
      A * (2 / Real.sqrt d) ^ (c * (2 * ((4*l:ℕ):ℝ))) < pairCorr d p

theorem main : failsUniformBound := by
  sorry

end OMA.S_mo_431918
