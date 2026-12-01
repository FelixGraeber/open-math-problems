import Mathlib

/-!
# Random sets of points and hyperplanes in high dimensions

Source: https://mathoverflow.net/questions/383289 (Penelope Benenati)
Credit: @FelixGraeber. Joseph O'Rourke and Yury suggested the first-coordinate
projection in the original discussion. The dimension is k+1. The probability
averages both the sample and one independent offset, as in the question.
-/

namespace OMA.S_mo_383289
open MeasureTheory Set Filter
open scoped Topology ENNReal

abbrev Space (k : ℕ) := ℝ × EuclideanSpace ℝ (Fin k)

def unitBall (k : ℕ) : Set (Space k) := {x | x.1^2 + ‖x.2‖^2 ≤ 1}

noncomputable def ballLaw (k : ℕ) : Measure (Space k) :=
  let μ := (volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin k)))
  (μ (unitBall k))⁻¹ • μ.restrict (unitBall k)

noncomputable def reject (k n : ℕ) : ℝ :=
  let offset := (2 : ℝ≥0∞)⁻¹ • (volume : Measure ℝ).restrict (Icc (-1 : ℝ) 1)
  let sample := Measure.pi (fun _ : Fin n => ballLaw k)
  (offset.prod sample).real {p | Disjoint (convexHull ℝ (range p.2)) {x : Space k | x.1 = p.1}}

noncomputable def cdf (k : ℕ) (t : ℝ) : ℝ :=
  let w := fun x : ℝ => (Real.sqrt (1-x^2))^k
  1/2 + (∫ x in (0:ℝ)..t, w x) / (2 * ∫ x in (0:ℝ)..1, w x)

noncomputable def leastSample (k : ℕ) (p : ℝ) : ℕ :=
  sInf {n : ℕ | 0 < n ∧ reject k n ≤ p}

/-- The exact probability gives a criterion for every target p(n). The floor
is attained in dimension one and rules out 1/n for every n>1. The finite
bound holds also for moving targets. The final clause identifies the sharp
exponential rate of the least sample size for every fixed target in (0,1). -/
theorem main :
    (∀ k n : ℕ, 0 < n → reject k n =
      ∫ t in (0:ℝ)..1, (cdf k t)^n + (1-cdf k t)^n) ∧
    (∀ k n : ℕ, 0 < n → 2/((n:ℝ)+1) ≤ reject k n) ∧
    (∀ n : ℕ, 0 < n → reject 0 n = 2/((n:ℝ)+1)) ∧
    (∀ k n : ℕ, 1 < n → 1/(n:ℝ) < reject k n) ∧
    (∀ (k n : ℕ) (b p : ℝ), 0 < n → b ∈ Icc 0 1 → reject k n ≤ p →
      2*(1-b-p) ≤ (n:ℝ)*((k:ℝ)+1)*(1-b)^2*(Real.sqrt (1-b^2))^k) ∧
    (∀ p : ℝ, p ∈ Ioo 0 1 →
      (∀ k : ℕ, 0 < leastSample k p ∧ reject k (leastSample k p) ≤ p) ∧
      Tendsto (fun k : ℕ => Real.log (leastSample k p : ℝ) / ((k:ℝ)+1))
        atTop (𝓝 (-(1/2) * Real.log (2*p-p^2)))) := by
  sorry

end OMA.S_mo_383289
