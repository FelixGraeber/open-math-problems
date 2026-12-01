import Mathlib

/-!
# Sharp optimal survival asymptotics for online signing of uniform circle steps

Source: https://mathoverflow.net/questions/448357
Credit: Nate River (question), Sudharsan Rajendiran (formal stochastic model,
PR #129352), Felix Graeber (sharp rate and formalization of the answer).

At time zero the runner is at the origin. Each independent random angle specifies two
opposite unit steps. The runner observes the current angle before choosing the sign,
and all earlier angles remain available. Time stops on reaching or crossing radius r.
The original asks whether the logarithm of the supremal expected exit time grows
quadratically in r. Its leading asymptotic is instead r² log r, with coefficient 1.
A single strategy, independent of the radius, attains this leading coefficient.

The definitions of the strategy, position, survival and exit times below are due to
Sudharsan Rajendiran in PR #129352. They are reproduced to preserve the exact model
used in the original statement proposal.
-/

namespace OMA.S_mo_448357

open MeasureTheory

/-- A strategy: at step `n` the sign is a measurable function of the angles `θ 0, …, θ n`. -/
structure Strategy where
  choice : (n : ℕ) → (Fin (n + 1) → ℝ) → Bool
  meas : ∀ n, Measurable (choice n)

/-- Position after `k` steps when the angles are `θ`. -/
noncomputable def pos (σ : Strategy) (θ : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | k + 1 =>
    let s : ℝ := if σ.choice k (fun i => θ i) then 1 else -1
    ((pos σ θ k).1 + s * Real.cos (θ k), (pos σ θ k).2 + s * Real.sin (θ k))

/-- The runner is still inside the open disc of radius `r` at times `0, …, t`, for the first
`t` angles `θ` (later angles are irrelevant and set to `0`). -/
def Survives (σ : Strategy) (r : ℝ) (t : ℕ) (θ : Fin t → ℝ) : Prop :=
  ∀ k ≤ t,
    (pos σ (fun j => if h : j < t then θ ⟨j, h⟩ else 0) k).1 ^ 2 +
      (pos σ (fun j => if h : j < t then θ ⟨j, h⟩ else 0) k).2 ^ 2 < r ^ 2

/-- The uniform probability measure on `[0, 2π)`. -/
noncomputable def unifAngle : Measure ℝ :=
  ENNReal.ofReal (1 / (2 * Real.pi)) • volume.restrict (Set.Ico 0 (2 * Real.pi))

/-- `E[τ] = ∑_{t ≥ 0} P(τ > t)` for the strategy `σ` in the disc of radius `r`. -/
noncomputable def expectedExit (σ : Strategy) (r : ℝ) : ENNReal :=
  ∑' t : ℕ, (Measure.pi fun _ : Fin t => unifAngle) {θ | Survives σ r t θ}

/-- The optimal expected survival time `sup_S E[τ]`. -/
noncomputable def optTime (r : ℝ) : ℝ :=
  (⨆ σ : Strategy, expectedExit σ r).toReal

/-- The normalized logarithm of the optimal expected time converges to one,
and one radius-independent admissible strategy attains the same limit. -/
theorem main :
    Filter.Tendsto (fun r : ℝ => Real.log (optTime r) / (r ^ 2 * Real.log r))
      Filter.atTop (nhds 1) ∧
    ∃ σ : Strategy, Filter.Tendsto
      (fun r : ℝ => Real.log (expectedExit σ r).toReal / (r ^ 2 * Real.log r))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mo_448357
