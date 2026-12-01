import Mathlib

open MeasureTheory Real Set

namespace OMA.S_mo_439204

/-- The integral in MathOverflow 439204, with the numerical parameter 0.1. -/
noncomputable def integralFunction (x : ℝ) : ℝ :=
  let c : ℝ := 1/10
  ∫ s in Ioi (0:ℝ),
    s ^ (x-1) * exp (-2*s) *
      (π*cos (π*x)*(s^(2*x)+c^2) - sin (π*x)*log s*(s^(2*x)-c^2)
        + 2*π*c*s^x) /
      (2*c*s^x*cos (π*x) + s^(2*x) + c^2)^2

/-- The given function is strictly increasing on the full open unit interval. -/
theorem main : StrictMonoOn integralFunction (Ioo 0 1) := by
  sorry

end OMA.S_mo_439204
