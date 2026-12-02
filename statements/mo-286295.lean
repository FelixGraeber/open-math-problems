import Mathlib

/-!
# Time averages of signs of Gaussian process increments

The question asks about the limit of the integral of the sign of a forward
increment along a Gaussian path. For fractional Brownian motion the hypotheses
specify its zero mean and usual covariance. A smooth additive perturbation is
allowed to depend on the same sample. For the broader class of Gaussian
processes with Hölder paths the question has a negative answer already at
time one. Here epsilon tends to zero through positive real numbers.

Source: https://mathoverflow.net/questions/286295
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ProbabilityTheory Topology Interval BoundedContinuousFunction
namespace OMA.S_mo_286295
variable {Ω : Type*}
noncomputable def signum (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0

noncomputable def normal : Measure ℝ := gaussianReal 0 1

instance : IsProbabilityMeasure normal := inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 1))

noncomputable def inc (B : ℝ → Ω → ℝ) (e s : ℝ) (ω : Ω) : ℝ := B (s+e) ω - B s ω

noncomputable def integralSign (Y : ℝ → Ω → ℝ) (e t : ℝ) (ω : Ω) : ℝ :=
  ∫ s in Set.Ioc 0 t, signum (inc Y e s ω)

def fbCov (H s t : ℝ) : ℝ := (|s|^(2*H) + |t|^(2*H) - |t-s|^(2*H))/2

def perturbationLimit : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P],
    ∀ (H : ℝ), 0 < H → H < 1 → ∀ (B R : ℝ → Ω → ℝ),
    Measurable (Function.uncurry B) → Measurable (Function.uncurry R) →
    IsGaussianProcess (fun t : Ici (0:ℝ) => B t) P →
    (∀ t ≥ 0, ∫ ω, B t ω ∂P = 0) →
    (∀ s ≥ 0, ∀ t ≥ 0, cov[B s,B t;P] = fbCov H s t) →
    (∀ s ≥ 0, ∀ᵐ ω ∂P, DifferentiableAt ℝ (fun t => R t ω) s) →
    (∀ t, Tendsto (fun e => ∫ ω, (integralSign (fun u v => B u v+R u v) e t ω)^2 ∂P)
      (𝓝[>] 0) (𝓝 0)) ∧
    ∀ T ≥ (0:ℝ), ∀ η > (0:ℝ), Tendsto (fun e =>
      P.real {ω | ∃ t ∈ Icc 0 T, η ≤ |integralSign (fun u v => B u v+R u v) e t ω|})
      (𝓝[>] 0) (𝓝 0)

def gaussianCounterexample : Prop :=
  ∃ (Y : ℝ → ℝ → ℝ),
    Measurable (Function.uncurry Y) ∧ IsGaussianProcess Y normal ∧
    (∀ t, ∫ z, Y t z ∂normal = 0) ∧
    (∀ z, ∃ C ≥ (0:ℝ), ∀ x y, |Y y z-Y x z| ≤ C * Real.sqrt |y-x|) ∧
    ∃ hm : ∀ e, AEMeasurable (integralSign Y e 1) normal,
      ¬ ∃ ν : ProbabilityMeasure ℝ, Tendsto
        (fun e => ProbabilityMeasure.map (⟨normal,inferInstance⟩ : ProbabilityMeasure ℝ) (hm e))
        (𝓝[>] (0:ℝ)) (𝓝 ν)

theorem main : perturbationLimit ∧ gaussianCounterexample := by
  sorry

end OMA.S_mo_286295
