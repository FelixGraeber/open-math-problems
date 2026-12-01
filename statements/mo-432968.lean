import Mathlib

/-!
# Exact asymptotics of sampling tree vertices proportional to degree

Source: https://mathoverflow.net/questions/432968
David N. Breslauer submitted an upper estimate in PR 137127, also addressed
by the proof in PR 145679. The following asks for the sharp equivalent for
every ratio q/m and determines the transition in the optimal degree allocation.

The degree sequences are exactly the positive integral sequences summing to
2n-2 (Prüfer codes). Independent exponential clocks of the indicated rates
give successive degree-proportional sampling without replacement, since after
each minimum the other clocks restart by memorylessness. The payoff uses the
original degrees of the m highest-degree survivors. The assumptions imply
q+m≤n eventually.
-/

namespace OMA.S_mo_432968

open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
noncomputable section
variable {n : ℕ}

def law (d : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun i => expMeasure (d i)

def before (x : Fin n → ℝ) (i j : Fin n) : Prop :=
  x i < x j ∨ x i = x j ∧ i < j

instance (x : Fin n → ℝ) (i j : Fin n) : Decidable (before x i j) := by
  unfold before; infer_instance

def rank (x : Fin n → ℝ) (i : Fin n) : ℕ := (Finset.univ.filter (before x · i)).card

def aliveAfter (q : ℕ) (x : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => q ≤ rank x i)

def allowed (m : ℕ) (S : Finset (Fin n)) := S.powerset.filter (fun u => u.card ≤ m)

def topSet (m : ℕ) (d : Fin n → ℝ) (S : Finset (Fin n)) : Finset (Fin n) :=
  Classical.choose (Finset.exists_max_image (allowed m S) (fun u => ∑ i ∈ u, d i) (show (allowed m S).Nonempty from ⟨∅, by simp [allowed]⟩))

def rankPayoff (q m : ℕ) (d x : Fin n → ℝ) : ℝ := ∑ i ∈ topSet m d (aliveAfter q x), d i

def expected (q m : ℕ) (d : Fin n → ℝ) : ℝ := ∫ x, rankPayoff q m d x ∂law d

/-- The positive scalar solving the indicated strictly increasing equation. -/
noncomputable def optParam (l : ℝ) : ℝ :=
  if l ≤ 0 then 0 else Classical.epsilon fun v : ℝ =>
    0 < v ∧ if l ≤ 3 * Real.exp 2 - 1 then (v+1)*Real.exp v = 1+l
            else (v^2-v+1)*Real.exp v = 1+l

/-- The fraction of the excess degree allocated to the high vertices. -/
noncomputable def highFrac (v : ℝ) : ℝ := min 1 (2/v)

/-- The sharp normalized payoff at removal-to-budget ratio l. -/
noncomputable def sharpF (l : ℝ) : ℝ :=
  if l ≤ 0 then 1 else highFrac (optParam l) * Real.exp (-optParam l)

/-- Positive integral degree lists of labelled trees with at least two vertices. -/
def treeDegrees (n : ℕ) (d : Fin n → ℕ) : Prop :=
  (∀ i, 0 < d i) ∧ (∑ i, d i) = 2*n - 2

/-- Maximum expected surviving degree sum, using the exponential race for successive
degree-proportional sampling. Zero covers the empty family in degenerate sizes. -/
def optimum (n q m : ℕ) : ℝ :=
  sSup (insert 0 {z : ℝ | ∃ d : Fin n → ℕ, treeDegrees n d ∧
    z = expected q m (fun i => (d i : ℝ))})

/-- Product of the sequential probabilities of drawing vertices in label order. -/
def orderProb : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞
  | 0, _ => 1
  | n+1, d => ENNReal.ofReal (d 0 / ∑ i, d i) * orderProb n (fun j => d j.succ)

/-- The full two-regime asymptotic for arbitrary growing sequences, allowing the
ratio q/m to oscillate and to cross the phase transition. -/
theorem main :
  (∀ n q m : ℕ → ℕ,
    Tendsto n atTop atTop → Tendsto q atTop atTop → Tendsto m atTop atTop →
    Tendsto (fun j => (q j : ℝ) / n j) atTop (𝓝 0) →
    Tendsto (fun j => (m j : ℝ) / n j) atTop (𝓝 0) →
    Tendsto (fun j => optimum (n j) (q j) (m j) /
      ((n j : ℝ) * sharpF ((q j : ℝ) / m j))) atTop (𝓝 1)) ∧
    Tendsto (fun r : ℝ => sharpF r * r / (2 * Real.log r)) atTop (𝓝 1) ∧
    (∀ (N : ℕ) (d : Fin N → ℝ), (∀ i, 0 < d i) → ∀ e : Equiv.Perm (Fin N),
      law d {x | ∀ i, rank x (e i) = i.val} = orderProb N (fun j => d (e j))) := by
  sorry

end
end OMA.S_mo_432968
