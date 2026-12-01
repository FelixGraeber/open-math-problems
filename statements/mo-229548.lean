import Mathlib

/-!
# The sharp exponential growth of a covering family

Original problem by Mark Lewko: https://mathoverflow.net/questions/229548.
The author asks in the comments for an asymptotic in the size of the ground set
at each fixed real c. Every nonempty A must contain some member B strictly larger
than c times the cardinality of A. The first conjunct retains @jaredwilder's
previously registered two-block construction. The second gives the exponential
rate of the actual minimum over all such families, for every c strictly between
zero and one, including c at least one half.
-/
namespace OMA.S_mo_229548
open Filter Topology

def Covers {n : ℕ} (c : ℝ) (S : Finset (Finset (Fin n))) : Prop :=
  ∀ A : Finset (Fin n), A.Nonempty → ∃ B ∈ S, B ⊆ A ∧ c * A.card < B.card

noncomputable def coveringNumber (c : ℝ) (n : ℕ) : ℕ :=
  sInf {m | ∃ S : Finset (Finset (Fin n)), Covers c S ∧ S.card = m}

theorem main :
    (∀ (n : ℕ) (c : ℝ), 0 < c → c < 1 / 2 →
      ∃ S : Finset (Finset (Sum (Fin n) (Fin n))),
        (∀ A : Finset (Sum (Fin n) (Fin n)), A.Nonempty →
          ∃ B : Finset (Sum (Fin n) (Fin n)),
            B ∈ S ∧ B ⊆ A ∧ c * (A.card : ℝ) < (B.card : ℝ)) ∧
        S.card ≤ 2 ^ (n + 1)) ∧
    ∀ c : ℝ, 0 < c → c < 1 →
      Tendsto (fun n : ℕ => (coveringNumber c n : ℝ) ^ (1/(n:ℝ))) atTop
        (𝓝 (1 + c*(1-c)^((1-c)/c))) := by
  sorry

end OMA.S_mo_229548
