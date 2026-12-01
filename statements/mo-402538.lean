import Mathlib

/-!
# Insertion radii for independent uniform points in the unit square

Tom Solberg asks about the rank dependence of the distances in farthest-first
traversal. The volume on `Sample n` is the product of n independent uniform
Lebesgue probabilities on the square, with Euclidean distance after embedding.
Starting with label zero, the algorithm maximizes the distance to the chosen
set. Ties favor an unused label, then the smallest available label.
The parameter m counts additions after choosing the initial point, so the
i-th insertion has radius R ω (i-2), for i at least two.

Source: https://mathoverflow.net/questions/402538
Prior contributions: Solberg's empirical profile and fedja's early-rank comment.
Formalization prepared with AI assistance for Felix Graeber. The project
submission by @Genbox in #151476 and #173756 concerns deterministic monotonicity.
-/

open Finset MeasureTheory
open scoped unitInterval
noncomputable section
namespace OMA.S_mo_402538



abbrev Square := Fin 2 → I

abbrev Sample (n : ℕ) := Fin n → Square

noncomputable def embed (x : Square) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun j => (x j : ℝ))

variable {n : ℕ} [NeZero n]

def nearest (ω : Sample n) (S : Finset (Fin n)) (j : Fin n) : ℝ :=
  if h : S.Nonempty then S.inf' h (fun i => dist (embed (ω j)) (embed (ω i))) else 0

def coverRadius (ω : Sample n) (S : Finset (Fin n)) : ℝ :=
  univ.sup' univ_nonempty (nearest ω S)

def maximizers (ω : Sample n) (S : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter (fun j => nearest ω S j = coverRadius ω S)

def firstIndex (S : Finset (Fin n)) : Fin n :=
  if h : S.Nonempty then S.min' h else 0

def pickNew (S M : Finset (Fin n)) : Fin n :=
  if (M \ S).Nonempty then firstIndex (M \ S) else firstIndex M

def farthest (ω : Sample n) (S : Finset (Fin n)) : Fin n :=
  pickNew S (maximizers ω S)

def selected (ω : Sample n) : ℕ → Finset (Fin n)
  | 0 => {0}
  | m+1 => insert (farthest ω (selected ω m)) (selected ω m)

def R (ω : Sample n) (m : ℕ) : ℝ := coverRadius ω (selected ω m)

def scale (n i : ℕ) : ℝ := √(((n-i+1:ℕ):ℝ)/((n:ℝ)*i))

/-- The rank-uniform expectation profile, together with lower and upper
tail bounds at every rank, including the final insertion. -/
theorem main : ∀ (n i : ℕ) [NeZero n], 2 ≤ i → i ≤ n →
    (scale n i / 32 ≤ ∫ ω : Sample n, R ω (i-2)) ∧
    ((∫ ω : Sample n, R ω (i-2)) ≤ 3072 * scale n i) ∧
    (∀ t : ℝ, 0 ≤ t → (volume : Measure (Sample n)).real
      {ω | R ω (i-2) ≤ t * scale n i} ≤ 64*t^2) ∧
    (∀ t : ℝ, 32 ≤ t → (volume : Measure (Sample n)).real
      {ω | t * scale n i < R ω (i-2)} ≤ Real.exp (-((n-i+1:ℕ):ℝ)*t^2/1536)) := by
  sorry

end OMA.S_mo_402538
