import Mathlib

/-!
# A two-round hunting strategy

For the two-round case in the question, consider strategies that guess 0 in
the first round and then choose a second guess from {-2,-1,0,1,2} depending
on whether the first guess was correct. The sum of correct guesses over the
nine equally likely pairs of steps is at most 6, and guessing 0 in both rounds
attains 6. The corresponding expected number is 6/9 = 2/3. This treats the
specified class of strategies, not all first guesses.

Source: https://mathoverflow.net/questions/464486
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_464486

def step (i : Fin 3) : ℤ := (i.val : ℤ) - 1
def guess (i : Fin 5) : ℤ := (i.val : ℤ) - 2

def score (yes no : Fin 5) : ℕ := ∑ i : Fin 3, ∑ j : Fin 3,
    ((if step i = 0 then 1 else 0) +
    (if step i + step j = (if step i = 0 then guess yes else guess no) then 1 else 0))

/-! Extension to the full finite-horizon question, retaining the original two-round
case above, including its fixed first guess. A policy branches after each yes/no
answer. Its total score sums hits over the three equiprobable increments per turn.
The winning policy uses integer histograms of surviving histories. -/

inductive Policy : ℕ → Type
  | done : Policy 0
  | ask {n : ℕ} (guess : ℤ) (hit miss : Policy n) : Policy (n+1)

def total : {n : ℕ} → Policy n → ℤ → ℕ
  | 0, .done, _ => 0
  | n+1, .ask g h m, z =>
    let score := fun t => if t = g then 3^n + total h t else total m t
    score (z-1) + score z + score (z+1)

def dot (a : ℤ) (w : List ℕ) (f : ℤ → ℕ) : ℕ :=
  match w with
  | [] => 0
  | k::l => k * f a + dot (a+1) l f

def plus : List ℕ → List ℕ → List ℕ
  | [],v => v
  | u,[] => u
  | k::u,j::v => (k+j)::plus u v

def predict : List ℕ → List ℕ
  | [] => []
  | k::w => plus [k,k,k] (0::predict w)

def branch (takeHit : Bool) (a g : ℤ) (w : List ℕ) : List ℕ :=
  match w with
  | [] => []
  | k::l => (if (decide (a=g)) = takeHit then k else 0)::branch takeHit (a+1) g l

def options (a : ℤ) (w : List ℕ) : List ℤ :=
  (List.range (w.length+1)).map (fun i : ℕ => a+(i:ℤ))

def best (s : ℤ → ℕ) (fallback : ℤ) : List ℤ → ℤ
  | [] => fallback
  | j::l =>
    let other := best s fallback l
    if s other ≤ s j then j else other

def value : ℕ → ℤ → List ℕ → ℕ
  | 0,_,_ => 0
  | n+1,a,w =>
    let v := predict w
    let b := a-1
    let sc := fun j =>
      dot b (branch true b j v) (fun _ => 3^n) +
      value n b (branch true b j v) + value n b (branch false b j v)
    sc (best sc b (options b v))

def optimal : (n : ℕ) → ℤ → List ℕ → Policy n
  | 0,_,_ => .done
  | n+1,a,w =>
    let b := a-1
    let v := predict w
    let sc := fun j =>
      dot b (branch true b j v) (fun _ => 3^n) +
      value n b (branch true b j v) + value n b (branch false b j v)
    let j := best sc b (options b v)
    .ask j (optimal n b (branch true b j v)) (optimal n b (branch false b j v))

theorem main : ((∀ yes no : Fin 5, score yes no ≤ 6) ∧ score 2 2 = 6) ∧
    ∀ n : ℕ, (∀ p : Policy n, total p 0 ≤ value n 0 [1]) ∧
      total (optimal n 0 [1]) 0 = value n 0 [1] := by
  sorry

end OMA.S_mo_464486
