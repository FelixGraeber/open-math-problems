import Mathlib

/-!
# Exact distribution for capped uniform balls into bins

Source: https://mathoverflow.net/questions/330704 (Penelope Benenati).
Pat Devlin suggested coupling to draws with rejected full bins in the source
discussion. Jared Wilder and timlantin previously provided a finite-state
algorithm and a termination argument in project PRs 110948 and 113423.

This statement equates actual finite-horizon hit probabilities with an explicit
signed finite sum of factorial ratios; the latter does not iterate the Markov
chain. It also determines both requested minimum numbers of placements.
There are n+1 bins, n besides the tagged bin. Each entry of a state records a
remaining capacity. Until the tagged bin reaches its threshold h, it has one
uniformly likely option alongside each other bin with positive remaining space.
From the symmetric initially empty state its hit probability multiplied by n+1
is the expected number of qualifying bins. A positive target capacity in
marginal is an exact restriction; a zero target omits that coordinate.
-/

namespace OMA.S_mo_330704

variable {n c : ℕ}

def weight (h s : ℕ) (f d : ℚ) : ℚ :=
  (h+s).factorial / ((h.factorial:ℚ) * f * d^(h+s+1))

abbrev State (n c : ℕ) := Fin n → Fin (c+1)

def active {n c : ℕ} (x : State n c) := Finset.univ.filter (fun i => 0 < (x i).val)

def drop {n c : ℕ} (x : State n c) (i : Fin n) : State n c :=
  Function.update x i ⟨(x i).val-1,by have := (x i).isLt; omega⟩

def total {n c : ℕ} (x : State n c) := ∑ i, (x i).val

def stop {n c : ℕ} : ℕ → ℕ → State n c → (State n c → ℚ) → ℚ
  | 0,h,x,g => if h=0 then g x else 0
  | fuel+1,h,x,g => if h=0 then g x else
      (stop fuel (h-1) x g + ∑ i ∈ active x, stop fuel h (drop x i) g) /
        ((active x).card + 1:ℚ)

def exactTest {n c : ℕ} (a x : State n c) : ℚ :=
  if ∀ i, (a i).val ≠ 0 → x i = a i then 1 else 0

def marked {n c : ℕ} (a : State n c) := active a

def gap {n c : ℕ} (a x : State n c) (i : Fin n) := (x i).val-(a i).val

def gapSum {n c : ℕ} (a x : State n c) := ∑ i ∈ marked a, gap a x i

def facProd {n c : ℕ} (a x : State n c) : ℚ :=
  ∏ i ∈ marked a, ((gap a x i).factorial : ℚ)

def feasible {n c : ℕ} (a x : State n c) : Prop := ∀ i ∈ marked a, (a i).val ≤ (x i).val

instance {n c : ℕ} (a x : State n c) : Decidable (feasible a x) := by
  unfold feasible
  infer_instance

def marginal {n c : ℕ} (h : ℕ) (a x : State n c) : ℚ :=
  if h=0 then exactTest a x else if feasible a x then
    weight (h-1) (gapSum a x) (facProd a x) ((marked a).card+1) else 0

def coefficient (b a : Fin (c+1)) : ℚ :=
  if b.val=0 then if a.val=0 then 1 else -1 else if a=b then 1 else 0

def testEntry (a y : Fin (c+1)) : ℚ := if a.val=0 ∨ a=y then 1 else 0

def signedCoeff (b a : State n c) : ℚ := ∏ i, coefficient (b i) (a i)

def atom (h : ℕ) (x b : State n c) : ℚ :=
  ∑ a : State n c, signedCoeff b a * marginal h a x

def hit : ℕ → ℕ → State n c → ℚ
  | 0,h,_ => if h=0 then 1 else 0
  | t+1,h,x => if h=0 then 1 else
      (hit t (h-1) x + ∑ i ∈ active x, hit t h (drop x i)) / ((active x).card+1:ℚ)

def byTime (h T t : ℕ) (y : State n c) : ℚ := if h+T≤t+total y then 1 else 0

def emptyBins (n c : ℕ) : State n c := fun _ => ⟨c,by omega⟩

def closedHit (t h : ℕ) (x : State n c) : ℚ :=
  ∑ y : State n c, byTime h (total x) t y * atom h x y

def expectedCount (n c h t : ℕ) : ℚ := (n+1) * hit t h (emptyBins n c)

def formulaCount (n c h t : ℕ) : ℚ := (n+1) * closedHit t h (emptyBins n c)

def cutoff (n c h q : ℕ) : ℕ :=
  let B := h+n*c
  let s := (Finset.range B).filter (fun t => (q:ℚ)≤formulaCount n c h t)
  (insert B s).min' (Finset.insert_nonempty _ _)

def correctCutoff (n c h q : ℕ) : Prop :=
  let k := cutoff n c h q
  k ≤ h+n*c ∧ (q:ℚ) ≤ expectedCount n c h k ∧
    (∀ j<k, expectedCount n c h j < q) ∧
    ∀ m : ℕ, k ≤ m ↔ ∃ j ≤ m, (q:ℚ) ≤ expectedCount n c h j

theorem main :
    (∀ n c h : ℕ, h ≤ c → ∀ b : State n c,
      stop (h+total (emptyBins n c)) h (emptyBins n c) (fun y => if b=y then 1 else 0) =
      atom h (emptyBins n c) b) ∧
    ((∀ n c h t : ℕ, h≤c → expectedCount n c h t=formulaCount n c h t) ∧
    (∀ n c q : ℕ, Even c → 0<q → q≤n+1 →
      correctCutoff n c (c/2) q ∧ correctCutoff n c c q)) := by
  sorry

end OMA.S_mo_330704
