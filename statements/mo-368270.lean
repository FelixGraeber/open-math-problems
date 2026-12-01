import Mathlib

/-!
# Stability of the budget multiplier in fractional knapsack

dineshdileep asks how the optimal budget multiplier changes when a random
number of columns is added to a fractional knapsack and existing coefficients
may change. All bounds are deterministic in the realized data, and apply for
each realization of a random collection of columns. They include zero costs,
ties, a slack budget, and an explicit instability example with unique prices.
The ratio perturbation bound specializes to strictly positive old and new
weights on retained columns. The last assertion allows any number of old items
and any prescribed jump from zero. Classical background is the fractional
knapsack price threshold associated with Dantzig's knapsack method.
Source: https://mathoverflow.net/questions/368270
-/
open Finset Set
noncomputable section
namespace OMA.S_mo_368270
variable {ι : Type*} [Fintype ι]
def hinge (a c l : ℝ) := max (c-a*l) 0
def cost (a c : ι → ℝ) (B l : ℝ) := B*l+∑ i, hinge (a i) (c i) l
def demand (a c : ι → ℝ) (l : ℝ) := ∑ i, if a i*l < c i then a i else 0
def demandTie (a c : ι → ℝ) (l : ℝ) := ∑ i, if a i*l ≤ c i then a i else 0
def feasible (a c : ι → ℝ) (l : ℝ) (z : ι → ℝ) := 0≤l ∧ ∀ i, 0≤z i ∧ c i ≤ a i*l+z i
def Price (a c : ι → ℝ) (B l : ℝ) : Prop :=
  ∃ z : ι → ℝ, feasible a c l z ∧ ∀ (t : ℝ) (w : ι → ℝ),
    feasible a c t w → B*l+∑ i,z i ≤ B*t+∑ i,w i

/-- Exact prices, stability certificates and a sharp obstruction to uniform continuity. -/
theorem main :
  (∀ {ι : Type} [Fintype ι] (a c : ι → ℝ) {B : ℝ} (hB : 0<B),
    ∃ l, Price a c B l) ∧
  (∀ {ι : Type} [Fintype ι] (a c : ι → ℝ) (ha : ∀ i, 0≤a i) (B l : ℝ),
    Price a c B l ↔ 0≤l ∧ demand a c l ≤ B ∧ (l=0 ∨ B≤demandTie a c l)) ∧
  (∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a c : ι → ℝ) (a' c' : κ → ℝ)
    (ha : ∀ i,0≤a' i) {B l t p ε : ℝ} (hp : Price a' c' B p) (ht : 0≤t)
    (lo : demandTie a c l - ε ≤ demandTie a' c' l)
    (hi : demand a' c' t ≤ demand a c t + ε)
    (hL : B+ε < demandTie a c l) (hU : demand a c t + ε < B),
    l≤p ∧ p≤t) ∧
  (∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a c : ι → ℝ) (a' c' : κ → ℝ)
    (ha : ∀ i,0≤a i) (ha' : ∀ j,0≤a' j) {B l t p : ℝ}
    (hp : Price (Sum.elim a a') (Sum.elim c c') B p) (ht : 0≤t)
    (hL : B < demandTie a c l) (hU : demand a c t+(∑ j,a' j) < B),
    l≤p ∧ p≤t) ∧
  (∀ {ι κ : Type} [Fintype ι] [Fintype κ]
    (a a' r r' : ι → ℝ) (b w : κ → ℝ) (ha : ∀ i,0<a i) (ha' : ∀ i,0<a' i)
    (hb : ∀ j,0≤b j) {B l t p δ ε : ℝ}
    (hr : ∀ i, |r' i-r i| ≤ δ) (hw : (∑ i, |a' i-a i|) ≤ ε)
    (hp : Price (Sum.elim a' b) (Sum.elim (fun i => a' i*r' i) w) B p) (ht : 0≤t)
    (hL : B+ε < demandTie a (fun i => a i*r i) (l+δ))
    (hU : demand a (fun i => a i*r i) (t-δ) + ε + (∑ j,b j) < B),
    l≤p ∧ p≤t) ∧
  (∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a c : ι → ℝ) (a' c' : κ → ℝ)
    (ha' : ∀ j,0≤a' j) {B p q : ℝ} (hp : Price a c B p)
    (hq : Price (Sum.elim a a') (Sum.elim c c') B q) (hqp : q≤p),
    Price a c B q ∧ Price (Sum.elim a a') (Sum.elim c c') B p) ∧
  (∀ (n : ℕ) {η K : ℝ} (hη : 0<η) (hK : 0<K),
    ∃ (a c : Fin (n+1) → ℝ) (a' c' : ℝ),
      (∀ i, 0<a i ∧ 0<c i) ∧ 0<a' ∧ a'<η ∧ 0<c' ∧ c'<η ∧
      (∀ p, Price a c 1 p ↔ p=0) ∧
      (∀ p, Price (Sum.elim a (fun _ : Unit => a')) (Sum.elim c (fun _ : Unit => c')) 1 p ↔ p=K)) := by sorry

end OMA.S_mo_368270
