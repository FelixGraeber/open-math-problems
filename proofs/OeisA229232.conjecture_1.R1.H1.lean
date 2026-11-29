import OMAReductions.R_OeisA229232_conjecture_1_R1
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Rotate
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.List.Sort

/-!
For each admissible size the certificate supplies one directed Hamiltonian
cycle. Its rotations have distinct first vertices. A marked directed edge
separates the two orientations, so the count before division is at least 2n.
Large edge labels are tested by coprimality with 120!, using the square-root
criterion for primality. The kernel checks each supplied cycle.
-/
namespace PrimeCycle

private def variants (n : ℕ) (l : List ℕ) : List (List ℕ) :=
  ((List.range n).map l.rotate) ++ ((List.range n).map l.reverse.rotate)

private def edges (n : ℕ) (p : List ℕ) := p.zip (p.rotate (n - 1))

private def good (n : ℕ) (p : List ℕ) : Bool :=
  (edges n p).all fun e => decide ((e.1 * e.2 - 1).Prime)

private def primeCheck (x : ℕ) : Bool :=
  if x ≤ 120 then decide x.Prime
  else decide (x ≤ 14400 ∧ x.gcd (Nat.factorial 120) = 1)

private theorem primeCheck_sound {x : ℕ} (h : primeCheck x = true) : x.Prime := by
  unfold primeCheck at h
  split at h
  · exact of_decide_eq_true h
  · obtain ⟨hb, hc⟩ := of_decide_eq_true h
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
    intro d hd hs hx
    have bound : d ≤ 120 := le_trans (hs.trans (Nat.sqrt_le_sqrt hb)) (by decide +kernel)
    have hdv := Nat.dvd_gcd hx (Nat.dvd_factorial (by omega) bound)
    rw [hc, Nat.dvd_one] at hdv
    omega

private def certified (n : ℕ) (l : List ℕ) : Bool :=
  (edges n l).all fun e => primeCheck (e.1 * e.2 - 1)

private theorem certified_sound (n : ℕ) (l : List ℕ) (h : certified n l = true) :
    good n l = true := by
  apply List.all_eq_true.mpr
  intro e he
  exact decide_eq_true (primeCheck_sound (List.all_eq_true.mp h e he))

private theorem mem_rotated (n k : ℕ) (l : List ℕ) (e : ℕ × ℕ) :
    e ∈ edges n (l.rotate k) ↔ e ∈ edges n l := by
  change e ∈ List.zipWith Prod.mk (l.rotate k) ((l.rotate k).rotate (n - 1)) ↔ _
  rw [List.rotate_rotate, Nat.add_comm k, ← List.rotate_rotate,
    ← List.zipWith_rotate_distrib _ _ _ _ (List.length_rotate l _).symm]
  exact List.mem_rotate

private theorem rotated_good (n k : ℕ) (l : List ℕ) (h : good n l = true) :
    good n (l.rotate k) = true := by
  apply List.all_eq_true.mpr
  intro e he
  exact List.all_eq_true.mp h _ ((mem_rotated n k l e).mp he)

private theorem distinct_rotations (n : ℕ) (p : List ℕ) (hlen : p.length = n) (hd : p.Nodup) :
    ((List.range n).map p.rotate).Nodup := by
  apply List.Nodup.map_on _ List.nodup_range
  intro i hi j hj he
  have ai := List.mem_range.mp hi
  have aj := List.mem_range.mp hj
  have hp : p ≠ [] := by intro eq; simp [eq] at hlen; omega
  have h := hd.rotate_congr hp i j he
  simpa [hlen, Nat.mod_eq_of_lt ai, Nat.mod_eq_of_lt aj] using h

private theorem positive (n : ℕ) (l : List ℕ) (hn : 3 ≤ n)
    (hsorted : (List.insertionSort (· ≤ ·) l) = (List.range n).map (· + 1))
    (u : ℕ) (hmark : (1,u) ∈ edges n l ∧ (1,u) ∉ edges n l.reverse)
    (hforw : certified n l = true) (hback : certified n l.reverse = true) : 0 < OeisA229232.a n := by
  let accepted := ((List.range n).map (· + 1)).permutations'.filter (good n)
  have perm : l.Perm ((List.range n).map (· + 1)) := by
    rw [← hsorted]
    exact (List.perm_insertionSort ..).symm
  have hlen : l.length = n := by simpa using perm.length_eq
  have hnod : l.Nodup := perm.nodup_iff.mpr ((List.nodup_range).map (by intro x y e; exact Nat.add_right_cancel e : Function.Injective (fun x : ℕ => x + 1)))
  have unique : (variants n l).Nodup := by
    apply List.nodup_append'.mpr
    refine ⟨distinct_rotations n l hlen hnod,
      distinct_rotations n l.reverse (by simpa) (by simpa), ?_⟩
    intro p hp hq
    obtain ⟨i, _, hi⟩ := List.mem_map.mp hp
    obtain ⟨j, _, hj⟩ := List.mem_map.mp hq
    have h := (mem_rotated n i l (1,u)).mpr hmark.1
    rw [hi, ← hj] at h
    exact hmark.2 ((mem_rotated n j l.reverse (1,u)).mp h)
  have subset : (variants n l).toFinset ⊆ accepted.toFinset := by
    intro p hp
    have hv := List.mem_toFinset.mp hp
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    constructor
    · apply List.mem_permutations'.mpr
      rcases List.mem_append.mp hv with h | h
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp h
        exact (List.rotate_perm _ _).trans perm
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp h
        exact (List.rotate_perm _ _).trans ((List.reverse_perm _).trans perm)
    · rcases List.mem_append.mp hv with h | h
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp h
        exact rotated_good n k l (certified_sound _ _ hforw)
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp h
        exact rotated_good n k l.reverse (certified_sound _ _ hback)
  have count := Finset.card_le_card subset
  rw [List.toFinset_card_of_nodup unique] at count
  have lower := count.trans accepted.toFinset_card_le
  simp only [variants, List.length_append, List.length_map, List.length_range] at lower
  rw [OeisA229232.a, if_neg (by omega)]
  exact Nat.div_pos (by change 2 * n ≤ accepted.length; omega) (by omega)

set_option maxRecDepth 12000 in
private theorem row6 : 0 < OeisA229232.a 6 :=
  positive 6 [1,3,2,6,5,4]
    (by decide) (by decide +kernel) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row7 : 0 < OeisA229232.a 7 :=
  positive 7 [1,3,2,7,6,5,4]
    (by decide) (by decide +kernel) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row8 : 0 < OeisA229232.a 8 :=
  positive 8 [1,3,2,7,6,5,4,8]
    (by decide) (by decide +kernel) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row9 : 0 < OeisA229232.a 9 :=
  positive 9 [1,3,4,5,6,7,2,9,8]
    (by decide) (by decide +kernel) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row10 : 0 < OeisA229232.a 10 :=
  positive 10 [1,4,5,6,7,2,3,10,9,8]
    (by decide) (by decide +kernel) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row11 : 0 < OeisA229232.a 11 :=
  positive 11 [1,3,2,7,6,5,4,11,10,9,8]
    (by decide) (by decide +kernel) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row12 : 0 < OeisA229232.a 12 :=
  positive 12 [1,3,6,7,2,4,5,12,11,10,9,8]
    (by decide) (by decide +kernel) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row14 : 0 < OeisA229232.a 14 :=
  positive 14 [1,3,14,13,8,10,9,2,7,6,5,4,11,12]
    (by decide) (by decide +kernel) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row15 : 0 < OeisA229232.a 15 :=
  positive 15 [1,3,14,13,8,9,10,11,4,5,12,15,2,7,6]
    (by decide) (by decide +kernel) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row16 : 0 < OeisA229232.a 16 :=
  positive 16 [1,3,16,5,12,7,2,10,11,4,15,6,9,8,13,14]
    (by decide) (by decide +kernel) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row17 : 0 < OeisA229232.a 17 :=
  positive 17 [1,3,2,7,12,11,10,15,4,5,16,17,6,9,8,13,14]
    (by decide) (by decide +kernel) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row18 : 0 < OeisA229232.a 18 :=
  positive 18 [1,6,17,16,3,10,11,4,15,2,7,14,13,18,5,12,9,8]
    (by decide) (by decide +kernel) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row19 : 0 < OeisA229232.a 19 :=
  positive 19 [1,3,10,15,18,13,14,7,2,19,8,9,6,5,16,17,4,11,12]
    (by decide) (by decide +kernel) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row20 : 0 < OeisA229232.a 20 :=
  positive 20 [1,18,3,14,13,8,9,10,11,4,5,16,17,6,15,12,19,2,7,20]
    (by decide) (by decide +kernel) 20 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row21 : 0 < OeisA229232.a 21 :=
  positive 21 [1,3,8,13,18,11,4,17,16,5,6,19,2,7,20,9,10,15,12,21,14]
    (by decide) (by decide +kernel) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row22 : 0 < OeisA229232.a 22 :=
  positive 22 [1,3,16,5,22,11,10,18,15,6,17,4,21,12,9,20,19,2,7,14,13,8]
    (by decide) (by decide +kernel) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row23 : 0 < OeisA229232.a 23 :=
  positive 23 [1,3,18,5,12,11,10,15,4,17,16,23,6,19,8,13,14,7,2,9,22,21,20]
    (by decide) (by decide +kernel) 20 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row24 : 0 < OeisA229232.a 24 :=
  positive 24 [1,12,5,16,23,10,9,22,11,18,15,4,17,6,7,24,13,14,21,2,19,8,3,20]
    (by decide) (by decide +kernel) 20 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row25 : 0 < OeisA229232.a 25 :=
  positive 25 [1,3,16,17,22,11,18,5,4,15,24,13,8,19,2,7,6,23,10,9,12,21,14,25,20]
    (by decide) (by decide +kernel) 20 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row26 : 0 < OeisA229232.a 26 :=
  positive 26 [1,3,18,11,10,9,20,25,14,21,12,19,2,22,5,16,23,6,17,4,15,24,7,26,13,8]
    (by decide) (by decide +kernel) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row27 : 0 < OeisA229232.a 27 :=
  positive 27 [1,3,20,9,8,19,12,11,24,7,26,27,4,21,2,15,10,23,16,17,22,5,18,13,14,25,6]
    (by decide) (by decide +kernel) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row28 : 0 < OeisA229232.a 28 :=
  positive 28 [1,3,8,25,14,21,28,23,16,27,2,15,26,7,6,9,22,17,4,5,18,13,24,11,10,20,19,12]
    (by decide) (by decide +kernel) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row29 : 0 < OeisA229232.a 29 :=
  positive 29 [1,3,20,9,2,19,6,15,28,23,10,11,22,5,18,29,12,7,14,13,26,27,16,17,4,21,24,25,8]
    (by decide) (by decide +kernel) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row30 : 0 < OeisA229232.a 30 :=
  positive 30 [1,3,20,7,2,9,26,15,10,23,28,29,16,27,22,17,6,25,8,21,12,19,30,14,13,24,11,4,5,18]
    (by decide) (by decide +kernel) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row31 : 0 < OeisA229232.a 31 :=
  positive 31 [1,3,28,11,4,5,12,7,6,15,26,9,2,19,8,13,14,25,18,29,16,23,10,27,22,17,30,31,24,21,20]
    (by decide) (by decide +kernel) 20 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row32 : 0 < OeisA229232.a 32 :=
  positive 32 [1,3,18,29,16,23,6,5,28,21,4,2,15,26,13,24,7,20,31,14,25,8,9,30,17,22,27,10,11,12,19,32]
    (by decide) (by decide +kernel) 32 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row33 : 0 < OeisA229232.a 33 :=
  positive 33 [1,3,24,31,14,13,8,25,20,7,2,27,32,19,30,17,22,9,26,33,6,23,28,21,4,15,10,11,18,29,16,5,12]
    (by decide) (by decide +kernel) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row34 : 0 < OeisA229232.a 34 :=
  positive 34 [1,3,14,13,24,25,6,23,28,11,4,33,26,27,2,10,15,34,17,22,21,20,9,30,31,18,29,16,5,12,7,32,19,8]
    (by decide) (by decide +kernel) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row35 : 0 < OeisA229232.a 35 :=
  positive 35 [1,3,34,15,32,19,20,33,26,9,28,29,16,23,10,11,4,17,22,27,2,7,6,5,30,31,14,21,8,13,18,25,24,35,12]
    (by decide) (by decide +kernel) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row36 : 0 < OeisA229232.a 36 :=
  positive 36 [1,3,34,11,18,5,16,2,21,14,7,20,25,8,19,36,13,26,33,4,17,22,35,12,9,30,31,32,15,24,27,10,23,28,29,6]
    (by decide) (by decide +kernel) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row37 : 0 < OeisA229232.a 37 :=
  positive 37 [1,3,34,17,6,29,16,23,28,11,18,5,36,19,32,31,2,37,20,33,14,25,8,13,24,7,26,9,30,27,10,15,12,21,22,35,4]
    (by decide) (by decide +kernel) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row38 : 0 < OeisA229232.a 38 :=
  positive 38 [1,3,18,5,22,11,10,23,16,17,6,29,28,9,26,7,36,19,2,27,30,13,24,35,12,37,20,33,4,21,38,34,15,32,31,14,25,8]
    (by decide) (by decide +kernel) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row39 : 0 < OeisA229232.a 39 :=
  positive 39 [1,3,34,15,4,17,22,11,12,21,38,39,26,27,2,37,24,7,20,33,8,9,10,35,30,13,14,25,6,23,16,29,28,5,36,19,32,31,18]
    (by decide) (by decide +kernel) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row40 : 0 < OeisA229232.a 40 :=
  positive 40 [1,8,39,38,3,34,11,10,23,28,9,40,35,36,5,18,25,14,13,26,15,16,29,6,33,4,17,22,27,32,19,12,21,24,7,20,37,2,31,30]
    (by decide) (by decide +kernel) 30 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row41 : 0 < OeisA229232.a 41 :=
  positive 41 [1,3,34,17,16,27,30,41,10,39,26,13,8,33,4,35,36,23,40,15,32,7,6,29,28,5,18,25,14,31,24,11,22,9,20,19,12,37,2,21,38]
    (by decide) (by decide +kernel) 38 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row42 : 0 < OeisA229232.a 42 :=
  positive 42 [1,3,4,11,10,23,6,19,32,27,22,9,26,13,14,25,42,31,2,37,12,41,30,17,34,15,16,29,28,18,5,36,33,8,39,38,21,40,35,24,7,20]
    (by decide) (by decide +kernel) 20 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row43 : 0 < OeisA229232.a 43 :=
  positive 43 [1,3,34,11,28,5,30,17,16,29,12,7,14,31,32,19,42,41,4,35,22,27,2,37,20,25,24,43,18,15,10,9,26,13,36,23,40,21,8,33,6,39,38]
    (by decide) (by decide +kernel) 38 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row44 : 0 < OeisA229232.a 44 :=
  positive 44 [1,3,8,25,24,13,44,7,14,43,6,17,34,11,10,23,40,9,22,35,36,33,4,27,26,39,42,31,30,41,12,29,28,15,32,19,2,37,20,21,38,16,5,18]
    (by decide) (by decide +kernel) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row45 : 0 < OeisA229232.a 45 :=
  positive 45 [1,3,44,37,2,21,42,29,16,23,6,17,34,11,28,15,38,45,8,9,40,33,26,7,32,31,24,13,14,25,20,43,18,5,4,27,36,19,30,41,10,35,22,39,12]
    (by decide) (by decide +kernel) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row46 : 0 < OeisA229232.a 46 :=
  positive 46 [1,3,46,14,31,2,37,44,15,34,17,16,23,28,5,22,11,10,35,40,21,8,19,20,9,30,41,12,29,42,39,38,45,32,7,26,13,36,33,4,27,24,43,6,25,18]
    (by decide) (by decide +kernel) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row47 : 0 < OeisA229232.a 47 :=
  positive 47 [1,3,10,23,40,33,14,31,2,37,12,29,6,47,22,11,34,15,18,13,36,45,42,41,24,43,30,17,4,35,46,5,16,27,44,7,32,19,20,25,8,39,26,9,28,21,38]
    (by decide) (by decide +kernel) 38 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row48 : 0 < OeisA229232.a 48 :=
  positive 48 [1,32,31,18,25,8,13,14,21,38,15,10,45,46,3,30,17,16,27,44,37,24,11,34,47,22,35,4,41,12,7,36,5,6,23,28,29,42,39,40,33,26,43,20,19,2,9,48]
    (by decide) (by decide +kernel) 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row49 : 0 < OeisA229232.a 49 :=
  positive 49 [1,3,46,45,32,19,2,15,26,9,22,5,18,25,14,31,48,43,20,21,28,23,40,33,8,39,38,49,6,47,34,11,10,41,24,35,36,7,12,37,30,13,44,27,4,17,16,29,42]
    (by decide) (by decide +kernel) 42 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row50 : 0 < OeisA229232.a 50 :=
  positive 50 [1,3,38,49,32,19,42,25,6,17,4,11,10,35,22,39,40,23,16,47,46,5,36,27,26,43,48,33,20,37,24,41,30,31,50,9,28,29,18,13,14,7,44,45,8,34,15,2,21,12]
    (by decide) (by decide +kernel) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row51 : 0 < OeisA229232.a 51 :=
  positive 51 [1,3,46,45,28,51,42,31,32,7,36,23,40,11,24,35,4,5,16,47,34,17,22,39,50,25,6,29,12,9,10,41,30,13,14,43,48,49,18,15,26,27,44,33,8,19,20,37,2,21,38]
    (by decide) (by decide +kernel) 38 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row52 : 0 < OeisA229232.a 52 :=
  positive 52 [1,18,33,40,51,10,41,52,21,14,3,46,47,34,17,22,35,30,5,16,29,12,37,44,45,36,27,4,15,28,39,38,49,48,23,6,43,26,13,8,19,32,7,50,9,2,31,42,11,24,25,20]
    (by decide) (by decide +kernel) 20 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row53 : 0 < OeisA229232.a 53 :=
  positive 53 [1,3,8,19,30,31,18,53,48,33,6,29,42,25,50,9,2,15,16,27,44,13,36,7,32,49,38,21,40,23,28,45,52,17,34,51,20,37,24,11,4,35,46,47,22,5,12,41,10,39,26,43,14]
    (by decide) (by decide +kernel) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row54 : 0 < OeisA229232.a 54 :=
  positive 54 [1,32,49,48,9,22,27,2,37,44,33,6,47,34,51,50,7,26,13,18,45,4,17,52,21,28,53,46,35,24,41,10,11,40,39,42,31,14,43,20,25,8,19,12,29,16,23,36,3,38,15,30,5,54]
    (by decide) (by decide +kernel) 54 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row55 : 0 < OeisA229232.a 55 :=
  positive 55 [1,3,46,35,24,41,52,17,22,5,36,19,30,47,34,53,48,33,26,27,16,29,18,49,32,55,8,9,40,23,10,51,28,45,38,39,50,7,20,43,6,25,42,21,4,15,2,31,14,13,54,11,12,37,44]
    (by decide) (by decide +kernel) 44 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row56 : 0 < OeisA229232.a 56 :=
  positive 56 [1,14,33,40,47,12,21,52,9,30,17,4,53,48,49,38,55,36,19,32,27,26,39,50,7,44,3,34,51,42,25,8,13,56,15,16,23,28,29,6,43,20,31,2,45,46,35,22,5,54,37,24,41,10,11,18]
    (by decide) (by decide +kernel) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row57 : 0 < OeisA229232.a 57 :=
  positive 57 [1,3,2,37,20,31,30,43,14,7,26,55,8,45,32,19,42,57,52,21,50,25,56,27,10,23,6,17,22,47,34,15,54,51,44,33,40,9,48,39,38,49,12,41,4,11,28,53,18,29,16,5,46,35,36,13,24]
    (by decide) (by decide +kernel) 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row58 : 0 < OeisA229232.a 58 :=
  positive 58 [1,3,56,57,46,35,54,53,36,23,16,15,26,7,50,31,18,43,24,13,14,55,8,25,6,32,19,20,51,34,17,22,47,12,29,42,39,28,5,48,49,38,21,40,9,58,45,10,11,52,41,30,27,2,37,44,33,4]
    (by decide) (by decide +kernel) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row59 : 0 < OeisA229232.a 59 :=
  positive 59 [1,3,46,35,36,53,48,43,20,19,56,9,22,47,16,29,12,57,4,17,6,49,32,27,2,55,38,45,10,23,40,5,18,31,30,37,42,59,52,39,28,11,54,41,58,51,34,15,24,7,44,33,26,13,8,25,50,21,14]
    (by decide) (by decide +kernel) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row60 : 0 < OeisA229232.a 60 :=
  positive 60 [1,3,60,55,14,43,48,23,10,41,58,9,8,25,50,39,42,31,30,57,32,19,36,27,44,37,20,7,26,33,56,13,24,35,54,53,18,15,2,49,6,17,52,45,4,21,40,51,34,11,12,29,28,5,46,59,22,47,16,38]
    (by decide) (by decide +kernel) 38 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row61 : 0 < OeisA229232.a 61 :=
  positive 61 [1,3,56,13,54,15,34,53,48,43,60,11,24,57,42,25,8,19,36,23,6,59,52,41,12,47,46,5,4,17,16,27,44,37,30,35,22,21,20,7,26,33,58,9,2,31,14,61,32,49,18,29,28,45,10,51,40,39,50,55,38]
    (by decide) (by decide +kernel) 38 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row62 : 0 < OeisA229232.a 62 :=
  positive 62 [1,32,7,50,55,12,11,52,9,8,25,24,41,54,37,20,31,2,51,34,17,16,47,30,5,46,57,56,19,42,59,22,21,58,3,60,61,14,43,48,15,40,23,28,29,18,13,44,27,10,35,4,53,36,45,38,49,6,33,26,39,62]
    (by decide) (by decide +kernel) 62 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row63 : 0 < OeisA229232.a 63 :=
  positive 63 [1,3,58,35,54,51,10,11,52,45,28,15,44,37,62,9,56,19,48,5,16,47,34,17,22,39,38,21,2,49,32,57,26,7,20,31,42,55,14,33,40,23,36,53,46,63,4,27,24,43,60,59,6,29,12,41,30,13,18,25,50,61,8]
    (by decide) (by decide +kernel) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row64 : 0 < OeisA229232.a 64 :=
  positive 64 [1,3,64,53,54,5,4,35,40,11,52,41,58,45,38,55,32,57,10,51,24,31,30,37,44,13,18,49,12,29,28,39,22,21,62,15,2,7,50,61,60,43,20,63,26,27,16,23,36,33,48,9,56,19,42,59,6,17,34,47,46,14,25,8]
    (by decide) (by decide +kernel) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row65 : 0 < OeisA229232.a 65 :=
  positive 65 [1,3,28,9,40,5,54,15,34,51,50,31,48,65,58,41,4,35,30,19,20,43,24,25,56,63,8,21,38,49,62,37,2,45,32,55,36,23,6,47,16,29,18,13,26,33,14,61,44,27,10,11,52,39,42,7,12,57,46,53,64,17,22,59,60]
    (by decide) (by decide +kernel) 60 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row66 : 0 < OeisA229232.a 66 :=
  positive 66 [1,32,49,62,39,6,33,14,31,2,37,30,41,10,23,48,5,40,9,20,3,46,35,4,17,34,47,22,59,52,21,58,51,50,7,26,13,54,11,24,57,42,29,16,65,64,53,28,45,38,15,12,55,56,25,18,61,44,27,36,19,8,63,66,43,60]
    (by decide) (by decide +kernel) 60 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row67 : 0 < OeisA229232.a 67 :=
  positive 67 [1,3,20,43,26,7,12,11,4,63,14,31,50,61,60,41,54,5,30,19,2,55,24,57,52,39,62,15,34,17,6,29,18,59,46,47,42,37,66,67,32,45,36,53,28,9,10,51,58,33,64,35,40,21,8,25,56,13,44,27,22,65,16,23,48,49,38]
    (by decide) (by decide +kernel) 38 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row68 : 0 < OeisA229232.a 68 :=
  positive 68 [1,12,19,56,3,4,53,46,63,68,15,38,49,62,25,8,39,48,61,32,7,50,31,18,29,28,23,10,41,42,11,22,65,66,67,14,55,2,37,30,47,34,17,64,35,60,59,6,45,16,5,36,13,44,27,26,9,40,21,52,57,24,43,20,33,58,51,54]
    (by decide) (by decide +kernel) 54 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row69 : 0 < OeisA229232.a 69 :=
  positive 69 [1,3,56,33,8,63,34,11,4,5,28,9,2,7,14,31,42,19,20,37,44,15,38,55,32,57,46,59,52,39,10,27,22,17,60,61,50,21,24,25,62,49,48,51,40,35,58,69,16,47,12,41,30,65,66,45,36,67,54,53,64,23,6,29,18,43,26,13,68]
    (by decide) (by decide +kernel) 68 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row70 : 0 < OeisA229232.a 70 :=
  positive 70 [1,14,31,2,69,56,9,28,45,32,19,12,29,16,23,70,27,30,57,52,41,42,47,40,39,26,13,36,55,50,61,48,5,54,35,10,11,60,7,24,51,34,15,68,49,62,37,44,33,20,25,8,21,22,59,46,63,66,67,6,43,18,53,4,17,64,65,58,3,38]
    (by decide) (by decide +kernel) 38 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row71 : 0 < OeisA229232.a 71 :=
  positive 71 [1,3,34,47,30,43,26,63,20,9,58,65,66,29,12,7,44,51,40,5,28,39,50,25,6,59,46,53,70,23,16,27,10,41,42,19,56,57,4,33,48,15,68,13,54,37,62,49,2,55,38,69,60,21,14,61,18,71,52,11,24,31,32,67,36,35,22,17,64,45,8]
    (by decide) (by decide +kernel) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row72 : 0 < OeisA229232.a 72 :=
  positive 72 [1,3,8,13,44,27,32,61,50,25,18,45,28,53,46,35,64,17,16,23,70,29,6,65,36,19,68,63,26,22,5,40,39,52,59,60,43,30,71,10,11,4,57,66,67,54,41,12,47,34,51,20,9,48,31,24,55,42,37,2,21,62,49,38,15,56,33,58,69,72,7,14]
    (by decide) (by decide +kernel) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row73 : 0 < OeisA229232.a 73 :=
  positive 73 [1,3,50,69,32,31,24,51,54,41,58,65,22,9,10,23,64,35,12,47,40,5,16,57,46,45,36,55,2,37,44,33,6,59,70,29,72,17,52,11,28,53,48,71,4,27,30,19,8,61,60,39,42,21,38,63,34,15,56,13,68,25,14,43,18,49,62,7,26,67,66,73,20]
    (by decide) (by decide +kernel) 20 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row74 : 0 < OeisA229232.a 74 :=
  positive 74 [1,3,34,63,14,57,74,27,22,17,4,11,24,43,18,61,8,21,28,51,48,31,20,73,66,65,30,19,2,37,72,29,70,59,42,41,58,33,40,15,44,7,32,69,60,25,68,13,56,9,50,55,12,5,36,23,10,71,52,39,26,67,6,49,38,45,16,47,46,53,54,35,64,62]
    (by decide) (by decide +kernel) 62 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row75 : 0 < OeisA229232.a 75 :=
  positive 75 [1,3,16,17,34,51,50,61,44,75,46,59,70,23,10,35,40,11,28,29,6,53,64,65,22,39,38,15,56,19,32,45,2,69,58,33,4,27,24,13,8,55,42,31,18,5,54,67,62,37,12,41,30,47,60,21,72,9,52,71,48,49,68,63,36,7,66,73,20,25,14,43,26,57,74]
    (by decide) (by decide +kernel) 74 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row76 : 0 < OeisA229232.a 76 :=
  positive 76 [1,12,69,72,7,26,15,56,27,36,55,38,49,68,75,28,45,62,67,54,5,16,23,6,25,14,73,20,19,48,33,64,3,76,53,34,17,60,47,46,35,40,51,58,65,42,59,22,11,24,31,32,57,2,37,66,9,50,39,52,21,4,71,10,41,30,63,70,29,18,43,74,61,8,13,44]
    (by decide) (by decide +kernel) 44 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row77 : 0 < OeisA229232.a 77 :=
  positive 77 [1,3,10,77,54,35,76,17,64,23,48,71,52,9,26,43,66,73,20,63,38,39,50,61,8,25,6,47,60,41,4,57,62,67,14,7,32,19,12,37,30,69,28,45,44,33,70,29,72,51,68,49,2,15,16,5,36,13,56,55,42,31,24,65,58,75,46,59,22,27,74,21,40,11,34,53,18]
    (by decide) (by decide +kernel) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row78 : 0 < OeisA229232.a 78 :=
  positive 78 [1,48,19,2,7,14,61,50,9,52,71,18,43,66,73,78,39,40,33,58,41,24,31,32,67,6,77,76,23,16,65,30,47,34,63,26,15,68,49,38,21,62,37,54,13,36,55,56,25,42,45,8,3,20,51,10,11,22,17,64,35,46,5,12,69,60,59,70,57,4,53,28,29,72,75,44,27,74]
    (by decide) (by decide +kernel) 74 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row79 : 0 < OeisA229232.a 79 :=
  positive 79 [1,3,38,49,68,63,34,75,62,15,56,25,60,17,16,5,78,19,36,33,8,13,30,65,58,69,42,31,74,57,46,59,22,47,6,45,4,77,10,51,28,29,76,35,24,67,14,73,20,43,66,7,26,79,12,9,40,39,50,55,32,27,44,37,2,21,72,61,48,23,64,53,70,71,18,11,52,41,54]
    (by decide) (by decide +kernel) 54 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row80 : 0 < OeisA229232.a 80 :=
  positive 80 [1,20,79,8,3,64,45,32,67,14,7,44,13,54,41,42,65,58,21,28,29,76,17,22,5,30,43,26,63,38,15,70,59,6,23,16,27,4,11,34,53,36,35,40,51,2,75,78,25,18,33,74,61,72,37,62,39,10,71,52,57,46,47,60,49,48,31,50,69,68,19,12,55,56,9,80,73,66,77,24]
    (by decide) (by decide +kernel) 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row81 : 0 < OeisA229232.a 81 :=
  positive 81 [1,3,14,33,56,79,38,49,62,67,6,23,10,27,36,63,76,77,40,9,48,39,80,73,78,21,8,81,32,7,20,37,66,13,30,17,52,59,60,35,58,69,2,31,42,57,46,5,22,47,12,15,70,65,16,29,72,19,68,25,18,71,28,75,44,61,50,55,26,43,24,51,34,11,54,41,4,53,64,45,74]
    (by decide) (by decide +kernel) 74 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row82 : 0 < OeisA229232.a 82 :=
  positive 82 [1,3,76,77,22,47,16,29,42,31,48,23,10,15,18,25,50,7,26,39,80,73,78,5,54,51,20,79,56,57,70,11,40,72,75,64,65,24,43,14,61,8,19,12,41,60,59,52,81,28,71,82,69,32,55,2,37,62,67,66,45,36,53,46,35,4,27,44,13,30,17,34,63,68,33,58,9,6,49,38,21,74]
    (by decide) (by decide +kernel) 74 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row83 : 0 < OeisA229232.a 83 :=
  positive 83 [1,3,10,81,68,49,6,59,18,25,50,9,56,57,82,27,26,79,20,73,66,43,60,47,12,41,58,45,16,65,42,11,52,77,30,17,22,21,28,5,46,75,40,39,76,63,80,51,34,53,78,35,36,19,48,23,64,33,14,13,8,61,32,69,2,15,24,31,74,67,62,7,44,37,72,29,70,71,4,83,54,55,38]
    (by decide) (by decide +kernel) 38 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row84 : 0 < OeisA229232.a 84 :=
  positive 84 [1,54,37,66,43,26,15,48,31,2,79,36,75,68,51,44,61,72,65,64,23,28,5,46,53,84,73,80,13,56,55,38,49,6,45,42,29,76,17,34,11,18,25,8,63,30,47,40,77,22,59,52,21,50,3,78,39,60,69,32,27,4,35,12,19,20,7,62,57,16,83,58,9,10,81,70,71,82,41,24,67,14,33,74]
    (by decide) (by decide +kernel) 74 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row85 : 0 < OeisA229232.a 85 :=
  positive 85 [1,3,50,55,8,9,52,59,42,69,56,13,36,19,78,39,40,11,34,15,26,67,74,43,20,33,58,83,16,57,30,65,66,7,84,47,22,5,46,53,28,23,64,75,6,85,44,61,48,63,80,73,14,31,18,49,2,51,72,21,68,25,60,71,54,81,62,45,38,79,12,37,24,35,10,77,76,17,4,41,82,29,70,27,32]
    (by decide) (by decide +kernel) 32 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row86 : 0 < OeisA229232.a 86 :=
  positive 86 [1,3,84,23,10,83,40,51,42,41,30,43,86,9,58,35,78,69,72,37,54,75,68,85,56,27,44,61,48,71,28,11,22,17,60,59,76,39,8,25,50,55,2,7,20,19,36,65,70,63,34,15,62,81,52,21,4,33,64,53,18,49,80,73,66,67,24,77,46,38,45,6,47,16,29,82,5,12,79,26,13,14,31,74,57,32]
    (by decide) (by decide +kernel) 32 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row87 : 0 < OeisA229232.a 87 :=
  positive 87 [1,3,64,45,8,61,48,23,76,53,34,77,66,67,62,49,80,73,20,19,78,25,14,43,74,27,56,55,50,21,24,31,2,87,4,11,28,51,10,71,70,39,52,41,30,85,60,63,38,79,86,33,58,65,72,37,54,35,36,7,44,13,18,83,16,17,84,81,32,15,26,9,22,5,6,59,46,57,82,29,12,69,42,47,40,75,68]
    (by decide) (by decide +kernel) 68 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row88 : 0 < OeisA229232.a 88 :=
  positive 88 [1,20,79,86,7,2,27,22,87,52,71,88,41,60,59,70,63,80,73,66,43,26,33,58,83,16,23,64,65,6,47,12,55,8,19,72,69,82,57,62,39,28,75,84,81,50,25,18,29,76,53,36,45,74,67,54,77,30,17,4,21,38,49,78,5,46,3,24,31,48,15,56,9,40,35,10,11,34,51,42,37,44,13,14,61,32,85,68]
    (by decide) (by decide +kernel) 68 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row89 : 0 < OeisA229232.a 89 :=
  positive 89 [1,3,28,29,76,39,38,21,58,45,64,35,78,13,36,27,4,63,20,79,2,55,68,85,30,77,10,71,82,69,32,19,56,87,52,57,46,53,34,17,84,23,6,65,24,41,42,31,50,9,12,5,16,83,40,15,62,7,86,37,66,73,14,67,74,61,44,75,26,43,60,47,22,59,18,11,70,89,48,49,72,51,80,25,8,33,88,81,54]
    (by decide) (by decide +kernel) 54 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row90 : 0 < OeisA229232.a 90 :=
  positive 90 [1,3,78,83,4,27,26,79,2,49,68,63,70,23,36,7,84,73,80,9,58,45,10,57,74,67,54,13,44,61,8,21,14,25,62,75,86,43,66,35,40,39,18,31,32,85,56,55,50,87,34,53,88,81,28,38,69,12,15,16,29,90,37,20,51,24,65,72,19,48,89,82,5,46,59,76,47,22,17,64,33,60,71,52,11,42,41,30,77,6]
    (by decide) (by decide +kernel) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row91 : 0 < OeisA229232.a 91 :=
  positive 91 [1,3,46,89,18,59,22,9,62,67,36,79,86,85,38,15,82,21,14,43,74,45,6,17,34,75,8,61,60,63,90,29,72,7,44,91,42,69,80,73,84,25,24,51,58,33,70,57,66,83,54,77,10,35,78,11,28,71,30,37,2,27,4,53,64,23,40,47,16,65,48,39,76,5,88,41,52,87,56,13,26,55,50,31,20,81,12,19,68,49,32]
    (by decide) (by decide +kernel) 32 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row92 : 0 < OeisA229232.a 92 :=
  positive 92 [1,3,34,63,86,79,20,33,58,35,76,29,70,5,88,21,92,19,42,11,12,85,56,55,68,49,60,67,74,91,38,39,26,15,82,41,54,8,61,50,81,32,69,28,75,84,83,78,13,30,17,16,65,64,23,40,77,66,73,90,89,48,71,18,43,6,47,46,59,22,27,10,9,52,57,14,87,4,53,36,7,62,25,80,51,24,31,2,45,44,37,72]
    (by decide) (by decide +kernel) 72 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row93 : 0 < OeisA229232.a 93 :=
  positive 93 [1,3,50,51,44,37,30,63,70,23,90,67,54,53,88,71,60,43,24,85,20,19,56,79,26,93,40,9,28,21,52,87,80,69,2,49,92,81,8,55,86,73,66,77,46,59,76,39,10,45,38,91,74,61,48,89,18,29,16,83,58,33,68,15,82,5,72,17,34,11,12,41,42,65,64,35,22,47,6,75,36,27,4,57,84,7,62,25,14,13,78,31,32]
    (by decide) (by decide +kernel) 32 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row94 : 0 < OeisA229232.a 94 :=
  positive 94 [1,3,86,7,72,69,82,47,16,89,36,19,6,67,90,37,42,41,4,27,70,71,94,23,76,17,84,5,46,59,60,49,18,31,50,25,78,73,66,88,75,64,65,24,13,26,57,74,43,20,85,30,93,68,55,56,63,14,21,22,35,58,9,92,81,34,11,52,77,40,83,54,51,10,15,32,61,44,33,8,91,2,87,80,39,62,45,38,79,12,29,28,53,48]
    (by decide) (by decide +kernel) 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row95 : 0 < OeisA229232.a 95 :=
  positive 95 [1,3,64,65,72,21,52,59,22,95,76,47,16,27,60,41,24,87,56,55,8,33,86,43,30,15,44,91,74,67,92,75,54,77,66,37,42,57,26,13,84,17,94,11,4,71,10,35,78,73,14,31,90,29,28,69,50,61,48,23,36,19,20,51,40,5,82,89,70,53,88,81,34,63,46,45,62,25,68,85,12,39,80,49,32,7,6,9,2,79,38,93,58,83,18]
    (by decide) (by decide +kernel) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row96 : 0 < OeisA229232.a 96 :=
  positive 96 [1,3,88,41,10,81,52,9,76,59,70,15,28,45,38,49,32,69,72,37,30,91,8,63,36,35,58,21,74,67,24,85,12,5,46,47,16,29,66,57,82,71,18,11,42,31,92,51,80,73,86,7,20,22,65,48,39,78,13,68,19,2,87,14,43,60,61,44,27,96,79,26,55,50,93,90,89,40,75,34,95,6,23,94,77,54,83,4,53,84,17,64,33,56,25,62]
    (by decide) (by decide +kernel) 62 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row97 : 0 < OeisA229232.a 97 :=
  positive 97 [1,3,58,41,4,45,46,59,76,9,10,23,16,69,30,87,50,91,38,15,62,67,24,43,18,71,48,65,36,79,12,39,26,7,72,97,2,19,68,25,60,61,44,33,6,53,70,89,90,37,66,29,82,47,42,51,92,55,8,75,54,13,86,85,20,81,34,95,28,5,88,35,64,17,94,77,22,11,52,57,74,21,78,93,40,83,84,27,56,63,96,49,80,73,14,31,32]
    (by decide) (by decide +kernel) 32 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row98 : 0 < OeisA229232.a 98 :=
  positive 98 [1,3,98,19,78,11,94,71,30,43,24,15,40,9,80,73,14,93,16,69,68,25,84,47,76,35,12,79,20,81,32,45,52,77,34,51,28,95,82,29,88,41,42,59,46,87,56,33,26,55,8,13,66,83,10,57,96,23,6,53,54,5,22,39,38,4,63,86,37,2,31,92,67,74,97,36,89,70,27,60,17,64,75,58,21,50,7,44,85,90,65,48,61,18,91,72,49,62]
    (by decide) (by decide +kernel) 62 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row99 : 0 < OeisA229232.a 99 :=
  positive 99 [1,3,50,91,8,25,20,81,10,35,36,23,90,79,38,45,64,53,88,5,46,57,66,87,86,75,44,37,2,7,26,43,96,89,40,11,42,99,52,77,94,15,24,65,22,95,82,27,70,59,18,49,60,55,92,31,98,69,56,33,58,41,30,47,16,83,78,13,84,97,12,29,6,93,54,67,74,21,4,71,28,9,76,63,34,17,72,51,68,19,32,85,48,61,14,73,80,39,62]
    (by decide) (by decide +kernel) 62 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row100 : 0 < OeisA229232.a 100 :=
  positive 100 [1,20,7,32,67,6,59,18,15,74,45,92,49,2,55,86,79,26,93,8,81,88,29,90,73,84,83,4,33,70,89,16,77,100,75,62,37,44,85,56,13,68,21,22,95,64,17,76,9,78,11,28,69,38,3,50,91,30,35,54,53,34,63,36,5,40,47,46,87,14,61,72,65,58,99,80,97,96,43,66,57,12,19,98,39,52,41,82,71,10,27,24,31,48,23,94,51,42,25,60]
    (by decide) (by decide +kernel) 60 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row101 : 0 < OeisA229232.a 101 :=
  positive 101 [1,3,80,99,6,19,90,23,84,53,28,11,78,101,100,5,88,41,54,35,36,63,30,71,60,7,26,57,10,93,58,83,4,95,64,45,52,59,42,21,82,89,76,29,72,9,66,37,44,27,70,81,34,47,40,51,92,97,2,79,20,43,24,77,22,87,46,75,62,67,14,73,86,13,68,33,8,91,74,61,18,25,56,85,98,31,32,15,94,17,16,65,48,49,96,55,38,69,50,39,12]
    (by decide) (by decide +kernel) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row102 : 0 < OeisA229232.a 102 :=
  positive 102 [1,8,91,102,67,74,15,94,71,54,75,92,49,80,39,48,43,66,77,46,89,40,11,34,3,86,7,72,65,30,13,56,97,26,27,100,17,64,53,36,19,90,37,12,47,82,99,2,55,50,25,14,61,18,59,6,93,16,29,70,33,96,79,38,63,68,81,62,57,32,85,98,31,42,95,4,41,52,9,28,69,58,35,76,23,10,83,84,51,44,45,60,21,22,87,24,101,88,5,78,73,20]
    (by decide) (by decide +kernel) 20 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row103 : 0 < OeisA229232.a 103 :=
  positive 103 [1,3,64,75,98,69,42,29,82,89,46,59,52,39,78,19,92,97,72,91,74,103,96,79,36,7,6,47,102,57,12,85,90,65,22,5,76,35,66,43,26,13,24,31,2,37,44,27,32,61,14,67,60,17,30,77,16,93,68,25,50,55,38,99,20,81,84,23,40,51,100,41,94,21,28,53,70,11,88,101,34,63,8,45,10,71,48,15,62,87,56,9,58,33,86,73,80,49,18,95,4,83,54]
    (by decide) (by decide +kernel) 54 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row104 : 0 < OeisA229232.a 104 :=
  positive 104 [1,14,73,80,3,34,53,70,11,88,101,42,59,46,77,102,75,54,55,78,93,58,51,24,37,2,27,16,17,94,21,8,33,86,99,12,69,38,63,4,5,100,35,84,87,22,95,28,45,64,23,36,13,26,9,52,41,82,47,30,43,48,89,40,39,76,29,90,79,20,7,32,31,98,103,96,25,68,49,6,85,44,61,50,91,18,83,10,71,60,67,92,81,62,15,104,57,66,65,72,19,56,97,74]
    (by decide) (by decide +kernel) 74 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row105 : 0 < OeisA229232.a 105 :=
  positive 105 [1,3,80,69,42,97,92,7,44,85,86,13,56,79,2,37,62,67,74,91,104,73,20,43,96,63,14,33,48,61,8,19,98,103,26,9,10,23,40,15,4,57,82,99,16,83,84,47,76,59,70,89,46,53,6,77,102,17,30,27,100,101,34,87,90,93,36,75,64,35,54,41,60,39,78,25,50,31,24,21,38,49,18,11,52,71,94,95,22,5,88,29,28,105,72,65,66,45,58,51,68,55,32,81,12]
    (by decide) (by decide +kernel) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row106 : 0 < OeisA229232.a 106 :=
  positive 106 [1,3,88,41,100,101,42,19,96,35,36,93,10,71,30,97,80,73,90,79,98,31,20,25,56,85,38,105,32,81,28,45,52,21,2,99,48,39,12,57,70,59,46,89,82,47,60,33,14,63,76,74,27,84,13,24,77,106,17,94,15,34,11,78,53,64,65,66,43,18,29,102,61,8,91,50,7,44,37,86,55,92,49,68,51,104,103,26,67,62,87,4,95,6,23,16,69,58,83,40,75,54,5,22,9,72]
    (by decide) (by decide +kernel) 72 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row107 : 0 < OeisA229232.a 107 :=
  positive 107 [1,3,8,55,38,69,56,97,30,43,20,21,92,19,98,81,28,5,22,101,58,83,40,11,10,77,102,47,12,35,100,17,76,53,88,41,24,51,94,95,64,105,4,71,48,23,70,107,6,103,26,33,86,79,2,37,44,93,54,13,36,63,34,15,96,25,14,67,62,7,72,91,74,27,16,65,42,99,82,29,66,9,50,61,18,89,106,75,68,49,80,39,52,59,60,45,46,87,90,73,78,31,32,85,104,57,84]
    (by decide) (by decide +kernel) 84 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row108 : 0 < OeisA229232.a 108 :=
  positive 108 [1,3,44,13,86,33,90,37,66,43,26,67,24,51,58,9,48,53,34,107,52,39,62,45,64,95,22,101,78,11,40,5,96,89,82,71,88,41,100,35,84,23,70,59,76,99,80,25,8,19,92,75,20,73,14,21,38,63,4,27,102,57,32,55,60,17,94,15,28,105,98,85,12,47,30,69,56,79,36,68,49,18,61,50,7,2,87,46,77,106,93,10,81,54,97,74,31,108,83,16,29,42,91,104,103,6,65,72]
    (by decide) (by decide +kernel) 72 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row109 : 0 < OeisA229232.a 109 :=
  positive 109 [1,3,58,99,48,43,30,85,60,61,102,77,24,11,28,81,92,55,108,31,18,89,36,97,54,13,68,75,72,87,62,39,98,103,74,21,40,23,94,15,10,107,52,59,46,45,90,67,14,73,84,83,4,71,70,101,42,91,104,63,86,37,66,29,88,41,100,35,76,95,64,65,16,69,2,27,82,5,22,9,78,49,80,25,50,7,12,47,34,53,6,17,106,93,8,33,56,105,38,79,96,19,32,57,26,109,20,51,44]
    (by decide) (by decide +kernel) 44 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row110 : 0 < OeisA229232.a 110 :=
  positive 110 [1,3,50,81,70,15,74,27,44,45,92,55,60,61,104,103,110,43,96,35,64,75,14,88,53,6,25,108,51,84,17,34,95,66,67,102,57,52,59,46,87,106,9,48,33,58,101,42,47,40,83,16,89,18,5,76,29,82,21,24,85,68,19,8,91,72,97,36,65,30,77,54,93,94,71,4,105,22,39,62,37,20,73,90,107,12,109,78,11,28,23,10,41,100,63,56,79,98,31,2,7,26,13,86,99,38,69,80,49,32]
    (by decide) (by decide +kernel) 32 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row111 : 0 < OeisA229232.a 111 :=
  positive 111 [1,3,64,95,34,53,78,83,108,31,18,39,62,81,88,11,94,23,48,51,72,9,98,103,104,45,46,75,106,77,52,21,90,63,86,99,58,41,100,105,20,73,84,7,2,91,110,25,8,111,60,71,10,107,30,65,24,37,66,43,74,97,96,109,26,55,38,79,56,27,44,61,14,33,4,17,76,89,82,29,12,47,16,69,28,5,6,67,32,85,102,101,70,57,42,59,22,35,40,93,50,87,80,49,92,19,36,13,68,15,54]
    (by decide) (by decide +kernel) 54 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row112 : 0 < OeisA229232.a 112 :=
  positive 112 [1,3,66,7,86,15,40,47,60,67,14,43,20,81,28,71,30,107,6,65,72,37,42,11,94,23,84,91,38,85,104,61,44,75,106,87,100,21,92,51,108,39,70,89,96,55,54,13,36,109,68,111,22,95,34,17,16,83,18,49,32,27,10,93,50,31,24,77,46,98,79,56,69,58,45,62,25,78,73,80,99,82,41,52,59,112,35,64,33,74,97,2,19,48,53,4,57,12,5,88,101,102,29,76,9,8,103,110,105,26,63,90]
    (by decide) (by decide +kernel) 90 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row113 : 0 < OeisA229232.a 113 :=
  positive 113 [1,3,64,33,14,31,2,7,66,35,84,111,4,83,16,69,32,27,24,67,74,15,48,65,36,75,6,103,26,63,30,85,44,45,10,93,94,77,100,105,98,81,50,61,104,57,56,79,8,91,42,97,92,19,110,21,60,41,58,101,112,71,88,5,82,29,102,109,20,37,12,99,38,49,90,113,40,11,28,53,54,51,68,13,18,95,34,47,76,39,22,87,86,43,96,23,106,89,46,59,70,107,72,17,52,9,80,73,108,55,78,25,62]
    (by decide) (by decide +kernel) 62 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row114 : 0 < OeisA229232.a 114 :=
  positive 114 [1,54,71,10,11,28,9,50,3,86,79,38,45,42,101,100,87,2,49,98,19,48,5,72,37,24,113,84,27,22,17,34,95,76,47,6,59,90,65,70,63,104,91,30,103,8,93,94,41,112,89,46,35,4,53,88,81,12,29,16,99,60,111,64,33,44,85,20,25,68,13,36,7,62,15,32,61,14,57,82,21,52,39,18,83,58,51,92,31,114,107,96,105,110,67,26,55,56,97,80,69,78,109,102,75,40,23,106,77,66,73,108,43,74]
    (by decide) (by decide +kernel) 74 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row115 : 0 < OeisA229232.a 115 :=
  positive 115 [1,3,94,51,92,19,68,13,8,103,26,39,98,79,56,9,62,115,78,93,44,37,54,75,46,89,106,17,34,95,76,53,64,45,4,105,100,21,38,91,50,31,48,109,20,81,88,5,18,29,70,101,58,65,22,111,102,25,110,85,104,61,74,33,90,107,6,59,52,57,12,69,72,87,80,49,2,7,84,23,28,71,82,99,112,35,40,15,30,47,16,77,24,113,60,41,42,11,10,27,32,55,86,73,14,63,96,97,36,67,66,43,108,83,114]
    (by decide) (by decide +kernel) 114 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row116 : 0 < OeisA229232.a 116 :=
  positive 116 [1,68,69,2,79,38,99,116,49,72,51,54,83,58,35,64,53,28,45,16,93,8,103,26,109,78,9,40,15,30,115,62,91,104,73,80,97,12,85,20,3,18,33,74,67,92,31,98,81,34,75,86,37,114,105,42,47,22,5,100,101,70,39,60,7,36,63,56,25,102,29,6,59,46,113,66,95,112,41,24,43,108,65,48,19,110,27,82,57,32,55,96,89,106,87,14,21,50,61,44,13,84,23,76,77,4,17,52,11,94,71,88,111,10,107,90]
    (by decide) (by decide +kernel) 90 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row117 : 0 < OeisA229232.a 117 :=
  positive 117 [1,3,46,53,64,95,106,93,58,101,100,41,52,11,22,65,66,113,60,45,104,103,26,27,2,91,38,49,48,19,96,97,114,7,84,83,108,35,30,43,86,75,28,21,14,73,116,55,24,31,74,33,44,115,80,109,36,89,82,29,72,69,16,47,12,15,94,17,34,107,42,37,62,25,68,63,98,9,20,99,32,81,78,13,54,5,18,39,40,23,10,57,70,71,112,51,50,87,90,59,76,77,4,117,6,85,102,67,92,111,88,105,56,79,8,61,110]
    (by decide) (by decide +kernel) 110 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row118 : 0 < OeisA229232.a 118 :=
  positive 118 [1,32,85,116,7,110,43,30,13,14,31,90,45,94,23,40,77,76,99,58,83,10,71,52,107,12,55,92,49,98,103,96,57,2,79,26,97,36,93,48,9,86,73,108,111,68,25,62,15,24,21,74,67,104,37,44,27,100,101,78,115,66,35,114,117,56,19,42,59,70,65,118,63,80,51,28,11,60,47,82,5,88,3,8,61,102,91,18,105,22,87,6,95,64,33,4,41,112,69,72,29,16,17,34,53,54,81,84,113,46,89,106,75,20,109,50,39,38]
    (by decide) (by decide +kernel) 38 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row119 : 0 < OeisA229232.a 119 :=
  positive 119 [1,3,10,39,12,15,40,93,8,75,106,35,54,41,24,13,84,111,114,97,72,37,2,57,26,103,48,23,28,119,36,67,110,79,90,107,6,109,96,89,76,95,64,17,22,47,30,71,52,87,50,61,74,45,94,77,112,59,118,99,38,91,102,25,18,83,78,53,46,113,108,11,60,49,80,73,116,115,104,7,32,31,42,65,58,69,16,117,4,5,100,101,34,51,68,33,86,85,44,27,56,19,98,63,70,81,62,9,92,55,14,21,88,105,82,29,66,43,20]
    (by decide) (by decide +kernel) 20 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem row120 : 0 < OeisA229232.a 120 :=
  positive 120 [1,14,67,24,77,106,23,16,89,118,63,30,103,110,57,4,27,96,9,52,39,120,49,92,97,74,61,50,25,42,95,94,51,100,105,98,79,8,111,64,17,34,107,10,83,78,73,104,37,72,7,116,43,20,117,40,35,66,29,28,113,84,53,54,41,112,45,62,91,38,93,90,5,6,99,76,59,22,101,102,47,46,87,2,15,82,69,80,109,48,115,18,119,36,19,68,13,26,33,70,65,58,21,12,81,88,71,114,55,86,75,32,31,108,11,60,85,56,3,44]
    (by decide) (by decide +kernel) 44 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end PrimeCycle

open PrimeCycle in
set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_OeisA229232_conjecture_1_R1.H1 := by
  intro n hlo hhi hne
  interval_cases n
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact (hne rfl).elim
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49
  · exact row50
  · exact row51
  · exact row52
  · exact row53
  · exact row54
  · exact row55
  · exact row56
  · exact row57
  · exact row58
  · exact row59
  · exact row60
  · exact row61
  · exact row62
  · exact row63
  · exact row64
  · exact row65
  · exact row66
  · exact row67
  · exact row68
  · exact row69
  · exact row70
  · exact row71
  · exact row72
  · exact row73
  · exact row74
  · exact row75
  · exact row76
  · exact row77
  · exact row78
  · exact row79
  · exact row80
  · exact row81
  · exact row82
  · exact row83
  · exact row84
  · exact row85
  · exact row86
  · exact row87
  · exact row88
  · exact row89
  · exact row90
  · exact row91
  · exact row92
  · exact row93
  · exact row94
  · exact row95
  · exact row96
  · exact row97
  · exact row98
  · exact row99
  · exact row100
  · exact row101
  · exact row102
  · exact row103
  · exact row104
  · exact row105
  · exact row106
  · exact row107
  · exact row108
  · exact row109
  · exact row110
  · exact row111
  · exact row112
  · exact row113
  · exact row114
  · exact row115
  · exact row116
  · exact row117
  · exact row118
  · exact row119
  · exact row120
