import OMAStatements.S_mo_464486

/-! Finite-horizon optimality for the anonymous target on ℤ (MO-464486).
The two-round case is the original Genbox statement, with prior direct
finite checks by SulkBash and AndrewG179. The unrestricted-horizon
strategy and proof below are by FelixGraeber with OpenAI Codex. -/
open OMA.S_mo_464486
namespace FelixHunt
private theorem dot_add (a : ℤ) (w : List ℕ) (f g : ℤ → ℕ) :
    dot a w (fun z => f z + g z) = dot a w f + dot a w g := by
  induction w generalizing a with
  | nil => rfl
  | cons k l ih => simp only [dot, Nat.mul_add, ih]; omega

private theorem dot_plus (a : ℤ) (u v : List ℕ) (f : ℤ → ℕ) :
    dot a (plus u v) f = dot a u f + dot a v f := by
  induction u generalizing a v with
  | nil => simp [plus,dot]
  | cons k l ih =>
    cases v with
    | nil => simp [plus,dot]
    | cons j v => simp only [plus,dot, Nat.add_mul, ih]; omega

theorem dot_predict (a : ℤ) (w : List ℕ) (f : ℤ → ℕ) :
    dot (a-1) (predict w) f = dot a w (fun z => f (z-1) + f z + f (z+1)) := by
  induction w generalizing a with
  | nil => rfl
  | cons k l ih =>
    simp only [predict,dot_plus,dot,zero_mul,add_zero,zero_add]
    have h : a-1+1 = a := by omega
    have h' := ih (a+1)
    simp only [add_sub_cancel_right] at h'
    rw [h,h']
    ring

private theorem dot_branch (hit : Bool) (a g : ℤ) (w : List ℕ) (f : ℤ → ℕ) :
    dot a (branch hit a g w) f = dot a w (fun z => if decide (z=g) = hit then f z else 0) := by
  induction w generalizing a with
  | nil => rfl
  | cons k l ih =>
    simp only [branch,dot,ih]
    split <;> simp_all

theorem dot_split (a g : ℤ) (q : ℕ) (w : List ℕ) (f h : ℤ → ℕ) :
    dot a w (fun z => if z=g then q+f z else h z) =
      dot a (branch true a g w) (fun _ => q) +
      dot a (branch true a g w) f + dot a (branch false a g w) h := by
  rw [dot_branch,dot_branch,dot_branch,← dot_add,← dot_add]
  congr 1
  funext z
  by_cases hz : z=g <;> simp [hz]

private theorem branch_out (b : Bool) (w : List ℕ) (a g g' : ℤ)
    (h : ∀ i : ℕ, i < w.length → a+i ≠ g ∧ a+i ≠ g') :
    branch b a g w = branch b a g' w := by
  induction w generalizing a with
  | nil => rfl
  | cons k l ih =>
    have hz := h 0 (by simp)
    simp only [Nat.cast_zero,add_zero] at hz
    simp only [branch,hz.1,hz.2,decide_false]
    congr 1
    apply ih
    intro i hi
    have := h (i+1) (by simpa using hi)
    simpa [add_assoc,add_comm (1:ℤ)] using this

theorem replacement (a g : ℤ) (w : List ℕ) :
    ∃ j ∈ options a w, ∀ b, branch b a g w = branch b a j w := by
  classical
  by_cases hg : g ∈ options a w
  · exact ⟨g,hg,fun _ => rfl⟩
  let j : ℤ := a+w.length
  have hj : j ∈ options a w :=
    (List.mem_map (f := fun i : ℕ => a + (i:ℤ))).mpr ⟨w.length,List.mem_range.mpr (Nat.lt_succ_self _),rfl⟩
  refine ⟨j,hj,fun b => branch_out b _ _ _ _ (fun i hi => ⟨?_,?_⟩)⟩
  · exact fun he => hg ((List.mem_map (f := fun i : ℕ => a + (i:ℤ))).mpr ⟨i,List.mem_range.mpr (by omega),he⟩)
  · dsimp [j]; omega

private theorem best_bound (s : ℤ → ℕ) (d : ℤ) (l : List ℤ) : ∀ j ∈ l, s j ≤ s (best s d l) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    intro j hj
    simp only [best]
    rcases List.mem_cons.mp hj with rfl | hj
    · split <;> omega
    · specialize ih j hj
      split <;> omega

theorem optimality (n : ℕ) (a : ℤ) (w : List ℕ) :
    (∀ pol : Policy n, dot a w (total pol) ≤ value n a w) ∧
    dot a w (total (optimal n a w)) = value n a w := by
  induction n generalizing a w with
  | zero =>
    have hz (a : ℤ) (w : List ℕ) : dot a w (fun _ => 0) = 0 := by
      induction w generalizing a with
      | nil => rfl
      | cons k l ih => simp [dot,ih]
    exact ⟨fun | .done => (hz a w).le, hz a w⟩
  | succ n ih =>
    let b := a-1
    let v := predict w
    let hit (j : ℤ) := branch true b j v
    let miss (j : ℤ) := branch false b j v
    let sc (j : ℤ) := dot b (hit j) (fun _ => 3^n) + value n b (hit j) + value n b (miss j)
    let j := best sc b (options b v)
    have splitScore (g : ℤ) (h m : Policy n) :
        dot a w (total (.ask g h m)) = dot b (hit g) (fun _ => 3^n) +
          dot b (hit g) (total h) + dot b (miss g) (total m) :=
      (dot_predict a w _).symm.trans (dot_split b g _ v _ _)
    constructor
    · intro pol
      cases pol
      rename_i g h m
      rw [splitScore]
      change _ ≤ sc j
      obtain ⟨t,ht,he⟩ := replacement b g v
      have hsc : sc g = sc t := by simp only [sc,hit,miss,he]
      calc
        _ ≤ sc g := Nat.add_le_add (Nat.add_le_add_left ((ih b (hit g)).1 h) _) ((ih b (miss g)).1 m)
        _ = sc t := hsc
        _ ≤ sc j := best_bound sc b _ t ht
    · change dot a w (total (.ask j (optimal n b (hit j)) (optimal n b (miss j)))) = sc j
      rw [splitScore,(ih b (hit j)).2,(ih b (miss j)).2]
end FelixHunt

theorem OMA.solution : type_of% @OMA.S_mo_464486.main := by
  constructor
  · decide
  · intro n
    simpa [OMA.S_mo_464486.dot] using FelixHunt.optimality n 0 [1]
