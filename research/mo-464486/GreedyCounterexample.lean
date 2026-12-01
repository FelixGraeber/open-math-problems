import Mathlib

/-! Independent certificate that no mode-only strategy is optimal at horizon seven.
The explicit policy scores 4537 on the 2187 equiprobable walks.
The backwards upper bound on every greedy tie-breaking is 4536.
The finite certification lemmas split kernel computation into small steps. -/


namespace FelixHunt

/-- A deterministic strategy names a lattice site, and can choose a completely
different continuation after a hit and after a miss. -/
inductive Policy : ℕ → Type
  | done : Policy 0
  | ask {n : ℕ} (guess : ℤ) (hit miss : Policy n) : Policy (n+1)


/-- Sum of the numbers of hits over all equiprobable length-n walks. -/
def total : {n : ℕ} → Policy n → ℤ → ℕ
  | 0, .done, _ => 0
  | n+1, .ask g h m, z =>
    let score := fun t => if t = g then 3^n + total h t else total m t
    score (z-1) + score z + score (z+1)

/-- There are w[i] histories at position a+i. -/
def dot (a : ℤ) (w : List ℕ) (f : ℤ → ℕ) : ℕ :=
  match w with
  | [] => 0
  | k::l => k * f a + dot (a+1) l f

private theorem dot_add (a : ℤ) (w : List ℕ) (f g : ℤ → ℕ) :
    dot a w (fun z => f z + g z) = dot a w f + dot a w g := by
  induction w generalizing a with
  | nil => rfl
  | cons k l ih => simp only [dot, Nat.mul_add, ih]; omega

/-- Sum two histograms, padding the shorter vector with zeros. -/
def plus : List ℕ → List ℕ → List ℕ
  | [],v => v
  | u,[] => u
  | k::u,j::v => (k+j)::plus u v

private theorem dot_plus (a : ℤ) (u v : List ℕ) (f : ℤ → ℕ) :
    dot a (plus u v) f = dot a u f + dot a v f := by
  induction u generalizing a v with
  | nil => simp [plus,dot]
  | cons k l ih =>
    cases v with
    | nil => simp [plus,dot]
    | cons j v => simp only [plus,dot, Nat.add_mul, ih]; omega

def predict : List ℕ → List ℕ
  | [] => []
  | k::w => plus [k,k,k] (0::predict w)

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

def branch (takeHit : Bool) (a g : ℤ) (w : List ℕ) : List ℕ :=
  match w with
  | [] => []
  | k::l => (if (decide (a=g)) = takeHit then k else 0)::branch takeHit (a+1) g l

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

def options (a : ℤ) (w : List ℕ) : List ℤ :=
  (List.range (w.length+1)).map (fun i : ℕ => a+(i:ℤ))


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

/-- Maximize a score over the given finite list, preserving its first maximizing entry. -/
def best (s : ℤ → ℕ) (fallback : ℤ) : List ℤ → ℤ
  | [] => fallback
  | j::l =>
    let other := best s fallback l
    if s other ≤ s j then j else other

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


namespace FelixHunt

def maxScore : List ℕ → ℕ
  | [] => 0
  | n::l => max n (maxScore l)

private theorem le_maxScore {n : ℕ} {l : List ℕ} (h : n ∈ l) : n ≤ maxScore l := by
  induction l with
  | nil => simp at h
  | cons m l ih =>
    rcases List.mem_cons.mp h with rfl | hh
    · exact le_max_left _ _
    · exact (ih hh).trans (le_max_right _ _)

def massAt (a : ℤ) (w : List ℕ) (g : ℤ) : ℕ :=
  match w with
  | [] => 0
  | v::t => if a = g then v else massAt (a+1) t g

private theorem above_empty (a g : ℤ) (w : List ℕ) (h : g < a) :
    dot a (branch true a g w) (fun _ => 1) = 0 := by
  induction w generalizing a with
  | nil => rfl
  | cons v l ih =>
    simp [branch,h.ne',dot,ih (a+1) (by omega)]

private theorem mass_formula (a g : ℤ) (w : List ℕ) :
    massAt a w g = dot a (branch true a g w) (fun _ => 1) := by
  induction w generalizing a with
  | nil => rfl
  | cons v l ih =>
    by_cases he : a=g
    · subst g
      simp [massAt,dot,branch,above_empty (a+1) a l (by omega)]
    · simp [massAt,dot,branch,he,ih]

def isMode (a : ℤ) (w : List ℕ) (g : ℤ) : Bool := massAt a w g == maxScore w

/-- Greediness at every history with positive probability. -/
def Greedy : {n : ℕ} → Policy n → ℤ → List ℕ → Prop
  | 0,.done,_,_ => True
  | _+1,.ask g h m,a,w =>
    let b := a-1
    let v := predict w
    isMode b v g ∧ Greedy h b (branch true b g v) ∧ Greedy m b (branch false b g v)

private theorem dot_zeroHist (a : ℤ) (w : List ℕ) (h : w.all (· == 0)) (f : ℤ → ℕ) :
    dot a w f = 0 := by
  induction w generalizing a with
  | nil => rfl
  | cons k l ih =>
    simp only [List.all_cons, Bool.and_eq_true,beq_iff_eq] at h
    simp [dot,h.1,ih _ h.2]

/-- Exact upper certificate for any greedy tie-breaking. -/
def greedyBound : ℕ → ℤ → List ℕ → ℕ
  | 0,_,_ => 0
  | n+1,a,w =>
    if w.all (· == 0) then 0 else
    let b := a-1
    let v := predict w
    let candidates := (options b v).filter (isMode b v)
    maxScore (candidates.map fun g =>
      dot b (branch true b g v) (fun _ => 3^n) +
      greedyBound n b (branch true b g v) + greedyBound n b (branch false b g v))

theorem greedy_bound {n : ℕ} (s : Policy n) (a : ℤ) (w : List ℕ) (h : Greedy s a w) :
    dot a w (total s) ≤ greedyBound n a w := by
  induction s generalizing a w with
  | done => simpa only [greedyBound,value] using (optimality 0 a w).1 .done
  | @ask n g hs ms ih im =>
    obtain ⟨hm,hh,hn⟩ := h
    by_cases hz : w.all (· == 0) = true
    · rw [dot_zeroHist _ _ hz]
      exact Nat.zero_le _
    let b := a-1
    let v := predict w
    let hit := branch true b g v
    let miss := branch false b g v
    have hx : dot a w (total (.ask g hs ms)) =
        dot b hit (fun _ => 3^n) + dot b hit (total hs) + dot b miss (total ms) :=
      (dot_predict a w _).symm.trans (dot_split b g _ v _ _)
    calc
      _ = _ := hx
      _ ≤ dot b hit (fun _ => 3^n) + greedyBound n b hit + greedyBound n b miss :=
        Nat.add_le_add (Nat.add_le_add_left (ih b hit hh) _) (im b miss hn)
      _ ≤ _ := by
        obtain ⟨t,ht,he⟩ := replacement b g v
        change isMode b v g = true at hm
        have eqm : massAt b v g = massAt b v t := by
          rw [mass_formula,mass_formula,he true]
        have ht' : isMode b v t = true := by
          unfold isMode at hm ⊢
          rw [← eqm]
          exact hm
        simp only [greedyBound,if_neg hz]
        apply le_maxScore
        apply List.mem_map.mpr
        refine ⟨t,List.mem_filter.mpr ⟨ht,ht'⟩,?_⟩
        change _ = dot b (branch true b g v) (fun _ => 3^n) + greedyBound n b (branch true b g v) + greedyBound n b (branch false b g v)
        rw [he true,he false]

end FelixHunt

namespace FelixHunt
def idle : (n : ℕ) → Policy n
  | 0 => .done
  | n+1 => .ask 0 (idle n) (idle n)

def witness7 : Policy 7 :=
(.ask (-1) (.ask (-2) (.ask (-3) (.ask (-4) (.ask (-5) (.ask (-6) (.ask (-7) .done .done) (.ask (-5) .done .done)) (.ask (-4) (.ask (-5) .done .done) (.ask (-4) .done .done))) (.ask (-3) (.ask (-4) (.ask (-5) .done .done) (.ask (-3) .done .done)) (.ask (-3) (.ask (-4) .done .done) (.ask (-1) .done .done)))) (.ask (-2) (.ask (-3) (.ask (-4) (.ask (-5) .done .done) (.ask (-3) .done .done)) (.ask (-2) (.ask (-3) .done .done) (.ask (-2) .done .done))) (.ask (-2) (.ask (-3) (.ask (-4) .done .done) (.ask (-2) .done .done)) (.ask (0) (.ask (-1) .done .done) (.ask (-2) .done .done))))) (.ask (-1) (.ask (-2) (.ask (-3) (.ask (-4) (.ask (-5) .done .done) (.ask (-3) .done .done)) (.ask (-2) (.ask (-3) .done .done) (.ask (-2) .done .done))) (.ask (-1) (.ask (-2) (.ask (-3) .done .done) (.ask (-1) .done .done)) (.ask (-1) (.ask (-2) .done .done) (.ask (1) .done .done)))) (.ask (-1) (.ask (-2) (.ask (-3) (.ask (-4) .done .done) (.ask (-2) .done .done)) (.ask (-1) (.ask (-2) .done .done) (.ask (-1) .done .done))) (.ask (1) (.ask (0) (.ask (-1) .done .done) (.ask (1) .done .done)) (.ask (-1) (.ask (-2) .done .done) (.ask (1) .done .done)))))) (.ask (0) (.ask (-1) (.ask (-2) (.ask (-3) (.ask (-4) (.ask (-5) .done .done) (.ask (-3) .done .done)) (.ask (-2) (.ask (-3) .done .done) (.ask (-2) .done .done))) (.ask (-1) (.ask (-2) (.ask (-3) .done .done) (.ask (-1) .done .done)) (.ask (-1) (.ask (-2) .done .done) (.ask (1) .done .done)))) (.ask (0) (.ask (-1) (.ask (-2) (.ask (-3) .done .done) (.ask (-1) .done .done)) (.ask (0) (.ask (-1) .done .done) (.ask (0) .done .done))) (.ask (0) (.ask (-1) (.ask (-2) .done .done) (.ask (0) .done .done)) (.ask (2) (.ask (1) .done .done) (.ask (0) .done .done))))) (.ask (2) (.ask (1) (.ask (0) (.ask (-1) (.ask (-2) .done .done) (.ask (0) .done .done)) (.ask (1) (.ask (0) .done .done) (.ask (1) .done .done))) (.ask (2) (.ask (1) (.ask (0) .done .done) (.ask (2) .done .done)) (.ask (2) (.ask (1) .done .done) (.ask (4) .done .done)))) (.ask (0) (.ask (-1) (.ask (-2) (.ask (-3) .done .done) (.ask (-1) .done .done)) (.ask (0) (.ask (-1) .done .done) (.ask (0) .done .done))) (.ask (2) (.ask (1) (.ask (0) .done .done) (.ask (2) .done .done)) (.ask (-1) (.ask (-2) .done .done) (.ask (1) .done .done)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness7_score : total witness7 0 = 4537 := by decide +kernel

end FelixHunt

namespace FelixHunt
set_option maxRecDepth 8000
set_option maxHeartbeats 0
theorem g6 : greedyBound 2 (-5) [1,0,0,0,0,0,0,0,0,0,0] = 6 := by
  decide +kernel

theorem g11 : greedyBound 2 (-5) [0,1,1,0,0,0,0,0,0,0,0] = 11 := by
  decide +kernel

theorem g15 : greedyBound 2 (-5) [0,1,0,0,0,0,0,0,0,0,0] = 6 := by
  decide +kernel

theorem g17 : greedyBound 2 (-5) [1,0,1,0,0,0,0,0,0,0,0] = 10 := by
  decide +kernel

theorem g21 : greedyBound 2 (-5) [0,0,1,0,0,0,0,0,0,0,0] = 6 := by
  decide +kernel

theorem g25 : greedyBound 2 (-5) [1,1,0,0,0,0,0,0,0,0,0] = 11 := by
  decide +kernel

theorem g31 : greedyBound 2 (-5) [0,0,2,0,0,0,0,0,0,0,0] = 12 := by
  decide +kernel

theorem g38 : greedyBound 2 (-5) [0,1,0,2,1,0,0,0,0,0,0] = 19 := by
  decide +kernel

theorem g42 : greedyBound 2 (-5) [0,0,0,2,0,0,0,0,0,0,0] = 12 := by
  decide +kernel

theorem g47 : greedyBound 2 (-5) [0,1,2,0,1,0,0,0,0,0,0] = 19 := by
  decide +kernel

theorem g51 : greedyBound 2 (-5) [0,0,1,1,0,0,0,0,0,0,0] = 11 := by
  decide +kernel

theorem g53 : greedyBound 2 (-5) [0,1,0,1,0,0,0,0,0,0,0] = 10 := by
  decide +kernel

theorem g57 : greedyBound 2 (-5) [0,0,0,1,0,0,0,0,0,0,0] = 6 := by
  decide +kernel

theorem g64 : greedyBound 2 (-5) [1,1,0,1,1,0,0,0,0,0,0] = 14 := by
  decide +kernel

theorem g68 : greedyBound 2 (-5) [0,0,0,1,1,0,0,0,0,0,0] = 11 := by
  decide +kernel

theorem g70 : greedyBound 2 (-5) [0,0,1,0,1,0,0,0,0,0,0] = 10 := by
  decide +kernel

theorem g74 : greedyBound 2 (-5) [0,0,0,0,1,0,0,0,0,0,0] = 6 := by
  decide +kernel

theorem g78 : greedyBound 2 (-5) [0,2,0,0,0,0,0,0,0,0,0] = 12 := by
  decide +kernel

theorem g82 : greedyBound 2 (-5) [1,0,2,1,0,0,0,0,0,0,0] = 19 := by
  decide +kernel

theorem g87 : greedyBound 2 (-5) [1,2,0,1,0,0,0,0,0,0,0] = 19 := by
  decide +kernel

theorem g94 : greedyBound 2 (-5) [0,0,0,2,2,0,0,0,0,0,0] = 22 := by
  decide +kernel

theorem g96 : greedyBound 2 (-5) [0,0,2,0,2,0,0,0,0,0,0] = 20 := by
  decide +kernel

theorem g100 : greedyBound 2 (-5) [0,0,0,0,2,0,0,0,0,0,0] = 12 := by
  decide +kernel

theorem g104 : greedyBound 2 (-5) [0,0,2,2,0,0,0,0,0,0,0] = 22 := by
  decide +kernel

theorem g109 : greedyBound 2 (-5) [0,0,0,3,0,0,0,0,0,0,0] = 18 := by
  decide +kernel

theorem g112 : greedyBound 2 (-5) [0,1,1,0,3,3,1,0,0,0,0] = 40 := by
  decide +kernel

theorem g116 : greedyBound 2 (-5) [0,0,0,0,3,0,0,0,0,0,0] = 18 := by
  decide +kernel

theorem g119 : greedyBound 2 (-5) [0,1,1,3,0,3,1,0,0,0,0] = 35 := by
  decide +kernel

theorem g123 : greedyBound 2 (-5) [0,0,0,0,0,3,0,0,0,0,0] = 18 := by
  decide +kernel

theorem g126 : greedyBound 2 (-5) [0,1,1,3,3,0,1,0,0,0,0] = 39 := by
  decide +kernel

theorem g131 : greedyBound 2 (-5) [0,0,0,0,2,2,0,0,0,0,0] = 22 := by
  decide +kernel

theorem g133 : greedyBound 2 (-5) [0,0,0,2,0,2,0,0,0,0,0] = 20 := by
  decide +kernel

theorem g137 : greedyBound 2 (-5) [0,0,0,0,0,2,0,0,0,0,0] = 12 := by
  decide +kernel

theorem g141 : greedyBound 2 (-5) [0,0,3,0,0,0,0,0,0,0,0] = 18 := by
  decide +kernel

theorem g144 : greedyBound 2 (-5) [0,1,0,3,3,1,1,0,0,0,0] = 39 := by
  decide +kernel

theorem g147 : greedyBound 2 (-5) [0,1,3,0,3,1,1,0,0,0,0] = 35 := by
  decide +kernel

theorem g150 : greedyBound 2 (-5) [0,1,3,3,0,1,1,0,0,0,0] = 40 := by
  decide +kernel

theorem g156 : greedyBound 2 (-5) [0,0,1,0,2,1,0,0,0,0,0] = 19 := by
  decide +kernel

theorem g160 : greedyBound 2 (-5) [0,0,1,2,0,1,0,0,0,0,0] = 19 := by
  decide +kernel

theorem g167 : greedyBound 2 (-5) [0,1,1,0,1,1,0,0,0,0,0] = 14 := by
  decide +kernel

theorem g171 : greedyBound 2 (-5) [0,0,0,0,1,1,0,0,0,0,0] = 11 := by
  decide +kernel

theorem g173 : greedyBound 2 (-5) [0,0,0,1,0,1,0,0,0,0,0] = 10 := by
  decide +kernel

theorem g177 : greedyBound 2 (-5) [0,0,0,0,0,1,0,0,0,0,0] = 6 := by
  decide +kernel

theorem g182 : greedyBound 2 (-5) [1,0,2,2,2,2,1,0,0,0,0] = 38 := by
  decide +kernel

theorem g184 : greedyBound 2 (-5) [1,2,0,2,2,2,1,0,0,0,0] = 35 := by
  decide +kernel

theorem g189 : greedyBound 2 (-5) [1,2,2,0,2,2,1,0,0,0,0] = 33 := by
  decide +kernel

theorem g192 : greedyBound 2 (-5) [1,2,2,2,0,2,1,0,0,0,0] = 35 := by
  decide +kernel

theorem g195 : greedyBound 2 (-5) [1,2,2,2,2,0,1,0,0,0,0] = 38 := by
  decide +kernel

theorem g201 : greedyBound 2 (-5) [0,0,0,1,0,2,1,0,0,0,0] = 19 := by
  decide +kernel

theorem g205 : greedyBound 2 (-5) [0,0,0,1,2,0,1,0,0,0,0] = 19 := by
  decide +kernel

theorem g212 : greedyBound 2 (-5) [0,0,1,1,0,1,1,0,0,0,0] = 14 := by
  decide +kernel

theorem g216 : greedyBound 2 (-5) [0,0,0,0,0,1,1,0,0,0,0] = 11 := by
  decide +kernel

theorem g218 : greedyBound 2 (-5) [0,0,0,0,1,0,1,0,0,0,0] = 10 := by
  decide +kernel

theorem g222 : greedyBound 2 (-5) [0,0,0,0,0,0,1,0,0,0,0] = 6 := by
  decide +kernel

theorem g226 : greedyBound 2 (-5) [0,2,0,2,0,0,0,0,0,0,0] = 20 := by
  decide +kernel

theorem g230 : greedyBound 2 (-5) [0,2,2,0,0,0,0,0,0,0,0] = 22 := by
  decide +kernel

theorem g233 : greedyBound 2 (-5) [1,1,0,3,3,1,0,0,0,0,0] = 40 := by
  decide +kernel

theorem g235 : greedyBound 2 (-5) [1,1,3,0,3,1,0,0,0,0,0] = 35 := by
  decide +kernel

theorem g237 : greedyBound 2 (-5) [1,1,3,3,0,1,0,0,0,0,0] = 39 := by
  decide +kernel

theorem g241 : greedyBound 2 (-5) [0,3,0,0,0,0,0,0,0,0,0] = 18 := by
  decide +kernel

end FelixHunt

namespace FelixHunt
set_option maxRecDepth 8000
set_option maxHeartbeats 0
theorem g243 : greedyBound 2 (-5) [1,0,3,3,1,1,0,0,0,0,0] = 39 := by
  decide +kernel

theorem g245 : greedyBound 2 (-5) [1,3,0,3,1,1,0,0,0,0,0] = 35 := by
  decide +kernel

theorem g248 : greedyBound 2 (-5) [1,3,3,0,1,1,0,0,0,0,0] = 40 := by
  decide +kernel

theorem g255 : greedyBound 2 (-5) [0,0,0,0,4,0,0,0,0,0,0] = 24 := by
  decide +kernel

theorem g261 : greedyBound 2 (-5) [0,0,0,2,0,4,2,0,0,0,0] = 38 := by
  decide +kernel

theorem g265 : greedyBound 2 (-5) [0,0,0,0,0,4,0,0,0,0,0] = 24 := by
  decide +kernel

theorem g269 : greedyBound 2 (-5) [0,0,0,2,4,0,2,0,0,0,0] = 38 := by
  decide +kernel

theorem g276 : greedyBound 2 (-5) [0,0,2,2,0,2,2,0,0,0,0] = 28 := by
  decide +kernel

theorem g280 : greedyBound 2 (-5) [0,0,0,0,0,2,2,0,0,0,0] = 22 := by
  decide +kernel

theorem g282 : greedyBound 2 (-5) [0,0,0,0,2,0,2,0,0,0,0] = 20 := by
  decide +kernel

theorem g286 : greedyBound 2 (-5) [0,0,0,0,0,0,2,0,0,0,0] = 12 := by
  decide +kernel

theorem g290 : greedyBound 2 (-5) [0,0,0,4,0,0,0,0,0,0,0] = 24 := by
  decide +kernel

theorem g294 : greedyBound 2 (-5) [0,0,2,0,4,2,0,0,0,0,0] = 38 := by
  decide +kernel

theorem g298 : greedyBound 2 (-5) [0,0,2,4,0,2,0,0,0,0,0] = 38 := by
  decide +kernel

theorem g303 : greedyBound 2 (-5) [0,0,0,0,3,3,0,0,0,0,0] = 33 := by
  decide +kernel

theorem g305 : greedyBound 2 (-5) [0,0,0,3,0,3,0,0,0,0,0] = 30 := by
  decide +kernel

theorem g308 : greedyBound 2 (-5) [0,0,0,3,3,0,0,0,0,0,0] = 33 := by
  decide +kernel

theorem g315 : greedyBound 2 (-5) [0,0,0,0,0,0,7,0,0,0,0] = 42 := by
  decide +kernel

theorem g318 : greedyBound 2 (-5) [0,1,2,2,4,6,0,4,1,0,0] = 73 := by
  decide +kernel

theorem g322 : greedyBound 2 (-5) [0,0,0,0,0,3,3,0,0,0,0] = 33 := by
  decide +kernel

theorem g324 : greedyBound 2 (-5) [0,0,0,0,3,0,3,0,0,0,0] = 30 := by
  decide +kernel

theorem g328 : greedyBound 2 (-5) [0,0,0,0,0,0,3,0,0,0,0] = 18 := by
  decide +kernel

theorem g333 : greedyBound 2 (-5) [0,0,0,0,0,6,0,0,0,0,0] = 36 := by
  decide +kernel

theorem g336 : greedyBound 2 (-5) [0,1,2,5,4,0,4,4,1,0,0] = 69 := by
  decide +kernel

theorem g341 : greedyBound 2 (-5) [0,0,0,0,0,0,3,3,0,0,0] = 33 := by
  decide +kernel

theorem g343 : greedyBound 2 (-5) [0,0,0,0,0,3,0,3,0,0,0] = 30 := by
  decide +kernel

theorem g347 : greedyBound 2 (-5) [0,0,0,0,0,0,0,3,0,0,0] = 18 := by
  decide +kernel

theorem g352 : greedyBound 2 (-5) [0,0,0,0,7,0,0,0,0,0,0] = 42 := by
  decide +kernel

theorem g357 : greedyBound 2 (-5) [0,1,2,5,0,6,4,1,1,0,0] = 72 := by
  decide +kernel

theorem g363 : greedyBound 2 (-5) [0,0,0,0,2,0,4,2,0,0,0] = 38 := by
  decide +kernel

theorem g367 : greedyBound 2 (-5) [0,0,0,0,0,0,4,0,0,0,0] = 24 := by
  decide +kernel

theorem g371 : greedyBound 2 (-5) [0,0,0,0,2,4,0,2,0,0,0] = 38 := by
  decide +kernel

theorem g378 : greedyBound 2 (-5) [0,0,0,2,2,0,2,2,0,0,0] = 28 := by
  decide +kernel

theorem g382 : greedyBound 2 (-5) [0,0,0,0,0,0,2,2,0,0,0] = 22 := by
  decide +kernel

theorem g384 : greedyBound 2 (-5) [0,0,0,0,0,2,0,2,0,0,0] = 20 := by
  decide +kernel

theorem g388 : greedyBound 2 (-5) [0,0,0,0,0,0,0,2,0,0,0] = 12 := by
  decide +kernel

theorem g392 : greedyBound 2 (-5) [0,0,3,0,3,0,0,0,0,0,0] = 30 := by
  decide +kernel

theorem g395 : greedyBound 2 (-5) [0,0,3,3,0,0,0,0,0,0,0] = 33 := by
  decide +kernel

theorem g398 : greedyBound 2 (-5) [0,0,0,0,0,7,0,0,0,0,0] = 42 := by
  decide +kernel

theorem g402 : greedyBound 2 (-5) [0,1,1,4,6,0,5,2,1,0,0] = 72 := by
  decide +kernel

theorem g406 : greedyBound 2 (-5) [0,0,0,0,6,0,0,0,0,0,0] = 36 := by
  decide +kernel

theorem g408 : greedyBound 2 (-5) [0,1,4,4,0,4,5,2,1,0,0] = 69 := by
  decide +kernel

theorem g412 : greedyBound 2 (-5) [0,0,0,7,0,0,0,0,0,0,0] = 42 := by
  decide +kernel

theorem g415 : greedyBound 2 (-5) [0,1,4,0,6,4,2,2,1,0,0] = 73 := by
  decide +kernel

theorem g420 : greedyBound 2 (-5) [0,0,1,1,0,3,3,1,0,0,0] = 40 := by
  decide +kernel

theorem g422 : greedyBound 2 (-5) [0,0,1,1,3,0,3,1,0,0,0] = 35 := by
  decide +kernel

theorem g424 : greedyBound 2 (-5) [0,0,1,1,3,3,0,1,0,0,0] = 39 := by
  decide +kernel

theorem g427 : greedyBound 2 (-5) [0,0,1,0,3,3,1,1,0,0,0] = 39 := by
  decide +kernel

theorem g429 : greedyBound 2 (-5) [0,0,1,3,0,3,1,1,0,0,0] = 35 := by
  decide +kernel

theorem g431 : greedyBound 2 (-5) [0,0,1,3,3,0,1,1,0,0,0] = 40 := by
  decide +kernel

theorem g436 : greedyBound 2 (-5) [0,1,0,2,2,2,2,1,0,0,0] = 38 := by
  decide +kernel

theorem g438 : greedyBound 2 (-5) [0,1,2,0,2,2,2,1,0,0,0] = 35 := by
  decide +kernel

theorem g443 : greedyBound 2 (-5) [0,1,2,2,0,2,2,1,0,0,0] = 33 := by
  decide +kernel

theorem g445 : greedyBound 2 (-5) [0,1,2,2,2,0,2,1,0,0,0] = 35 := by
  decide +kernel

theorem g448 : greedyBound 2 (-5) [0,1,2,2,2,2,0,1,0,0,0] = 38 := by
  decide +kernel

theorem g454 : greedyBound 2 (-5) [0,0,0,0,1,0,2,1,0,0,0] = 19 := by
  decide +kernel

theorem g458 : greedyBound 2 (-5) [0,0,0,0,1,2,0,1,0,0,0] = 19 := by
  decide +kernel

theorem g465 : greedyBound 2 (-5) [0,0,0,1,1,0,1,1,0,0,0] = 14 := by
  decide +kernel

theorem g469 : greedyBound 2 (-5) [0,0,0,0,0,0,1,1,0,0,0] = 11 := by
  decide +kernel

theorem g471 : greedyBound 2 (-5) [0,0,0,0,0,1,0,1,0,0,0] = 10 := by
  decide +kernel

end FelixHunt

namespace FelixHunt
set_option maxRecDepth 8000
set_option maxHeartbeats 0
theorem g475 : greedyBound 2 (-5) [0,0,0,0,0,0,0,1,0,0,0] = 6 := by
  decide +kernel

theorem g481 : greedyBound 2 (-5) [1,1,3,4,0,6,5,3,1,0,0] = 84 := by
  decide +kernel

theorem g484 : greedyBound 2 (-5) [1,1,3,4,6,0,5,3,1,0,0] = 81 := by
  decide +kernel

theorem g487 : greedyBound 2 (-5) [1,3,3,4,4,0,5,3,1,0,0] = 70 := by
  decide +kernel

theorem g493 : greedyBound 2 (-5) [0,0,5,0,0,0,0,0,0,0,0] = 30 := by
  decide +kernel

theorem g496 : greedyBound 2 (-5) [1,3,0,4,4,4,5,3,1,0,0] = 79 := by
  decide +kernel

theorem g501 : greedyBound 2 (-5) [0,0,0,0,0,0,5,0,0,0,0] = 30 := by
  decide +kernel

theorem g503 : greedyBound 2 (-5) [1,3,5,4,4,4,0,3,1,0,0] = 79 := by
  decide +kernel

theorem g507 : greedyBound 2 (-5) [0,0,0,6,0,0,0,0,0,0,0] = 36 := by
  decide +kernel

theorem g509 : greedyBound 2 (-5) [1,3,5,0,4,4,3,3,1,0,0] = 70 := by
  decide +kernel

theorem g512 : greedyBound 2 (-5) [1,3,5,0,6,4,3,1,1,0,0] = 81 := by
  decide +kernel

theorem g515 : greedyBound 2 (-5) [1,3,5,6,0,4,3,1,1,0,0] = 84 := by
  decide +kernel

theorem g520 : greedyBound 2 (-5) [0,0,0,1,1,0,3,3,1,0,0] = 40 := by
  decide +kernel

theorem g522 : greedyBound 2 (-5) [0,0,0,1,1,3,0,3,1,0,0] = 35 := by
  decide +kernel

theorem g524 : greedyBound 2 (-5) [0,0,0,1,1,3,3,0,1,0,0] = 39 := by
  decide +kernel

theorem g527 : greedyBound 2 (-5) [0,0,0,1,0,3,3,1,1,0,0] = 39 := by
  decide +kernel

theorem g529 : greedyBound 2 (-5) [0,0,0,1,3,0,3,1,1,0,0] = 35 := by
  decide +kernel

theorem g531 : greedyBound 2 (-5) [0,0,0,1,3,3,0,1,1,0,0] = 40 := by
  decide +kernel

theorem g536 : greedyBound 2 (-5) [0,0,1,0,2,2,2,2,1,0,0] = 38 := by
  decide +kernel

theorem g538 : greedyBound 2 (-5) [0,0,1,2,0,2,2,2,1,0,0] = 35 := by
  decide +kernel

theorem g541 : greedyBound 2 (-5) [0,0,1,2,2,0,2,2,1,0,0] = 33 := by
  decide +kernel

theorem g543 : greedyBound 2 (-5) [0,0,1,2,2,2,0,2,1,0,0] = 35 := by
  decide +kernel

theorem g546 : greedyBound 2 (-5) [0,0,1,2,2,2,2,0,1,0,0] = 38 := by
  decide +kernel

theorem g552 : greedyBound 2 (-5) [0,0,0,0,0,1,0,2,1,0,0] = 19 := by
  decide +kernel

theorem g556 : greedyBound 2 (-5) [0,0,0,0,0,1,2,0,1,0,0] = 19 := by
  decide +kernel

theorem g563 : greedyBound 2 (-5) [0,0,0,0,1,1,0,1,1,0,0] = 14 := by
  decide +kernel

theorem g567 : greedyBound 2 (-5) [0,0,0,0,0,0,0,1,1,0,0] = 11 := by
  decide +kernel

theorem g569 : greedyBound 2 (-5) [0,0,0,0,0,0,1,0,1,0,0] = 10 := by
  decide +kernel

theorem g573 : greedyBound 2 (-5) [0,0,0,0,0,0,0,0,1,0,0] = 6 := by
  decide +kernel

theorem g582 : greedyBound 2 (-5) [0,2,2,0,2,2,0,0,0,0,0] = 28 := by
  decide +kernel

theorem g586 : greedyBound 2 (-5) [0,0,4,0,0,0,0,0,0,0,0] = 24 := by
  decide +kernel

theorem g590 : greedyBound 2 (-5) [0,2,0,4,2,0,0,0,0,0,0] = 38 := by
  decide +kernel

theorem g595 : greedyBound 2 (-5) [0,2,4,0,2,0,0,0,0,0,0] = 38 := by
  decide +kernel

theorem g600 : greedyBound 2 (-5) [1,2,2,4,6,0,4,1,0,0,0] = 73 := by
  decide +kernel

theorem g604 : greedyBound 2 (-5) [1,2,5,4,0,4,4,1,0,0,0] = 69 := by
  decide +kernel

theorem g608 : greedyBound 2 (-5) [1,2,5,0,6,4,1,1,0,0,0] = 72 := by
  decide +kernel

theorem g612 : greedyBound 2 (-5) [0,3,0,3,0,0,0,0,0,0,0] = 30 := by
  decide +kernel

theorem g615 : greedyBound 2 (-5) [0,3,3,0,0,0,0,0,0,0,0] = 33 := by
  decide +kernel

theorem g619 : greedyBound 2 (-5) [1,1,4,6,0,5,2,1,0,0,0] = 72 := by
  decide +kernel

theorem g622 : greedyBound 2 (-5) [1,4,4,0,4,5,2,1,0,0,0] = 69 := by
  decide +kernel

theorem g626 : greedyBound 2 (-5) [0,0,7,0,0,0,0,0,0,0,0] = 42 := by
  decide +kernel

theorem g628 : greedyBound 2 (-5) [1,4,0,6,4,2,2,1,0,0,0] = 73 := by
  decide +kernel

theorem g637 : greedyBound 2 (-5) [0,0,0,0,0,4,4,0,0,0,0] = 44 := by
  decide +kernel

theorem g639 : greedyBound 2 (-5) [0,0,0,0,4,0,4,0,0,0,0] = 40 := by
  decide +kernel

theorem g643 : greedyBound 2 (-5) [0,0,0,0,4,4,0,0,0,0,0] = 44 := by
  decide +kernel

theorem g647 : greedyBound 2 (-5) [0,0,0,2,2,0,6,6,2,0,0] = 80 := by
  decide +kernel

theorem g650 : greedyBound 2 (-5) [0,0,0,0,0,0,6,0,0,0,0] = 36 := by
  decide +kernel

theorem g653 : greedyBound 2 (-5) [0,0,0,2,2,6,0,6,2,0,0] = 70 := by
  decide +kernel

theorem g657 : greedyBound 2 (-5) [0,0,0,0,0,0,0,6,0,0,0] = 36 := by
  decide +kernel

theorem g660 : greedyBound 2 (-5) [0,0,0,2,2,6,6,0,2,0,0] = 78 := by
  decide +kernel

theorem g665 : greedyBound 2 (-5) [0,0,0,0,0,0,4,4,0,0,0] = 44 := by
  decide +kernel

theorem g667 : greedyBound 2 (-5) [0,0,0,0,0,4,0,4,0,0,0] = 40 := by
  decide +kernel

theorem g671 : greedyBound 2 (-5) [0,0,0,0,0,0,0,4,0,0,0] = 24 := by
  decide +kernel

theorem g674 : greedyBound 2 (-5) [0,0,0,2,0,6,6,2,2,0,0] = 78 := by
  decide +kernel

theorem g676 : greedyBound 2 (-5) [0,0,0,2,6,0,6,2,2,0,0] = 70 := by
  decide +kernel

theorem g679 : greedyBound 2 (-5) [0,0,0,2,6,6,0,2,2,0,0] = 80 := by
  decide +kernel

theorem g684 : greedyBound 2 (-5) [0,0,2,0,4,4,4,4,2,0,0] = 76 := by
  decide +kernel

theorem g686 : greedyBound 2 (-5) [0,0,2,4,0,4,4,4,2,0,0] = 70 := by
  decide +kernel

theorem g691 : greedyBound 2 (-5) [0,0,2,4,4,0,4,4,2,0,0] = 66 := by
  decide +kernel

theorem g693 : greedyBound 2 (-5) [0,0,2,4,4,4,0,4,2,0,0] = 70 := by
  decide +kernel

end FelixHunt

namespace FelixHunt
set_option maxRecDepth 8000
set_option maxHeartbeats 0
theorem g696 : greedyBound 2 (-5) [0,0,2,4,4,4,4,0,2,0,0] = 76 := by
  decide +kernel

theorem g702 : greedyBound 2 (-5) [0,0,0,0,0,2,0,4,2,0,0] = 38 := by
  decide +kernel

theorem g706 : greedyBound 2 (-5) [0,0,0,0,0,2,4,0,2,0,0] = 38 := by
  decide +kernel

theorem g713 : greedyBound 2 (-5) [0,0,0,0,2,2,0,2,2,0,0] = 28 := by
  decide +kernel

theorem g717 : greedyBound 2 (-5) [0,0,0,0,0,0,0,2,2,0,0] = 22 := by
  decide +kernel

theorem g719 : greedyBound 2 (-5) [0,0,0,0,0,0,2,0,2,0,0] = 20 := by
  decide +kernel

theorem g723 : greedyBound 2 (-5) [0,0,0,0,0,0,0,0,2,0,0] = 12 := by
  decide +kernel

theorem g727 : greedyBound 2 (-5) [0,0,0,4,0,4,0,0,0,0,0] = 40 := by
  decide +kernel

theorem g731 : greedyBound 2 (-5) [0,0,0,4,4,0,0,0,0,0,0] = 44 := by
  decide +kernel

theorem g734 : greedyBound 2 (-5) [0,0,2,2,0,6,6,2,0,0,0] = 80 := by
  decide +kernel

theorem g736 : greedyBound 2 (-5) [0,0,2,2,6,0,6,2,0,0,0] = 70 := by
  decide +kernel

theorem g738 : greedyBound 2 (-5) [0,0,2,2,6,6,0,2,0,0,0] = 78 := by
  decide +kernel

theorem g741 : greedyBound 2 (-5) [0,0,2,0,6,6,2,2,0,0,0] = 78 := by
  decide +kernel

theorem g743 : greedyBound 2 (-5) [0,0,2,6,0,6,2,2,0,0,0] = 70 := by
  decide +kernel

theorem g746 : greedyBound 2 (-5) [0,0,2,6,6,0,2,2,0,0,0] = 80 := by
  decide +kernel

theorem g756 : greedyBound 2 (-5) [0,0,0,0,3,0,6,3,0,0,0] = 57 := by
  decide +kernel

theorem g761 : greedyBound 2 (-5) [0,0,0,0,3,6,0,3,0,0,0] = 57 := by
  decide +kernel

theorem g768 : greedyBound 2 (-5) [0,0,0,3,3,0,3,3,0,0,0] = 42 := by
  decide +kernel

theorem g773 : greedyBound 2 (-5) [0,0,0,3,0,6,3,0,0,0,0] = 57 := by
  decide +kernel

theorem g778 : greedyBound 2 (-5) [0,0,0,3,6,0,3,0,0,0,0] = 57 := by
  decide +kernel

theorem g784 : greedyBound 2 (-5) [0,0,0,0,0,0,0,7,7,0,0] = 77 := by
  decide +kernel

theorem g788 : greedyBound 2 (-5) [0,0,0,0,0,0,0,7,0,0,0] = 42 := by
  decide +kernel

theorem g790 : greedyBound 2 (-5) [0,0,0,0,0,0,7,0,7,0,0] = 70 := by
  decide +kernel

theorem g794 : greedyBound 2 (-5) [0,0,0,0,0,0,0,0,7,0,0] = 42 := by
  decide +kernel

theorem g797 : greedyBound 2 (-5) [0,0,0,0,0,0,7,7,0,0,0] = 77 := by
  decide +kernel

theorem g802 : greedyBound 2 (-5) [0,0,0,0,0,12,0,0,0,0,0] = 72 := by
  decide +kernel

theorem g805 : greedyBound 2 (-5) [0,1,3,5,8,0,10,10,5,5,1] = 151 := by
  decide +kernel

theorem g812 : greedyBound 2 (-5) [0,0,0,0,0,3,0,6,3,0,0] = 57 := by
  decide +kernel

theorem g816 : greedyBound 2 (-5) [0,0,0,0,0,3,6,0,3,0,0] = 57 := by
  decide +kernel

theorem g823 : greedyBound 2 (-5) [0,0,0,0,3,3,0,3,3,0,0] = 42 := by
  decide +kernel

theorem g827 : greedyBound 2 (-5) [0,0,0,0,0,0,0,3,3,0,0] = 33 := by
  decide +kernel

theorem g829 : greedyBound 2 (-5) [0,0,0,0,0,0,3,0,3,0,0] = 30 := by
  decide +kernel

theorem g833 : greedyBound 2 (-5) [0,0,0,0,0,0,0,0,3,0,0] = 18 := by
  decide +kernel

theorem g839 : greedyBound 2 (-5) [0,0,0,0,0,0,6,6,0,0,0] = 66 := by
  decide +kernel

theorem g841 : greedyBound 2 (-5) [0,0,0,0,0,6,0,6,0,0,0] = 60 := by
  decide +kernel

theorem g844 : greedyBound 2 (-5) [0,0,0,0,0,6,6,0,0,0,0] = 66 := by
  decide +kernel

theorem g849 : greedyBound 2 (-5) [0,0,0,0,11,0,0,0,0,0,0] = 66 := by
  decide +kernel

theorem g853 : greedyBound 2 (-5) [0,1,3,8,0,9,8,8,9,5,1] = 162 := by
  decide +kernel

theorem g860 : greedyBound 2 (-5) [0,0,0,0,0,0,3,0,6,3,0] = 57 := by
  decide +kernel

theorem g864 : greedyBound 2 (-5) [0,0,0,0,0,0,0,0,6,0,0] = 36 := by
  decide +kernel

theorem g868 : greedyBound 2 (-5) [0,0,0,0,0,0,3,6,0,3,0] = 57 := by
  decide +kernel

theorem g875 : greedyBound 2 (-5) [0,0,0,0,0,3,3,0,3,3,0] = 42 := by
  decide +kernel

theorem g879 : greedyBound 2 (-5) [0,0,0,0,0,0,0,0,3,3,0] = 33 := by
  decide +kernel

theorem g881 : greedyBound 2 (-5) [0,0,0,0,0,0,0,3,0,3,0] = 30 := by
  decide +kernel

theorem g885 : greedyBound 2 (-5) [0,0,0,0,0,0,0,0,0,3,0] = 18 := by
  decide +kernel

theorem g890 : greedyBound 2 (-5) [0,0,0,0,0,7,7,0,0,0,0] = 77 := by
  decide +kernel

theorem g892 : greedyBound 2 (-5) [0,0,0,0,7,0,7,0,0,0,0] = 70 := by
  decide +kernel

theorem g895 : greedyBound 2 (-5) [0,0,0,0,7,7,0,0,0,0,0] = 77 := by
  decide +kernel

theorem g899 : greedyBound 2 (-5) [0,0,0,0,0,11,0,0,0,0,0] = 66 := by
  decide +kernel

theorem g902 : greedyBound 2 (-5) [0,1,3,8,7,0,10,11,6,2,1] = 161 := by
  decide +kernel

theorem g908 : greedyBound 2 (-5) [0,0,0,0,0,0,0,11,0,0,0] = 66 := by
  decide +kernel

theorem g911 : greedyBound 2 (-5) [0,1,3,8,7,11,10,0,6,2,1] = 168 := by
  decide +kernel

theorem g916 : greedyBound 2 (-5) [0,0,0,0,2,2,0,6,6,2,0] = 80 := by
  decide +kernel

theorem g918 : greedyBound 2 (-5) [0,0,0,0,2,2,6,0,6,2,0] = 70 := by
  decide +kernel

theorem g920 : greedyBound 2 (-5) [0,0,0,0,2,2,6,6,0,2,0] = 78 := by
  decide +kernel

theorem g925 : greedyBound 2 (-5) [0,0,0,0,0,0,0,4,4,0,0] = 44 := by
  decide +kernel

theorem g927 : greedyBound 2 (-5) [0,0,0,0,0,0,4,0,4,0,0] = 40 := by
  decide +kernel

theorem g931 : greedyBound 2 (-5) [0,0,0,0,0,0,0,0,4,0,0] = 24 := by
  decide +kernel

theorem g934 : greedyBound 2 (-5) [0,0,0,0,2,0,6,6,2,2,0] = 78 := by
  decide +kernel

theorem g936 : greedyBound 2 (-5) [0,0,0,0,2,6,0,6,2,2,0] = 70 := by
  decide +kernel

end FelixHunt

namespace FelixHunt
set_option maxRecDepth 8000
set_option maxHeartbeats 0
theorem g938 : greedyBound 2 (-5) [0,0,0,0,2,6,6,0,2,2,0] = 80 := by
  decide +kernel

theorem g943 : greedyBound 2 (-5) [0,0,0,2,0,4,4,4,4,2,0] = 76 := by
  decide +kernel

theorem g945 : greedyBound 2 (-5) [0,0,0,2,4,0,4,4,4,2,0] = 70 := by
  decide +kernel

theorem g950 : greedyBound 2 (-5) [0,0,0,2,4,4,0,4,4,2,0] = 66 := by
  decide +kernel

theorem g952 : greedyBound 2 (-5) [0,0,0,2,4,4,4,0,4,2,0] = 70 := by
  decide +kernel

theorem g955 : greedyBound 2 (-5) [0,0,0,2,4,4,4,4,0,2,0] = 76 := by
  decide +kernel

theorem g961 : greedyBound 2 (-5) [0,0,0,0,0,0,2,0,4,2,0] = 38 := by
  decide +kernel

theorem g965 : greedyBound 2 (-5) [0,0,0,0,0,0,2,4,0,2,0] = 38 := by
  decide +kernel

theorem g972 : greedyBound 2 (-5) [0,0,0,0,0,2,2,0,2,2,0] = 28 := by
  decide +kernel

theorem g976 : greedyBound 2 (-5) [0,0,0,0,0,0,0,0,2,2,0] = 22 := by
  decide +kernel

theorem g978 : greedyBound 2 (-5) [0,0,0,0,0,0,0,2,0,2,0] = 20 := by
  decide +kernel

theorem g982 : greedyBound 2 (-5) [0,0,0,0,0,0,0,0,0,2,0] = 12 := by
  decide +kernel

theorem g991 : greedyBound 2 (-5) [0,0,3,3,0,3,3,0,0,0,0] = 42 := by
  decide +kernel

theorem g996 : greedyBound 2 (-5) [0,0,3,0,6,3,0,0,0,0,0] = 57 := by
  decide +kernel

theorem g1001 : greedyBound 2 (-5) [0,0,3,6,0,3,0,0,0,0,0] = 57 := by
  decide +kernel

theorem g1005 : greedyBound 2 (-5) [0,0,0,0,0,7,0,7,0,0,0] = 70 := by
  decide +kernel

theorem g1009 : greedyBound 2 (-5) [0,1,2,6,0,10,11,7,8,3,1] = 168 := by
  decide +kernel

theorem g1011 : greedyBound 2 (-5) [0,0,0,0,0,0,11,0,0,0,0] = 66 := by
  decide +kernel

theorem g1014 : greedyBound 2 (-5) [0,1,2,6,11,10,0,7,8,3,1] = 161 := by
  decide +kernel

theorem g1018 : greedyBound 2 (-5) [0,0,0,0,6,0,6,0,0,0,0] = 60 := by
  decide +kernel

theorem g1021 : greedyBound 2 (-5) [0,0,0,0,6,6,0,0,0,0,0] = 66 := by
  decide +kernel

theorem g1027 : greedyBound 2 (-5) [0,1,5,9,8,8,9,0,8,3,1] = 162 := by
  decide +kernel

theorem g1031 : greedyBound 2 (-5) [0,0,0,7,0,7,0,0,0,0,0] = 70 := by
  decide +kernel

theorem g1034 : greedyBound 2 (-5) [0,0,0,7,7,0,0,0,0,0,0] = 77 := by
  decide +kernel

theorem g1038 : greedyBound 2 (-5) [0,0,0,0,0,0,12,0,0,0,0] = 72 := by
  decide +kernel

theorem g1040 : greedyBound 2 (-5) [0,1,5,5,10,10,0,8,5,3,1] = 151 := by
  decide +kernel

theorem g1046 : greedyBound 2 (-5) [0,0,1,2,2,4,6,0,4,1,0] = 73 := by
  decide +kernel

theorem g1049 : greedyBound 2 (-5) [0,0,1,2,5,4,0,4,4,1,0] = 69 := by
  decide +kernel

theorem g1053 : greedyBound 2 (-5) [0,0,1,2,5,0,6,4,1,1,0] = 72 := by
  decide +kernel

theorem g1058 : greedyBound 2 (-5) [0,0,1,1,4,6,0,5,2,1,0] = 72 := by
  decide +kernel

theorem g1061 : greedyBound 2 (-5) [0,0,1,4,4,0,4,5,2,1,0] = 69 := by
  decide +kernel

theorem g1064 : greedyBound 2 (-5) [0,0,1,4,0,6,4,2,2,1,0] = 73 := by
  decide +kernel

theorem g1069 : greedyBound 2 (-5) [0,1,1,3,4,0,6,5,3,1,0] = 84 := by
  decide +kernel

theorem g1072 : greedyBound 2 (-5) [0,1,1,3,4,6,0,5,3,1,0] = 81 := by
  decide +kernel

theorem g1075 : greedyBound 2 (-5) [0,1,3,3,4,4,0,5,3,1,0] = 70 := by
  decide +kernel

theorem g1080 : greedyBound 2 (-5) [0,0,0,5,0,0,0,0,0,0,0] = 30 := by
  decide +kernel

theorem g1083 : greedyBound 2 (-5) [0,1,3,0,4,4,4,5,3,1,0] = 79 := by
  decide +kernel

theorem g1087 : greedyBound 2 (-5) [0,0,0,0,0,0,0,5,0,0,0] = 30 := by
  decide +kernel

theorem g1089 : greedyBound 2 (-5) [0,1,3,5,4,4,4,0,3,1,0] = 79 := by
  decide +kernel

theorem g1092 : greedyBound 2 (-5) [0,1,3,5,0,4,4,3,3,1,0] = 70 := by
  decide +kernel

theorem g1095 : greedyBound 2 (-5) [0,1,3,5,0,6,4,3,1,1,0] = 81 := by
  decide +kernel

theorem g1097 : greedyBound 2 (-5) [0,1,3,5,6,0,4,3,1,1,0] = 84 := by
  decide +kernel

theorem g1102 : greedyBound 2 (-5) [0,0,0,0,1,1,0,3,3,1,0] = 40 := by
  decide +kernel

theorem g1104 : greedyBound 2 (-5) [0,0,0,0,1,1,3,0,3,1,0] = 35 := by
  decide +kernel

theorem g1106 : greedyBound 2 (-5) [0,0,0,0,1,1,3,3,0,1,0] = 39 := by
  decide +kernel

theorem g1109 : greedyBound 2 (-5) [0,0,0,0,1,0,3,3,1,1,0] = 39 := by
  decide +kernel

theorem g1111 : greedyBound 2 (-5) [0,0,0,0,1,3,0,3,1,1,0] = 35 := by
  decide +kernel

theorem g1113 : greedyBound 2 (-5) [0,0,0,0,1,3,3,0,1,1,0] = 40 := by
  decide +kernel

theorem g1118 : greedyBound 2 (-5) [0,0,0,1,0,2,2,2,2,1,0] = 38 := by
  decide +kernel

theorem g1120 : greedyBound 2 (-5) [0,0,0,1,2,0,2,2,2,1,0] = 35 := by
  decide +kernel

theorem g1123 : greedyBound 2 (-5) [0,0,0,1,2,2,0,2,2,1,0] = 33 := by
  decide +kernel

theorem g1125 : greedyBound 2 (-5) [0,0,0,1,2,2,2,0,2,1,0] = 35 := by
  decide +kernel

theorem g1128 : greedyBound 2 (-5) [0,0,0,1,2,2,2,2,0,1,0] = 38 := by
  decide +kernel

theorem g1134 : greedyBound 2 (-5) [0,0,0,0,0,0,1,0,2,1,0] = 19 := by
  decide +kernel

theorem g1138 : greedyBound 2 (-5) [0,0,0,0,0,0,1,2,0,1,0] = 19 := by
  decide +kernel

theorem g1145 : greedyBound 2 (-5) [0,0,0,0,0,1,1,0,1,1,0] = 14 := by
  decide +kernel

theorem g1149 : greedyBound 2 (-5) [0,0,0,0,0,0,0,0,1,1,0] = 11 := by
  decide +kernel

theorem g1151 : greedyBound 2 (-5) [0,0,0,0,0,0,0,1,0,1,0] = 10 := by
  decide +kernel

theorem g1155 : greedyBound 2 (-5) [0,0,0,0,0,0,0,0,0,1,0] = 6 := by
  decide +kernel

theorem g1163 : greedyBound 2 (-5) [0,0,0,0,0,0,0,14,0,0,0] = 84 := by
  decide +kernel

end FelixHunt

namespace FelixHunt
set_option maxRecDepth 8000
set_option maxHeartbeats 0
theorem g1165 : greedyBound 2 (-5) [1,2,5,8,7,10,11,0,9,4,1] = 172 := by
  decide +kernel

theorem g1170 : greedyBound 2 (-5) [0,0,0,0,13,0,0,0,0,0,0] = 78 := by
  decide +kernel

theorem g1173 : greedyBound 2 (-5) [1,2,5,8,0,10,11,8,9,4,1] = 179 := by
  decide +kernel

theorem g1178 : greedyBound 2 (-5) [1,4,7,10,0,8,9,8,9,4,1] = 164 := by
  decide +kernel

theorem g1183 : greedyBound 2 (-5) [0,0,0,5,5,0,0,0,0,0,0] = 55 := by
  decide +kernel

theorem g1185 : greedyBound 2 (-5) [0,0,5,0,5,0,0,0,0,0,0] = 50 := by
  decide +kernel

theorem g1188 : greedyBound 2 (-5) [0,0,0,0,5,0,0,0,0,0,0] = 30 := by
  decide +kernel

theorem g1192 : greedyBound 2 (-5) [0,0,5,5,0,0,0,0,0,0,0] = 55 := by
  decide +kernel

theorem g1198 : greedyBound 2 (-5) [0,0,0,0,0,0,13,0,0,0,0] = 78 := by
  decide +kernel

theorem g1200 : greedyBound 2 (-5) [1,4,4,7,8,12,0,12,9,4,1] = 178 := by
  decide +kernel

theorem g1204 : greedyBound 2 (-5) [0,0,0,0,0,0,0,5,5,0,0] = 55 := by
  decide +kernel

theorem g1206 : greedyBound 2 (-5) [0,0,0,0,0,0,5,0,5,0,0] = 50 := by
  decide +kernel

theorem g1210 : greedyBound 2 (-5) [0,0,0,0,0,0,0,0,5,0,0] = 30 := by
  decide +kernel

theorem g1214 : greedyBound 2 (-5) [0,0,0,0,0,0,5,5,0,0,0] = 55 := by
  decide +kernel

theorem g1218 : greedyBound 2 (-5) [1,4,9,12,0,12,8,7,4,4,1] = 178 := by
  decide +kernel

theorem g1222 : greedyBound 2 (-5) [0,0,0,6,0,6,0,0,0,0,0] = 60 := by
  decide +kernel

theorem g1225 : greedyBound 2 (-5) [0,0,0,6,6,0,0,0,0,0,0] = 66 := by
  decide +kernel

theorem g1229 : greedyBound 2 (-5) [1,4,9,8,9,8,0,10,7,4,1] = 164 := by
  decide +kernel

theorem g1234 : greedyBound 2 (-5) [1,4,9,8,11,10,0,8,5,2,1] = 179 := by
  decide +kernel

theorem g1239 : greedyBound 2 (-5) [0,0,0,14,0,0,0,0,0,0,0] = 84 := by
  decide +kernel

theorem g1241 : greedyBound 2 (-5) [1,4,9,0,11,10,7,8,5,2,1] = 172 := by
  decide +kernel

theorem g1247 : greedyBound 2 (-5) [0,0,0,1,2,2,4,6,0,4,1] = 73 := by
  decide +kernel

theorem g1250 : greedyBound 2 (-5) [0,0,0,1,2,5,4,0,4,4,1] = 69 := by
  decide +kernel

theorem g1254 : greedyBound 2 (-5) [0,0,0,1,2,5,0,6,4,1,1] = 72 := by
  decide +kernel

theorem g1259 : greedyBound 2 (-5) [0,0,0,1,1,4,6,0,5,2,1] = 72 := by
  decide +kernel

theorem g1262 : greedyBound 2 (-5) [0,0,0,1,4,4,0,4,5,2,1] = 69 := by
  decide +kernel

theorem g1265 : greedyBound 2 (-5) [0,0,0,1,4,0,6,4,2,2,1] = 73 := by
  decide +kernel

theorem g1270 : greedyBound 2 (-5) [0,0,1,1,3,4,0,6,5,3,1] = 84 := by
  decide +kernel

theorem g1272 : greedyBound 2 (-5) [0,0,1,1,3,4,6,0,5,3,1] = 81 := by
  decide +kernel

theorem g1275 : greedyBound 2 (-5) [0,0,1,3,3,4,4,0,5,3,1] = 70 := by
  decide +kernel

theorem g1278 : greedyBound 2 (-5) [0,0,1,3,0,4,4,4,5,3,1] = 79 := by
  decide +kernel

theorem g1280 : greedyBound 2 (-5) [0,0,1,3,5,4,4,4,0,3,1] = 79 := by
  decide +kernel

theorem g1283 : greedyBound 2 (-5) [0,0,1,3,5,0,4,4,3,3,1] = 70 := by
  decide +kernel

theorem g1286 : greedyBound 2 (-5) [0,0,1,3,5,0,6,4,3,1,1] = 81 := by
  decide +kernel

theorem g1288 : greedyBound 2 (-5) [0,0,1,3,5,6,0,4,3,1,1] = 84 := by
  decide +kernel

theorem g1293 : greedyBound 2 (-5) [0,0,0,0,0,1,1,0,3,3,1] = 40 := by
  decide +kernel

theorem g1295 : greedyBound 2 (-5) [0,0,0,0,0,1,1,3,0,3,1] = 35 := by
  decide +kernel

theorem g1297 : greedyBound 2 (-5) [0,0,0,0,0,1,1,3,3,0,1] = 39 := by
  decide +kernel

theorem g1300 : greedyBound 2 (-5) [0,0,0,0,0,1,0,3,3,1,1] = 39 := by
  decide +kernel

theorem g1302 : greedyBound 2 (-5) [0,0,0,0,0,1,3,0,3,1,1] = 35 := by
  decide +kernel

theorem g1304 : greedyBound 2 (-5) [0,0,0,0,0,1,3,3,0,1,1] = 40 := by
  decide +kernel

theorem g1309 : greedyBound 2 (-5) [0,0,0,0,1,0,2,2,2,2,1] = 38 := by
  decide +kernel

theorem g1311 : greedyBound 2 (-5) [0,0,0,0,1,2,0,2,2,2,1] = 35 := by
  decide +kernel

theorem g1314 : greedyBound 2 (-5) [0,0,0,0,1,2,2,0,2,2,1] = 33 := by
  decide +kernel

theorem g1316 : greedyBound 2 (-5) [0,0,0,0,1,2,2,2,0,2,1] = 35 := by
  decide +kernel

theorem g1319 : greedyBound 2 (-5) [0,0,0,0,1,2,2,2,2,0,1] = 38 := by
  decide +kernel

theorem g1325 : greedyBound 2 (-5) [0,0,0,0,0,0,0,1,0,2,1] = 19 := by
  decide +kernel

theorem g1329 : greedyBound 2 (-5) [0,0,0,0,0,0,0,1,2,0,1] = 19 := by
  decide +kernel

theorem g1336 : greedyBound 2 (-5) [0,0,0,0,0,0,1,1,0,1,1] = 14 := by
  decide +kernel

theorem g1340 : greedyBound 2 (-5) [0,0,0,0,0,0,0,0,0,1,1] = 11 := by
  decide +kernel

theorem g1342 : greedyBound 2 (-5) [0,0,0,0,0,0,0,0,1,0,1] = 10 := by
  decide +kernel

theorem g1346 : greedyBound 2 (-5) [0,0,0,0,0,0,0,0,0,0,1] = 6 := by
  decide +kernel

theorem g1353 : greedyBound 2 (-5) [0,2,0,4,4,4,4,2,0,0,0] = 76 := by
  decide +kernel

theorem g1355 : greedyBound 2 (-5) [0,2,4,0,4,4,4,2,0,0,0] = 70 := by
  decide +kernel

theorem g1358 : greedyBound 2 (-5) [0,2,4,4,0,4,4,2,0,0,0] = 66 := by
  decide +kernel

theorem g1360 : greedyBound 2 (-5) [0,2,4,4,4,0,4,2,0,0,0] = 70 := by
  decide +kernel

theorem g1363 : greedyBound 2 (-5) [0,2,4,4,4,4,0,2,0,0,0] = 76 := by
  decide +kernel

theorem g1367 : greedyBound 2 (-5) [0,0,4,0,4,0,0,0,0,0,0] = 40 := by
  decide +kernel

theorem g1371 : greedyBound 2 (-5) [0,0,4,4,0,0,0,0,0,0,0] = 44 := by
  decide +kernel

theorem g1374 : greedyBound 2 (-5) [0,2,2,0,6,6,2,0,0,0,0] = 80 := by
  decide +kernel

end FelixHunt

namespace FelixHunt
set_option maxRecDepth 8000
set_option maxHeartbeats 0
theorem g1376 : greedyBound 2 (-5) [0,2,2,6,0,6,2,0,0,0,0] = 70 := by
  decide +kernel

theorem g1378 : greedyBound 2 (-5) [0,2,2,6,6,0,2,0,0,0,0] = 78 := by
  decide +kernel

theorem g1382 : greedyBound 2 (-5) [0,0,6,0,0,0,0,0,0,0,0] = 36 := by
  decide +kernel

theorem g1384 : greedyBound 2 (-5) [0,2,0,6,6,2,2,0,0,0,0] = 78 := by
  decide +kernel

theorem g1386 : greedyBound 2 (-5) [0,2,6,0,6,2,2,0,0,0,0] = 70 := by
  decide +kernel

theorem g1388 : greedyBound 2 (-5) [0,2,6,6,0,2,2,0,0,0,0] = 80 := by
  decide +kernel

theorem g1394 : greedyBound 2 (-5) [0,0,0,0,12,0,0,0,0,0,0] = 72 := by
  decide +kernel

theorem g1396 : greedyBound 2 (-5) [1,3,5,8,0,10,10,5,5,1,0] = 151 := by
  decide +kernel

theorem g1401 : greedyBound 2 (-5) [0,0,0,11,0,0,0,0,0,0,0] = 66 := by
  decide +kernel

theorem g1404 : greedyBound 2 (-5) [1,3,8,0,9,8,8,9,5,1,0] = 162 := by
  decide +kernel

theorem g1408 : greedyBound 2 (-5) [1,3,8,7,0,10,11,6,2,1,0] = 161 := by
  decide +kernel

theorem g1411 : greedyBound 2 (-5) [1,3,8,7,11,10,0,6,2,1,0] = 168 := by
  decide +kernel

theorem g1420 : greedyBound 2 (-5) [0,3,3,0,3,3,0,0,0,0,0] = 42 := by
  decide +kernel

theorem g1425 : greedyBound 2 (-5) [0,3,0,6,3,0,0,0,0,0,0] = 57 := by
  decide +kernel

theorem g1430 : greedyBound 2 (-5) [0,3,6,0,3,0,0,0,0,0,0] = 57 := by
  decide +kernel

theorem g1434 : greedyBound 2 (-5) [1,2,6,0,10,11,7,8,3,1,0] = 168 := by
  decide +kernel

theorem g1437 : greedyBound 2 (-5) [1,2,6,11,10,0,7,8,3,1,0] = 161 := by
  decide +kernel

theorem g1443 : greedyBound 2 (-5) [1,5,9,8,8,9,0,8,3,1,0] = 162 := by
  decide +kernel

theorem g1447 : greedyBound 2 (-5) [0,0,7,0,7,0,0,0,0,0,0] = 70 := by
  decide +kernel

theorem g1450 : greedyBound 2 (-5) [0,0,7,7,0,0,0,0,0,0,0] = 77 := by
  decide +kernel

theorem g1453 : greedyBound 2 (-5) [1,5,5,10,10,0,8,5,3,1,0] = 151 := by
  decide +kernel

end FelixHunt

namespace FelixHunt
set_option maxRecDepth 8000
set_option maxHeartbeats 0
theorem g26 : greedyBound 3 (-4) [1,0,0,0,0,0,0,0,0] = 26 := by
  have hp : predict [1,0,0,0,0,0,0,0,0] = [1,1,1,0,0,0,0,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [1,1,1,0,0,0,0,0,0,0,0]).filter (isMode (-5) [1,1,1,0,0,0,0,0,0,0,0]) = [-5,-4,-3] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [1,1,1,0,0,0,0,0,0,0,0]).filter (isMode (-5) [1,1,1,0,0,0,0,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-5) [1,1,1,0,0,0,0,0,0,0,0]) = 6 := g6
  have c0false : greedyBound 2 (-5) (branch false (-5) (-5) [1,1,1,0,0,0,0,0,0,0,0]) = 11 := g11
  have c1true : greedyBound 2 (-5) (branch true (-5) (-4) [1,1,1,0,0,0,0,0,0,0,0]) = 6 := g15
  have c1false : greedyBound 2 (-5) (branch false (-5) (-4) [1,1,1,0,0,0,0,0,0,0,0]) = 10 := g17
  have c2true : greedyBound 2 (-5) (branch true (-5) (-3) [1,1,1,0,0,0,0,0,0,0,0]) = 6 := g21
  have c2false : greedyBound 2 (-5) (branch false (-5) (-3) [1,1,1,0,0,0,0,0,0,0,0]) = 11 := g25
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g48 : greedyBound 3 (-4) [0,1,1,0,0,0,0,0,0] = 49 := by
  have hp : predict [0,1,1,0,0,0,0,0,0] = [0,1,2,2,1,0,0,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,1,2,2,1,0,0,0,0,0,0]).filter (isMode (-5) [0,1,2,2,1,0,0,0,0,0,0]) = [-3,-2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,1,2,2,1,0,0,0,0,0,0]).filter (isMode (-5) [0,1,2,2,1,0,0,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-3) [0,1,2,2,1,0,0,0,0,0,0]) = 12 := g31
  have c0false : greedyBound 2 (-5) (branch false (-5) (-3) [0,1,2,2,1,0,0,0,0,0,0]) = 19 := g38
  have c1true : greedyBound 2 (-5) (branch true (-5) (-2) [0,1,2,2,1,0,0,0,0,0,0]) = 12 := g42
  have c1false : greedyBound 2 (-5) (branch false (-5) (-2) [0,1,2,2,1,0,0,0,0,0,0]) = 19 := g47
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g58 : greedyBound 3 (-4) [0,1,0,0,0,0,0,0,0] = 26 := by
  have hp : predict [0,1,0,0,0,0,0,0,0] = [0,1,1,1,0,0,0,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,1,1,1,0,0,0,0,0,0,0]).filter (isMode (-5) [0,1,1,1,0,0,0,0,0,0,0]) = [-4,-3,-2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,1,1,1,0,0,0,0,0,0,0]).filter (isMode (-5) [0,1,1,1,0,0,0,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-4) [0,1,1,1,0,0,0,0,0,0,0]) = 6 := g15
  have c0false : greedyBound 2 (-5) (branch false (-5) (-4) [0,1,1,1,0,0,0,0,0,0,0]) = 11 := g51
  have c1true : greedyBound 2 (-5) (branch true (-5) (-3) [0,1,1,1,0,0,0,0,0,0,0]) = 6 := g21
  have c1false : greedyBound 2 (-5) (branch false (-5) (-3) [0,1,1,1,0,0,0,0,0,0,0]) = 10 := g53
  have c2true : greedyBound 2 (-5) (branch true (-5) (-2) [0,1,1,1,0,0,0,0,0,0,0]) = 6 := g57
  have c2false : greedyBound 2 (-5) (branch false (-5) (-2) [0,1,1,1,0,0,0,0,0,0,0]) = 11 := g11
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g65 : greedyBound 3 (-4) [1,0,1,0,0,0,0,0,0] = 44 := by
  have hp : predict [1,0,1,0,0,0,0,0,0] = [1,1,2,1,1,0,0,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [1,1,2,1,1,0,0,0,0,0,0]).filter (isMode (-5) [1,1,2,1,1,0,0,0,0,0,0]) = [-3] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [1,1,2,1,1,0,0,0,0,0,0]).filter (isMode (-5) [1,1,2,1,1,0,0,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-3) [1,1,2,1,1,0,0,0,0,0,0]) = 12 := g31
  have c0false : greedyBound 2 (-5) (branch false (-5) (-3) [1,1,2,1,1,0,0,0,0,0,0]) = 14 := g64
  rw [c0true, c0false]
  decide +kernel

theorem g75 : greedyBound 3 (-4) [0,0,1,0,0,0,0,0,0] = 26 := by
  have hp : predict [0,0,1,0,0,0,0,0,0] = [0,0,1,1,1,0,0,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,1,1,1,0,0,0,0,0,0]).filter (isMode (-5) [0,0,1,1,1,0,0,0,0,0,0]) = [-3,-2,-1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,1,1,1,0,0,0,0,0,0]).filter (isMode (-5) [0,0,1,1,1,0,0,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-3) [0,0,1,1,1,0,0,0,0,0,0]) = 6 := g21
  have c0false : greedyBound 2 (-5) (branch false (-5) (-3) [0,0,1,1,1,0,0,0,0,0,0]) = 11 := g68
  have c1true : greedyBound 2 (-5) (branch true (-5) (-2) [0,0,1,1,1,0,0,0,0,0,0]) = 6 := g57
  have c1false : greedyBound 2 (-5) (branch false (-5) (-2) [0,0,1,1,1,0,0,0,0,0,0]) = 10 := g70
  have c2true : greedyBound 2 (-5) (branch true (-5) (-1) [0,0,1,1,1,0,0,0,0,0,0]) = 6 := g74
  have c2false : greedyBound 2 (-5) (branch false (-5) (-1) [0,0,1,1,1,0,0,0,0,0,0]) = 11 := g51
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g88 : greedyBound 3 (-4) [1,1,0,0,0,0,0,0,0] = 49 := by
  have hp : predict [1,1,0,0,0,0,0,0,0] = [1,2,2,1,0,0,0,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [1,2,2,1,0,0,0,0,0,0,0]).filter (isMode (-5) [1,2,2,1,0,0,0,0,0,0,0]) = [-4,-3] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [1,2,2,1,0,0,0,0,0,0,0]).filter (isMode (-5) [1,2,2,1,0,0,0,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-4) [1,2,2,1,0,0,0,0,0,0,0]) = 12 := g78
  have c0false : greedyBound 2 (-5) (branch false (-5) (-4) [1,2,2,1,0,0,0,0,0,0,0]) = 19 := g82
  have c1true : greedyBound 2 (-5) (branch true (-5) (-3) [1,2,2,1,0,0,0,0,0,0,0]) = 12 := g31
  have c1false : greedyBound 2 (-5) (branch false (-5) (-3) [1,2,2,1,0,0,0,0,0,0,0]) = 19 := g87
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g105 : greedyBound 3 (-4) [0,0,2,0,0,0,0,0,0] = 52 := by
  have hp : predict [0,0,2,0,0,0,0,0,0] = [0,0,2,2,2,0,0,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,2,2,2,0,0,0,0,0,0]).filter (isMode (-5) [0,0,2,2,2,0,0,0,0,0,0]) = [-3,-2,-1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,2,2,2,0,0,0,0,0,0]).filter (isMode (-5) [0,0,2,2,2,0,0,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-3) [0,0,2,2,2,0,0,0,0,0,0]) = 12 := g31
  have c0false : greedyBound 2 (-5) (branch false (-5) (-3) [0,0,2,2,2,0,0,0,0,0,0]) = 22 := g94
  have c1true : greedyBound 2 (-5) (branch true (-5) (-2) [0,0,2,2,2,0,0,0,0,0,0]) = 12 := g42
  have c1false : greedyBound 2 (-5) (branch false (-5) (-2) [0,0,2,2,2,0,0,0,0,0,0]) = 20 := g96
  have c2true : greedyBound 2 (-5) (branch true (-5) (-1) [0,0,2,2,2,0,0,0,0,0,0]) = 12 := g100
  have c2false : greedyBound 2 (-5) (branch false (-5) (-1) [0,0,2,2,2,0,0,0,0,0,0]) = 22 := g104
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g127 : greedyBound 3 (-4) [0,1,0,2,1,0,0,0,0] = 85 := by
  have hp : predict [0,1,0,2,1,0,0,0,0] = [0,1,1,3,3,3,1,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,1,1,3,3,3,1,0,0,0,0]).filter (isMode (-5) [0,1,1,3,3,3,1,0,0,0,0]) = [-2,-1,0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,1,1,3,3,3,1,0,0,0,0]).filter (isMode (-5) [0,1,1,3,3,3,1,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-2) [0,1,1,3,3,3,1,0,0,0,0]) = 18 := g109
  have c0false : greedyBound 2 (-5) (branch false (-5) (-2) [0,1,1,3,3,3,1,0,0,0,0]) = 40 := g112
  have c1true : greedyBound 2 (-5) (branch true (-5) (-1) [0,1,1,3,3,3,1,0,0,0,0]) = 18 := g116
  have c1false : greedyBound 2 (-5) (branch false (-5) (-1) [0,1,1,3,3,3,1,0,0,0,0]) = 35 := g119
  have c2true : greedyBound 2 (-5) (branch true (-5) (0) [0,1,1,3,3,3,1,0,0,0,0]) = 18 := g123
  have c2false : greedyBound 2 (-5) (branch false (-5) (0) [0,1,1,3,3,3,1,0,0,0,0]) = 39 := g126
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g138 : greedyBound 3 (-4) [0,0,0,2,0,0,0,0,0] = 52 := by
  have hp : predict [0,0,0,2,0,0,0,0,0] = [0,0,0,2,2,2,0,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,2,2,2,0,0,0,0,0]).filter (isMode (-5) [0,0,0,2,2,2,0,0,0,0,0]) = [-2,-1,0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,2,2,2,0,0,0,0,0]).filter (isMode (-5) [0,0,0,2,2,2,0,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-2) [0,0,0,2,2,2,0,0,0,0,0]) = 12 := g42
  have c0false : greedyBound 2 (-5) (branch false (-5) (-2) [0,0,0,2,2,2,0,0,0,0,0]) = 22 := g131
  have c1true : greedyBound 2 (-5) (branch true (-5) (-1) [0,0,0,2,2,2,0,0,0,0,0]) = 12 := g100
  have c1false : greedyBound 2 (-5) (branch false (-5) (-1) [0,0,0,2,2,2,0,0,0,0,0]) = 20 := g133
  have c2true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,0,2,2,2,0,0,0,0,0]) = 12 := g137
  have c2false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,0,2,2,2,0,0,0,0,0]) = 22 := g94
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g151 : greedyBound 3 (-4) [0,1,2,0,1,0,0,0,0] = 85 := by
  have hp : predict [0,1,2,0,1,0,0,0,0] = [0,1,3,3,3,1,1,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,1,3,3,3,1,1,0,0,0,0]).filter (isMode (-5) [0,1,3,3,3,1,1,0,0,0,0]) = [-3,-2,-1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,1,3,3,3,1,1,0,0,0,0]).filter (isMode (-5) [0,1,3,3,3,1,1,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-3) [0,1,3,3,3,1,1,0,0,0,0]) = 18 := g141
  have c0false : greedyBound 2 (-5) (branch false (-5) (-3) [0,1,3,3,3,1,1,0,0,0,0]) = 39 := g144
  have c1true : greedyBound 2 (-5) (branch true (-5) (-2) [0,1,3,3,3,1,1,0,0,0,0]) = 18 := g109
  have c1false : greedyBound 2 (-5) (branch false (-5) (-2) [0,1,3,3,3,1,1,0,0,0,0]) = 35 := g147
  have c2true : greedyBound 2 (-5) (branch true (-5) (-1) [0,1,3,3,3,1,1,0,0,0,0]) = 18 := g116
  have c2false : greedyBound 2 (-5) (branch false (-5) (-1) [0,1,3,3,3,1,1,0,0,0,0]) = 40 := g150
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g161 : greedyBound 3 (-4) [0,0,1,1,0,0,0,0,0] = 49 := by
  have hp : predict [0,0,1,1,0,0,0,0,0] = [0,0,1,2,2,1,0,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,1,2,2,1,0,0,0,0,0]).filter (isMode (-5) [0,0,1,2,2,1,0,0,0,0,0]) = [-2,-1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,1,2,2,1,0,0,0,0,0]).filter (isMode (-5) [0,0,1,2,2,1,0,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-2) [0,0,1,2,2,1,0,0,0,0,0]) = 12 := g42
  have c0false : greedyBound 2 (-5) (branch false (-5) (-2) [0,0,1,2,2,1,0,0,0,0,0]) = 19 := g156
  have c1true : greedyBound 2 (-5) (branch true (-5) (-1) [0,0,1,2,2,1,0,0,0,0,0]) = 12 := g100
  have c1false : greedyBound 2 (-5) (branch false (-5) (-1) [0,0,1,2,2,1,0,0,0,0,0]) = 19 := g160
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g168 : greedyBound 3 (-4) [0,1,0,1,0,0,0,0,0] = 44 := by
  have hp : predict [0,1,0,1,0,0,0,0,0] = [0,1,1,2,1,1,0,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,1,1,2,1,1,0,0,0,0,0]).filter (isMode (-5) [0,1,1,2,1,1,0,0,0,0,0]) = [-2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,1,1,2,1,1,0,0,0,0,0]).filter (isMode (-5) [0,1,1,2,1,1,0,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-2) [0,1,1,2,1,1,0,0,0,0,0]) = 12 := g42
  have c0false : greedyBound 2 (-5) (branch false (-5) (-2) [0,1,1,2,1,1,0,0,0,0,0]) = 14 := g167
  rw [c0true, c0false]
  decide +kernel

theorem g178 : greedyBound 3 (-4) [0,0,0,1,0,0,0,0,0] = 26 := by
  have hp : predict [0,0,0,1,0,0,0,0,0] = [0,0,0,1,1,1,0,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,1,1,1,0,0,0,0,0]).filter (isMode (-5) [0,0,0,1,1,1,0,0,0,0,0]) = [-2,-1,0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,1,1,1,0,0,0,0,0]).filter (isMode (-5) [0,0,0,1,1,1,0,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-2) [0,0,0,1,1,1,0,0,0,0,0]) = 6 := g57
  have c0false : greedyBound 2 (-5) (branch false (-5) (-2) [0,0,0,1,1,1,0,0,0,0,0]) = 11 := g171
  have c1true : greedyBound 2 (-5) (branch true (-5) (-1) [0,0,0,1,1,1,0,0,0,0,0]) = 6 := g74
  have c1false : greedyBound 2 (-5) (branch false (-5) (-1) [0,0,0,1,1,1,0,0,0,0,0]) = 10 := g173
  have c2true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,0,1,1,1,0,0,0,0,0]) = 6 := g177
  have c2false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,0,1,1,1,0,0,0,0,0]) = 11 := g68
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g196 : greedyBound 3 (-4) [1,1,0,1,1,0,0,0,0] = 68 := by
  have hp : predict [1,1,0,1,1,0,0,0,0] = [1,2,2,2,2,2,1,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [1,2,2,2,2,2,1,0,0,0,0]).filter (isMode (-5) [1,2,2,2,2,2,1,0,0,0,0]) = [-4,-3,-2,-1,0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [1,2,2,2,2,2,1,0,0,0,0]).filter (isMode (-5) [1,2,2,2,2,2,1,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-4) [1,2,2,2,2,2,1,0,0,0,0]) = 12 := g78
  have c0false : greedyBound 2 (-5) (branch false (-5) (-4) [1,2,2,2,2,2,1,0,0,0,0]) = 38 := g182
  have c1true : greedyBound 2 (-5) (branch true (-5) (-3) [1,2,2,2,2,2,1,0,0,0,0]) = 12 := g31
  have c1false : greedyBound 2 (-5) (branch false (-5) (-3) [1,2,2,2,2,2,1,0,0,0,0]) = 35 := g184
  have c2true : greedyBound 2 (-5) (branch true (-5) (-2) [1,2,2,2,2,2,1,0,0,0,0]) = 12 := g42
  have c2false : greedyBound 2 (-5) (branch false (-5) (-2) [1,2,2,2,2,2,1,0,0,0,0]) = 33 := g189
  have c3true : greedyBound 2 (-5) (branch true (-5) (-1) [1,2,2,2,2,2,1,0,0,0,0]) = 12 := g100
  have c3false : greedyBound 2 (-5) (branch false (-5) (-1) [1,2,2,2,2,2,1,0,0,0,0]) = 35 := g192
  have c4true : greedyBound 2 (-5) (branch true (-5) (0) [1,2,2,2,2,2,1,0,0,0,0]) = 12 := g137
  have c4false : greedyBound 2 (-5) (branch false (-5) (0) [1,2,2,2,2,2,1,0,0,0,0]) = 38 := g195
  rw [c0true, c0false, c1true, c1false, c2true, c2false, c3true, c3false, c4true, c4false]
  decide +kernel

theorem g206 : greedyBound 3 (-4) [0,0,0,1,1,0,0,0,0] = 49 := by
  have hp : predict [0,0,0,1,1,0,0,0,0] = [0,0,0,1,2,2,1,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,1,2,2,1,0,0,0,0]).filter (isMode (-5) [0,0,0,1,2,2,1,0,0,0,0]) = [-1,0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,1,2,2,1,0,0,0,0]).filter (isMode (-5) [0,0,0,1,2,2,1,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-1) [0,0,0,1,2,2,1,0,0,0,0]) = 12 := g100
  have c0false : greedyBound 2 (-5) (branch false (-5) (-1) [0,0,0,1,2,2,1,0,0,0,0]) = 19 := g201
  have c1true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,0,1,2,2,1,0,0,0,0]) = 12 := g137
  have c1false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,0,1,2,2,1,0,0,0,0]) = 19 := g205
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g213 : greedyBound 3 (-4) [0,0,1,0,1,0,0,0,0] = 44 := by
  have hp : predict [0,0,1,0,1,0,0,0,0] = [0,0,1,1,2,1,1,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,1,1,2,1,1,0,0,0,0]).filter (isMode (-5) [0,0,1,1,2,1,1,0,0,0,0]) = [-1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,1,1,2,1,1,0,0,0,0]).filter (isMode (-5) [0,0,1,1,2,1,1,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-1) [0,0,1,1,2,1,1,0,0,0,0]) = 12 := g100
  have c0false : greedyBound 2 (-5) (branch false (-5) (-1) [0,0,1,1,2,1,1,0,0,0,0]) = 14 := g212
  rw [c0true, c0false]
  decide +kernel

theorem g223 : greedyBound 3 (-4) [0,0,0,0,1,0,0,0,0] = 26 := by
  have hp : predict [0,0,0,0,1,0,0,0,0] = [0,0,0,0,1,1,1,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,1,1,1,0,0,0,0]).filter (isMode (-5) [0,0,0,0,1,1,1,0,0,0,0]) = [-1,0,1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,1,1,1,0,0,0,0]).filter (isMode (-5) [0,0,0,0,1,1,1,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-1) [0,0,0,0,1,1,1,0,0,0,0]) = 6 := g74
  have c0false : greedyBound 2 (-5) (branch false (-5) (-1) [0,0,0,0,1,1,1,0,0,0,0]) = 11 := g216
  have c1true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,0,0,1,1,1,0,0,0,0]) = 6 := g177
  have c1false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,0,0,1,1,1,0,0,0,0]) = 10 := g218
  have c2true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,0,0,1,1,1,0,0,0,0]) = 6 := g222
  have c2false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,0,0,1,1,1,0,0,0,0]) = 11 := g171
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g231 : greedyBound 3 (-4) [0,2,0,0,0,0,0,0,0] = 52 := by
  have hp : predict [0,2,0,0,0,0,0,0,0] = [0,2,2,2,0,0,0,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,2,2,2,0,0,0,0,0,0,0]).filter (isMode (-5) [0,2,2,2,0,0,0,0,0,0,0]) = [-4,-3,-2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,2,2,2,0,0,0,0,0,0,0]).filter (isMode (-5) [0,2,2,2,0,0,0,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-4) [0,2,2,2,0,0,0,0,0,0,0]) = 12 := g78
  have c0false : greedyBound 2 (-5) (branch false (-5) (-4) [0,2,2,2,0,0,0,0,0,0,0]) = 22 := g104
  have c1true : greedyBound 2 (-5) (branch true (-5) (-3) [0,2,2,2,0,0,0,0,0,0,0]) = 12 := g31
  have c1false : greedyBound 2 (-5) (branch false (-5) (-3) [0,2,2,2,0,0,0,0,0,0,0]) = 20 := g226
  have c2true : greedyBound 2 (-5) (branch true (-5) (-2) [0,2,2,2,0,0,0,0,0,0,0]) = 12 := g42
  have c2false : greedyBound 2 (-5) (branch false (-5) (-2) [0,2,2,2,0,0,0,0,0,0,0]) = 22 := g230
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g238 : greedyBound 3 (-4) [1,0,2,1,0,0,0,0,0] = 85 := by
  have hp : predict [1,0,2,1,0,0,0,0,0] = [1,1,3,3,3,1,0,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [1,1,3,3,3,1,0,0,0,0,0]).filter (isMode (-5) [1,1,3,3,3,1,0,0,0,0,0]) = [-3,-2,-1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [1,1,3,3,3,1,0,0,0,0,0]).filter (isMode (-5) [1,1,3,3,3,1,0,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-3) [1,1,3,3,3,1,0,0,0,0,0]) = 18 := g141
  have c0false : greedyBound 2 (-5) (branch false (-5) (-3) [1,1,3,3,3,1,0,0,0,0,0]) = 40 := g233
  have c1true : greedyBound 2 (-5) (branch true (-5) (-2) [1,1,3,3,3,1,0,0,0,0,0]) = 18 := g109
  have c1false : greedyBound 2 (-5) (branch false (-5) (-2) [1,1,3,3,3,1,0,0,0,0,0]) = 35 := g235
  have c2true : greedyBound 2 (-5) (branch true (-5) (-1) [1,1,3,3,3,1,0,0,0,0,0]) = 18 := g116
  have c2false : greedyBound 2 (-5) (branch false (-5) (-1) [1,1,3,3,3,1,0,0,0,0,0]) = 39 := g237
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g249 : greedyBound 3 (-4) [1,2,0,1,0,0,0,0,0] = 85 := by
  have hp : predict [1,2,0,1,0,0,0,0,0] = [1,3,3,3,1,1,0,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [1,3,3,3,1,1,0,0,0,0,0]).filter (isMode (-5) [1,3,3,3,1,1,0,0,0,0,0]) = [-4,-3,-2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [1,3,3,3,1,1,0,0,0,0,0]).filter (isMode (-5) [1,3,3,3,1,1,0,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-4) [1,3,3,3,1,1,0,0,0,0,0]) = 18 := g241
  have c0false : greedyBound 2 (-5) (branch false (-5) (-4) [1,3,3,3,1,1,0,0,0,0,0]) = 39 := g243
  have c1true : greedyBound 2 (-5) (branch true (-5) (-3) [1,3,3,3,1,1,0,0,0,0,0]) = 18 := g141
  have c1false : greedyBound 2 (-5) (branch false (-5) (-3) [1,3,3,3,1,1,0,0,0,0,0]) = 35 := g245
  have c2true : greedyBound 2 (-5) (branch true (-5) (-2) [1,3,3,3,1,1,0,0,0,0,0]) = 18 := g109
  have c2false : greedyBound 2 (-5) (branch false (-5) (-2) [1,3,3,3,1,1,0,0,0,0,0]) = 40 := g248
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g270 : greedyBound 3 (-4) [0,0,0,2,2,0,0,0,0] = 98 := by
  have hp : predict [0,0,0,2,2,0,0,0,0] = [0,0,0,2,4,4,2,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,2,4,4,2,0,0,0,0]).filter (isMode (-5) [0,0,0,2,4,4,2,0,0,0,0]) = [-1,0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,2,4,4,2,0,0,0,0]).filter (isMode (-5) [0,0,0,2,4,4,2,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-1) [0,0,0,2,4,4,2,0,0,0,0]) = 24 := g255
  have c0false : greedyBound 2 (-5) (branch false (-5) (-1) [0,0,0,2,4,4,2,0,0,0,0]) = 38 := g261
  have c1true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,0,2,4,4,2,0,0,0,0]) = 24 := g265
  have c1false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,0,2,4,4,2,0,0,0,0]) = 38 := g269
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g277 : greedyBound 3 (-4) [0,0,2,0,2,0,0,0,0] = 88 := by
  have hp : predict [0,0,2,0,2,0,0,0,0] = [0,0,2,2,4,2,2,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,2,2,4,2,2,0,0,0,0]).filter (isMode (-5) [0,0,2,2,4,2,2,0,0,0,0]) = [-1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,2,2,4,2,2,0,0,0,0]).filter (isMode (-5) [0,0,2,2,4,2,2,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-1) [0,0,2,2,4,2,2,0,0,0,0]) = 24 := g255
  have c0false : greedyBound 2 (-5) (branch false (-5) (-1) [0,0,2,2,4,2,2,0,0,0,0]) = 28 := g276
  rw [c0true, c0false]
  decide +kernel

theorem g287 : greedyBound 3 (-4) [0,0,0,0,2,0,0,0,0] = 52 := by
  have hp : predict [0,0,0,0,2,0,0,0,0] = [0,0,0,0,2,2,2,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,2,2,2,0,0,0,0]).filter (isMode (-5) [0,0,0,0,2,2,2,0,0,0,0]) = [-1,0,1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,2,2,2,0,0,0,0]).filter (isMode (-5) [0,0,0,0,2,2,2,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-1) [0,0,0,0,2,2,2,0,0,0,0]) = 12 := g100
  have c0false : greedyBound 2 (-5) (branch false (-5) (-1) [0,0,0,0,2,2,2,0,0,0,0]) = 22 := g280
  have c1true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,0,0,2,2,2,0,0,0,0]) = 12 := g137
  have c1false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,0,0,2,2,2,0,0,0,0]) = 20 := g282
  have c2true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,0,0,2,2,2,0,0,0,0]) = 12 := g286
  have c2false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,0,0,2,2,2,0,0,0,0]) = 22 := g131
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g299 : greedyBound 3 (-4) [0,0,2,2,0,0,0,0,0] = 98 := by
  have hp : predict [0,0,2,2,0,0,0,0,0] = [0,0,2,4,4,2,0,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,2,4,4,2,0,0,0,0,0]).filter (isMode (-5) [0,0,2,4,4,2,0,0,0,0,0]) = [-2,-1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,2,4,4,2,0,0,0,0,0]).filter (isMode (-5) [0,0,2,4,4,2,0,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-2) [0,0,2,4,4,2,0,0,0,0,0]) = 24 := g290
  have c0false : greedyBound 2 (-5) (branch false (-5) (-2) [0,0,2,4,4,2,0,0,0,0,0]) = 38 := g294
  have c1true : greedyBound 2 (-5) (branch true (-5) (-1) [0,0,2,4,4,2,0,0,0,0,0]) = 24 := g255
  have c1false : greedyBound 2 (-5) (branch false (-5) (-1) [0,0,2,4,4,2,0,0,0,0,0]) = 38 := g298
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g309 : greedyBound 3 (-4) [0,0,0,3,0,0,0,0,0] = 78 := by
  have hp : predict [0,0,0,3,0,0,0,0,0] = [0,0,0,3,3,3,0,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,3,3,3,0,0,0,0,0]).filter (isMode (-5) [0,0,0,3,3,3,0,0,0,0,0]) = [-2,-1,0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,3,3,3,0,0,0,0,0]).filter (isMode (-5) [0,0,0,3,3,3,0,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-2) [0,0,0,3,3,3,0,0,0,0,0]) = 18 := g109
  have c0false : greedyBound 2 (-5) (branch false (-5) (-2) [0,0,0,3,3,3,0,0,0,0,0]) = 33 := g303
  have c1true : greedyBound 2 (-5) (branch true (-5) (-1) [0,0,0,3,3,3,0,0,0,0,0]) = 18 := g116
  have c1false : greedyBound 2 (-5) (branch false (-5) (-1) [0,0,0,3,3,3,0,0,0,0,0]) = 30 := g305
  have c2true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,0,3,3,3,0,0,0,0,0]) = 18 := g123
  have c2false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,0,3,3,3,0,0,0,0,0]) = 33 := g308
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g319 : greedyBound 3 (-4) [0,1,1,0,3,3,1,0,0] = 178 := by
  have hp : predict [0,1,1,0,3,3,1,0,0] = [0,1,2,2,4,6,7,4,1,0,0] := by decide +kernel
  have hc : (options (-5) [0,1,2,2,4,6,7,4,1,0,0]).filter (isMode (-5) [0,1,2,2,4,6,7,4,1,0,0]) = [1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,1,2,2,4,6,7,4,1,0,0]).filter (isMode (-5) [0,1,2,2,4,6,7,4,1,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (1) [0,1,2,2,4,6,7,4,1,0,0]) = 42 := g315
  have c0false : greedyBound 2 (-5) (branch false (-5) (1) [0,1,2,2,4,6,7,4,1,0,0]) = 73 := g318
  rw [c0true, c0false]
  decide +kernel

theorem g329 : greedyBound 3 (-4) [0,0,0,0,3,0,0,0,0] = 78 := by
  have hp : predict [0,0,0,0,3,0,0,0,0] = [0,0,0,0,3,3,3,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,3,3,3,0,0,0,0]).filter (isMode (-5) [0,0,0,0,3,3,3,0,0,0,0]) = [-1,0,1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,3,3,3,0,0,0,0]).filter (isMode (-5) [0,0,0,0,3,3,3,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-1) [0,0,0,0,3,3,3,0,0,0,0]) = 18 := g116
  have c0false : greedyBound 2 (-5) (branch false (-5) (-1) [0,0,0,0,3,3,3,0,0,0,0]) = 33 := g322
  have c1true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,0,0,3,3,3,0,0,0,0]) = 18 := g123
  have c1false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,0,0,3,3,3,0,0,0,0]) = 30 := g324
  have c2true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,0,0,3,3,3,0,0,0,0]) = 18 := g328
  have c2false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,0,0,3,3,3,0,0,0,0]) = 33 := g303
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g337 : greedyBound 3 (-4) [0,1,1,3,0,3,1,0,0] = 159 := by
  have hp : predict [0,1,1,3,0,3,1,0,0] = [0,1,2,5,4,6,4,4,1,0,0] := by decide +kernel
  have hc : (options (-5) [0,1,2,5,4,6,4,4,1,0,0]).filter (isMode (-5) [0,1,2,5,4,6,4,4,1,0,0]) = [0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,1,2,5,4,6,4,4,1,0,0]).filter (isMode (-5) [0,1,2,5,4,6,4,4,1,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (0) [0,1,2,5,4,6,4,4,1,0,0]) = 36 := g333
  have c0false : greedyBound 2 (-5) (branch false (-5) (0) [0,1,2,5,4,6,4,4,1,0,0]) = 69 := g336
  rw [c0true, c0false]
  decide +kernel

theorem g348 : greedyBound 3 (-4) [0,0,0,0,0,3,0,0,0] = 78 := by
  have hp : predict [0,0,0,0,0,3,0,0,0] = [0,0,0,0,0,3,3,3,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,0,3,3,3,0,0,0]).filter (isMode (-5) [0,0,0,0,0,3,3,3,0,0,0]) = [0,1,2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,0,3,3,3,0,0,0]).filter (isMode (-5) [0,0,0,0,0,3,3,3,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,0,0,0,3,3,3,0,0,0]) = 18 := g123
  have c0false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,0,0,0,3,3,3,0,0,0]) = 33 := g341
  have c1true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,0,0,0,3,3,3,0,0,0]) = 18 := g328
  have c1false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,0,0,0,3,3,3,0,0,0]) = 30 := g343
  have c2true : greedyBound 2 (-5) (branch true (-5) (2) [0,0,0,0,0,3,3,3,0,0,0]) = 18 := g347
  have c2false : greedyBound 2 (-5) (branch false (-5) (2) [0,0,0,0,0,3,3,3,0,0,0]) = 33 := g322
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g358 : greedyBound 3 (-4) [0,1,1,3,3,0,1,0,0] = 177 := by
  have hp : predict [0,1,1,3,3,0,1,0,0] = [0,1,2,5,7,6,4,1,1,0,0] := by decide +kernel
  have hc : (options (-5) [0,1,2,5,7,6,4,1,1,0,0]).filter (isMode (-5) [0,1,2,5,7,6,4,1,1,0,0]) = [-1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,1,2,5,7,6,4,1,1,0,0]).filter (isMode (-5) [0,1,2,5,7,6,4,1,1,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-1) [0,1,2,5,7,6,4,1,1,0,0]) = 42 := g352
  have c0false : greedyBound 2 (-5) (branch false (-5) (-1) [0,1,2,5,7,6,4,1,1,0,0]) = 72 := g357
  rw [c0true, c0false]
  decide +kernel

theorem g372 : greedyBound 3 (-4) [0,0,0,0,2,2,0,0,0] = 98 := by
  have hp : predict [0,0,0,0,2,2,0,0,0] = [0,0,0,0,2,4,4,2,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,2,4,4,2,0,0,0]).filter (isMode (-5) [0,0,0,0,2,4,4,2,0,0,0]) = [0,1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,2,4,4,2,0,0,0]).filter (isMode (-5) [0,0,0,0,2,4,4,2,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,0,0,2,4,4,2,0,0,0]) = 24 := g265
  have c0false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,0,0,2,4,4,2,0,0,0]) = 38 := g363
  have c1true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,0,0,2,4,4,2,0,0,0]) = 24 := g367
  have c1false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,0,0,2,4,4,2,0,0,0]) = 38 := g371
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g379 : greedyBound 3 (-4) [0,0,0,2,0,2,0,0,0] = 88 := by
  have hp : predict [0,0,0,2,0,2,0,0,0] = [0,0,0,2,2,4,2,2,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,2,2,4,2,2,0,0,0]).filter (isMode (-5) [0,0,0,2,2,4,2,2,0,0,0]) = [0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,2,2,4,2,2,0,0,0]).filter (isMode (-5) [0,0,0,2,2,4,2,2,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,0,2,2,4,2,2,0,0,0]) = 24 := g265
  have c0false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,0,2,2,4,2,2,0,0,0]) = 28 := g378
  rw [c0true, c0false]
  decide +kernel

theorem g389 : greedyBound 3 (-4) [0,0,0,0,0,2,0,0,0] = 52 := by
  have hp : predict [0,0,0,0,0,2,0,0,0] = [0,0,0,0,0,2,2,2,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,0,2,2,2,0,0,0]).filter (isMode (-5) [0,0,0,0,0,2,2,2,0,0,0]) = [0,1,2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,0,2,2,2,0,0,0]).filter (isMode (-5) [0,0,0,0,0,2,2,2,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,0,0,0,2,2,2,0,0,0]) = 12 := g137
  have c0false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,0,0,0,2,2,2,0,0,0]) = 22 := g382
  have c1true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,0,0,0,2,2,2,0,0,0]) = 12 := g286
  have c1false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,0,0,0,2,2,2,0,0,0]) = 20 := g384
  have c2true : greedyBound 2 (-5) (branch true (-5) (2) [0,0,0,0,0,2,2,2,0,0,0]) = 12 := g388
  have c2false : greedyBound 2 (-5) (branch false (-5) (2) [0,0,0,0,0,2,2,2,0,0,0]) = 22 := g280
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g396 : greedyBound 3 (-4) [0,0,3,0,0,0,0,0,0] = 78 := by
  have hp : predict [0,0,3,0,0,0,0,0,0] = [0,0,3,3,3,0,0,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,3,3,3,0,0,0,0,0,0]).filter (isMode (-5) [0,0,3,3,3,0,0,0,0,0,0]) = [-3,-2,-1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,3,3,3,0,0,0,0,0,0]).filter (isMode (-5) [0,0,3,3,3,0,0,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-3) [0,0,3,3,3,0,0,0,0,0,0]) = 18 := g141
  have c0false : greedyBound 2 (-5) (branch false (-5) (-3) [0,0,3,3,3,0,0,0,0,0,0]) = 33 := g308
  have c1true : greedyBound 2 (-5) (branch true (-5) (-2) [0,0,3,3,3,0,0,0,0,0,0]) = 18 := g109
  have c1false : greedyBound 2 (-5) (branch false (-5) (-2) [0,0,3,3,3,0,0,0,0,0,0]) = 30 := g392
  have c2true : greedyBound 2 (-5) (branch true (-5) (-1) [0,0,3,3,3,0,0,0,0,0,0]) = 18 := g116
  have c2false : greedyBound 2 (-5) (branch false (-5) (-1) [0,0,3,3,3,0,0,0,0,0,0]) = 33 := g395
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g403 : greedyBound 3 (-4) [0,1,0,3,3,1,1,0,0] = 177 := by
  have hp : predict [0,1,0,3,3,1,1,0,0] = [0,1,1,4,6,7,5,2,1,0,0] := by decide +kernel
  have hc : (options (-5) [0,1,1,4,6,7,5,2,1,0,0]).filter (isMode (-5) [0,1,1,4,6,7,5,2,1,0,0]) = [0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,1,1,4,6,7,5,2,1,0,0]).filter (isMode (-5) [0,1,1,4,6,7,5,2,1,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (0) [0,1,1,4,6,7,5,2,1,0,0]) = 42 := g398
  have c0false : greedyBound 2 (-5) (branch false (-5) (0) [0,1,1,4,6,7,5,2,1,0,0]) = 72 := g402
  rw [c0true, c0false]
  decide +kernel

theorem g409 : greedyBound 3 (-4) [0,1,3,0,3,1,1,0,0] = 159 := by
  have hp : predict [0,1,3,0,3,1,1,0,0] = [0,1,4,4,6,4,5,2,1,0,0] := by decide +kernel
  have hc : (options (-5) [0,1,4,4,6,4,5,2,1,0,0]).filter (isMode (-5) [0,1,4,4,6,4,5,2,1,0,0]) = [-1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,1,4,4,6,4,5,2,1,0,0]).filter (isMode (-5) [0,1,4,4,6,4,5,2,1,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-1) [0,1,4,4,6,4,5,2,1,0,0]) = 36 := g406
  have c0false : greedyBound 2 (-5) (branch false (-5) (-1) [0,1,4,4,6,4,5,2,1,0,0]) = 69 := g408
  rw [c0true, c0false]
  decide +kernel

theorem g416 : greedyBound 3 (-4) [0,1,3,3,0,1,1,0,0] = 178 := by
  have hp : predict [0,1,3,3,0,1,1,0,0] = [0,1,4,7,6,4,2,2,1,0,0] := by decide +kernel
  have hc : (options (-5) [0,1,4,7,6,4,2,2,1,0,0]).filter (isMode (-5) [0,1,4,7,6,4,2,2,1,0,0]) = [-2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,1,4,7,6,4,2,2,1,0,0]).filter (isMode (-5) [0,1,4,7,6,4,2,2,1,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-2) [0,1,4,7,6,4,2,2,1,0,0]) = 42 := g412
  have c0false : greedyBound 2 (-5) (branch false (-5) (-2) [0,1,4,7,6,4,2,2,1,0,0]) = 73 := g415
  rw [c0true, c0false]
  decide +kernel

theorem g425 : greedyBound 3 (-4) [0,0,1,0,2,1,0,0,0] = 85 := by
  have hp : predict [0,0,1,0,2,1,0,0,0] = [0,0,1,1,3,3,3,1,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,1,1,3,3,3,1,0,0,0]).filter (isMode (-5) [0,0,1,1,3,3,3,1,0,0,0]) = [-1,0,1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,1,1,3,3,3,1,0,0,0]).filter (isMode (-5) [0,0,1,1,3,3,3,1,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-1) [0,0,1,1,3,3,3,1,0,0,0]) = 18 := g116
  have c0false : greedyBound 2 (-5) (branch false (-5) (-1) [0,0,1,1,3,3,3,1,0,0,0]) = 40 := g420
  have c1true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,1,1,3,3,3,1,0,0,0]) = 18 := g123
  have c1false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,1,1,3,3,3,1,0,0,0]) = 35 := g422
  have c2true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,1,1,3,3,3,1,0,0,0]) = 18 := g328
  have c2false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,1,1,3,3,3,1,0,0,0]) = 39 := g424
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g432 : greedyBound 3 (-4) [0,0,1,2,0,1,0,0,0] = 85 := by
  have hp : predict [0,0,1,2,0,1,0,0,0] = [0,0,1,3,3,3,1,1,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,1,3,3,3,1,1,0,0,0]).filter (isMode (-5) [0,0,1,3,3,3,1,1,0,0,0]) = [-2,-1,0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,1,3,3,3,1,1,0,0,0]).filter (isMode (-5) [0,0,1,3,3,3,1,1,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-2) [0,0,1,3,3,3,1,1,0,0,0]) = 18 := g109
  have c0false : greedyBound 2 (-5) (branch false (-5) (-2) [0,0,1,3,3,3,1,1,0,0,0]) = 39 := g427
  have c1true : greedyBound 2 (-5) (branch true (-5) (-1) [0,0,1,3,3,3,1,1,0,0,0]) = 18 := g116
  have c1false : greedyBound 2 (-5) (branch false (-5) (-1) [0,0,1,3,3,3,1,1,0,0,0]) = 35 := g429
  have c2true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,1,3,3,3,1,1,0,0,0]) = 18 := g123
  have c2false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,1,3,3,3,1,1,0,0,0]) = 40 := g431
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g449 : greedyBound 3 (-4) [0,1,1,0,1,1,0,0,0] = 68 := by
  have hp : predict [0,1,1,0,1,1,0,0,0] = [0,1,2,2,2,2,2,1,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,1,2,2,2,2,2,1,0,0,0]).filter (isMode (-5) [0,1,2,2,2,2,2,1,0,0,0]) = [-3,-2,-1,0,1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,1,2,2,2,2,2,1,0,0,0]).filter (isMode (-5) [0,1,2,2,2,2,2,1,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-3) [0,1,2,2,2,2,2,1,0,0,0]) = 12 := g31
  have c0false : greedyBound 2 (-5) (branch false (-5) (-3) [0,1,2,2,2,2,2,1,0,0,0]) = 38 := g436
  have c1true : greedyBound 2 (-5) (branch true (-5) (-2) [0,1,2,2,2,2,2,1,0,0,0]) = 12 := g42
  have c1false : greedyBound 2 (-5) (branch false (-5) (-2) [0,1,2,2,2,2,2,1,0,0,0]) = 35 := g438
  have c2true : greedyBound 2 (-5) (branch true (-5) (-1) [0,1,2,2,2,2,2,1,0,0,0]) = 12 := g100
  have c2false : greedyBound 2 (-5) (branch false (-5) (-1) [0,1,2,2,2,2,2,1,0,0,0]) = 33 := g443
  have c3true : greedyBound 2 (-5) (branch true (-5) (0) [0,1,2,2,2,2,2,1,0,0,0]) = 12 := g137
  have c3false : greedyBound 2 (-5) (branch false (-5) (0) [0,1,2,2,2,2,2,1,0,0,0]) = 35 := g445
  have c4true : greedyBound 2 (-5) (branch true (-5) (1) [0,1,2,2,2,2,2,1,0,0,0]) = 12 := g286
  have c4false : greedyBound 2 (-5) (branch false (-5) (1) [0,1,2,2,2,2,2,1,0,0,0]) = 38 := g448
  rw [c0true, c0false, c1true, c1false, c2true, c2false, c3true, c3false, c4true, c4false]
  decide +kernel

theorem g459 : greedyBound 3 (-4) [0,0,0,0,1,1,0,0,0] = 49 := by
  have hp : predict [0,0,0,0,1,1,0,0,0] = [0,0,0,0,1,2,2,1,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,1,2,2,1,0,0,0]).filter (isMode (-5) [0,0,0,0,1,2,2,1,0,0,0]) = [0,1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,1,2,2,1,0,0,0]).filter (isMode (-5) [0,0,0,0,1,2,2,1,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,0,0,1,2,2,1,0,0,0]) = 12 := g137
  have c0false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,0,0,1,2,2,1,0,0,0]) = 19 := g454
  have c1true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,0,0,1,2,2,1,0,0,0]) = 12 := g286
  have c1false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,0,0,1,2,2,1,0,0,0]) = 19 := g458
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g466 : greedyBound 3 (-4) [0,0,0,1,0,1,0,0,0] = 44 := by
  have hp : predict [0,0,0,1,0,1,0,0,0] = [0,0,0,1,1,2,1,1,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,1,1,2,1,1,0,0,0]).filter (isMode (-5) [0,0,0,1,1,2,1,1,0,0,0]) = [0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,1,1,2,1,1,0,0,0]).filter (isMode (-5) [0,0,0,1,1,2,1,1,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,0,1,1,2,1,1,0,0,0]) = 12 := g137
  have c0false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,0,1,1,2,1,1,0,0,0]) = 14 := g465
  rw [c0true, c0false]
  decide +kernel

theorem g476 : greedyBound 3 (-4) [0,0,0,0,0,1,0,0,0] = 26 := by
  have hp : predict [0,0,0,0,0,1,0,0,0] = [0,0,0,0,0,1,1,1,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,0,1,1,1,0,0,0]).filter (isMode (-5) [0,0,0,0,0,1,1,1,0,0,0]) = [0,1,2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,0,1,1,1,0,0,0]).filter (isMode (-5) [0,0,0,0,0,1,1,1,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,0,0,0,1,1,1,0,0,0]) = 6 := g177
  have c0false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,0,0,0,1,1,1,0,0,0]) = 11 := g469
  have c1true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,0,0,0,1,1,1,0,0,0]) = 6 := g222
  have c1false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,0,0,0,1,1,1,0,0,0]) = 10 := g471
  have c2true : greedyBound 2 (-5) (branch true (-5) (2) [0,0,0,0,0,1,1,1,0,0,0]) = 6 := g475
  have c2false : greedyBound 2 (-5) (branch false (-5) (2) [0,0,0,0,0,1,1,1,0,0,0]) = 11 := g216
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g485 : greedyBound 3 (-4) [1,0,2,2,2,2,1,0,0] = 174 := by
  have hp : predict [1,0,2,2,2,2,1,0,0] = [1,1,3,4,6,6,5,3,1,0,0] := by decide +kernel
  have hc : (options (-5) [1,1,3,4,6,6,5,3,1,0,0]).filter (isMode (-5) [1,1,3,4,6,6,5,3,1,0,0]) = [-1,0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [1,1,3,4,6,6,5,3,1,0,0]).filter (isMode (-5) [1,1,3,4,6,6,5,3,1,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-1) [1,1,3,4,6,6,5,3,1,0,0]) = 36 := g406
  have c0false : greedyBound 2 (-5) (branch false (-5) (-1) [1,1,3,4,6,6,5,3,1,0,0]) = 84 := g481
  have c1true : greedyBound 2 (-5) (branch true (-5) (0) [1,1,3,4,6,6,5,3,1,0,0]) = 36 := g333
  have c1false : greedyBound 2 (-5) (branch false (-5) (0) [1,1,3,4,6,6,5,3,1,0,0]) = 81 := g484
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g488 : greedyBound 3 (-4) [1,2,0,2,2,2,1,0,0] = 160 := by
  have hp : predict [1,2,0,2,2,2,1,0,0] = [1,3,3,4,4,6,5,3,1,0,0] := by decide +kernel
  have hc : (options (-5) [1,3,3,4,4,6,5,3,1,0,0]).filter (isMode (-5) [1,3,3,4,4,6,5,3,1,0,0]) = [0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [1,3,3,4,4,6,5,3,1,0,0]).filter (isMode (-5) [1,3,3,4,4,6,5,3,1,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (0) [1,3,3,4,4,6,5,3,1,0,0]) = 36 := g333
  have c0false : greedyBound 2 (-5) (branch false (-5) (0) [1,3,3,4,4,6,5,3,1,0,0]) = 70 := g487
  rw [c0true, c0false]
  decide +kernel

theorem g504 : greedyBound 3 (-4) [1,2,2,0,2,2,1,0,0] = 154 := by
  have hp : predict [1,2,2,0,2,2,1,0,0] = [1,3,5,4,4,4,5,3,1,0,0] := by decide +kernel
  have hc : (options (-5) [1,3,5,4,4,4,5,3,1,0,0]).filter (isMode (-5) [1,3,5,4,4,4,5,3,1,0,0]) = [-3,1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [1,3,5,4,4,4,5,3,1,0,0]).filter (isMode (-5) [1,3,5,4,4,4,5,3,1,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-3) [1,3,5,4,4,4,5,3,1,0,0]) = 30 := g493
  have c0false : greedyBound 2 (-5) (branch false (-5) (-3) [1,3,5,4,4,4,5,3,1,0,0]) = 79 := g496
  have c1true : greedyBound 2 (-5) (branch true (-5) (1) [1,3,5,4,4,4,5,3,1,0,0]) = 30 := g501
  have c1false : greedyBound 2 (-5) (branch false (-5) (1) [1,3,5,4,4,4,5,3,1,0,0]) = 79 := g503
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g510 : greedyBound 3 (-4) [1,2,2,2,0,2,1,0,0] = 160 := by
  have hp : predict [1,2,2,2,0,2,1,0,0] = [1,3,5,6,4,4,3,3,1,0,0] := by decide +kernel
  have hc : (options (-5) [1,3,5,6,4,4,3,3,1,0,0]).filter (isMode (-5) [1,3,5,6,4,4,3,3,1,0,0]) = [-2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [1,3,5,6,4,4,3,3,1,0,0]).filter (isMode (-5) [1,3,5,6,4,4,3,3,1,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-2) [1,3,5,6,4,4,3,3,1,0,0]) = 36 := g507
  have c0false : greedyBound 2 (-5) (branch false (-5) (-2) [1,3,5,6,4,4,3,3,1,0,0]) = 70 := g509
  rw [c0true, c0false]
  decide +kernel

theorem g516 : greedyBound 3 (-4) [1,2,2,2,2,0,1,0,0] = 174 := by
  have hp : predict [1,2,2,2,2,0,1,0,0] = [1,3,5,6,6,4,3,1,1,0,0] := by decide +kernel
  have hc : (options (-5) [1,3,5,6,6,4,3,1,1,0,0]).filter (isMode (-5) [1,3,5,6,6,4,3,1,1,0,0]) = [-2,-1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [1,3,5,6,6,4,3,1,1,0,0]).filter (isMode (-5) [1,3,5,6,6,4,3,1,1,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-2) [1,3,5,6,6,4,3,1,1,0,0]) = 36 := g507
  have c0false : greedyBound 2 (-5) (branch false (-5) (-2) [1,3,5,6,6,4,3,1,1,0,0]) = 81 := g512
  have c1true : greedyBound 2 (-5) (branch true (-5) (-1) [1,3,5,6,6,4,3,1,1,0,0]) = 36 := g406
  have c1false : greedyBound 2 (-5) (branch false (-5) (-1) [1,3,5,6,6,4,3,1,1,0,0]) = 84 := g515
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g525 : greedyBound 3 (-4) [0,0,0,1,0,2,1,0,0] = 85 := by
  have hp : predict [0,0,0,1,0,2,1,0,0] = [0,0,0,1,1,3,3,3,1,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,1,1,3,3,3,1,0,0]).filter (isMode (-5) [0,0,0,1,1,3,3,3,1,0,0]) = [0,1,2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,1,1,3,3,3,1,0,0]).filter (isMode (-5) [0,0,0,1,1,3,3,3,1,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,0,1,1,3,3,3,1,0,0]) = 18 := g123
  have c0false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,0,1,1,3,3,3,1,0,0]) = 40 := g520
  have c1true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,0,1,1,3,3,3,1,0,0]) = 18 := g328
  have c1false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,0,1,1,3,3,3,1,0,0]) = 35 := g522
  have c2true : greedyBound 2 (-5) (branch true (-5) (2) [0,0,0,1,1,3,3,3,1,0,0]) = 18 := g347
  have c2false : greedyBound 2 (-5) (branch false (-5) (2) [0,0,0,1,1,3,3,3,1,0,0]) = 39 := g524
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g532 : greedyBound 3 (-4) [0,0,0,1,2,0,1,0,0] = 85 := by
  have hp : predict [0,0,0,1,2,0,1,0,0] = [0,0,0,1,3,3,3,1,1,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,1,3,3,3,1,1,0,0]).filter (isMode (-5) [0,0,0,1,3,3,3,1,1,0,0]) = [-1,0,1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,1,3,3,3,1,1,0,0]).filter (isMode (-5) [0,0,0,1,3,3,3,1,1,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-1) [0,0,0,1,3,3,3,1,1,0,0]) = 18 := g116
  have c0false : greedyBound 2 (-5) (branch false (-5) (-1) [0,0,0,1,3,3,3,1,1,0,0]) = 39 := g527
  have c1true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,0,1,3,3,3,1,1,0,0]) = 18 := g123
  have c1false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,0,1,3,3,3,1,1,0,0]) = 35 := g529
  have c2true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,0,1,3,3,3,1,1,0,0]) = 18 := g328
  have c2false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,0,1,3,3,3,1,1,0,0]) = 40 := g531
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g547 : greedyBound 3 (-4) [0,0,1,1,0,1,1,0,0] = 68 := by
  have hp : predict [0,0,1,1,0,1,1,0,0] = [0,0,1,2,2,2,2,2,1,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,1,2,2,2,2,2,1,0,0]).filter (isMode (-5) [0,0,1,2,2,2,2,2,1,0,0]) = [-2,-1,0,1,2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,1,2,2,2,2,2,1,0,0]).filter (isMode (-5) [0,0,1,2,2,2,2,2,1,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-2) [0,0,1,2,2,2,2,2,1,0,0]) = 12 := g42
  have c0false : greedyBound 2 (-5) (branch false (-5) (-2) [0,0,1,2,2,2,2,2,1,0,0]) = 38 := g536
  have c1true : greedyBound 2 (-5) (branch true (-5) (-1) [0,0,1,2,2,2,2,2,1,0,0]) = 12 := g100
  have c1false : greedyBound 2 (-5) (branch false (-5) (-1) [0,0,1,2,2,2,2,2,1,0,0]) = 35 := g538
  have c2true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,1,2,2,2,2,2,1,0,0]) = 12 := g137
  have c2false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,1,2,2,2,2,2,1,0,0]) = 33 := g541
  have c3true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,1,2,2,2,2,2,1,0,0]) = 12 := g286
  have c3false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,1,2,2,2,2,2,1,0,0]) = 35 := g543
  have c4true : greedyBound 2 (-5) (branch true (-5) (2) [0,0,1,2,2,2,2,2,1,0,0]) = 12 := g388
  have c4false : greedyBound 2 (-5) (branch false (-5) (2) [0,0,1,2,2,2,2,2,1,0,0]) = 38 := g546
  rw [c0true, c0false, c1true, c1false, c2true, c2false, c3true, c3false, c4true, c4false]
  decide +kernel

theorem g557 : greedyBound 3 (-4) [0,0,0,0,0,1,1,0,0] = 49 := by
  have hp : predict [0,0,0,0,0,1,1,0,0] = [0,0,0,0,0,1,2,2,1,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,0,1,2,2,1,0,0]).filter (isMode (-5) [0,0,0,0,0,1,2,2,1,0,0]) = [1,2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,0,1,2,2,1,0,0]).filter (isMode (-5) [0,0,0,0,0,1,2,2,1,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,0,0,0,1,2,2,1,0,0]) = 12 := g286
  have c0false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,0,0,0,1,2,2,1,0,0]) = 19 := g552
  have c1true : greedyBound 2 (-5) (branch true (-5) (2) [0,0,0,0,0,1,2,2,1,0,0]) = 12 := g388
  have c1false : greedyBound 2 (-5) (branch false (-5) (2) [0,0,0,0,0,1,2,2,1,0,0]) = 19 := g556
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g564 : greedyBound 3 (-4) [0,0,0,0,1,0,1,0,0] = 44 := by
  have hp : predict [0,0,0,0,1,0,1,0,0] = [0,0,0,0,1,1,2,1,1,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,1,1,2,1,1,0,0]).filter (isMode (-5) [0,0,0,0,1,1,2,1,1,0,0]) = [1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,1,1,2,1,1,0,0]).filter (isMode (-5) [0,0,0,0,1,1,2,1,1,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,0,0,1,1,2,1,1,0,0]) = 12 := g286
  have c0false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,0,0,1,1,2,1,1,0,0]) = 14 := g563
  rw [c0true, c0false]
  decide +kernel

theorem g574 : greedyBound 3 (-4) [0,0,0,0,0,0,1,0,0] = 26 := by
  have hp : predict [0,0,0,0,0,0,1,0,0] = [0,0,0,0,0,0,1,1,1,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,0,0,1,1,1,0,0]).filter (isMode (-5) [0,0,0,0,0,0,1,1,1,0,0]) = [1,2,3] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,0,0,1,1,1,0,0]).filter (isMode (-5) [0,0,0,0,0,0,1,1,1,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,0,0,0,0,1,1,1,0,0]) = 6 := g222
  have c0false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,0,0,0,0,1,1,1,0,0]) = 11 := g567
  have c1true : greedyBound 2 (-5) (branch true (-5) (2) [0,0,0,0,0,0,1,1,1,0,0]) = 6 := g475
  have c1false : greedyBound 2 (-5) (branch false (-5) (2) [0,0,0,0,0,0,1,1,1,0,0]) = 10 := g569
  have c2true : greedyBound 2 (-5) (branch true (-5) (3) [0,0,0,0,0,0,1,1,1,0,0]) = 6 := g573
  have c2false : greedyBound 2 (-5) (branch false (-5) (3) [0,0,0,0,0,0,1,1,1,0,0]) = 11 := g469
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g583 : greedyBound 3 (-4) [0,2,0,2,0,0,0,0,0] = 88 := by
  have hp : predict [0,2,0,2,0,0,0,0,0] = [0,2,2,4,2,2,0,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,2,2,4,2,2,0,0,0,0,0]).filter (isMode (-5) [0,2,2,4,2,2,0,0,0,0,0]) = [-2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,2,2,4,2,2,0,0,0,0,0]).filter (isMode (-5) [0,2,2,4,2,2,0,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-2) [0,2,2,4,2,2,0,0,0,0,0]) = 24 := g290
  have c0false : greedyBound 2 (-5) (branch false (-5) (-2) [0,2,2,4,2,2,0,0,0,0,0]) = 28 := g582
  rw [c0true, c0false]
  decide +kernel

theorem g596 : greedyBound 3 (-4) [0,2,2,0,0,0,0,0,0] = 98 := by
  have hp : predict [0,2,2,0,0,0,0,0,0] = [0,2,4,4,2,0,0,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,2,4,4,2,0,0,0,0,0,0]).filter (isMode (-5) [0,2,4,4,2,0,0,0,0,0,0]) = [-3,-2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,2,4,4,2,0,0,0,0,0,0]).filter (isMode (-5) [0,2,4,4,2,0,0,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-3) [0,2,4,4,2,0,0,0,0,0,0]) = 24 := g586
  have c0false : greedyBound 2 (-5) (branch false (-5) (-3) [0,2,4,4,2,0,0,0,0,0,0]) = 38 := g590
  have c1true : greedyBound 2 (-5) (branch true (-5) (-2) [0,2,4,4,2,0,0,0,0,0,0]) = 24 := g290
  have c1false : greedyBound 2 (-5) (branch false (-5) (-2) [0,2,4,4,2,0,0,0,0,0,0]) = 38 := g595
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g601 : greedyBound 3 (-4) [1,1,0,3,3,1,0,0,0] = 178 := by
  have hp : predict [1,1,0,3,3,1,0,0,0] = [1,2,2,4,6,7,4,1,0,0,0] := by decide +kernel
  have hc : (options (-5) [1,2,2,4,6,7,4,1,0,0,0]).filter (isMode (-5) [1,2,2,4,6,7,4,1,0,0,0]) = [0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [1,2,2,4,6,7,4,1,0,0,0]).filter (isMode (-5) [1,2,2,4,6,7,4,1,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (0) [1,2,2,4,6,7,4,1,0,0,0]) = 42 := g398
  have c0false : greedyBound 2 (-5) (branch false (-5) (0) [1,2,2,4,6,7,4,1,0,0,0]) = 73 := g600
  rw [c0true, c0false]
  decide +kernel

theorem g605 : greedyBound 3 (-4) [1,1,3,0,3,1,0,0,0] = 159 := by
  have hp : predict [1,1,3,0,3,1,0,0,0] = [1,2,5,4,6,4,4,1,0,0,0] := by decide +kernel
  have hc : (options (-5) [1,2,5,4,6,4,4,1,0,0,0]).filter (isMode (-5) [1,2,5,4,6,4,4,1,0,0,0]) = [-1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [1,2,5,4,6,4,4,1,0,0,0]).filter (isMode (-5) [1,2,5,4,6,4,4,1,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-1) [1,2,5,4,6,4,4,1,0,0,0]) = 36 := g406
  have c0false : greedyBound 2 (-5) (branch false (-5) (-1) [1,2,5,4,6,4,4,1,0,0,0]) = 69 := g604
  rw [c0true, c0false]
  decide +kernel

theorem g609 : greedyBound 3 (-4) [1,1,3,3,0,1,0,0,0] = 177 := by
  have hp : predict [1,1,3,3,0,1,0,0,0] = [1,2,5,7,6,4,1,1,0,0,0] := by decide +kernel
  have hc : (options (-5) [1,2,5,7,6,4,1,1,0,0,0]).filter (isMode (-5) [1,2,5,7,6,4,1,1,0,0,0]) = [-2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [1,2,5,7,6,4,1,1,0,0,0]).filter (isMode (-5) [1,2,5,7,6,4,1,1,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-2) [1,2,5,7,6,4,1,1,0,0,0]) = 42 := g412
  have c0false : greedyBound 2 (-5) (branch false (-5) (-2) [1,2,5,7,6,4,1,1,0,0,0]) = 72 := g608
  rw [c0true, c0false]
  decide +kernel

theorem g616 : greedyBound 3 (-4) [0,3,0,0,0,0,0,0,0] = 78 := by
  have hp : predict [0,3,0,0,0,0,0,0,0] = [0,3,3,3,0,0,0,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,3,3,3,0,0,0,0,0,0,0]).filter (isMode (-5) [0,3,3,3,0,0,0,0,0,0,0]) = [-4,-3,-2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,3,3,3,0,0,0,0,0,0,0]).filter (isMode (-5) [0,3,3,3,0,0,0,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-4) [0,3,3,3,0,0,0,0,0,0,0]) = 18 := g241
  have c0false : greedyBound 2 (-5) (branch false (-5) (-4) [0,3,3,3,0,0,0,0,0,0,0]) = 33 := g395
  have c1true : greedyBound 2 (-5) (branch true (-5) (-3) [0,3,3,3,0,0,0,0,0,0,0]) = 18 := g141
  have c1false : greedyBound 2 (-5) (branch false (-5) (-3) [0,3,3,3,0,0,0,0,0,0,0]) = 30 := g612
  have c2true : greedyBound 2 (-5) (branch true (-5) (-2) [0,3,3,3,0,0,0,0,0,0,0]) = 18 := g109
  have c2false : greedyBound 2 (-5) (branch false (-5) (-2) [0,3,3,3,0,0,0,0,0,0,0]) = 33 := g615
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g620 : greedyBound 3 (-4) [1,0,3,3,1,1,0,0,0] = 177 := by
  have hp : predict [1,0,3,3,1,1,0,0,0] = [1,1,4,6,7,5,2,1,0,0,0] := by decide +kernel
  have hc : (options (-5) [1,1,4,6,7,5,2,1,0,0,0]).filter (isMode (-5) [1,1,4,6,7,5,2,1,0,0,0]) = [-1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [1,1,4,6,7,5,2,1,0,0,0]).filter (isMode (-5) [1,1,4,6,7,5,2,1,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-1) [1,1,4,6,7,5,2,1,0,0,0]) = 42 := g352
  have c0false : greedyBound 2 (-5) (branch false (-5) (-1) [1,1,4,6,7,5,2,1,0,0,0]) = 72 := g619
  rw [c0true, c0false]
  decide +kernel

theorem g623 : greedyBound 3 (-4) [1,3,0,3,1,1,0,0,0] = 159 := by
  have hp : predict [1,3,0,3,1,1,0,0,0] = [1,4,4,6,4,5,2,1,0,0,0] := by decide +kernel
  have hc : (options (-5) [1,4,4,6,4,5,2,1,0,0,0]).filter (isMode (-5) [1,4,4,6,4,5,2,1,0,0,0]) = [-2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [1,4,4,6,4,5,2,1,0,0,0]).filter (isMode (-5) [1,4,4,6,4,5,2,1,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-2) [1,4,4,6,4,5,2,1,0,0,0]) = 36 := g507
  have c0false : greedyBound 2 (-5) (branch false (-5) (-2) [1,4,4,6,4,5,2,1,0,0,0]) = 69 := g622
  rw [c0true, c0false]
  decide +kernel

theorem g629 : greedyBound 3 (-4) [1,3,3,0,1,1,0,0,0] = 178 := by
  have hp : predict [1,3,3,0,1,1,0,0,0] = [1,4,7,6,4,2,2,1,0,0,0] := by decide +kernel
  have hc : (options (-5) [1,4,7,6,4,2,2,1,0,0,0]).filter (isMode (-5) [1,4,7,6,4,2,2,1,0,0,0]) = [-3] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [1,4,7,6,4,2,2,1,0,0,0]).filter (isMode (-5) [1,4,7,6,4,2,2,1,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-3) [1,4,7,6,4,2,2,1,0,0,0]) = 42 := g626
  have c0false : greedyBound 2 (-5) (branch false (-5) (-3) [1,4,7,6,4,2,2,1,0,0,0]) = 73 := g628
  rw [c0true, c0false]
  decide +kernel

theorem g644 : greedyBound 3 (-4) [0,0,0,0,4,0,0,0,0] = 104 := by
  have hp : predict [0,0,0,0,4,0,0,0,0] = [0,0,0,0,4,4,4,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,4,4,4,0,0,0,0]).filter (isMode (-5) [0,0,0,0,4,4,4,0,0,0,0]) = [-1,0,1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,4,4,4,0,0,0,0]).filter (isMode (-5) [0,0,0,0,4,4,4,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-1) [0,0,0,0,4,4,4,0,0,0,0]) = 24 := g255
  have c0false : greedyBound 2 (-5) (branch false (-5) (-1) [0,0,0,0,4,4,4,0,0,0,0]) = 44 := g637
  have c1true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,0,0,4,4,4,0,0,0,0]) = 24 := g265
  have c1false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,0,0,4,4,4,0,0,0,0]) = 40 := g639
  have c2true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,0,0,4,4,4,0,0,0,0]) = 24 := g367
  have c2false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,0,0,4,4,4,0,0,0,0]) = 44 := g643
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g661 : greedyBound 3 (-4) [0,0,0,2,0,4,2,0,0] = 170 := by
  have hp : predict [0,0,0,2,0,4,2,0,0] = [0,0,0,2,2,6,6,6,2,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,2,2,6,6,6,2,0,0]).filter (isMode (-5) [0,0,0,2,2,6,6,6,2,0,0]) = [0,1,2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,2,2,6,6,6,2,0,0]).filter (isMode (-5) [0,0,0,2,2,6,6,6,2,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,0,2,2,6,6,6,2,0,0]) = 36 := g333
  have c0false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,0,2,2,6,6,6,2,0,0]) = 80 := g647
  have c1true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,0,2,2,6,6,6,2,0,0]) = 36 := g650
  have c1false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,0,2,2,6,6,6,2,0,0]) = 70 := g653
  have c2true : greedyBound 2 (-5) (branch true (-5) (2) [0,0,0,2,2,6,6,6,2,0,0]) = 36 := g657
  have c2false : greedyBound 2 (-5) (branch false (-5) (2) [0,0,0,2,2,6,6,6,2,0,0]) = 78 := g660
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g672 : greedyBound 3 (-4) [0,0,0,0,0,4,0,0,0] = 104 := by
  have hp : predict [0,0,0,0,0,4,0,0,0] = [0,0,0,0,0,4,4,4,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,0,4,4,4,0,0,0]).filter (isMode (-5) [0,0,0,0,0,4,4,4,0,0,0]) = [0,1,2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,0,4,4,4,0,0,0]).filter (isMode (-5) [0,0,0,0,0,4,4,4,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,0,0,0,4,4,4,0,0,0]) = 24 := g265
  have c0false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,0,0,0,4,4,4,0,0,0]) = 44 := g665
  have c1true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,0,0,0,4,4,4,0,0,0]) = 24 := g367
  have c1false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,0,0,0,4,4,4,0,0,0]) = 40 := g667
  have c2true : greedyBound 2 (-5) (branch true (-5) (2) [0,0,0,0,0,4,4,4,0,0,0]) = 24 := g671
  have c2false : greedyBound 2 (-5) (branch false (-5) (2) [0,0,0,0,0,4,4,4,0,0,0]) = 44 := g637
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g680 : greedyBound 3 (-4) [0,0,0,2,4,0,2,0,0] = 170 := by
  have hp : predict [0,0,0,2,4,0,2,0,0] = [0,0,0,2,6,6,6,2,2,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,2,6,6,6,2,2,0,0]).filter (isMode (-5) [0,0,0,2,6,6,6,2,2,0,0]) = [-1,0,1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,2,6,6,6,2,2,0,0]).filter (isMode (-5) [0,0,0,2,6,6,6,2,2,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-1) [0,0,0,2,6,6,6,2,2,0,0]) = 36 := g406
  have c0false : greedyBound 2 (-5) (branch false (-5) (-1) [0,0,0,2,6,6,6,2,2,0,0]) = 78 := g674
  have c1true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,0,2,6,6,6,2,2,0,0]) = 36 := g333
  have c1false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,0,2,6,6,6,2,2,0,0]) = 70 := g676
  have c2true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,0,2,6,6,6,2,2,0,0]) = 36 := g650
  have c2false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,0,2,6,6,6,2,2,0,0]) = 80 := g679
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g697 : greedyBound 3 (-4) [0,0,2,2,0,2,2,0,0] = 136 := by
  have hp : predict [0,0,2,2,0,2,2,0,0] = [0,0,2,4,4,4,4,4,2,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,2,4,4,4,4,4,2,0,0]).filter (isMode (-5) [0,0,2,4,4,4,4,4,2,0,0]) = [-2,-1,0,1,2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,2,4,4,4,4,4,2,0,0]).filter (isMode (-5) [0,0,2,4,4,4,4,4,2,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-2) [0,0,2,4,4,4,4,4,2,0,0]) = 24 := g290
  have c0false : greedyBound 2 (-5) (branch false (-5) (-2) [0,0,2,4,4,4,4,4,2,0,0]) = 76 := g684
  have c1true : greedyBound 2 (-5) (branch true (-5) (-1) [0,0,2,4,4,4,4,4,2,0,0]) = 24 := g255
  have c1false : greedyBound 2 (-5) (branch false (-5) (-1) [0,0,2,4,4,4,4,4,2,0,0]) = 70 := g686
  have c2true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,2,4,4,4,4,4,2,0,0]) = 24 := g265
  have c2false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,2,4,4,4,4,4,2,0,0]) = 66 := g691
  have c3true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,2,4,4,4,4,4,2,0,0]) = 24 := g367
  have c3false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,2,4,4,4,4,4,2,0,0]) = 70 := g693
  have c4true : greedyBound 2 (-5) (branch true (-5) (2) [0,0,2,4,4,4,4,4,2,0,0]) = 24 := g671
  have c4false : greedyBound 2 (-5) (branch false (-5) (2) [0,0,2,4,4,4,4,4,2,0,0]) = 76 := g696
  rw [c0true, c0false, c1true, c1false, c2true, c2false, c3true, c3false, c4true, c4false]
  decide +kernel

theorem g707 : greedyBound 3 (-4) [0,0,0,0,0,2,2,0,0] = 98 := by
  have hp : predict [0,0,0,0,0,2,2,0,0] = [0,0,0,0,0,2,4,4,2,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,0,2,4,4,2,0,0]).filter (isMode (-5) [0,0,0,0,0,2,4,4,2,0,0]) = [1,2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,0,2,4,4,2,0,0]).filter (isMode (-5) [0,0,0,0,0,2,4,4,2,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,0,0,0,2,4,4,2,0,0]) = 24 := g367
  have c0false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,0,0,0,2,4,4,2,0,0]) = 38 := g702
  have c1true : greedyBound 2 (-5) (branch true (-5) (2) [0,0,0,0,0,2,4,4,2,0,0]) = 24 := g671
  have c1false : greedyBound 2 (-5) (branch false (-5) (2) [0,0,0,0,0,2,4,4,2,0,0]) = 38 := g706
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g714 : greedyBound 3 (-4) [0,0,0,0,2,0,2,0,0] = 88 := by
  have hp : predict [0,0,0,0,2,0,2,0,0] = [0,0,0,0,2,2,4,2,2,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,2,2,4,2,2,0,0]).filter (isMode (-5) [0,0,0,0,2,2,4,2,2,0,0]) = [1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,2,2,4,2,2,0,0]).filter (isMode (-5) [0,0,0,0,2,2,4,2,2,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,0,0,2,2,4,2,2,0,0]) = 24 := g367
  have c0false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,0,0,2,2,4,2,2,0,0]) = 28 := g713
  rw [c0true, c0false]
  decide +kernel

theorem g724 : greedyBound 3 (-4) [0,0,0,0,0,0,2,0,0] = 52 := by
  have hp : predict [0,0,0,0,0,0,2,0,0] = [0,0,0,0,0,0,2,2,2,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,0,0,2,2,2,0,0]).filter (isMode (-5) [0,0,0,0,0,0,2,2,2,0,0]) = [1,2,3] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,0,0,2,2,2,0,0]).filter (isMode (-5) [0,0,0,0,0,0,2,2,2,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,0,0,0,0,2,2,2,0,0]) = 12 := g286
  have c0false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,0,0,0,0,2,2,2,0,0]) = 22 := g717
  have c1true : greedyBound 2 (-5) (branch true (-5) (2) [0,0,0,0,0,0,2,2,2,0,0]) = 12 := g388
  have c1false : greedyBound 2 (-5) (branch false (-5) (2) [0,0,0,0,0,0,2,2,2,0,0]) = 20 := g719
  have c2true : greedyBound 2 (-5) (branch true (-5) (3) [0,0,0,0,0,0,2,2,2,0,0]) = 12 := g723
  have c2false : greedyBound 2 (-5) (branch false (-5) (3) [0,0,0,0,0,0,2,2,2,0,0]) = 22 := g382
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g732 : greedyBound 3 (-4) [0,0,0,4,0,0,0,0,0] = 104 := by
  have hp : predict [0,0,0,4,0,0,0,0,0] = [0,0,0,4,4,4,0,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,4,4,4,0,0,0,0,0]).filter (isMode (-5) [0,0,0,4,4,4,0,0,0,0,0]) = [-2,-1,0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,4,4,4,0,0,0,0,0]).filter (isMode (-5) [0,0,0,4,4,4,0,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-2) [0,0,0,4,4,4,0,0,0,0,0]) = 24 := g290
  have c0false : greedyBound 2 (-5) (branch false (-5) (-2) [0,0,0,4,4,4,0,0,0,0,0]) = 44 := g643
  have c1true : greedyBound 2 (-5) (branch true (-5) (-1) [0,0,0,4,4,4,0,0,0,0,0]) = 24 := g255
  have c1false : greedyBound 2 (-5) (branch false (-5) (-1) [0,0,0,4,4,4,0,0,0,0,0]) = 40 := g727
  have c2true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,0,4,4,4,0,0,0,0,0]) = 24 := g265
  have c2false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,0,4,4,4,0,0,0,0,0]) = 44 := g731
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g739 : greedyBound 3 (-4) [0,0,2,0,4,2,0,0,0] = 170 := by
  have hp : predict [0,0,2,0,4,2,0,0,0] = [0,0,2,2,6,6,6,2,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,2,2,6,6,6,2,0,0,0]).filter (isMode (-5) [0,0,2,2,6,6,6,2,0,0,0]) = [-1,0,1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,2,2,6,6,6,2,0,0,0]).filter (isMode (-5) [0,0,2,2,6,6,6,2,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-1) [0,0,2,2,6,6,6,2,0,0,0]) = 36 := g406
  have c0false : greedyBound 2 (-5) (branch false (-5) (-1) [0,0,2,2,6,6,6,2,0,0,0]) = 80 := g734
  have c1true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,2,2,6,6,6,2,0,0,0]) = 36 := g333
  have c1false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,2,2,6,6,6,2,0,0,0]) = 70 := g736
  have c2true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,2,2,6,6,6,2,0,0,0]) = 36 := g650
  have c2false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,2,2,6,6,6,2,0,0,0]) = 78 := g738
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g747 : greedyBound 3 (-4) [0,0,2,4,0,2,0,0,0] = 170 := by
  have hp : predict [0,0,2,4,0,2,0,0,0] = [0,0,2,6,6,6,2,2,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,2,6,6,6,2,2,0,0,0]).filter (isMode (-5) [0,0,2,6,6,6,2,2,0,0,0]) = [-2,-1,0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,2,6,6,6,2,2,0,0,0]).filter (isMode (-5) [0,0,2,6,6,6,2,2,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-2) [0,0,2,6,6,6,2,2,0,0,0]) = 36 := g507
  have c0false : greedyBound 2 (-5) (branch false (-5) (-2) [0,0,2,6,6,6,2,2,0,0,0]) = 78 := g741
  have c1true : greedyBound 2 (-5) (branch true (-5) (-1) [0,0,2,6,6,6,2,2,0,0,0]) = 36 := g406
  have c1false : greedyBound 2 (-5) (branch false (-5) (-1) [0,0,2,6,6,6,2,2,0,0,0]) = 70 := g743
  have c2true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,2,6,6,6,2,2,0,0,0]) = 36 := g333
  have c2false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,2,6,6,6,2,2,0,0,0]) = 80 := g746
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g762 : greedyBound 3 (-4) [0,0,0,0,3,3,0,0,0] = 147 := by
  have hp : predict [0,0,0,0,3,3,0,0,0] = [0,0,0,0,3,6,6,3,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,3,6,6,3,0,0,0]).filter (isMode (-5) [0,0,0,0,3,6,6,3,0,0,0]) = [0,1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,3,6,6,3,0,0,0]).filter (isMode (-5) [0,0,0,0,3,6,6,3,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,0,0,3,6,6,3,0,0,0]) = 36 := g333
  have c0false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,0,0,3,6,6,3,0,0,0]) = 57 := g756
  have c1true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,0,0,3,6,6,3,0,0,0]) = 36 := g650
  have c1false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,0,0,3,6,6,3,0,0,0]) = 57 := g761
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g769 : greedyBound 3 (-4) [0,0,0,3,0,3,0,0,0] = 132 := by
  have hp : predict [0,0,0,3,0,3,0,0,0] = [0,0,0,3,3,6,3,3,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,3,3,6,3,3,0,0,0]).filter (isMode (-5) [0,0,0,3,3,6,3,3,0,0,0]) = [0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,3,3,6,3,3,0,0,0]).filter (isMode (-5) [0,0,0,3,3,6,3,3,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,0,3,3,6,3,3,0,0,0]) = 36 := g333
  have c0false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,0,3,3,6,3,3,0,0,0]) = 42 := g768
  rw [c0true, c0false]
  decide +kernel

theorem g779 : greedyBound 3 (-4) [0,0,0,3,3,0,0,0,0] = 147 := by
  have hp : predict [0,0,0,3,3,0,0,0,0] = [0,0,0,3,6,6,3,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,3,6,6,3,0,0,0,0]).filter (isMode (-5) [0,0,0,3,6,6,3,0,0,0,0]) = [-1,0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,3,6,6,3,0,0,0,0]).filter (isMode (-5) [0,0,0,3,6,6,3,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-1) [0,0,0,3,6,6,3,0,0,0,0]) = 36 := g406
  have c0false : greedyBound 2 (-5) (branch false (-5) (-1) [0,0,0,3,6,6,3,0,0,0,0]) = 57 := g773
  have c1true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,0,3,6,6,3,0,0,0,0]) = 36 := g333
  have c1false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,0,3,6,6,3,0,0,0,0]) = 57 := g778
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g798 : greedyBound 3 (-4) [0,0,0,0,0,0,7,0,0] = 182 := by
  have hp : predict [0,0,0,0,0,0,7,0,0] = [0,0,0,0,0,0,7,7,7,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,0,0,7,7,7,0,0]).filter (isMode (-5) [0,0,0,0,0,0,7,7,7,0,0]) = [1,2,3] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,0,0,7,7,7,0,0]).filter (isMode (-5) [0,0,0,0,0,0,7,7,7,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,0,0,0,0,7,7,7,0,0]) = 42 := g315
  have c0false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,0,0,0,0,7,7,7,0,0]) = 77 := g784
  have c1true : greedyBound 2 (-5) (branch true (-5) (2) [0,0,0,0,0,0,7,7,7,0,0]) = 42 := g788
  have c1false : greedyBound 2 (-5) (branch false (-5) (2) [0,0,0,0,0,0,7,7,7,0,0]) = 70 := g790
  have c2true : greedyBound 2 (-5) (branch true (-5) (3) [0,0,0,0,0,0,7,7,7,0,0]) = 42 := g794
  have c2false : greedyBound 2 (-5) (branch false (-5) (3) [0,0,0,0,0,0,7,7,7,0,0]) = 77 := g797
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g806 : greedyBound 3 (-4) [0,1,2,2,4,6,0,4,1] = 331 := by
  have hp : predict [0,1,2,2,4,6,0,4,1] = [0,1,3,5,8,12,10,10,5,5,1] := by decide +kernel
  have hc : (options (-5) [0,1,3,5,8,12,10,10,5,5,1]).filter (isMode (-5) [0,1,3,5,8,12,10,10,5,5,1]) = [0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,1,3,5,8,12,10,10,5,5,1]).filter (isMode (-5) [0,1,3,5,8,12,10,10,5,5,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (0) [0,1,3,5,8,12,10,10,5,5,1]) = 72 := g802
  have c0false : greedyBound 2 (-5) (branch false (-5) (0) [0,1,3,5,8,12,10,10,5,5,1]) = 151 := g805
  rw [c0true, c0false]
  decide +kernel

theorem g817 : greedyBound 3 (-4) [0,0,0,0,0,3,3,0,0] = 147 := by
  have hp : predict [0,0,0,0,0,3,3,0,0] = [0,0,0,0,0,3,6,6,3,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,0,3,6,6,3,0,0]).filter (isMode (-5) [0,0,0,0,0,3,6,6,3,0,0]) = [1,2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,0,3,6,6,3,0,0]).filter (isMode (-5) [0,0,0,0,0,3,6,6,3,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,0,0,0,3,6,6,3,0,0]) = 36 := g650
  have c0false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,0,0,0,3,6,6,3,0,0]) = 57 := g812
  have c1true : greedyBound 2 (-5) (branch true (-5) (2) [0,0,0,0,0,3,6,6,3,0,0]) = 36 := g657
  have c1false : greedyBound 2 (-5) (branch false (-5) (2) [0,0,0,0,0,3,6,6,3,0,0]) = 57 := g816
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g824 : greedyBound 3 (-4) [0,0,0,0,3,0,3,0,0] = 132 := by
  have hp : predict [0,0,0,0,3,0,3,0,0] = [0,0,0,0,3,3,6,3,3,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,3,3,6,3,3,0,0]).filter (isMode (-5) [0,0,0,0,3,3,6,3,3,0,0]) = [1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,3,3,6,3,3,0,0]).filter (isMode (-5) [0,0,0,0,3,3,6,3,3,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,0,0,3,3,6,3,3,0,0]) = 36 := g650
  have c0false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,0,0,3,3,6,3,3,0,0]) = 42 := g823
  rw [c0true, c0false]
  decide +kernel

theorem g834 : greedyBound 3 (-4) [0,0,0,0,0,0,3,0,0] = 78 := by
  have hp : predict [0,0,0,0,0,0,3,0,0] = [0,0,0,0,0,0,3,3,3,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,0,0,3,3,3,0,0]).filter (isMode (-5) [0,0,0,0,0,0,3,3,3,0,0]) = [1,2,3] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,0,0,3,3,3,0,0]).filter (isMode (-5) [0,0,0,0,0,0,3,3,3,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,0,0,0,0,3,3,3,0,0]) = 18 := g328
  have c0false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,0,0,0,0,3,3,3,0,0]) = 33 := g827
  have c1true : greedyBound 2 (-5) (branch true (-5) (2) [0,0,0,0,0,0,3,3,3,0,0]) = 18 := g347
  have c1false : greedyBound 2 (-5) (branch false (-5) (2) [0,0,0,0,0,0,3,3,3,0,0]) = 30 := g829
  have c2true : greedyBound 2 (-5) (branch true (-5) (3) [0,0,0,0,0,0,3,3,3,0,0]) = 18 := g833
  have c2false : greedyBound 2 (-5) (branch false (-5) (3) [0,0,0,0,0,0,3,3,3,0,0]) = 33 := g341
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g845 : greedyBound 3 (-4) [0,0,0,0,0,6,0,0,0] = 156 := by
  have hp : predict [0,0,0,0,0,6,0,0,0] = [0,0,0,0,0,6,6,6,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,0,6,6,6,0,0,0]).filter (isMode (-5) [0,0,0,0,0,6,6,6,0,0,0]) = [0,1,2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,0,6,6,6,0,0,0]).filter (isMode (-5) [0,0,0,0,0,6,6,6,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,0,0,0,6,6,6,0,0,0]) = 36 := g333
  have c0false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,0,0,0,6,6,6,0,0,0]) = 66 := g839
  have c1true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,0,0,0,6,6,6,0,0,0]) = 36 := g650
  have c1false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,0,0,0,6,6,6,0,0,0]) = 60 := g841
  have c2true : greedyBound 2 (-5) (branch true (-5) (2) [0,0,0,0,0,6,6,6,0,0,0]) = 36 := g657
  have c2false : greedyBound 2 (-5) (branch false (-5) (2) [0,0,0,0,0,6,6,6,0,0,0]) = 66 := g844
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g854 : greedyBound 3 (-4) [0,1,2,5,4,0,4,4,1] = 327 := by
  have hp : predict [0,1,2,5,4,0,4,4,1] = [0,1,3,8,11,9,8,8,9,5,1] := by decide +kernel
  have hc : (options (-5) [0,1,3,8,11,9,8,8,9,5,1]).filter (isMode (-5) [0,1,3,8,11,9,8,8,9,5,1]) = [-1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,1,3,8,11,9,8,8,9,5,1]).filter (isMode (-5) [0,1,3,8,11,9,8,8,9,5,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-1) [0,1,3,8,11,9,8,8,9,5,1]) = 66 := g849
  have c0false : greedyBound 2 (-5) (branch false (-5) (-1) [0,1,3,8,11,9,8,8,9,5,1]) = 162 := g853
  rw [c0true, c0false]
  decide +kernel

theorem g869 : greedyBound 3 (-4) [0,0,0,0,0,0,3,3,0] = 147 := by
  have hp : predict [0,0,0,0,0,0,3,3,0] = [0,0,0,0,0,0,3,6,6,3,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,0,0,3,6,6,3,0]).filter (isMode (-5) [0,0,0,0,0,0,3,6,6,3,0]) = [2,3] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,0,0,3,6,6,3,0]).filter (isMode (-5) [0,0,0,0,0,0,3,6,6,3,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (2) [0,0,0,0,0,0,3,6,6,3,0]) = 36 := g657
  have c0false : greedyBound 2 (-5) (branch false (-5) (2) [0,0,0,0,0,0,3,6,6,3,0]) = 57 := g860
  have c1true : greedyBound 2 (-5) (branch true (-5) (3) [0,0,0,0,0,0,3,6,6,3,0]) = 36 := g864
  have c1false : greedyBound 2 (-5) (branch false (-5) (3) [0,0,0,0,0,0,3,6,6,3,0]) = 57 := g868
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g876 : greedyBound 3 (-4) [0,0,0,0,0,3,0,3,0] = 132 := by
  have hp : predict [0,0,0,0,0,3,0,3,0] = [0,0,0,0,0,3,3,6,3,3,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,0,3,3,6,3,3,0]).filter (isMode (-5) [0,0,0,0,0,3,3,6,3,3,0]) = [2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,0,3,3,6,3,3,0]).filter (isMode (-5) [0,0,0,0,0,3,3,6,3,3,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (2) [0,0,0,0,0,3,3,6,3,3,0]) = 36 := g657
  have c0false : greedyBound 2 (-5) (branch false (-5) (2) [0,0,0,0,0,3,3,6,3,3,0]) = 42 := g875
  rw [c0true, c0false]
  decide +kernel

theorem g886 : greedyBound 3 (-4) [0,0,0,0,0,0,0,3,0] = 78 := by
  have hp : predict [0,0,0,0,0,0,0,3,0] = [0,0,0,0,0,0,0,3,3,3,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,0,0,0,3,3,3,0]).filter (isMode (-5) [0,0,0,0,0,0,0,3,3,3,0]) = [2,3,4] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,0,0,0,3,3,3,0]).filter (isMode (-5) [0,0,0,0,0,0,0,3,3,3,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (2) [0,0,0,0,0,0,0,3,3,3,0]) = 18 := g347
  have c0false : greedyBound 2 (-5) (branch false (-5) (2) [0,0,0,0,0,0,0,3,3,3,0]) = 33 := g879
  have c1true : greedyBound 2 (-5) (branch true (-5) (3) [0,0,0,0,0,0,0,3,3,3,0]) = 18 := g833
  have c1false : greedyBound 2 (-5) (branch false (-5) (3) [0,0,0,0,0,0,0,3,3,3,0]) = 30 := g881
  have c2true : greedyBound 2 (-5) (branch true (-5) (4) [0,0,0,0,0,0,0,3,3,3,0]) = 18 := g885
  have c2false : greedyBound 2 (-5) (branch false (-5) (4) [0,0,0,0,0,0,0,3,3,3,0]) = 33 := g827
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g896 : greedyBound 3 (-4) [0,0,0,0,7,0,0,0,0] = 182 := by
  have hp : predict [0,0,0,0,7,0,0,0,0] = [0,0,0,0,7,7,7,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,7,7,7,0,0,0,0]).filter (isMode (-5) [0,0,0,0,7,7,7,0,0,0,0]) = [-1,0,1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,7,7,7,0,0,0,0]).filter (isMode (-5) [0,0,0,0,7,7,7,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-1) [0,0,0,0,7,7,7,0,0,0,0]) = 42 := g352
  have c0false : greedyBound 2 (-5) (branch false (-5) (-1) [0,0,0,0,7,7,7,0,0,0,0]) = 77 := g890
  have c1true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,0,0,7,7,7,0,0,0,0]) = 42 := g398
  have c1false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,0,0,7,7,7,0,0,0,0]) = 70 := g892
  have c2true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,0,0,7,7,7,0,0,0,0]) = 42 := g315
  have c2false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,0,0,7,7,7,0,0,0,0]) = 77 := g895
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g912 : greedyBound 3 (-4) [0,1,2,5,0,6,4,1,1] = 333 := by
  have hp : predict [0,1,2,5,0,6,4,1,1] = [0,1,3,8,7,11,10,11,6,2,1] := by decide +kernel
  have hc : (options (-5) [0,1,3,8,7,11,10,11,6,2,1]).filter (isMode (-5) [0,1,3,8,7,11,10,11,6,2,1]) = [0,2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,1,3,8,7,11,10,11,6,2,1]).filter (isMode (-5) [0,1,3,8,7,11,10,11,6,2,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (0) [0,1,3,8,7,11,10,11,6,2,1]) = 66 := g899
  have c0false : greedyBound 2 (-5) (branch false (-5) (0) [0,1,3,8,7,11,10,11,6,2,1]) = 161 := g902
  have c1true : greedyBound 2 (-5) (branch true (-5) (2) [0,1,3,8,7,11,10,11,6,2,1]) = 66 := g908
  have c1false : greedyBound 2 (-5) (branch false (-5) (2) [0,1,3,8,7,11,10,11,6,2,1]) = 168 := g911
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g921 : greedyBound 3 (-4) [0,0,0,0,2,0,4,2,0] = 170 := by
  have hp : predict [0,0,0,0,2,0,4,2,0] = [0,0,0,0,2,2,6,6,6,2,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,2,2,6,6,6,2,0]).filter (isMode (-5) [0,0,0,0,2,2,6,6,6,2,0]) = [1,2,3] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,2,2,6,6,6,2,0]).filter (isMode (-5) [0,0,0,0,2,2,6,6,6,2,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,0,0,2,2,6,6,6,2,0]) = 36 := g650
  have c0false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,0,0,2,2,6,6,6,2,0]) = 80 := g916
  have c1true : greedyBound 2 (-5) (branch true (-5) (2) [0,0,0,0,2,2,6,6,6,2,0]) = 36 := g657
  have c1false : greedyBound 2 (-5) (branch false (-5) (2) [0,0,0,0,2,2,6,6,6,2,0]) = 70 := g918
  have c2true : greedyBound 2 (-5) (branch true (-5) (3) [0,0,0,0,2,2,6,6,6,2,0]) = 36 := g864
  have c2false : greedyBound 2 (-5) (branch false (-5) (3) [0,0,0,0,2,2,6,6,6,2,0]) = 78 := g920
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g932 : greedyBound 3 (-4) [0,0,0,0,0,0,4,0,0] = 104 := by
  have hp : predict [0,0,0,0,0,0,4,0,0] = [0,0,0,0,0,0,4,4,4,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,0,0,4,4,4,0,0]).filter (isMode (-5) [0,0,0,0,0,0,4,4,4,0,0]) = [1,2,3] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,0,0,4,4,4,0,0]).filter (isMode (-5) [0,0,0,0,0,0,4,4,4,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,0,0,0,0,4,4,4,0,0]) = 24 := g367
  have c0false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,0,0,0,0,4,4,4,0,0]) = 44 := g925
  have c1true : greedyBound 2 (-5) (branch true (-5) (2) [0,0,0,0,0,0,4,4,4,0,0]) = 24 := g671
  have c1false : greedyBound 2 (-5) (branch false (-5) (2) [0,0,0,0,0,0,4,4,4,0,0]) = 40 := g927
  have c2true : greedyBound 2 (-5) (branch true (-5) (3) [0,0,0,0,0,0,4,4,4,0,0]) = 24 := g931
  have c2false : greedyBound 2 (-5) (branch false (-5) (3) [0,0,0,0,0,0,4,4,4,0,0]) = 44 := g665
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g939 : greedyBound 3 (-4) [0,0,0,0,2,4,0,2,0] = 170 := by
  have hp : predict [0,0,0,0,2,4,0,2,0] = [0,0,0,0,2,6,6,6,2,2,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,2,6,6,6,2,2,0]).filter (isMode (-5) [0,0,0,0,2,6,6,6,2,2,0]) = [0,1,2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,2,6,6,6,2,2,0]).filter (isMode (-5) [0,0,0,0,2,6,6,6,2,2,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,0,0,2,6,6,6,2,2,0]) = 36 := g333
  have c0false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,0,0,2,6,6,6,2,2,0]) = 78 := g934
  have c1true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,0,0,2,6,6,6,2,2,0]) = 36 := g650
  have c1false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,0,0,2,6,6,6,2,2,0]) = 70 := g936
  have c2true : greedyBound 2 (-5) (branch true (-5) (2) [0,0,0,0,2,6,6,6,2,2,0]) = 36 := g657
  have c2false : greedyBound 2 (-5) (branch false (-5) (2) [0,0,0,0,2,6,6,6,2,2,0]) = 80 := g938
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g956 : greedyBound 3 (-4) [0,0,0,2,2,0,2,2,0] = 136 := by
  have hp : predict [0,0,0,2,2,0,2,2,0] = [0,0,0,2,4,4,4,4,4,2,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,2,4,4,4,4,4,2,0]).filter (isMode (-5) [0,0,0,2,4,4,4,4,4,2,0]) = [-1,0,1,2,3] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,2,4,4,4,4,4,2,0]).filter (isMode (-5) [0,0,0,2,4,4,4,4,4,2,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-1) [0,0,0,2,4,4,4,4,4,2,0]) = 24 := g255
  have c0false : greedyBound 2 (-5) (branch false (-5) (-1) [0,0,0,2,4,4,4,4,4,2,0]) = 76 := g943
  have c1true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,0,2,4,4,4,4,4,2,0]) = 24 := g265
  have c1false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,0,2,4,4,4,4,4,2,0]) = 70 := g945
  have c2true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,0,2,4,4,4,4,4,2,0]) = 24 := g367
  have c2false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,0,2,4,4,4,4,4,2,0]) = 66 := g950
  have c3true : greedyBound 2 (-5) (branch true (-5) (2) [0,0,0,2,4,4,4,4,4,2,0]) = 24 := g671
  have c3false : greedyBound 2 (-5) (branch false (-5) (2) [0,0,0,2,4,4,4,4,4,2,0]) = 70 := g952
  have c4true : greedyBound 2 (-5) (branch true (-5) (3) [0,0,0,2,4,4,4,4,4,2,0]) = 24 := g931
  have c4false : greedyBound 2 (-5) (branch false (-5) (3) [0,0,0,2,4,4,4,4,4,2,0]) = 76 := g955
  rw [c0true, c0false, c1true, c1false, c2true, c2false, c3true, c3false, c4true, c4false]
  decide +kernel

theorem g966 : greedyBound 3 (-4) [0,0,0,0,0,0,2,2,0] = 98 := by
  have hp : predict [0,0,0,0,0,0,2,2,0] = [0,0,0,0,0,0,2,4,4,2,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,0,0,2,4,4,2,0]).filter (isMode (-5) [0,0,0,0,0,0,2,4,4,2,0]) = [2,3] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,0,0,2,4,4,2,0]).filter (isMode (-5) [0,0,0,0,0,0,2,4,4,2,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (2) [0,0,0,0,0,0,2,4,4,2,0]) = 24 := g671
  have c0false : greedyBound 2 (-5) (branch false (-5) (2) [0,0,0,0,0,0,2,4,4,2,0]) = 38 := g961
  have c1true : greedyBound 2 (-5) (branch true (-5) (3) [0,0,0,0,0,0,2,4,4,2,0]) = 24 := g931
  have c1false : greedyBound 2 (-5) (branch false (-5) (3) [0,0,0,0,0,0,2,4,4,2,0]) = 38 := g965
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g973 : greedyBound 3 (-4) [0,0,0,0,0,2,0,2,0] = 88 := by
  have hp : predict [0,0,0,0,0,2,0,2,0] = [0,0,0,0,0,2,2,4,2,2,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,0,2,2,4,2,2,0]).filter (isMode (-5) [0,0,0,0,0,2,2,4,2,2,0]) = [2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,0,2,2,4,2,2,0]).filter (isMode (-5) [0,0,0,0,0,2,2,4,2,2,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (2) [0,0,0,0,0,2,2,4,2,2,0]) = 24 := g671
  have c0false : greedyBound 2 (-5) (branch false (-5) (2) [0,0,0,0,0,2,2,4,2,2,0]) = 28 := g972
  rw [c0true, c0false]
  decide +kernel

theorem g983 : greedyBound 3 (-4) [0,0,0,0,0,0,0,2,0] = 52 := by
  have hp : predict [0,0,0,0,0,0,0,2,0] = [0,0,0,0,0,0,0,2,2,2,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,0,0,0,2,2,2,0]).filter (isMode (-5) [0,0,0,0,0,0,0,2,2,2,0]) = [2,3,4] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,0,0,0,2,2,2,0]).filter (isMode (-5) [0,0,0,0,0,0,0,2,2,2,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (2) [0,0,0,0,0,0,0,2,2,2,0]) = 12 := g388
  have c0false : greedyBound 2 (-5) (branch false (-5) (2) [0,0,0,0,0,0,0,2,2,2,0]) = 22 := g976
  have c1true : greedyBound 2 (-5) (branch true (-5) (3) [0,0,0,0,0,0,0,2,2,2,0]) = 12 := g723
  have c1false : greedyBound 2 (-5) (branch false (-5) (3) [0,0,0,0,0,0,0,2,2,2,0]) = 20 := g978
  have c2true : greedyBound 2 (-5) (branch true (-5) (4) [0,0,0,0,0,0,0,2,2,2,0]) = 12 := g982
  have c2false : greedyBound 2 (-5) (branch false (-5) (4) [0,0,0,0,0,0,0,2,2,2,0]) = 22 := g717
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g992 : greedyBound 3 (-4) [0,0,3,0,3,0,0,0,0] = 132 := by
  have hp : predict [0,0,3,0,3,0,0,0,0] = [0,0,3,3,6,3,3,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,3,3,6,3,3,0,0,0,0]).filter (isMode (-5) [0,0,3,3,6,3,3,0,0,0,0]) = [-1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,3,3,6,3,3,0,0,0,0]).filter (isMode (-5) [0,0,3,3,6,3,3,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-1) [0,0,3,3,6,3,3,0,0,0,0]) = 36 := g406
  have c0false : greedyBound 2 (-5) (branch false (-5) (-1) [0,0,3,3,6,3,3,0,0,0,0]) = 42 := g991
  rw [c0true, c0false]
  decide +kernel

theorem g1002 : greedyBound 3 (-4) [0,0,3,3,0,0,0,0,0] = 147 := by
  have hp : predict [0,0,3,3,0,0,0,0,0] = [0,0,3,6,6,3,0,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,3,6,6,3,0,0,0,0,0]).filter (isMode (-5) [0,0,3,6,6,3,0,0,0,0,0]) = [-2,-1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,3,6,6,3,0,0,0,0,0]).filter (isMode (-5) [0,0,3,6,6,3,0,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-2) [0,0,3,6,6,3,0,0,0,0,0]) = 36 := g507
  have c0false : greedyBound 2 (-5) (branch false (-5) (-2) [0,0,3,6,6,3,0,0,0,0,0]) = 57 := g996
  have c1true : greedyBound 2 (-5) (branch true (-5) (-1) [0,0,3,6,6,3,0,0,0,0,0]) = 36 := g406
  have c1false : greedyBound 2 (-5) (branch false (-5) (-1) [0,0,3,6,6,3,0,0,0,0,0]) = 57 := g1001
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g1006 : greedyBound 3 (-4) [0,0,0,0,0,7,0,0,0] = 182 := by
  have hp : predict [0,0,0,0,0,7,0,0,0] = [0,0,0,0,0,7,7,7,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,0,7,7,7,0,0,0]).filter (isMode (-5) [0,0,0,0,0,7,7,7,0,0,0]) = [0,1,2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,0,7,7,7,0,0,0]).filter (isMode (-5) [0,0,0,0,0,7,7,7,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,0,0,0,7,7,7,0,0,0]) = 42 := g398
  have c0false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,0,0,0,7,7,7,0,0,0]) = 77 := g797
  have c1true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,0,0,0,7,7,7,0,0,0]) = 42 := g315
  have c1false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,0,0,0,7,7,7,0,0,0]) = 70 := g1005
  have c2true : greedyBound 2 (-5) (branch true (-5) (2) [0,0,0,0,0,7,7,7,0,0,0]) = 42 := g788
  have c2false : greedyBound 2 (-5) (branch false (-5) (2) [0,0,0,0,0,7,7,7,0,0,0]) = 77 := g890
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g1015 : greedyBound 3 (-4) [0,1,1,4,6,0,5,2,1] = 333 := by
  have hp : predict [0,1,1,4,6,0,5,2,1] = [0,1,2,6,11,10,11,7,8,3,1] := by decide +kernel
  have hc : (options (-5) [0,1,2,6,11,10,11,7,8,3,1]).filter (isMode (-5) [0,1,2,6,11,10,11,7,8,3,1]) = [-1,1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,1,2,6,11,10,11,7,8,3,1]).filter (isMode (-5) [0,1,2,6,11,10,11,7,8,3,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-1) [0,1,2,6,11,10,11,7,8,3,1]) = 66 := g849
  have c0false : greedyBound 2 (-5) (branch false (-5) (-1) [0,1,2,6,11,10,11,7,8,3,1]) = 168 := g1009
  have c1true : greedyBound 2 (-5) (branch true (-5) (1) [0,1,2,6,11,10,11,7,8,3,1]) = 66 := g1011
  have c1false : greedyBound 2 (-5) (branch false (-5) (1) [0,1,2,6,11,10,11,7,8,3,1]) = 161 := g1014
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g1022 : greedyBound 3 (-4) [0,0,0,0,6,0,0,0,0] = 156 := by
  have hp : predict [0,0,0,0,6,0,0,0,0] = [0,0,0,0,6,6,6,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,6,6,6,0,0,0,0]).filter (isMode (-5) [0,0,0,0,6,6,6,0,0,0,0]) = [-1,0,1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,6,6,6,0,0,0,0]).filter (isMode (-5) [0,0,0,0,6,6,6,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-1) [0,0,0,0,6,6,6,0,0,0,0]) = 36 := g406
  have c0false : greedyBound 2 (-5) (branch false (-5) (-1) [0,0,0,0,6,6,6,0,0,0,0]) = 66 := g844
  have c1true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,0,0,6,6,6,0,0,0,0]) = 36 := g333
  have c1false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,0,0,6,6,6,0,0,0,0]) = 60 := g1018
  have c2true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,0,0,6,6,6,0,0,0,0]) = 36 := g650
  have c2false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,0,0,6,6,6,0,0,0,0]) = 66 := g1021
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g1028 : greedyBound 3 (-4) [0,1,4,4,0,4,5,2,1] = 327 := by
  have hp : predict [0,1,4,4,0,4,5,2,1] = [0,1,5,9,8,8,9,11,8,3,1] := by decide +kernel
  have hc : (options (-5) [0,1,5,9,8,8,9,11,8,3,1]).filter (isMode (-5) [0,1,5,9,8,8,9,11,8,3,1]) = [2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,1,5,9,8,8,9,11,8,3,1]).filter (isMode (-5) [0,1,5,9,8,8,9,11,8,3,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (2) [0,1,5,9,8,8,9,11,8,3,1]) = 66 := g908
  have c0false : greedyBound 2 (-5) (branch false (-5) (2) [0,1,5,9,8,8,9,11,8,3,1]) = 162 := g1027
  rw [c0true, c0false]
  decide +kernel

theorem g1035 : greedyBound 3 (-4) [0,0,0,7,0,0,0,0,0] = 182 := by
  have hp : predict [0,0,0,7,0,0,0,0,0] = [0,0,0,7,7,7,0,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,7,7,7,0,0,0,0,0]).filter (isMode (-5) [0,0,0,7,7,7,0,0,0,0,0]) = [-2,-1,0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,7,7,7,0,0,0,0,0]).filter (isMode (-5) [0,0,0,7,7,7,0,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-2) [0,0,0,7,7,7,0,0,0,0,0]) = 42 := g412
  have c0false : greedyBound 2 (-5) (branch false (-5) (-2) [0,0,0,7,7,7,0,0,0,0,0]) = 77 := g895
  have c1true : greedyBound 2 (-5) (branch true (-5) (-1) [0,0,0,7,7,7,0,0,0,0,0]) = 42 := g352
  have c1false : greedyBound 2 (-5) (branch false (-5) (-1) [0,0,0,7,7,7,0,0,0,0,0]) = 70 := g1031
  have c2true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,0,7,7,7,0,0,0,0,0]) = 42 := g398
  have c2false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,0,7,7,7,0,0,0,0,0]) = 77 := g1034
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g1041 : greedyBound 3 (-4) [0,1,4,0,6,4,2,2,1] = 331 := by
  have hp : predict [0,1,4,0,6,4,2,2,1] = [0,1,5,5,10,10,12,8,5,3,1] := by decide +kernel
  have hc : (options (-5) [0,1,5,5,10,10,12,8,5,3,1]).filter (isMode (-5) [0,1,5,5,10,10,12,8,5,3,1]) = [1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,1,5,5,10,10,12,8,5,3,1]).filter (isMode (-5) [0,1,5,5,10,10,12,8,5,3,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (1) [0,1,5,5,10,10,12,8,5,3,1]) = 72 := g1038
  have c0false : greedyBound 2 (-5) (branch false (-5) (1) [0,1,5,5,10,10,12,8,5,3,1]) = 151 := g1040
  rw [c0true, c0false]
  decide +kernel

theorem g1047 : greedyBound 3 (-4) [0,0,1,1,0,3,3,1,0] = 178 := by
  have hp : predict [0,0,1,1,0,3,3,1,0] = [0,0,1,2,2,4,6,7,4,1,0] := by decide +kernel
  have hc : (options (-5) [0,0,1,2,2,4,6,7,4,1,0]).filter (isMode (-5) [0,0,1,2,2,4,6,7,4,1,0]) = [2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,1,2,2,4,6,7,4,1,0]).filter (isMode (-5) [0,0,1,2,2,4,6,7,4,1,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (2) [0,0,1,2,2,4,6,7,4,1,0]) = 42 := g788
  have c0false : greedyBound 2 (-5) (branch false (-5) (2) [0,0,1,2,2,4,6,7,4,1,0]) = 73 := g1046
  rw [c0true, c0false]
  decide +kernel

theorem g1050 : greedyBound 3 (-4) [0,0,1,1,3,0,3,1,0] = 159 := by
  have hp : predict [0,0,1,1,3,0,3,1,0] = [0,0,1,2,5,4,6,4,4,1,0] := by decide +kernel
  have hc : (options (-5) [0,0,1,2,5,4,6,4,4,1,0]).filter (isMode (-5) [0,0,1,2,5,4,6,4,4,1,0]) = [1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,1,2,5,4,6,4,4,1,0]).filter (isMode (-5) [0,0,1,2,5,4,6,4,4,1,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,1,2,5,4,6,4,4,1,0]) = 36 := g650
  have c0false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,1,2,5,4,6,4,4,1,0]) = 69 := g1049
  rw [c0true, c0false]
  decide +kernel

theorem g1054 : greedyBound 3 (-4) [0,0,1,1,3,3,0,1,0] = 177 := by
  have hp : predict [0,0,1,1,3,3,0,1,0] = [0,0,1,2,5,7,6,4,1,1,0] := by decide +kernel
  have hc : (options (-5) [0,0,1,2,5,7,6,4,1,1,0]).filter (isMode (-5) [0,0,1,2,5,7,6,4,1,1,0]) = [0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,1,2,5,7,6,4,1,1,0]).filter (isMode (-5) [0,0,1,2,5,7,6,4,1,1,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,1,2,5,7,6,4,1,1,0]) = 42 := g398
  have c0false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,1,2,5,7,6,4,1,1,0]) = 72 := g1053
  rw [c0true, c0false]
  decide +kernel

theorem g1059 : greedyBound 3 (-4) [0,0,1,0,3,3,1,1,0] = 177 := by
  have hp : predict [0,0,1,0,3,3,1,1,0] = [0,0,1,1,4,6,7,5,2,1,0] := by decide +kernel
  have hc : (options (-5) [0,0,1,1,4,6,7,5,2,1,0]).filter (isMode (-5) [0,0,1,1,4,6,7,5,2,1,0]) = [1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,1,1,4,6,7,5,2,1,0]).filter (isMode (-5) [0,0,1,1,4,6,7,5,2,1,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,1,1,4,6,7,5,2,1,0]) = 42 := g315
  have c0false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,1,1,4,6,7,5,2,1,0]) = 72 := g1058
  rw [c0true, c0false]
  decide +kernel

theorem g1062 : greedyBound 3 (-4) [0,0,1,3,0,3,1,1,0] = 159 := by
  have hp : predict [0,0,1,3,0,3,1,1,0] = [0,0,1,4,4,6,4,5,2,1,0] := by decide +kernel
  have hc : (options (-5) [0,0,1,4,4,6,4,5,2,1,0]).filter (isMode (-5) [0,0,1,4,4,6,4,5,2,1,0]) = [0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,1,4,4,6,4,5,2,1,0]).filter (isMode (-5) [0,0,1,4,4,6,4,5,2,1,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,1,4,4,6,4,5,2,1,0]) = 36 := g333
  have c0false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,1,4,4,6,4,5,2,1,0]) = 69 := g1061
  rw [c0true, c0false]
  decide +kernel

theorem g1065 : greedyBound 3 (-4) [0,0,1,3,3,0,1,1,0] = 178 := by
  have hp : predict [0,0,1,3,3,0,1,1,0] = [0,0,1,4,7,6,4,2,2,1,0] := by decide +kernel
  have hc : (options (-5) [0,0,1,4,7,6,4,2,2,1,0]).filter (isMode (-5) [0,0,1,4,7,6,4,2,2,1,0]) = [-1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,1,4,7,6,4,2,2,1,0]).filter (isMode (-5) [0,0,1,4,7,6,4,2,2,1,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-1) [0,0,1,4,7,6,4,2,2,1,0]) = 42 := g352
  have c0false : greedyBound 2 (-5) (branch false (-5) (-1) [0,0,1,4,7,6,4,2,2,1,0]) = 73 := g1064
  rw [c0true, c0false]
  decide +kernel

theorem g1073 : greedyBound 3 (-4) [0,1,0,2,2,2,2,1,0] = 174 := by
  have hp : predict [0,1,0,2,2,2,2,1,0] = [0,1,1,3,4,6,6,5,3,1,0] := by decide +kernel
  have hc : (options (-5) [0,1,1,3,4,6,6,5,3,1,0]).filter (isMode (-5) [0,1,1,3,4,6,6,5,3,1,0]) = [0,1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,1,1,3,4,6,6,5,3,1,0]).filter (isMode (-5) [0,1,1,3,4,6,6,5,3,1,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (0) [0,1,1,3,4,6,6,5,3,1,0]) = 36 := g333
  have c0false : greedyBound 2 (-5) (branch false (-5) (0) [0,1,1,3,4,6,6,5,3,1,0]) = 84 := g1069
  have c1true : greedyBound 2 (-5) (branch true (-5) (1) [0,1,1,3,4,6,6,5,3,1,0]) = 36 := g650
  have c1false : greedyBound 2 (-5) (branch false (-5) (1) [0,1,1,3,4,6,6,5,3,1,0]) = 81 := g1072
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g1076 : greedyBound 3 (-4) [0,1,2,0,2,2,2,1,0] = 160 := by
  have hp : predict [0,1,2,0,2,2,2,1,0] = [0,1,3,3,4,4,6,5,3,1,0] := by decide +kernel
  have hc : (options (-5) [0,1,3,3,4,4,6,5,3,1,0]).filter (isMode (-5) [0,1,3,3,4,4,6,5,3,1,0]) = [1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,1,3,3,4,4,6,5,3,1,0]).filter (isMode (-5) [0,1,3,3,4,4,6,5,3,1,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (1) [0,1,3,3,4,4,6,5,3,1,0]) = 36 := g650
  have c0false : greedyBound 2 (-5) (branch false (-5) (1) [0,1,3,3,4,4,6,5,3,1,0]) = 70 := g1075
  rw [c0true, c0false]
  decide +kernel

theorem g1090 : greedyBound 3 (-4) [0,1,2,2,0,2,2,1,0] = 154 := by
  have hp : predict [0,1,2,2,0,2,2,1,0] = [0,1,3,5,4,4,4,5,3,1,0] := by decide +kernel
  have hc : (options (-5) [0,1,3,5,4,4,4,5,3,1,0]).filter (isMode (-5) [0,1,3,5,4,4,4,5,3,1,0]) = [-2,2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,1,3,5,4,4,4,5,3,1,0]).filter (isMode (-5) [0,1,3,5,4,4,4,5,3,1,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-2) [0,1,3,5,4,4,4,5,3,1,0]) = 30 := g1080
  have c0false : greedyBound 2 (-5) (branch false (-5) (-2) [0,1,3,5,4,4,4,5,3,1,0]) = 79 := g1083
  have c1true : greedyBound 2 (-5) (branch true (-5) (2) [0,1,3,5,4,4,4,5,3,1,0]) = 30 := g1087
  have c1false : greedyBound 2 (-5) (branch false (-5) (2) [0,1,3,5,4,4,4,5,3,1,0]) = 79 := g1089
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g1093 : greedyBound 3 (-4) [0,1,2,2,2,0,2,1,0] = 160 := by
  have hp : predict [0,1,2,2,2,0,2,1,0] = [0,1,3,5,6,4,4,3,3,1,0] := by decide +kernel
  have hc : (options (-5) [0,1,3,5,6,4,4,3,3,1,0]).filter (isMode (-5) [0,1,3,5,6,4,4,3,3,1,0]) = [-1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,1,3,5,6,4,4,3,3,1,0]).filter (isMode (-5) [0,1,3,5,6,4,4,3,3,1,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-1) [0,1,3,5,6,4,4,3,3,1,0]) = 36 := g406
  have c0false : greedyBound 2 (-5) (branch false (-5) (-1) [0,1,3,5,6,4,4,3,3,1,0]) = 70 := g1092
  rw [c0true, c0false]
  decide +kernel

theorem g1098 : greedyBound 3 (-4) [0,1,2,2,2,2,0,1,0] = 174 := by
  have hp : predict [0,1,2,2,2,2,0,1,0] = [0,1,3,5,6,6,4,3,1,1,0] := by decide +kernel
  have hc : (options (-5) [0,1,3,5,6,6,4,3,1,1,0]).filter (isMode (-5) [0,1,3,5,6,6,4,3,1,1,0]) = [-1,0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,1,3,5,6,6,4,3,1,1,0]).filter (isMode (-5) [0,1,3,5,6,6,4,3,1,1,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-1) [0,1,3,5,6,6,4,3,1,1,0]) = 36 := g406
  have c0false : greedyBound 2 (-5) (branch false (-5) (-1) [0,1,3,5,6,6,4,3,1,1,0]) = 81 := g1095
  have c1true : greedyBound 2 (-5) (branch true (-5) (0) [0,1,3,5,6,6,4,3,1,1,0]) = 36 := g333
  have c1false : greedyBound 2 (-5) (branch false (-5) (0) [0,1,3,5,6,6,4,3,1,1,0]) = 84 := g1097
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g1107 : greedyBound 3 (-4) [0,0,0,0,1,0,2,1,0] = 85 := by
  have hp : predict [0,0,0,0,1,0,2,1,0] = [0,0,0,0,1,1,3,3,3,1,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,1,1,3,3,3,1,0]).filter (isMode (-5) [0,0,0,0,1,1,3,3,3,1,0]) = [1,2,3] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,1,1,3,3,3,1,0]).filter (isMode (-5) [0,0,0,0,1,1,3,3,3,1,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,0,0,1,1,3,3,3,1,0]) = 18 := g328
  have c0false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,0,0,1,1,3,3,3,1,0]) = 40 := g1102
  have c1true : greedyBound 2 (-5) (branch true (-5) (2) [0,0,0,0,1,1,3,3,3,1,0]) = 18 := g347
  have c1false : greedyBound 2 (-5) (branch false (-5) (2) [0,0,0,0,1,1,3,3,3,1,0]) = 35 := g1104
  have c2true : greedyBound 2 (-5) (branch true (-5) (3) [0,0,0,0,1,1,3,3,3,1,0]) = 18 := g833
  have c2false : greedyBound 2 (-5) (branch false (-5) (3) [0,0,0,0,1,1,3,3,3,1,0]) = 39 := g1106
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g1114 : greedyBound 3 (-4) [0,0,0,0,1,2,0,1,0] = 85 := by
  have hp : predict [0,0,0,0,1,2,0,1,0] = [0,0,0,0,1,3,3,3,1,1,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,1,3,3,3,1,1,0]).filter (isMode (-5) [0,0,0,0,1,3,3,3,1,1,0]) = [0,1,2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,1,3,3,3,1,1,0]).filter (isMode (-5) [0,0,0,0,1,3,3,3,1,1,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,0,0,1,3,3,3,1,1,0]) = 18 := g123
  have c0false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,0,0,1,3,3,3,1,1,0]) = 39 := g1109
  have c1true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,0,0,1,3,3,3,1,1,0]) = 18 := g328
  have c1false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,0,0,1,3,3,3,1,1,0]) = 35 := g1111
  have c2true : greedyBound 2 (-5) (branch true (-5) (2) [0,0,0,0,1,3,3,3,1,1,0]) = 18 := g347
  have c2false : greedyBound 2 (-5) (branch false (-5) (2) [0,0,0,0,1,3,3,3,1,1,0]) = 40 := g1113
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g1129 : greedyBound 3 (-4) [0,0,0,1,1,0,1,1,0] = 68 := by
  have hp : predict [0,0,0,1,1,0,1,1,0] = [0,0,0,1,2,2,2,2,2,1,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,1,2,2,2,2,2,1,0]).filter (isMode (-5) [0,0,0,1,2,2,2,2,2,1,0]) = [-1,0,1,2,3] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,1,2,2,2,2,2,1,0]).filter (isMode (-5) [0,0,0,1,2,2,2,2,2,1,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-1) [0,0,0,1,2,2,2,2,2,1,0]) = 12 := g100
  have c0false : greedyBound 2 (-5) (branch false (-5) (-1) [0,0,0,1,2,2,2,2,2,1,0]) = 38 := g1118
  have c1true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,0,1,2,2,2,2,2,1,0]) = 12 := g137
  have c1false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,0,1,2,2,2,2,2,1,0]) = 35 := g1120
  have c2true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,0,1,2,2,2,2,2,1,0]) = 12 := g286
  have c2false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,0,1,2,2,2,2,2,1,0]) = 33 := g1123
  have c3true : greedyBound 2 (-5) (branch true (-5) (2) [0,0,0,1,2,2,2,2,2,1,0]) = 12 := g388
  have c3false : greedyBound 2 (-5) (branch false (-5) (2) [0,0,0,1,2,2,2,2,2,1,0]) = 35 := g1125
  have c4true : greedyBound 2 (-5) (branch true (-5) (3) [0,0,0,1,2,2,2,2,2,1,0]) = 12 := g723
  have c4false : greedyBound 2 (-5) (branch false (-5) (3) [0,0,0,1,2,2,2,2,2,1,0]) = 38 := g1128
  rw [c0true, c0false, c1true, c1false, c2true, c2false, c3true, c3false, c4true, c4false]
  decide +kernel

theorem g1139 : greedyBound 3 (-4) [0,0,0,0,0,0,1,1,0] = 49 := by
  have hp : predict [0,0,0,0,0,0,1,1,0] = [0,0,0,0,0,0,1,2,2,1,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,0,0,1,2,2,1,0]).filter (isMode (-5) [0,0,0,0,0,0,1,2,2,1,0]) = [2,3] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,0,0,1,2,2,1,0]).filter (isMode (-5) [0,0,0,0,0,0,1,2,2,1,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (2) [0,0,0,0,0,0,1,2,2,1,0]) = 12 := g388
  have c0false : greedyBound 2 (-5) (branch false (-5) (2) [0,0,0,0,0,0,1,2,2,1,0]) = 19 := g1134
  have c1true : greedyBound 2 (-5) (branch true (-5) (3) [0,0,0,0,0,0,1,2,2,1,0]) = 12 := g723
  have c1false : greedyBound 2 (-5) (branch false (-5) (3) [0,0,0,0,0,0,1,2,2,1,0]) = 19 := g1138
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g1146 : greedyBound 3 (-4) [0,0,0,0,0,1,0,1,0] = 44 := by
  have hp : predict [0,0,0,0,0,1,0,1,0] = [0,0,0,0,0,1,1,2,1,1,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,0,1,1,2,1,1,0]).filter (isMode (-5) [0,0,0,0,0,1,1,2,1,1,0]) = [2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,0,1,1,2,1,1,0]).filter (isMode (-5) [0,0,0,0,0,1,1,2,1,1,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (2) [0,0,0,0,0,1,1,2,1,1,0]) = 12 := g388
  have c0false : greedyBound 2 (-5) (branch false (-5) (2) [0,0,0,0,0,1,1,2,1,1,0]) = 14 := g1145
  rw [c0true, c0false]
  decide +kernel

theorem g1156 : greedyBound 3 (-4) [0,0,0,0,0,0,0,1,0] = 26 := by
  have hp : predict [0,0,0,0,0,0,0,1,0] = [0,0,0,0,0,0,0,1,1,1,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,0,0,0,1,1,1,0]).filter (isMode (-5) [0,0,0,0,0,0,0,1,1,1,0]) = [2,3,4] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,0,0,0,1,1,1,0]).filter (isMode (-5) [0,0,0,0,0,0,0,1,1,1,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (2) [0,0,0,0,0,0,0,1,1,1,0]) = 6 := g475
  have c0false : greedyBound 2 (-5) (branch false (-5) (2) [0,0,0,0,0,0,0,1,1,1,0]) = 11 := g1149
  have c1true : greedyBound 2 (-5) (branch true (-5) (3) [0,0,0,0,0,0,0,1,1,1,0]) = 6 := g573
  have c1false : greedyBound 2 (-5) (branch false (-5) (3) [0,0,0,0,0,0,0,1,1,1,0]) = 10 := g1151
  have c2true : greedyBound 2 (-5) (branch true (-5) (4) [0,0,0,0,0,0,0,1,1,1,0]) = 6 := g1155
  have c2false : greedyBound 2 (-5) (branch false (-5) (4) [0,0,0,0,0,0,0,1,1,1,0]) = 11 := g567
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g1166 : greedyBound 3 (-4) [1,1,3,4,0,6,5,3,1] = 382 := by
  have hp : predict [1,1,3,4,0,6,5,3,1] = [1,2,5,8,7,10,11,14,9,4,1] := by decide +kernel
  have hc : (options (-5) [1,2,5,8,7,10,11,14,9,4,1]).filter (isMode (-5) [1,2,5,8,7,10,11,14,9,4,1]) = [2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [1,2,5,8,7,10,11,14,9,4,1]).filter (isMode (-5) [1,2,5,8,7,10,11,14,9,4,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (2) [1,2,5,8,7,10,11,14,9,4,1]) = 84 := g1163
  have c0false : greedyBound 2 (-5) (branch false (-5) (2) [1,2,5,8,7,10,11,14,9,4,1]) = 172 := g1165
  rw [c0true, c0false]
  decide +kernel

theorem g1174 : greedyBound 3 (-4) [1,1,3,4,6,0,5,3,1] = 374 := by
  have hp : predict [1,1,3,4,6,0,5,3,1] = [1,2,5,8,13,10,11,8,9,4,1] := by decide +kernel
  have hc : (options (-5) [1,2,5,8,13,10,11,8,9,4,1]).filter (isMode (-5) [1,2,5,8,13,10,11,8,9,4,1]) = [-1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [1,2,5,8,13,10,11,8,9,4,1]).filter (isMode (-5) [1,2,5,8,13,10,11,8,9,4,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-1) [1,2,5,8,13,10,11,8,9,4,1]) = 78 := g1170
  have c0false : greedyBound 2 (-5) (branch false (-5) (-1) [1,2,5,8,13,10,11,8,9,4,1]) = 179 := g1173
  rw [c0true, c0false]
  decide +kernel

theorem g1179 : greedyBound 3 (-4) [1,3,3,4,4,0,5,3,1] = 329 := by
  have hp : predict [1,3,3,4,4,0,5,3,1] = [1,4,7,10,11,8,9,8,9,4,1] := by decide +kernel
  have hc : (options (-5) [1,4,7,10,11,8,9,8,9,4,1]).filter (isMode (-5) [1,4,7,10,11,8,9,8,9,4,1]) = [-1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [1,4,7,10,11,8,9,8,9,4,1]).filter (isMode (-5) [1,4,7,10,11,8,9,8,9,4,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-1) [1,4,7,10,11,8,9,8,9,4,1]) = 66 := g849
  have c0false : greedyBound 2 (-5) (branch false (-5) (-1) [1,4,7,10,11,8,9,8,9,4,1]) = 164 := g1178
  rw [c0true, c0false]
  decide +kernel

theorem g1193 : greedyBound 3 (-4) [0,0,5,0,0,0,0,0,0] = 130 := by
  have hp : predict [0,0,5,0,0,0,0,0,0] = [0,0,5,5,5,0,0,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,5,5,5,0,0,0,0,0,0]).filter (isMode (-5) [0,0,5,5,5,0,0,0,0,0,0]) = [-3,-2,-1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,5,5,5,0,0,0,0,0,0]).filter (isMode (-5) [0,0,5,5,5,0,0,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-3) [0,0,5,5,5,0,0,0,0,0,0]) = 30 := g493
  have c0false : greedyBound 2 (-5) (branch false (-5) (-3) [0,0,5,5,5,0,0,0,0,0,0]) = 55 := g1183
  have c1true : greedyBound 2 (-5) (branch true (-5) (-2) [0,0,5,5,5,0,0,0,0,0,0]) = 30 := g1080
  have c1false : greedyBound 2 (-5) (branch false (-5) (-2) [0,0,5,5,5,0,0,0,0,0,0]) = 50 := g1185
  have c2true : greedyBound 2 (-5) (branch true (-5) (-1) [0,0,5,5,5,0,0,0,0,0,0]) = 30 := g1188
  have c2false : greedyBound 2 (-5) (branch false (-5) (-1) [0,0,5,5,5,0,0,0,0,0,0]) = 55 := g1192
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g1201 : greedyBound 3 (-4) [1,3,0,4,4,4,5,3,1] = 373 := by
  have hp : predict [1,3,0,4,4,4,5,3,1] = [1,4,4,7,8,12,13,12,9,4,1] := by decide +kernel
  have hc : (options (-5) [1,4,4,7,8,12,13,12,9,4,1]).filter (isMode (-5) [1,4,4,7,8,12,13,12,9,4,1]) = [1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [1,4,4,7,8,12,13,12,9,4,1]).filter (isMode (-5) [1,4,4,7,8,12,13,12,9,4,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (1) [1,4,4,7,8,12,13,12,9,4,1]) = 78 := g1198
  have c0false : greedyBound 2 (-5) (branch false (-5) (1) [1,4,4,7,8,12,13,12,9,4,1]) = 178 := g1200
  rw [c0true, c0false]
  decide +kernel

theorem g1215 : greedyBound 3 (-4) [0,0,0,0,0,0,5,0,0] = 130 := by
  have hp : predict [0,0,0,0,0,0,5,0,0] = [0,0,0,0,0,0,5,5,5,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,0,0,5,5,5,0,0]).filter (isMode (-5) [0,0,0,0,0,0,5,5,5,0,0]) = [1,2,3] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,0,0,5,5,5,0,0]).filter (isMode (-5) [0,0,0,0,0,0,5,5,5,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,0,0,0,0,5,5,5,0,0]) = 30 := g501
  have c0false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,0,0,0,0,5,5,5,0,0]) = 55 := g1204
  have c1true : greedyBound 2 (-5) (branch true (-5) (2) [0,0,0,0,0,0,5,5,5,0,0]) = 30 := g1087
  have c1false : greedyBound 2 (-5) (branch false (-5) (2) [0,0,0,0,0,0,5,5,5,0,0]) = 50 := g1206
  have c2true : greedyBound 2 (-5) (branch true (-5) (3) [0,0,0,0,0,0,5,5,5,0,0]) = 30 := g1210
  have c2false : greedyBound 2 (-5) (branch false (-5) (3) [0,0,0,0,0,0,5,5,5,0,0]) = 55 := g1214
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g1219 : greedyBound 3 (-4) [1,3,5,4,4,4,0,3,1] = 373 := by
  have hp : predict [1,3,5,4,4,4,0,3,1] = [1,4,9,12,13,12,8,7,4,4,1] := by decide +kernel
  have hc : (options (-5) [1,4,9,12,13,12,8,7,4,4,1]).filter (isMode (-5) [1,4,9,12,13,12,8,7,4,4,1]) = [-1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [1,4,9,12,13,12,8,7,4,4,1]).filter (isMode (-5) [1,4,9,12,13,12,8,7,4,4,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-1) [1,4,9,12,13,12,8,7,4,4,1]) = 78 := g1170
  have c0false : greedyBound 2 (-5) (branch false (-5) (-1) [1,4,9,12,13,12,8,7,4,4,1]) = 178 := g1218
  rw [c0true, c0false]
  decide +kernel

theorem g1226 : greedyBound 3 (-4) [0,0,0,6,0,0,0,0,0] = 156 := by
  have hp : predict [0,0,0,6,0,0,0,0,0] = [0,0,0,6,6,6,0,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,0,6,6,6,0,0,0,0,0]).filter (isMode (-5) [0,0,0,6,6,6,0,0,0,0,0]) = [-2,-1,0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,6,6,6,0,0,0,0,0]).filter (isMode (-5) [0,0,0,6,6,6,0,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-2) [0,0,0,6,6,6,0,0,0,0,0]) = 36 := g507
  have c0false : greedyBound 2 (-5) (branch false (-5) (-2) [0,0,0,6,6,6,0,0,0,0,0]) = 66 := g1021
  have c1true : greedyBound 2 (-5) (branch true (-5) (-1) [0,0,0,6,6,6,0,0,0,0,0]) = 36 := g406
  have c1false : greedyBound 2 (-5) (branch false (-5) (-1) [0,0,0,6,6,6,0,0,0,0,0]) = 60 := g1222
  have c2true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,0,6,6,6,0,0,0,0,0]) = 36 := g333
  have c2false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,0,6,6,6,0,0,0,0,0]) = 66 := g1225
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g1230 : greedyBound 3 (-4) [1,3,5,0,4,4,3,3,1] = 329 := by
  have hp : predict [1,3,5,0,4,4,3,3,1] = [1,4,9,8,9,8,11,10,7,4,1] := by decide +kernel
  have hc : (options (-5) [1,4,9,8,9,8,11,10,7,4,1]).filter (isMode (-5) [1,4,9,8,9,8,11,10,7,4,1]) = [1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [1,4,9,8,9,8,11,10,7,4,1]).filter (isMode (-5) [1,4,9,8,9,8,11,10,7,4,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (1) [1,4,9,8,9,8,11,10,7,4,1]) = 66 := g1011
  have c0false : greedyBound 2 (-5) (branch false (-5) (1) [1,4,9,8,9,8,11,10,7,4,1]) = 164 := g1229
  rw [c0true, c0false]
  decide +kernel

theorem g1235 : greedyBound 3 (-4) [1,3,5,0,6,4,3,1,1] = 374 := by
  have hp : predict [1,3,5,0,6,4,3,1,1] = [1,4,9,8,11,10,13,8,5,2,1] := by decide +kernel
  have hc : (options (-5) [1,4,9,8,11,10,13,8,5,2,1]).filter (isMode (-5) [1,4,9,8,11,10,13,8,5,2,1]) = [1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [1,4,9,8,11,10,13,8,5,2,1]).filter (isMode (-5) [1,4,9,8,11,10,13,8,5,2,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (1) [1,4,9,8,11,10,13,8,5,2,1]) = 78 := g1198
  have c0false : greedyBound 2 (-5) (branch false (-5) (1) [1,4,9,8,11,10,13,8,5,2,1]) = 179 := g1234
  rw [c0true, c0false]
  decide +kernel

theorem g1242 : greedyBound 3 (-4) [1,3,5,6,0,4,3,1,1] = 382 := by
  have hp : predict [1,3,5,6,0,4,3,1,1] = [1,4,9,14,11,10,7,8,5,2,1] := by decide +kernel
  have hc : (options (-5) [1,4,9,14,11,10,7,8,5,2,1]).filter (isMode (-5) [1,4,9,14,11,10,7,8,5,2,1]) = [-2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [1,4,9,14,11,10,7,8,5,2,1]).filter (isMode (-5) [1,4,9,14,11,10,7,8,5,2,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-2) [1,4,9,14,11,10,7,8,5,2,1]) = 84 := g1239
  have c0false : greedyBound 2 (-5) (branch false (-5) (-2) [1,4,9,14,11,10,7,8,5,2,1]) = 172 := g1241
  rw [c0true, c0false]
  decide +kernel

theorem g1248 : greedyBound 3 (-4) [0,0,0,1,1,0,3,3,1] = 178 := by
  have hp : predict [0,0,0,1,1,0,3,3,1] = [0,0,0,1,2,2,4,6,7,4,1] := by decide +kernel
  have hc : (options (-5) [0,0,0,1,2,2,4,6,7,4,1]).filter (isMode (-5) [0,0,0,1,2,2,4,6,7,4,1]) = [3] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,1,2,2,4,6,7,4,1]).filter (isMode (-5) [0,0,0,1,2,2,4,6,7,4,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (3) [0,0,0,1,2,2,4,6,7,4,1]) = 42 := g794
  have c0false : greedyBound 2 (-5) (branch false (-5) (3) [0,0,0,1,2,2,4,6,7,4,1]) = 73 := g1247
  rw [c0true, c0false]
  decide +kernel

theorem g1251 : greedyBound 3 (-4) [0,0,0,1,1,3,0,3,1] = 159 := by
  have hp : predict [0,0,0,1,1,3,0,3,1] = [0,0,0,1,2,5,4,6,4,4,1] := by decide +kernel
  have hc : (options (-5) [0,0,0,1,2,5,4,6,4,4,1]).filter (isMode (-5) [0,0,0,1,2,5,4,6,4,4,1]) = [2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,1,2,5,4,6,4,4,1]).filter (isMode (-5) [0,0,0,1,2,5,4,6,4,4,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (2) [0,0,0,1,2,5,4,6,4,4,1]) = 36 := g657
  have c0false : greedyBound 2 (-5) (branch false (-5) (2) [0,0,0,1,2,5,4,6,4,4,1]) = 69 := g1250
  rw [c0true, c0false]
  decide +kernel

theorem g1255 : greedyBound 3 (-4) [0,0,0,1,1,3,3,0,1] = 177 := by
  have hp : predict [0,0,0,1,1,3,3,0,1] = [0,0,0,1,2,5,7,6,4,1,1] := by decide +kernel
  have hc : (options (-5) [0,0,0,1,2,5,7,6,4,1,1]).filter (isMode (-5) [0,0,0,1,2,5,7,6,4,1,1]) = [1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,1,2,5,7,6,4,1,1]).filter (isMode (-5) [0,0,0,1,2,5,7,6,4,1,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,0,1,2,5,7,6,4,1,1]) = 42 := g315
  have c0false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,0,1,2,5,7,6,4,1,1]) = 72 := g1254
  rw [c0true, c0false]
  decide +kernel

theorem g1260 : greedyBound 3 (-4) [0,0,0,1,0,3,3,1,1] = 177 := by
  have hp : predict [0,0,0,1,0,3,3,1,1] = [0,0,0,1,1,4,6,7,5,2,1] := by decide +kernel
  have hc : (options (-5) [0,0,0,1,1,4,6,7,5,2,1]).filter (isMode (-5) [0,0,0,1,1,4,6,7,5,2,1]) = [2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,1,1,4,6,7,5,2,1]).filter (isMode (-5) [0,0,0,1,1,4,6,7,5,2,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (2) [0,0,0,1,1,4,6,7,5,2,1]) = 42 := g788
  have c0false : greedyBound 2 (-5) (branch false (-5) (2) [0,0,0,1,1,4,6,7,5,2,1]) = 72 := g1259
  rw [c0true, c0false]
  decide +kernel

theorem g1263 : greedyBound 3 (-4) [0,0,0,1,3,0,3,1,1] = 159 := by
  have hp : predict [0,0,0,1,3,0,3,1,1] = [0,0,0,1,4,4,6,4,5,2,1] := by decide +kernel
  have hc : (options (-5) [0,0,0,1,4,4,6,4,5,2,1]).filter (isMode (-5) [0,0,0,1,4,4,6,4,5,2,1]) = [1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,1,4,4,6,4,5,2,1]).filter (isMode (-5) [0,0,0,1,4,4,6,4,5,2,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,0,1,4,4,6,4,5,2,1]) = 36 := g650
  have c0false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,0,1,4,4,6,4,5,2,1]) = 69 := g1262
  rw [c0true, c0false]
  decide +kernel

theorem g1266 : greedyBound 3 (-4) [0,0,0,1,3,3,0,1,1] = 178 := by
  have hp : predict [0,0,0,1,3,3,0,1,1] = [0,0,0,1,4,7,6,4,2,2,1] := by decide +kernel
  have hc : (options (-5) [0,0,0,1,4,7,6,4,2,2,1]).filter (isMode (-5) [0,0,0,1,4,7,6,4,2,2,1]) = [0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,1,4,7,6,4,2,2,1]).filter (isMode (-5) [0,0,0,1,4,7,6,4,2,2,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,0,1,4,7,6,4,2,2,1]) = 42 := g398
  have c0false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,0,1,4,7,6,4,2,2,1]) = 73 := g1265
  rw [c0true, c0false]
  decide +kernel

theorem g1273 : greedyBound 3 (-4) [0,0,1,0,2,2,2,2,1] = 174 := by
  have hp : predict [0,0,1,0,2,2,2,2,1] = [0,0,1,1,3,4,6,6,5,3,1] := by decide +kernel
  have hc : (options (-5) [0,0,1,1,3,4,6,6,5,3,1]).filter (isMode (-5) [0,0,1,1,3,4,6,6,5,3,1]) = [1,2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,1,1,3,4,6,6,5,3,1]).filter (isMode (-5) [0,0,1,1,3,4,6,6,5,3,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,1,1,3,4,6,6,5,3,1]) = 36 := g650
  have c0false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,1,1,3,4,6,6,5,3,1]) = 84 := g1270
  have c1true : greedyBound 2 (-5) (branch true (-5) (2) [0,0,1,1,3,4,6,6,5,3,1]) = 36 := g657
  have c1false : greedyBound 2 (-5) (branch false (-5) (2) [0,0,1,1,3,4,6,6,5,3,1]) = 81 := g1272
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g1276 : greedyBound 3 (-4) [0,0,1,2,0,2,2,2,1] = 160 := by
  have hp : predict [0,0,1,2,0,2,2,2,1] = [0,0,1,3,3,4,4,6,5,3,1] := by decide +kernel
  have hc : (options (-5) [0,0,1,3,3,4,4,6,5,3,1]).filter (isMode (-5) [0,0,1,3,3,4,4,6,5,3,1]) = [2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,1,3,3,4,4,6,5,3,1]).filter (isMode (-5) [0,0,1,3,3,4,4,6,5,3,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (2) [0,0,1,3,3,4,4,6,5,3,1]) = 36 := g657
  have c0false : greedyBound 2 (-5) (branch false (-5) (2) [0,0,1,3,3,4,4,6,5,3,1]) = 70 := g1275
  rw [c0true, c0false]
  decide +kernel

theorem g1281 : greedyBound 3 (-4) [0,0,1,2,2,0,2,2,1] = 154 := by
  have hp : predict [0,0,1,2,2,0,2,2,1] = [0,0,1,3,5,4,4,4,5,3,1] := by decide +kernel
  have hc : (options (-5) [0,0,1,3,5,4,4,4,5,3,1]).filter (isMode (-5) [0,0,1,3,5,4,4,4,5,3,1]) = [-1,3] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,1,3,5,4,4,4,5,3,1]).filter (isMode (-5) [0,0,1,3,5,4,4,4,5,3,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-1) [0,0,1,3,5,4,4,4,5,3,1]) = 30 := g1188
  have c0false : greedyBound 2 (-5) (branch false (-5) (-1) [0,0,1,3,5,4,4,4,5,3,1]) = 79 := g1278
  have c1true : greedyBound 2 (-5) (branch true (-5) (3) [0,0,1,3,5,4,4,4,5,3,1]) = 30 := g1210
  have c1false : greedyBound 2 (-5) (branch false (-5) (3) [0,0,1,3,5,4,4,4,5,3,1]) = 79 := g1280
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g1284 : greedyBound 3 (-4) [0,0,1,2,2,2,0,2,1] = 160 := by
  have hp : predict [0,0,1,2,2,2,0,2,1] = [0,0,1,3,5,6,4,4,3,3,1] := by decide +kernel
  have hc : (options (-5) [0,0,1,3,5,6,4,4,3,3,1]).filter (isMode (-5) [0,0,1,3,5,6,4,4,3,3,1]) = [0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,1,3,5,6,4,4,3,3,1]).filter (isMode (-5) [0,0,1,3,5,6,4,4,3,3,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,1,3,5,6,4,4,3,3,1]) = 36 := g333
  have c0false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,1,3,5,6,4,4,3,3,1]) = 70 := g1283
  rw [c0true, c0false]
  decide +kernel

theorem g1289 : greedyBound 3 (-4) [0,0,1,2,2,2,2,0,1] = 174 := by
  have hp : predict [0,0,1,2,2,2,2,0,1] = [0,0,1,3,5,6,6,4,3,1,1] := by decide +kernel
  have hc : (options (-5) [0,0,1,3,5,6,6,4,3,1,1]).filter (isMode (-5) [0,0,1,3,5,6,6,4,3,1,1]) = [0,1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,1,3,5,6,6,4,3,1,1]).filter (isMode (-5) [0,0,1,3,5,6,6,4,3,1,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,1,3,5,6,6,4,3,1,1]) = 36 := g333
  have c0false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,1,3,5,6,6,4,3,1,1]) = 81 := g1286
  have c1true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,1,3,5,6,6,4,3,1,1]) = 36 := g650
  have c1false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,1,3,5,6,6,4,3,1,1]) = 84 := g1288
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g1298 : greedyBound 3 (-4) [0,0,0,0,0,1,0,2,1] = 85 := by
  have hp : predict [0,0,0,0,0,1,0,2,1] = [0,0,0,0,0,1,1,3,3,3,1] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,0,1,1,3,3,3,1]).filter (isMode (-5) [0,0,0,0,0,1,1,3,3,3,1]) = [2,3,4] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,0,1,1,3,3,3,1]).filter (isMode (-5) [0,0,0,0,0,1,1,3,3,3,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (2) [0,0,0,0,0,1,1,3,3,3,1]) = 18 := g347
  have c0false : greedyBound 2 (-5) (branch false (-5) (2) [0,0,0,0,0,1,1,3,3,3,1]) = 40 := g1293
  have c1true : greedyBound 2 (-5) (branch true (-5) (3) [0,0,0,0,0,1,1,3,3,3,1]) = 18 := g833
  have c1false : greedyBound 2 (-5) (branch false (-5) (3) [0,0,0,0,0,1,1,3,3,3,1]) = 35 := g1295
  have c2true : greedyBound 2 (-5) (branch true (-5) (4) [0,0,0,0,0,1,1,3,3,3,1]) = 18 := g885
  have c2false : greedyBound 2 (-5) (branch false (-5) (4) [0,0,0,0,0,1,1,3,3,3,1]) = 39 := g1297
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g1305 : greedyBound 3 (-4) [0,0,0,0,0,1,2,0,1] = 85 := by
  have hp : predict [0,0,0,0,0,1,2,0,1] = [0,0,0,0,0,1,3,3,3,1,1] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,0,1,3,3,3,1,1]).filter (isMode (-5) [0,0,0,0,0,1,3,3,3,1,1]) = [1,2,3] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,0,1,3,3,3,1,1]).filter (isMode (-5) [0,0,0,0,0,1,3,3,3,1,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,0,0,0,1,3,3,3,1,1]) = 18 := g328
  have c0false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,0,0,0,1,3,3,3,1,1]) = 39 := g1300
  have c1true : greedyBound 2 (-5) (branch true (-5) (2) [0,0,0,0,0,1,3,3,3,1,1]) = 18 := g347
  have c1false : greedyBound 2 (-5) (branch false (-5) (2) [0,0,0,0,0,1,3,3,3,1,1]) = 35 := g1302
  have c2true : greedyBound 2 (-5) (branch true (-5) (3) [0,0,0,0,0,1,3,3,3,1,1]) = 18 := g833
  have c2false : greedyBound 2 (-5) (branch false (-5) (3) [0,0,0,0,0,1,3,3,3,1,1]) = 40 := g1304
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g1320 : greedyBound 3 (-4) [0,0,0,0,1,1,0,1,1] = 68 := by
  have hp : predict [0,0,0,0,1,1,0,1,1] = [0,0,0,0,1,2,2,2,2,2,1] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,1,2,2,2,2,2,1]).filter (isMode (-5) [0,0,0,0,1,2,2,2,2,2,1]) = [0,1,2,3,4] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,1,2,2,2,2,2,1]).filter (isMode (-5) [0,0,0,0,1,2,2,2,2,2,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (0) [0,0,0,0,1,2,2,2,2,2,1]) = 12 := g137
  have c0false : greedyBound 2 (-5) (branch false (-5) (0) [0,0,0,0,1,2,2,2,2,2,1]) = 38 := g1309
  have c1true : greedyBound 2 (-5) (branch true (-5) (1) [0,0,0,0,1,2,2,2,2,2,1]) = 12 := g286
  have c1false : greedyBound 2 (-5) (branch false (-5) (1) [0,0,0,0,1,2,2,2,2,2,1]) = 35 := g1311
  have c2true : greedyBound 2 (-5) (branch true (-5) (2) [0,0,0,0,1,2,2,2,2,2,1]) = 12 := g388
  have c2false : greedyBound 2 (-5) (branch false (-5) (2) [0,0,0,0,1,2,2,2,2,2,1]) = 33 := g1314
  have c3true : greedyBound 2 (-5) (branch true (-5) (3) [0,0,0,0,1,2,2,2,2,2,1]) = 12 := g723
  have c3false : greedyBound 2 (-5) (branch false (-5) (3) [0,0,0,0,1,2,2,2,2,2,1]) = 35 := g1316
  have c4true : greedyBound 2 (-5) (branch true (-5) (4) [0,0,0,0,1,2,2,2,2,2,1]) = 12 := g982
  have c4false : greedyBound 2 (-5) (branch false (-5) (4) [0,0,0,0,1,2,2,2,2,2,1]) = 38 := g1319
  rw [c0true, c0false, c1true, c1false, c2true, c2false, c3true, c3false, c4true, c4false]
  decide +kernel

theorem g1330 : greedyBound 3 (-4) [0,0,0,0,0,0,0,1,1] = 49 := by
  have hp : predict [0,0,0,0,0,0,0,1,1] = [0,0,0,0,0,0,0,1,2,2,1] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,0,0,0,1,2,2,1]).filter (isMode (-5) [0,0,0,0,0,0,0,1,2,2,1]) = [3,4] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,0,0,0,1,2,2,1]).filter (isMode (-5) [0,0,0,0,0,0,0,1,2,2,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (3) [0,0,0,0,0,0,0,1,2,2,1]) = 12 := g723
  have c0false : greedyBound 2 (-5) (branch false (-5) (3) [0,0,0,0,0,0,0,1,2,2,1]) = 19 := g1325
  have c1true : greedyBound 2 (-5) (branch true (-5) (4) [0,0,0,0,0,0,0,1,2,2,1]) = 12 := g982
  have c1false : greedyBound 2 (-5) (branch false (-5) (4) [0,0,0,0,0,0,0,1,2,2,1]) = 19 := g1329
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g1337 : greedyBound 3 (-4) [0,0,0,0,0,0,1,0,1] = 44 := by
  have hp : predict [0,0,0,0,0,0,1,0,1] = [0,0,0,0,0,0,1,1,2,1,1] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,0,0,1,1,2,1,1]).filter (isMode (-5) [0,0,0,0,0,0,1,1,2,1,1]) = [3] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,0,0,1,1,2,1,1]).filter (isMode (-5) [0,0,0,0,0,0,1,1,2,1,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (3) [0,0,0,0,0,0,1,1,2,1,1]) = 12 := g723
  have c0false : greedyBound 2 (-5) (branch false (-5) (3) [0,0,0,0,0,0,1,1,2,1,1]) = 14 := g1336
  rw [c0true, c0false]
  decide +kernel

theorem g1347 : greedyBound 3 (-4) [0,0,0,0,0,0,0,0,1] = 26 := by
  have hp : predict [0,0,0,0,0,0,0,0,1] = [0,0,0,0,0,0,0,0,1,1,1] := by decide +kernel
  have hc : (options (-5) [0,0,0,0,0,0,0,0,1,1,1]).filter (isMode (-5) [0,0,0,0,0,0,0,0,1,1,1]) = [3,4,5] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,0,0,0,0,0,0,1,1,1]).filter (isMode (-5) [0,0,0,0,0,0,0,0,1,1,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (3) [0,0,0,0,0,0,0,0,1,1,1]) = 6 := g573
  have c0false : greedyBound 2 (-5) (branch false (-5) (3) [0,0,0,0,0,0,0,0,1,1,1]) = 11 := g1340
  have c1true : greedyBound 2 (-5) (branch true (-5) (4) [0,0,0,0,0,0,0,0,1,1,1]) = 6 := g1155
  have c1false : greedyBound 2 (-5) (branch false (-5) (4) [0,0,0,0,0,0,0,0,1,1,1]) = 10 := g1342
  have c2true : greedyBound 2 (-5) (branch true (-5) (5) [0,0,0,0,0,0,0,0,1,1,1]) = 6 := g1346
  have c2false : greedyBound 2 (-5) (branch false (-5) (5) [0,0,0,0,0,0,0,0,1,1,1]) = 11 := g1149
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g1364 : greedyBound 3 (-4) [0,2,2,0,2,2,0,0,0] = 136 := by
  have hp : predict [0,2,2,0,2,2,0,0,0] = [0,2,4,4,4,4,4,2,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,2,4,4,4,4,4,2,0,0,0]).filter (isMode (-5) [0,2,4,4,4,4,4,2,0,0,0]) = [-3,-2,-1,0,1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,2,4,4,4,4,4,2,0,0,0]).filter (isMode (-5) [0,2,4,4,4,4,4,2,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-3) [0,2,4,4,4,4,4,2,0,0,0]) = 24 := g586
  have c0false : greedyBound 2 (-5) (branch false (-5) (-3) [0,2,4,4,4,4,4,2,0,0,0]) = 76 := g1353
  have c1true : greedyBound 2 (-5) (branch true (-5) (-2) [0,2,4,4,4,4,4,2,0,0,0]) = 24 := g290
  have c1false : greedyBound 2 (-5) (branch false (-5) (-2) [0,2,4,4,4,4,4,2,0,0,0]) = 70 := g1355
  have c2true : greedyBound 2 (-5) (branch true (-5) (-1) [0,2,4,4,4,4,4,2,0,0,0]) = 24 := g255
  have c2false : greedyBound 2 (-5) (branch false (-5) (-1) [0,2,4,4,4,4,4,2,0,0,0]) = 66 := g1358
  have c3true : greedyBound 2 (-5) (branch true (-5) (0) [0,2,4,4,4,4,4,2,0,0,0]) = 24 := g265
  have c3false : greedyBound 2 (-5) (branch false (-5) (0) [0,2,4,4,4,4,4,2,0,0,0]) = 70 := g1360
  have c4true : greedyBound 2 (-5) (branch true (-5) (1) [0,2,4,4,4,4,4,2,0,0,0]) = 24 := g367
  have c4false : greedyBound 2 (-5) (branch false (-5) (1) [0,2,4,4,4,4,4,2,0,0,0]) = 76 := g1363
  rw [c0true, c0false, c1true, c1false, c2true, c2false, c3true, c3false, c4true, c4false]
  decide +kernel

theorem g1372 : greedyBound 3 (-4) [0,0,4,0,0,0,0,0,0] = 104 := by
  have hp : predict [0,0,4,0,0,0,0,0,0] = [0,0,4,4,4,0,0,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,4,4,4,0,0,0,0,0,0]).filter (isMode (-5) [0,0,4,4,4,0,0,0,0,0,0]) = [-3,-2,-1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,4,4,4,0,0,0,0,0,0]).filter (isMode (-5) [0,0,4,4,4,0,0,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-3) [0,0,4,4,4,0,0,0,0,0,0]) = 24 := g586
  have c0false : greedyBound 2 (-5) (branch false (-5) (-3) [0,0,4,4,4,0,0,0,0,0,0]) = 44 := g731
  have c1true : greedyBound 2 (-5) (branch true (-5) (-2) [0,0,4,4,4,0,0,0,0,0,0]) = 24 := g290
  have c1false : greedyBound 2 (-5) (branch false (-5) (-2) [0,0,4,4,4,0,0,0,0,0,0]) = 40 := g1367
  have c2true : greedyBound 2 (-5) (branch true (-5) (-1) [0,0,4,4,4,0,0,0,0,0,0]) = 24 := g255
  have c2false : greedyBound 2 (-5) (branch false (-5) (-1) [0,0,4,4,4,0,0,0,0,0,0]) = 44 := g1371
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g1379 : greedyBound 3 (-4) [0,2,0,4,2,0,0,0,0] = 170 := by
  have hp : predict [0,2,0,4,2,0,0,0,0] = [0,2,2,6,6,6,2,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,2,2,6,6,6,2,0,0,0,0]).filter (isMode (-5) [0,2,2,6,6,6,2,0,0,0,0]) = [-2,-1,0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,2,2,6,6,6,2,0,0,0,0]).filter (isMode (-5) [0,2,2,6,6,6,2,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-2) [0,2,2,6,6,6,2,0,0,0,0]) = 36 := g507
  have c0false : greedyBound 2 (-5) (branch false (-5) (-2) [0,2,2,6,6,6,2,0,0,0,0]) = 80 := g1374
  have c1true : greedyBound 2 (-5) (branch true (-5) (-1) [0,2,2,6,6,6,2,0,0,0,0]) = 36 := g406
  have c1false : greedyBound 2 (-5) (branch false (-5) (-1) [0,2,2,6,6,6,2,0,0,0,0]) = 70 := g1376
  have c2true : greedyBound 2 (-5) (branch true (-5) (0) [0,2,2,6,6,6,2,0,0,0,0]) = 36 := g333
  have c2false : greedyBound 2 (-5) (branch false (-5) (0) [0,2,2,6,6,6,2,0,0,0,0]) = 78 := g1378
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g1389 : greedyBound 3 (-4) [0,2,4,0,2,0,0,0,0] = 170 := by
  have hp : predict [0,2,4,0,2,0,0,0,0] = [0,2,6,6,6,2,2,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,2,6,6,6,2,2,0,0,0,0]).filter (isMode (-5) [0,2,6,6,6,2,2,0,0,0,0]) = [-3,-2,-1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,2,6,6,6,2,2,0,0,0,0]).filter (isMode (-5) [0,2,6,6,6,2,2,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-3) [0,2,6,6,6,2,2,0,0,0,0]) = 36 := g1382
  have c0false : greedyBound 2 (-5) (branch false (-5) (-3) [0,2,6,6,6,2,2,0,0,0,0]) = 78 := g1384
  have c1true : greedyBound 2 (-5) (branch true (-5) (-2) [0,2,6,6,6,2,2,0,0,0,0]) = 36 := g507
  have c1false : greedyBound 2 (-5) (branch false (-5) (-2) [0,2,6,6,6,2,2,0,0,0,0]) = 70 := g1386
  have c2true : greedyBound 2 (-5) (branch true (-5) (-1) [0,2,6,6,6,2,2,0,0,0,0]) = 36 := g406
  have c2false : greedyBound 2 (-5) (branch false (-5) (-1) [0,2,6,6,6,2,2,0,0,0,0]) = 80 := g1388
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g1397 : greedyBound 3 (-4) [1,2,2,4,6,0,4,1,0] = 331 := by
  have hp : predict [1,2,2,4,6,0,4,1,0] = [1,3,5,8,12,10,10,5,5,1,0] := by decide +kernel
  have hc : (options (-5) [1,3,5,8,12,10,10,5,5,1,0]).filter (isMode (-5) [1,3,5,8,12,10,10,5,5,1,0]) = [-1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [1,3,5,8,12,10,10,5,5,1,0]).filter (isMode (-5) [1,3,5,8,12,10,10,5,5,1,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-1) [1,3,5,8,12,10,10,5,5,1,0]) = 72 := g1394
  have c0false : greedyBound 2 (-5) (branch false (-5) (-1) [1,3,5,8,12,10,10,5,5,1,0]) = 151 := g1396
  rw [c0true, c0false]
  decide +kernel

theorem g1405 : greedyBound 3 (-4) [1,2,5,4,0,4,4,1,0] = 327 := by
  have hp : predict [1,2,5,4,0,4,4,1,0] = [1,3,8,11,9,8,8,9,5,1,0] := by decide +kernel
  have hc : (options (-5) [1,3,8,11,9,8,8,9,5,1,0]).filter (isMode (-5) [1,3,8,11,9,8,8,9,5,1,0]) = [-2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [1,3,8,11,9,8,8,9,5,1,0]).filter (isMode (-5) [1,3,8,11,9,8,8,9,5,1,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-2) [1,3,8,11,9,8,8,9,5,1,0]) = 66 := g1401
  have c0false : greedyBound 2 (-5) (branch false (-5) (-2) [1,3,8,11,9,8,8,9,5,1,0]) = 162 := g1404
  rw [c0true, c0false]
  decide +kernel

theorem g1412 : greedyBound 3 (-4) [1,2,5,0,6,4,1,1,0] = 333 := by
  have hp : predict [1,2,5,0,6,4,1,1,0] = [1,3,8,7,11,10,11,6,2,1,0] := by decide +kernel
  have hc : (options (-5) [1,3,8,7,11,10,11,6,2,1,0]).filter (isMode (-5) [1,3,8,7,11,10,11,6,2,1,0]) = [-1,1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [1,3,8,7,11,10,11,6,2,1,0]).filter (isMode (-5) [1,3,8,7,11,10,11,6,2,1,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-1) [1,3,8,7,11,10,11,6,2,1,0]) = 66 := g849
  have c0false : greedyBound 2 (-5) (branch false (-5) (-1) [1,3,8,7,11,10,11,6,2,1,0]) = 161 := g1408
  have c1true : greedyBound 2 (-5) (branch true (-5) (1) [1,3,8,7,11,10,11,6,2,1,0]) = 66 := g1011
  have c1false : greedyBound 2 (-5) (branch false (-5) (1) [1,3,8,7,11,10,11,6,2,1,0]) = 168 := g1411
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g1421 : greedyBound 3 (-4) [0,3,0,3,0,0,0,0,0] = 132 := by
  have hp : predict [0,3,0,3,0,0,0,0,0] = [0,3,3,6,3,3,0,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,3,3,6,3,3,0,0,0,0,0]).filter (isMode (-5) [0,3,3,6,3,3,0,0,0,0,0]) = [-2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,3,3,6,3,3,0,0,0,0,0]).filter (isMode (-5) [0,3,3,6,3,3,0,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-2) [0,3,3,6,3,3,0,0,0,0,0]) = 36 := g507
  have c0false : greedyBound 2 (-5) (branch false (-5) (-2) [0,3,3,6,3,3,0,0,0,0,0]) = 42 := g1420
  rw [c0true, c0false]
  decide +kernel

theorem g1431 : greedyBound 3 (-4) [0,3,3,0,0,0,0,0,0] = 147 := by
  have hp : predict [0,3,3,0,0,0,0,0,0] = [0,3,6,6,3,0,0,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,3,6,6,3,0,0,0,0,0,0]).filter (isMode (-5) [0,3,6,6,3,0,0,0,0,0,0]) = [-3,-2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,3,6,6,3,0,0,0,0,0,0]).filter (isMode (-5) [0,3,6,6,3,0,0,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-3) [0,3,6,6,3,0,0,0,0,0,0]) = 36 := g1382
  have c0false : greedyBound 2 (-5) (branch false (-5) (-3) [0,3,6,6,3,0,0,0,0,0,0]) = 57 := g1425
  have c1true : greedyBound 2 (-5) (branch true (-5) (-2) [0,3,6,6,3,0,0,0,0,0,0]) = 36 := g507
  have c1false : greedyBound 2 (-5) (branch false (-5) (-2) [0,3,6,6,3,0,0,0,0,0,0]) = 57 := g1430
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g1438 : greedyBound 3 (-4) [1,1,4,6,0,5,2,1,0] = 333 := by
  have hp : predict [1,1,4,6,0,5,2,1,0] = [1,2,6,11,10,11,7,8,3,1,0] := by decide +kernel
  have hc : (options (-5) [1,2,6,11,10,11,7,8,3,1,0]).filter (isMode (-5) [1,2,6,11,10,11,7,8,3,1,0]) = [-2,0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [1,2,6,11,10,11,7,8,3,1,0]).filter (isMode (-5) [1,2,6,11,10,11,7,8,3,1,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-2) [1,2,6,11,10,11,7,8,3,1,0]) = 66 := g1401
  have c0false : greedyBound 2 (-5) (branch false (-5) (-2) [1,2,6,11,10,11,7,8,3,1,0]) = 168 := g1434
  have c1true : greedyBound 2 (-5) (branch true (-5) (0) [1,2,6,11,10,11,7,8,3,1,0]) = 66 := g899
  have c1false : greedyBound 2 (-5) (branch false (-5) (0) [1,2,6,11,10,11,7,8,3,1,0]) = 161 := g1437
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g1444 : greedyBound 3 (-4) [1,4,4,0,4,5,2,1,0] = 327 := by
  have hp : predict [1,4,4,0,4,5,2,1,0] = [1,5,9,8,8,9,11,8,3,1,0] := by decide +kernel
  have hc : (options (-5) [1,5,9,8,8,9,11,8,3,1,0]).filter (isMode (-5) [1,5,9,8,8,9,11,8,3,1,0]) = [1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [1,5,9,8,8,9,11,8,3,1,0]).filter (isMode (-5) [1,5,9,8,8,9,11,8,3,1,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (1) [1,5,9,8,8,9,11,8,3,1,0]) = 66 := g1011
  have c0false : greedyBound 2 (-5) (branch false (-5) (1) [1,5,9,8,8,9,11,8,3,1,0]) = 162 := g1443
  rw [c0true, c0false]
  decide +kernel

theorem g1451 : greedyBound 3 (-4) [0,0,7,0,0,0,0,0,0] = 182 := by
  have hp : predict [0,0,7,0,0,0,0,0,0] = [0,0,7,7,7,0,0,0,0,0,0] := by decide +kernel
  have hc : (options (-5) [0,0,7,7,7,0,0,0,0,0,0]).filter (isMode (-5) [0,0,7,7,7,0,0,0,0,0,0]) = [-3,-2,-1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [0,0,7,7,7,0,0,0,0,0,0]).filter (isMode (-5) [0,0,7,7,7,0,0,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (-3) [0,0,7,7,7,0,0,0,0,0,0]) = 42 := g626
  have c0false : greedyBound 2 (-5) (branch false (-5) (-3) [0,0,7,7,7,0,0,0,0,0,0]) = 77 := g1034
  have c1true : greedyBound 2 (-5) (branch true (-5) (-2) [0,0,7,7,7,0,0,0,0,0,0]) = 42 := g412
  have c1false : greedyBound 2 (-5) (branch false (-5) (-2) [0,0,7,7,7,0,0,0,0,0,0]) = 70 := g1447
  have c2true : greedyBound 2 (-5) (branch true (-5) (-1) [0,0,7,7,7,0,0,0,0,0,0]) = 42 := g352
  have c2false : greedyBound 2 (-5) (branch false (-5) (-1) [0,0,7,7,7,0,0,0,0,0,0]) = 77 := g1450
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g1454 : greedyBound 3 (-4) [1,4,0,6,4,2,2,1,0] = 331 := by
  have hp : predict [1,4,0,6,4,2,2,1,0] = [1,5,5,10,10,12,8,5,3,1,0] := by decide +kernel
  have hc : (options (-5) [1,5,5,10,10,12,8,5,3,1,0]).filter (isMode (-5) [1,5,5,10,10,12,8,5,3,1,0]) = [0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-5) [1,5,5,10,10,12,8,5,3,1,0]).filter (isMode (-5) [1,5,5,10,10,12,8,5,3,1,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-4:ℤ)-1 = -5 by decide]
  have c0true : greedyBound 2 (-5) (branch true (-5) (0) [1,5,5,10,10,12,8,5,3,1,0]) = 72 := g802
  have c0false : greedyBound 2 (-5) (branch false (-5) (0) [1,5,5,10,10,12,8,5,3,1,0]) = 151 := g1453
  rw [c0true, c0false]
  decide +kernel

end FelixHunt

namespace FelixHunt
set_option maxRecDepth 8000
set_option maxHeartbeats 0
theorem g89 : greedyBound 4 (-3) [1,0,0,0,0,0,0] = 102 := by
  have hp : predict [1,0,0,0,0,0,0] = [1,1,1,0,0,0,0,0,0] := by decide +kernel
  have hc : (options (-4) [1,1,1,0,0,0,0,0,0]).filter (isMode (-4) [1,1,1,0,0,0,0,0,0]) = [-4,-3,-2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [1,1,1,0,0,0,0,0,0]).filter (isMode (-4) [1,1,1,0,0,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (-4) [1,1,1,0,0,0,0,0,0]) = 26 := g26
  have c0false : greedyBound 3 (-4) (branch false (-4) (-4) [1,1,1,0,0,0,0,0,0]) = 49 := g48
  have c1true : greedyBound 3 (-4) (branch true (-4) (-3) [1,1,1,0,0,0,0,0,0]) = 26 := g58
  have c1false : greedyBound 3 (-4) (branch false (-4) (-3) [1,1,1,0,0,0,0,0,0]) = 44 := g65
  have c2true : greedyBound 3 (-4) (branch true (-4) (-2) [1,1,1,0,0,0,0,0,0]) = 26 := g75
  have c2false : greedyBound 3 (-4) (branch false (-4) (-2) [1,1,1,0,0,0,0,0,0]) = 49 := g88
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g152 : greedyBound 4 (-3) [0,1,1,0,0,0,0] = 191 := by
  have hp : predict [0,1,1,0,0,0,0] = [0,1,2,2,1,0,0,0,0] := by decide +kernel
  have hc : (options (-4) [0,1,2,2,1,0,0,0,0]).filter (isMode (-4) [0,1,2,2,1,0,0,0,0]) = [-2,-1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,1,2,2,1,0,0,0,0]).filter (isMode (-4) [0,1,2,2,1,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (-2) [0,1,2,2,1,0,0,0,0]) = 52 := g105
  have c0false : greedyBound 3 (-4) (branch false (-4) (-2) [0,1,2,2,1,0,0,0,0]) = 85 := g127
  have c1true : greedyBound 3 (-4) (branch true (-4) (-1) [0,1,2,2,1,0,0,0,0]) = 52 := g138
  have c1false : greedyBound 3 (-4) (branch false (-4) (-1) [0,1,2,2,1,0,0,0,0]) = 85 := g151
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g179 : greedyBound 4 (-3) [0,1,0,0,0,0,0] = 102 := by
  have hp : predict [0,1,0,0,0,0,0] = [0,1,1,1,0,0,0,0,0] := by decide +kernel
  have hc : (options (-4) [0,1,1,1,0,0,0,0,0]).filter (isMode (-4) [0,1,1,1,0,0,0,0,0]) = [-3,-2,-1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,1,1,1,0,0,0,0,0]).filter (isMode (-4) [0,1,1,1,0,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (-3) [0,1,1,1,0,0,0,0,0]) = 26 := g58
  have c0false : greedyBound 3 (-4) (branch false (-4) (-3) [0,1,1,1,0,0,0,0,0]) = 49 := g161
  have c1true : greedyBound 3 (-4) (branch true (-4) (-2) [0,1,1,1,0,0,0,0,0]) = 26 := g75
  have c1false : greedyBound 3 (-4) (branch false (-4) (-2) [0,1,1,1,0,0,0,0,0]) = 44 := g168
  have c2true : greedyBound 3 (-4) (branch true (-4) (-1) [0,1,1,1,0,0,0,0,0]) = 26 := g178
  have c2false : greedyBound 3 (-4) (branch false (-4) (-1) [0,1,1,1,0,0,0,0,0]) = 49 := g48
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g197 : greedyBound 4 (-3) [1,0,1,0,0,0,0] = 174 := by
  have hp : predict [1,0,1,0,0,0,0] = [1,1,2,1,1,0,0,0,0] := by decide +kernel
  have hc : (options (-4) [1,1,2,1,1,0,0,0,0]).filter (isMode (-4) [1,1,2,1,1,0,0,0,0]) = [-2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [1,1,2,1,1,0,0,0,0]).filter (isMode (-4) [1,1,2,1,1,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (-2) [1,1,2,1,1,0,0,0,0]) = 52 := g105
  have c0false : greedyBound 3 (-4) (branch false (-4) (-2) [1,1,2,1,1,0,0,0,0]) = 68 := g196
  rw [c0true, c0false]
  decide +kernel

theorem g224 : greedyBound 4 (-3) [0,0,1,0,0,0,0] = 102 := by
  have hp : predict [0,0,1,0,0,0,0] = [0,0,1,1,1,0,0,0,0] := by decide +kernel
  have hc : (options (-4) [0,0,1,1,1,0,0,0,0]).filter (isMode (-4) [0,0,1,1,1,0,0,0,0]) = [-2,-1,0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,0,1,1,1,0,0,0,0]).filter (isMode (-4) [0,0,1,1,1,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (-2) [0,0,1,1,1,0,0,0,0]) = 26 := g75
  have c0false : greedyBound 3 (-4) (branch false (-4) (-2) [0,0,1,1,1,0,0,0,0]) = 49 := g206
  have c1true : greedyBound 3 (-4) (branch true (-4) (-1) [0,0,1,1,1,0,0,0,0]) = 26 := g178
  have c1false : greedyBound 3 (-4) (branch false (-4) (-1) [0,0,1,1,1,0,0,0,0]) = 44 := g213
  have c2true : greedyBound 3 (-4) (branch true (-4) (0) [0,0,1,1,1,0,0,0,0]) = 26 := g223
  have c2false : greedyBound 3 (-4) (branch false (-4) (0) [0,0,1,1,1,0,0,0,0]) = 49 := g161
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g250 : greedyBound 4 (-3) [1,1,0,0,0,0,0] = 191 := by
  have hp : predict [1,1,0,0,0,0,0] = [1,2,2,1,0,0,0,0,0] := by decide +kernel
  have hc : (options (-4) [1,2,2,1,0,0,0,0,0]).filter (isMode (-4) [1,2,2,1,0,0,0,0,0]) = [-3,-2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [1,2,2,1,0,0,0,0,0]).filter (isMode (-4) [1,2,2,1,0,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (-3) [1,2,2,1,0,0,0,0,0]) = 52 := g231
  have c0false : greedyBound 3 (-4) (branch false (-4) (-3) [1,2,2,1,0,0,0,0,0]) = 85 := g238
  have c1true : greedyBound 3 (-4) (branch true (-4) (-2) [1,2,2,1,0,0,0,0,0]) = 52 := g105
  have c1false : greedyBound 3 (-4) (branch false (-4) (-2) [1,2,2,1,0,0,0,0,0]) = 85 := g249
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g300 : greedyBound 4 (-3) [0,0,2,0,0,0,0] = 204 := by
  have hp : predict [0,0,2,0,0,0,0] = [0,0,2,2,2,0,0,0,0] := by decide +kernel
  have hc : (options (-4) [0,0,2,2,2,0,0,0,0]).filter (isMode (-4) [0,0,2,2,2,0,0,0,0]) = [-2,-1,0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,0,2,2,2,0,0,0,0]).filter (isMode (-4) [0,0,2,2,2,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (-2) [0,0,2,2,2,0,0,0,0]) = 52 := g105
  have c0false : greedyBound 3 (-4) (branch false (-4) (-2) [0,0,2,2,2,0,0,0,0]) = 98 := g270
  have c1true : greedyBound 3 (-4) (branch true (-4) (-1) [0,0,2,2,2,0,0,0,0]) = 52 := g138
  have c1false : greedyBound 3 (-4) (branch false (-4) (-1) [0,0,2,2,2,0,0,0,0]) = 88 := g277
  have c2true : greedyBound 3 (-4) (branch true (-4) (0) [0,0,2,2,2,0,0,0,0]) = 52 := g287
  have c2false : greedyBound 3 (-4) (branch false (-4) (0) [0,0,2,2,2,0,0,0,0]) = 98 := g299
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g359 : greedyBound 4 (-3) [0,1,0,2,1,0,0] = 337 := by
  have hp : predict [0,1,0,2,1,0,0] = [0,1,1,3,3,3,1,0,0] := by decide +kernel
  have hc : (options (-4) [0,1,1,3,3,3,1,0,0]).filter (isMode (-4) [0,1,1,3,3,3,1,0,0]) = [-1,0,1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,1,1,3,3,3,1,0,0]).filter (isMode (-4) [0,1,1,3,3,3,1,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (-1) [0,1,1,3,3,3,1,0,0]) = 78 := g309
  have c0false : greedyBound 3 (-4) (branch false (-4) (-1) [0,1,1,3,3,3,1,0,0]) = 178 := g319
  have c1true : greedyBound 3 (-4) (branch true (-4) (0) [0,1,1,3,3,3,1,0,0]) = 78 := g329
  have c1false : greedyBound 3 (-4) (branch false (-4) (0) [0,1,1,3,3,3,1,0,0]) = 159 := g337
  have c2true : greedyBound 3 (-4) (branch true (-4) (1) [0,1,1,3,3,3,1,0,0]) = 78 := g348
  have c2false : greedyBound 3 (-4) (branch false (-4) (1) [0,1,1,3,3,3,1,0,0]) = 177 := g358
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g390 : greedyBound 4 (-3) [0,0,0,2,0,0,0] = 204 := by
  have hp : predict [0,0,0,2,0,0,0] = [0,0,0,2,2,2,0,0,0] := by decide +kernel
  have hc : (options (-4) [0,0,0,2,2,2,0,0,0]).filter (isMode (-4) [0,0,0,2,2,2,0,0,0]) = [-1,0,1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,0,0,2,2,2,0,0,0]).filter (isMode (-4) [0,0,0,2,2,2,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (-1) [0,0,0,2,2,2,0,0,0]) = 52 := g138
  have c0false : greedyBound 3 (-4) (branch false (-4) (-1) [0,0,0,2,2,2,0,0,0]) = 98 := g372
  have c1true : greedyBound 3 (-4) (branch true (-4) (0) [0,0,0,2,2,2,0,0,0]) = 52 := g287
  have c1false : greedyBound 3 (-4) (branch false (-4) (0) [0,0,0,2,2,2,0,0,0]) = 88 := g379
  have c2true : greedyBound 3 (-4) (branch true (-4) (1) [0,0,0,2,2,2,0,0,0]) = 52 := g389
  have c2false : greedyBound 3 (-4) (branch false (-4) (1) [0,0,0,2,2,2,0,0,0]) = 98 := g270
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g417 : greedyBound 4 (-3) [0,1,2,0,1,0,0] = 337 := by
  have hp : predict [0,1,2,0,1,0,0] = [0,1,3,3,3,1,1,0,0] := by decide +kernel
  have hc : (options (-4) [0,1,3,3,3,1,1,0,0]).filter (isMode (-4) [0,1,3,3,3,1,1,0,0]) = [-2,-1,0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,1,3,3,3,1,1,0,0]).filter (isMode (-4) [0,1,3,3,3,1,1,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (-2) [0,1,3,3,3,1,1,0,0]) = 78 := g396
  have c0false : greedyBound 3 (-4) (branch false (-4) (-2) [0,1,3,3,3,1,1,0,0]) = 177 := g403
  have c1true : greedyBound 3 (-4) (branch true (-4) (-1) [0,1,3,3,3,1,1,0,0]) = 78 := g309
  have c1false : greedyBound 3 (-4) (branch false (-4) (-1) [0,1,3,3,3,1,1,0,0]) = 159 := g409
  have c2true : greedyBound 3 (-4) (branch true (-4) (0) [0,1,3,3,3,1,1,0,0]) = 78 := g329
  have c2false : greedyBound 3 (-4) (branch false (-4) (0) [0,1,3,3,3,1,1,0,0]) = 178 := g416
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g433 : greedyBound 4 (-3) [0,0,1,1,0,0,0] = 191 := by
  have hp : predict [0,0,1,1,0,0,0] = [0,0,1,2,2,1,0,0,0] := by decide +kernel
  have hc : (options (-4) [0,0,1,2,2,1,0,0,0]).filter (isMode (-4) [0,0,1,2,2,1,0,0,0]) = [-1,0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,0,1,2,2,1,0,0,0]).filter (isMode (-4) [0,0,1,2,2,1,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (-1) [0,0,1,2,2,1,0,0,0]) = 52 := g138
  have c0false : greedyBound 3 (-4) (branch false (-4) (-1) [0,0,1,2,2,1,0,0,0]) = 85 := g425
  have c1true : greedyBound 3 (-4) (branch true (-4) (0) [0,0,1,2,2,1,0,0,0]) = 52 := g287
  have c1false : greedyBound 3 (-4) (branch false (-4) (0) [0,0,1,2,2,1,0,0,0]) = 85 := g432
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g450 : greedyBound 4 (-3) [0,1,0,1,0,0,0] = 174 := by
  have hp : predict [0,1,0,1,0,0,0] = [0,1,1,2,1,1,0,0,0] := by decide +kernel
  have hc : (options (-4) [0,1,1,2,1,1,0,0,0]).filter (isMode (-4) [0,1,1,2,1,1,0,0,0]) = [-1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,1,1,2,1,1,0,0,0]).filter (isMode (-4) [0,1,1,2,1,1,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (-1) [0,1,1,2,1,1,0,0,0]) = 52 := g138
  have c0false : greedyBound 3 (-4) (branch false (-4) (-1) [0,1,1,2,1,1,0,0,0]) = 68 := g449
  rw [c0true, c0false]
  decide +kernel

theorem g477 : greedyBound 4 (-3) [0,0,0,1,0,0,0] = 102 := by
  have hp : predict [0,0,0,1,0,0,0] = [0,0,0,1,1,1,0,0,0] := by decide +kernel
  have hc : (options (-4) [0,0,0,1,1,1,0,0,0]).filter (isMode (-4) [0,0,0,1,1,1,0,0,0]) = [-1,0,1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,0,0,1,1,1,0,0,0]).filter (isMode (-4) [0,0,0,1,1,1,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (-1) [0,0,0,1,1,1,0,0,0]) = 26 := g178
  have c0false : greedyBound 3 (-4) (branch false (-4) (-1) [0,0,0,1,1,1,0,0,0]) = 49 := g459
  have c1true : greedyBound 3 (-4) (branch true (-4) (0) [0,0,0,1,1,1,0,0,0]) = 26 := g223
  have c1false : greedyBound 3 (-4) (branch false (-4) (0) [0,0,0,1,1,1,0,0,0]) = 44 := g466
  have c2true : greedyBound 3 (-4) (branch true (-4) (1) [0,0,0,1,1,1,0,0,0]) = 26 := g476
  have c2false : greedyBound 3 (-4) (branch false (-4) (1) [0,0,0,1,1,1,0,0,0]) = 49 := g206
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g517 : greedyBound 4 (-3) [1,1,0,1,1,0,0] = 280 := by
  have hp : predict [1,1,0,1,1,0,0] = [1,2,2,2,2,2,1,0,0] := by decide +kernel
  have hc : (options (-4) [1,2,2,2,2,2,1,0,0]).filter (isMode (-4) [1,2,2,2,2,2,1,0,0]) = [-3,-2,-1,0,1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [1,2,2,2,2,2,1,0,0]).filter (isMode (-4) [1,2,2,2,2,2,1,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (-3) [1,2,2,2,2,2,1,0,0]) = 52 := g231
  have c0false : greedyBound 3 (-4) (branch false (-4) (-3) [1,2,2,2,2,2,1,0,0]) = 174 := g485
  have c1true : greedyBound 3 (-4) (branch true (-4) (-2) [1,2,2,2,2,2,1,0,0]) = 52 := g105
  have c1false : greedyBound 3 (-4) (branch false (-4) (-2) [1,2,2,2,2,2,1,0,0]) = 160 := g488
  have c2true : greedyBound 3 (-4) (branch true (-4) (-1) [1,2,2,2,2,2,1,0,0]) = 52 := g138
  have c2false : greedyBound 3 (-4) (branch false (-4) (-1) [1,2,2,2,2,2,1,0,0]) = 154 := g504
  have c3true : greedyBound 3 (-4) (branch true (-4) (0) [1,2,2,2,2,2,1,0,0]) = 52 := g287
  have c3false : greedyBound 3 (-4) (branch false (-4) (0) [1,2,2,2,2,2,1,0,0]) = 160 := g510
  have c4true : greedyBound 3 (-4) (branch true (-4) (1) [1,2,2,2,2,2,1,0,0]) = 52 := g389
  have c4false : greedyBound 3 (-4) (branch false (-4) (1) [1,2,2,2,2,2,1,0,0]) = 174 := g516
  rw [c0true, c0false, c1true, c1false, c2true, c2false, c3true, c3false, c4true, c4false]
  decide +kernel

theorem g533 : greedyBound 4 (-3) [0,0,0,1,1,0,0] = 191 := by
  have hp : predict [0,0,0,1,1,0,0] = [0,0,0,1,2,2,1,0,0] := by decide +kernel
  have hc : (options (-4) [0,0,0,1,2,2,1,0,0]).filter (isMode (-4) [0,0,0,1,2,2,1,0,0]) = [0,1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,0,0,1,2,2,1,0,0]).filter (isMode (-4) [0,0,0,1,2,2,1,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (0) [0,0,0,1,2,2,1,0,0]) = 52 := g287
  have c0false : greedyBound 3 (-4) (branch false (-4) (0) [0,0,0,1,2,2,1,0,0]) = 85 := g525
  have c1true : greedyBound 3 (-4) (branch true (-4) (1) [0,0,0,1,2,2,1,0,0]) = 52 := g389
  have c1false : greedyBound 3 (-4) (branch false (-4) (1) [0,0,0,1,2,2,1,0,0]) = 85 := g532
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g548 : greedyBound 4 (-3) [0,0,1,0,1,0,0] = 174 := by
  have hp : predict [0,0,1,0,1,0,0] = [0,0,1,1,2,1,1,0,0] := by decide +kernel
  have hc : (options (-4) [0,0,1,1,2,1,1,0,0]).filter (isMode (-4) [0,0,1,1,2,1,1,0,0]) = [0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,0,1,1,2,1,1,0,0]).filter (isMode (-4) [0,0,1,1,2,1,1,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (0) [0,0,1,1,2,1,1,0,0]) = 52 := g287
  have c0false : greedyBound 3 (-4) (branch false (-4) (0) [0,0,1,1,2,1,1,0,0]) = 68 := g547
  rw [c0true, c0false]
  decide +kernel

theorem g575 : greedyBound 4 (-3) [0,0,0,0,1,0,0] = 102 := by
  have hp : predict [0,0,0,0,1,0,0] = [0,0,0,0,1,1,1,0,0] := by decide +kernel
  have hc : (options (-4) [0,0,0,0,1,1,1,0,0]).filter (isMode (-4) [0,0,0,0,1,1,1,0,0]) = [0,1,2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,0,0,0,1,1,1,0,0]).filter (isMode (-4) [0,0,0,0,1,1,1,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (0) [0,0,0,0,1,1,1,0,0]) = 26 := g223
  have c0false : greedyBound 3 (-4) (branch false (-4) (0) [0,0,0,0,1,1,1,0,0]) = 49 := g557
  have c1true : greedyBound 3 (-4) (branch true (-4) (1) [0,0,0,0,1,1,1,0,0]) = 26 := g476
  have c1false : greedyBound 3 (-4) (branch false (-4) (1) [0,0,0,0,1,1,1,0,0]) = 44 := g564
  have c2true : greedyBound 3 (-4) (branch true (-4) (2) [0,0,0,0,1,1,1,0,0]) = 26 := g574
  have c2false : greedyBound 3 (-4) (branch false (-4) (2) [0,0,0,0,1,1,1,0,0]) = 49 := g459
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g597 : greedyBound 4 (-3) [0,2,0,0,0,0,0] = 204 := by
  have hp : predict [0,2,0,0,0,0,0] = [0,2,2,2,0,0,0,0,0] := by decide +kernel
  have hc : (options (-4) [0,2,2,2,0,0,0,0,0]).filter (isMode (-4) [0,2,2,2,0,0,0,0,0]) = [-3,-2,-1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,2,2,2,0,0,0,0,0]).filter (isMode (-4) [0,2,2,2,0,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (-3) [0,2,2,2,0,0,0,0,0]) = 52 := g231
  have c0false : greedyBound 3 (-4) (branch false (-4) (-3) [0,2,2,2,0,0,0,0,0]) = 98 := g299
  have c1true : greedyBound 3 (-4) (branch true (-4) (-2) [0,2,2,2,0,0,0,0,0]) = 52 := g105
  have c1false : greedyBound 3 (-4) (branch false (-4) (-2) [0,2,2,2,0,0,0,0,0]) = 88 := g583
  have c2true : greedyBound 3 (-4) (branch true (-4) (-1) [0,2,2,2,0,0,0,0,0]) = 52 := g138
  have c2false : greedyBound 3 (-4) (branch false (-4) (-1) [0,2,2,2,0,0,0,0,0]) = 98 := g596
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g610 : greedyBound 4 (-3) [1,0,2,1,0,0,0] = 337 := by
  have hp : predict [1,0,2,1,0,0,0] = [1,1,3,3,3,1,0,0,0] := by decide +kernel
  have hc : (options (-4) [1,1,3,3,3,1,0,0,0]).filter (isMode (-4) [1,1,3,3,3,1,0,0,0]) = [-2,-1,0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [1,1,3,3,3,1,0,0,0]).filter (isMode (-4) [1,1,3,3,3,1,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (-2) [1,1,3,3,3,1,0,0,0]) = 78 := g396
  have c0false : greedyBound 3 (-4) (branch false (-4) (-2) [1,1,3,3,3,1,0,0,0]) = 178 := g601
  have c1true : greedyBound 3 (-4) (branch true (-4) (-1) [1,1,3,3,3,1,0,0,0]) = 78 := g309
  have c1false : greedyBound 3 (-4) (branch false (-4) (-1) [1,1,3,3,3,1,0,0,0]) = 159 := g605
  have c2true : greedyBound 3 (-4) (branch true (-4) (0) [1,1,3,3,3,1,0,0,0]) = 78 := g329
  have c2false : greedyBound 3 (-4) (branch false (-4) (0) [1,1,3,3,3,1,0,0,0]) = 177 := g609
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g630 : greedyBound 4 (-3) [1,2,0,1,0,0,0] = 337 := by
  have hp : predict [1,2,0,1,0,0,0] = [1,3,3,3,1,1,0,0,0] := by decide +kernel
  have hc : (options (-4) [1,3,3,3,1,1,0,0,0]).filter (isMode (-4) [1,3,3,3,1,1,0,0,0]) = [-3,-2,-1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [1,3,3,3,1,1,0,0,0]).filter (isMode (-4) [1,3,3,3,1,1,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (-3) [1,3,3,3,1,1,0,0,0]) = 78 := g616
  have c0false : greedyBound 3 (-4) (branch false (-4) (-3) [1,3,3,3,1,1,0,0,0]) = 177 := g620
  have c1true : greedyBound 3 (-4) (branch true (-4) (-2) [1,3,3,3,1,1,0,0,0]) = 78 := g396
  have c1false : greedyBound 3 (-4) (branch false (-4) (-2) [1,3,3,3,1,1,0,0,0]) = 159 := g623
  have c2true : greedyBound 3 (-4) (branch true (-4) (-1) [1,3,3,3,1,1,0,0,0]) = 78 := g309
  have c2false : greedyBound 3 (-4) (branch false (-4) (-1) [1,3,3,3,1,1,0,0,0]) = 178 := g629
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g681 : greedyBound 4 (-3) [0,0,0,2,2,0,0] = 382 := by
  have hp : predict [0,0,0,2,2,0,0] = [0,0,0,2,4,4,2,0,0] := by decide +kernel
  have hc : (options (-4) [0,0,0,2,4,4,2,0,0]).filter (isMode (-4) [0,0,0,2,4,4,2,0,0]) = [0,1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,0,0,2,4,4,2,0,0]).filter (isMode (-4) [0,0,0,2,4,4,2,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (0) [0,0,0,2,4,4,2,0,0]) = 104 := g644
  have c0false : greedyBound 3 (-4) (branch false (-4) (0) [0,0,0,2,4,4,2,0,0]) = 170 := g661
  have c1true : greedyBound 3 (-4) (branch true (-4) (1) [0,0,0,2,4,4,2,0,0]) = 104 := g672
  have c1false : greedyBound 3 (-4) (branch false (-4) (1) [0,0,0,2,4,4,2,0,0]) = 170 := g680
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g698 : greedyBound 4 (-3) [0,0,2,0,2,0,0] = 348 := by
  have hp : predict [0,0,2,0,2,0,0] = [0,0,2,2,4,2,2,0,0] := by decide +kernel
  have hc : (options (-4) [0,0,2,2,4,2,2,0,0]).filter (isMode (-4) [0,0,2,2,4,2,2,0,0]) = [0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,0,2,2,4,2,2,0,0]).filter (isMode (-4) [0,0,2,2,4,2,2,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (0) [0,0,2,2,4,2,2,0,0]) = 104 := g644
  have c0false : greedyBound 3 (-4) (branch false (-4) (0) [0,0,2,2,4,2,2,0,0]) = 136 := g697
  rw [c0true, c0false]
  decide +kernel

theorem g725 : greedyBound 4 (-3) [0,0,0,0,2,0,0] = 204 := by
  have hp : predict [0,0,0,0,2,0,0] = [0,0,0,0,2,2,2,0,0] := by decide +kernel
  have hc : (options (-4) [0,0,0,0,2,2,2,0,0]).filter (isMode (-4) [0,0,0,0,2,2,2,0,0]) = [0,1,2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,0,0,0,2,2,2,0,0]).filter (isMode (-4) [0,0,0,0,2,2,2,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (0) [0,0,0,0,2,2,2,0,0]) = 52 := g287
  have c0false : greedyBound 3 (-4) (branch false (-4) (0) [0,0,0,0,2,2,2,0,0]) = 98 := g707
  have c1true : greedyBound 3 (-4) (branch true (-4) (1) [0,0,0,0,2,2,2,0,0]) = 52 := g389
  have c1false : greedyBound 3 (-4) (branch false (-4) (1) [0,0,0,0,2,2,2,0,0]) = 88 := g714
  have c2true : greedyBound 3 (-4) (branch true (-4) (2) [0,0,0,0,2,2,2,0,0]) = 52 := g724
  have c2false : greedyBound 3 (-4) (branch false (-4) (2) [0,0,0,0,2,2,2,0,0]) = 98 := g372
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g748 : greedyBound 4 (-3) [0,0,2,2,0,0,0] = 382 := by
  have hp : predict [0,0,2,2,0,0,0] = [0,0,2,4,4,2,0,0,0] := by decide +kernel
  have hc : (options (-4) [0,0,2,4,4,2,0,0,0]).filter (isMode (-4) [0,0,2,4,4,2,0,0,0]) = [-1,0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,0,2,4,4,2,0,0,0]).filter (isMode (-4) [0,0,2,4,4,2,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (-1) [0,0,2,4,4,2,0,0,0]) = 104 := g732
  have c0false : greedyBound 3 (-4) (branch false (-4) (-1) [0,0,2,4,4,2,0,0,0]) = 170 := g739
  have c1true : greedyBound 3 (-4) (branch true (-4) (0) [0,0,2,4,4,2,0,0,0]) = 104 := g644
  have c1false : greedyBound 3 (-4) (branch false (-4) (0) [0,0,2,4,4,2,0,0,0]) = 170 := g747
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g780 : greedyBound 4 (-3) [0,0,0,3,0,0,0] = 306 := by
  have hp : predict [0,0,0,3,0,0,0] = [0,0,0,3,3,3,0,0,0] := by decide +kernel
  have hc : (options (-4) [0,0,0,3,3,3,0,0,0]).filter (isMode (-4) [0,0,0,3,3,3,0,0,0]) = [-1,0,1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,0,0,3,3,3,0,0,0]).filter (isMode (-4) [0,0,0,3,3,3,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (-1) [0,0,0,3,3,3,0,0,0]) = 78 := g309
  have c0false : greedyBound 3 (-4) (branch false (-4) (-1) [0,0,0,3,3,3,0,0,0]) = 147 := g762
  have c1true : greedyBound 3 (-4) (branch true (-4) (0) [0,0,0,3,3,3,0,0,0]) = 78 := g329
  have c1false : greedyBound 3 (-4) (branch false (-4) (0) [0,0,0,3,3,3,0,0,0]) = 132 := g769
  have c2true : greedyBound 3 (-4) (branch true (-4) (1) [0,0,0,3,3,3,0,0,0]) = 78 := g348
  have c2false : greedyBound 3 (-4) (branch false (-4) (1) [0,0,0,3,3,3,0,0,0]) = 147 := g779
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g807 : greedyBound 4 (-3) [0,1,1,0,3,3,1] = 702 := by
  have hp : predict [0,1,1,0,3,3,1] = [0,1,2,2,4,6,7,4,1] := by decide +kernel
  have hc : (options (-4) [0,1,2,2,4,6,7,4,1]).filter (isMode (-4) [0,1,2,2,4,6,7,4,1]) = [2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,1,2,2,4,6,7,4,1]).filter (isMode (-4) [0,1,2,2,4,6,7,4,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (2) [0,1,2,2,4,6,7,4,1]) = 182 := g798
  have c0false : greedyBound 3 (-4) (branch false (-4) (2) [0,1,2,2,4,6,7,4,1]) = 331 := g806
  rw [c0true, c0false]
  decide +kernel

theorem g835 : greedyBound 4 (-3) [0,0,0,0,3,0,0] = 306 := by
  have hp : predict [0,0,0,0,3,0,0] = [0,0,0,0,3,3,3,0,0] := by decide +kernel
  have hc : (options (-4) [0,0,0,0,3,3,3,0,0]).filter (isMode (-4) [0,0,0,0,3,3,3,0,0]) = [0,1,2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,0,0,0,3,3,3,0,0]).filter (isMode (-4) [0,0,0,0,3,3,3,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (0) [0,0,0,0,3,3,3,0,0]) = 78 := g329
  have c0false : greedyBound 3 (-4) (branch false (-4) (0) [0,0,0,0,3,3,3,0,0]) = 147 := g817
  have c1true : greedyBound 3 (-4) (branch true (-4) (1) [0,0,0,0,3,3,3,0,0]) = 78 := g348
  have c1false : greedyBound 3 (-4) (branch false (-4) (1) [0,0,0,0,3,3,3,0,0]) = 132 := g824
  have c2true : greedyBound 3 (-4) (branch true (-4) (2) [0,0,0,0,3,3,3,0,0]) = 78 := g834
  have c2false : greedyBound 3 (-4) (branch false (-4) (2) [0,0,0,0,3,3,3,0,0]) = 147 := g762
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g855 : greedyBound 4 (-3) [0,1,1,3,0,3,1] = 645 := by
  have hp : predict [0,1,1,3,0,3,1] = [0,1,2,5,4,6,4,4,1] := by decide +kernel
  have hc : (options (-4) [0,1,2,5,4,6,4,4,1]).filter (isMode (-4) [0,1,2,5,4,6,4,4,1]) = [1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,1,2,5,4,6,4,4,1]).filter (isMode (-4) [0,1,2,5,4,6,4,4,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (1) [0,1,2,5,4,6,4,4,1]) = 156 := g845
  have c0false : greedyBound 3 (-4) (branch false (-4) (1) [0,1,2,5,4,6,4,4,1]) = 327 := g854
  rw [c0true, c0false]
  decide +kernel

theorem g887 : greedyBound 4 (-3) [0,0,0,0,0,3,0] = 306 := by
  have hp : predict [0,0,0,0,0,3,0] = [0,0,0,0,0,3,3,3,0] := by decide +kernel
  have hc : (options (-4) [0,0,0,0,0,3,3,3,0]).filter (isMode (-4) [0,0,0,0,0,3,3,3,0]) = [1,2,3] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,0,0,0,0,3,3,3,0]).filter (isMode (-4) [0,0,0,0,0,3,3,3,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (1) [0,0,0,0,0,3,3,3,0]) = 78 := g348
  have c0false : greedyBound 3 (-4) (branch false (-4) (1) [0,0,0,0,0,3,3,3,0]) = 147 := g869
  have c1true : greedyBound 3 (-4) (branch true (-4) (2) [0,0,0,0,0,3,3,3,0]) = 78 := g834
  have c1false : greedyBound 3 (-4) (branch false (-4) (2) [0,0,0,0,0,3,3,3,0]) = 132 := g876
  have c2true : greedyBound 3 (-4) (branch true (-4) (3) [0,0,0,0,0,3,3,3,0]) = 78 := g886
  have c2false : greedyBound 3 (-4) (branch false (-4) (3) [0,0,0,0,0,3,3,3,0]) = 147 := g817
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g913 : greedyBound 4 (-3) [0,1,1,3,3,0,1] = 704 := by
  have hp : predict [0,1,1,3,3,0,1] = [0,1,2,5,7,6,4,1,1] := by decide +kernel
  have hc : (options (-4) [0,1,2,5,7,6,4,1,1]).filter (isMode (-4) [0,1,2,5,7,6,4,1,1]) = [0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,1,2,5,7,6,4,1,1]).filter (isMode (-4) [0,1,2,5,7,6,4,1,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (0) [0,1,2,5,7,6,4,1,1]) = 182 := g896
  have c0false : greedyBound 3 (-4) (branch false (-4) (0) [0,1,2,5,7,6,4,1,1]) = 333 := g912
  rw [c0true, c0false]
  decide +kernel

theorem g940 : greedyBound 4 (-3) [0,0,0,0,2,2,0] = 382 := by
  have hp : predict [0,0,0,0,2,2,0] = [0,0,0,0,2,4,4,2,0] := by decide +kernel
  have hc : (options (-4) [0,0,0,0,2,4,4,2,0]).filter (isMode (-4) [0,0,0,0,2,4,4,2,0]) = [1,2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,0,0,0,2,4,4,2,0]).filter (isMode (-4) [0,0,0,0,2,4,4,2,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (1) [0,0,0,0,2,4,4,2,0]) = 104 := g672
  have c0false : greedyBound 3 (-4) (branch false (-4) (1) [0,0,0,0,2,4,4,2,0]) = 170 := g921
  have c1true : greedyBound 3 (-4) (branch true (-4) (2) [0,0,0,0,2,4,4,2,0]) = 104 := g932
  have c1false : greedyBound 3 (-4) (branch false (-4) (2) [0,0,0,0,2,4,4,2,0]) = 170 := g939
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g957 : greedyBound 4 (-3) [0,0,0,2,0,2,0] = 348 := by
  have hp : predict [0,0,0,2,0,2,0] = [0,0,0,2,2,4,2,2,0] := by decide +kernel
  have hc : (options (-4) [0,0,0,2,2,4,2,2,0]).filter (isMode (-4) [0,0,0,2,2,4,2,2,0]) = [1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,0,0,2,2,4,2,2,0]).filter (isMode (-4) [0,0,0,2,2,4,2,2,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (1) [0,0,0,2,2,4,2,2,0]) = 104 := g672
  have c0false : greedyBound 3 (-4) (branch false (-4) (1) [0,0,0,2,2,4,2,2,0]) = 136 := g956
  rw [c0true, c0false]
  decide +kernel

theorem g984 : greedyBound 4 (-3) [0,0,0,0,0,2,0] = 204 := by
  have hp : predict [0,0,0,0,0,2,0] = [0,0,0,0,0,2,2,2,0] := by decide +kernel
  have hc : (options (-4) [0,0,0,0,0,2,2,2,0]).filter (isMode (-4) [0,0,0,0,0,2,2,2,0]) = [1,2,3] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,0,0,0,0,2,2,2,0]).filter (isMode (-4) [0,0,0,0,0,2,2,2,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (1) [0,0,0,0,0,2,2,2,0]) = 52 := g389
  have c0false : greedyBound 3 (-4) (branch false (-4) (1) [0,0,0,0,0,2,2,2,0]) = 98 := g966
  have c1true : greedyBound 3 (-4) (branch true (-4) (2) [0,0,0,0,0,2,2,2,0]) = 52 := g724
  have c1false : greedyBound 3 (-4) (branch false (-4) (2) [0,0,0,0,0,2,2,2,0]) = 88 := g973
  have c2true : greedyBound 3 (-4) (branch true (-4) (3) [0,0,0,0,0,2,2,2,0]) = 52 := g983
  have c2false : greedyBound 3 (-4) (branch false (-4) (3) [0,0,0,0,0,2,2,2,0]) = 98 := g707
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g1003 : greedyBound 4 (-3) [0,0,3,0,0,0,0] = 306 := by
  have hp : predict [0,0,3,0,0,0,0] = [0,0,3,3,3,0,0,0,0] := by decide +kernel
  have hc : (options (-4) [0,0,3,3,3,0,0,0,0]).filter (isMode (-4) [0,0,3,3,3,0,0,0,0]) = [-2,-1,0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,0,3,3,3,0,0,0,0]).filter (isMode (-4) [0,0,3,3,3,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (-2) [0,0,3,3,3,0,0,0,0]) = 78 := g396
  have c0false : greedyBound 3 (-4) (branch false (-4) (-2) [0,0,3,3,3,0,0,0,0]) = 147 := g779
  have c1true : greedyBound 3 (-4) (branch true (-4) (-1) [0,0,3,3,3,0,0,0,0]) = 78 := g309
  have c1false : greedyBound 3 (-4) (branch false (-4) (-1) [0,0,3,3,3,0,0,0,0]) = 132 := g992
  have c2true : greedyBound 3 (-4) (branch true (-4) (0) [0,0,3,3,3,0,0,0,0]) = 78 := g329
  have c2false : greedyBound 3 (-4) (branch false (-4) (0) [0,0,3,3,3,0,0,0,0]) = 147 := g1002
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g1016 : greedyBound 4 (-3) [0,1,0,3,3,1,1] = 704 := by
  have hp : predict [0,1,0,3,3,1,1] = [0,1,1,4,6,7,5,2,1] := by decide +kernel
  have hc : (options (-4) [0,1,1,4,6,7,5,2,1]).filter (isMode (-4) [0,1,1,4,6,7,5,2,1]) = [1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,1,1,4,6,7,5,2,1]).filter (isMode (-4) [0,1,1,4,6,7,5,2,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (1) [0,1,1,4,6,7,5,2,1]) = 182 := g1006
  have c0false : greedyBound 3 (-4) (branch false (-4) (1) [0,1,1,4,6,7,5,2,1]) = 333 := g1015
  rw [c0true, c0false]
  decide +kernel

theorem g1029 : greedyBound 4 (-3) [0,1,3,0,3,1,1] = 645 := by
  have hp : predict [0,1,3,0,3,1,1] = [0,1,4,4,6,4,5,2,1] := by decide +kernel
  have hc : (options (-4) [0,1,4,4,6,4,5,2,1]).filter (isMode (-4) [0,1,4,4,6,4,5,2,1]) = [0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,1,4,4,6,4,5,2,1]).filter (isMode (-4) [0,1,4,4,6,4,5,2,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (0) [0,1,4,4,6,4,5,2,1]) = 156 := g1022
  have c0false : greedyBound 3 (-4) (branch false (-4) (0) [0,1,4,4,6,4,5,2,1]) = 327 := g1028
  rw [c0true, c0false]
  decide +kernel

theorem g1042 : greedyBound 4 (-3) [0,1,3,3,0,1,1] = 702 := by
  have hp : predict [0,1,3,3,0,1,1] = [0,1,4,7,6,4,2,2,1] := by decide +kernel
  have hc : (options (-4) [0,1,4,7,6,4,2,2,1]).filter (isMode (-4) [0,1,4,7,6,4,2,2,1]) = [-1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,1,4,7,6,4,2,2,1]).filter (isMode (-4) [0,1,4,7,6,4,2,2,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (-1) [0,1,4,7,6,4,2,2,1]) = 182 := g1035
  have c0false : greedyBound 3 (-4) (branch false (-4) (-1) [0,1,4,7,6,4,2,2,1]) = 331 := g1041
  rw [c0true, c0false]
  decide +kernel

theorem g1055 : greedyBound 4 (-3) [0,0,1,0,2,1,0] = 337 := by
  have hp : predict [0,0,1,0,2,1,0] = [0,0,1,1,3,3,3,1,0] := by decide +kernel
  have hc : (options (-4) [0,0,1,1,3,3,3,1,0]).filter (isMode (-4) [0,0,1,1,3,3,3,1,0]) = [0,1,2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,0,1,1,3,3,3,1,0]).filter (isMode (-4) [0,0,1,1,3,3,3,1,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (0) [0,0,1,1,3,3,3,1,0]) = 78 := g329
  have c0false : greedyBound 3 (-4) (branch false (-4) (0) [0,0,1,1,3,3,3,1,0]) = 178 := g1047
  have c1true : greedyBound 3 (-4) (branch true (-4) (1) [0,0,1,1,3,3,3,1,0]) = 78 := g348
  have c1false : greedyBound 3 (-4) (branch false (-4) (1) [0,0,1,1,3,3,3,1,0]) = 159 := g1050
  have c2true : greedyBound 3 (-4) (branch true (-4) (2) [0,0,1,1,3,3,3,1,0]) = 78 := g834
  have c2false : greedyBound 3 (-4) (branch false (-4) (2) [0,0,1,1,3,3,3,1,0]) = 177 := g1054
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g1066 : greedyBound 4 (-3) [0,0,1,2,0,1,0] = 337 := by
  have hp : predict [0,0,1,2,0,1,0] = [0,0,1,3,3,3,1,1,0] := by decide +kernel
  have hc : (options (-4) [0,0,1,3,3,3,1,1,0]).filter (isMode (-4) [0,0,1,3,3,3,1,1,0]) = [-1,0,1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,0,1,3,3,3,1,1,0]).filter (isMode (-4) [0,0,1,3,3,3,1,1,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (-1) [0,0,1,3,3,3,1,1,0]) = 78 := g309
  have c0false : greedyBound 3 (-4) (branch false (-4) (-1) [0,0,1,3,3,3,1,1,0]) = 177 := g1059
  have c1true : greedyBound 3 (-4) (branch true (-4) (0) [0,0,1,3,3,3,1,1,0]) = 78 := g329
  have c1false : greedyBound 3 (-4) (branch false (-4) (0) [0,0,1,3,3,3,1,1,0]) = 159 := g1062
  have c2true : greedyBound 3 (-4) (branch true (-4) (1) [0,0,1,3,3,3,1,1,0]) = 78 := g348
  have c2false : greedyBound 3 (-4) (branch false (-4) (1) [0,0,1,3,3,3,1,1,0]) = 178 := g1065
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g1099 : greedyBound 4 (-3) [0,1,1,0,1,1,0] = 280 := by
  have hp : predict [0,1,1,0,1,1,0] = [0,1,2,2,2,2,2,1,0] := by decide +kernel
  have hc : (options (-4) [0,1,2,2,2,2,2,1,0]).filter (isMode (-4) [0,1,2,2,2,2,2,1,0]) = [-2,-1,0,1,2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,1,2,2,2,2,2,1,0]).filter (isMode (-4) [0,1,2,2,2,2,2,1,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (-2) [0,1,2,2,2,2,2,1,0]) = 52 := g105
  have c0false : greedyBound 3 (-4) (branch false (-4) (-2) [0,1,2,2,2,2,2,1,0]) = 174 := g1073
  have c1true : greedyBound 3 (-4) (branch true (-4) (-1) [0,1,2,2,2,2,2,1,0]) = 52 := g138
  have c1false : greedyBound 3 (-4) (branch false (-4) (-1) [0,1,2,2,2,2,2,1,0]) = 160 := g1076
  have c2true : greedyBound 3 (-4) (branch true (-4) (0) [0,1,2,2,2,2,2,1,0]) = 52 := g287
  have c2false : greedyBound 3 (-4) (branch false (-4) (0) [0,1,2,2,2,2,2,1,0]) = 154 := g1090
  have c3true : greedyBound 3 (-4) (branch true (-4) (1) [0,1,2,2,2,2,2,1,0]) = 52 := g389
  have c3false : greedyBound 3 (-4) (branch false (-4) (1) [0,1,2,2,2,2,2,1,0]) = 160 := g1093
  have c4true : greedyBound 3 (-4) (branch true (-4) (2) [0,1,2,2,2,2,2,1,0]) = 52 := g724
  have c4false : greedyBound 3 (-4) (branch false (-4) (2) [0,1,2,2,2,2,2,1,0]) = 174 := g1098
  rw [c0true, c0false, c1true, c1false, c2true, c2false, c3true, c3false, c4true, c4false]
  decide +kernel

theorem g1115 : greedyBound 4 (-3) [0,0,0,0,1,1,0] = 191 := by
  have hp : predict [0,0,0,0,1,1,0] = [0,0,0,0,1,2,2,1,0] := by decide +kernel
  have hc : (options (-4) [0,0,0,0,1,2,2,1,0]).filter (isMode (-4) [0,0,0,0,1,2,2,1,0]) = [1,2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,0,0,0,1,2,2,1,0]).filter (isMode (-4) [0,0,0,0,1,2,2,1,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (1) [0,0,0,0,1,2,2,1,0]) = 52 := g389
  have c0false : greedyBound 3 (-4) (branch false (-4) (1) [0,0,0,0,1,2,2,1,0]) = 85 := g1107
  have c1true : greedyBound 3 (-4) (branch true (-4) (2) [0,0,0,0,1,2,2,1,0]) = 52 := g724
  have c1false : greedyBound 3 (-4) (branch false (-4) (2) [0,0,0,0,1,2,2,1,0]) = 85 := g1114
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g1130 : greedyBound 4 (-3) [0,0,0,1,0,1,0] = 174 := by
  have hp : predict [0,0,0,1,0,1,0] = [0,0,0,1,1,2,1,1,0] := by decide +kernel
  have hc : (options (-4) [0,0,0,1,1,2,1,1,0]).filter (isMode (-4) [0,0,0,1,1,2,1,1,0]) = [1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,0,0,1,1,2,1,1,0]).filter (isMode (-4) [0,0,0,1,1,2,1,1,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (1) [0,0,0,1,1,2,1,1,0]) = 52 := g389
  have c0false : greedyBound 3 (-4) (branch false (-4) (1) [0,0,0,1,1,2,1,1,0]) = 68 := g1129
  rw [c0true, c0false]
  decide +kernel

theorem g1157 : greedyBound 4 (-3) [0,0,0,0,0,1,0] = 102 := by
  have hp : predict [0,0,0,0,0,1,0] = [0,0,0,0,0,1,1,1,0] := by decide +kernel
  have hc : (options (-4) [0,0,0,0,0,1,1,1,0]).filter (isMode (-4) [0,0,0,0,0,1,1,1,0]) = [1,2,3] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,0,0,0,0,1,1,1,0]).filter (isMode (-4) [0,0,0,0,0,1,1,1,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (1) [0,0,0,0,0,1,1,1,0]) = 26 := g476
  have c0false : greedyBound 3 (-4) (branch false (-4) (1) [0,0,0,0,0,1,1,1,0]) = 49 := g1139
  have c1true : greedyBound 3 (-4) (branch true (-4) (2) [0,0,0,0,0,1,1,1,0]) = 26 := g574
  have c1false : greedyBound 3 (-4) (branch false (-4) (2) [0,0,0,0,0,1,1,1,0]) = 44 := g1146
  have c2true : greedyBound 3 (-4) (branch true (-4) (3) [0,0,0,0,0,1,1,1,0]) = 26 := g1156
  have c2false : greedyBound 3 (-4) (branch false (-4) (3) [0,0,0,0,0,1,1,1,0]) = 49 := g557
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g1175 : greedyBound 4 (-3) [1,0,2,2,2,2,1] = 700 := by
  have hp : predict [1,0,2,2,2,2,1] = [1,1,3,4,6,6,5,3,1] := by decide +kernel
  have hc : (options (-4) [1,1,3,4,6,6,5,3,1]).filter (isMode (-4) [1,1,3,4,6,6,5,3,1]) = [0,1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [1,1,3,4,6,6,5,3,1]).filter (isMode (-4) [1,1,3,4,6,6,5,3,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (0) [1,1,3,4,6,6,5,3,1]) = 156 := g1022
  have c0false : greedyBound 3 (-4) (branch false (-4) (0) [1,1,3,4,6,6,5,3,1]) = 382 := g1166
  have c1true : greedyBound 3 (-4) (branch true (-4) (1) [1,1,3,4,6,6,5,3,1]) = 156 := g845
  have c1false : greedyBound 3 (-4) (branch false (-4) (1) [1,1,3,4,6,6,5,3,1]) = 374 := g1174
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g1180 : greedyBound 4 (-3) [1,2,0,2,2,2,1] = 647 := by
  have hp : predict [1,2,0,2,2,2,1] = [1,3,3,4,4,6,5,3,1] := by decide +kernel
  have hc : (options (-4) [1,3,3,4,4,6,5,3,1]).filter (isMode (-4) [1,3,3,4,4,6,5,3,1]) = [1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [1,3,3,4,4,6,5,3,1]).filter (isMode (-4) [1,3,3,4,4,6,5,3,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (1) [1,3,3,4,4,6,5,3,1]) = 156 := g845
  have c0false : greedyBound 3 (-4) (branch false (-4) (1) [1,3,3,4,4,6,5,3,1]) = 329 := g1179
  rw [c0true, c0false]
  decide +kernel

theorem g1220 : greedyBound 4 (-3) [1,2,2,0,2,2,1] = 638 := by
  have hp : predict [1,2,2,0,2,2,1] = [1,3,5,4,4,4,5,3,1] := by decide +kernel
  have hc : (options (-4) [1,3,5,4,4,4,5,3,1]).filter (isMode (-4) [1,3,5,4,4,4,5,3,1]) = [-2,2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [1,3,5,4,4,4,5,3,1]).filter (isMode (-4) [1,3,5,4,4,4,5,3,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (-2) [1,3,5,4,4,4,5,3,1]) = 130 := g1193
  have c0false : greedyBound 3 (-4) (branch false (-4) (-2) [1,3,5,4,4,4,5,3,1]) = 373 := g1201
  have c1true : greedyBound 3 (-4) (branch true (-4) (2) [1,3,5,4,4,4,5,3,1]) = 130 := g1215
  have c1false : greedyBound 3 (-4) (branch false (-4) (2) [1,3,5,4,4,4,5,3,1]) = 373 := g1219
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g1231 : greedyBound 4 (-3) [1,2,2,2,0,2,1] = 647 := by
  have hp : predict [1,2,2,2,0,2,1] = [1,3,5,6,4,4,3,3,1] := by decide +kernel
  have hc : (options (-4) [1,3,5,6,4,4,3,3,1]).filter (isMode (-4) [1,3,5,6,4,4,3,3,1]) = [-1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [1,3,5,6,4,4,3,3,1]).filter (isMode (-4) [1,3,5,6,4,4,3,3,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (-1) [1,3,5,6,4,4,3,3,1]) = 156 := g1226
  have c0false : greedyBound 3 (-4) (branch false (-4) (-1) [1,3,5,6,4,4,3,3,1]) = 329 := g1230
  rw [c0true, c0false]
  decide +kernel

theorem g1243 : greedyBound 4 (-3) [1,2,2,2,2,0,1] = 700 := by
  have hp : predict [1,2,2,2,2,0,1] = [1,3,5,6,6,4,3,1,1] := by decide +kernel
  have hc : (options (-4) [1,3,5,6,6,4,3,1,1]).filter (isMode (-4) [1,3,5,6,6,4,3,1,1]) = [-1,0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [1,3,5,6,6,4,3,1,1]).filter (isMode (-4) [1,3,5,6,6,4,3,1,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (-1) [1,3,5,6,6,4,3,1,1]) = 156 := g1226
  have c0false : greedyBound 3 (-4) (branch false (-4) (-1) [1,3,5,6,6,4,3,1,1]) = 374 := g1235
  have c1true : greedyBound 3 (-4) (branch true (-4) (0) [1,3,5,6,6,4,3,1,1]) = 156 := g1022
  have c1false : greedyBound 3 (-4) (branch false (-4) (0) [1,3,5,6,6,4,3,1,1]) = 382 := g1242
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g1256 : greedyBound 4 (-3) [0,0,0,1,0,2,1] = 337 := by
  have hp : predict [0,0,0,1,0,2,1] = [0,0,0,1,1,3,3,3,1] := by decide +kernel
  have hc : (options (-4) [0,0,0,1,1,3,3,3,1]).filter (isMode (-4) [0,0,0,1,1,3,3,3,1]) = [1,2,3] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,0,0,1,1,3,3,3,1]).filter (isMode (-4) [0,0,0,1,1,3,3,3,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (1) [0,0,0,1,1,3,3,3,1]) = 78 := g348
  have c0false : greedyBound 3 (-4) (branch false (-4) (1) [0,0,0,1,1,3,3,3,1]) = 178 := g1248
  have c1true : greedyBound 3 (-4) (branch true (-4) (2) [0,0,0,1,1,3,3,3,1]) = 78 := g834
  have c1false : greedyBound 3 (-4) (branch false (-4) (2) [0,0,0,1,1,3,3,3,1]) = 159 := g1251
  have c2true : greedyBound 3 (-4) (branch true (-4) (3) [0,0,0,1,1,3,3,3,1]) = 78 := g886
  have c2false : greedyBound 3 (-4) (branch false (-4) (3) [0,0,0,1,1,3,3,3,1]) = 177 := g1255
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g1267 : greedyBound 4 (-3) [0,0,0,1,2,0,1] = 337 := by
  have hp : predict [0,0,0,1,2,0,1] = [0,0,0,1,3,3,3,1,1] := by decide +kernel
  have hc : (options (-4) [0,0,0,1,3,3,3,1,1]).filter (isMode (-4) [0,0,0,1,3,3,3,1,1]) = [0,1,2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,0,0,1,3,3,3,1,1]).filter (isMode (-4) [0,0,0,1,3,3,3,1,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (0) [0,0,0,1,3,3,3,1,1]) = 78 := g329
  have c0false : greedyBound 3 (-4) (branch false (-4) (0) [0,0,0,1,3,3,3,1,1]) = 177 := g1260
  have c1true : greedyBound 3 (-4) (branch true (-4) (1) [0,0,0,1,3,3,3,1,1]) = 78 := g348
  have c1false : greedyBound 3 (-4) (branch false (-4) (1) [0,0,0,1,3,3,3,1,1]) = 159 := g1263
  have c2true : greedyBound 3 (-4) (branch true (-4) (2) [0,0,0,1,3,3,3,1,1]) = 78 := g834
  have c2false : greedyBound 3 (-4) (branch false (-4) (2) [0,0,0,1,3,3,3,1,1]) = 178 := g1266
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g1290 : greedyBound 4 (-3) [0,0,1,1,0,1,1] = 280 := by
  have hp : predict [0,0,1,1,0,1,1] = [0,0,1,2,2,2,2,2,1] := by decide +kernel
  have hc : (options (-4) [0,0,1,2,2,2,2,2,1]).filter (isMode (-4) [0,0,1,2,2,2,2,2,1]) = [-1,0,1,2,3] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,0,1,2,2,2,2,2,1]).filter (isMode (-4) [0,0,1,2,2,2,2,2,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (-1) [0,0,1,2,2,2,2,2,1]) = 52 := g138
  have c0false : greedyBound 3 (-4) (branch false (-4) (-1) [0,0,1,2,2,2,2,2,1]) = 174 := g1273
  have c1true : greedyBound 3 (-4) (branch true (-4) (0) [0,0,1,2,2,2,2,2,1]) = 52 := g287
  have c1false : greedyBound 3 (-4) (branch false (-4) (0) [0,0,1,2,2,2,2,2,1]) = 160 := g1276
  have c2true : greedyBound 3 (-4) (branch true (-4) (1) [0,0,1,2,2,2,2,2,1]) = 52 := g389
  have c2false : greedyBound 3 (-4) (branch false (-4) (1) [0,0,1,2,2,2,2,2,1]) = 154 := g1281
  have c3true : greedyBound 3 (-4) (branch true (-4) (2) [0,0,1,2,2,2,2,2,1]) = 52 := g724
  have c3false : greedyBound 3 (-4) (branch false (-4) (2) [0,0,1,2,2,2,2,2,1]) = 160 := g1284
  have c4true : greedyBound 3 (-4) (branch true (-4) (3) [0,0,1,2,2,2,2,2,1]) = 52 := g983
  have c4false : greedyBound 3 (-4) (branch false (-4) (3) [0,0,1,2,2,2,2,2,1]) = 174 := g1289
  rw [c0true, c0false, c1true, c1false, c2true, c2false, c3true, c3false, c4true, c4false]
  decide +kernel

theorem g1306 : greedyBound 4 (-3) [0,0,0,0,0,1,1] = 191 := by
  have hp : predict [0,0,0,0,0,1,1] = [0,0,0,0,0,1,2,2,1] := by decide +kernel
  have hc : (options (-4) [0,0,0,0,0,1,2,2,1]).filter (isMode (-4) [0,0,0,0,0,1,2,2,1]) = [2,3] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,0,0,0,0,1,2,2,1]).filter (isMode (-4) [0,0,0,0,0,1,2,2,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (2) [0,0,0,0,0,1,2,2,1]) = 52 := g724
  have c0false : greedyBound 3 (-4) (branch false (-4) (2) [0,0,0,0,0,1,2,2,1]) = 85 := g1298
  have c1true : greedyBound 3 (-4) (branch true (-4) (3) [0,0,0,0,0,1,2,2,1]) = 52 := g983
  have c1false : greedyBound 3 (-4) (branch false (-4) (3) [0,0,0,0,0,1,2,2,1]) = 85 := g1305
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g1321 : greedyBound 4 (-3) [0,0,0,0,1,0,1] = 174 := by
  have hp : predict [0,0,0,0,1,0,1] = [0,0,0,0,1,1,2,1,1] := by decide +kernel
  have hc : (options (-4) [0,0,0,0,1,1,2,1,1]).filter (isMode (-4) [0,0,0,0,1,1,2,1,1]) = [2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,0,0,0,1,1,2,1,1]).filter (isMode (-4) [0,0,0,0,1,1,2,1,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (2) [0,0,0,0,1,1,2,1,1]) = 52 := g724
  have c0false : greedyBound 3 (-4) (branch false (-4) (2) [0,0,0,0,1,1,2,1,1]) = 68 := g1320
  rw [c0true, c0false]
  decide +kernel

theorem g1348 : greedyBound 4 (-3) [0,0,0,0,0,0,1] = 102 := by
  have hp : predict [0,0,0,0,0,0,1] = [0,0,0,0,0,0,1,1,1] := by decide +kernel
  have hc : (options (-4) [0,0,0,0,0,0,1,1,1]).filter (isMode (-4) [0,0,0,0,0,0,1,1,1]) = [2,3,4] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,0,0,0,0,0,1,1,1]).filter (isMode (-4) [0,0,0,0,0,0,1,1,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (2) [0,0,0,0,0,0,1,1,1]) = 26 := g574
  have c0false : greedyBound 3 (-4) (branch false (-4) (2) [0,0,0,0,0,0,1,1,1]) = 49 := g1330
  have c1true : greedyBound 3 (-4) (branch true (-4) (3) [0,0,0,0,0,0,1,1,1]) = 26 := g1156
  have c1false : greedyBound 3 (-4) (branch false (-4) (3) [0,0,0,0,0,0,1,1,1]) = 44 := g1337
  have c2true : greedyBound 3 (-4) (branch true (-4) (4) [0,0,0,0,0,0,1,1,1]) = 26 := g1347
  have c2false : greedyBound 3 (-4) (branch false (-4) (4) [0,0,0,0,0,0,1,1,1]) = 49 := g1139
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g1365 : greedyBound 4 (-3) [0,2,0,2,0,0,0] = 348 := by
  have hp : predict [0,2,0,2,0,0,0] = [0,2,2,4,2,2,0,0,0] := by decide +kernel
  have hc : (options (-4) [0,2,2,4,2,2,0,0,0]).filter (isMode (-4) [0,2,2,4,2,2,0,0,0]) = [-1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,2,2,4,2,2,0,0,0]).filter (isMode (-4) [0,2,2,4,2,2,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (-1) [0,2,2,4,2,2,0,0,0]) = 104 := g732
  have c0false : greedyBound 3 (-4) (branch false (-4) (-1) [0,2,2,4,2,2,0,0,0]) = 136 := g1364
  rw [c0true, c0false]
  decide +kernel

theorem g1390 : greedyBound 4 (-3) [0,2,2,0,0,0,0] = 382 := by
  have hp : predict [0,2,2,0,0,0,0] = [0,2,4,4,2,0,0,0,0] := by decide +kernel
  have hc : (options (-4) [0,2,4,4,2,0,0,0,0]).filter (isMode (-4) [0,2,4,4,2,0,0,0,0]) = [-2,-1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,2,4,4,2,0,0,0,0]).filter (isMode (-4) [0,2,4,4,2,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (-2) [0,2,4,4,2,0,0,0,0]) = 104 := g1372
  have c0false : greedyBound 3 (-4) (branch false (-4) (-2) [0,2,4,4,2,0,0,0,0]) = 170 := g1379
  have c1true : greedyBound 3 (-4) (branch true (-4) (-1) [0,2,4,4,2,0,0,0,0]) = 104 := g732
  have c1false : greedyBound 3 (-4) (branch false (-4) (-1) [0,2,4,4,2,0,0,0,0]) = 170 := g1389
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g1398 : greedyBound 4 (-3) [1,1,0,3,3,1,0] = 702 := by
  have hp : predict [1,1,0,3,3,1,0] = [1,2,2,4,6,7,4,1,0] := by decide +kernel
  have hc : (options (-4) [1,2,2,4,6,7,4,1,0]).filter (isMode (-4) [1,2,2,4,6,7,4,1,0]) = [1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [1,2,2,4,6,7,4,1,0]).filter (isMode (-4) [1,2,2,4,6,7,4,1,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (1) [1,2,2,4,6,7,4,1,0]) = 182 := g1006
  have c0false : greedyBound 3 (-4) (branch false (-4) (1) [1,2,2,4,6,7,4,1,0]) = 331 := g1397
  rw [c0true, c0false]
  decide +kernel

theorem g1406 : greedyBound 4 (-3) [1,1,3,0,3,1,0] = 645 := by
  have hp : predict [1,1,3,0,3,1,0] = [1,2,5,4,6,4,4,1,0] := by decide +kernel
  have hc : (options (-4) [1,2,5,4,6,4,4,1,0]).filter (isMode (-4) [1,2,5,4,6,4,4,1,0]) = [0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [1,2,5,4,6,4,4,1,0]).filter (isMode (-4) [1,2,5,4,6,4,4,1,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (0) [1,2,5,4,6,4,4,1,0]) = 156 := g1022
  have c0false : greedyBound 3 (-4) (branch false (-4) (0) [1,2,5,4,6,4,4,1,0]) = 327 := g1405
  rw [c0true, c0false]
  decide +kernel

theorem g1413 : greedyBound 4 (-3) [1,1,3,3,0,1,0] = 704 := by
  have hp : predict [1,1,3,3,0,1,0] = [1,2,5,7,6,4,1,1,0] := by decide +kernel
  have hc : (options (-4) [1,2,5,7,6,4,1,1,0]).filter (isMode (-4) [1,2,5,7,6,4,1,1,0]) = [-1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [1,2,5,7,6,4,1,1,0]).filter (isMode (-4) [1,2,5,7,6,4,1,1,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (-1) [1,2,5,7,6,4,1,1,0]) = 182 := g1035
  have c0false : greedyBound 3 (-4) (branch false (-4) (-1) [1,2,5,7,6,4,1,1,0]) = 333 := g1412
  rw [c0true, c0false]
  decide +kernel

theorem g1432 : greedyBound 4 (-3) [0,3,0,0,0,0,0] = 306 := by
  have hp : predict [0,3,0,0,0,0,0] = [0,3,3,3,0,0,0,0,0] := by decide +kernel
  have hc : (options (-4) [0,3,3,3,0,0,0,0,0]).filter (isMode (-4) [0,3,3,3,0,0,0,0,0]) = [-3,-2,-1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [0,3,3,3,0,0,0,0,0]).filter (isMode (-4) [0,3,3,3,0,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (-3) [0,3,3,3,0,0,0,0,0]) = 78 := g616
  have c0false : greedyBound 3 (-4) (branch false (-4) (-3) [0,3,3,3,0,0,0,0,0]) = 147 := g1002
  have c1true : greedyBound 3 (-4) (branch true (-4) (-2) [0,3,3,3,0,0,0,0,0]) = 78 := g396
  have c1false : greedyBound 3 (-4) (branch false (-4) (-2) [0,3,3,3,0,0,0,0,0]) = 132 := g1421
  have c2true : greedyBound 3 (-4) (branch true (-4) (-1) [0,3,3,3,0,0,0,0,0]) = 78 := g309
  have c2false : greedyBound 3 (-4) (branch false (-4) (-1) [0,3,3,3,0,0,0,0,0]) = 147 := g1431
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g1439 : greedyBound 4 (-3) [1,0,3,3,1,1,0] = 704 := by
  have hp : predict [1,0,3,3,1,1,0] = [1,1,4,6,7,5,2,1,0] := by decide +kernel
  have hc : (options (-4) [1,1,4,6,7,5,2,1,0]).filter (isMode (-4) [1,1,4,6,7,5,2,1,0]) = [0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [1,1,4,6,7,5,2,1,0]).filter (isMode (-4) [1,1,4,6,7,5,2,1,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (0) [1,1,4,6,7,5,2,1,0]) = 182 := g896
  have c0false : greedyBound 3 (-4) (branch false (-4) (0) [1,1,4,6,7,5,2,1,0]) = 333 := g1438
  rw [c0true, c0false]
  decide +kernel

theorem g1445 : greedyBound 4 (-3) [1,3,0,3,1,1,0] = 645 := by
  have hp : predict [1,3,0,3,1,1,0] = [1,4,4,6,4,5,2,1,0] := by decide +kernel
  have hc : (options (-4) [1,4,4,6,4,5,2,1,0]).filter (isMode (-4) [1,4,4,6,4,5,2,1,0]) = [-1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [1,4,4,6,4,5,2,1,0]).filter (isMode (-4) [1,4,4,6,4,5,2,1,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (-1) [1,4,4,6,4,5,2,1,0]) = 156 := g1226
  have c0false : greedyBound 3 (-4) (branch false (-4) (-1) [1,4,4,6,4,5,2,1,0]) = 327 := g1444
  rw [c0true, c0false]
  decide +kernel

theorem g1455 : greedyBound 4 (-3) [1,3,3,0,1,1,0] = 702 := by
  have hp : predict [1,3,3,0,1,1,0] = [1,4,7,6,4,2,2,1,0] := by decide +kernel
  have hc : (options (-4) [1,4,7,6,4,2,2,1,0]).filter (isMode (-4) [1,4,7,6,4,2,2,1,0]) = [-2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-4) [1,4,7,6,4,2,2,1,0]).filter (isMode (-4) [1,4,7,6,4,2,2,1,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-3:ℤ)-1 = -4 by decide]
  have c0true : greedyBound 3 (-4) (branch true (-4) (-2) [1,4,7,6,4,2,2,1,0]) = 182 := g1451
  have c0false : greedyBound 3 (-4) (branch false (-4) (-2) [1,4,7,6,4,2,2,1,0]) = 331 := g1454
  rw [c0true, c0false]
  decide +kernel

end FelixHunt

namespace FelixHunt
set_option maxRecDepth 8000
set_option maxHeartbeats 0
theorem g251 : greedyBound 5 (-2) [1,0,0,0,0] = 374 := by
  have hp : predict [1,0,0,0,0] = [1,1,1,0,0,0,0] := by decide +kernel
  have hc : (options (-3) [1,1,1,0,0,0,0]).filter (isMode (-3) [1,1,1,0,0,0,0]) = [-3,-2,-1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-3) [1,1,1,0,0,0,0]).filter (isMode (-3) [1,1,1,0,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-2:ℤ)-1 = -3 by decide]
  have c0true : greedyBound 4 (-3) (branch true (-3) (-3) [1,1,1,0,0,0,0]) = 102 := g89
  have c0false : greedyBound 4 (-3) (branch false (-3) (-3) [1,1,1,0,0,0,0]) = 191 := g152
  have c1true : greedyBound 4 (-3) (branch true (-3) (-2) [1,1,1,0,0,0,0]) = 102 := g179
  have c1false : greedyBound 4 (-3) (branch false (-3) (-2) [1,1,1,0,0,0,0]) = 174 := g197
  have c2true : greedyBound 4 (-3) (branch true (-3) (-1) [1,1,1,0,0,0,0]) = 102 := g224
  have c2false : greedyBound 4 (-3) (branch false (-3) (-1) [1,1,1,0,0,0,0]) = 191 := g250
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g418 : greedyBound 5 (-2) [0,1,1,0,0] = 703 := by
  have hp : predict [0,1,1,0,0] = [0,1,2,2,1,0,0] := by decide +kernel
  have hc : (options (-3) [0,1,2,2,1,0,0]).filter (isMode (-3) [0,1,2,2,1,0,0]) = [-1,0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-3) [0,1,2,2,1,0,0]).filter (isMode (-3) [0,1,2,2,1,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-2:ℤ)-1 = -3 by decide]
  have c0true : greedyBound 4 (-3) (branch true (-3) (-1) [0,1,2,2,1,0,0]) = 204 := g300
  have c0false : greedyBound 4 (-3) (branch false (-3) (-1) [0,1,2,2,1,0,0]) = 337 := g359
  have c1true : greedyBound 4 (-3) (branch true (-3) (0) [0,1,2,2,1,0,0]) = 204 := g390
  have c1false : greedyBound 4 (-3) (branch false (-3) (0) [0,1,2,2,1,0,0]) = 337 := g417
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g478 : greedyBound 5 (-2) [0,1,0,0,0] = 374 := by
  have hp : predict [0,1,0,0,0] = [0,1,1,1,0,0,0] := by decide +kernel
  have hc : (options (-3) [0,1,1,1,0,0,0]).filter (isMode (-3) [0,1,1,1,0,0,0]) = [-2,-1,0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-3) [0,1,1,1,0,0,0]).filter (isMode (-3) [0,1,1,1,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-2:ℤ)-1 = -3 by decide]
  have c0true : greedyBound 4 (-3) (branch true (-3) (-2) [0,1,1,1,0,0,0]) = 102 := g179
  have c0false : greedyBound 4 (-3) (branch false (-3) (-2) [0,1,1,1,0,0,0]) = 191 := g433
  have c1true : greedyBound 4 (-3) (branch true (-3) (-1) [0,1,1,1,0,0,0]) = 102 := g224
  have c1false : greedyBound 4 (-3) (branch false (-3) (-1) [0,1,1,1,0,0,0]) = 174 := g450
  have c2true : greedyBound 4 (-3) (branch true (-3) (0) [0,1,1,1,0,0,0]) = 102 := g477
  have c2false : greedyBound 4 (-3) (branch false (-3) (0) [0,1,1,1,0,0,0]) = 191 := g152
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g518 : greedyBound 5 (-2) [1,0,1,0,0] = 646 := by
  have hp : predict [1,0,1,0,0] = [1,1,2,1,1,0,0] := by decide +kernel
  have hc : (options (-3) [1,1,2,1,1,0,0]).filter (isMode (-3) [1,1,2,1,1,0,0]) = [-1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-3) [1,1,2,1,1,0,0]).filter (isMode (-3) [1,1,2,1,1,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-2:ℤ)-1 = -3 by decide]
  have c0true : greedyBound 4 (-3) (branch true (-3) (-1) [1,1,2,1,1,0,0]) = 204 := g300
  have c0false : greedyBound 4 (-3) (branch false (-3) (-1) [1,1,2,1,1,0,0]) = 280 := g517
  rw [c0true, c0false]
  decide +kernel

theorem g576 : greedyBound 5 (-2) [0,0,1,0,0] = 374 := by
  have hp : predict [0,0,1,0,0] = [0,0,1,1,1,0,0] := by decide +kernel
  have hc : (options (-3) [0,0,1,1,1,0,0]).filter (isMode (-3) [0,0,1,1,1,0,0]) = [-1,0,1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-3) [0,0,1,1,1,0,0]).filter (isMode (-3) [0,0,1,1,1,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-2:ℤ)-1 = -3 by decide]
  have c0true : greedyBound 4 (-3) (branch true (-3) (-1) [0,0,1,1,1,0,0]) = 102 := g224
  have c0false : greedyBound 4 (-3) (branch false (-3) (-1) [0,0,1,1,1,0,0]) = 191 := g533
  have c1true : greedyBound 4 (-3) (branch true (-3) (0) [0,0,1,1,1,0,0]) = 102 := g477
  have c1false : greedyBound 4 (-3) (branch false (-3) (0) [0,0,1,1,1,0,0]) = 174 := g548
  have c2true : greedyBound 4 (-3) (branch true (-3) (1) [0,0,1,1,1,0,0]) = 102 := g575
  have c2false : greedyBound 4 (-3) (branch false (-3) (1) [0,0,1,1,1,0,0]) = 191 := g433
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g631 : greedyBound 5 (-2) [1,1,0,0,0] = 703 := by
  have hp : predict [1,1,0,0,0] = [1,2,2,1,0,0,0] := by decide +kernel
  have hc : (options (-3) [1,2,2,1,0,0,0]).filter (isMode (-3) [1,2,2,1,0,0,0]) = [-2,-1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-3) [1,2,2,1,0,0,0]).filter (isMode (-3) [1,2,2,1,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-2:ℤ)-1 = -3 by decide]
  have c0true : greedyBound 4 (-3) (branch true (-3) (-2) [1,2,2,1,0,0,0]) = 204 := g597
  have c0false : greedyBound 4 (-3) (branch false (-3) (-2) [1,2,2,1,0,0,0]) = 337 := g610
  have c1true : greedyBound 4 (-3) (branch true (-3) (-1) [1,2,2,1,0,0,0]) = 204 := g300
  have c1false : greedyBound 4 (-3) (branch false (-3) (-1) [1,2,2,1,0,0,0]) = 337 := g630
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g749 : greedyBound 5 (-2) [0,0,2,0,0] = 748 := by
  have hp : predict [0,0,2,0,0] = [0,0,2,2,2,0,0] := by decide +kernel
  have hc : (options (-3) [0,0,2,2,2,0,0]).filter (isMode (-3) [0,0,2,2,2,0,0]) = [-1,0,1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-3) [0,0,2,2,2,0,0]).filter (isMode (-3) [0,0,2,2,2,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-2:ℤ)-1 = -3 by decide]
  have c0true : greedyBound 4 (-3) (branch true (-3) (-1) [0,0,2,2,2,0,0]) = 204 := g300
  have c0false : greedyBound 4 (-3) (branch false (-3) (-1) [0,0,2,2,2,0,0]) = 382 := g681
  have c1true : greedyBound 4 (-3) (branch true (-3) (0) [0,0,2,2,2,0,0]) = 204 := g390
  have c1false : greedyBound 4 (-3) (branch false (-3) (0) [0,0,2,2,2,0,0]) = 348 := g698
  have c2true : greedyBound 4 (-3) (branch true (-3) (1) [0,0,2,2,2,0,0]) = 204 := g725
  have c2false : greedyBound 4 (-3) (branch false (-3) (1) [0,0,2,2,2,0,0]) = 382 := g748
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g914 : greedyBound 5 (-2) [0,1,0,2,1] = 1253 := by
  have hp : predict [0,1,0,2,1] = [0,1,1,3,3,3,1] := by decide +kernel
  have hc : (options (-3) [0,1,1,3,3,3,1]).filter (isMode (-3) [0,1,1,3,3,3,1]) = [0,1,2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-3) [0,1,1,3,3,3,1]).filter (isMode (-3) [0,1,1,3,3,3,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-2:ℤ)-1 = -3 by decide]
  have c0true : greedyBound 4 (-3) (branch true (-3) (0) [0,1,1,3,3,3,1]) = 306 := g780
  have c0false : greedyBound 4 (-3) (branch false (-3) (0) [0,1,1,3,3,3,1]) = 702 := g807
  have c1true : greedyBound 4 (-3) (branch true (-3) (1) [0,1,1,3,3,3,1]) = 306 := g835
  have c1false : greedyBound 4 (-3) (branch false (-3) (1) [0,1,1,3,3,3,1]) = 645 := g855
  have c2true : greedyBound 4 (-3) (branch true (-3) (2) [0,1,1,3,3,3,1]) = 306 := g887
  have c2false : greedyBound 4 (-3) (branch false (-3) (2) [0,1,1,3,3,3,1]) = 704 := g913
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g985 : greedyBound 5 (-2) [0,0,0,2,0] = 748 := by
  have hp : predict [0,0,0,2,0] = [0,0,0,2,2,2,0] := by decide +kernel
  have hc : (options (-3) [0,0,0,2,2,2,0]).filter (isMode (-3) [0,0,0,2,2,2,0]) = [0,1,2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-3) [0,0,0,2,2,2,0]).filter (isMode (-3) [0,0,0,2,2,2,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-2:ℤ)-1 = -3 by decide]
  have c0true : greedyBound 4 (-3) (branch true (-3) (0) [0,0,0,2,2,2,0]) = 204 := g390
  have c0false : greedyBound 4 (-3) (branch false (-3) (0) [0,0,0,2,2,2,0]) = 382 := g940
  have c1true : greedyBound 4 (-3) (branch true (-3) (1) [0,0,0,2,2,2,0]) = 204 := g725
  have c1false : greedyBound 4 (-3) (branch false (-3) (1) [0,0,0,2,2,2,0]) = 348 := g957
  have c2true : greedyBound 4 (-3) (branch true (-3) (2) [0,0,0,2,2,2,0]) = 204 := g984
  have c2false : greedyBound 4 (-3) (branch false (-3) (2) [0,0,0,2,2,2,0]) = 382 := g681
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g1043 : greedyBound 5 (-2) [0,1,2,0,1] = 1253 := by
  have hp : predict [0,1,2,0,1] = [0,1,3,3,3,1,1] := by decide +kernel
  have hc : (options (-3) [0,1,3,3,3,1,1]).filter (isMode (-3) [0,1,3,3,3,1,1]) = [-1,0,1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-3) [0,1,3,3,3,1,1]).filter (isMode (-3) [0,1,3,3,3,1,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-2:ℤ)-1 = -3 by decide]
  have c0true : greedyBound 4 (-3) (branch true (-3) (-1) [0,1,3,3,3,1,1]) = 306 := g1003
  have c0false : greedyBound 4 (-3) (branch false (-3) (-1) [0,1,3,3,3,1,1]) = 704 := g1016
  have c1true : greedyBound 4 (-3) (branch true (-3) (0) [0,1,3,3,3,1,1]) = 306 := g780
  have c1false : greedyBound 4 (-3) (branch false (-3) (0) [0,1,3,3,3,1,1]) = 645 := g1029
  have c2true : greedyBound 4 (-3) (branch true (-3) (1) [0,1,3,3,3,1,1]) = 306 := g835
  have c2false : greedyBound 4 (-3) (branch false (-3) (1) [0,1,3,3,3,1,1]) = 702 := g1042
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g1067 : greedyBound 5 (-2) [0,0,1,1,0] = 703 := by
  have hp : predict [0,0,1,1,0] = [0,0,1,2,2,1,0] := by decide +kernel
  have hc : (options (-3) [0,0,1,2,2,1,0]).filter (isMode (-3) [0,0,1,2,2,1,0]) = [0,1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-3) [0,0,1,2,2,1,0]).filter (isMode (-3) [0,0,1,2,2,1,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-2:ℤ)-1 = -3 by decide]
  have c0true : greedyBound 4 (-3) (branch true (-3) (0) [0,0,1,2,2,1,0]) = 204 := g390
  have c0false : greedyBound 4 (-3) (branch false (-3) (0) [0,0,1,2,2,1,0]) = 337 := g1055
  have c1true : greedyBound 4 (-3) (branch true (-3) (1) [0,0,1,2,2,1,0]) = 204 := g725
  have c1false : greedyBound 4 (-3) (branch false (-3) (1) [0,0,1,2,2,1,0]) = 337 := g1066
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g1100 : greedyBound 5 (-2) [0,1,0,1,0] = 646 := by
  have hp : predict [0,1,0,1,0] = [0,1,1,2,1,1,0] := by decide +kernel
  have hc : (options (-3) [0,1,1,2,1,1,0]).filter (isMode (-3) [0,1,1,2,1,1,0]) = [0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-3) [0,1,1,2,1,1,0]).filter (isMode (-3) [0,1,1,2,1,1,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-2:ℤ)-1 = -3 by decide]
  have c0true : greedyBound 4 (-3) (branch true (-3) (0) [0,1,1,2,1,1,0]) = 204 := g390
  have c0false : greedyBound 4 (-3) (branch false (-3) (0) [0,1,1,2,1,1,0]) = 280 := g1099
  rw [c0true, c0false]
  decide +kernel

theorem g1158 : greedyBound 5 (-2) [0,0,0,1,0] = 374 := by
  have hp : predict [0,0,0,1,0] = [0,0,0,1,1,1,0] := by decide +kernel
  have hc : (options (-3) [0,0,0,1,1,1,0]).filter (isMode (-3) [0,0,0,1,1,1,0]) = [0,1,2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-3) [0,0,0,1,1,1,0]).filter (isMode (-3) [0,0,0,1,1,1,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-2:ℤ)-1 = -3 by decide]
  have c0true : greedyBound 4 (-3) (branch true (-3) (0) [0,0,0,1,1,1,0]) = 102 := g477
  have c0false : greedyBound 4 (-3) (branch false (-3) (0) [0,0,0,1,1,1,0]) = 191 := g1115
  have c1true : greedyBound 4 (-3) (branch true (-3) (1) [0,0,0,1,1,1,0]) = 102 := g575
  have c1false : greedyBound 4 (-3) (branch false (-3) (1) [0,0,0,1,1,1,0]) = 174 := g1130
  have c2true : greedyBound 4 (-3) (branch true (-3) (2) [0,0,0,1,1,1,0]) = 102 := g1157
  have c2false : greedyBound 4 (-3) (branch false (-3) (2) [0,0,0,1,1,1,0]) = 191 := g533
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g1244 : greedyBound 5 (-2) [1,1,0,1,1] = 1066 := by
  have hp : predict [1,1,0,1,1] = [1,2,2,2,2,2,1] := by decide +kernel
  have hc : (options (-3) [1,2,2,2,2,2,1]).filter (isMode (-3) [1,2,2,2,2,2,1]) = [-2,-1,0,1,2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-3) [1,2,2,2,2,2,1]).filter (isMode (-3) [1,2,2,2,2,2,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-2:ℤ)-1 = -3 by decide]
  have c0true : greedyBound 4 (-3) (branch true (-3) (-2) [1,2,2,2,2,2,1]) = 204 := g597
  have c0false : greedyBound 4 (-3) (branch false (-3) (-2) [1,2,2,2,2,2,1]) = 700 := g1175
  have c1true : greedyBound 4 (-3) (branch true (-3) (-1) [1,2,2,2,2,2,1]) = 204 := g300
  have c1false : greedyBound 4 (-3) (branch false (-3) (-1) [1,2,2,2,2,2,1]) = 647 := g1180
  have c2true : greedyBound 4 (-3) (branch true (-3) (0) [1,2,2,2,2,2,1]) = 204 := g390
  have c2false : greedyBound 4 (-3) (branch false (-3) (0) [1,2,2,2,2,2,1]) = 638 := g1220
  have c3true : greedyBound 4 (-3) (branch true (-3) (1) [1,2,2,2,2,2,1]) = 204 := g725
  have c3false : greedyBound 4 (-3) (branch false (-3) (1) [1,2,2,2,2,2,1]) = 647 := g1231
  have c4true : greedyBound 4 (-3) (branch true (-3) (2) [1,2,2,2,2,2,1]) = 204 := g984
  have c4false : greedyBound 4 (-3) (branch false (-3) (2) [1,2,2,2,2,2,1]) = 700 := g1243
  rw [c0true, c0false, c1true, c1false, c2true, c2false, c3true, c3false, c4true, c4false]
  decide +kernel

theorem g1268 : greedyBound 5 (-2) [0,0,0,1,1] = 703 := by
  have hp : predict [0,0,0,1,1] = [0,0,0,1,2,2,1] := by decide +kernel
  have hc : (options (-3) [0,0,0,1,2,2,1]).filter (isMode (-3) [0,0,0,1,2,2,1]) = [1,2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-3) [0,0,0,1,2,2,1]).filter (isMode (-3) [0,0,0,1,2,2,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-2:ℤ)-1 = -3 by decide]
  have c0true : greedyBound 4 (-3) (branch true (-3) (1) [0,0,0,1,2,2,1]) = 204 := g725
  have c0false : greedyBound 4 (-3) (branch false (-3) (1) [0,0,0,1,2,2,1]) = 337 := g1256
  have c1true : greedyBound 4 (-3) (branch true (-3) (2) [0,0,0,1,2,2,1]) = 204 := g984
  have c1false : greedyBound 4 (-3) (branch false (-3) (2) [0,0,0,1,2,2,1]) = 337 := g1267
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g1291 : greedyBound 5 (-2) [0,0,1,0,1] = 646 := by
  have hp : predict [0,0,1,0,1] = [0,0,1,1,2,1,1] := by decide +kernel
  have hc : (options (-3) [0,0,1,1,2,1,1]).filter (isMode (-3) [0,0,1,1,2,1,1]) = [1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-3) [0,0,1,1,2,1,1]).filter (isMode (-3) [0,0,1,1,2,1,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-2:ℤ)-1 = -3 by decide]
  have c0true : greedyBound 4 (-3) (branch true (-3) (1) [0,0,1,1,2,1,1]) = 204 := g725
  have c0false : greedyBound 4 (-3) (branch false (-3) (1) [0,0,1,1,2,1,1]) = 280 := g1290
  rw [c0true, c0false]
  decide +kernel

theorem g1349 : greedyBound 5 (-2) [0,0,0,0,1] = 374 := by
  have hp : predict [0,0,0,0,1] = [0,0,0,0,1,1,1] := by decide +kernel
  have hc : (options (-3) [0,0,0,0,1,1,1]).filter (isMode (-3) [0,0,0,0,1,1,1]) = [1,2,3] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-3) [0,0,0,0,1,1,1]).filter (isMode (-3) [0,0,0,0,1,1,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-2:ℤ)-1 = -3 by decide]
  have c0true : greedyBound 4 (-3) (branch true (-3) (1) [0,0,0,0,1,1,1]) = 102 := g575
  have c0false : greedyBound 4 (-3) (branch false (-3) (1) [0,0,0,0,1,1,1]) = 191 := g1306
  have c1true : greedyBound 4 (-3) (branch true (-3) (2) [0,0,0,0,1,1,1]) = 102 := g1157
  have c1false : greedyBound 4 (-3) (branch false (-3) (2) [0,0,0,0,1,1,1]) = 174 := g1321
  have c2true : greedyBound 4 (-3) (branch true (-3) (3) [0,0,0,0,1,1,1]) = 102 := g1348
  have c2false : greedyBound 4 (-3) (branch false (-3) (3) [0,0,0,0,1,1,1]) = 191 := g1115
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g1391 : greedyBound 5 (-2) [0,2,0,0,0] = 748 := by
  have hp : predict [0,2,0,0,0] = [0,2,2,2,0,0,0] := by decide +kernel
  have hc : (options (-3) [0,2,2,2,0,0,0]).filter (isMode (-3) [0,2,2,2,0,0,0]) = [-2,-1,0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-3) [0,2,2,2,0,0,0]).filter (isMode (-3) [0,2,2,2,0,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-2:ℤ)-1 = -3 by decide]
  have c0true : greedyBound 4 (-3) (branch true (-3) (-2) [0,2,2,2,0,0,0]) = 204 := g597
  have c0false : greedyBound 4 (-3) (branch false (-3) (-2) [0,2,2,2,0,0,0]) = 382 := g748
  have c1true : greedyBound 4 (-3) (branch true (-3) (-1) [0,2,2,2,0,0,0]) = 204 := g300
  have c1false : greedyBound 4 (-3) (branch false (-3) (-1) [0,2,2,2,0,0,0]) = 348 := g1365
  have c2true : greedyBound 4 (-3) (branch true (-3) (0) [0,2,2,2,0,0,0]) = 204 := g390
  have c2false : greedyBound 4 (-3) (branch false (-3) (0) [0,2,2,2,0,0,0]) = 382 := g1390
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g1414 : greedyBound 5 (-2) [1,0,2,1,0] = 1253 := by
  have hp : predict [1,0,2,1,0] = [1,1,3,3,3,1,0] := by decide +kernel
  have hc : (options (-3) [1,1,3,3,3,1,0]).filter (isMode (-3) [1,1,3,3,3,1,0]) = [-1,0,1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-3) [1,1,3,3,3,1,0]).filter (isMode (-3) [1,1,3,3,3,1,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-2:ℤ)-1 = -3 by decide]
  have c0true : greedyBound 4 (-3) (branch true (-3) (-1) [1,1,3,3,3,1,0]) = 306 := g1003
  have c0false : greedyBound 4 (-3) (branch false (-3) (-1) [1,1,3,3,3,1,0]) = 702 := g1398
  have c1true : greedyBound 4 (-3) (branch true (-3) (0) [1,1,3,3,3,1,0]) = 306 := g780
  have c1false : greedyBound 4 (-3) (branch false (-3) (0) [1,1,3,3,3,1,0]) = 645 := g1406
  have c2true : greedyBound 4 (-3) (branch true (-3) (1) [1,1,3,3,3,1,0]) = 306 := g835
  have c2false : greedyBound 4 (-3) (branch false (-3) (1) [1,1,3,3,3,1,0]) = 704 := g1413
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g1456 : greedyBound 5 (-2) [1,2,0,1,0] = 1253 := by
  have hp : predict [1,2,0,1,0] = [1,3,3,3,1,1,0] := by decide +kernel
  have hc : (options (-3) [1,3,3,3,1,1,0]).filter (isMode (-3) [1,3,3,3,1,1,0]) = [-2,-1,0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-3) [1,3,3,3,1,1,0]).filter (isMode (-3) [1,3,3,3,1,1,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-2:ℤ)-1 = -3 by decide]
  have c0true : greedyBound 4 (-3) (branch true (-3) (-2) [1,3,3,3,1,1,0]) = 306 := g1432
  have c0false : greedyBound 4 (-3) (branch false (-3) (-2) [1,3,3,3,1,1,0]) = 704 := g1439
  have c1true : greedyBound 4 (-3) (branch true (-3) (-1) [1,3,3,3,1,1,0]) = 306 := g1003
  have c1false : greedyBound 4 (-3) (branch false (-3) (-1) [1,3,3,3,1,1,0]) = 645 := g1445
  have c2true : greedyBound 4 (-3) (branch true (-3) (0) [1,3,3,3,1,1,0]) = 306 := g780
  have c2false : greedyBound 4 (-3) (branch false (-3) (0) [1,3,3,3,1,1,0]) = 702 := g1455
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

end FelixHunt

namespace FelixHunt
set_option maxRecDepth 8000
set_option maxHeartbeats 0
theorem g632 : greedyBound 6 (-1) [1,0,0] = 1320 := by
  have hp : predict [1,0,0] = [1,1,1,0,0] := by decide +kernel
  have hc : (options (-2) [1,1,1,0,0]).filter (isMode (-2) [1,1,1,0,0]) = [-2,-1,0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-2) [1,1,1,0,0]).filter (isMode (-2) [1,1,1,0,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-1:ℤ)-1 = -2 by decide]
  have c0true : greedyBound 5 (-2) (branch true (-2) (-2) [1,1,1,0,0]) = 374 := g251
  have c0false : greedyBound 5 (-2) (branch false (-2) (-2) [1,1,1,0,0]) = 703 := g418
  have c1true : greedyBound 5 (-2) (branch true (-2) (-1) [1,1,1,0,0]) = 374 := g478
  have c1false : greedyBound 5 (-2) (branch false (-2) (-1) [1,1,1,0,0]) = 646 := g518
  have c2true : greedyBound 5 (-2) (branch true (-2) (0) [1,1,1,0,0]) = 374 := g576
  have c2false : greedyBound 5 (-2) (branch false (-2) (0) [1,1,1,0,0]) = 703 := g631
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g1044 : greedyBound 6 (-1) [0,1,1] = 2487 := by
  have hp : predict [0,1,1] = [0,1,2,2,1] := by decide +kernel
  have hc : (options (-2) [0,1,2,2,1]).filter (isMode (-2) [0,1,2,2,1]) = [0,1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-2) [0,1,2,2,1]).filter (isMode (-2) [0,1,2,2,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-1:ℤ)-1 = -2 by decide]
  have c0true : greedyBound 5 (-2) (branch true (-2) (0) [0,1,2,2,1]) = 748 := g749
  have c0false : greedyBound 5 (-2) (branch false (-2) (0) [0,1,2,2,1]) = 1253 := g914
  have c1true : greedyBound 5 (-2) (branch true (-2) (1) [0,1,2,2,1]) = 748 := g985
  have c1false : greedyBound 5 (-2) (branch false (-2) (1) [0,1,2,2,1]) = 1253 := g1043
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

theorem g1159 : greedyBound 6 (-1) [0,1,0] = 1320 := by
  have hp : predict [0,1,0] = [0,1,1,1,0] := by decide +kernel
  have hc : (options (-2) [0,1,1,1,0]).filter (isMode (-2) [0,1,1,1,0]) = [-1,0,1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-2) [0,1,1,1,0]).filter (isMode (-2) [0,1,1,1,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-1:ℤ)-1 = -2 by decide]
  have c0true : greedyBound 5 (-2) (branch true (-2) (-1) [0,1,1,1,0]) = 374 := g478
  have c0false : greedyBound 5 (-2) (branch false (-2) (-1) [0,1,1,1,0]) = 703 := g1067
  have c1true : greedyBound 5 (-2) (branch true (-2) (0) [0,1,1,1,0]) = 374 := g576
  have c1false : greedyBound 5 (-2) (branch false (-2) (0) [0,1,1,1,0]) = 646 := g1100
  have c2true : greedyBound 5 (-2) (branch true (-2) (1) [0,1,1,1,0]) = 374 := g1158
  have c2false : greedyBound 5 (-2) (branch false (-2) (1) [0,1,1,1,0]) = 703 := g418
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g1245 : greedyBound 6 (-1) [1,0,1] = 2300 := by
  have hp : predict [1,0,1] = [1,1,2,1,1] := by decide +kernel
  have hc : (options (-2) [1,1,2,1,1]).filter (isMode (-2) [1,1,2,1,1]) = [0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-2) [1,1,2,1,1]).filter (isMode (-2) [1,1,2,1,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-1:ℤ)-1 = -2 by decide]
  have c0true : greedyBound 5 (-2) (branch true (-2) (0) [1,1,2,1,1]) = 748 := g749
  have c0false : greedyBound 5 (-2) (branch false (-2) (0) [1,1,2,1,1]) = 1066 := g1244
  rw [c0true, c0false]
  decide +kernel

theorem g1350 : greedyBound 6 (-1) [0,0,1] = 1320 := by
  have hp : predict [0,0,1] = [0,0,1,1,1] := by decide +kernel
  have hc : (options (-2) [0,0,1,1,1]).filter (isMode (-2) [0,0,1,1,1]) = [0,1,2] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-2) [0,0,1,1,1]).filter (isMode (-2) [0,0,1,1,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-1:ℤ)-1 = -2 by decide]
  have c0true : greedyBound 5 (-2) (branch true (-2) (0) [0,0,1,1,1]) = 374 := g576
  have c0false : greedyBound 5 (-2) (branch false (-2) (0) [0,0,1,1,1]) = 703 := g1268
  have c1true : greedyBound 5 (-2) (branch true (-2) (1) [0,0,1,1,1]) = 374 := g1158
  have c1false : greedyBound 5 (-2) (branch false (-2) (1) [0,0,1,1,1]) = 646 := g1291
  have c2true : greedyBound 5 (-2) (branch true (-2) (2) [0,0,1,1,1]) = 374 := g1349
  have c2false : greedyBound 5 (-2) (branch false (-2) (2) [0,0,1,1,1]) = 703 := g1067
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

theorem g1457 : greedyBound 6 (-1) [1,1,0] = 2487 := by
  have hp : predict [1,1,0] = [1,2,2,1,0] := by decide +kernel
  have hc : (options (-2) [1,2,2,1,0]).filter (isMode (-2) [1,2,2,1,0]) = [-1,0] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-2) [1,2,2,1,0]).filter (isMode (-2) [1,2,2,1,0])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (-1:ℤ)-1 = -2 by decide]
  have c0true : greedyBound 5 (-2) (branch true (-2) (-1) [1,2,2,1,0]) = 748 := g1391
  have c0false : greedyBound 5 (-2) (branch false (-2) (-1) [1,2,2,1,0]) = 1253 := g1414
  have c1true : greedyBound 5 (-2) (branch true (-2) (0) [1,2,2,1,0]) = 748 := g749
  have c1false : greedyBound 5 (-2) (branch false (-2) (0) [1,2,2,1,0]) = 1253 := g1456
  rw [c0true, c0false, c1true, c1false]
  decide +kernel

end FelixHunt

namespace FelixHunt
set_option maxRecDepth 8000
set_option maxHeartbeats 0
theorem g1458 : greedyBound 7 (0) [1] = 4536 := by
  have hp : predict [1] = [1,1,1] := by decide +kernel
  have hc : (options (-1) [1,1,1]).filter (isMode (-1) [1,1,1]) = [-1,0,1] := by decide +kernel
  rw [greedyBound,if_neg (by decide),hp]
  change maxScore (((options (-1) [1,1,1]).filter (isMode (-1) [1,1,1])).map _) = _
  rw [hc]
  simp only [List.map_cons,List.map_nil,show (0:ℤ)-1 = -1 by decide]
  have c0true : greedyBound 6 (-1) (branch true (-1) (-1) [1,1,1]) = 1320 := g632
  have c0false : greedyBound 6 (-1) (branch false (-1) (-1) [1,1,1]) = 2487 := g1044
  have c1true : greedyBound 6 (-1) (branch true (-1) (0) [1,1,1]) = 1320 := g1159
  have c1false : greedyBound 6 (-1) (branch false (-1) (0) [1,1,1]) = 2300 := g1245
  have c2true : greedyBound 6 (-1) (branch true (-1) (1) [1,1,1]) = 1320 := g1350
  have c2false : greedyBound 6 (-1) (branch false (-1) (1) [1,1,1]) = 2487 := g1457
  rw [c0true, c0false, c1true, c1false, c2true, c2false]
  decide +kernel

end FelixHunt

theorem FelixHunt.greedy_strictly_suboptimal (s : FelixHunt.Policy 7)
    (hg : FelixHunt.Greedy s 0 [1]) : FelixHunt.total s 0 < FelixHunt.total FelixHunt.witness7 0 := by
  have h := FelixHunt.greedy_bound s 0 [1] hg
  rw [FelixHunt.g1458] at h
  simp only [FelixHunt.dot,one_mul,add_zero] at h
  rw [FelixHunt.witness7_score]
  omega
