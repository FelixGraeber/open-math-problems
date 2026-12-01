import OMAStatements.S_mse_104012

/-!
# Optimal cube-net packing with holes and protrusions

A 24-piece packing achieves symmetric-difference distance four from the
12 × 12 square. A packing with smaller distance would have zero errors, or
one hole and one exterior cell. Normalize the latter cell by a symmetry,
and inspect the remaining boundary using a finite exact-cover certificate.
The certificate, the candidate masks, and the witness are checked in Lean.

Original question by Roberto Schneier: https://math.stackexchange.com/q/104012.
Demaine et al., *Packing Cube Nets into Rectangles with O(1) Holes*,
study the version in which all pieces stay inside the rectangle.
This proof concerns the original edit distance permitting protrusions.
-/

namespace FelixCubeNet
open OMA.S_mse_104012

def witness : Finset Placement := {
  ⟨0, 3, (10,11)⟩,
  ⟨0, 1, (1,0)⟩,
  ⟨4, 4, (11,0)⟩,
  ⟨4, 6, (0,11)⟩,
  ⟨1, 4, (11,2)⟩,
  ⟨1, 4, (1,5)⟩,
  ⟨1, 4, (11,5)⟩,
  ⟨1, 4, (1,2)⟩,
  ⟨4, 6, (8,3)⟩,
  ⟨4, 4, (3,8)⟩,
  ⟨4, 4, (8,0)⟩,
  ⟨4, 6, (3,11)⟩,
  ⟨2, 3, (4,11)⟩,
  ⟨2, 1, (7,0)⟩,
  ⟨0, 3, (7,11)⟩,
  ⟨0, 1, (4,0)⟩,
  ⟨8, 5, (10,10)⟩,
  ⟨8, 5, (3,4)⟩,
  ⟨8, 1, (8,6)⟩,
  ⟨8, 1, (5,2)⟩,
  ⟨0, 2, (9,6)⟩,
  ⟨0, 0, (2,5)⟩,
  ⟨0, 0, (5,3)⟩,
  ⟨0, 2, (6,8)⟩}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem witness_valid : Valid witness := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem witness_distance : distance witness = 4 := by
  decide +kernel

theorem attainable : 4 ∈ {d : ℕ | ∃ P : Finset Placement, Valid P ∧ distance P = d} :=
  ⟨witness, witness_valid, witness_distance⟩

end FelixCubeNet

namespace FelixCubeNet
open OMA.S_mse_104012

theorem cells_card (p : Placement) : (cells p).card = 6 := by
  have oriented : ∀ (i : Fin 11) (r : Fin 8), ((prototype i).image (orient r)).card = 6 := by
    decide +kernel
  unfold cells
  rw [show ((prototype p.shape).image fun z => orient p.orientation z + p.shift) =
      (((prototype p.shape).image (orient p.orientation)).image fun z => z + p.shift) by
        rw [Finset.image_image]
        rfl]
  rw [Finset.card_image_of_injective _ (fun a b h => add_right_cancel h)]
  exact oriented _ _

theorem covered_card (P : Finset Placement) (hP : Valid P) :
    (P.biUnion cells).card = 6 * P.card := by
  rw [Finset.card_biUnion (fun _ hp _ hq hpq => hP _ hp _ hq hpq)]
  simp [cells_card, Nat.mul_comm]

theorem small_distance_cases (P : Finset Placement) (hP : Valid P) (h : distance P < 4) :
    (P.biUnion cells = board) ∨
      ∃ a b : Cell, board \ P.biUnion cells = {a} ∧ P.biUnion cells \ board = {b} := by
  let U := P.biUnion cells
  have hcards := covered_card P hP
  have hb : board.card = 144 := by decide +kernel
  have eq := Finset.card_sdiff_add_card board U
  have eq' := Finset.card_sdiff_add_card U board
  rw [Finset.union_comm U board] at eq'
  change (board \ U).card + (U \ board).card < 4 at h
  change U.card = 6 * P.card at hcards
  have split : ((board \ U).card = 0 ∧ (U \ board).card = 0) ∨
      ((board \ U).card = 1 ∧ (U \ board).card = 1) := by omega
  rcases split with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · left
    exact Finset.Subset.antisymm
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h2))
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h1))
  · right
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp h1
    obtain ⟨b,hb'⟩ := Finset.card_eq_one.mp h2
    exact ⟨a,b,ha,hb'⟩


def adjacent (a b : Cell) : Prop :=
  b - a ∈ ({(1,0),(-1,0),(0,1),(0,-1)} : Finset Cell)

theorem has_neighbor (p : Placement) {x : Cell} (hx : x ∈ cells p) :
    ∃ y ∈ cells p, adjacent x y := by
  have localN : ∀ (i : Fin 11) (r : Fin 8), ∀ a ∈ prototype i,
      ∃ b ∈ prototype i, orient r b - orient r a ∈
        ({(1,0),(-1,0),(0,1),(0,-1)} : Finset Cell) := by decide +kernel
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,hb,hn⟩ := localN p.shape p.orientation a ha
  refine ⟨_, Finset.mem_image.mpr ⟨b,hb,rfl⟩, ?_⟩
  simpa [adjacent] using hn

theorem isolated_extra_neighbor (P : Finset Placement) {b : Cell}
    (hb : P.biUnion cells \ board = {b}) :
    b ∉ board ∧ ∃ a ∈ board, adjacent b a := by
  have hin : b ∈ P.biUnion cells \ board := by simp [hb]
  obtain ⟨hU, hB⟩ := Finset.mem_sdiff.mp hin
  obtain ⟨p,hp,hpb⟩ := Finset.mem_biUnion.mp hU
  obtain ⟨a,ha,hadj⟩ := has_neighbor p hpb
  refine ⟨hB,a,?_,hadj⟩
  by_contra h'
  have hab : a = b := by
    have hmem := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨p,hp,ha⟩, h'⟩
    simpa [hb] using hmem
  subst a
  have hno : ¬ adjacent b b := by
    unfold adjacent
    rw [sub_self]
    decide
  exact hno hadj

end FelixCubeNet

namespace FelixCubeNet
open OMA.S_mse_104012

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
/-- A placement covering z is uniquely translated once a shape, orientation,
and preimage of z in the prototype are specified. -/
def placementsCovering (z : Cell) : Finset Placement :=
  (Finset.univ : Finset (Fin 11 × Fin 8)).biUnion fun k =>
    (prototype k.1).image fun a => ⟨k.1, k.2, z - orient k.2 a⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem mem_placementsCovering_iff {z : Cell} {p : Placement} :
    p ∈ placementsCovering z ↔ z ∈ cells p := by
  constructor
  · intro h
    unfold placementsCovering at h
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_image.mpr ⟨a, ha, by dsimp; abel⟩
  · intro h
    unfold placementsCovering
    obtain ⟨a,ha,hz⟩ := Finset.mem_image.mp h
    refine Finset.mem_biUnion.mpr ⟨(p.shape,p.orientation), Finset.mem_univ _, ?_⟩
    refine Finset.mem_image.mpr ⟨a,ha,?_⟩
    rcases p with ⟨i,r,t⟩
    dsimp at hz ⊢
    subst z
    simp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
def shapesCovering (z : Cell) (allowed : Finset Cell) : Finset (Finset Cell) :=
  ((placementsCovering z).filter fun p => cells p ⊆ allowed).image cells

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem shape_from_cover {P : Finset Placement} {z : Cell} {A : Finset Cell}
    (hz : z ∈ P.biUnion cells) (hA : P.biUnion cells ⊆ A) :
    ∃ p ∈ P, z ∈ cells p ∧ cells p ∈ shapesCovering z A := by
  obtain ⟨p,hp,hz⟩ := Finset.mem_biUnion.mp hz
  refine ⟨p,hp,hz,Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨?_,?_⟩,rfl⟩⟩
  · exact mem_placementsCovering_iff.mpr hz
  · intro a ha
    exact hA (Finset.mem_biUnion.mpr ⟨p,hp,ha⟩)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem disjoint_packed_shapes {P : Finset Placement} (hP : Valid P) :
    ((P.image cells : Finset (Finset Cell)) : Set (Finset Cell)).PairwiseDisjoint id := by
  intro a ha b hb hne
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hb
  exact hP _ hp _ hq (fun hpq => hne (congrArg cells hpq))

end FelixCubeNet

namespace FelixCubeNet
open OMA.S_mse_104012

set_option maxRecDepth 12000 in
def bitIndex (z : Cell) : ℕ := (12 * (z.1+1) + z.2).toNat

set_option maxRecDepth 12000 in
def decode (j : ℕ) : Cell := ((j / 12 : ℕ) - (1 : ℤ), (j % 12 : ℕ))

set_option maxRecDepth 12000 in
def cellMask (s : Finset Cell) : ℕ :=
  s.fold (· ||| ·) 0 fun c => 2 ^ bitIndex c

set_option maxRecDepth 12000 in
theorem testBit_cellMask (s : Finset Cell) (j : ℕ) :
    (cellMask s).testBit j = true ↔ ∃ c ∈ s, bitIndex c = j := by
  induction s using Finset.induction_on with
  | empty => simp [cellMask]
  | @insert c s hc ih =>
    change Nat.testBit (Finset.fold (· ||| ·) 0 (fun a : Cell => 2 ^ bitIndex a) (insert c s)) j = true ↔ _
    rw [Finset.fold_insert hc]
    change (2 ^ bitIndex c ||| cellMask s).testBit j = true ↔ _
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, ih,
      Finset.mem_insert]
    grind

set_option maxRecDepth 12000 in
def allowed (k : ℕ) : Finset Cell := insert (-1,(k : ℤ)) board

set_option maxRecDepth 12000 in
theorem mem_board_iff (x : Cell) :
    x ∈ board ↔ 0 ≤ x.1 ∧ x.1 < 12 ∧ 0 ≤ x.2 ∧ x.2 < 12 := by
  constructor
  · intro hx
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hx
    simp only [Finset.mem_product, Finset.mem_range] at hij
    dsimp
    omega
  · rintro ⟨ha,hb,hc,hd⟩
    apply Finset.mem_image.mpr
    refine ⟨(x.1.toNat, x.2.toNat), Finset.mem_product.mpr ⟨?_,?_⟩, ?_⟩
    · apply Finset.mem_range.mpr; omega
    · apply Finset.mem_range.mpr; omega
    · ext <;> dsimp <;> omega

set_option maxRecDepth 12000 in
theorem decode_index {x : Cell} {k : ℕ} (hk : k < 12) (hx : x ∈ allowed k) :
    decode (bitIndex x) = x := by
  have h : -1 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.2 < 12 := by
    rcases Finset.mem_insert.mp hx with rfl | hb
    · dsimp; omega
    · obtain ⟨h₁,_,h₂,h₃⟩ := (mem_board_iff x).mp hb
      omega
  ext <;> simp [decode,bitIndex] <;> omega

set_option maxRecDepth 12000 in
def optionsAt (k j : ℕ) : Finset ℕ := (shapesCovering (decode j) (allowed k)).image cellMask

set_option maxRecDepth 12000 in
def separated (T : Finset ℕ) : Prop :=
  ∀ m ∈ T, ∀ n ∈ T, m ≠ n → m &&& n = 0

set_option maxRecDepth 12000 in
theorem actual_separated {P : Finset Placement} {k : ℕ} (hk : k < 12)
    (hP : Valid P) (hA : P.biUnion cells ⊆ allowed k) :
    separated (P.image (fun p => cellMask (cells p))) := by
  let f := fun p => cellMask (cells p)
  intro m hm n hn hne
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hn
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and, Nat.zero_testBit]
  by_contra! hv
  have hpq : (f p).testBit j = true ∧ (f q).testBit j = true := by simpa using hv
  obtain ⟨x,hx,hxj⟩ := (testBit_cellMask _ j).mp hpq.1
  obtain ⟨y,hy,hyj⟩ := (testBit_cellMask _ j).mp hpq.2
  have ex := decode_index hk (hA (Finset.mem_biUnion.mpr ⟨p,hp,hx⟩))
  have ey := decode_index hk (hA (Finset.mem_biUnion.mpr ⟨q,hq,hy⟩))
  rw [hxj] at ex
  rw [hyj] at ey
  have hxy : x = y := ex.symm.trans ey
  exact (Finset.disjoint_left.mp (hP p hp q hq (fun e => hne (congrArg f e))) hx) (hxy ▸ hy)

set_option maxRecDepth 12000 in
theorem packed_masks {P : Finset Placement} {C : Finset Cell} {k : ℕ}
    (hk : k < 12) (hP : Valid P) (hA : P.biUnion cells ⊆ allowed k)
    (hC : C ⊆ P.biUnion cells) :
    ∃ T : Finset ℕ, separated T ∧
      ∀ j, (cellMask C).testBit j = true → ∃ m ∈ T, m ∈ optionsAt k j ∧ m.testBit j = true := by
  let f := fun p => cellMask (cells p)
  refine ⟨P.image f, ?_, ?_⟩
  · exact actual_separated hk hP hA
  · intro j hj
    obtain ⟨x,hx,hxj⟩ := (testBit_cellMask _ _).mp hj
    have hxu := hC hx
    have ex := decode_index hk (hA hxu)
    rw [hxj] at ex
    obtain ⟨p,hp,hxp,hopt⟩ := shape_from_cover hxu hA
    refine ⟨f p,Finset.mem_image.mpr ⟨p,hp,rfl⟩, Finset.mem_image.mpr ⟨cells p,?_,rfl⟩,?_⟩
    · simpa [ex] using hopt
    · exact (testBit_cellMask _ _).mpr ⟨x,hxp,hxj⟩

end FelixCubeNet

namespace FelixCubeNet
open OMA.S_mse_104012

set_option maxRecDepth 12000 in
def compOrient : Fin 8 → Fin 8 → Fin 8 := ![
  ![0,1,2,3,4,5,6,7], ![1,2,3,0,5,6,7,4], ![2,3,0,1,6,7,4,5], ![3,0,1,2,7,4,5,6],
  ![4,7,6,5,0,3,2,1], ![5,4,7,6,1,0,3,2], ![6,5,4,7,2,1,0,3], ![7,6,5,4,3,2,1,0]]

set_option maxRecDepth 12000 in
theorem orient_comp (r s : Fin 8) (x : Cell) :
    orient (compOrient r s) x = orient r (orient s x) := by
  fin_cases r <;> fin_cases s <;> simp [compOrient,orient]

set_option maxRecDepth 12000 in
theorem orient_add (r : Fin 8) (a b : Cell) :
    orient r (a+b) = orient r a + orient r b := by
  fin_cases r <;> ext <;> simp [orient,add_comm]

set_option maxRecDepth 12000 in
def cornerShift : Fin 8 → Cell := ![(0,0),(11,0),(11,11),(0,11),(11,0),(11,11),(0,11),(0,0)]

set_option maxRecDepth 12000 in
def act (r : Fin 8) (x : Cell) : Cell := orient r x + cornerShift r

set_option maxRecDepth 12000 in
theorem act_inj (r : Fin 8) : Function.Injective (act r) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  apply add_right_cancel at h
  fin_cases r <;> simpa [orient,and_comm] using h

set_option maxRecDepth 12000 in
def invOrient : Fin 8 → Fin 8 := ![0,3,2,1,4,5,6,7]

set_option maxRecDepth 12000 in
theorem act_inv (r : Fin 8) (x : Cell) : act r (act (invOrient r) x) = x := by
  fin_cases r <;> ext <;> simp [act,orient,invOrient,cornerShift]

set_option maxRecDepth 12000 in
theorem act_mem_board (r : Fin 8) (x : Cell) : act r x ∈ board ↔ x ∈ board := by
  rw [mem_board_iff,mem_board_iff]
  fin_cases r <;> simp [act,orient,cornerShift] <;> omega

set_option maxRecDepth 12000 in
theorem board_image (r : Fin 8) : board.image (act r) = board := by
  ext x
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    exact (act_mem_board r y).mpr hy
  · intro h
    exact Finset.mem_image.mpr ⟨act (invOrient r) x,(act_mem_board _ x).mpr h,act_inv r x⟩

set_option maxRecDepth 12000 in
def moved (r : Fin 8) (p : Placement) : Placement :=
  ⟨p.shape,compOrient r p.orientation,act r p.shift⟩

set_option maxRecDepth 12000 in
theorem cells_moved (r : Fin 8) (p : Placement) :
    cells (moved r p) = (cells p).image (act r) := by
  simp only [cells,moved,Finset.image_image,Function.comp_def,act,orient_comp,orient_add,add_assoc]

set_option maxRecDepth 12000 in
theorem union_moved (r : Fin 8) (P : Finset Placement) :
    (P.image (moved r)).biUnion cells = (P.biUnion cells).image (act r) := by
  simp only [Finset.image_biUnion,Finset.biUnion_image,cells_moved]

set_option maxRecDepth 12000 in
theorem valid_moved {P : Finset Placement} (hP : Valid P) (r : Fin 8) :
    Valid (P.image (moved r)) := by
  intro p hp q hq hne
  obtain ⟨p₀,hp₀,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨q₀,hq₀,rfl⟩ := Finset.mem_image.mp hq
  rw [cells_moved,cells_moved,Finset.disjoint_image (act_inj r)]
  exact hP p₀ hp₀ q₀ hq₀ (fun e => hne (congrArg (moved r) e))

set_option maxRecDepth 12000 in
def fringe : Finset Cell :=
  (board.biUnion fun a => ({(1,0),(-1,0),(0,1),(0,-1)} : Finset Cell).image
    (fun step => a - step)) \ board

set_option maxRecDepth 12000 in
theorem normalize_extra {b : Cell} (hn : b ∉ board) (h : ∃ a ∈ board, adjacent b a) :
    ∃ (r : Fin 8) (k : Fin 6), act r b = (-1,(k.val : ℤ)) := by
  obtain ⟨a,ha,h⟩ := h
  have hb : b ∈ fringe := by
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨a,ha,
      Finset.mem_image.mpr ⟨a-b,h,by abel⟩⟩,hn⟩
  set_option maxHeartbeats 0 in
  have all : ∀ b ∈ fringe, ∃ (r : Fin 8) (k : Fin 6), act r b = (-1,(k.val : ℤ)) := by
    decide +kernel
  exact all b hb

set_option maxRecDepth 12000 in
theorem normalized_of_small {P : Finset Placement} (hP : Valid P) (h : distance P < 4) :
    P.biUnion cells = board ∨
      ∃ (Q : Finset Placement) (k : Fin 6) (a : Cell), Valid Q ∧ a ∈ board ∧
        insert (-1,(k.val : ℤ)) (board.erase a) ⊆ Q.biUnion cells ∧
        Q.biUnion cells ⊆ allowed k.val := by
  rcases small_distance_cases P hP h with he | ⟨a,b,ha,hb⟩
  · exact Or.inl he
  right
  obtain ⟨hn,hadj⟩ := isolated_extra_neighbor P hb
  obtain ⟨r,k,hr⟩ := normalize_extra hn hadj
  let U := P.biUnion cells
  have a_in : a ∈ board ∧ a ∉ U := Finset.mem_sdiff.mp (by simp [ha,U])
  have b_in : b ∈ U := (Finset.mem_sdiff.mp (by simp [hb,U] : b ∈ U \ board)).1
  refine ⟨P.image (moved r),k,act r a,valid_moved hP r,?_,?_,?_⟩
  · rw [← board_image r]
    exact Finset.mem_image.mpr ⟨a,a_in.1,rfl⟩
  · rw [union_moved]
    intro x hx
    rcases Finset.mem_insert.mp hx with he | hi
    · exact Finset.mem_image.mpr ⟨b,b_in,hr.trans he.symm⟩
    obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
    rw [← board_image r] at hi
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hi
    refine Finset.mem_image.mpr ⟨y,?_,rfl⟩
    by_contra hnot
    have hy' : y ∈ board \ P.biUnion cells := Finset.mem_sdiff.mpr ⟨hy,hnot⟩
    have : y = a := by simpa [ha] using hy'
    exact hne (congrArg (act r) this)
  · rw [union_moved]
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    by_cases hboard : y ∈ board
    · apply Finset.mem_insert_of_mem
      rw [← board_image r]
      exact Finset.mem_image.mpr ⟨y,hboard,rfl⟩
    · have hy' : y ∈ P.biUnion cells \ board := Finset.mem_sdiff.mpr ⟨hy,hboard⟩
      have : y = b := by simpa [hb] using hy'
      exact Finset.mem_insert.mpr (Or.inl ((congrArg (act r) this).trans hr))

end FelixCubeNet

namespace FelixCubeNet
open OMA.S_mse_104012

set_option maxRecDepth 12000 in
def protoList : Fin 11 → List Cell := ![
  [(0,0), (0,1), (0,2), (1,1), (2,1), (3,1)],
  [(0,0), (0,1), (0,2), (1,2), (1,3), (1,4)],
  [(0,0), (0,1), (1,1), (1,2), (1,3), (2,1)],
  [(0,0), (0,1), (1,1), (1,2), (1,3), (2,2)],
  [(0,0), (0,1), (1,1), (1,2), (1,3), (2,3)],
  [(0,0), (0,1), (1,1), (1,2), (2,1), (3,1)],
  [(0,0), (0,1), (1,1), (1,2), (2,2), (2,3)],
  [(0,0), (0,1), (1,1), (2,1), (2,2), (3,1)],
  [(0,0), (0,1), (1,1), (2,1), (3,1), (3,2)],
  [(0,1), (1,0), (1,1), (1,2), (1,3), (2,1)],
  [(0,1), (1,0), (1,1), (1,2), (1,3), (2,2)]]

set_option maxRecDepth 12000 in
theorem proto_ok (i : Fin 11) : (protoList i).toFinset = prototype i := by
  have all : ∀ j : Fin 11, (protoList j).toFinset = prototype j := by decide +kernel
  exact all i

set_option maxRecDepth 12000 in
def templates : List (List Cell) :=
  (List.finRange 11).flatMap fun i => (List.finRange 8).flatMap fun r =>
    (protoList i).map fun a => (protoList i).map fun b => orient r b - orient r a

set_option maxRecDepth 12000 in
def inFrame (k : ℕ) (z : Cell) : Bool :=
  decide ((z.1 = -1 ∧ z.2 = (k : ℤ)) ∨ (0 ≤ z.1 ∧ z.1 < 12 ∧ 0 ≤ z.2 ∧ z.2 < 12))

set_option maxRecDepth 12000 in
theorem frame_iff (k : ℕ) (z : Cell) : inFrame k z = true ↔ z ∈ allowed k := by
  simp [inFrame,allowed,mem_board_iff,Prod.ext_iff]

set_option maxRecDepth 12000 in
def maskOfList : List Cell → ℕ
  | [] => 0
  | z :: zs => 2 ^ bitIndex z ||| maskOfList zs

set_option maxRecDepth 12000 in
theorem maskOfList_eq (zs : List Cell) : maskOfList zs = cellMask zs.toFinset := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [testBit_cellMask]
  induction zs with
  | nil => simp [maskOfList]
  | cons x xs ih =>
    simp only [maskOfList,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih,
      List.toFinset_cons,Finset.mem_insert]
    grind

set_option maxRecDepth 12000 in
def fastOpts (k j : ℕ) : List ℕ :=
  templates.filterMap fun t =>
    let moved := t.map (fun delta => decode j + delta)
    if moved.all (inFrame k) then some (maskOfList moved) else none

set_option maxRecDepth 12000 in
theorem opts_subset {k j m : ℕ} (h : m ∈ optionsAt k j) : m ∈ fastOpts k j := by
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨hc,ha⟩ := Finset.mem_filter.mp hp
  have hpz := mem_placementsCovering_iff.mp hc
  obtain ⟨a,ha₀,hz⟩ := Finset.mem_image.mp hpz
  let t := (protoList p.shape).map fun b => orient p.orientation b - orient p.orientation a
  have ht : t ∈ templates := by
    unfold templates
    refine List.mem_flatMap.mpr ⟨p.shape,by simp,List.mem_flatMap.mpr ⟨p.orientation,by simp,?_⟩⟩
    refine List.mem_map.mpr ⟨a,?_,rfl⟩
    simpa [← proto_ok p.shape] using ha₀
  have hcoords (b : Cell) : decode j + (orient p.orientation b - orient p.orientation a) =
      orient p.orientation b + p.shift := by rw [← hz]; abel
  have hmoved : (t.map (fun delta => decode j + delta)).toFinset = cells p := by
    simp only [t,List.map_map,Function.comp_def,hcoords,cells]
    ext v
    simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,← proto_ok p.shape]
  have hgood : (t.map (fun delta => decode j + delta)).all (inFrame k) = true := by
    apply List.all_eq_true.mpr
    intro b hb
    apply (frame_iff k b).mpr
    apply ha
    rw [← hmoved]
    exact List.mem_toFinset.mpr hb
  apply List.mem_filterMap.mpr
  refine ⟨t,ht,?_⟩
  simp [hgood,maskOfList_eq,hmoved]

end FelixCubeNet

namespace FelixCubeNet
open OMA.S_mse_104012

set_option maxRecDepth 12000 in
theorem bitIndex_decode (j : ℕ) : bitIndex (decode j) = j := by
  simp [decode, bitIndex]
  omega

set_option maxRecDepth 12000 in
def Feasible (k req : ℕ) : Prop :=
  ∃ T : Finset ℕ, separated T ∧ ∀ j, req.testBit j = true →
    ∃ m ∈ T, m ∈ fastOpts k j ∧ m.testBit j = true

set_option maxRecDepth 12000 in
theorem feasible_of_cover {k req : ℕ} {P : Finset Placement}
    (hk : k < 12) (hP : Valid P) (hA : P.biUnion cells ⊆ allowed k)
    (h : ∀ j, req.testBit j = true → decode j ∈ P.biUnion cells) : Feasible k req := by
  obtain ⟨T,hT,hcover⟩ := packed_masks (C := P.biUnion cells) hk hP hA (fun _ e => e)
  refine ⟨T,hT,fun j hj => ?_⟩
  obtain ⟨m,hm,hopt,hbit⟩ := hcover j ((testBit_cellMask _ j).mpr ⟨decode j,h j hj,bitIndex_decode j⟩)
  exact ⟨m,hm,opts_subset hopt,hbit⟩

set_option maxRecDepth 12000 in
theorem solution_of_cores
    (hzero : ∃ req : ℕ, (∀ j, req.testBit j = true → decode j ∈ board) ∧ ¬ Feasible 0 req)
    (hextra : ∀ (k : Fin 6) (a : Cell), a ∈ board → ∃ req : ℕ,
      (∀ j, req.testBit j = true → decode j ∈ insert (-1,(k.val : ℤ)) (board.erase a)) ∧
        ¬ Feasible k.val req) :
    IsLeast {d : ℕ | ∃ P : Finset Placement, Valid P ∧ distance P = d} 4 := by
  refine ⟨attainable, ?_⟩
  rintro d ⟨P,hP,rfl⟩
  by_contra! hlow
  rcases normalized_of_small hP hlow with h | ⟨Q,k,a,hQ,ha,hcore,hA⟩
  · obtain ⟨req,hboard,hn⟩ := hzero
    apply hn (feasible_of_cover (P := P) (by decide) hP ?_ ?_)
    · rw [h]
      exact Finset.subset_insert _ _
    · simpa [h] using hboard
  · obtain ⟨req,hs,hn⟩ := hextra k a ha
    exact hn (feasible_of_cover (P := Q) (by omega) hQ hA (fun j hj => hcore (hs j hj)))

set_option maxRecDepth 12000 in
def boardBits : ℕ := 2^156 - 2^12

set_option maxRecDepth 12000 in
theorem boardBits_eq_mask : boardBits = cellMask board := by decide +kernel

set_option maxRecDepth 12000 in
theorem decode_on_board {req c : ℕ} (hr : req &&& boardBits = req)
    (hc : req.testBit c = true) : decode c ∈ board := by
  have hbit := congrArg (fun m : ℕ => m.testBit c) hr
  simp only [Nat.testBit_and,hc,Bool.true_and,boardBits_eq_mask] at hbit
  obtain ⟨a,ha,hai⟩ := (testBit_cellMask _ _).mp hbit
  have hvalid : a ∈ allowed 0 := Finset.mem_insert_of_mem ha
  have hdecode := decode_index (by decide) hvalid
  rw [hai] at hdecode
  simpa [hdecode] using ha

set_option maxRecDepth 12000 in
theorem solution_of_numeric
    (H : ∀ (k : Fin 6) (i : Fin 144), ∃ req : ℕ, req &&& boardBits = req ∧
      req.testBit (12 + i.val) = false ∧ ¬ Feasible k.val req) :
    IsLeast {d : ℕ | ∃ P : Finset Placement, Valid P ∧ distance P = d} 4 := by
  apply solution_of_cores
  · obtain ⟨req,hr,_,hf⟩ := H 0 0
    exact ⟨req,fun _ => decode_on_board hr,hf⟩
  · intro k a ha
    obtain ⟨h₁,h₂,h₃,h₄⟩ := (mem_board_iff a).mp ha
    have hlow : 12 ≤ bitIndex a := by unfold bitIndex; omega
    have hhigh : bitIndex a < 156 := by unfold bitIndex; omega
    let i : Fin 144 := ⟨bitIndex a - 12,by omega⟩
    have hi : 12 + i.val = bitIndex a := by dsimp [i]; omega
    obtain ⟨req,hr,hs,hf⟩ := H k i
    refine ⟨req,?_,hf⟩
    intro j hj
    apply Finset.mem_insert_of_mem
    apply Finset.mem_erase.mpr
    refine ⟨?_,decode_on_board hr hj⟩
    intro he
    have hej : j = bitIndex a := (bitIndex_decode j).symm.trans (congrArg bitIndex he)
    rw [hi,← hej] at hs
    exact Bool.noConfusion (hj.symm.trans hs)

end FelixCubeNet

namespace FelixCubeNet
open OMA.S_mse_104012

set_option maxRecDepth 12000 in
def inFrameWide (z : Cell) : Bool :=
  decide ((z.1 = -1 ∧ 0 ≤ z.2 ∧ z.2 < 6) ∨ (0 ≤ z.1 ∧ z.1 < 12 ∧ 0 ≤ z.2 ∧ z.2 < 12))

set_option maxRecDepth 12000 in
def wideOpts (j : ℕ) : List ℕ :=
  templates.filterMap fun t =>
    let moved := t.map (fun delta => decode j + delta)
    if moved.all inFrameWide then some (maskOfList moved) else none

set_option maxRecDepth 12000 in
theorem mem_wideOpts {k j m : ℕ} (hk : k < 6) (h : m ∈ fastOpts k j) :
    m ∈ wideOpts j := by
  obtain ⟨t,ht,hh⟩ := List.mem_filterMap.mp h
  apply List.mem_filterMap.mpr
  refine ⟨t,ht,?_⟩
  change (if (t.map (fun d => decode j + d)).all (inFrame k) then _ else _) = some m at hh
  split at hh
  next ha =>
    have hw : (t.map (fun d => decode j + d)).all inFrameWide = true := by
      apply List.all_eq_true.mpr
      intro a hm
      have hf := List.all_eq_true.mp ha a hm
      simp only [inFrame,decide_eq_true_eq] at hf
      simp only [inFrameWide,decide_eq_true_eq]
      rcases hf with ⟨h₁,h₂⟩ | hreg
      · exact Or.inl ⟨h₁,by omega,by omega⟩
      · exact Or.inr hreg
    simpa only [hw,if_true] using hh
  next => contradiction

set_option maxRecDepth 12000 in
def WideFeasible (req : ℕ) : Prop :=
  ∃ T : Finset ℕ, separated T ∧ ∀ j, req.testBit j = true →
    ∃ m ∈ T, m ∈ wideOpts j ∧ m.testBit j = true

set_option maxRecDepth 12000 in
theorem feasible_wide {k req : ℕ} (hk : k < 6) (h : Feasible k req) : WideFeasible req := by
  obtain ⟨T,hs,hc⟩ := h
  refine ⟨T,hs,fun j hj => ?_⟩
  obtain ⟨m,hm,ho,hb⟩ := hc j hj
  exact ⟨m,hm,mem_wideOpts hk ho,hb⟩

set_option maxRecDepth 12000 in
theorem solution_of_wide
    (h : ∀ i : Fin 144, ∃ req : ℕ, req &&& boardBits = req ∧
      req.testBit (12 + i.val) = false ∧ ¬ WideFeasible req) :
    IsLeast {d : ℕ | ∃ P : Finset Placement, Valid P ∧ distance P = d} 4 := by
  apply solution_of_numeric
  intro k i
  obtain ⟨req,hr,hi,hf⟩ := h i
  exact ⟨req,hr,hi,fun hyp => hf (feasible_wide k.isLt hyp)⟩

end FelixCubeNet

namespace FelixCubeNet.Replay

structure Row where
  need : ℕ
  blocked : ℕ
  cell : ℕ
  children : List ℕ
deriving Repr

def subsetMask (a b : ℕ) : Bool := a &&& b == a

private theorem subset_bit {a b j : ℕ} (h : subsetMask a b = true)
    (ha : a.testBit j = true) : b.testBit j = true := by
  have he : a &&& b = a := beq_iff_eq.mp h
  have hb := congrArg (fun n : ℕ => n.testBit j) he
  simpa [Nat.testBit_and, ha] using hb

private theorem disjoint_bit {a b j : ℕ} (h : a &&& b = 0)
    (ha : a.testBit j = true) : b.testBit j = false := by
  have hb := congrArg (fun n : ℕ => n.testBit j) h
  simpa [Nat.testBit_and, ha] using hb

private theorem disjoint_subset {a b c : ℕ} (h : a &&& b = 0)
    (hsub : subsetMask c b = true) : a &&& c = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hc : c.testBit j = true
  · have hb := subset_bit hsub hc
    have ha := disjoint_bit ((Nat.and_comm _ _).trans h) hb
    simp [Nat.testBit_and, ha]
  · simp [Nat.testBit_and, hc]

abbrev Table := Array (Option (ℕ × ℕ))

def childMatches (r : Row) (m : ℕ) (tab : Table) (idx : ℕ) : Bool :=
  match tab[idx]?.join with
  | none => false
  | some (need, blocked) =>
    subsetMask need r.need && (need &&& m == 0) && subsetMask blocked (r.blocked ||| m)

def valid (get : ℕ → List ℕ) (tab : Table) (r : Row) : Bool :=
  r.need.testBit r.cell &&
    (get r.cell).all fun m => (m &&& r.blocked != 0) || r.children.any (childMatches r m tab)

def step (get : ℕ → List ℕ) (tab : Table) (r : Row) : Table :=
  tab.push (if valid get tab r then some (r.need, r.blocked) else none)

/-- Node indices start at zero. Rows give UNSAT subproblems, with globally shareable
subsuming children. A root may require only a subset of the original cells. -/
def check (get : ℕ → List ℕ) (demand : ℕ) (rows : List Row) (root : ℕ) : Bool :=
  match ((rows.foldl (step get) #[])[root]?).join with
  | some (need, blocked) => (blocked == 0) && subsetMask need demand
  | none => false

private def Covers (get : ℕ → List ℕ) (T : Finset ℕ) (need : ℕ) : Prop :=
  ∀ c, need.testBit c = true → ∃ m ∈ T, m ∈ get c ∧ m.testBit c = true

private def Separated (T : Finset ℕ) : Prop :=
  ∀ p ∈ T, ∀ q ∈ T, p ≠ q → p &&& q = 0

private def Impossible (get : ℕ → List ℕ) (need blocked : ℕ) : Prop :=
  ∀ T : Finset ℕ, Separated T → (∀ m ∈ T, m &&& blocked = 0) → Covers get T need → False

private def SoundTable (get : ℕ → List ℕ) (tab : Table) : Prop :=
  ∀ (i n b : ℕ), tab[i]?.join = some (n,b) → Impossible get n b

private theorem valid_sound {get : ℕ → List ℕ} {tab : Table} (ht : SoundTable get tab)
    {r : Row} (hv : valid get tab r = true) : Impossible get r.need r.blocked := by
  intro T sep avoid cover
  simp only [valid, Bool.and_eq_true, List.all_eq_true] at hv
  obtain ⟨m, hm, hmget, _⟩ := cover r.cell hv.1
  have hp := hv.2 m hmget
  simp only [avoid m hm, bne_self_eq_false, Bool.false_or, List.any_eq_true] at hp
  obtain ⟨i, _, hi⟩ := hp
  unfold childMatches at hi
  generalize he : tab[i]?.join = entry at hi
  cases entry with
  | none => contradiction
  | some p =>
    obtain ⟨n,b⟩ := p
    simp only [Bool.and_eq_true, beq_iff_eq] at hi
    apply ht i n b he (T.erase m)
    · intro x hx y hy hxy
      exact sep x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
    · intro x hx
      obtain ⟨hn, hxT⟩ := Finset.mem_erase.mp hx
      exact disjoint_subset (by
        rw [Nat.and_or_distrib_left, avoid x hxT, sep x hxT m hm hn, Nat.zero_or]) hi.2
    · intro c hc
      obtain ⟨x, hx, hxg, hxbit⟩ := cover c (subset_bit hi.1.1 hc)
      refine ⟨x, Finset.mem_erase.mpr ⟨?_, hx⟩, hxg, hxbit⟩
      rintro rfl
      have := disjoint_bit hi.1.2 hc
      simp_all

private theorem step_sound {get : ℕ → List ℕ} {tab : Table} (ht : SoundTable get tab)
    (r : Row) : SoundTable get (step get tab r) := by
  intro i n b he
  by_cases hi : i < tab.size
  · apply ht i n b
    simpa [step, Array.getElem?_push, hi, Nat.ne_of_lt hi] using he
  · by_cases hs : i = tab.size
    · subst i
      simp [step] at he
      obtain ⟨hv, rfl, rfl⟩ := he
      exact valid_sound ht hv
    · simp [step, Array.getElem?_push, hi, hs] at he

def checkedTable (get : ℕ → List ℕ) (rows : List Row) : Table :=
  rows.foldl (step get) #[]

private theorem checked_sound (get : ℕ → List ℕ) (rows : List Row) :
    SoundTable get (checkedTable get rows) := by
  have fold_sound : ∀ (ls : List Row) (tab : Table),
      SoundTable get tab → SoundTable get (ls.foldl (step get) tab) := by
    intro ls
    induction ls with
    | nil => exact fun _ h => h
    | cons r rs ih => exact fun _ h => ih _ (step_sound h r)
  exact fold_sound rows #[] (by intro i n b h; simp at h)

/-- All advertised (row index, required mask) pairs must occur as validated zero-block rows.
The table is computed once for the whole batch. -/
def checkRoots (get : ℕ → List ℕ) (rows : List Row) (roots : List (ℕ × ℕ)) : Bool :=
  let tab := checkedTable get rows
  roots.all fun (i,n) => tab[i]?.join == some (n,0)

theorem checkRoots_sound {get : ℕ → List ℕ} (rows : List Row) (roots : List (ℕ × ℕ))
    {root n demand : ℕ} (hin : (root,n) ∈ roots) (hsub : subsetMask n demand = true)
    (T : Finset ℕ) (sep : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → p &&& q = 0)
    (cover : ∀ c, demand.testBit c = true → ∃ m ∈ T, m ∈ get c ∧ m.testBit c = true)
    (hc : checkRoots get rows roots = true) : False := by
  have hrows := List.all_eq_true.mp hc (root,n) hin
  have he : (checkedTable get rows)[root]?.join = some (n,0) := beq_iff_eq.mp hrows
  exact checked_sound get rows root n 0 he T sep (fun m _ => Nat.and_zero m)
    (fun c h => cover c (subset_bit hsub h))

theorem check_sound {get : ℕ → List ℕ} {demand : ℕ} (rows : List Row) (root : ℕ)
    (T : Finset ℕ) (sep : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → p &&& q = 0)
    (cover : ∀ c, demand.testBit c = true → ∃ m ∈ T, m ∈ get c ∧ m.testBit c = true)
    (hc : check get demand rows root = true) : False := by
  have table := checked_sound get rows
  unfold check at hc
  generalize he : ((rows.foldl (step get) #[])[root]?).join = opt at hc
  cases opt with
  | none => contradiction
  | some p =>
    obtain ⟨n,b⟩ := p
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact table root n b he T sep (fun m _ => by simp [hc.1])
      (fun c h => cover c (subset_bit hc.2 h))

end FelixCubeNet.Replay

namespace FelixCubeNet.Cert
open FelixCubeNet.Replay
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def table (fallback : ℕ → List ℕ) : ℕ → List ℕ
  | 12 => [28700,16805900,16838657,16838658,16838660,16838664,33583116,33615873,33615874,33615876,33615880,67137548,67170305,67170306,67170308,67170312,134279169,134279170,134279172,134279176,201355265,201355266,201355268,469790720,68971139072,137472520198,137472536577,137472536578,137472536580,137539629057,137539629058,137673846784,137690615808,274978582529,274978582530,275112800256,275129569280,412350427137,412350427138,549990707200,550007476224,824734396416,824751165440,563087425957888,563087442710529,563087493050368,563087509819392,563362303848448,563362320617472,1126312257269760,1126312274038784,1688987332784128,1688987349553152,2306406165342326784]
  | 24 => [16805900,16838657,16838658,16838660,16838664,50356236,50388994,50388996,50389000,117555200,68769816582,68769832962,68769832964,68836925442,68836966400,68971139072,68971143168,68971151360,68971167744,137489293318,137489309698,137489309700,137556402178,137556443136,137690615808,137690619904,137690628096,137690644480,274995355650,274995396608,275129569280,275129573376,275129581568,275129597952,412367200258,550007476224,550007480320,550007488512,550007504896,824751165440,824751169536,824751177728,1924262789120,281543746527234,282505785638912,563087442710529,563087442731008,563087509819392,563087509823488,563087509831680,563362320617472,563362320621568,563912076427264,563980762349568,1126312274038784,1126312274042880,1126862029848576,1126930715770880,1688987349553152,1688987349557248,2252761936691200,2252830622613504,3378112087719936,3378180773642240,2306406096723509248,2306406165342326784,2306406371534307328,2306406440220229632,2307531996563243008,2307532065249165312,4613375005776936960,4613375074462859264,6918092115083788288,6918092183769710592,9447039653242170507264]
  | 35 => [60133212160,17656611602432,17656612651008,17656614748160,17656618942464,35244504776704,35248797646848,35248798695424,35248800792576,35248804986880,52836689772544,52836691869696,52836696064000,61632780697600,70428876865536,70433169735680,70433170784256,70433172881408,70433177075712,140797621043200,140801913913344,140801914961920,140801917059072,140801921253376,72180790879846400,72321511188332544,144220792735924224,144220792740118528,144238384917774336,144379105226260480,216278386769657856,216419107078144000,288300796441788416,288300805027528704,288300805029625856,288300805033820160,288335980811780096,288335980815974400,288353572993630208,288494293302116352,432415984515547136,432415984519741440,576724669453828096,590728226343217004544,590728367063525490688,1180879921522436734976,1180879956698218889216,1180880062234163675136,1180880097418527375360,1181024036701922656256,1181024177422231142400,1771175731872552452096,1771175872592860938240,4836884734911134413357056]
  | 36 => [68769816582,68769832962,68769832964,68836925442,68836966400,68971139072,68971143168,68971151360,68971167744,206191992838,206192009218,206192009220,206259101698,206259142656,206393319424,206393327616,206393344000,481069899778,481506099200,281543746527234,281681168719872,281681235812352,281681235820544,281956046610432,281956214374400,282505785638912,282505802416128,282505835970560,282505903079424,563156145430528,563156212523008,563156212531200,563431023321088,563431191085056,563980762349568,563980779126784,563980812681216,563980879790080,1126380976742400,1126381144506368,1126930715770880,1126930732548096,1126930766102528,1126930833211392,1689056052256768,2252830622613504,2252830639390720,2252830672945152,2252830740054016,3378180773642240,3378180790419456,3378180823973888,7881780384235520,1153203185775550464,1157143697976983552,2306406165342326784,2306406165426208768,2306406440220229632,2306406440237006848,2306406440270561280,2307532065249165312,2307532065265942528,2309783865046073344,2310065202583830528,4613375074462859264,4613375074479636480,4615626874259767296,4615908211797524480,6918092183769710592,6918092183786487808,9227312892687155200,9227594230224912384,13836747111300857856,13837028448838615040,9447039372179493879808,9447039653242170507264,9447040497804522815488,9447040779142060572672,9451651057923043360768,9451651339260581117952,18896384023662333788160,18896384304999871545344,28336505303383196827648,28336505584720734584832,38695074419679930397753344]
  | 48 => [281543746527234,281681168719872,281681235812352,281681235820544,281956046610432,281956214374400,282505785638912,282505802416128,282505835970560,282505903079424,844562402664448,844562469756928,844562469765120,844837280555008,844837448318976,845387036360704,845387069915136,845387137024000,1970462309490688,1972248982323200,1153203185775550464,1153766067076595712,1153766341887393792,1153766341920948224,1154891966916329472,1154892654077542400,1157143697976983552,1157143766696460288,1157143904135413760,1157144179013320704,2306687571683442688,2306687846494240768,2306687846527795200,2307813471523176448,2307814158684389376,2310065202583830528,2310065271303307264,2310065408742260736,2310065683620167680,4613656480736870400,4613657167898083328,4615908211797524480,4615908280517001216,4615908417955954688,4615908692833861632,6918373590043721728,9227594230224912384,9227594298944389120,9227594436383342592,9227594711261249536,13837028448838615040,13837028517558091776,13837028654997045248,32283772453828689920,4723520248936654700544,4739660586913724628992,9447039653242170507264,9447039653585751113728,9447040779142060572672,9447040779210780049408,9447040779348219002880,9451651339260581117952,9451651339329300594688,9460874711228716417024,9462027069783369842688,18896384304999871545344,18896384305068591022080,18905607676968006844416,18906760035522660270080,28336505584720734584832,28336505584789454061568,37795073608446587699200,37796225967001241124864,56675316167888313778176,56676468526442967203840,38695073268447206931693568,38695074419679930397753344,38695077879007325452238848,38695079031365880105664512,38713962733252785605705728,38713963885611340259131392,77399588960920919196303360,77399590113279473849729024,116066325722657574206046208,116066326875016128859471872,158495024823008994909197697024]
  | 59 => [576671875722117120,576671884307857408,576671884309954560,576707055792947200,576707060092108800,576724639389057024,576724643684024320,576724652273958912,576724669453828096,864761514385473536,864761522971213824,864761522973310976,864796694456303616,864796698755465216,864814278052413440,864814282347380736,864814290937315328,1008867889182146560,1008876702459232256,296228786682107789312,296228804274293833728,296228839458665922560,296228909827410100224,591304669451794776064,591304687061160689664,591376691861460615168,591376709453646659584,591376744638018748416,591376815006762926080,886452557038961557504,886452592223333646336,886452662592077824000,1034026474444265881600,1181456382240380420096,1181456417407572639744,1181456417416162574336,1181600479810500427776,1181600497419866341376,1181672502220166266880,1181672519812352311296,1181672554996724400128,1181672625365468577792,1771752192590496137216,2361759913310542626816,2362048002957791723520,2362048038124983943168,2362048038133573877760,2362192100527911731200,2362192118137277644800,2362264122937577570304,2362264140529763614720,2362264175714135703552,2362264246082879881216,1210992719642013099622400,1213353614653071770517504,2419623391421831665680384,2419623391492200409858048,2419918539256642274328576,2422279434267700945223680,3628549210966092096208896,3630910105977150767104000,4836884734875915681529856,4836884734911134413357056,4836884878920735013208064,4836884878955919385296896,4836884879026288129474560,4837475030651090015092736,4837475030721458759270400,4837770178485900623740928,4840131073496959294636032,7254736374069989658853376,7254736374140358403031040,9673768604919982599438336,9675834351955475993460736,9910775050657041820107669504,9910777411552052878778564608,19811877513444969949027106816,19811878103596665119656902656,19811879874196006557110501376,19811880464491676178327797760,19814295364940084019300663296,19814297725835095077971558400,29715397827583896960144244736,29715400188478908018815139840,81149459964706842857924613636096]
  | 60 => [1153203185775550464,1153766067076595712,1153766341887393792,1153766341920948224,1154891966916329472,1154892654077542400,1157143697976983552,1157143766696460288,1157143904135413760,1157144179013320704,3459327601313579008,3459327876124377088,3459327876157931520,3460453501153312768,3460454188314525696,3462705300933443584,3462705438372397056,3462705713250304000,8071013619673858048,8078331831595827200,4723520248936654700544,4725825810745736036352,4725826936370764972032,4725826936508203925504,4730437496489285517312,4730440311101613670400,4739660586913724628992,4739660868388701339648,4739661431338654760960,4739662557238561603584,9448192293615381250048,9448193419240410185728,9448193419377849139200,9452803979358930731008,9452806793971258884096,9462027069783369842688,9462027351258346553344,9462027914208299974656,9462029040108206817280,18897536945098221158400,18897539759710549311488,18906760035522660270080,18906760316997636980736,18906760879947590402048,18906762005847497244672,28337658224819084197888,37796225967001241124864,37796226248476217835520,37796226811426171256832,37796227937326078099456,56676468526442967203840,56676468807917943914496,56676469370867897335808,132234331970882313912320,19347538939644537653428224,19413649763998616080351232,38695074419679930397753344,38695074421087236561829888,38695079031365880105664512,38695079031647355082375168,38695079032210305035796480,38713963885611340259131392,38713963885892815235842048,38751742817192822444130304,38756462877832682875650048,77399590113279473849729024,77399590113560948826439680,77437369044860956034727936,77442089105500816466247680,116066326875016128859471872,116066326875297603836182528,154808621500197223215923200,154813341560837083647442944,232142095023670533235408896,232146815084310393666928640,158495020107559759592216854528,158495024823008994909197697024,158495038992414005052370321408,158495043712474644912801841152,158572391355403409840970661888,158572396075464049701402181632,317028716383932085028058562560,317028721103992724888490082304,475407670160005423947965267968,475407674880066063808396787712,649195621675044843148073767010304]
  | 71 => [2361759913310542626816,2362048002957791723520,2362048038124983943168,2362048038133573877760,2362192100527911731200,2362192118137277644800,2362264122937577570304,2362264140529763614720,2362264175714135703552,2362264246082879881216,3542063162922899603456,3542063198090091823104,3542063198098681757696,3542207260493019611136,3542207278102385524736,3542279282902685450240,3542279300494871494656,3542279335679243583488,4132322874090072309760,4132358973273015320576,1213353110249913505021952,1213353182307507542949888,1213353326422695618805760,1213353614653071770517504,2421983926074551402758144,2421983998202514184863744,2422278929864542679728128,2422279001922136717656064,2422279146037324793511936,2422279434267700945223680,3630909673631586539536384,3630909817746774615392256,3630910105977150767104000,4235372439323713051033600,4839245341656598200713216,4839245485701417532391424,4839245485736601904480256,4839835565303809752170496,4839835637431772534276096,4840130569093801029140480,4840130641151395067068416,4840130785266583142924288,4840131073496959294636032,7257096980850672178036736,9673768604919982599438336,9674948620115114899537920,9674948764159934231216128,9674948764195118603304960,9675538843762326450995200,9675538915890289233100800,9675833847552317727965184,9675833919609911765893120,9675834063725099841748992,9675834351955475993460736,4960226179653685656053350400,4969896405618981972039696384,9910777411263822502626852864,9910777411552052878778564608,9911986336795206755649847296,9921656562760503071636193280,14862537568117113226071638016,14872207794082409542057984000,19811879874051750631546290176,19811879874196006557110501376,19811880464059330614100230144,19811880464203445802176086016,19811880464491676178327797760,19814297725546864701819846656,19814297725835095077971558400,19815506651078248954842841088,19825176877043545270829187072,29715400188190677642663428096,29715400188478908018815139840,39623756205752248727299424256,39632217505609629669215174656,40594534607491243295161014288384,40594544277717208591477000634368,81149450295070596911215029518336,81149452712331940330114673278976,81149459964706842857924613636096,81149462382557905626430659624960,81159353814794584143055516860416,81159363485020549439371503206400,121714269501783641948750826438656,121714279172009607245066812784640,332388188015439228346059217453449216]
  | 72 => [4723520248936654700544,4725825810745736036352,4725826936370764972032,4725826936508203925504,4730437496489285517312,4730440311101613670400,4739660586913724628992,4739660868388701339648,4739661431338654760960,4739662557238561603584,14169405854980419616768,14169406980605448552448,14169406980742887505920,14174017540723969097728,14174020355336297250816,14183240912623384920064,14183241475573338341376,14183242601473245184000,33058871786184122564608,33088847182216508211200,19347538939644537653428224,19356982520814534804897792,19356987131374653325443072,19356987131937603278864384,19375871985620113478909952,19375883514272209593958400,19413649763998616080351232,19413650916920120687198208,19413653222763129900892160,19413657834449148328280064,38699795634648601600196608,38699800245208720120741888,38699800245771670074163200,38718685099454180274208768,38718696628106276389257216,38756462877832682875650048,38756464030754187482497024,38756466336597196696190976,38756470948283215123578880,77404311327122313864806400,77404322855774409979854848,77442089105500816466247680,77442090258422321073094656,77442092564265330286788608,77442097175951348714176512,116071048088858968874549248,154813341560837083647442944,154813342713758588254289920,154813345019601597467983872,154813349631287615895371776,232146815084310393666928640,232146816237231898273775616,232146818543074907487469568,541631823752733957784862720,79247519496784026228442005504,79518309433338331465118646272,158495024823008994909197697024,158495024828773320957255221248,158495043712474644912801841152,158495043713627566417408688128,158495043715933409426622382080,158572396075464049701402181632,158572396076616971206009028608,158727138579221800731157725184,158746471947602669058662596608,317028721103992724888490082304,317028721105145646393096929280,317183463607750475918245625856,317202796976131344245750497280,475407674880066063808396787712,475407674881218985313003634688,634096113664807826292421427200,634115447033188694619926298624,950854021216954504132234838016,950873354585335372459739709440,649195602360564775289720236146688,649195621675044843148073767010304,649195679712927764694508836487168,649195699046296145562836341358592,649512514991732366708615831093248,649512534325100747576943335964672,1298549622308585820274927872245760,1298549641641954201143255377117184,1947269816975382216490865737596928,1947269836308750597359193242468352,2659105266380983677534510149674205184]
  | 83 => [9673768604919982599438336,9674948620115114899537920,9674948764159934231216128,9674948764195118603304960,9675538843762326450995200,9675538915890289233100800,9675833847552317727965184,9675833919609911765893120,9675834063725099841748992,9675834351955475993460736,14508290715332196775755776,14508290859377016107433984,14508290859412200479522816,14508880938979408327213056,14508881011107371109318656,14509175942769399604183040,14509176014826993642110976,14509176158942181717966848,16925994492272936180776960,16926142354526270753079296,4969894339583645716569915392,4969894634731550895922741248,4969895225027361254628392960,4969896405618981972039696384,9920446161201362545697357824,9920446456637498101201895424,9921654496725166816166412288,9921654791873071995519238144,9921655382168882354224889856,9921656562760503071636193280,14872206023194978465941028864,14872206613490788824646680576,14872207794082409542057984000,17348085511469928657033625600,19821548919425426230121332736,19821549509433006212675272704,19821549509577121400751128576,19823966475484404744890351616,19823966770920540300394889216,19825174811008209015359406080,19825175106156114194712231936,19825175696451924553417883648,19825176877043545270829187072,29725069233564353241238470656,39623756205752248727299424256,39628589547991510628507320320,39628590137999090611061260288,39628590138143205799137116160,39631007104050489143276339200,39631007399486624698780876800,39632215439574293413745393664,39632215734722198593098219520,39632216325018008951803871232,39632217505609629669215174656,20317086431861496447194523238400,20356695677415350157474596388864,40594544276536616970759589330944,40594544277717208591477000634368,40599496035513166871141774524416,40639105281067020581421847674880,60876953879007695773989429313536,60916563124561549484269502464000,81149459964115970586813604560896,81149459964706842857924613636096,81149462380787018195354542669824,81149462381377314005713248321536,81149462382557905626430659624960,81159363483839957818654091902976,81159363485020549439371503206400,81164315242816507719036277096448,81203924488370361429316350246912,121714279170829015624349401481216,121714279172009607245066812784640,162298905418761210787018441752576,162333562902977043125105355390976,166275213752284132536979514525220864,166275253361529686390689794598371328,332388148408609164948336760907104256,332388158309711627592149701750685696,332388188015439228346059217453449216,332388197918957181445859981823836160,332428713225398616649955397060263936,332428752834644170503665677133414400,498541647879305797422083385092734976,498541687488551351275793665165885440,1361462018111239079305458554689327988736]
  | 84 => [19347538939644537653428224,19356982520814534804897792,19356987131374653325443072,19356987131937603278864384,19375871985620113478909952,19375883514272209593958400,19413649763998616080351232,19413650916920120687198208,19413653222763129900892160,19413657834449148328280064,58037886381999798750281728,58037890992559917270827008,58037890993122867224248320,58056775846805377424293888,58056787375457473539342336,58094554778105384632582144,58094557083948393846276096,58094561695634412273664000,135409138836210166024634368,135531918058358817633075200,79247519496784026228442005504,79286200405256334560861356032,79286219290110580021014822912,79286219292416423030228516864,79363571653099984809615163392,79363618874458970496853606400,79518309433338331465118646272,79518314155704814334763859968,79518323600437780074054287360,79518342489903711552635142144,158514362919520672154405306368,158514381804374917614558773248,158514381806680760623772467200,158591734167364322403159113728,158591781388723308090397556736,158746471947602669058662596608,158746476669969151928307810304,158746486114702117667598237696,158746505004168049146179092480,317048059195892997590247014400,317048106417251983277485457408,317202796976131344245750497280,317202801698497827115395710976,317202811143230792854686138368,317202830032696724333266993152,475427012971966336510153719808,634115447033188694619926298624,634115451755555177489571512320,634115461200288143228861939712,634115480089754074707442794496,950873354585335372459739709440,950873359307701855329384923136,950873368752434821068675350528,2218523950091198291086797701120,324597839858827371431698454544384,325706995438953805681125975130112,649195621675044843148073767010304,649195621698655522640917386231808,649195699046296145562836341358592,649195699051018512045705986572288,649195699060463245011445276999680,649512534325100747576943335964672,649512534329823114059812981178368,650146359620492495794822042353664,650225549097380532464281995706368,1298549641641954201143255377117184,1298549641646676567626125022330880,1299183466937345949361134083506176,1299262656414233986030594036858880,1947269836308750597359193242468352,1947269836313472963842062887682048,2597257681571052856493758165811200,2597336871047940893163218119163904,3894698070904645648925633896513536,3894777260381533685595093849866240,2659105187268873319586694087256834048,2659105266380983677534510149674205184,2659105504104152124188708194251440128,2659105583293629012225377654204792832,2660403261406135774038490444157943808,2660403340595612662075159904111296512,5318859252975967519846104564718632960,5318859332165444407882774024671985664,7976017170331165558746586061197017088,7976017249520642446783255521150369792,10891695171096509143181353573065544433664]
  | 95 => [39623756205752248727299424256,39628589547991510628507320320,39628590137999090611061260288,39628590138143205799137116160,39631007104050489143276339200,39631007399486624698780876800,39632215439574293413745393664,39632215734722198593098219520,39632216325018008951803871232,39632217505609629669215174656,59425958770000677993495658496,59425959360008257976049598464,59425959360152373164125454336,59428376326059656508264677376,59428376621495792063769214976,59429584661583460778733731840,59429584956731365958086557696,59429585547027176316792209408,69328873440349946596462428160,69329479084139605004612796416,20356687214934612855070373445632,20356688423860432469699548151808,20356690841712071698957897564160,20356695677415350157474596388864,40634147476280780987176377647104,40634148686387192222522963656704,40639096818586283279017624731648,40639098027512102893646799437824,40639100445363742122905148850176,40639105281067020581421847674880,60916555871006631796494454226944,60916558288858271025752803639296,60916563124561549484269502464000,71057758254980827779209730457600,81189064373966545838576978886656,81189066790637593447117916995584,81189066791227889257476622647296,81198966683584121835070880219136,81198967893690533070417466228736,81203916025889624126912127303680,81203917234815443741541302009856,81203919652667082970799651422208,81203924488370361429316350246912,121753883580679590876112775806976,162298905418761210787018441752576,162318702788573227534365984030720,162318705205244275142906922139648,162318705205834570953265627791360,162328605098190803530859885363200,162328606308297214766206471372800,162333554440496305822701132447744,162333555649422125437330307153920,162333558067273764666588656566272,162333562902977043125105355390976,83218786024904689447708767184486400,83381025494693274245015946808786944,166275253356693983112231277899546624,166275253361529686390689794598371328,166295535761461931504196708452007936,166457775231250516301503888076308480,249352003088415521890260702468243456,249514242558204106687567882092544000,332388188013019015523588524281430016,332388188015439228346059217453449216,332388197911703626528172206775599104,332388197914121478167401465125011456,332388197918957181445859981823836160,332428752829808467225207160434589696,332428752834644170503665677133414400,332449035234576415617172590987051008,332611274704365000414479770611351552,498541687483715647997335148467060736,498541687488551351275793665165885440,664776316595245919383627537418551296,664918273650593968640431535681437696,681063275529355806871468091495304658944,681063437768825595456265398674928959488,1361461855881663139628387372675499032576,1361461896436578826617445178370808610816,1361462018111239079305458554689327988736,1361462058676048615202242485550432911360,1361628009371232733798217306358841081856,1361628171610702522383014613538465382400,2042026589713636546240853545339842461696,2042026751953106334825650852519466762240,5576548426183635268835158240007487441862656]
  | 96 => [79247519496784026228442005504,79286200405256334560861356032,79286219290110580021014822912,79286219292416423030228516864,79363571653099984809615163392,79363618874458970496853606400,79518309433338331465118646272,79518314155704814334763859968,79518323600437780074054287360,79518342489903711552635142144,237723182620671175681153957888,237723201505525421141307424768,237723201507831264150521118720,237800553868514825929907765248,237800601089873811617146208256,237955296371119655455056461824,237955305815852621194346889216,237955324705318552672927744000,554635832673116840036902371328,555138736367037717025076019200,324597839858827371431698454544384,324756276859929946361288114307072,324756354212292935766076714647552,324756354221737668731816005074944,325073189491097537780183709253632,325073382909783943155112371814400,325706995438953805681125975130112,325707014781766919515192770428928,325707053467393147183326361026560,325707130838645602519593542221824,649274830518356673144444134883328,649274907870719662549232735223808,649274907880164395514972025651200,649591743149524264563339729829888,649591936568210669938268392390656,650225549097380532464281995706368,650225568440193646298348791005184,650225607125819873966482381602816,650225684497072329302749562798080,1298628850466377718129651770982400,1298629043885064123504580433543168,1299262656414233986030594036858880,1299262675757047099864660832157696,1299262714442673327532794422755328,1299262791813925782869061603950592,1947349045133174114345589636333568,2597336871047940893163218119163904,2597336890390754006997284914462720,2597336929076380234665418505060352,2597337006447632690001685686255616,3894777260381533685595093849866240,3894777279724346799429160645165056,3894777318409973027097294235762688,9087074099573548200291523383787520,1329552752061756913384236869813796864,1334095853317954788069891994132938752,2659105266380983677534510149674205184,2659105266477693020737197614005485568,2659105583293629012225377654204792832,2659105583312971825339211721000091648,2659105583351657451566879854590689280,2660403340595612662075159904111296512,2660403340614955475188993970906595328,2662999489005537262775591085480607744,2663323849102870660973699054413283328,5318859332165444407882774024671985664,5318859332184787220996608091467284480,5321455480575369008583205206041296896,5321779840672702406781313174973972480,7976017249520642446783255521150369792,7976017249539985259897089587945668608,10638367463715032500198433447162675200,10638691823812365898396541416095350784,15952683298425428577999396440119443456,15953007658522761976197504409052119040,10891694847053305117027098981403992260608,10891695171096509143181353573065544433664,10891696144810607100676948763653898764288,10891696469170704434075146871622831439872,10897011758719532130461656859270937837568,10897012083079629463859854967239870513152,21786047500189562961289644297087520604160,21786047824549660294687842405056453279744,32669766329676454128626016506662981992448,32669766654036551462024214614631914668032,44612383420811301450470824235276470000287744]
  | 107 => [162298905418761210787018441752576,162318702788573227534365984030720,162318705205244275142906922139648,162318705205834570953265627791360,162328605098190803530859885363200,162328606308297214766206471372800,162333554440496305822701132447744,162333555649422125437330307153920,162333558067273764666588656566272,162333562902977043125105355390976,243408727121922777061358217199616,243408729538593824669899155308544,243408729539184120480257860960256,243418629431540353057852118532096,243418630641646764293198704541696,243423578773845855349693365616640,243423579982771674964322540322816,243423582400623314193580889735168,283971065611673381259110105743360,283973546328635822098894014119936,83380990832372174254368249633308672,83380995784132331395889349229805568,83381005687652645678931548422799360,83381025494693274245015946808786944,166437468062846078923474442842537984,166437473019441939343454059137859584,166457740568929416310856190900830208,166457745520689573452377290497327104,166457755424209887735419489690320896,166457775231250516301503888076308480,249514212847643163838441284513562624,249514222751163478121483483706556416,249514242558204106687567882092544000,291052577812401470583643055954329600,332550407675766971754811305519742976,332550417574451582759394988013912064,332550417576869434398624246363324416,332590967535960563036450325377581056,332590972492556423456429941672902656,332611240042043900423832073435873280,332611244993804057565353173032370176,332611254897324371848395372225363968,332611274704365000414479770611351552,498703907146463604228557929705373696,664776316595245919383627537418551296,664857406621995939980763070589829120,664857416520680550985346753083998208,664857416523098402624576011433410560,664897966482189531262402090447667200,664897971438785391682381706742988800,664918238988272868649783838505959424,664918243940033025791304938102456320,664918253843553340074347137295450112,664918273650593968640431535681437696,340864147558009607977815110387656294400,341528680426263651307585318128791322624,681063437749018554827699314276542971904,681063437768825595456265398674928959488,681146514478948071441189717819424505856,681811047347202114770959925560559534080,1021345804650149977662507837309925195776,1022010337518404020992278045051060224000,1361462018101325887584618595456737345536,1361462018111239079305458554689327988736,1361462058646338054259393358952853929984,1361462058656241574573676401152046923776,1361462058676048615202242485550432911360,1361628171590895481754448529140079394816,1361628171610702522383014613538465382400,1361711248320824998367938932682960928768,1362375781189079041697709140424095956992,2042026751933299294197084768121080774656,2042026751953106334825650852519466762240,2722923792774127285795338393266386108416,2723505248872832895551207570151168802816,2789635176568241384945533302764767883034624,2789635841101109638988863072972509018062848,5576547761691292219917874678478844037431296,5576547927804226873825055450606832069902336,5576548426183635268835158240007487441862656,5576548592337095127868385220814573204930560,5577228326384569277637498086845813071282176,5577228990917437531680827857053554206310400,8364140911467055293402536121711994723106816,8364141575999923547445865891919735858135040,22841542353648170061148808151070668561869438976]
  | 108 => [324597839858827371431698454544384,324756276859929946361288114307072,324756354212292935766076714647552,324756354221737668731816005074944,325073189491097537780183709253632,325073382909783943155112371814400,325706995438953805681125975130112,325707014781766919515192770428928,325707053467393147183326361026560,325707130838645602519593542221824,973714156014269135590006611509248,973714233366632124994795211849728,973714233376076857960534502277120,974031068645436727008902206455808,974031262064123132383830869016576,974664893936106108743911267631104,974664932621732336412044858228736,974665009992984791748312039424000,2271788370629086576791152112959488,2273848264159386488934711374643200,1329552752061756913384236869813796864,1330201710018273060295836116201766912,1330202026853551864897850223196372992,1330202026892237491125518356786970624,1331499784155535514747632473102876672,1331500576398475031163340274951782400,1334095853317954788069891994132938752,1334095932546117302334229587676889088,1334096091002442330862904774764789760,1334096407915092387920255148940591104,2659429705803188933199643176482111488,2659430022638467737801657283476717568,2659430022677153364029325417067315200,2660727779940451387651439533383221248,2660728572183390904067147335232126976,2663323849102870660973699054413283328,2663323928331033175238036647957233664,2663324086787358203766711835045134336,2663324403700008260824062209220935680,5319183771510283133459053653943910400,5319184563753222649874761455792816128,5321779840672702406781313174973972480,5321779919900864921045650768517922816,5321780078357189949574325955605823488,5321780395269840006631676329781624832,7976341688865481172359535150422294528,10638691823812365898396541416095350784,10638691903040528412660879009639301120,10638692061496853441189554196727201792,10638692378409503498246904570903003136,15953007658522761976197504409052119040,15953007737750924490461842002596069376,15953007896207249518990517189683970048,37220655511853253428394079779993681920,5445848072444956317221834218757311954944,5464456615190342811934277607968517128192,10891695171096509143181353573065544433664,10891695171492630612939561426966468886528,10891696469170704434075146871622831439872,10891696469249932596589411209216375390208,10891696469408388921617939884403463290880,10897012083079629463859854967239870513152,10897012083158857626374119304833414463488,10907645906966680628328821086128569319424,10908974485925358227348271326876808511488,21786047824549660294687842405056453279744,21786047824628888457202106742649997230080,21796681648436711459156808523945152086016,21798010227395389058176258764693391278080,32669766654036551462024214614631914668032,32669766654115779624538478952225458618368,43574753131376773120812783399578317619200,43576081710335450719832233640326556811264,65342190790350555455485527818729240395776,65343519369309233054504978059477479587840,44612382093530337759342997427830752299450368,44612383420811301450470824235276470000287744,44612387409144246684372782135926369338523648,44612388737723205361971801586167117577715712,44634160163715203606370946495573761382678528,44634161492294162283969965945814509621870592,89235650560776449889442383040870484394639360,89235651889355408567041402491111232633831424,133815362886354756110852163611291574241067008,133815364214933714788451183061532322480259072]
  | 119 => [664776316595245919383627537418551296,664857406621995939980763070589829120,664857416520680550985346753083998208,664857416523098402624576011433410560,664897966482189531262402090447667200,664897971438785391682381706742988800,664918238988272868649783838505959424,664918243940033025791304938102456320,664918253843553340074347137295450112,664918273650593968640431535681437696,997002146291395694843323257649627136,997002156190080305847906940143796224,997002156192498157487136198493208576,997042706151589286124962277507465216,997042711108185146544941893802786816,997062978657672623512344025565757440,997062983609432780653865125162254336,997062993512953094936907324355248128,1163145484745414169637314993124802560,1163155645762092327317069881835257856,341528538449396425745892350498032320512,341528558731806029397562774445283606528,341528599296625236700903622339786178560,341528680426263651307585318128791322624,681727869185417539270551317883035582464,681727889487634183550787826228672856064,681810905370334889209266957929800531968,681810925652744492860937381877051817984,681810966217563700164278229771554390016,681811047347202114770959925560559534080,1022010215823946399082255501367552507904,1022010256388765606385596349262055079936,1022010337518404020992278045051060224000,1192151358719596423510601957188934041600,1362126469839941516307707107408867229696,1362126510384953682982481870904983814144,1362126510394857203296764913104176807936,1362292603027294466197300532746572005376,1362292623329511110477537041092209278976,1362375639212211816136016172793336954880,1362375659494621419787686596740588240896,1362375700059440627091027444635090812928,1362375781189079041697709140424095956992,2042691203671914922920173280073210658816,2722923792774127285795338393266386108416,2723255937523695370161205537135940075520,2723255978068707536835980300632056659968,2723255978078611057150263342831249653760,2723422070711048320050798962473644851200,2723422091013264964331035470819282124800,2723505106895965669989514602520409800704,2723505127178375273641185026467661086720,2723505167743194480944525874362163658752,2723505248872832895551207570151168802816,1396179548397607354277130692147840181862400,1398901475025975915755869463055529257467904,2789635841019980000574256391276720012918784,2789635841101109638988863072972509018062848,2789976123305771300623113084188362775986176,2792698049934139862101851855096051851591680,4183432415847014308505632101621453601898496,4186154342475382869984370872529142677504000,5576548426143030835546597766990796167315456,5576548426183635268835158240007487441862656,5576548592215400670246475198270889697214464,5576548592255965489453778539118784199786496,5576548592337095127868385220814573204930560,5577228990836307893266221175357765201166336,5577228990917437531680827857053554206310400,5577569273122099193315077868269407964233728,5580291199750467754793816639177097039839232,8364141575918793909031259210223946852990976,8364141575999923547445865891919735858135040,11153095855202825362617706058819117500071936,11155477499383123540177746207339187416334336,11426345683223516712736904408124489248909819904,11426348405150145081298383146895396937985425408,22841539631887532932783614683049345177318588416,22841540312286113275187427125685584158319968256,22841542353648170061148808151070668561869438976,22841543034212741643748905864456491847395573760,22844327224871195761203192163720450339971792896,22844329946797824129764670902491358029047398400,34259521173369058481776787954532330385845518336,34259523895295686850338266693303238074921123840]
  | 120 => [1329552752061756913384236869813796864,1330201710018273060295836116201766912,1330202026853551864897850223196372992,1330202026892237491125518356786970624,1331499784155535514747632473102876672,1331500576398475031163340274951782400,1334095853317954788069891994132938752,1334095932546117302334229587676889088,1334096091002442330862904774764789760,1334096407915092387920255148940591104,3988333183034446379376667080741879808,3988333499869725183978681187736485888,3988333499908410810206349321327083520,3989631257171708833828463437642989568,3989632049414648350244171239491895296,3992227405562290621415060552217001984,3992227564018615649943735739304902656,3992227880931265707001086113480704000,9305245166096738618536559054682062848,9313682489996847058676577790538547200,5445848072444956317221834218757311954944,5448506204234846454971744731962437271552,5448507501992148438621594514212343775232,5448507502150604763650123189399431675904,5453823115901073468406302609829382848512,5453826360928153727645041766202500710400,5464456615190342811934277607968517128192,5464456939708896470361004391124537704448,5464457588746003787214457957436578856960,5464458886820218420921365090060661161984,10893024074969861870385738450870728654848,10893025372727163854035588233120635158528,10893025372885620179064116908307723059200,10898340986636088883820296328737674231808,10898344231663169143059035485110792093696,10908974485925358227348271326876808511488,10908974810443911885774998110032829087744,10908975459481019202628451676344870240256,10908976757555233836335358808968952545280,21787376728106119714648283766554256998400,21787379973133199973887022922927374860288,21798010227395389058176258764693391278080,21798010551913942716602985547849411854336,21798011200951050033456439114161453006848,21798012499025264667163346246785535311872,32671095557593010881984655976129718386688,43576081710335450719832233640326556811264,43576082034854004378258960423482577387520,43576082683891111695112413989794618540032,43576083981965326328819321122418700845056,65343519369309233054504978059477479587840,65343519693827786712931704842633500164096,65343520342864894029785158408945541316608,152455804976550926042702150778854121144320,22306193704734541075340632960029949767450624,22382414295819644157682801082239046157074432,44612383420811301450470824235276470000287744,44612383422433814990600443604854656559218688,44612388737723205361971801586167117577715712,44612388738047723915630228312950273598291968,44612388738696761022947081766516585639444480,44634161492294162283969965945814509621870592,44634161492618680837628392672597665642446848,44677717634935523853634851168782619932360704,44683159494350267299218519354887407663054848,89235651889355408567041402491111232633831424,89235651889679927120699829217894388654407680,89279208031996770136706287714079342944321536,89284649891411513582289955900184130675015680,133815364214933714788451183061532322480259072,133815364215258233342109609788315478500835328,178482188826119262702849160804672788968243200,178487630685534006148432828990777576698937344,267641613477275875145668721945514968661098496,267647055336690618591252390131619756391792640]
  | 131 => [2722923792774127285795338393266386108416,2723255937523695370161205537135940075520,2723255978068707536835980300632056659968,2723255978078611057150263342831249653760,2723422070711048320050798962473644851200,2723422091013264964331035470819282124800,2723505106895965669989514602520409800704,2723505127178375273641185026467661086720,2723505167743194480944525874362163658752,2723505248872832895551207570151168802816,4083720791209556766078252063332872749056,4083720831754568932753026826828989333504,4083720831764472453067309869028182327296,4083886924396909715967845488670577524736,4083886944699126360248081997016214798336,4083969960581827065906561128717342474240,4083969980864236669558231552664593760256,4083970021429055876861572400559096332288,4764243905517216438834442211839191285760,4764285525041530172690718235997216178176,1398900893488727759855175067639940384817152,1398900976565477496412417124127881652338688,1398901142718976969526901237103764187381760,1398901475025975915755869463055529257467904,2792357352183470240852178198048913745772544,2792357435341349615824026936232644018438144,2792697468396891706201157459680462978940928,2792697551473641442758399516168404246462464,2792697717627140915872883629144286781505536,2792698049934139862101851855096051851591680,4186153844014884450640918533601495072374784,4186154010168383923755402646577377607417856,4186154342475382869984370872529142677504000,4883051965315466950699425616645873834393600,5579270020464400450796368311946720172834816,5579270186536770285496245743226813702733824,5579270186577335104703549084074708205305856,5579950501999798133544142982129958934020096,5579950585157677508515991720313689206685696,5580290618213219598893122243761508167188480,5580290701289969335450364300249449434710016,5580290867443468808564848413225331969753088,5580291199750467754793816639177097039839232,8366863170240163524281029755179870858510336,11153095855202825362617706058819117500071936,11154456320097056236180297880108810549329920,11154456486169426070880175311388904079228928,11154456486209990890087478652236798581800960,11155136801632453918928072550292049310515200,11155136884790333293899921288475779583180800,11155476917845875384277051811923598543683584,11155477000922625120834293868411539811205120,11155477167076124593948777981387422346248192,11155477499383123540177746207339187416334336,5718751430236599723119127315037553384908390400,5729900441706397350936041320675447838588534784,11426348404817838082352154178669445172915339264,11426348405150145081298383146895396937985425408,11427742201060439247352271192835533930439376896,11438891212530236875169185198473428384119521280,17135339175309370607639069088241473953376239616,17146488186779168235455983093879368407056384000,22841542353481854302398864453594301101324107776,22841542353648170061148808151070668561869438976,22841543033714281145329562412117564199790444544,22841543033880434644802676896230540082325487616,22841543034212741643748905864456491847395573760,22844329946465517130818441934265406263977312256,22844329946797824129764670902491358029047398400,22845723742708118295818558948431495021501349888,22856872754177915923635472954069389475181494272,34259523894963379851392037725077286309851037696,34259523895295686850338266693303238074921123840,45683080622910772685282124016923105280294649856,45692835837473274020568048465261311657305440256]
  | 132 => [5445848072444956317221834218757311954944,5448506204234846454971744731962437271552,5448507501992148438621594514212343775232,5448507502150604763650123189399431675904,5453823115901073468406302609829382848512,5453826360928153727645041766202500710400,5464456615190342811934277607968517128192,5464456939708896470361004391124537704448,5464457588746003787214457957436578856960,5464458886820218420921365090060661161984,16336212717709092369926828362718739693568,16336214015466394353576678144968646197248,16336214015624850678605206820155734097920,16341529629375319383361386240585685270528,16341532874402399642600125396958803132416,16352163453183142385316088021880840126464,16352164102220249702169541588192881278976,16352165400294464335876448720816963584000,38114284200332241381525745887977729425408,38148843479027085552339262630045889331200,22306193704734541075340632960029949767450624,22317081412545931079564266422118143064276992,22317086728159840004594051130213760103350272,22317086728808877111910904583780072144502784,22338859482730796926592215489861152147505152,22338872774361717668434091074365442909798400,22382414295819644157682801082239046157074432,22382415625047639942598673986046106437419008,22382418283503631512430419793660226998108160,22382423600415614652093911408888468119486464,44617826611076554221099984694766504570257408,44617831926690463146129769402862121609330688,44617831927339500253446622856428433650483200,44639604681261420068127933762509513653485568,44639617972892340809969809347013804415778816,44683159494350267299218519354887407663054848,44683160823578263084134392258694467943399424,44683163482034254653966138066308588504088576,44683168798946237793629629681536829625466880,89241095078322666351199370307806236665446400,89241108369953587093041245892310527427739648,89284649891411513582289955900184130675015680,89284651220639509367205828803991190955360256,89284653879095500937037574611605311516049408,89284659196007484076701066226833552637427712,133820807403900972572609150878227326511874048,178487630685534006148432828990777576698937344,178487632014762001933348701894584636979281920,178487634673217993503180447702198757539971072,178487639990129976642843939317426998661349376,267647055336690618591252390131619756391792640,267647056665918614376168263035426816672137216,267647059324374605946000008843040937232826368,624458977183952593070908009590186480207134720]
  | 143 => [11153095855202825362617706058819117500071936,11154456320097056236180297880108810549329920,11154456486169426070880175311388904079228928,11154456486209990890087478652236798581800960,11155136801632453918928072550292049310515200,11155136884790333293899921288475779583180800,11155476917845875384277051811923598543683584,11155477000922625120834293868411539811205120,11155477167076124593948777981387422346248192,11155477499383123540177746207339187416334336,16726920360794344513856520451411446780133376,16726920526866714348556397882691540310032384,16726920526907279167763701223539434812604416,16727600842329742196604295121594685541318656,16727600925487621571576143859778415813984256,16727940958543163661953274383226234774487040,16727941041619913398510516439714176042008576,16727941207773412871625000552690058577051648,19514343036998518533465875299693327506472960,19514513510570107587341181894644597465808896,5729898059729828904366797077053195816211054592,5729898400012195825305260540427803247979266048,5729899080576929667182187467177018111515688960,5729900441706397350936041320675447838588534784,11437495714543494106530521899208350702684340224,11437496055158168026415214330808909899522637824,11438888830553668428599940954851176361742041088,11438889170836035349538404418225783793510252544,11438889851400769191415331344974998657046675456,11438891212530236875169185198473428384119521280,17146486145084966709825202313631723816447115264,17146486825649700551702129240380938679983538176,17146488186779168235455983093879368407056384000,20000980849932152630064847325781499225676185600,22852690003822184246461924605733765827931406336,22852690684054611089392622564257028926397743104,22852690684220764588865737048370004808932786176,22855477256191173154996809654804311793746313216,22855477596805847074881502086404870990584610816,22856870372201347477066228710447137452804014080,22856870712483714398004692173821744884572225536,22856871393048448239881619100570959748108648448,22856872754177915923635472954069389475181494272,34270671545303709795455097877216751036458336256,45683080622910772685282124016923105280294649856,45688653087117542343394500116925688010055352320,45688653767349969186325198075448951108521689088,45688653767516122685798312559561926991056732160,45691440339486531251929385165996233975870259200,45691440680101205171814077597596793172708556800,45692833455496705573998804221639059634927960064,45692833795779072494937267685013667066696171520,45692834476343806336814194611762881930232594432,45692835837473274020568048465261311657305440256]
  | 144 => [22306193704734541075340632960029949767450624,22317081412545931079564266422118143064276992,22317086728159840004594051130213760103350272,22317086728808877111910904583780072144502784,22338859482730796926592215489861152147505152,22338872774361717668434091074365442909798400,22382414295819644157682801082239046157074432,22382415625047639942598673986046106437419008,22382418283503631512430419793660226998108160,22382423600415614652093911408888468119486464,66913127291736442347220288973695957784854528,66913132607350351272250073681791574823927808,66913132607999388379566927135357886865080320,66934905361921308194248238041438966868082688,66934918653552228936090113625943257630375936,66978461504238151210254696537623921157996544,66978464162694142780086442345238041718685696,66978469479606125919749933960466282840064000,156116108084560860698729455157156779726471168,156257662890094942422381619732667962700595200]
  | 145 => [44612382093530337759342997427830752299450368,44612383420811301450470824235276470000287744,44612383422433814990600443604854656559218688,44612387409144246684372782135926369338523648,44612387409469082150681265920059899534901248,44612388737723205361971801586167117577715712,44612388738047723915630228312950273598291968,44612388738696761022947081766516585639444480,44617826611076554221099984694766504570257408,44617831926690463146129769402862121609330688,44617831927339500253446622856428433650483200,44634160163715203606370946495573761382678528,44634161492294162283969965945814509621870592,44634161492618680837628392672597665642446848,44634162825091862159128532844236286128553984,44634173456319680009188102260427520206700544,44634173457617754223821809167560144289005568,44639604681261420068127933762509513653485568,44639617972892340809969809347013804415778816,44677717634935523853634851168782619932360704,44677718965461593853184430979722304295010304,44677745548723435336868182148730885819596800,44683159494350267299218519354887407663054848,44683160823578263084134392258694467943399424,44683163482034254653966138066308588504088576,44683168798946237793629629681536829625466880,44764828591639288315365602164478092314148864,44764831250095279885197347972092212874838016,44764836567007263024860839587320453996216320,44764847200831229304187822817776936238972928,66913127291736442347220288973695957784854528,66913132607350351272250073681791574823927808,66913132607999388379566927135357886865080320,66934905361921308194248238041438966868082688,66934918653552228936090113625943257630375936,66978461504238151210254696537623921157996544,66978464162694142780086442345238041718685696,66978469479606125919749933960466282840064000,133815362886354756110852163611291574241067008,133815364214933714788451183061532322480259072,133815364215258233342109609788315478500835328,133820807403900972572609150878227326511874048,133826254583472884694440577947391915569709056,133826265214700702544500147363583149647855616,133826265215998776759133854270715773730160640,133869810723842616388496476082877933736165376,133869837307104457872180227251886515260751872,133956923008476302420509393075247842315993088,133956928325388285560172884690476083437371392,133956938959212251839499867920932565680128000,156116108084560860698729455157156779726471168,156257662890094942422381619732667962700595200,312232216169121721397458910314313559452942336,312515325780189884844763239465335925401190400]
  | 146 => [89224764187060675518685994855661504598900736,89224766841622602900941648470552940000575488,89224766844867629981200887209709313118437376,89224774818288493368745564271852738677047296,89224774818938164301362531840119799069802496,89224777475446410723943603172334235155431424,89224777476095447831260456625900547196583936,89224777477393522045894163533033171278888960,89235650560776449889442383040870484394639360,89235651889355408567041402491111232633831424,89235651889679927120699829217894388654407680,89235653222153108442199969389533009140514816,89235663853380926292259538805724243218661376,89235663854679000506893245712856867300966400,89241095078322666351199370307806236665446400,89241108369953587093041245892310527427739648,89268320327430407212741892991147522765357056,89268322984588324567939931891629019243741184,89268322985237361675256785345195331284893696,89268325650183724318257065688472572257107968,89268346912639360018376204520855040413401088,89268346915235508447643618335120288578011136,89279208031996770136706287714079342944321536,89279209362522840136255867525019027306971136,89279235945784681619939618694027608831557632,89284649891411513582289955900184130675015680,89284651220639509367205828803991190955360256,89284653879095500937037574611605311516049408,89284659196007484076701066226833552637427712,89355435269871047707269702337565239864721408,89355437930923187706368861959444608590020608,89355491097446870673736364297461771639193600,89366318988700534598437038709774815326109696,89366321647156526168268784517388935886798848,89366326964068509307932276132617177008177152,89366337597892475587259259363073659250933760,89529657183278576630731204328956184628297728,89529662500190559770394695944184425749676032,89529673134014526049721679174640907992432640,89529694401662458608375645635553872477945856,133815362886354756110852163611291574241067008,133815364214933714788451183061532322480259072,133815364215258233342109609788315478500835328,133820807403900972572609150878227326511874048,133826254583472884694440577947391915569709056,133826265214700702544500147363583149647855616,133826265215998776759133854270715773730160640,133869810723842616388496476082877933736165376,133869837307104457872180227251886515260751872,133956923008476302420509393075247842315993088,133956928325388285560172884690476083437371392,133956938959212251839499867920932565680128000,156116108084560860698729455157156779726471168,156257662890094942422381619732667962700595200,267630725772709512221704327222583148482134016,267630728429867429576902366123064644960518144,267630728430516466684219219576630957001670656,267641613477275875145668721945514968661098496,267641614807801945145218301756454653023748096,267647055336690618591252390131619756391792640,267647056665918614376168263035426816672137216,267647059324374605946000008843040937232826368,267652509166945769388881155894783831139418112,267652530429401405089000294727166299295711232,267652530431997553518267708541431547460321280,267739621447685232776992952165755867472330752,267739674614208915744360454503773030521503744,267913846016952604841018786150495684631986176,267913856650776571120345769380952166874742784,267913877918424503678999735841865131360256000,312232216169121721397458910314313559452942336,312515325780189884844763239465335925401190400,624458977183952593070908009590186480207134720,624464432338243442794917820628627118905884672,625030651560379769689526478930671850802380800]
  | 147 => [178449528374121351037371989711323009197801472,178449533683245205801883296941105880001150976,178449533689735259962401774419418626236874752,178449549636576986737491128543705477354094592,178449549637876328602725063680239598139604992,178449554950892821447887206344668470310862848,178449554952190895662520913251801094393167872,178449554954787044091788327066066342557777920,178471301121552899778884766081740968789278720,178471303778710817134082804982222465267662848,178471303779359854241399658435788777308815360,178471306444306216884399938779066018281029632,178471327706761852584519077611448486437322752,178471327709358001013786491425713734601932800,178482188826119262702849160804672788968243200,178482190156645332702398740615612473330892800,178482216739907174186082491784621054855479296,178487630685534006148432828990777576698937344,178487632014762001933348701894584636979281920,178487634673217993503180447702198757539971072,178487639990129976642843939317426998661349376,178536640654860814425483785982295045530714112,178536645969176649135879863783258038487482368,178536645970474723350513570690390662569787392,178536651300367448636514131376945144514215936,178536693825278720036752409041710080826802176,178536693830471016895287236670240577156022272,178558416063993540273412575428158685888643072,178558418725045680272511735050038054613942272,178558471891569363239879237388055217663115264,178569299782823027164579911800368261350031360,178569302441279018734411657607982381910720512,178569307758191001874075149223210623032098816,178569318392014968153402132453667105274855424,178710870539742095414539404675130479729442816,178710875861846375412737723918889217180041216,178710982194893741347472728594923543278387200,178732637977401069196874077419549630652219392,178732643294313052336537569034777871773597696,178732653928137018615864552265234354016354304,178732675195784951174518518726147318501867520,179059314366557153261462408657912369256595456,179059325000381119540789391888368851499352064,179059346268029052099443358349281815984865280,179059388803324917216751291271107744955891712,267630725772709512221704327222583148482134016,267630728429867429576902366123064644960518144,267630728430516466684219219576630957001670656,267641613477275875145668721945514968661098496,267641614807801945145218301756454653023748096,267647055336690618591252390131619756391792640,267647056665918614376168263035426816672137216,267647059324374605946000008843040937232826368,267652509166945769388881155894783831139418112,267652530429401405089000294727166299295711232,267652530431997553518267708541431547460321280,267739621447685232776992952165755867472330752,267739674614208915744360454503773030521503744,267913846016952604841018786150495684631986176,267913856650776571120345769380952166874742784,267913877918424503678999735841865131360256000,312232216169121721397458910314313559452942336,312515325780189884844763239465335925401190400,535261451545419024443408654445166296964268032,535261456859734859153804732246129289921036288,535261456861032933368438439153261914003341312,535283226954551750291337443891029937322196992,535283229615603890290436603512909306047496192,535294110673381237182504780263239512783585280,535294113331837228752336526070853633344274432,535294118648749211892000017686081874465652736,535305018333891538777762311789567662278836224,535305060858802810178000589454332598591422464,535305060863995107036535417082863094920642560,535479242895370465553985904331511734944661504,535479349228417831488720909007546061043007488,535827692033905209682037572300991369263972352,535827713301553142240691538761904333749485568,535827755836849007357999471683730262720512000,624458977183952593070908009590186480207134720,624464432338243442794917820628627118905884672,625030651560379769689526478930671850802380800,1248917954367905186141816019180372960414269440,1248928864676486885589835641257254237811769344,1250061303120759539379052957861343701604761600]
  | 148 => [356899056748242702074743979422646018395602944,356899067366490411603766593882211760002301952,356899067379470519924803548838837252473749504,356899099273153973474982257087410954708189184,356899099275752657205450127360479196279209984,356899109901785642895774412689336940621725696,356899109904381791325041826503602188786335744,356899109909574088183576654132132685115555840,356942602243105799557769532163481937578557440,356942607557421634268165609964444930535325696,356942607558719708482799316871577554617630720,356942612888612433768799877558132036562059264,356942655413523705169038155222896972874645504,356942655418716002027572982851427469203865600,356964377652238525405698321609345577936486400,356964380313290665404797481231224946661785600,356964433479814348372164983569242109710958592,356975261371068012296865657981555153397874688,356975264029524003866697403789169273958563840,356975269346435987006360895404397515079942144,356975279980259953285687878634853997322698752,357073281309721628850967571964590091061428224,357073291938353298271759727566516076974964736,357073291940949446701027141380781325139574784,357073302600734897273028262753890289028431872,357073387650557440073504818083420161653604352,357073387660942033790574473340481154312044544,357116832127987080546825150856317371777286144,357116837450091360545023470100076109227884544,357116943783138726479758474776110435326230528,357138599565646054329159823600736522700062720,357138604882558037468823315215964763821441024,357138615516382003748150298446421246064197632,357138636784029936306804264907334210549710848,357421741079484190829078809350260959458885632,357421751723692750825475447837778434360082432,357421964389787482694945457189847086556774400,357465275954802138393748154839099261304438784,357465286588626104673075138069555743547195392,357465307856274037231729104530468708032708608,357465350391569902349037037452294637003735040,358118628733114306522924817315824738513190912,358118650000762239081578783776737702998704128,358118692536058104198886716698563631969730560,358118777606649834433502582542215489911783424,535261451545419024443408654445166296964268032,535261456859734859153804732246129289921036288,535261456861032933368438439153261914003341312,535283226954551750291337443891029937322196992,535283229615603890290436603512909306047496192,535294110673381237182504780263239512783585280,535294113331837228752336526070853633344274432,535294118648749211892000017686081874465652736,535305018333891538777762311789567662278836224,535305060858802810178000589454332598591422464,535305060863995107036535417082863094920642560,535479242895370465553985904331511734944661504,535479349228417831488720909007546061043007488,535827692033905209682037572300991369263972352,535827713301553142240691538761904333749485568,535827755836849007357999471683730262720512000,624458977183952593070908009590186480207134720,624464432338243442794917820628627118905884672,625030651560379769689526478930671850802380800,1070522903090838048886817308890332593928536064,1070522913719469718307609464492258579842072576,1070522913722065866736876878306523828006682624,1070566453909103500582674887782059874644393984,1070566459231207780580873207025818612094992384,1070588221346762474365009560526479025567170560,1070588226663674457504673052141707266688548864,1070588237297498423784000035372163748931305472,1070610036667783077555524623579135324557672448,1070610121717605620356001178908665197182844928,1070610121727990214073070834165726189841285120,1070958485790740931107971808663023469889323008,1070958698456835662977441818015092122086014976,1071655384067810419364075144601982738527944704,1071655426603106284481383077523808667498971136,1071655511673698014715998943367460525441024000,1248917954367905186141816019180372960414269440,1248928864676486885589835641257254237811769344,1250061303120759539379052957861343701604761600,2497835908735810372283632038360745920828538880,2497857729352973771179671282514508475623538688,2500122606241519078758105915722687403209523200]
  | 149 => [713798113496485404149487958845292036791205888,713798134732980823207533187764423520004603904,713798134758941039849607097677674504947499008,713798198546307946949964514174821909416378368,713798198551505314410900254720958392558419968,713798219803571285791548825378673881243451392,713798219808763582650083653007204377572671488,713798219819148176367153308264265370231111680,713885204486211599115539064326963875157114880,713885215114843268536331219928889861070651392,713885215117439416965598633743155109235261440,713885225777224867537599755116264073124118528,713885310827047410338076310445793945749291008,713885310837432004055145965702854938407731200,713928755304477050811396643218691155872972800,713928760626581330809594962462449893323571200,713928866959628696744329967138484219421917184,713950522742136024593731315963110306795749376,713950528059048007733394807578338547917127680,713950538692871974012721790808795030159884288,713950559960519906571375757269707994645397504,714146562619443257701935143929180182122856448,714146583876706596543519455133032153949929472,714146583881898893402054282761562650279149568,714146605201469794546056525507780578056863744,714146775301114880147009636166840323307208704,714146775321884067581148946680962308624089088,714233664255974161093650301712634743554572288,714233674900182721090046940200152218455769088,714233887566277452959516949552220870652461056,714277199131292108658319647201473045400125440,714277209765116074937646630431929527642882048,714277231032764007496300596892842492128395264,714277273568059872613608529814668421099421696,714843482158968381658157618700521918917771264,714843503447385501650950895675556868720164864,714843928779574965389890914379694173113548800,714930551909604276787496309678198522608877568,714930573177252209346150276139111487094390784,714930615712548074463458209060937416065417216,714930700783139804698074074904589274007470080,716237257466228613045849634631649477026381824,716237300001524478163157567553475405997408256,716237385072116208397773433397127263939461120,716237555213299668867005165084430979823566848,1070522903090838048886817308890332593928536064,1070522913719469718307609464492258579842072576,1070522913722065866736876878306523828006682624,1070566453909103500582674887782059874644393984,1070566459231207780580873207025818612094992384,1070588221346762474365009560526479025567170560,1070588226663674457504673052141707266688548864,1070588237297498423784000035372163748931305472,1070610036667783077555524623579135324557672448,1070610121717605620356001178908665197182844928,1070610121727990214073070834165726189841285120,1070958485790740931107971808663023469889323008,1070958698456835662977441818015092122086014976,1071655384067810419364075144601982738527944704,1071655426603106284481383077523808667498971136,1071655511673698014715998943367460525441024000,1248917954367905186141816019180372960414269440,1248928864676486885589835641257254237811769344,1250061303120759539379052957861343701604761600,2141045806181676097773634617780665187857072128,2141045827438939436615218928984517159684145152,2141045827444131733473753756613047656013365248,2141132907818207001165349775564119749288787968,2141132918462415561161746414051637224189984768,2141176442693524948730019121052958051134341120,2141176453327348915009346104283414533377097728,2141176474594996847568000070744327497862610944,2141220073335566155111049247158270649115344896,2141220243435211240712002357817330394365689856,2141220243455980428146141668331452379682570240,2141916971581481862215943617326046939778646016,2141917396913671325954883636030184244172029952,2143310768135620838728150289203965477055889408,2143310853206212568962766155047617334997942272,2143311023347396029431997886734921050882048000,2497835908735810372283632038360745920828538880,2497857729352973771179671282514508475623538688,2500122606241519078758105915722687403209523200,4995671817471620744567264076721491841657077760,4995715458705947542359342565029016951247077376,5000245212483038157516211831445374806419046400]
  | 150 => [1427596226992970808298975917690584073582411776,1427596269465961646415066375528847040009207808,1427596269517882079699214195355349009894998016,1427596397092615893899929028349643818832756736,1427596397103010628821800509441916785116839936,1427596439607142571583097650757347762486902784,1427596439617527165300167306014408755145342976,1427596439638296352734306616528530740462223360,1427770408972423198231078128653927750314229760,1427770430229686537072662439857779722141302784,1427770430234878833931197267486310218470522880,1427770451554449735075199510232528146248237056,1427770621654094820676152620891587891498582016,1427770621674864008110291931405709876815462400,1427857510608954101622793286437382311745945600,1427857521253162661619189924924899786647142400,1427857733919257393488659934276968438843834368,1427901045484272049187462631926220613591498752,1427901056118096015466789615156677095834255360,1427901077385743948025443581617590060319768576,1427901119921039813142751514539415989290795008,1428293125238886515403870287858360364245712896,1428293167753413193087038910266064307899858944,1428293167763797786804108565523125300558299136,1428293210402939589092113051015561156113727488,1428293550602229760294019272333680646614417408,1428293550643768135162297893361924617248178176,1428467328511948322187300603425269487109144576,1428467349800365442180093880400304436911538176,1428467775132554905919033899104441741304922112,1428554398262584217316639294402946090800250880,1428554419530232149875293260863859055285764096,1428554462065528014992601193785684984256790528,1428554547136119745227217059629336842198843392,1429686964317936763316315237401043837835542528,1429687006894771003301901791351113737440329728,1429687857559149930779781828759388346227097600,1429861103819208553574992619356397045217755136,1429861146354504418692300552278222974188781568,1429861231425096148926916418121874832130834432,1429861401566279609396148149809178548014940160,1432474514932457226091699269263298954052763648,1432474600003048956326315135106950811994816512,1432474770144232416795546866794254527878922240,1432475110426599337734010330168861959647133696,2141045806181676097773634617780665187857072128,2141045827438939436615218928984517159684145152,2141045827444131733473753756613047656013365248,2141132907818207001165349775564119749288787968,2141132918462415561161746414051637224189984768,2141176442693524948730019121052958051134341120,2141176453327348915009346104283414533377097728,2141176474594996847568000070744327497862610944,2141220073335566155111049247158270649115344896,2141220243435211240712002357817330394365689856,2141220243455980428146141668331452379682570240,2141916971581481862215943617326046939778646016,2141917396913671325954883636030184244172029952,2143310768135620838728150289203965477055889408,2143310853206212568962766155047617334997942272,2143311023347396029431997886734921050882048000,2497835908735810372283632038360745920828538880,2497857729352973771179671282514508475623538688,2500122606241519078758105915722687403209523200,4282091612363352195547269235561330375714144256,4282091654877878873230437857969034319368290304,4282091654888263466947507513226095312026730496,4282265815636414002330699551128239498577575936,4282265836924831122323492828103274448379969536,4282352885387049897460038242105916102268682240,4282352906654697830018692208566829066754195456,4282352949189993695136000141488654995725221888,4282440146671132310222098494316541298230689792,4282440486870422481424004715634660788731379712,4282440486911960856292283336662904759365140480,4283833943162963724431887234652093879557292032,4283834793827342651909767272060368488344059904,4286621536271241677456300578407930954111778816,4286621706412425137925532310095234669995884544,4286622046694792058863995773469842101764096000,4995671817471620744567264076721491841657077760,4995715458705947542359342565029016951247077376,5000245212483038157516211831445374806419046400,9991343634943241489134528153442983683314155520,9991430917411895084718685130058033902494154752,10000490424966076315032423662890749612838092800]
  | 151 => [2855192453985941616597951835381168147164823552,2855192538931923292830132751057694080018415616,2855192539035764159398428390710698019789996032,2855192794185231787799858056699287637665513472,2855192794206021257643601018883833570233679872,2855192879214285143166195301514695524973805568,2855192879235054330600334612028817510290685952,2855192879276592705468613233057061480924446720,2855540817944846396462156257307855500628459520,2855540860459373074145324879715559444282605568,2855540860469757667862394534972620436941045760,2855540903108899470150399020465056292496474112,2855541243308189641352305241783175782997164032,2855541243349728016220583862811419753630924800,2855715021217908203245586572874764623491891200,2855715042506325323238379849849799573294284800,2855715467838514786977319868553936877687668736,2855802090968544098374925263852441227182997504,2855802112236192030933579230313354191668510720,2855802154771487896050887163235180120639537152,2855802239842079626285503029078831978581590016,2856586250477773030807740575716720728491425792,2856586335506826386174077820532128615799717888,2856586335527595573608217131046250601116598272,2856586420805879178184226102031122312227454976,2856587101204459520588038544667361293228834816,2856587101287536270324595786723849234496356352,2856934657023896644374601206850538974218289152,2856934699600730884360187760800608873823076352,2856935550265109811838067798208883482609844224,2857108796525168434633278588805892181600501760,2857108839060464299750586521727718110571528192,2857108924131056029985202387571369968513581056,2857109094272239490454434119258673684397686784,2859373928635873526632630474802087675671085056,2859374013789542006603803582702227474880659456,2859375715118299861559563657518776692454195200,2859722207638417107149985238712794090435510272,2859722292709008837384601104556445948377563136,2859722462850192297853832836243749664261668864,2859722803132559218792296299618357096029880320,2864949029864914452183398538526597908105527296,2864949200006097912652630270213901623989633024,2864949540288464833591093733588509055757844480,2864950220853198675468020660337723919294267392,4282091612363352195547269235561330375714144256,4282091654877878873230437857969034319368290304,4282091654888263466947507513226095312026730496,4282265815636414002330699551128239498577575936,4282265836924831122323492828103274448379969536,4282352885387049897460038242105916102268682240,4282352906654697830018692208566829066754195456,4282352949189993695136000141488654995725221888,4282440146671132310222098494316541298230689792,4282440486870422481424004715634660788731379712,4282440486911960856292283336662904759365140480,4283833943162963724431887234652093879557292032,4283834793827342651909767272060368488344059904,4286621536271241677456300578407930954111778816,4286621706412425137925532310095234669995884544,4286622046694792058863995773469842101764096000,4995671817471620744567264076721491841657077760,4995715458705947542359342565029016951247077376,5000245212483038157516211831445374806419046400,8564183224726704391094538471122660751428288512,8564183309755757746460875715938068638736580608,8564183309776526933895015026452190624053460992,8564531631272828004661399102256478997155151872,8564531673849662244646985656206548896759939072,8564705770774099794920076484211832204537364480,8564705813309395660037384417133658133508390912,8564705898379987390272000282977309991450443776,8564880293342264620444196988633082596461379584,8564880973740844962848009431269321577462759424,8564880973823921712584566673325809518730280960,8567667886325927448863774469304187759114584064,8567669587654685303819534544120736976688119808,8573243072542483354912601156815861908223557632,8573243412824850275851064620190469339991769088,8573244093389584117727991546939684203528192000,9991343634943241489134528153442983683314155520,9991430917411895084718685130058033902494154752,10000490424966076315032423662890749612838092800,19982687269886482978269056306885967366628311040,19982861834823790169437370260116067804988309504,20000980849932152630064847325781499225676185600]
  | 152 => [5710384907971883233195903670762336294329647104,5710385077863846585660265502115388160036831232,5710385078071528318796856781421396039579992064,5710385588370463575599716113398575275331026944,5710385588412042515287202037767667140467359744,5710385758428570286332390603029391049947611136,5710385758470108661200669224057635020581371904,5710385758553185410937226466114122961848893440,5711081635889692792924312514615711001256919040,5711081720918746148290649759431118888565211136,5711081720939515335724789069945240873882091520,5711081806217798940300798040930112584992948224,5711082486616379282704610483566351565994328064,5711082486699456032441167725622839507261849600,5711430042435816406491173145749529246983782400,5711430085012650646476759699699599146588569600,5711430935677029573954639737107873755375337472,5711604181937088196749850527704882454365995008,5711604224472384061867158460626708383337021440,5711604309542975792101774326470360241279074304,5711604479684159252571006058157663957163180032,5713172500955546061615481151433441456982851584,5713172671013652772348155641064257231599435776,5713172671055191147216434262092501202233196544,5713172841611758356368452204062244624454909952,5713174202408919041176077089334722586457669632,5713174202575072540649191573447698468992712704,5713869314047793288749202413701077948436578304,5713869399201461768720375521601217747646152704,5713871100530219623676135596417766965219688448,5714217593050336869266557177611784363201003520,5714217678120928599501173043455436221143056384,5714217848262112059970404775142739937027162112,5714218188544478980908868238517347368795373568,5718747857271747053265260949604175351342170112,5718748027579084013207607165404454949761318912,5718751430236599723119127315037553384908390400,5719444415276834214299970477425588180871020544,5719444585418017674769202209112891896755126272,5719444925700384595707665672487499328523337728,5719445606265118437584592599236714192059760640,5729898059729828904366797077053195816211054592,5729898400012195825305260540427803247979266048,5729899080576929667182187467177018111515688960,5729900441706397350936041320675447838588534784,8564183224726704391094538471122660751428288512,8564183309755757746460875715938068638736580608,8564183309776526933895015026452190624053460992,8564531631272828004661399102256478997155151872,8564531673849662244646985656206548896759939072,8564705770774099794920076484211832204537364480,8564705813309395660037384417133658133508390912,8564705898379987390272000282977309991450443776,8564880293342264620444196988633082596461379584,8564880973740844962848009431269321577462759424,8564880973823921712584566673325809518730280960,8567667886325927448863774469304187759114584064,8567669587654685303819534544120736976688119808,8573243072542483354912601156815861908223557632,8573243412824850275851064620190469339991769088,8573244093389584117727991546939684203528192000,9991343634943241489134528153442983683314155520,9991430917411895084718685130058033902494154752,10000490424966076315032423662890749612838092800,17128366449453408782189076942245321502856577024,17128366619511515492921751431876137277473161216,17128366619553053867790030052904381248106921984,17129063262545656009322798204512957994310303744,17129063347699324489293971312413097793519878144,17129411541548199589840152968423664409074728960,17129411626618791320074768834267316267016781824,17129411796759974780544000565954619982900887552,17129760586684529240888393977266165192922759168,17129761947481689925696018862538643154925518848,17129761947647843425169133346651619037460561920,17135335772651854897727548938608375518229168128,17135339175309370607639069088241473953376239616,17146486145084966709825202313631723816447115264,17146486825649700551702129240380938679983538176,17146488186779168235455983093879368407056384000,19982687269886482978269056306885967366628311040,19982861834823790169437370260116067804988309504,20000980849932152630064847325781499225676185600,39965374539772965956538112613771934733256622080,39965723669647580338874740520232135609976619008]
  | 153 => [11420769815943766466391807341524672588659294208,11420770155727693171320531004230776320073662464,11420770156143056637593713562842792079159984128,11420771176740927151199432226797150550662053888,11420771176824085030574404075535334280934719488,11420771516857140572664781206058782099895222272,11420771516940217322401338448115270041162743808,11420771517106370821874452932228245923697786880,11422163271779385585848625029231422002513838080,11422163441837492296581299518862237777130422272,11422163441879030671449578139890481747764183040,11422163612435597880601596081860225169985896448,11422164973232758565409220967132703131988656128,11422164973398912064882335451245679014523699200,11422860084871632812982346291499058493967564800,11422860170025301292953519399399198293177139200,11422861871354059147909279474215747510750674944,11423208363874176393499701055409764908731990016,11423208448944768123734316921253416766674042880,11423208619085951584203548652940720482558148608,11423208959368318505142012116315327914326360064,11426345001911092123230962302866882913965703168,11426345342027305544696311282128514463198871552,11426345342110382294432868524185002404466393088,11426345683223516712736904408124489248909819904,11426348404817838082352154178669445172915339264,11426348405150145081298383146895396937985425408,11427738628095586577498404827402155896873156608,11427738798402923537440751043202435495292305408,11427742201060439247352271192835533930439376896,11428435186100673738533114355223568726402007040,11428435356241857199002346086910872442286112768,11428435696524224119940809550285479874054324224,11428436377088957961817736477034694737590747136,11437495714543494106530521899208350702684340224,11437496055158168026415214330808909899522637824,11438888830553668428599940954851176361742041088,11438889170836035349538404418225783793510252544,11438889851400769191415331344974998657046675456,11438891212530236875169185198473428384119521280,17128366449453408782189076942245321502856577024,17128366619511515492921751431876137277473161216,17128366619553053867790030052904381248106921984,17129063262545656009322798204512957994310303744,17129063347699324489293971312413097793519878144,17129411541548199589840152968423664409074728960,17129411626618791320074768834267316267016781824,17129411796759974780544000565954619982900887552,17129760586684529240888393977266165192922759168,17129761947481689925696018862538643154925518848,17129761947647843425169133346651619037460561920,17135335772651854897727548938608375518229168128,17135339175309370607639069088241473953376239616,17146486145084966709825202313631723816447115264,17146486825649700551702129240380938679983538176,17146488186779168235455983093879368407056384000,19982687269886482978269056306885967366628311040,19982861834823790169437370260116067804988309504,20000980849932152630064847325781499225676185600,34256732898906817564378153884490643005713154048,34256733239023030985843502863752274554946322432,34256733239106107735580060105808762496213843968,34258126525091312018645596409025915988620607488,34258126695398648978587942624826195587039756288,34258823083096399179680305936847328818149457920,34258823253237582640149537668534632534033563648,34258823593519949561088001131909239965801775104,34259521173369058481776787954532330385845518336,34259523894963379851392037725077286309851037696,34259523895295686850338266693303238074921123840,34270671545303709795455097877216751036458336256,39965374539772965956538112613771934733256622080,39965723669647580338874740520232135609976619008,79930749079545931913076225227543869466513244160,79931447339295160677749481040464271219953238016]
  | 154 => [22841539631887532932783614683049345177318588416,22841540311455386342641062008461552640147324928,22841540312286113275187427125685584158319968256,22841542353481854302398864453594301101324107776,22841542353648170061148808151070668561869438976,22841543033714281145329562412117564199790444544,22841543033880434644802676896230540082325487616,22841543034212741643748905864456491847395573760,22844326543558771171697250058462844005027676160,22844326883674984593162599037724475554260844544,22844326883758061342899156279780963495528366080,22844327224871195761203192163720450339971792896,22844329946465517130818441934265406263977312256,22844329946797824129764670902491358029047398400,22845720169743265625964692582998116987935129600,22845720340050602585907038798798396586354278400,22845723742708118295818558948431495021501349888,22846416727748352786999402110819529817463980032,22846416897889536247468633842506833533348085760,22846417238171903168407097305881440965116297216,22846417918736637010284024232630655828652720128,22852690003822184246461924605733765827931406336,22852690684054611089392622564257028926397743104,22852690684220764588865737048370004808932786176,22855477256191173154996809654804311793746313216,22855477596805847074881502086404870990584610816,22856870372201347477066228710447137452804014080,22856870712483714398004692173821744884572225536,22856871393048448239881619100570959748108648448,22856872754177915923635472954069389475181494272,34256732898906817564378153884490643005713154048,34256733239023030985843502863752274554946322432,34256733239106107735580060105808762496213843968,34258126525091312018645596409025915988620607488,34258126695398648978587942624826195587039756288,34258823083096399179680305936847328818149457920,34258823253237582640149537668534632534033563648,34258823593519949561088001131909239965801775104,34259521173369058481776787954532330385845518336,34259523894963379851392037725077286309851037696,34259523895295686850338266693303238074921123840,34270671545303709795455097877216751036458336256,39965374539772965956538112613771934733256622080,39965723669647580338874740520232135609976619008,68513465797813635128756307768981286011426308096,68513466478046061971687005727504549109892644864,68513466478212215471160120211617524992427687936,68516253050182624037291192818051831977241214976,68516253390797297957175885249652391174079512576,68517646166192798359360611873694657636298915840,68517646506475165280299075337069265068067127296,68517647187039899122176002263818479931603550208,79930749079545931913076225227543869466513244160,79931447339295160677749481040464271219953238016]
  | 155 => [45683080622910772685282124016923105280294649856,45688653087117542343394500116925688010055352320,45688653767349969186325198075448951108521689088,45688653767516122685798312559561926991056732160,45691440339486531251929385165996233975870259200,45691440680101205171814077597596793172708556800,45692833455496705573998804221639059634927960064,45692833795779072494937267685013667066696171520,45692834476343806336814194611762881930232594432,45692835837473274020568048465261311657305440256,68513465797813635128756307768981286011426308096,68513466478046061971687005727504549109892644864,68513466478212215471160120211617524992427687936,68516253050182624037291192818051831977241214976,68516253390797297957175885249652391174079512576,68517646166192798359360611873694657636298915840,68517646506475165280299075337069265068067127296,68517647187039899122176002263818479931603550208,79930749079545931913076225227543869466513244160,79931447339295160677749481040464271219953238016]
  | j => fallback j

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def rows : List Row := [
  ⟨68719476736,281612449218560,36,[]⟩,
  ⟨4722366482938364690432,19352260152642815299420160,72,[0]⟩,
  ⟨324518553663149093266094385266688,1329877191348557754886048559409397760,108,[1]⟩,
  ⟨4096,16785408,12,[]⟩,
  ⟨281474976714752,1153484591999221760,48,[3]⟩,
  ⟨19342813114115541772013568,79266857585224971466424975360,84,[4]⟩,
  ⟨1329227995804258686017922602052358144,5447176975763692564013254899340893224960,120,[5]⟩,
  ⟨4096,68753039360,12,[]⟩,
  ⟨1152921504606851072,4724672888828812328960,60,[7]⟩,
  ⟨79228162515417259098150801408,324677048669081483126476699074560,96,[8]⟩,
  ⟨45671926166590716193865151022383844364247891968,2788954279284011646545818282510772261093376,155,[]⟩,
  ⟨22835963083295358096932575511191922182123945984,8711228593176024664662389950253266213273600,154,[]⟩,
  ⟨71362384635297994052914298472474756819137331200,1428293380419507924956508919618132960096550912,151,[10,11]⟩,
  ⟨25690458468707277859049147450090912454889439232,2482700149055167029428781135822180870782976,151,[11]⟩,
  ⟨5708990770823839524233143877797980545530986496,2858676775136644253955609886075111840547864576,152,[]⟩,
  ⟨77784999252474813517676585334997484932859691008,357029788961911101115803917954781973693071360,149,[12,13,14]⟩,
  ⟨6422614617176819464762286862522728113722359808,357334596892080531744451235759388980068483072,149,[14]⟩,
  ⟨24263210776001317977990861480641417318506692608,714669193784161063488902471518777960136966144,150,[11]⟩,
  ⟨79390652906769018383867157050628166961290280960,89246558204736305248120151501257676840501248,147,[15,16,17]⟩,
  ⟨24441616737589562963123147226822604210554535936,89333649223020132936112808939847245017120768,147,[17]⟩,
  ⟨26047270391883767829313718942453286238985125888,310337518631895878678597641977772608847872,148,[13]⟩,
  ⟨79792066320342569600414799979535837468397928448,22317084069054811327445451869033327501508608,145,[18,19,20]⟩,
  ⟨44601490397061246283071436545296723011960832,76223250190290215815795912064716079366144,145,[]⟩,
  ⟨5444517870735015415413993718908291383296,10891694846498707979427248618249184608256,132,[]⟩,
  ⟨5444517870814243577929410978006442184704,10891694197461600662573795051937143455744,132,[9]⟩,
  ⟨74216880020709913815030870411373747091902824448,2856238311695288808926431343638255789544570880,152,[10,11]⟩,
  ⟨75644127713415873696089156380823242228285571072,713972465637890441984961212010061414724009984,150,[11,14,25]⟩,
  ⟨78855435022004283428470299812084606285146750976,178536672552438490619563614952266620012068864,148,[13,17,26]⟩,
  ⟨79658261849151385861565585669899947299362045952,44628723620238887639475489744347746711633920,146,[16,20,27]⟩,
  ⟨79658267293669581194362826748404191400189497344,66934918653552228936090113625943257630375936,132,[2,9,28]⟩,
  ⟨6511817597970941957328429735613321559746281472,76223250190290215815795912064716079366144,146,[16]⟩,
  ⟨79903575492182646044723978335421245978807635968,0,144,[2,6,19,21,22,23,24,29,30]⟩,
  ⟨22835963083295358096932575511191922182123945984,1395838269109689577126762639685113203392512,154,[]⟩,
  ⟨11150372599265311570767859136324180752990208,5576547761407338485466751292543582519427072,143,[]⟩,
  ⟨68519039622485339602368494392712090727124828160,1742926449522546282973888852241399314120704,155,[11,32,33]⟩,
  ⟨71373535007897259364485066331611080999890321408,1428293040220217753754602698300013469595860992,151,[10,11,34]⟩,
  ⟨34359738368,288300762075758592,35,[]⟩,
  ⟨9671406556917067757387776,39618918141002248030882103296,83,[36]⟩,
  ⟨664613997902129343008820597897560064,2722591323496092351281904507008220921856,119,[37]⟩,
  ⟨22835963083295358096932575511191922182123945984,6272254977500447437460378620949891360227328,154,[]⟩,
  ⟨22835963083295358096932575511191922182123945984,6272935293004040104715579200700931094085632,154,[]⟩,
  ⟨22835963083295358096932575511191922182123945984,9059677736903065651248885548263396861804544,154,[]⟩,
  ⟨11417981541647679048466287755595961091061972992,6272935376080789841272821257188872361607168,153,[]⟩,
  ⟨85646011935621472172970055369114852961615347712,2855192453923634054295533903838802191214182400,155,[14,33,38,39,40,41,42]⟩,
  ⟨22835963083295358096932575511191922182123945984,6272425035607158170134868251765665976811520,154,[]⟩,
  ⟨11417981541647679048466287755595961091061972992,6273105434187500573947310888004646978191360,153,[]⟩,
  ⟨85646011935621472172970055369114852961615347712,2855192794122924225497440125156921681714872320,155,[14,33,38,40,41,44,45]⟩,
  ⟨45671926166590716193865151022383844364247891968,2787593648276826312035417123008692793376768,155,[]⟩,
  ⟨45671926167255330191767280365392664962145452032,11420769815528382717709021131242232882321686528,155,[38]⟩,
  ⟨74216880021374527812932999754382567689800384512,2856586250415465468505322644174354772540784640,152,[10,40,41,47,48]⟩,
  ⟨74216880020709913815030870411373747091902824448,2856586760839015849913017839236265920193101824,152,[10,41]⟩,
  ⟨576460752303423488,2361471542179718496256,59,[]⟩,
  ⟨39614081257708629549075398656,162279088705545207934493095100416,95,[51]⟩,
  ⟨2722258935407121788964705489003221090304,2788954611591010592774786508462537331179520,131,[52]⟩,
  ⟨22835965805554293504054364475897411185345036288,6273616356198380400985958288843442235637760,154,[53]⟩,
  ⟨11417981541647679048466287755595961091061972992,2860768320746462177089566139127935174493339648,153,[]⟩,
  ⟨11417981541647679048466287755595961091061972992,5717353550273288507911219772150223681095729152,153,[]⟩,
  ⟨79937023887056568055858700456022361419305451520,8564183224705935203660399160608538766111408128,155,[33,38,40,41,45,54,55,56]⟩,
  ⟨89927757735998287223266702242168827373984677888,713841712138401071380375410317155757788758016,150,[12,13,14,35,43,46,49,50,56,57]⟩,
  ⟨90284569659174777193531273734531201158080364544,178536630027527219219325337287501683699482624,148,[13,17,26,58]⟩,
  ⟨2722258935407121788964705489003221090304,5576547761407338485466751292543582519427072,131,[52]⟩,
  ⟨713623846352979940529142984724747568191373312,1143391288150218354544871602796670161518592,149,[]⟩,
  ⟨713623846352979940529142984724747568191373312,358031495179534613717624226955409241365544960,149,[]⟩,
  ⟨6422614617176819464762286862522728113722359808,11776285432861933873423914413924619462880788480,152,[61,62]⟩,
  ⟨5708990770823839524233143877797980545530986496,11420159348795973054632453353083524407615291392,152,[]⟩,
  ⟨1427247692705959881058285969449495136382746624,2526256307597937728356575971164936189509632,150,[]⟩,
  ⟨30685825393178137442753148343164145432229052416,46034411957968822782645115305836126940489056256,154,[63,64,65]⟩,
  ⟨22835963083295358096932575511191922182123945984,9756576024357147624421876744283658158866432,154,[]⟩,
  ⟨2361183241469182345216,9672587436768126960664576,71,[36]⟩,
  ⟨162259276831574546633047192633344,664695147337913171699683717531303936,107,[68]⟩,
  ⟨11150372599427570847599433682957227945623552,5576547429100339539237783066591817449340928,143,[69]⟩,
  ⟨713623846352979940529142984724747568191373312,794984695295933060870791812203957471674368,149,[]⟩,
  ⟨13558853080706618870053716709770203795636092928,23195660941241281436881384366485516281408651264,153,[62,65,71]⟩,
  ⟨12131605388000658988995430740320708659253346304,366568499200847117888993369106657442254553088,153,[62]⟩,
  ⟨87786886196939509660956104862541217682243452928,356909924513740091117653427134905622328246272,155,[33,38,53,60,64,66,67,70,72,73]⟩,
  ⟨87073259628327432054028341338564348097998094336,713972295538245356384008101351001669473665024,150,[11,14,25,43]⟩,
  ⟨5708990770823839524233143877797980545530986496,11419723957507497713868451965273315460188733440,152,[]⟩,
  ⟨28544953854119197621165719388989902727654932480,45677937594884741492760694998198733981471473664,154,[64,76]⟩,
  ⟨11417981541647679048466287755595961091061972992,22839099550941860116984933300792272647670988800,153,[]⟩,
  ⟨11417981541647679048466287755595961091061972992,10105025168084188611008372342293788807397376,153,[]⟩,
  ⟨85646014657880569839368675908366974977669332992,435646500250531467848985341164521252716544,155,[11,33,38,60,64,70,77,78,79]⟩,
  ⟨25690458468707277859049147450090912454889439232,2526256292021047152752093085573447201849344,151,[11]⟩,
  ⟨90641381582351429423072676801440207955008946176,356899077997717595628526049183702245728845824,149,[12,14,17,26,75,80,81]⟩,
  ⟨89214133889645469542014390831990712818626199552,357073260034285251004511364060881382082084864,149,[12,14,80,81]⟩,
  ⟨1427247692705959881058285969449495136382746624,3568467680908626743632301419221747971605397504,150,[]⟩,
  ⟨7136238463529799405291429847247475681913733120,12133086467002682373657655078299555430393708544,152,[84]⟩,
  ⟨1427247692705959881058285969449495136382746624,716062990359069227435248453910818482731089920,150,[]⟩,
  ⟨29972201546825157502224005358439397864037679104,46391212992093994392303251487325471419014316032,154,[64,85,86]⟩,
  ⟨1427247692705959881058285969449495136382746624,358989836668215936082541749783032419405791232,150,[]⟩,
  ⟨12845229234353638929524573725045456227444719616,23909273919815783246221280834426678004844331008,153,[84,86,88]⟩,
  ⟨12845229234353638929524573725045456227444719616,723380422377337088153564861469031226350239744,153,[84]⟩,
  ⟨87073262350586529720426961877816470114052079616,1070522903088241900457549895076067345763926016,155,[33,38,53,60,64,67,70,87,89,90]⟩,
  ⟨91176599467116164378469534039983768631152476160,89241103053041603953377754277082286306361344,147,[16,17,20,27,59,74,82,83,91]⟩,
  ⟨91221200957513225624752605476529065354164436992,22317078753440902402415667160937710462435328,145,[18,19,20,92]⟩,
  ⟨26091871882280829075596790378998582961997086720,38111625095145107907897956032358039683072,145,[20]⟩,
  ⟨16777216,68753039360,24,[]⟩,
  ⟨1152921504623624192,4724672888828812328960,60,[95]⟩,
  ⟨79228162515417259098167574528,324677048669081483126476699074560,96,[96]⟩,
  ⟨5444517870814243577929410978006458957824,10891694197461600662573795051937143455744,132,[97]⟩,
  ⟨79658267293669581115134664232986932302038695936,66934918653552228936090113625943257630375936,132,[2,28]⟩,
  ⟨91332710128024074073257525146396551262538563584,0,144,[2,19,21,22,23,30,93,94,98,99]⟩,
  ⟨5708990770823839524233143877797980545530986496,11419549775470930058492466650396136323835494400,152,[]⟩,
  ⟨5708990770823839524233143877797980545530986496,11420246461081904814879099976983026940277424128,152,[]⟩,
  ⟨29972201546825157502224005358439397864037679104,46391300146915222017667206044146799880647475200,154,[86,101,102]⟩,
  ⟨1427247692705959881058285969449495136382746624,2286782576300436709089743205593340323037184,150,[]⟩,
  ⟨12845229234353638929524573725045456227444719616,23552570865723867746847828827849238925761576960,153,[86,104]⟩,
  ⟨87073262350586529720426961877816470114052079616,713819891531622266201405821420454195652198400,155,[33,38,53,60,67,70,90,102,103,105]⟩,
  ⟨2854495385411919762116571938898990272765493248,7136935361817253487264602838443495943210795008,151,[]⟩,
  ⟨31399449239531117383282291327888893000420425728,47104923993268201958196349028871547448838848512,154,[101,102,107]⟩,
  ⟨14272476927059598810582859694494951363827466240,24266172934005364747315310156599110860787417088,153,[107]⟩,
  ⟨11417981541647679048466287755595961091061972992,9930800596220668117715124543288723483131904,153,[]⟩,
  ⟨88500510043292489601485247847265965250434826240,1427421959813119266668887150170326130678038528,155,[33,38,53,60,67,70,102,108,109,110]⟩,
  ⟨90998193505527919393337248293802581739104632832,178482206111275504765290336182695068941942784,148,[13,15,16,17,26,58,74,106,111]⟩,
  ⟨91087396486322041885903391166893175185128554496,44639602024752539820246748315594329216253952,146,[16,20,27,112]⟩,
  ⟨178405961588244985132285746181186892047843328,283125563102187080928510903839713394688000,147,[]⟩,
  ⟨178405961588244985132285746181186892047843328,89507873794883653429406056738852310341386240,147,[]⟩,
  ⟨1605653654294204866190571715630682028430589952,2944068635956548100848270896484295411574505472,150,[114,115]⟩,
  ⟨356811923176489970264571492362373784095686656,631564076899484432089143992791234047377408,148,[]⟩,
  ⟨7671456348294534360688287085791036358057263104,11508600267233270328153571119462172280976572416,152,[104,116,117]⟩,
  ⟨6065802694000329494497715370160354329626673152,11420094014585418457091369505880295380365606912,152,[117]⟩,
  ⟨3032901347000164747248857685080177164813336576,5799239099049143139759046237682604383500500992,151,[115]⟩,
  ⟨33361914817001812219737434535881948812946702336,45766726792324582346799167528488088269597179904,154,[118,119,120]⟩,
  ⟨178405961588244985132285746181186892047843328,196023914888615757509990956191535222226944,147,[]⟩,
  ⟨3389713270176654717513429177442550948909023232,5798912513051384991712638384624519616206471168,151,[115,117,122]⟩,
  ⟨1427247692705959881058285969449495136382746624,2855039837198993263658113338270881101903822848,150,[]⟩,
  ⟨16234942504530293647038002902488007176353742848,22927975775597041001035436589137477610516774912,153,[120,123,124]⟩,
  ⟨12845229234353638929524573725045456227444719616,9778354095840087686083532719159291324399616,153,[124]⟩,
  ⟨90462975620763184437940391055259021062961102848,89224758869499655271705649786866951436369920,155,[33,38,53,60,67,70,119,121,125,126]⟩,
  ⟨7849862309882779345820572831972223250105106432,11776274543841769293968688068822773135285682176,152,[62,65]⟩,
  ⟨30685825393178137442753148343164145432229052416,46034401068933081312614284477848689123906289664,154,[64,65,128]⟩,
  ⟨13558853080706618870053716709770203795636092928,23195650073473187899409207504958991429311397888,153,[62,65,88]⟩,
  ⟨87786886196939509660956104862541217682243452928,356899056745646553645476565608380770230992896,155,[33,38,53,60,64,67,70,73,129,130]⟩,
  ⟨91176599467116164378469534039983768631152476160,89230214017300133922546926289644469723594752,147,[16,17,20,27,59,82,83,91,131]⟩,
  ⟨90819787543939674408204962547621394847056789504,89246536937088372689466185040344712354988032,147,[15,16,17,82,83,91,131]⟩,
  ⟨356811923176489970264571492362373784095686656,892116920227156685908075354805436992901349376,148,[]⟩,
  ⟨1784059615882449851322857461811868920478433280,3033271616750670593414413769574888857598427136,150,[134]⟩,
  ⟨356811923176489970264571492362373784095686656,179015747589767306858812113477704620682772480,148,[]⟩,
  ⟨7493050386706289375556001339609849466009419776,11597803248023498598075812871831367854753579008,152,[104,124,135,136]⟩,
  ⟨6065802694000329494497715370160354329626673152,11598478198098286279518092475365208767001001984,152,[136]⟩,
  ⟨3211307308588409732381143431261364056861179904,5888442079843265632325189110773197829524422656,151,[134]⟩,
  ⟨33183508855413567234605148789700761920898859008,45855929773114810616721409280857283843374186496,154,[137,138,139]⟩,
  ⟨356811923176489970264571492362373784095686656,89747459167053984020635437445758104851447808,148,[]⟩,
  ⟨3211307308588409732381143431261364056861179904,5977318479953945811555320208606669501211082752,151,[134,136,141]⟩,
  ⟨16056536542942048661905717156306820284305899520,23106381742499601820878118413119627495521386496,153,[124,139,142]⟩,
  ⟨90284569659174939452808105309077834170913259520,267630725772060475114387473769016836440981504,155,[33,38,53,60,67,70,126,138,140,143]⟩,
  ⟨91310403938307348117318748349619658800188358656,22306192374857349726782878073981390358052864,145,[18,19,20,28,30,113,127,132,133,144]⟩,
  ⟨79658267293669256675809163599310925305804230656,66934918653552228936090113625943257630375936,132,[9,28]⟩,
  ⟨91332710129352977550508120683321207770188877824,0,144,[6,19,21,22,23,24,30,145,146]⟩,
  ⟨4096,68753047552,12,[]⟩,
  ⟨356811923176489970264571492362373784095686656,397492347647966530435395906101978735837184,148,[]⟩,
  ⟨713623846352979940529142984724747568191373312,1263128153798968864178287985582468094754816,149,[]⟩,
  ⟨6779426540353309435026858354885101897818046464,11597830470620640718440692183242758140704325632,152,[136,149,150]⟩,
  ⟨32469885009060587294076005804976014352707485696,45855956995711952737086288592268674129324933120,154,[138,139,151]⟩,
  ⟨3924931154941389672910286415986111625052553216,5888153605474496852030590276392543292516990976,151,[61,136,149]⟩,
  ⟨15342912696589068721376574171582072716114526208,23017216868020152861353388480905501286827294720,153,[139,150,153]⟩,
  ⟨12131605388000658988995430740320708659253346304,9800132175111473035547430136830668983762944,153,[150]⟩,
  ⟨89570945812821959512278962324353086602721886208,178465851292611515589657541554890627746889728,155,[33,38,53,60,67,70,138,152,154,155]⟩,
  ⟨1427247692705959881058285969449495136382746624,2308560647783376770751399180468973488570368,150,[]⟩,
  ⟨12845229234353638929524573725045456227444719616,23552592643795350686909490483824114558927110144,153,[86,157]⟩,
  ⟨87073262350586529720426961877816470114052079616,713841669603105206263067477395329828817731584,155,[33,38,53,60,67,70,90,102,103,158]⟩,
  ⟨90998193505527919393337248293802581739104632832,178449538998858797814263024591851122864422912,148,[13,15,16,17,26,58,82,111,159]⟩,
  ⟨90284569659174939452808105309077834170913259520,178536630017142625502255682030440691041042432,148,[13,17,26,58,111,159]⟩,
  ⟨713623846352979940529142984724747568191373312,179494918334107968041270874891516209702895616,149,[]⟩,
  ⟨713623846352979940529142984724747568191373312,1784233840454313371816150709610873985802698752,149,[]⟩,
  ⟨6422614617176819464762286862522728113722359808,11954636959907891623110640417213339002422165504,152,[62,162,163]⟩,
  ⟨6422614617176819464762286862522728113722359808,361690211188668544076782430734515613175119872,152,[62]⟩,
  ⟨2854495385411919762116571938898990272765493248,5710079674397986527316226676541762203807645696,151,[]⟩,
  ⟨32113073085884097323811434312613640568611799040,46212763484999203641756236826239254991042772992,154,[164,165,166]⟩,
  ⟨3568119231764899702645714923623737840956866560,6066554122537082656859658367137215531779620864,151,[61,62]⟩,
  ⟨14986100773412578751112002679219698932018839552,23195617385082738666182456571650173526089924608,153,[62,166,168]⟩,
  ⟨89214133889645469542014390831990712818626199552,535272340579862420259605775525471489464729600,155,[33,38,53,60,67,70,73,165,167,169]⟩,
  ⟨91265802447910286871035676913074362077176397824,44617829267585434468981170141681689007489024,146,[16,18,19,20,27,92,156,160,161,170]⟩,
  ⟨91265807892428157606051092327068080985467781120,44612387408170691023397501955576901276794880,132,[171]⟩,
  ⟨91332710129353301989833621316997214766423347200,0,144,[2,6,19,21,22,23,30,99,172]⟩,
  ⟨1329227995804258686017922602052358144,10891694846498707979427248618249184608256,120,[5]⟩,
  ⟨281474976714752,1153484729438175232,48,[3,7,148]⟩,
  ⟨4722366764413341405184,19352262458485824513114112,72,[0,4,175]⟩,
  ⟨79228167237784023511492202496,324677087354707710794610289672192,96,[1,8,176]⟩,
  ⟨1329228075032425923801664638567845888,10891695495535815296280702184561225760768,120,[5,9,177]⟩,
  ⟨91087396486322041885903391166893175185128554496,44623279102368152624060075750628838420250624,146,[16,27,160]⟩,
  ⟨91332704684835431334046368418420754956282761216,0,144,[2,6,19,21,22,30,174,178,179]⟩,
  ⟨44601490397061246283071436545296723011960832,65336872904811754816713732241020057288704,145,[]⟩,
  ⟨44601490397061246283071436545296723011960832,89213869829863962596973701078031262606688256,145,[]⟩,
  ⟨401413413573551216547642928907670507107647488,713710969272735667055116591854706583096262656,148,[22,181,182]⟩,
  ⟨401413413573551216547642928907670507107647488,713754514781877580899112920574001367184572416,148,[22]⟩,
  ⟨178405961588244985132285746181186892047843328,356877257390938790449556460287000683592286208,147,[]⟩,
  ⟨2007067067867756082738214644538352535538237440,2854843877090942668220466367418826332385050624,150,[183,184,185]⟩,
  ⟨1605653654294204866190571715630682028430589952,2855018059127510323596451682296005468738289664,150,[185]⟩,
  ⟨758225336750041186812214421270044291203334144,1427509029563755161798225841148002734369144832,149,[22]⟩,
  ⟨8429681685044575547500501507061080649260597248,11419375508363770672881865469675305329540202496,152,[186,187,188]⟩,
  ⟨6467216107573880711045358299068024836734320640,11420072236510041294385806729184021874953158656,152,[188]⟩,
  ⟨3255908798985470978664214867806660779873140736,5710036118255020647192903364592010937476579328,151,[184]⟩,
  ⟨34120140153751853406549648957151993104150036480,45677502033455082691527461878701221318160809984,154,[189,190,191]⟩,
  ⟨223007451985306231415357182726483615059804160,356855484636367833527558295927353291548131328,147,[22]⟩,
  ⟨936631298338286171944500167451231183251177472,1427421938545471334110233183709413166192525312,149,[22,114,185,193]⟩,
  ⟨4147938606926695904325643598712595240112357376,5709687754181885336440932734837652664770101248,151,[184,188,194]⟩,
  ⟨16993167841280334833850217323758051467557076992,22838751016727541345763730939350610659080404992,153,[187,191,195]⟩,
  ⟨13023635195941883914656859471226643119492562944,9756576024357147624421876744283658158866432,153,[187]⟩,
  ⟨91221200957513225624752605476529065354164436992,0,155,[33,38,53,60,67,70,190,192,196,197]⟩,
  ⟨79658261849151385861565585669899947299362045952,38122258919111387234881186488840282439680,146,[16,20,27]⟩,
  ⟨79858974001785584798440906898875949255795675136,0,144,[2,6,19,23,24,29,30,178,199]⟩,
  ⟨90284569659174939452808105309077834170913259520,152446500380580431631591824129432158732288,148,[13,17,26,58,106,111]⟩,
  ⟨91154304167765057083929498086233286972526301184,0,144,[2,6,22,23,24,29,30,94,178,201]⟩,
  ⟨89214133889645469542014390831990712818626199552,304893000761160863263183648258864317464576,149,[12,13,14,80]⟩,
  ⟨89258735380042530788297462268536009541638160384,32667107224410092492483962313449748299776,145,[203]⟩,
  ⟨68719480832,281612482772992,36,[3]⟩,
  ⟨1152921573326327808,4724673451778765750272,60,[0,7,205]⟩,
  ⟨19342814267037115098337280,79266867029957937205715402752,84,[4,8,206]⟩,
  ⟨324518573005963360303140764127232,1329877349804882783414723746497298432,108,[1,5,207]⟩,
  ⟨5444518195332816583891618359642599460864,22311639551184076312030037875314419210125312,132,[2,9,208]⟩,
  ⟨90975898206176812098797212340052100080478457856,0,144,[2,6,19,22,23,24,30,178,204,209]⟩,
  ⟨87073262350586367461150130303269837101219184640,544451787073501541541399371890829138329600,150,[11,14,25,43,46,49,57]⟩,
  ⟨87162465331380489953716273176360430547243106304,76223250190290215815795912064716079366144,146,[211]⟩,
  ⟨90619086283000159869255809273143093283549876224,0,144,[2,6,19,22,23,24,94,178,209,212]⟩,
  ⟨68519039623149953600270623735720911325022388224,1742586167155625344510425477633967545909248,155,[11,32,33,38]⟩,
  ⟨68519039622485339602368494392712090727124828160,1742926283369046809859404739265516779077632,155,[11,32,33]⟩,
  ⟨57101058080837660553902206637116129636062855168,5711778363973655852125835842582061590719234048,153,[10,33]⟩,
  ⟨68519039623150115859547455310267544337855283200,11420421025936135256310856688156639437369901056,155,[11,32,33,38,44,70]⟩,
  ⟨82791516550209714670130315004762495701682749440,1088903574147003083082798743781658276659200,151,[10,11,34,214,215,216,217]⟩,
  ⟨82969922511797959655262600750943682593730592768,89333649223020132936112808939847245017120768,147,[218]⟩,
  ⟨89905459714388406780881708898259489724970307584,0,144,[2,6,22,23,24,30,94,178,209,219]⟩,
  ⟨74228030393973793124503767613518891870553374720,2439144006089286906105469186070914539716608,152,[10,11,34,48]⟩,
  ⟨74584842317150283094768339105881265654649061376,178667298446040265872225617879694490034241536,148,[221]⟩,
  ⟨74629443807547344341051410542426562377661022208,32667107224410092492483962313449748299776,145,[222]⟩,
  ⟨77060230480034605592080303598667400484692692992,0,144,[2,6,19,22,23,24,30,178,209,223]⟩,
  ⟨57101058080837660553902206637116129636062855168,4355614296588012332331194975126633106636800,153,[10,33]⟩,
  ⟨57814681927190640494431349621840877204254228480,357334596892080531744451235759388980068483072,149,[225]⟩,
  ⟨57903884907984762986997492494931470650278150144,76223250190290215815795912064716079366144,146,[226]⟩,
  ⟨85623716635605750880527890072355550705091612672,0,144,[2,6,19,22,23,24,94,178,209,227]⟩,
  ⟨45671926166590716193865151022383844364247891968,17422457186352049329324779900506532426547200,155,[]⟩,
  ⟨48526421552002635955981722961282834637013385216,1429338387568322126977804943037555920273932288,151,[229]⟩,
  ⟨48883233475179125926246294453645208421109071872,178667298446040265872225617879694490034241536,148,[230]⟩,
  ⟨48927834965576187172529365890190505144121032704,32667107224410092492483962313449748299776,145,[231]⟩,
  ⟨12845229234353638929524573725045456227444719616,714669193784161063488902471518777960136966144,150,[56]⟩,
  ⟨13023635195941883914656859471226643119492562944,89333649223020132936112808939847245017120768,147,[233]⟩,
  ⟨68485593950534966996257690579825284887745662976,0,144,[2,6,22,23,24,30,178,209,232,234]⟩,
  ⟨34231649325591929850858827313037401614559744000,0,144,[2,6,19,22,23,24,30,94,178,209]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def roots : List (ℕ × ℕ) := [(31,79903575492182646044723978335421245978807635968),(100,91332710128024074073257525146396551262538563584),(147,91332710129352977550508120683321207770188877824),(173,91332710129353301989833621316997214766423347200),(180,91332704684835431334046368418420754956282761216),(198,91221200957513225624752605476529065354164436992),(200,79858974001785584798440906898875949255795675136),(202,91154304167765057083929498086233286972526301184),(210,90975898206176812098797212340052100080478457856),(213,90619086283000159869255809273143093283549876224),(220,89905459714388406780881708898259489724970307584),(224,77060230480034605592080303598667400484692692992),(228,85623716635605750880527890072355550705091612672),(235,68485593950534966996257690579825284887745662976),(236,34231649325591929850858827313037401614559744000)]

end FelixCubeNet.Cert

namespace FelixCubeNet.Cert

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem tableAt12 : ∀ m ∈ wideOpts 12, m ∈ table wideOpts 12 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem tableAt24 : ∀ m ∈ wideOpts 24, m ∈ table wideOpts 24 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem tableAt35 : ∀ m ∈ wideOpts 35, m ∈ table wideOpts 35 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem tableAt36 : ∀ m ∈ wideOpts 36, m ∈ table wideOpts 36 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem tableAt48 : ∀ m ∈ wideOpts 48, m ∈ table wideOpts 48 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem tableAt59 : ∀ m ∈ wideOpts 59, m ∈ table wideOpts 59 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem tableAt60 : ∀ m ∈ wideOpts 60, m ∈ table wideOpts 60 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem tableAt71 : ∀ m ∈ wideOpts 71, m ∈ table wideOpts 71 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem tableAt72 : ∀ m ∈ wideOpts 72, m ∈ table wideOpts 72 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem tableAt83 : ∀ m ∈ wideOpts 83, m ∈ table wideOpts 83 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem tableAt84 : ∀ m ∈ wideOpts 84, m ∈ table wideOpts 84 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem tableAt95 : ∀ m ∈ wideOpts 95, m ∈ table wideOpts 95 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem tableAt96 : ∀ m ∈ wideOpts 96, m ∈ table wideOpts 96 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem tableAt107 : ∀ m ∈ wideOpts 107, m ∈ table wideOpts 107 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem tableAt108 : ∀ m ∈ wideOpts 108, m ∈ table wideOpts 108 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem tableAt119 : ∀ m ∈ wideOpts 119, m ∈ table wideOpts 119 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem tableAt120 : ∀ m ∈ wideOpts 120, m ∈ table wideOpts 120 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem tableAt131 : ∀ m ∈ wideOpts 131, m ∈ table wideOpts 131 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem tableAt132 : ∀ m ∈ wideOpts 132, m ∈ table wideOpts 132 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem tableAt143 : ∀ m ∈ wideOpts 143, m ∈ table wideOpts 143 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem tableAt144 : ∀ m ∈ wideOpts 144, m ∈ table wideOpts 144 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem tableAt145 : ∀ m ∈ wideOpts 145, m ∈ table wideOpts 145 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem tableAt146 : ∀ m ∈ wideOpts 146, m ∈ table wideOpts 146 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem tableAt147 : ∀ m ∈ wideOpts 147, m ∈ table wideOpts 147 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem tableAt148 : ∀ m ∈ wideOpts 148, m ∈ table wideOpts 148 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem tableAt149 : ∀ m ∈ wideOpts 149, m ∈ table wideOpts 149 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem tableAt150 : ∀ m ∈ wideOpts 150, m ∈ table wideOpts 150 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem tableAt151 : ∀ m ∈ wideOpts 151, m ∈ table wideOpts 151 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem tableAt152 : ∀ m ∈ wideOpts 152, m ∈ table wideOpts 152 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem tableAt153 : ∀ m ∈ wideOpts 153, m ∈ table wideOpts 153 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem tableAt154 : ∀ m ∈ wideOpts 154, m ∈ table wideOpts 154 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem tableAt155 : ∀ m ∈ wideOpts 155, m ∈ table wideOpts 155 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem table_covers (j m : ℕ) (h : m ∈ wideOpts j) : m ∈ table wideOpts j := by
  unfold table
  split
  · exact tableAt12 m h
  · exact tableAt24 m h
  · exact tableAt35 m h
  · exact tableAt36 m h
  · exact tableAt48 m h
  · exact tableAt59 m h
  · exact tableAt60 m h
  · exact tableAt71 m h
  · exact tableAt72 m h
  · exact tableAt83 m h
  · exact tableAt84 m h
  · exact tableAt95 m h
  · exact tableAt96 m h
  · exact tableAt107 m h
  · exact tableAt108 m h
  · exact tableAt119 m h
  · exact tableAt120 m h
  · exact tableAt131 m h
  · exact tableAt132 m h
  · exact tableAt143 m h
  · exact tableAt144 m h
  · exact tableAt145 m h
  · exact tableAt146 m h
  · exact tableAt147 m h
  · exact tableAt148 m h
  · exact tableAt149 m h
  · exact tableAt150 m h
  · exact tableAt151 m h
  · exact tableAt152 m h
  · exact tableAt153 m h
  · exact tableAt154 m h
  · exact tableAt155 m h
  · exact h

end FelixCubeNet.Cert

namespace FelixCubeNet.Cert
open FelixCubeNet.Replay
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed_check : checkRoots (table wideOpts) rows roots = true := by
  decide +kernel
end FelixCubeNet.Cert

namespace FelixCubeNet.Replay

/-- Every listed root lies on the board, and each possible hole is omitted by some root. -/
def rootCover (board first count : ℕ) (roots : List (ℕ × ℕ)) : Bool :=
  (roots.all fun r => subsetMask r.2 board) &&
    (List.range count).all fun i => roots.any fun r => !r.2.testBit (first + i)

theorem hole_obstructions {get : ℕ → List ℕ} {board first count : ℕ}
    (rows : List Row) (roots : List (ℕ × ℕ)) (hc : checkRoots get rows roots = true)
    (holes : rootCover board first count roots = true) (i : Fin count) :
    ∃ req : ℕ, req &&& board = req ∧ req.testBit (first + i.val) = false ∧
      ¬ ∃ T : Finset ℕ, separated T ∧
        ∀ c, req.testBit c = true → ∃ m ∈ T, m ∈ get c ∧ m.testBit c = true := by
  simp only [rootCover, Bool.and_eq_true] at holes
  obtain ⟨hb, hi⟩ := holes
  obtain ⟨⟨idx,req⟩, hr, hh⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp hi i.val (List.mem_range.mpr i.isLt))
  have hs : subsetMask req board = true := List.all_eq_true.mp hb (idx,req) hr
  refine ⟨req, beq_iff_eq.mp hs, by simpa using hh, ?_⟩
  rintro ⟨T, sep, cover⟩
  exact checkRoots_sound rows roots hr (by simp [subsetMask]) T sep cover hc

theorem solution_from_roots {get : ℕ → List ℕ} (rows : List Row)
    (roots : List (ℕ × ℕ)) (hc : checkRoots get rows roots = true)
    (holes : rootCover boardBits 12 144 roots = true)
    (opts_le : ∀ (k : Fin 6) (j m : ℕ), m ∈ fastOpts k.val j → m ∈ get j) :
    IsLeast {d : ℕ | ∃ P : Finset OMA.S_mse_104012.Placement,
      OMA.S_mse_104012.Valid P ∧ OMA.S_mse_104012.distance P = d} 4 := by
  apply solution_of_numeric
  intro k i
  obtain ⟨req, hboard, hhole, hno⟩ := hole_obstructions rows roots hc holes i
  refine ⟨req, hboard, hhole, ?_⟩
  rintro ⟨T, sep, cover⟩
  apply hno
  refine ⟨T, sep, ?_⟩
  intro c hbit
  obtain ⟨m, hm, ho, hb⟩ := cover c hbit
  exact ⟨m, hm, opts_le k c m ho, hb⟩

end FelixCubeNet.Replay

namespace FelixCubeNet.Cert
theorem allHoles : Replay.rootCover boardBits 12 144 roots = true := by decide +kernel
end FelixCubeNet.Cert
theorem OMA.solution : type_of% @OMA.S_mse_104012.main := by
  apply FelixCubeNet.Replay.solution_from_roots FelixCubeNet.Cert.rows FelixCubeNet.Cert.roots
      FelixCubeNet.Cert.closed_check FelixCubeNet.Cert.allHoles
  intro k j m hm
  exact FelixCubeNet.Cert.table_covers j m (FelixCubeNet.mem_wideOpts k.isLt hm)
