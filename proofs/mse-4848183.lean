import OMAStatements.S_mse_4848183
import Mathlib

/-!
# An optimal eleven-segment tree covering the three-by-three-by-three grid

Felix Graeber with Codex. Source: Marco Ripà, Math.StackExchange question 4848183.
The upper certificate has eleven real segments and uses exact arithmetic in ℚ(√2).
For the lower bound we classify lines through pairs of grid points, certify finite
packings with a kernel-evaluated search, and rule out a connected cover of size ten.
-/

-- Eleven
namespace FelixGridUpper
abbrev Vertex := Fin 3 → ℝ
abbrev Quad := ℚ × ℚ
abbrev QVector := Fin 3 → Quad

def rat (x : ℚ) : Quad := (x,0)
def qadd (x y : Quad) : Quad := (x.1+y.1,x.2+y.2)
def qsub (x y : Quad) : Quad := (x.1-y.1,x.2-y.2)
def qmul (x y : Quad) : Quad := (x.1*y.1+2*x.2*y.2,x.1*y.2+x.2*y.1)
noncomputable def val (x : Quad) : ℝ := x.1 + x.2 * Real.sqrt 2

@[simp] theorem val_rat (x : ℚ) : val (rat x) = x := by simp [val,rat]
@[simp] theorem val_add (x y) : val (qadd x y) = val x + val y := by
  unfold val qadd
  push_cast
  ring
@[simp] theorem val_sub (x y) : val (qsub x y) = val x - val y := by
  unfold val qsub
  push_cast
  ring
@[simp] theorem val_mul (x y) : val (qmul x y) = val x * val y := by
  unfold val qmul
  push_cast
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  linear_combination - (x.2:ℝ) * (y.2:ℝ) * h

def apart (x : Quad) : Prop := x.1^2 ≠ 2*x.2^2
instance (x : Quad) : Decidable (apart x) := inferInstanceAs (Decidable (_ ≠ _))
theorem val_ne {x : Quad} (hx : apart x) : val x ≠ 0 := by
  intro h
  apply hx
  have h' : (x.1:ℝ) = -(x.2:ℝ)*Real.sqrt 2 := by
    unfold val at h
    linarith
  have ht : (x.1:ℝ)^2 = 2 * (x.2:ℝ)^2 := by
    rw [h', mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  exact_mod_cast ht

def small (x : Quad) : Prop := |x.1|+2*|x.2|≤4
instance (x : Quad) : Decidable (small x) := inferInstanceAs (Decidable (_ ≤ _))
theorem val_small {x : Quad} (h : small x) : val x ∈ Set.Icc (-4:ℝ) 4 := by
  have hs : |Real.sqrt 2| ≤ 2 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have ha : |(x.1:ℝ)| + 2*|(x.2:ℝ)| ≤ 4 := by exact_mod_cast h
  apply abs_le.mp
  calc
    |val x| ≤ |(x.1:ℝ)| + |(x.2:ℝ) * Real.sqrt 2| := abs_add_le _ _
    _ ≤ 4 := by
      rw [abs_mul]
      nlinarith only [ha,mul_le_mul_of_nonneg_left hs (abs_nonneg (x.2:ℝ))]

structure Line where
  base : QVector
  dir : QVector

noncomputable def atReal (a : Line) (t : ℝ) : Vertex :=
  fun k => val (a.base k) + t*val (a.dir k)
def atQuad (a : Line) (t : Quad) : QVector := fun k => qadd (a.base k) (qmul t (a.dir k))
@[simp] theorem val_at (a : Line) (t : Quad) (k : Fin 3) :
    val (atQuad a t k) = atReal a (val t) k := by simp [atQuad,atReal]

noncomputable def piece (a : Line) : Set Vertex :=
  segment ℝ (atReal a (-4)) (atReal a 4)

theorem mem_piece {a : Line} {p : Vertex} :
    p ∈ piece a ↔ ∃ t ∈ Set.Icc (-4:ℝ) 4, atReal a t = p := by
  rw [piece, segment_eq_image]
  constructor
  · rintro ⟨t,⟨ht,ht'⟩,rfl⟩
    refine ⟨8*t-4, ⟨by linarith,by linarith⟩,?_⟩
    ext k
    simp [atReal,Pi.smul_apply,smul_eq_mul]
    ring
  · rintro ⟨t,⟨ht,ht'⟩,rfl⟩
    refine ⟨(t+4)/8,⟨by linarith,by linarith⟩,?_⟩
    ext k
    simp [atReal,Pi.smul_apply,smul_eq_mul]
    ring

def dot (v w : QVector) : Quad :=
  qadd (qadd (qmul (v 0) (w 0)) (qmul (v 1) (w 1))) (qmul (v 2) (w 2))
noncomputable def obs (v : QVector) (p : Vertex) : ℝ :=
  val (v 0)*p 0+val (v 1)*p 1+val (v 2)*p 2
theorem obs_at (v : QVector) (a : Line) (t : ℝ) :
    obs v (atReal a t) = val (dot v a.base)+t*val (dot v a.dir) := by
  simp [obs,atReal,dot]
  ring

theorem separate (a b : Line) (v : QVector) (ha : dot v a.dir = rat 0)
    (hb : dot v b.dir = rat 0) (hc : apart (qsub (dot v a.base) (dot v b.base))) :
    Disjoint (piece a) (piece b) := by
  rw [Set.disjoint_left]
  intro p ha' hb'
  obtain ⟨s,_,rfl⟩ := mem_piece.mp ha'
  obtain ⟨t,_,ht⟩ := mem_piece.mp hb'
  have hv := congrArg (obs v) ht
  rw [obs_at, obs_at, ha, hb] at hv
  apply val_ne hc
  simp only [val_sub]
  simpa using sub_eq_zero.mpr (by simpa using hv.symm)

theorem unique_intersection (a b : Line) (v : QVector) (ha : apart (dot v a.dir))
    (hb : dot v b.dir = rat 0) : (piece a ∩ piece b).Subsingleton := by
  rintro p ⟨hp,hp'⟩ q ⟨hq,hq'⟩
  obtain ⟨s,_,rfl⟩ := mem_piece.mp hp
  obtain ⟨s',_,rfl⟩ := mem_piece.mp hq
  obtain ⟨t,_,ht⟩ := mem_piece.mp hp'
  obtain ⟨t',_,ht'⟩ := mem_piece.mp hq'
  have hs := congrArg (obs v) ht
  have hs' := congrArg (obs v) ht'
  simp only [obs_at,hb,val_rat,Rat.cast_zero,mul_zero,add_zero] at hs hs'
  have h : (s-s') * val (dot v a.dir) = 0 := by linarith
  exact congrArg (atReal a) (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (val_ne ha)))

theorem meet (a b : Line) (s t : Quad) (hs : small s) (ht : small t)
    (he : atQuad a s = atQuad b t) : (piece a ∩ piece b).Nonempty := by
  refine ⟨atReal a (val s),mem_piece.mpr ⟨_,val_small hs,rfl⟩,mem_piece.mpr ⟨_,val_small ht,?_⟩⟩
  ext k
  simpa using congrArg val (congrFun he.symm k)

end FelixGridUpper


/-! Eleven straight segments for the grid in MSE 4848183.
All arithmetic certificates below are verified by Lean's kernel over rational pairs. -/

namespace FelixGridUpper

def arrangement : Fin 11 → Line :=
  ![⟨![rat 1, (1,1), rat 0], ![rat 1, rat 1, (0,-1)]⟩,
    ⟨![rat 0, rat 0, rat 2], ![rat 1, rat 0, rat (-1)]⟩,
    ⟨![rat 0, rat 1, rat 2], ![rat 1, rat 0, rat 0]⟩,
    ⟨![rat 0, rat 0, rat 0], ![rat 0, rat 1, rat 1]⟩,
    ⟨![rat 0, rat 2, rat 1], ![rat 1, rat (-1), rat 0]⟩,
    ⟨![rat 0, rat 2, rat 0], ![rat 1, rat 0, rat 1]⟩,
    ⟨![rat 1, rat 0, rat 0], ![rat 0, rat 1, rat 0]⟩,
    ⟨![rat 2, rat 0, rat 2], ![rat 0, rat 1, rat (-1)]⟩,
    ⟨![rat 0, rat 0, rat 1], ![rat 0, rat 1, rat (-1)]⟩,
    ⟨![rat 1, rat 0, rat 2], ![rat 0, rat 1, rat 0]⟩,
    ⟨![rat 2, rat 1, rat 0], ![rat 0, rat 1, rat 1]⟩]

def parent : Fin 11 → Fin 11 := ![0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 7]
def timeHere : Fin 11 → Quad := ![rat 0, (0,-1), (1,-1), (0,1), (1,-1/2), (2,-1), (1,1), (2,1), rat (1/2), rat 1, rat (1/2)]
def timeParent : Fin 11 → Quad := ![rat 0, (-1,-1), (0,-1), rat (-1), (0,-1/2), (1,-1), rat 0, rat 1, rat (1/2), rat 1, rat (3/2)]

def cross (a b : QVector) : QVector :=
  ![qsub (qmul (a 1) (b 2)) (qmul (a 2) (b 1)),
    qsub (qmul (a 2) (b 0)) (qmul (a 0) (b 2)),
    qsub (qmul (a 0) (b 1)) (qmul (a 1) (b 0))]

def axis (i : Fin 3) : QVector := fun j => rat (if i=j then 1 else 0)

def planes (a b : Line) : Fin 4 → QVector :=
  Fin.cases (cross a.dir b.dir) (fun k => cross a.dir (axis k))

def grid (x y z : Fin 3) : QVector := ![rat x.val,rat y.val,rat z.val]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem separation_cert (i j : Fin 11) :
    j < i → j ≠ parent i →
    ∃ c : Fin 4, let a := arrangement i; let b := arrangement j; let v := planes a b c
                 dot v a.dir = rat 0 ∧ dot v b.dir = rat 0 ∧
                   apart (qsub (dot v a.base) (dot v b.base)) := by
  fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem contact_cert (i : Fin 11) :
    0 < i.val → let a := arrangement i; let b := arrangement (parent i)
    parent i < i ∧ small (timeHere i) ∧ small (timeParent i) ∧
    (∀ k, atQuad a (timeHere i) k = atQuad b (timeParent i) k) ∧
    ∃ c : Fin 3, let v := cross b.dir (axis c)
                 apart (dot v a.dir) ∧ dot v b.dir = rat 0 := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem coverage_cert (x y z : Fin 3) :
    ∃ i : Fin 11, ∃ t : Fin 3, ∀ k, atQuad (arrangement i) (rat t.val) k = grid x y z k := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> decide +kernel

theorem nonzero_cert (i : Fin 11) : ∃ k, apart ((arrangement i).dir k) := by
  fin_cases i <;> decide +kernel

/-- A geometric tree of segments, built by attaching each nondegenerate segment
to the earlier union at exactly one point. -/
def IsSegmentTree {n : ℕ} (a b : Fin n → Vertex) : Prop :=
  0 < n ∧ (∀ i, a i ≠ b i) ∧
  ∀ i : Fin n, 0 < i.val → ∃! p : Vertex, p ∈ segment ℝ (a i) (b i) ∧
    ∃ j : Fin n, j < i ∧ p ∈ segment ℝ (a j) (b j)

theorem eleven_segment_tree :
    ∃ a b : Fin 11 → Vertex, IsSegmentTree a b ∧
      ∀ x y z : Fin 3, ∃ i : Fin 11,
        ![(x.val:ℝ),(y.val:ℝ),(z.val:ℝ)] ∈ segment ℝ (a i) (b i) := by
  refine ⟨fun i => atReal (arrangement i) (-4),fun i => atReal (arrangement i) 4,?_,?_⟩
  · refine ⟨by decide,?_,?_⟩
    · intro i h
      obtain ⟨k,hk⟩ := nonzero_cert i
      have hv := congrFun h k
      simp only [atReal] at hv
      exact val_ne hk (by linarith)
    · intro i hi
      obtain ⟨hp,hs,ht,he,c,hu,hv⟩ := contact_cert i hi
      let a := arrangement i
      let b := arrangement (parent i)
      obtain ⟨p,hp₁,hp₂⟩ := meet a b _ _ hs ht (funext he)
      refine ⟨p,⟨hp₁,parent i,hp,hp₂⟩,?_⟩
      rintro q ⟨hq,j,hj,hmem⟩
      by_cases h : j = parent i
      · subst j
        exact unique_intersection a b _ hu hv ⟨hq,hmem⟩ ⟨hp₁,hp₂⟩
      · obtain ⟨w,ha,hb,hsep⟩ := separation_cert i j hj h
        exact (Set.disjoint_left.mp (separate a (arrangement j) _ ha hb hsep) hq hmem).elim
  · intro x y z
    obtain ⟨i,t,ht⟩ := coverage_cert x y z
    refine ⟨i,mem_piece.mpr ⟨(t.val:ℝ),⟨le_trans (by norm_num : (-4:ℝ) ≤ 0) (Nat.cast_nonneg _),?_⟩,?_⟩⟩
    · exact_mod_cast (show t.val ≤ 4 by omega)
    · ext k
      have h := congrArg val (ht k)
      fin_cases k <;> simpa [grid] using h

end FelixGridUpper

-- Contacts
namespace FelixGridTree

/-- A connected finite union of closed sets has a contact across every nontrivial cut. -/
theorem contact_across_cut {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (S : ι → Set X) (hS : ∀ i, IsClosed (S i)) (hn : ∀ i, (S i).Nonempty)
    (hc : IsConnected (⋃ i, S i)) (A : Set ι) (ha : A.Nonempty) (hb : Aᶜ.Nonempty) :
    ∃ i ∈ A, ∃ j ∉ A, ∃ p, p ∈ S i ∧ p ∈ S j := by
  classical
  let U (B : Set ι) := ⋃ i ∈ B, S i
  have closed (B : Set ι) : IsClosed (U B) := B.toFinite.isClosed_biUnion (fun i _ => hS i)
  have side (B : Set ι) (hB : B.Nonempty) : ((⋃ i, S i) ∩ U B).Nonempty := by
    obtain ⟨i,hi⟩ := hB
    obtain ⟨p,hp⟩ := hn i
    exact ⟨p,Set.mem_iUnion.mpr ⟨i,hp⟩,Set.mem_iUnion₂.mpr ⟨i,hi,hp⟩⟩
  have cover : (⋃ i, S i) ⊆ U A ∪ U Aᶜ := by
    intro p hp
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
    by_cases h : i ∈ A
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨i,h,hi⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨i,h,hi⟩)
  obtain ⟨p,_,hp,hq⟩ := isPreconnected_closed_iff.mp hc.isPreconnected
    (U A) (U Aᶜ) (closed A) (closed Aᶜ) cover (side A ha) (side Aᶜ hb)
  obtain ⟨i,hi,hpi⟩ := Set.mem_iUnion₂.mp hp
  obtain ⟨j,hj,hpj⟩ := Set.mem_iUnion₂.mp hq
  exact ⟨i,hi,j,hj,p,hpi,hpj⟩

theorem all_contacts_cut {n : ℕ} (a b : Fin n → (Fin 3 → ℝ))
    (hc : IsConnected (⋃ i, segment ℝ (a i) (b i))) (A : Set (Fin n))
    (ha : A.Nonempty) (hb : Aᶜ.Nonempty) :
    ∃ i ∈ A, ∃ j ∉ A, ∃ p, p ∈ segment ℝ (a i) (b i) ∧ p ∈ segment ℝ (a j) (b j) := by
  apply contact_across_cut (fun i => segment ℝ (a i) (b i)) _ _ hc A ha hb
  · intro i
    rw [segment_eq_image]
    exact (isCompact_Icc.image (by fun_prop)).isClosed
  · exact fun i => ⟨a i, left_mem_segment ℝ _ _⟩

end FelixGridTree

-- Supports
namespace FelixGridTree
open AffineSubspace

abbrev Space := Fin 3 → ℝ
abbrev Flat := AffineSubspace ℝ Space

def grid (i : Fin 27) : Space :=
  ![((i.val / 9 : ℕ) : ℝ), ((i.val / 3 % 3 : ℕ) : ℝ), ((i.val % 3 : ℕ) : ℝ)]

theorem grid_injective : Function.Injective grid := by
  intro i j h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [grid] at h0 h1 h2
  apply Fin.ext
  omega

def ProperLine (L : Flat) : Prop := ∃ p q : Space, p ≠ q ∧ L = line[ℝ,p,q]

theorem exists_support (p q : Space) : ∃ L : Flat,
    ProperLine L ∧ segment ℝ p q ⊆ L := by
  classical
  by_cases h : p = q
  · subst q
    let q : Space := p + 1
    have hne : p ≠ q := by
      intro h
      have h0 := congrFun h 0
      change p 0 = p 0 + 1 at h0
      linarith
    exact ⟨line[ℝ,p,q], ⟨p,q,hne,rfl⟩,
      (line[ℝ,p,q]).convex.segment_subset (left_mem_affineSpan_pair ..)
        (left_mem_affineSpan_pair ..)⟩
  · exact ⟨line[ℝ,p,q], ⟨p,q,h,rfl⟩,
      (line[ℝ,p,q]).convex.segment_subset (left_mem_affineSpan_pair ..)
        (right_mem_affineSpan_pair ..)⟩

theorem line_eq_grid_pair {L : Flat} (hL : ProperLine L) {i j : Fin 27}
    (hij : i ≠ j) (hi : grid i ∈ L) (hj : grid j ∈ L) :
    L = line[ℝ,grid i,grid j] := by
  obtain ⟨p,q,_,rfl⟩ := hL
  exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hi hj (grid_injective.ne hij)).symm

def contactGraph (T : Finset Flat) : SimpleGraph ↥T where
  Adj L M := L ≠ M ∧ ∃ p : Space, p ∈ L.val ∧ p ∈ M.val
  symm := by constructor; rintro L M ⟨hne,p,hL,hM⟩; exact ⟨hne.symm,p,hM,hL⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Shrinking a finite connected segment family to its distinct support-line indices
gives a connected intersection graph, independently of how point segments were extended. -/
theorem lift_supports {n : ℕ} (a b : Fin n → Space) (hc : IsConnected (⋃ i, segment ℝ (a i) (b i)))
    (G : Set Space) (hG : G ⊆ ⋃ i, segment ℝ (a i) (b i)) :
    ∃ T : Finset Flat, T.card ≤ n ∧ (∀ L ∈ T, ProperLine L) ∧
      (∀ p ∈ G, ∃ L ∈ T, p ∈ L) ∧ (contactGraph T).Connected := by
  classical
  choose L hproper hsub using fun i => exists_support (a i) (b i)
  let T := Finset.univ.image L
  have mem (i : Fin n) : L i ∈ T := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  let f (i : Fin n) : ↥T := ⟨L i,mem i⟩
  have surj : Function.Surjective f := by
    intro t
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp t.property
    exact ⟨i,Subtype.ext hi⟩
  refine ⟨T,by simpa [T] using (Finset.card_image_le (s := Finset.univ) (f := L)),?_,?_,?_⟩
  · intro t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact hproper i
  · intro p hp
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hG hp)
    exact ⟨L i,mem i,hsub i hi⟩
  · obtain ⟨p,hp⟩ := hc.nonempty
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hp
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
    refine ⟨f j,?_⟩
    intro w
    obtain ⟨k,rfl⟩ := surj w
    by_contra hn
    let A : Set (Fin n) := {i | (contactGraph T).Reachable (f j) (f i)}
    obtain ⟨i,hi,t,ht,x,hxi,hxt⟩ := all_contacts_cut a b hc A
      ⟨j,SimpleGraph.Reachable.refl _⟩ ⟨k,hn⟩
    have hne : f i ≠ f t := by
      rintro he
      exact ht (show (contactGraph T).Reachable (f j) (f t) from he ▸ hi)
    have adj : (contactGraph T).Adj (f i) (f t) := ⟨hne,x,hsub i hxi,hsub t hxt⟩
    exact ht ((show (contactGraph T).Reachable (f j) (f i) from hi).trans adj.reachable)

end FelixGridTree

-- Incidence
namespace FelixGridTree
open scoped Matrix
open AffineSubspace

theorem line_parameter {p q x : Space} :
    x ∈ line[ℝ,p,q] ↔ ∃ t : ℝ, t • (q-p) + p = x := by
  simp only [mem_affineSpan_pair_iff_exists_lineMap_eq, AffineMap.lineMap_apply_module']

/-- Distinct intersecting lines are nonparallel and their scalar triple product vanishes. -/
theorem real_hit {p q r s x : Space} (hpq : p ≠ q) (hrs : r ≠ s)
    (hne : line[ℝ,p,q] ≠ line[ℝ,r,s])
    (h1 : x ∈ line[ℝ,p,q]) (h2 : x ∈ line[ℝ,r,s]) :
    crossProduct (q-p) (s-r) ≠ 0 ∧ (p-r) ⬝ᵥ crossProduct (q-p) (s-r) = 0 := by
  obtain ⟨a,ha⟩ := line_parameter.mp h1
  obtain ⟨b,hb⟩ := line_parameter.mp h2
  have hab : a • (q-p) + p = b • (s-r) + r := ha.trans hb.symm
  constructor
  · rw [crossProduct_ne_zero_iff_linearIndependent, LinearIndependent.pair_iff' (sub_ne_zero.mpr hpq.symm)]
    intro c hc
    have hr : r ∈ line[ℝ,p,q] := by
      apply line_parameter.mpr
      refine ⟨a-b*c,?_⟩
      rw [← hc, ← smul_assoc] at hab
      linear_combination (norm := module) hab
    have hs : s ∈ line[ℝ,p,q] := by
      apply line_parameter.mpr
      refine ⟨a-b*c+c,?_⟩
      rw [← hc, ← smul_assoc] at hab
      linear_combination (norm := module) hab + hc
    exact hne (affineSpan_pair_eq_of_mem_of_mem_of_ne hr hs hrs).symm
  · have hd : p-r = b • (s-r) - a • (q-p) := by
      linear_combination (norm := module) hab
    rw [hd, sub_dotProduct, smul_dotProduct, smul_dotProduct, dot_self_cross, dot_cross_self]
    simp

end FelixGridTree

-- IntegerHit
namespace FelixGridTree
open scoped Matrix
open AffineSubspace

abbrev ZSpace := Fin 3 → ℤ

def intGrid (i : Fin 27) : ZSpace :=
  ![((i.val / 9 : ℕ) : ℤ), ((i.val / 3 % 3 : ℕ) : ℤ), ((i.val % 3 : ℕ) : ℤ)]

def embed (u : ZSpace) : Space := fun k => (u k : ℝ)

theorem embed_grid (i : Fin 27) : embed (intGrid i) = grid i := by
  ext k
  fin_cases k <;> apply Int.cast_natCast

theorem embed_injective : Function.Injective embed := by
  intro u v h
  ext k
  exact Int.cast_injective (α := ℝ) (congrFun h k)

@[simp] theorem embed_zero : embed 0 = 0 := by ext; simp [embed]

theorem embed_sub (v w : ZSpace) : embed (v-w) = embed v - embed w := by
  ext k
  simp [embed]

theorem embed_cross (v w : ZSpace) :
    embed (crossProduct v w) = crossProduct (embed v) (embed w) := by
  ext k
  fin_cases k <;> simp [cross_apply, embed]

theorem embed_dot (v w : ZSpace) :
    ((v ⬝ᵥ w : ℤ) : ℝ) = embed v ⬝ᵥ embed w := by
  simp [dotProduct, Fin.sum_univ_three,embed]

def ZHit (p q r s : ZSpace) : Prop :=
  crossProduct (q-p) (s-r) ≠ 0 ∧ (p-r) ⬝ᵥ crossProduct (q-p) (s-r) = 0

instance (p q r s : ZSpace) : Decidable (ZHit p q r s) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem grid_hit {p q r s : Fin 27} {x : Space} (hpq : p ≠ q) (hrs : r ≠ s)
    (hne : line[ℝ,grid p,grid q] ≠ line[ℝ,grid r,grid s])
    (h1 : x ∈ line[ℝ,grid p,grid q]) (h2 : x ∈ line[ℝ,grid r,grid s]) :
    ZHit (intGrid p) (intGrid q) (intGrid r) (intGrid s) := by
  obtain ⟨hn,hz⟩ := real_hit (grid_injective.ne hpq) (grid_injective.ne hrs) hne h1 h2
  constructor
  · intro he
    apply hn
    simpa only [embed_cross,embed_sub,embed_grid,embed_zero] using congrArg embed he
  · apply Int.cast_injective (α := ℝ)
    simpa only [embed_dot,embed_cross,embed_sub,embed_grid,Int.cast_zero] using hz

/-- The ordinary cross-product collinearity test exactly recognizes point membership. -/
theorem grid_mem_iff {p q x : Fin 27} (hpq : p ≠ q) :
    grid x ∈ line[ℝ,grid p,grid q] ↔
      crossProduct (intGrid q-intGrid p) (intGrid x-intGrid p) = 0 := by
  have hne : grid q - grid p ≠ 0 := sub_ne_zero.mpr (grid_injective.ne hpq.symm)
  have hreal : grid x ∈ line[ℝ,grid p,grid q] ↔
      crossProduct (grid q-grid p) (grid x-grid p) = 0 := by
    rw [line_parameter, ← not_iff_not]
    change (¬ ∃ t : ℝ, t • (grid q-grid p) + grid p = grid x) ↔ crossProduct _ _ ≠ 0
    rw [crossProduct_ne_zero_iff_linearIndependent,
      LinearIndependent.pair_iff' hne]
    push Not
    constructor
    · intro h c hc
      exact h c (eq_sub_iff_add_eq.mp hc)
    · intro h c hc
      exact h c (eq_sub_iff_add_eq.mpr hc)
  rw [hreal]
  constructor
  · intro hz
    apply embed_injective
    simpa only [embed_cross, embed_sub, embed_grid, embed_zero] using hz
  · intro hz
    simpa only [embed_cross, embed_sub, embed_grid, embed_zero] using congrArg embed hz

end FelixGridTree

-- FiniteData
namespace FelixGridFinite

def triMask : Array Nat := #[
  0x7,
  0x49,
  0x111,
  0x40201,
  0x100401,
  0x1001001,
  0x4002001,
  0x92,
  0x80402,
  0x2002002,
  0x54,
  0x124,
  0x40404,
  0x100804,
  0x1002004,
  0x4004004,
  0x38,
  0x201008,
  0x802008,
  0x402010,
  0x202020,
  0x804020,
  0x1c0,
  0x41040,
  0x102040,
  0x1008040,
  0x4010040,
  0x82080,
  0x2010080,
  0x42100,
  0x104100,
  0x1010100,
  0x4020100,
  0xe00,
  0x9200,
  0x22200,
  0x12400,
  0xa800,
  0x24800,
  0x7000,
  0x38000,
  0x1c0000,
  0x1240000,
  0x4440000,
  0x2480000,
  0x1500000,
  0x4900000,
  0xe00000,
  0x7000000
]

def duoMask : Array Nat := #[
  0x21,
  0x81,
  0x801,
  0x4001,
  0x8001,
  0x10001,
  0x20001,
  0x80001,
  0x200001,
  0x400001,
  0x800001,
  0x2000001,
  0xa,
  0x22,
  0x42,
  0x102,
  0x202,
  0x802,
  0x1002,
  0x4002,
  0x8002,
  0x10002,
  0x20002,
  0x40002,
  0x100002,
  0x200002,
  0x400002,
  0x800002,
  0x1000002,
  0x4000002,
  0xc,
  0x84,
  0x204,
  0x1004,
  0x8004,
  0x10004,
  0x20004,
  0x80004,
  0x200004,
  0x400004,
  0x800004,
  0x2000004,
  0x88,
  0x108,
  0x208,
  0x408,
  0x808,
  0x4008,
  0x8008,
  0x10008,
  0x20008,
  0x40008,
  0x80008,
  0x100008,
  0x400008,
  0x1000008,
  0x2000008,
  0x4000008,
  0x210,
  0x410,
  0x810,
  0x1010,
  0x4010,
  0x8010,
  0x10010,
  0x20010,
  0x40010,
  0x80010,
  0x100010,
  0x200010,
  0x800010,
  0x1000010,
  0x2000010,
  0x4000010,
  0x60,
  0xa0,
  0x220,
  0x420,
  0x820,
  0x1020,
  0x8020,
  0x10020,
  0x20020,
  0x40020,
  0x80020,
  0x100020,
  0x400020,
  0x1000020,
  0x2000020,
  0x4000020,
  0x240,
  0x440,
  0x840,
  0x4040,
  0x20040,
  0x80040,
  0x200040,
  0x400040,
  0x800040,
  0x2000040,
  0x280,
  0x480,
  0x880,
  0x1080,
  0x4080,
  0x8080,
  0x20080,
  0x40080,
  0x100080,
  0x200080,
  0x400080,
  0x800080,
  0x1000080,
  0x4000080,
  0x300,
  0x500,
  0x900,
  0x1100,
  0x8100,
  0x80100,
  0x200100,
  0x400100,
  0x800100,
  0x2000100,
  0x4200,
  0x10200,
  0x80200,
  0x100200,
  0x200200,
  0x400200,
  0x800200,
  0x1000200,
  0x2000200,
  0x4000200,
  0x1400,
  0x4400,
  0x8400,
  0x20400,
  0x200400,
  0x400400,
  0x800400,
  0x1000400,
  0x2000400,
  0x4000400,
  0x1800,
  0x10800,
  0x40800,
  0x80800,
  0x200800,
  0x400800,
  0x800800,
  0x1000800,
  0x2000800,
  0x4000800,
  0x11000,
  0x21000,
  0x81000,
  0x101000,
  0x401000,
  0x801000,
  0x2001000,
  0x4001000,
  0xc000,
  0x14000,
  0x44000,
  0x84000,
  0x204000,
  0x404000,
  0x1004000,
  0x2004000,
  0x48000,
  0x88000,
  0x108000,
  0x208000,
  0x408000,
  0x808000,
  0x2008000,
  0x4008000,
  0x50000,
  0x90000,
  0x110000,
  0x210000,
  0x410000,
  0x810000,
  0x60000,
  0xa0000,
  0x120000,
  0x220000,
  0x420000,
  0x820000,
  0x1020000,
  0x2020000,
  0x840000,
  0x2040000,
  0x280000,
  0x880000,
  0x1080000,
  0x4080000,
  0x300000,
  0x2100000,
  0x2200000,
  0x4200000,
  0x1800000,
  0x2800000
]

def offNeighbors : Array (List Nat) := #[
  [7, 10, 22],
  [10, 11, 16],
  [8, 12, 41],
  [9, 14, 48],
  [17, 23, 42],
  [18, 24, 46],
  [19, 29, 43],
  [12, 13, 33],
  [23, 25, 34],
  [29, 32, 35],
  [24, 26, 36],
  [14, 15, 39],
  [2, 11, 22],
  [1, 10, 22],
  [2, 11, 16],
  [1, 10, 16],
  [4, 13, 41],
  [3, 12, 41],
  [6, 15, 48],
  [5, 14, 48],
  [18],
  [19, 27, 44],
  [20],
  [4, 13, 33],
  [3, 12, 33],
  [35],
  [27, 28, 36],
  [37],
  [6, 15, 39],
  [5, 14, 39],
  [2, 7, 22],
  [1, 2, 16],
  [4, 8, 41],
  [6, 9, 48],
  [19, 24, 45],
  [20, 29, 42],
  [21, 30, 46],
  [3, 4, 33],
  [29, 31, 36],
  [24, 25, 37],
  [30, 32, 38],
  [5, 6, 39],
  [0, 10, 11],
  [0, 7, 10],
  [5, 25, 42],
  [6, 26, 46],
  [9],
  [19, 20, 47],
  [3, 23, 42],
  [4, 24, 46],
  [27],
  [5, 25, 34],
  [35],
  [6, 26, 36],
  [20, 21, 39],
  [3, 23, 34],
  [37],
  [4, 24, 36],
  [6, 32, 43],
  [9, 28, 44],
  [14, 25, 45],
  [18, 21, 47],
  [17, 20, 47],
  [13, 24, 45],
  [8, 27, 44],
  [3, 29, 43],
  [6, 32, 35],
  [9, 28, 36],
  [14, 25, 37],
  [18, 21, 39],
  [17, 20, 39],
  [13, 24, 37],
  [8, 27, 36],
  [3, 29, 35],
  [0, 2, 7],
  [0, 1, 2],
  [9],
  [14, 31, 42],
  [15, 32, 46],
  [18, 19, 47],
  [27],
  [12, 29, 42],
  [13, 30, 46],
  [14, 31, 36],
  [37],
  [15, 32, 38],
  [17, 18, 39],
  [12, 29, 36],
  [35],
  [13, 30, 38],
  [5, 17, 42],
  [6, 18, 46],
  [14, 19, 45],
  [27, 29, 41],
  [28, 31, 48],
  [29, 30, 39],
  [3, 5, 34],
  [13, 14, 37],
  [4, 6, 36],
  [31, 32, 40],
  [18],
  [9, 19, 44],
  [20],
  [24, 30, 41],
  [23, 29, 41],
  [26, 32, 48],
  [25, 31, 48],
  [24, 30, 39],
  [23, 29, 39],
  [37],
  [8, 9, 36],
  [35],
  [26, 32, 40],
  [25, 31, 40],
  [6, 19, 43],
  [14, 20, 42],
  [15, 21, 46],
  [24, 27, 41],
  [26, 28, 48],
  [23, 24, 39],
  [12, 14, 36],
  [3, 6, 35],
  [13, 15, 38],
  [25, 26, 40],
  [36, 37, 40],
  [37, 38, 39],
  [0, 12, 13],
  [0, 8, 12],
  [1, 23, 25],
  [2, 29, 32],
  [27],
  [1, 17, 23],
  [20],
  [2, 19, 29],
  [35, 38, 40],
  [34, 37, 40],
  [35, 38, 39],
  [34, 37, 39],
  [11, 29, 31],
  [7, 27, 28],
  [1, 24, 26],
  [11, 20, 29],
  [7, 19, 27],
  [1, 18, 24],
  [35, 36, 40],
  [34, 35, 39],
  [0, 4, 8],
  [0, 3, 4],
  [27],
  [10, 24, 25],
  [11, 30, 32],
  [10, 19, 24],
  [18],
  [11, 21, 30],
  [33, 37, 38],
  [33, 36, 37],
  [22, 29, 30],
  [22, 27, 29],
  [16, 20, 21],
  [16, 19, 20],
  [0, 14, 15],
  [0, 9, 14],
  [33, 35, 36],
  [33, 34, 35],
  [22, 24, 27],
  [22, 23, 24],
  [16, 18, 19],
  [16, 17, 18],
  [0, 6, 9],
  [0, 5, 6],
  [1, 5, 17],
  [20],
  [10, 14, 19],
  [1, 3, 5],
  [10, 13, 14],
  [9],
  [22, 31, 32],
  [22, 28, 31],
  [11, 14, 20],
  [7, 9, 19],
  [1, 6, 18],
  [11, 12, 14],
  [7, 8, 9],
  [1, 4, 6],
  [2, 6, 19],
  [18],
  [11, 15, 21],
  [9],
  [2, 3, 6],
  [11, 13, 15],
  [22, 26, 28],
  [22, 25, 26],
  [44, 45, 48],
  [45, 46, 47],
  [43, 46, 48],
  [42, 45, 48],
  [43, 46, 47],
  [42, 45, 47],
  [43, 44, 48],
  [42, 43, 47],
  [41, 45, 46],
  [41, 44, 45],
  [41, 43, 44],
  [41, 42, 43]
]

end FelixGridFinite

-- PackData
namespace FelixGridFinite

def partitions : Array Nat := #[
  0x1838200410001,
  0x558200410001,
  0x1825400410001,
  0x545400410001,
  0x1810248810001,
  0x828312010001,
  0x10302006a0001,
  0x203122a0001,
  0x1838200000882,
  0x558200000882,
  0x1825400000882,
  0x545400000882,
  0x504480101082,
  0x141500202082,
  0x444410080902,
  0x40510282102,
  0x80812222104,
  0x505002020888,
  0x101102222088,
  0x202110220508,
  0x4040120a0908,
  0x1818000412108,
  0x808112012108,
  0x10100006a2108,
  0x1122a2108,
  0x144404040890,
  0x830200418220
]

def wrappedBoards : Array Nat := #[
  0x7ffff5e,
  0x7f7f7fe,
  0x5ffbffe,
  0x7df7ffe,
  0x77efffe,
  0x7bdfffe,
  0x7fffef5,
  0x7ffff9d,
  0x7effdfd,
  0x7fbf7fd,
  0x3ffeffd,
  0x6ffbffd,
  0x77f7ffd,
  0x7befffd,
  0x7ddfffd,
  0x7ffff73,
  0x7f7fdfb,
  0x5ffeffb,
  0x7bf7ffb,
  0x7defffb,
  0x77dfffb,
  0x6fffdf7,
  0x3fffbf7,
  0x5fff7f7,
  0x7bfbff7,
  0x7fb7ff7,
  0x7eefff7,
  0x7f5fff7,
  0x3fffdef,
  0x5fffbef,
  0x6fff7ef,
  0x77fefef,
  0x7dfbfef,
  0x7ef7fef,
  0x7f6ffef,
  0x7f9ffef,
  0x5fffddf,
  0x6fffbdf,
  0x3fff7df,
  0x7bfefdf,
  0x7f77fdf,
  0x7faffdf,
  0x7edffdf,
  0x7dffdbf,
  0x77ffbbf,
  0x7bff7bf,
  0x7f7bfbf,
  0x5fdffbf,
  0x77ffd7f,
  0x7bffb7f,
  0x7dff77f,
  0x7efef7f,
  0x7fbbf7f,
  0x3ff7f7f,
  0x6fdff7f,
  0x7bffcff,
  0x7dffaff,
  0x77ff6ff,
  0x7f7eeff,
  0x5ff7eff,
  0x7febdff,
  0x7fdebff,
  0x7ff3bff,
  0x7fee7ff,
  0x57bffff,
  0x3d7ffff,
  0x677ffff,
  0x5cfffff
]

def planeWitness : Array (Nat × Nat × Nat × Nat) := #[
  (0,16,33,39),
  (0,16,33,39),
  (0,16,34,36),
  (0,16,34,36),
  (0,16,33,40),
  (0,16,33,39),
  (0,22,33,40),
  (0,33,17,19),
  (1,7,33,39),
  (1,7,33,39),
  (1,7,34,36),
  (1,7,34,36),
  (1,7,34,38),
  (1,7,34,36),
  (1,11,34,38),
  (1,34,8,19),
  (2,35,8,21),
  (3,17,7,36),
  (3,13,17,21),
  (3,8,17,21),
  (3,8,17,19),
  (3,8,16,39),
  (3,8,16,39),
  (3,8,17,19),
  (3,8,17,19),
  (4,18,7,38),
  (5,9,16,40)
]

end FelixGridFinite

-- RowData
namespace FelixGridFinite

def tripleRows : Array (List (BitVec 27 × BitVec 49)) := #[
  [(0x7,0x1),(0x49,0x2),(0x111,0x4),(0x40201,0x8),(0x100401,0x10),(0x1001001,0x20),(0x4002001,0x40)],
  [(0x7,0x1),(0x92,0x80),(0x80402,0x100),(0x2002002,0x200)],
  [(0x7,0x1),(0x54,0x400),(0x124,0x800),(0x40404,0x1000),(0x100804,0x2000),(0x1002004,0x4000),(0x4004004,0x8000)],
  [(0x49,0x2),(0x38,0x10000),(0x201008,0x20000),(0x802008,0x40000)],
  [(0x111,0x4),(0x92,0x80),(0x54,0x400),(0x38,0x10000),(0x402010,0x80000)],
  [(0x124,0x800),(0x38,0x10000),(0x202020,0x100000),(0x804020,0x200000)],
  [(0x49,0x2),(0x54,0x400),(0x1c0,0x400000),(0x41040,0x800000),(0x102040,0x1000000),(0x1008040,0x2000000),(0x4010040,0x4000000)],
  [(0x92,0x80),(0x1c0,0x400000),(0x82080,0x8000000),(0x2010080,0x10000000)],
  [(0x111,0x4),(0x124,0x800),(0x1c0,0x400000),(0x42100,0x20000000),(0x104100,0x40000000),(0x1010100,0x80000000),(0x4020100,0x100000000)],
  [(0x40201,0x8),(0xe00,0x200000000),(0x9200,0x400000000),(0x22200,0x800000000)],
  [(0x100401,0x10),(0x80402,0x100),(0x40404,0x1000),(0xe00,0x200000000),(0x12400,0x1000000000)],
  [(0x100804,0x2000),(0xe00,0x200000000),(0xa800,0x2000000000),(0x24800,0x4000000000)],
  [(0x1001001,0x20),(0x201008,0x20000),(0x41040,0x800000),(0x9200,0x400000000),(0x7000,0x8000000000)],
  [(0x4002001,0x40),(0x2002002,0x200),(0x1002004,0x4000),(0x802008,0x40000),(0x402010,0x80000),(0x202020,0x100000),(0x102040,0x1000000),(0x82080,0x8000000),(0x42100,0x20000000),(0x22200,0x800000000),(0x12400,0x1000000000),(0xa800,0x2000000000),(0x7000,0x8000000000)],
  [(0x4004004,0x8000),(0x804020,0x200000),(0x104100,0x40000000),(0x24800,0x4000000000),(0x7000,0x8000000000)],
  [(0x1008040,0x2000000),(0x9200,0x400000000),(0xa800,0x2000000000),(0x38000,0x10000000000)],
  [(0x4010040,0x4000000),(0x2010080,0x10000000),(0x1010100,0x80000000),(0x12400,0x1000000000),(0x38000,0x10000000000)],
  [(0x4020100,0x100000000),(0x22200,0x800000000),(0x24800,0x4000000000),(0x38000,0x10000000000)],
  [(0x40201,0x8),(0x40404,0x1000),(0x41040,0x800000),(0x42100,0x20000000),(0x1c0000,0x20000000000),(0x1240000,0x40000000000),(0x4440000,0x80000000000)],
  [(0x80402,0x100),(0x82080,0x8000000),(0x1c0000,0x20000000000),(0x2480000,0x100000000000)],
  [(0x100401,0x10),(0x100804,0x2000),(0x102040,0x1000000),(0x104100,0x40000000),(0x1c0000,0x20000000000),(0x1500000,0x200000000000),(0x4900000,0x400000000000)],
  [(0x201008,0x20000),(0x202020,0x100000),(0x1240000,0x40000000000),(0xe00000,0x800000000000)],
  [(0x402010,0x80000),(0x4440000,0x80000000000),(0x2480000,0x100000000000),(0x1500000,0x200000000000),(0xe00000,0x800000000000)],
  [(0x802008,0x40000),(0x804020,0x200000),(0x4900000,0x400000000000),(0xe00000,0x800000000000)],
  [(0x1001001,0x20),(0x1002004,0x4000),(0x1008040,0x2000000),(0x1010100,0x80000000),(0x1240000,0x40000000000),(0x1500000,0x200000000000),(0x7000000,0x1000000000000)],
  [(0x2002002,0x200),(0x2010080,0x10000000),(0x2480000,0x100000000000),(0x7000000,0x1000000000000)],
  [(0x4002001,0x40),(0x4004004,0x8000),(0x4010040,0x4000000),(0x4020100,0x100000000),(0x4440000,0x80000000000),(0x4900000,0x400000000000),(0x7000000,0x1000000000000)]
]

def triPair : Array (Fin 27 × Fin 27) := #[
  (0,1),
  (0,3),
  (0,4),
  (0,9),
  (0,10),
  (0,12),
  (0,13),
  (1,4),
  (1,10),
  (1,13),
  (2,4),
  (2,5),
  (2,10),
  (2,11),
  (2,13),
  (2,14),
  (3,4),
  (3,12),
  (3,13),
  (4,13),
  (5,13),
  (5,14),
  (6,7),
  (6,12),
  (6,13),
  (6,15),
  (6,16),
  (7,13),
  (7,16),
  (8,13),
  (8,14),
  (8,16),
  (8,17),
  (9,10),
  (9,12),
  (9,13),
  (10,13),
  (11,13),
  (11,14),
  (12,13),
  (15,16),
  (18,19),
  (18,21),
  (18,22),
  (19,22),
  (20,22),
  (20,23),
  (21,22),
  (24,25)
]

def duoPair : Array (Fin 27 × Fin 27) := #[
  (0,5),
  (0,7),
  (0,11),
  (0,14),
  (0,15),
  (0,16),
  (0,17),
  (0,19),
  (0,21),
  (0,22),
  (0,23),
  (0,25),
  (1,3),
  (1,5),
  (1,6),
  (1,8),
  (1,9),
  (1,11),
  (1,12),
  (1,14),
  (1,15),
  (1,16),
  (1,17),
  (1,18),
  (1,20),
  (1,21),
  (1,22),
  (1,23),
  (1,24),
  (1,26),
  (2,3),
  (2,7),
  (2,9),
  (2,12),
  (2,15),
  (2,16),
  (2,17),
  (2,19),
  (2,21),
  (2,22),
  (2,23),
  (2,25),
  (3,7),
  (3,8),
  (3,9),
  (3,10),
  (3,11),
  (3,14),
  (3,15),
  (3,16),
  (3,17),
  (3,18),
  (3,19),
  (3,20),
  (3,22),
  (3,24),
  (3,25),
  (3,26),
  (4,9),
  (4,10),
  (4,11),
  (4,12),
  (4,14),
  (4,15),
  (4,16),
  (4,17),
  (4,18),
  (4,19),
  (4,20),
  (4,21),
  (4,23),
  (4,24),
  (4,25),
  (4,26),
  (5,6),
  (5,7),
  (5,9),
  (5,10),
  (5,11),
  (5,12),
  (5,15),
  (5,16),
  (5,17),
  (5,18),
  (5,19),
  (5,20),
  (5,22),
  (5,24),
  (5,25),
  (5,26),
  (6,9),
  (6,10),
  (6,11),
  (6,14),
  (6,17),
  (6,19),
  (6,21),
  (6,22),
  (6,23),
  (6,25),
  (7,9),
  (7,10),
  (7,11),
  (7,12),
  (7,14),
  (7,15),
  (7,17),
  (7,18),
  (7,20),
  (7,21),
  (7,22),
  (7,23),
  (7,24),
  (7,26),
  (8,9),
  (8,10),
  (8,11),
  (8,12),
  (8,15),
  (8,19),
  (8,21),
  (8,22),
  (8,23),
  (8,25),
  (9,14),
  (9,16),
  (9,19),
  (9,20),
  (9,21),
  (9,22),
  (9,23),
  (9,24),
  (9,25),
  (9,26),
  (10,12),
  (10,14),
  (10,15),
  (10,17),
  (10,21),
  (10,22),
  (10,23),
  (10,24),
  (10,25),
  (10,26),
  (11,12),
  (11,16),
  (11,18),
  (11,19),
  (11,21),
  (11,22),
  (11,23),
  (11,24),
  (11,25),
  (11,26),
  (12,16),
  (12,17),
  (12,19),
  (12,20),
  (12,22),
  (12,23),
  (12,25),
  (12,26),
  (14,15),
  (14,16),
  (14,18),
  (14,19),
  (14,21),
  (14,22),
  (14,24),
  (14,25),
  (15,18),
  (15,19),
  (15,20),
  (15,21),
  (15,22),
  (15,23),
  (15,25),
  (15,26),
  (16,18),
  (16,19),
  (16,20),
  (16,21),
  (16,22),
  (16,23),
  (17,18),
  (17,19),
  (17,20),
  (17,21),
  (17,22),
  (17,23),
  (17,24),
  (17,25),
  (18,23),
  (18,25),
  (19,21),
  (19,23),
  (19,24),
  (19,26),
  (20,21),
  (20,25),
  (21,25),
  (21,26),
  (23,24),
  (23,25)
]

end FelixGridFinite

-- Facts
namespace FelixGridFinite
abbrev VecZ := ℤ × ℤ × ℤ
def gridZ (i : Fin 27) : VecZ := ((i.val/9 : ℕ),(i.val/3%3 : ℕ),(i.val%3 : ℕ))
def subZ (a b : VecZ) : VecZ := (a.1-b.1,a.2.1-b.2.1,a.2.2-b.2.2)
def crossZ (a b : VecZ) : VecZ :=
  (a.2.1*b.2.2-a.2.2*b.2.1,a.2.2*b.1-a.1*b.2.2,a.1*b.2.1-a.2.1*b.1)
def dotZ (a b : VecZ) := a.1*b.1+a.2.1*b.2.1+a.2.2*b.2.2
abbrev Anchor := Fin 27 × Fin 27
def dir (a : Anchor) := subZ (gridZ a.2) (gridZ a.1)
def crossing (a b : Anchor) : Bool :=
  let n := crossZ (dir a) (dir b)
  n != (0,0,0) && dotZ (subZ (gridZ a.1) (gridZ b.1)) n == 0
def containsPt (a : Anchor) (i : Fin 27) : Bool :=
  crossZ (dir a) (subZ (gridZ i) (gridZ a.1)) == (0,0,0)
def tri (i : Fin 49) : Anchor := triPair[i.val]!
def duo (i : Fin 204) : Anchor := duoPair[i.val]!
def triBits (i : Fin 49) : BitVec 27 := BitVec.ofNat 27 triMask[i.val]!
def duoBits (i : Fin 204) : BitVec 27 := BitVec.ofNat 27 duoMask[i.val]!
def offHit (d : Fin 204) (i : Fin 49) : Prop := i.val ∈ offNeighbors[d.val]!
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tri_bits_spec : ∀ (i : Fin 49) (p : Fin 27),
    (triBits i).getLsbD p.val = containsPt (tri i) p := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem duo_bits_spec : ∀ (i : Fin 204) (p : Fin 27),
    (duoBits i).getLsbD p.val = containsPt (duo i) p := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tri_nondegenerate : ∀ i : Fin 49, (tri i).1 ≠ (tri i).2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem duo_nondegenerate : ∀ i : Fin 204, (duo i).1 ≠ (duo i).2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tri_shared : ∀ (i j : Fin 49), crossing (tri i) (tri j) = true →
    triBits i &&& triBits j ≠ 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem off_table : ∀ d : Fin 204, ∀ i : Fin 49,
    crossing (duo d) (tri i) = true → duoBits d &&& triBits i = 0 →
      i.val ∈ offNeighbors[d.val]! := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem external_of_crossing (d : Fin 204) (i : Fin 49)
    (h : crossing (duo d) (tri i) = true) (hg : duoBits d &&& triBits i = 0) :
    offHit d i := off_table d i h hg

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem local_cliques : ∀ d : Fin 204,
    (offNeighbors[d.val]!).all (fun i => (offNeighbors[d.val]!).all (fun j =>
      (triMask[i]! &&& triMask[j]!) != 0)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tri_clique_cast : ∀ i j : Fin 49,
    triMask[i.val]! &&& triMask[j.val]! ≠ 0 → triBits i &&& triBits j ≠ 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem external_clique (d : Fin 204) (i j : Fin 49)
    (hi : offHit d i) (hj : offHit d j) : triBits i &&& triBits j ≠ 0 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (local_cliques d) i.val hi) j.val hj
  exact tri_clique_cast i j (by simpa using h)
end FelixGridFinite

-- FactsBridge
namespace FelixGridTree
open scoped Matrix
open FelixGridFinite AffineSubspace

def vec (v : VecZ) : ZSpace := ![v.1,v.2.1,v.2.2]

theorem vec_injective : Function.Injective vec := by
  rintro ⟨u,v,w⟩ ⟨x,y,z⟩ h
  exact Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1) (congrFun h 2))

theorem vec_grid (i : Fin 27) : vec (gridZ i) = intGrid i := rfl
theorem vec_zero : vec (0,0,0) = 0 := by ext i; fin_cases i <;> rfl

theorem vec_sub (x y : VecZ) : vec (subZ x y) = vec x - vec y := by
  ext i; fin_cases i <;> rfl

theorem vec_cross (x y : VecZ) : vec (crossZ x y) = crossProduct (vec x) (vec y) := by
  ext i; fin_cases i <;> rfl

theorem vec_dot (x y : VecZ) : dotZ x y = vec x ⬝ᵥ vec y := by
  simp [dotZ, dotProduct,Fin.sum_univ_three,vec]

def anchorLine (a : Anchor) : Flat := line[ℝ,grid a.1,grid a.2]

theorem containsPt_spec (a : Anchor) (i : Fin 27) (ha : a.1 ≠ a.2) :
    containsPt a i = true ↔ grid i ∈ anchorLine a := by
  rw [containsPt, beq_iff_eq, anchorLine, grid_mem_iff ha, ← vec_injective.eq_iff]
  simp only [vec_cross, dir, vec_sub, vec_grid, vec_zero]

theorem crossing_of_real {a b : Anchor} (ha : a.1 ≠ a.2) (hb : b.1 ≠ b.2)
    (hne : anchorLine a ≠ anchorLine b) {p : Space}
    (ha' : p ∈ anchorLine a) (hb' : p ∈ anchorLine b) :
    crossing a b = true := by
  obtain ⟨hn,hz⟩ := grid_hit ha hb hne ha' hb'
  simp only [crossing,Bool.and_eq_true,bne_iff_ne,beq_iff_eq]
  constructor
  · intro he
    apply hn
    simpa only [vec_cross,dir,vec_sub,vec_grid,vec_zero] using congrArg vec he
  · simpa only [vec_dot,vec_cross,dir,vec_sub,vec_grid] using hz

end FelixGridTree

-- Classification
namespace FelixGridTree
open AffineSubspace FelixGridFinite

private theorem anchor_proper {a : Anchor} (ha : a.1 ≠ a.2) : ProperLine (anchorLine a) :=
  ⟨grid a.1,grid a.2,grid_injective.ne ha,rfl⟩

theorem classify_support_of_catalog
    (catalog : ∀ p q : Fin 27, p ≠ q →
      (∃ i, containsPt (tri i) p = true ∧ containsPt (tri i) q = true) ∨
      (∃ i, containsPt (duo i) p = true ∧ containsPt (duo i) q = true))
    {L : Flat} (hL : ProperLine L) :
    (∃ i, L = anchorLine (tri i)) ∨ (∃ i, L = anchorLine (duo i)) ∨
      {i : Fin 27 | grid i ∈ L}.Subsingleton := by
  classical
  by_cases hs : {i : Fin 27 | grid i ∈ L}.Subsingleton
  · exact Or.inr (Or.inr hs)
  obtain ⟨i,hi,j,hj,hij⟩ := Set.not_subsingleton_iff.mp hs
  have hLij := line_eq_grid_pair hL hij hi hj
  rcases catalog i j hij with ⟨t,ht,hu⟩ | ⟨t,ht,hu⟩
  · apply Or.inl
    refine ⟨t,hLij.trans ?_⟩
    have hn := tri_nondegenerate t
    exact (line_eq_grid_pair (anchor_proper hn) hij
      ((containsPt_spec _ _ hn).mp ht) ((containsPt_spec _ _ hn).mp hu)).symm
  · apply Or.inr
    apply Or.inl
    refine ⟨t,hLij.trans ?_⟩
    have hn := duo_nondegenerate t
    exact (line_eq_grid_pair (anchor_proper hn) hij
      ((containsPt_spec _ _ hn).mp ht) ((containsPt_spec _ _ hn).mp hu)).symm

end FelixGridTree

-- Planes
namespace FelixGridFinite

def PlaneBlock (a b c : Anchor) : Prop :=
  let n := crossZ (dir a) (subZ (gridZ b.1) (gridZ a.1))
  crossZ (dir a) (dir b) = (0,0,0) ∧ n ≠ (0,0,0) ∧ dotZ n (dir c) = 0 ∧
    dotZ n (subZ (gridZ c.1) (gridZ a.1)) ≠ 0

end FelixGridFinite

-- ClassData
namespace FelixGridFinite

def pairClass : Array (Array Nat) := #[
  #[0,0,0,1,2,49,1,50,2,3,4,51,5,6,52,53,54,55,3,56,4,57,58,59,5,60,6],
  #[0,0,0,61,7,62,63,7,64,65,8,66,67,9,68,69,70,71,72,8,73,74,75,76,77,9,78],
  #[0,0,0,79,10,11,10,80,11,81,12,13,82,14,15,83,84,85,12,86,13,87,88,89,14,90,15],
  #[1,61,79,0,16,16,1,91,92,93,94,95,17,18,96,97,98,99,100,101,102,17,103,18,104,105,106],
  #[2,7,10,16,0,16,10,7,2,107,108,109,110,19,111,112,113,114,115,116,117,118,19,119,120,121,122],
  #[49,62,11,16,16,0,123,124,11,125,126,127,128,20,21,129,130,131,132,133,134,20,135,21,136,137,138],
  #[1,63,10,1,10,123,0,22,22,139,140,141,23,24,142,25,26,143,23,144,24,145,146,147,25,148,26],
  #[50,7,80,91,7,124,22,0,22,149,150,151,152,27,153,154,28,155,156,27,157,158,159,160,161,28,162],
  #[2,64,11,92,2,11,22,22,0,163,164,165,166,29,30,167,31,32,29,168,30,169,170,171,31,172,32],
  #[3,65,81,93,107,125,139,149,163,0,33,33,34,35,173,34,174,35,3,175,176,177,178,179,180,181,182],
  #[4,8,12,94,108,126,140,150,164,33,0,33,183,36,184,185,36,186,12,8,4,187,188,189,190,191,192],
  #[51,66,13,95,109,127,141,151,165,33,33,0,193,37,38,37,194,38,195,196,13,197,198,199,200,201,202],
  #[5,67,82,17,110,128,23,152,166,34,183,193,0,39,39,34,203,204,23,205,206,17,207,208,5,209,210],
  #[6,9,14,18,19,20,24,27,29,35,36,37,39,0,39,37,36,35,29,27,24,20,19,18,14,9,6],
  #[52,68,15,96,111,21,142,153,30,173,184,38,39,39,0,211,212,38,213,214,30,215,216,21,217,218,15],
  #[53,69,83,97,112,129,25,154,167,34,185,37,34,37,211,0,40,40,219,220,221,222,223,224,25,225,226],
  #[54,70,84,98,113,130,26,28,31,174,36,194,203,36,212,40,0,40,227,228,229,230,231,232,31,28,26],
  #[55,71,85,99,114,131,143,155,32,35,186,38,204,35,38,40,40,0,233,234,235,236,237,238,239,240,32],
  #[3,72,12,100,115,132,23,156,29,3,12,195,23,29,213,219,227,233,0,41,41,42,43,241,42,242,43],
  #[56,8,86,101,116,133,144,27,168,175,8,196,205,27,214,220,228,234,41,0,41,243,44,244,245,44,246],
  #[4,73,13,102,117,134,24,157,30,176,4,13,206,24,30,221,229,235,41,41,0,247,45,46,45,248,46],
  #[57,74,87,17,118,20,145,158,169,177,187,197,17,20,215,222,230,236,42,243,247,0,47,47,42,249,250],
  #[58,75,88,103,19,135,146,159,170,178,188,198,207,19,216,223,231,237,43,44,45,47,0,47,45,44,43],
  #[59,76,89,18,119,21,147,160,171,179,189,199,208,18,21,224,232,238,241,244,46,47,47,0,251,252,46],
  #[5,77,14,104,120,136,25,161,31,180,190,200,5,14,217,25,31,239,42,245,45,42,45,251,0,48,48],
  #[60,9,90,105,121,137,148,28,172,181,191,201,209,9,218,225,28,240,242,44,248,249,44,252,48,0,48],
  #[6,78,15,106,122,138,26,162,32,182,192,202,210,6,15,226,26,32,43,246,46,250,43,46,48,48,0]
]

end FelixGridFinite

-- Classify
namespace FelixGridFinite

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def classify (p q : Fin 27) : Sum (Fin 49) (Fin 204) :=
  let n := (pairClass[p.val]!)[q.val]!
  if h : n < 49 then .inl ⟨n,h⟩ else .inr ⟨(n-49)%204, by omega⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def classOk (p q : Fin 27) : Bool :=
  match classify p q with
  | .inl j => containsPt (tri j) p && containsPt (tri j) q
  | .inr j => containsPt (duo j) p && containsPt (duo j) q

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem classified : ∀ (p q : Fin 27), p ≠ q →
    classOk p q = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem classify_pair (p q : Fin 27) (h : p ≠ q) :
    (∃ i, containsPt (tri i) p = true ∧ containsPt (tri i) q = true) ∨
    (∃ i, containsPt (duo i) p = true ∧ containsPt (duo i) q = true) := by
  have hh := classified p q h
  cases e : classify p q with
  | inl j => exact .inl ⟨j,by simpa [classOk,e] using hh⟩
  | inr j => exact .inr ⟨j,by simpa [classOk,e] using hh⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts (m : BitVec 27) : Finset (Fin 27) := Finset.univ.filter (fun i => m.getLsbD i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
@[simp] theorem mem_pts (m : BitVec 27) (i : Fin 27) : i ∈ pts m ↔ m.getLsbD i.val = true := by simp [pts]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tri_card : ∀ i : Fin 49, (pts (triBits i)).card = 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem duo_card : ∀ i : Fin 204, (pts (duoBits i)).card = 2 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pts_inj : Function.Injective pts := by
  intro x y he
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  apply Bool.eq_iff_iff.mpr
  exact (mem_pts x ⟨i,hi⟩).symm.trans (he ▸ mem_pts y ⟨i,hi⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disjoint_pts {x y : BitVec 27} : Disjoint (pts x) (pts y) ↔ x &&& y = 0 := by
  rw [Finset.disjoint_left]
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases hx : x.getLsbD i = true
    · have hy : y.getLsbD i = false := Bool.eq_false_iff.mpr (fun hy => h ((mem_pts x ⟨i,hi⟩).2 hx) ((mem_pts y ⟨i,hi⟩).2 hy))
      simp [hx,hy]
    · simp [Bool.eq_false_iff.mpr hx]
  · intro h i hx hy
    have hh := congrArg (fun b : BitVec 27 => b.getLsbD i.val) h
    have hx' := (mem_pts _ _).mp hx
    have hy' := (mem_pts _ _).mp hy
    simp only [BitVec.getLsbD_and, hx', hy', Bool.and_self] at hh
    simpa using hh

end FelixGridFinite

-- GridFamilies
namespace FelixGridTree
open FelixGridFinite

noncomputable def gridPoints (L : Flat) : Finset (Fin 27) := by
  classical exact Finset.univ.filter (fun i => grid i ∈ L)

@[simp] theorem mem_gridPoints (L : Flat) (i : Fin 27) : i ∈ gridPoints L ↔ grid i ∈ L := by
  classical simp [gridPoints]

noncomputable def triples (S : Finset Flat) := S.filter (fun L => (gridPoints L).card = 3)
noncomputable def doubles (S : Finset Flat) := S.filter (fun L => (gridPoints L).card = 2)
noncomputable def freeLines (S : Finset Flat) := S.filter (fun L => (gridPoints L).card ≤ 1)

def IsContact (L M : Flat) : Prop := L ≠ M ∧ ∃ x : Space, x ∈ L ∧ x ∈ M

theorem tri_gridPoints (i : Fin 49) : gridPoints (anchorLine (tri i)) = pts (triBits i) := by
  ext p
  rw [mem_gridPoints,mem_pts,tri_bits_spec]
  exact (containsPt_spec _ _ (tri_nondegenerate i)).symm

theorem duo_gridPoints (i : Fin 204) : gridPoints (anchorLine (duo i)) = pts (duoBits i) := by
  ext p
  rw [mem_gridPoints,mem_pts,duo_bits_spec]
  exact (containsPt_spec _ _ (duo_nondegenerate i)).symm

theorem classify_support {L : Flat} (hL : ProperLine L) :
    (∃ i, L = anchorLine (tri i)) ∨ (∃ i, L = anchorLine (duo i)) ∨
      (gridPoints L).card ≤ 1 := by
  rcases classify_support_of_catalog classify_pair hL with h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Finset.card_le_one.mpr fun _ hi _ hj =>
      h ((mem_gridPoints ..).mp hi) ((mem_gridPoints ..).mp hj)))

theorem gridPoints_card_le {L : Flat} (hL : ProperLine L) : (gridPoints L).card ≤ 3 := by
  rcases classify_support hL with ⟨i,rfl⟩ | ⟨i,rfl⟩ | h
  · rw [tri_gridPoints,tri_card]
  · rw [duo_gridPoints,duo_card]; decide
  · omega

theorem find_triple {L : Flat} (hp : ProperLine L) (ht : (gridPoints L).card = 3) :
    ∃ i, L = anchorLine (tri i) := by
  rcases classify_support hp with h | ⟨i,rfl⟩ | h
  · exact h
  · rw [duo_gridPoints,duo_card] at ht
    omega
  · omega

theorem find_double {L : Flat} (hp : ProperLine L) (ht : (gridPoints L).card = 2) :
    ∃ i, L = anchorLine (duo i) := by
  rcases classify_support hp with ⟨i,rfl⟩ | h | h
  · rw [tri_gridPoints,tri_card] at ht
    omega
  · exact h
  · omega

theorem grid_coverage {n : ℕ} {a b : Fin n → Space}
    (h : ∀ x y z : Fin 3, ∃ i : Fin n,
      ![(x.val : ℝ),(y.val : ℝ),(z.val : ℝ)] ∈ segment ℝ (a i) (b i)) :
    Set.range grid ⊆ ⋃ i, segment ℝ (a i) (b i) := by
  rintro _ ⟨p,rfl⟩
  exact Set.mem_iUnion.mpr (h ⟨p.val/9, by omega⟩ ⟨p.val/3%3, by omega⟩ ⟨p.val%3, by omega⟩)

end FelixGridTree

-- Count
namespace FelixGridCount

open Finset
open scoped BigOperators

variable {α P : Type*} [DecidableEq α] [DecidableEq P] [Fintype P]

/-- In a covered finite set, each multiply covered point accounts for at most
twice its excess multiplicity. Thus only a few members can touch any other
member at a point of the finite set. -/
theorem overlap_budget (S : Finset α) (inc : α → Finset P)
    (covers : ∀ p : P, ∃ i ∈ S, p ∈ inc i) :
    (S.filter (fun i => ∃ p ∈ inc i, ∃ j ∈ S, j ≠ i ∧ p ∈ inc j)).card +
        2 * Fintype.card P ≤ 2 * ∑ i ∈ S, (inc i).card := by
  classical
  let owners (p : P) := S.filter (fun i => p ∈ inc i)
  let crowded := univ.filter (fun p : P => 2 ≤ (owners p).card)
  have hpos (p : P) : 0 < (owners p).card := by
    obtain ⟨i,hi,hp⟩ := covers p
    exact Finset.card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,hp⟩⟩
  have hbad : S.filter (fun i => ∃ p ∈ inc i, ∃ j ∈ S, j ≠ i ∧ p ∈ inc j)
      ⊆ crowded.biUnion owners := by
    intro i hi
    obtain ⟨hi,p,hp,j,hj,hji,hpj⟩ := mem_filter.mp hi
    have hi' : i ∈ owners p := mem_filter.mpr ⟨hi,hp⟩
    have hj' : j ∈ owners p := mem_filter.mpr ⟨hj,hpj⟩
    have htwo : 1 < (owners p).card := Finset.one_lt_card.mpr ⟨j,hj',i,hi',hji⟩
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,htwo⟩,hi'⟩
  have hinc : ∑ p : P, (owners p).card = ∑ i ∈ S, (inc i).card := by
    calc
      _ = ∑ p : P, ∑ i ∈ S, if p ∈ inc i then 1 else 0 := by
        simp only [owners, Finset.card_eq_sum_ones, Finset.sum_filter]
      _ = ∑ i ∈ S, ∑ p : P, if p ∈ inc i then 1 else 0 := Finset.sum_comm
      _ = _ := by simp
  have hmult : (∑ p ∈ crowded, (owners p).card) + 2 * Fintype.card P ≤
      2 * ∑ p : P, (owners p).card := by
    have single (p : P) :
        (if 2 ≤ (owners p).card then (owners p).card else 0) + 2 ≤ 2 * (owners p).card := by
      have := hpos p
      split <;> omega
    have h := Finset.sum_le_sum (s := (univ : Finset P)) (fun p _ => single p)
    simpa [crowded,Finset.sum_filter,Finset.sum_add_distrib,Finset.mul_sum,Nat.mul_comm] using h
  rw [← hinc]
  exact le_trans (Nat.add_le_add_right ((card_le_card hbad).trans card_biUnion_le) _) hmult

/-- Exclude at most ten anchored lines (each containing exactly two or three
grid points) with no isolated triple. Two triples can meet only on the grid.
The off-grid triple neighbours of any particular double meet pairwise on it. -/
theorem no_ten_anchors (T D : Finset α) (inc : α → Finset P)
    (touch : α → α → Prop) (hdis : Disjoint T D) (hgrid : Fintype.card P = 27)
    (ht : ∀ i ∈ T, (inc i).card = 3) (hd : ∀ i ∈ D, (inc i).card = 2)
    (covers : ∀ p : P, ∃ i ∈ T ∪ D, p ∈ inc i) (limit : T.card + D.card ≤ 10)
    (neighbor : ∀ i ∈ T, ∃ j ∈ T ∪ D, j ≠ i ∧ touch i j)
    (triples : ∀ i ∈ T, ∀ j ∈ T, touch i j → ∃ p ∈ inc i, p ∈ inc j)
    (clique : ∀ d ∈ D, ∀ i ∈ T, ∀ j ∈ T, i ≠ j → touch i d → touch j d →
       Disjoint (inc i) (inc d) → Disjoint (inc j) (inc d) →
       ∃ p ∈ inc i, p ∈ inc j) : False := by
  classical
  let S := T ∪ D
  let Bad := S.filter (fun i => ∃ p ∈ inc i, ∃ j ∈ S, j ≠ i ∧ p ∈ inc j)
  let Solo := T \ Bad
  have bound := overlap_budget S inc covers
  change Bad.card + 2 * Fintype.card P ≤ 2 * ∑ i ∈ T ∪ D, (inc i).card at bound
  rw [hgrid, Finset.sum_union hdis] at bound
  have sumT : ∑ i ∈ T, (inc i).card = T.card * 3 := by rw [Finset.sum_congr rfl ht]; simp
  have sumD : ∑ i ∈ D, (inc i).card = D.card * 2 := by rw [Finset.sum_congr rfl hd]; simp
  rw [sumT,sumD] at bound
  have inT {i} (h : i ∈ Solo) : i ∈ T := (mem_sdiff.mp h).1
  have clean {i} (hi : i ∈ Solo) {j} (hj : j ∈ S) (hne : j ≠ i) :
      Disjoint (inc i) (inc j) := by
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_union_left _ (inT hi), p,hp,j,hj,hne,hp'⟩)
  have fetch (i) (hi : i ∈ Solo) : ∃ d ∈ D, touch i d := by
    obtain ⟨j,hj,hne,hadj⟩ := neighbor i (inT hi)
    rcases mem_union.mp hj with hj' | hj'
    · obtain ⟨p,hp,hp'⟩ := triples i (inT hi) j hj' hadj
      exact False.elim (Finset.disjoint_left.mp (clean hi hj hne) hp hp')
    · exact ⟨j,hj',hadj⟩
  choose f hf hadj using fetch
  have nin {i d} (hi : i ∈ Solo) (hd' : d ∈ D) : d ≠ i := by
    rintro rfl
    exact Finset.disjoint_left.mp hdis (inT hi) hd'
  have inj : Solo.card ≤ D.card := by
    let g : Solo → D := fun i => ⟨f i i.property, hf i i.property⟩
    apply Finset.card_le_card_of_injective (f := g)
    rintro ⟨i,hi⟩ ⟨j,hj⟩ heq
    apply Subtype.ext
    change i = j
    have hij : f i hi = f j hj := congrArg Subtype.val heq
    by_contra hne
    have hi' := hadj i hi
    rw [hij] at hi'
    have hd' := hf j hj
    have hm : f j hj ∈ S := mem_union_right _ hd'
    obtain ⟨p,hp,hp'⟩ := clique (f j hj) hd' i (inT hi) j (inT hj) hne hi'
      (hadj j hj) (clean hi hm (nin hi hd')) (clean hj hm (nin hj hd'))
    exact Finset.disjoint_left.mp (clean hi (mem_union_left _ (inT hj)) (Ne.symm hne)) hp hp'
  have cardT : T.card ≤ Solo.card + Bad.card := by
    have hs : T ⊆ Solo ∪ Bad := by
      intro i hi
      by_cases h : i ∈ Bad
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩)
    exact (card_le_card hs).trans (Finset.card_union_le _ _)
  omega

end FelixGridCount

-- NoAnchored
namespace FelixGridTree
open Finset FelixGridFinite

theorem triples_share {L M : Flat} (hl : ProperLine L) (hm : ProperLine M)
    (ht : (gridPoints L).card = 3) (hu : (gridPoints M).card = 3)
    (h : IsContact L M) : ∃ p ∈ gridPoints L, p ∈ gridPoints M := by
  obtain ⟨i,rfl⟩ := find_triple hl ht
  obtain ⟨j,rfl⟩ := find_triple hm hu
  obtain ⟨hne,p,hp,hq⟩ := h
  have hy := tri_shared i j (crossing_of_real (tri_nondegenerate i) (tri_nondegenerate j) hne hp hq)
  simp only [tri_gridPoints]
  exact Finset.not_disjoint_iff.mp (fun hd => hy (disjoint_pts.mp hd))

theorem double_neighbors_share {D L M : Flat} (hd : ProperLine D) (hl : ProperLine L) (hm : ProperLine M)
    (hD : (gridPoints D).card = 2) (hL : (gridPoints L).card = 3) (hM : (gridPoints M).card = 3)
    (hc : IsContact L D) (hc' : IsContact M D)
    (hdis : Disjoint (gridPoints L) (gridPoints D)) (hdis' : Disjoint (gridPoints M) (gridPoints D)) :
    ∃ p ∈ gridPoints L, p ∈ gridPoints M := by
  obtain ⟨d,rfl⟩ := find_double hd hD
  obtain ⟨i,rfl⟩ := find_triple hl hL
  obtain ⟨j,rfl⟩ := find_triple hm hM
  obtain ⟨hne,p,hp,hq⟩ := hc
  obtain ⟨hne',p',hp',hq'⟩ := hc'
  have h1 := crossing_of_real (duo_nondegenerate d) (tri_nondegenerate i) hne.symm hq hp
  have h2 := crossing_of_real (duo_nondegenerate d) (tri_nondegenerate j) hne'.symm hq' hp'
  simp only [tri_gridPoints,duo_gridPoints] at hdis hdis' ⊢
  have h3 := external_of_crossing d i h1 (disjoint_pts.mp hdis.symm)
  have h4 := external_of_crossing d j h2 (disjoint_pts.mp hdis'.symm)
  exact Finset.not_disjoint_iff.mp (fun hh => external_clique d i j h3 h4 (disjoint_pts.mp hh))

theorem has_neighbor_of_cover {S : Finset Flat} (hc : (contactGraph S).Connected)
    (hcover : ∀ i : Fin 27, ∃ L ∈ S, grid i ∈ L) {L : Flat} (hm : L ∈ S) (hp : ProperLine L) :
    ∃ M ∈ S, M ≠ L ∧ IsContact L M := by
  classical
  have hlt : (gridPoints L).card < (univ : Finset (Fin 27)).card := by
    have := gridPoints_card_le hp
    simpa only [card_univ,Fintype.card_fin] using (show (gridPoints L).card < 27 by omega)
  obtain ⟨p,_,hn⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨K,hK,hpK⟩ := hcover p
  have hne : L ≠ K := by rintro rfl; exact hn ((mem_gridPoints ..).mpr hpK)
  let : Nontrivial ↥S := ⟨⟨⟨L,hm⟩,⟨K,hK⟩,fun he => hne (congrArg Subtype.val he)⟩⟩
  obtain ⟨M,hnM,p',hp',hq'⟩ := hc.preconnected.exists_adj_of_nontrivial ⟨L,hm⟩
  have hmne : L ≠ M.val := fun he => hnM (Subtype.ext he)
  exact ⟨M.val,M.property,hmne.symm,hmne,p',hp',hq'⟩

theorem no_all_anchored (S : Finset Flat) (hp : ∀ L ∈ S, ProperLine L)
    (hc : (contactGraph S).Connected) (hcover : ∀ i : Fin 27, ∃ L ∈ S, grid i ∈ L)
    (hcard : S.card ≤ 10) (hfree : freeLines S = ∅) : False := by
  classical
  have dis : Disjoint (triples S) (doubles S) := by
    apply disjoint_left.mpr
    intro L hL hM
    have := (mem_filter.mp hL).2
    have := (mem_filter.mp hM).2
    omega
  have partition : triples S ∪ doubles S = S := by
    ext L
    constructor
    · intro h
      exact (mem_union.mp h).elim (fun x => (mem_filter.mp x).1) (fun x => (mem_filter.mp x).1)
    · intro h
      have hn : ¬(gridPoints L).card ≤ 1 := by
        intro h1
        have hm : L ∈ freeLines S := mem_filter.mpr ⟨h,h1⟩
        simp [hfree] at hm
      have := gridPoints_card_le (hp L h)
      rcases (show (gridPoints L).card = 3 ∨ (gridPoints L).card = 2 by omega) with h3|h2
      · exact mem_union_left _ (mem_filter.mpr ⟨h,h3⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨h,h2⟩)
  apply FelixGridCount.no_ten_anchors (triples S) (doubles S) gridPoints IsContact dis (Fintype.card_fin 27)
    (fun _ h => (mem_filter.mp h).2) (fun _ h => (mem_filter.mp h).2)
  · intro p
    obtain ⟨L,hL,hg⟩ := hcover p
    exact ⟨L,by rwa [partition],(mem_gridPoints ..).mpr hg⟩
  · rwa [← card_union_of_disjoint dis,partition]
  · intro L hL
    rw [partition]
    exact has_neighbor_of_cover hc hcover (mem_filter.mp hL).1 (hp _ (mem_filter.mp hL).1)
  · intro L hL M hM
    exact triples_share (hp _ (mem_filter.mp hL).1) (hp _ (mem_filter.mp hM).1)
      (mem_filter.mp hL).2 (mem_filter.mp hM).2
  · intro D hD L hL M hM _
    exact double_neighbors_share (hp _ (mem_filter.mp hD).1) (hp _ (mem_filter.mp hL).1)
      (hp _ (mem_filter.mp hM).1) (mem_filter.mp hD).2 (mem_filter.mp hL).2 (mem_filter.mp hM).2

end FelixGridTree

-- NoTransversal
namespace FelixGridTree
open scoped Matrix
open AffineSubspace

private theorem projected_line {p q x N : Space} (hx : x ∈ line[ℝ,p,q])
    (hd : N ⬝ᵥ (q-p) = 0) : N ⬝ᵥ x = N ⬝ᵥ p := by
  obtain ⟨t,ht⟩ := line_parameter.mp hx
  rw [← ht, dotProduct_add, dotProduct_smul, hd, smul_zero, zero_add]

theorem transversal_planes_real (a a' b b' c c' : Space)
    (hp : crossProduct (a'-a) (b'-b) = 0)
    (hN : crossProduct (a'-a) (b-a) ≠ 0)
    (hc : crossProduct (a'-a) (b-a) ⬝ᵥ (c'-c) = 0)
    (hgap : crossProduct (a'-a) (b-a) ⬝ᵥ (c-a) ≠ 0)
    {T : Flat} (hT : ProperLine T) {x y z : Space}
    (hxT : x ∈ T) (hx : x ∈ line[ℝ,a,a']) (hyT : y ∈ T) (hy : y ∈ line[ℝ,b,b'])
    (hzT : z ∈ T) (hz : z ∈ line[ℝ,c,c']) : False := by
  let N := crossProduct (a'-a) (b-a)
  have hyx : x ≠ y := by
    rintro rfl
    obtain ⟨t,ht⟩ := line_parameter.mp hx
    obtain ⟨u,hu⟩ := line_parameter.mp hy
    have he : b-a = t • (a'-a) - u • (b'-b) := by
      linear_combination (norm := module) hu - ht
    apply hN
    rw [he, map_sub, map_smul, map_smul, cross_self, hp, smul_zero, smul_zero, sub_zero]
  have hA : N ⬝ᵥ (a'-a) = 0 := by
    rw [dotProduct_comm]
    exact dot_self_cross _ _
  have hbase : N ⬝ᵥ b = N ⬝ᵥ a := by
    apply sub_eq_zero.mp
    rw [← dotProduct_sub, dotProduct_comm]
    exact dot_cross_self _ _
  have hB : N ⬝ᵥ (b'-b) = 0 := by
    rw [dotProduct_comm, show N = _ from rfl, triple_product_permutation, triple_product_permutation]
    rw [← cross_anticomm, hp, neg_zero, dotProduct_zero]
  have hpX := projected_line hx hA
  have hpY := (projected_line hy hB).trans hbase
  have hpZ := projected_line hz hc
  have hxy : T = line[ℝ,x,y] := by
    obtain ⟨p,q,_,rfl⟩ := hT
    exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hxT hyT hyx).symm
  rw [hxy] at hzT
  have hD : N ⬝ᵥ (y-x) = 0 := by rw [dotProduct_sub,hpX,hpY,sub_self]
  have hcontr := projected_line hzT hD
  exact hgap (by change N ⬝ᵥ (c-a) = 0; rw [dotProduct_sub,← hpZ,hcontr,hpX,sub_self])

open FelixGridFinite

private def embedVec (x : VecZ) : Space := embed (vec x)

private theorem ev_sub (x y : VecZ) :
    embedVec (subZ x y) = embedVec x - embedVec y := by simp [embedVec,vec_sub,embed_sub]

private theorem ev_cross (x y : VecZ) :
    embedVec (crossZ x y) = crossProduct (embedVec x) (embedVec y) := by
  simp [embedVec,vec_cross,embed_cross]

private theorem ev_dot (x y : VecZ) :
    (dotZ x y : ℝ) = embedVec x ⬝ᵥ embedVec y := by simp [embedVec,vec_dot,embed_dot]

private theorem ev_grid (p : Fin 27) : embedVec (gridZ p) = grid p := by
  simp [embedVec,vec_grid,embed_grid]

private theorem ev_zero : embedVec (0,0,0) = 0 := by simp [embedVec,vec_zero]

private theorem ev_inj : Function.Injective embedVec := embed_injective.comp vec_injective

theorem no_transversal {a b c : Anchor} (h : PlaneBlock a b c)
    {T : Flat} (hT : ProperLine T) {x y z : Space}
    (hxT : x ∈ T) (hx : x ∈ anchorLine a) (hyT : y ∈ T) (hy : y ∈ anchorLine b)
    (hzT : z ∈ T) (hz : z ∈ anchorLine c) : False := by
  obtain ⟨hp,hn,hc,hgap⟩ := h
  apply transversal_planes_real _ _ _ _ _ _ _ _ _ _ hT hxT hx hyT hy hzT hz
  · simpa only [ev_cross,ev_sub,ev_grid,ev_zero,dir] using congrArg embedVec hp
  · intro he
    apply hn
    apply ev_inj
    simpa only [ev_cross,ev_sub,ev_grid,ev_zero,dir] using he
  · have he := congrArg (fun z : ℤ => (z : ℝ)) hc
    simpa only [ev_dot,ev_cross,ev_sub,ev_grid,Int.cast_zero,dir] using he
  · intro he
    apply hgap
    apply Int.cast_injective (α := ℝ)
    simpa only [ev_dot,ev_cross,ev_sub,ev_grid,Int.cast_zero,dir] using he

end FelixGridTree

-- Packing
namespace FelixGridCount
open Finset
open scoped BigOperators

variable {α P : Type*} [DecidableEq α] [DecidableEq P]

omit [DecidableEq α] [DecidableEq P] in
theorem total_card_of_uniform (T : Finset α) (inc : α → Finset P) {k : ℕ}
    (h : ∀ i ∈ T, (inc i).card = k) : (∑ i ∈ T, (inc i).card) = T.card * k := by
  rw [Finset.sum_congr rfl h]
  simp

/-- Deleting a line that intersects another removes at most two points of a triple. -/
theorem union_erase_overlap (T : Finset α) (inc : α → Finset P) {a b : α}
    (ha : a ∈ T) (hb : b ∈ T) (hab : b ≠ a) {p : P} (hpa : p ∈ inc a) (hpb : p ∈ inc b) :
    (T.biUnion inc).card + 1 ≤ ((T.erase a).biUnion inc).card + (inc a).card := by
  let U := (T.erase a).biUnion inc
  have memU : p ∈ U := mem_biUnion.mpr ⟨b,mem_erase.mpr ⟨hab,hb⟩,hpb⟩
  have split : T.biUnion inc = U ∪ inc a := by
    rw [← Finset.insert_erase ha, Finset.biUnion_insert]
    simp [U, union_comm]
  rw [split]
  have h := Finset.card_union_add_card_inter U (inc a)
  have hp : 0 < (U ∩ inc a).card := Finset.card_pos.mpr ⟨p, mem_inter.mpr ⟨memU,hpa⟩⟩
  change (U ∪ inc a).card + 1 ≤ U.card + (inc a).card
  omega

theorem disjoint_of_full (T : Finset α) (inc : α → Finset P) {k : ℕ}
    (h : ∀ i ∈ T, (inc i).card = k) (hfull : T.card * k ≤ (T.biUnion inc).card) :
    ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (inc i) (inc j) := by
  intro i hi j hj hij
  apply disjoint_left.mpr
  intro p hpi hpj
  have hdrop := union_erase_overlap T inc hi hj hij.symm hpi hpj
  have hs := total_card_of_uniform (T.erase i) inc (k := k) (fun u hu => h u (Finset.mem_of_mem_erase hu))
  have hsmall : ((T.erase i).biUnion inc).card ≤ (T.erase i).card * k := hs ▸ Finset.card_biUnion_le
  have heq : (T.erase i).card + 1 = T.card := Finset.card_erase_add_one hi
  rw [← heq, Nat.add_mul, Nat.one_mul] at hfull
  rw [h i hi] at hdrop
  omega

/-- At most one repeated incidence among nine triples leaves a disjoint eight-pack. -/
theorem eight_of_nine (T : Finset α) (inc : α → Finset P)
    (ht : T.card = 9) (h : ∀ i ∈ T, (inc i).card = 3) (hc : 26 ≤ (T.biUnion inc).card) :
    ∃ A ⊆ T, A.card = 8 ∧ ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (inc i) (inc j) := by
  classical
  by_cases occupied : ∃ a ∈ T, ∃ b ∈ T, b ≠ a ∧ ∃ p ∈ inc a, p ∈ inc b
  · obtain ⟨a,ha,b,hb,hba,p,hpa,hpb⟩ := occupied
    refine ⟨T.erase a, Finset.erase_subset _ _, ?_, ?_⟩
    · simp [Finset.card_erase_of_mem ha,ht]
    · apply disjoint_of_full _ _ (fun i hi => h i (mem_of_mem_erase hi))
      have hh := union_erase_overlap T inc ha hb hba hpa hpb
      rw [h a ha] at hh
      rw [Finset.card_erase_of_mem ha,ht]
      omega
  · obtain ⟨a,ha⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
    refine ⟨T.erase a, Finset.erase_subset _ _, by simp [Finset.card_erase_of_mem ha,ht], ?_⟩
    intro i hi j hj hij
    exact disjoint_left.mpr fun p hpi hpj => occupied
      ⟨i,mem_of_mem_erase hi,j,mem_of_mem_erase hj,hij.symm,p,hpi,hpj⟩

/-- Split the support-line budget by the number of covered grid points. -/
theorem anchor_budget {t d f : ℕ} (hl : t+d+f ≤ 10) (hc : 27 ≤ 3*t+2*d+f) :
    f=0 ∨ (f=1 ∧ ((t=8 ∧ d=1) ∨ (t=9 ∧ d=0))) := by omega

end FelixGridCount

-- OneFree
namespace FelixGridCount

open Finset
open scoped BigOperators
variable {α P : Type*} [DecidableEq α] [DecidableEq P]

omit [DecidableEq α] in
theorem union_capacity (S : Finset α) (inc : α → Finset P) {k : ℕ}
    (small : ∀ i ∈ S, (inc i).card ≤ k) :
    (S.biUnion inc).card ≤ S.card * k := by
  exact Finset.card_biUnion_le.trans <|
    calc
      _ ≤ ∑ _i ∈ S, k := Finset.sum_le_sum small
      _ = _ := by simp

theorem union_remove (S : Finset α) (inc : α → Finset P) {i : α} (hi : i ∈ S) :
    (S.biUnion inc).card ≤ ((S.erase i).biUnion inc).card + (inc i).card := by
  calc
    _ = (inc i ∪ (S.erase i).biUnion inc).card := by
      conv_lhs => rw [← Finset.insert_erase hi, Finset.biUnion_insert]
    _ ≤ _ := by simpa [Nat.add_comm] using Finset.card_union_le (inc i) ((S.erase i).biUnion inc)

theorem saturated (S : Finset α) (inc : α → Finset P) {k : ℕ}
    (small : ∀ i ∈ S, (inc i).card ≤ k)
    (saturates : S.card * k ≤ (S.biUnion inc).card) :
    (∀ i ∈ S, (inc i).card = k) ∧
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (inc i) (inc j)) := by
  have sizes : ∀ i ∈ S, (inc i).card = k := by
    intro i hi
    have hs := union_capacity (S.erase i) inc (k := k) fun j hj => small j (mem_of_mem_erase hj)
    have hd := union_remove S inc hi
    have he := Finset.card_erase_add_one hi
    rw [← he, Nat.add_mul, Nat.one_mul] at saturates
    have := small i hi
    omega
  exact ⟨sizes,disjoint_of_full S inc sizes saturates⟩

/-- Nine sets of capacity three covering at least 26 points have a disjoint
eight-pack of full triples. If one is smaller, erase it. -/
theorem eight_from_capacity (H : Finset α) (inc : α → Finset P)
    (hsize : H.card = 9) (small : ∀ i ∈ H, (inc i).card ≤ 3)
    (hc : 26 ≤ (H.biUnion inc).card) :
    ∃ A ⊆ H, A.card = 8 ∧ (∀ i ∈ A, (inc i).card = 3) ∧
      ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (inc i) (inc j) := by
  classical
  by_cases full : ∀ i ∈ H, (inc i).card = 3
  · obtain ⟨A,hA,hk,hD⟩ := eight_of_nine H inc hsize full hc
    exact ⟨A,hA,hk,fun i hi => full i (hA hi),hD⟩
  · obtain ⟨i,hi,hshort⟩ := not_forall.mp full
      |>.imp (fun i h => by simpa only [Classical.not_imp] using h)
    have hnum : (H.erase i).card = 8 := by simp [Finset.card_erase_of_mem hi,hsize]
    have rm := union_remove H inc hi
    have := small i hi
    have sat : (H.erase i).card * 3 ≤ ((H.erase i).biUnion inc).card := by rw [hnum]; omega
    obtain ⟨hs,hd⟩ := saturated (H.erase i) inc (fun j hj => small j (mem_of_mem_erase hj)) sat
    exact ⟨H.erase i, Finset.erase_subset _ _, hnum, hs, hd⟩

end FelixGridCount

-- TileSearch
namespace FelixGridFinite
abbrev Board := BitVec 27
abbrev TripleSet := BitVec 49

/-- A tile through the greatest set bit of the board is the next part of a disjoint cover.
A single square can be specified when the number of missing points is prescribed. -/
def tileSearch (accept : TripleSet → Board → Bool) :
    Nat → Nat → Board → TripleSet → Board → Bool
  | 0, h, b, lines, holes => h != 0 || b != 0 || accept lines holes
  | k+1, h, b, lines, holes =>
    if b == 0 then true else
    let p := BitVec.twoPow 27 b.toNat.log2
    let neighbors := tripleRows[p.toNat.log2]?.getD []
    neighbors.all (fun (m, label) =>
      (m &&& b) != m || tileSearch accept k h (b ^^^ m) (lines ||| label) holes) &&
    match h with
    | 0 => true
    | h'+1 => tileSearch accept k h' (b ^^^ p) lines (holes ||| p)

def extendable : TripleSet → Board → Bool := fun _ holes => triMask.contains holes.toNat
def listed : TripleSet → Board → Bool := fun lines _ => partitions.contains lines.toNat

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem full_catalog : tileSearch listed 9 0 (-1) 0 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eight_extend : tileSearch extendable 11 3 (-1) 0 0 = true := by decide +kernel

end FelixGridFinite

-- SearchSound
namespace FelixGridFinite
abbrev Pieces := Sum (Fin 49) (Fin 27)
local instance : BEq Pieces := ⟨fun p q => decide (p=q)⟩
local instance : LawfulBEq Pieces where
  eq_of_beq := by intro p q h; exact of_decide_eq_true h
  rfl := by intro p; exact decide_eq_true rfl
private theorem first_zero (a b : BitVec 27) (h : a ||| b = 0) : a = 0 := (BitVec.or_eq_zero_iff.mp h).1
private theorem remove_first (a b : BitVec 27) (h : a &&& b = 0) : (a ||| b) ^^^ a = b := by
  ext i hi
  have hh := congrArg (fun x : BitVec 27 => x[i]) h
  simp only [BitVec.getElem_and,BitVec.getElem_zero] at hh
  simp only [BitVec.getElem_xor,BitVec.getElem_or]
  cases ha : a[i] <;> cases hb : b[i] <;> simp_all
private theorem first_contained (a b : BitVec 27) : a &&& (a ||| b) = a := by
  ext i hi
  simp only [BitVec.getElem_and,BitVec.getElem_or]
  cases ha : a[i] <;> simp
def cell (j : Fin 27) : Board := 1 <<< j.val
def tile (i : Fin 49) : Board := BitVec.ofNat 27 triMask[i.val]!
def identifier (i : Fin 49) : TripleSet := 1 <<< i.val
def piecesMask : Pieces → Board := Sum.elim tile cell
def pickedMask : Pieces → TripleSet := Sum.elim identifier (fun _ => 0)
def holesMask : Pieces → Board := Sum.elim (fun _ => 0) cell
def dots : Pieces → Bool := Sum.elim (fun _ => false) (fun _ => true)
def unite {α : Type*} {w : ℕ} (f : α → BitVec w) : List α → BitVec w
  | [] => 0
  | x :: xs => f x ||| unite f xs

theorem unite_perm {α : Type*} {w : ℕ} (f : α → BitVec w) {s t : List α}
    (h : s.Perm t) : unite f s = unite f t := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [unite,ih]
  | swap a b t => simp only [unite]; ac_rfl
  | trans _ _ ih ih' => exact ih.trans ih'

def Separate (p q : Pieces) := piecesMask p &&& piecesMask q = 0

private theorem pieces_ne : ∀ p : Pieces, piecesMask p ≠ 0 := by decide +kernel

private theorem apart_tail {p : Pieces} {s : List Pieces}
    (h : ∀ q ∈ s, Separate p q) : piecesMask p &&& unite piecesMask s = 0 := by
  induction s with
  | nil => simp [unite]
  | cons q s ih =>
    rw [unite, BitVec.and_or_distrib_left, show piecesMask p &&& piecesMask q = 0 from
      h q List.mem_cons_self, ih (fun r hr => h r (List.mem_cons_of_mem _ hr))]
    simp

private theorem pick_mem {b p : Board} {s : List Pieces}
    (he : b = unite piecesMask s) (h : b &&& p ≠ 0) :
    ∃ q ∈ s, piecesMask q &&& p ≠ 0 := by
  subst b
  induction s with
  | nil => simp [unite] at h
  | cons q s ih =>
    by_cases he : piecesMask q &&& p = 0
    · obtain ⟨r,hr,hp⟩ := ih (by simpa [unite,BitVec.and_or_distrib_right,he] using h)
      exact ⟨r,List.mem_cons_of_mem _ hr,hp⟩
    · exact ⟨q,List.mem_cons_self,he⟩

private theorem some_pivot (b : Board) (hb : b ≠ 0) :
    ∃ j : Fin 27, BitVec.twoPow 27 b.toNat.log2 = cell j ∧ b &&& cell j ≠ 0 := by
  have hn : b.toNat ≠ 0 := fun he => hb (BitVec.eq_of_toNat_eq he)
  let j : Fin 27 := ⟨_, (Nat.log2_lt hn).mpr b.isLt⟩
  refine ⟨j,rfl,?_⟩
  change b &&& BitVec.twoPow 27 j.val ≠ 0
  rw [BitVec.and_twoPow,show b.getLsbD j.val = true from Nat.testBit_log2 hn]
  exact (pieces_ne (.inr j))

private theorem row_mem : ∀ (i : Fin 49) (j : Fin 27), tile i &&& cell j ≠ 0 →
    (tile i,identifier i) ∈ (tripleRows[(cell j).toNat.log2]?.getD []) := by decide +kernel
private theorem cell_separate : ∀ i j : Fin 27, cell i &&& cell j ≠ 0 → cell i = cell j := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem search_complete (good : TripleSet → Board → Bool) (s : List Pieces)
    (disjoint : s.Pairwise Separate) (prev : TripleSet) (holes : Board)
    (test : tileSearch good s.length (s.countP dots) (unite piecesMask s) prev holes = true) :
    good (prev ||| unite pickedMask s) (holes ||| unite holesMask s) = true := by
  classical
  generalize kEq : s.length = fuel
  induction fuel using Nat.strong_induction_on generalizing s prev holes with
  | h k ih =>
    cases k with
    | zero =>
      have he : s = [] := List.length_eq_zero_iff.mp kEq
      subst s
      simpa [unite,tileSearch] using test
    | succ n =>
      let b := unite piecesMask s
      have hex : s ≠ [] := by intro hh; simp [hh] at kEq
      obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil s hex
      have hb : b ≠ 0 := by
        have hp := unite_perm piecesMask (List.perm_cons_erase hr)
        intro h0
        have hz : piecesMask r ||| unite piecesMask (s.erase r) = 0 := by simpa [b,unite] using hp.symm.trans h0
        exact pieces_ne r (first_zero _ _ hz)
      obtain ⟨j,hj,hbP⟩ := some_pivot b hb
      obtain ⟨v,hv,hvp⟩ := pick_mem (s := s) (rfl : b = _) hbP
      let t := s.erase v
      have perm : s.Perm (v :: t) := List.perm_cons_erase hv
      have sep := (List.Perm.pairwise_iff (fun {a b} (h : Separate a b) => by
        simpa [Separate,BitVec.and_comm] using h) perm).mp disjoint
      obtain ⟨vsep,tsep⟩ := List.pairwise_cons.mp sep
      have hb' : b = piecesMask v ||| unite piecesMask t := unite_perm piecesMask perm
      have hdis := apart_tail vsep
      have excl : b ^^^ piecesMask v = unite piecesMask t := by rw [hb']; exact remove_first _ _ hdis
      have contained : piecesMask v &&& b = piecesMask v := by rw [hb']; exact first_contained _ _
      have ht : t.length = n := by have hh := perm.length_eq; simp [kEq] at hh; omega
      have hc := perm.countP_eq dots
      have hp := unite_perm pickedMask perm
      have hh := unite_perm holesMask perm
      change tileSearch good s.length (s.countP dots) b prev holes = true at test
      rw [kEq, tileSearch, if_neg (by simpa using hb), hj, Bool.and_eq_true] at test
      have lesser := ih n (by omega)
      cases v with
      | inl i =>
        have hm := List.all_eq_true.mp test.1 (tile i,identifier i) (row_mem i j hvp)
        change tile i &&& b = tile i at contained
        change b ^^^ tile i = unite piecesMask t at excl
        have hc' : s.countP dots = t.countP dots := by simpa [List.countP_cons,dots] using hc
        simp only [contained, bne_self_eq_false, Bool.false_or,excl,hc',← ht] at hm
        have hz := lesser t tsep (prev ||| identifier i) holes hm ht
        rw [hp,hh]
        simpa [unite,pickedMask,holesMask,BitVec.or_assoc] using hz
      | inr i =>
        have he := cell_separate i j hvp
        have hc' : s.countP dots = t.countP dots + 1 := by simpa [List.countP_cons,dots] using hc
        have hm := test.2
        change b ^^^ cell i = unite piecesMask t at excl
        rw [hc', ← he] at hm
        simp only [excl,← ht] at hm
        have hz := lesser t tsep prev (holes ||| cell i) hm ht
        rw [hp,hh]
        simpa [unite,pickedMask,holesMask,BitVec.or_assoc] using hz

end FelixGridFinite

-- PackCorollary
namespace FelixGridFinite
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def tPts (i : Fin 49) := pts (triBits i)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def leftover (S : Finset (Fin 49)) : Finset (Fin 27) := Finset.univ \ S.biUnion tPts

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
private theorem cell_spec : ∀ i j : Fin 27, (cell i).getLsbD j.val = decide (i=j) := by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
private theorem id_spec : ∀ i j : Fin 49, (identifier i).getLsbD j.val = decide (i=j) := by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
private theorem cell_nat (i j : Fin 27) : (cell i)[j.val] = decide (i=j) := by simpa using cell_spec i j
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
private theorem id_nat (i j : Fin 49) : (identifier i)[j.val] = decide (i=j) := by simpa using id_spec i j
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
private theorem all_board : ∀ i : Fin 27, ((-1) : Board).getLsbD i = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem unite_spec {w : ℕ} {α : Type*} (f : α → BitVec w) (s : List α) (i : ℕ) :
    (unite f s).getLsbD i = true ↔ ∃ p ∈ s, (f p).getLsbD i = true := by
  induction s with
  | nil => simp [unite]
  | cons a s ih => simp [unite,BitVec.getLsbD_or,ih]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
private noncomputable def parts (S : Finset (Fin 49)) (H : Finset (Fin 27)) : List Pieces :=
  S.toList.map Sum.inl ++ H.toList.map Sum.inr

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
private theorem board_spec (S : Finset (Fin 49)) :
    unite piecesMask (parts S (leftover S)) = -1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [all_board ⟨j,hj⟩,unite_spec]
  by_cases h : (⟨j,hj⟩ : Fin 27) ∈ S.biUnion tPts
  · obtain ⟨i,hi,hp⟩ := Finset.mem_biUnion.mp h
    exact ⟨.inl i, by simp [parts,hi], (mem_pts _ _).mp hp⟩
  · have hg : (⟨j,hj⟩ : Fin 27) ∈ leftover S := by simp [leftover,h]
    exact ⟨.inr ⟨j,hj⟩, by simp [parts,hg],by simpa [piecesMask] using cell_spec ⟨j,hj⟩ ⟨j,hj⟩⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
private theorem parts_sep (S : Finset (Fin 49))
    (hs : (↑S : Set (Fin 49)).PairwiseDisjoint tPts) :
    (parts S (leftover S)).Pairwise Separate := by
  rw [parts,List.pairwise_append,List.pairwise_map,List.pairwise_map]
  refine ⟨S.nodup_toList.pairwise_of_forall_ne ?_,
    (leftover S).nodup_toList.pairwise_of_forall_ne ?_,?_⟩
  · intro i hi j hj hne
    exact disjoint_pts.mp (hs (Finset.mem_toList.mp hi) (Finset.mem_toList.mp hj) hne)
  · intro i _ j _ hne
    apply disjoint_pts.mp
    rw [Finset.disjoint_left]
    intro k hi hj
    have eq1 := (cell_spec i k).symm.trans ((mem_pts _ k).mp hi)
    have eq2 := (cell_spec j k).symm.trans ((mem_pts _ k).mp hj)
    exact hne ((of_decide_eq_true eq1).trans (of_decide_eq_true eq2).symm)
  · intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    apply disjoint_pts.mp
    rw [Finset.disjoint_left]
    intro k hx hy
    have he := of_decide_eq_true ((cell_spec j k).symm.trans ((mem_pts _ k).mp hy))
    subst k
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hj)).2 (Finset.mem_biUnion.mpr ⟨i,Finset.mem_toList.mp hi,hx⟩)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
private theorem holes_eq (S : Finset (Fin 49)) (H : Finset (Fin 27)) :
    pts (unite holesMask (parts S H)) = H := by
  ext j
  rw [mem_pts,unite_spec]
  simp [parts,List.mem_append,List.mem_map,holesMask,cell_nat]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
private theorem picked_eq (S : Finset (Fin 49)) (H : Finset (Fin 27)) (j : Fin 49) :
    (unite pickedMask (parts S H)).getLsbD j.val = true ↔ j ∈ S := by
  rw [unite_spec]
  simp [parts,List.mem_append,List.mem_map,pickedMask,id_nat]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
private theorem parts_count (S : Finset (Fin 49)) (H : Finset (Fin 27)) :
    (parts S H).countP dots = H.card := by
  simp [parts,List.countP_append,List.countP_map,dots,Function.comp_def]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
private theorem left_card (S : Finset (Fin 49)) (hs : (↑S : Set (Fin 49)).PairwiseDisjoint tPts) :
    (leftover S).card = 27 - S.card * 3 := by
  rw [leftover,Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_biUnion hs]
  simp [tPts,tri_card,Nat.mul_comm]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem eight_complete (S : Finset (Fin 49)) (hc : S.card = 8)
    (hs : (↑S : Set (Fin 49)).PairwiseDisjoint tPts) :
    ∃ i : Fin 49, tPts i = leftover S := by
  let H := leftover S
  let ps := parts S H
  have hH : H.card = 3 := by rw [show H = leftover S from rfl,left_card S hs,hc]
  have len : ps.length = 11 := by simp [ps,parts,hH,hc]
  have dot : ps.countP dots = 3 := (parts_count S H).trans hH
  have chk := search_complete extendable ps (parts_sep S hs) 0 0
    (by rw [len,dot,show unite piecesMask ps = -1 from board_spec S]; exact eight_extend)
  have ok : (unite holesMask ps).toNat ∈ triMask := Array.contains_iff_mem.mp (by simpa [extendable] using chk)
  obtain ⟨n,hn,en⟩ := Array.mem_iff_getElem.mp ok
  have hn' : n < 49 := hn
  refine ⟨⟨n,hn'⟩,?_⟩
  have he : triBits ⟨n,hn'⟩ = unite holesMask ps := by
    change BitVec.ofNat 27 triMask[n]! = _
    rw [getElem!_pos (c:=triMask) (i:=n) hn, en, BitVec.ofNat_toNat]
    simp
  exact (congrArg pts he).trans (holes_eq S H)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def witness (k : Fin 27) : Fin 49 × Fin 49 × Fin 49 :=
  let abc := planeWitness[k.val]!
  (⟨abc.1%49,by omega⟩,⟨abc.2.1%49,by omega⟩,⟨abc.2.2.1%49,by omega⟩)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def witnessOK (k : Fin 27) : Prop :=
  let w := witness k
  let b := BitVec.ofNat 49 partitions[k.val]!
  b.getLsbD w.1.val = true ∧ b.getLsbD w.2.1.val = true ∧ b.getLsbD w.2.2.val = true ∧
    PlaneBlock (tri w.1) (tri w.2.1) (tri w.2.2)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
instance (k : Fin 27) : Decidable (witnessOK k) := by unfold witnessOK PlaneBlock; infer_instance
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
private theorem witnesses : ∀ k : Fin 27, witnessOK k := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem nine_blocked (S : Finset (Fin 49)) (hc : S.card = 9)
    (hs : (↑S : Set (Fin 49)).PairwiseDisjoint tPts) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, PlaneBlock (tri a) (tri b) (tri c) := by
  let H := leftover S
  let ps := parts S H
  have hH : H.card = 0 := by rw [show H = leftover S from rfl,left_card S hs,hc]
  have len : ps.length = 9 := by simp [ps,parts,hH,hc]
  have dot : ps.countP dots = 0 := (parts_count S H).trans hH
  have chk := search_complete listed ps (parts_sep S hs) 0 0
    (by rw [len,dot,show unite piecesMask ps = -1 from board_spec S]; exact full_catalog)
  have ok : (unite pickedMask ps).toNat ∈ partitions := Array.contains_iff_mem.mp (by simpa [listed] using chk)
  obtain ⟨n,hn,en⟩ := Array.mem_iff_getElem.mp ok
  let k : Fin 27 := ⟨n,hn⟩
  have eqb : BitVec.ofNat 49 partitions[k.val]! = unite pickedMask ps := by
    change BitVec.ofNat 49 partitions[n]! = _
    rw [getElem!_pos (c:=partitions) (i:=n) hn,en,BitVec.ofNat_toNat]
    simp
  obtain ⟨ha,hb,hd,hp⟩ := witnesses k
  rw [eqb] at ha hb hd
  exact ⟨_,(picked_eq S H _).mp ha,_,(picked_eq S H _).mp hb,_,(picked_eq S H _).mp hd,hp⟩

end FelixGridFinite

-- FlatPack
namespace FelixGridTree
open FelixGridFinite
open scoped Classical
private theorem bits_inj : ∀ i j : Fin 49, triBits i = triBits j → i = j := by decide +kernel

private def gLine (i : Fin 49) := anchorLine (tri i)
private theorem gLine_inj : Function.Injective gLine := by
  intro i j h
  exact bits_inj i j (pts_inj (by simpa [gLine,tri_gridPoints] using congrArg gridPoints h))

private noncomputable def indexed (A : Finset Flat) : Finset (Fin 49) := by
  classical exact Finset.univ.filter (fun i => gLine i ∈ A)

private theorem mem_indexed (A : Finset Flat) (i : Fin 49) : i ∈ indexed A ↔ gLine i ∈ A := by
  classical simp [indexed]

private theorem image_indexed (A : Finset Flat)
    (ha : ∀ L ∈ A, ProperLine L ∧ (gridPoints L).card = 3) :
    (indexed A).image gLine = A := by
  classical
  ext L
  constructor
  · rintro h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    exact (mem_indexed A j).mp hj
  · intro h
    obtain ⟨i,hi⟩ := find_triple (ha L h).1 (ha L h).2
    exact Finset.mem_image.mpr ⟨i,(mem_indexed A i).mpr (by simpa [gLine,← hi] using h),hi.symm⟩

private theorem index_card (A : Finset Flat)
    (ha : ∀ L ∈ A, ProperLine L ∧ (gridPoints L).card = 3) : (indexed A).card = A.card := by
  classical
  calc
    _ = ((indexed A).image gLine).card := (Finset.card_image_of_injective _ gLine_inj).symm
    _ = _ := congrArg Finset.card (image_indexed A ha)

private theorem index_disjoint (A : Finset Flat)
    (hd : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (gridPoints i) (gridPoints j)) :
    (↑(indexed A) : Set (Fin 49)).PairwiseDisjoint tPts := by
  intro i hi j hj hne
  have h := hd (gLine i) ((mem_indexed A i).mp hi) (gLine j) ((mem_indexed A j).mp hj) (gLine_inj.ne hne)
  change Disjoint (tPts i) (tPts j)
  simpa only [gLine,tri_gridPoints,tPts] using h

theorem eight_complement_line (A : Finset Flat)
    (ha : ∀ L ∈ A, ProperLine L ∧ (gridPoints L).card = 3) (hk : A.card = 8)
    (hd : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (gridPoints i) (gridPoints j)) :
    ∃ C : Flat, ProperLine C ∧ gridPoints C = Finset.univ \ A.biUnion gridPoints := by
  classical
  obtain ⟨i,hi⟩ := eight_complete (indexed A) ((index_card A ha).trans hk) (index_disjoint A hd)
  refine ⟨gLine i,⟨_,_,grid_injective.ne (tri_nondegenerate i),rfl⟩,?_⟩
  change gridPoints (anchorLine (tri i)) = _
  rw [tri_gridPoints, show pts (triBits i) = leftover (indexed A) from hi,leftover]
  have hull : A.biUnion gridPoints = (indexed A).biUnion tPts := calc
    _ = ((indexed A).image gLine).biUnion gridPoints :=
      congrArg (fun v => Finset.biUnion v gridPoints) (image_indexed A ha).symm
    _ = _ := by
      rw [Finset.image_biUnion]
      apply Finset.biUnion_congr rfl
      intro j _
      exact tri_gridPoints j
  rw [hull]

theorem nine_no_common (B : Finset Flat)
    (ha : ∀ L ∈ B, ProperLine L ∧ (gridPoints L).card = 3) (hk : B.card = 9)
    (hd : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → Disjoint (gridPoints i) (gridPoints j))
    (F : Flat) (hF : ProperLine F) : ¬∀ L ∈ B, ∃ x : Space, x ∈ F ∧ x ∈ L := by
  obtain ⟨i,hi,j,hj,k,hk,hp⟩ := nine_blocked (indexed B) ((index_card B ha).trans hk) (index_disjoint B hd)
  intro all
  obtain ⟨x,hx,hx'⟩ := all _ ((mem_indexed B i).mp hi)
  obtain ⟨y,hy,hy'⟩ := all _ ((mem_indexed B j).mp hj)
  obtain ⟨z,hz,hz'⟩ := all _ ((mem_indexed B k).mp hk)
  exact no_transversal hp hF hx hx' hy hy' hz hz'

end FelixGridTree

-- LowerCore
namespace FelixGridTree
open Finset FelixGridCount

/-- Complete lower bound, parameterized only by the two finite classifications
of disjoint packs of triples. -/
theorem exclude_ten
    (eight : ∀ A : Finset Flat, (∀ L ∈ A, ProperLine L ∧ (gridPoints L).card=3) →
      A.card=8 → (∀ i ∈ A, ∀ j ∈ A, i≠j → Disjoint (gridPoints i) (gridPoints j)) →
      ∃ C : Flat, ProperLine C ∧ gridPoints C = univ \ A.biUnion gridPoints)
    (nine : ∀ B : Finset Flat, (∀ L ∈ B, ProperLine L ∧ (gridPoints L).card=3) →
      B.card=9 → (∀ i ∈ B, ∀ j ∈ B, i≠j → Disjoint (gridPoints i) (gridPoints j)) →
      ∀ F : Flat, ProperLine F → ¬ ∀ L ∈ B, ∃ x : Space, x ∈ F ∧ x ∈ L)
    (S : Finset Flat) (hproper : ∀ L ∈ S, ProperLine L) (hcon : (contactGraph S).Connected)
    (hcover : ∀ p : Fin 27, ∃ L ∈ S, grid p ∈ L) (limit : S.card ≤ 10) : False := by
  classical
  by_cases empty : freeLines S = ∅
  · exact no_all_anchored S hproper hcon hcover limit empty
  obtain ⟨F,hfree⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  have hF : F ∈ S := (mem_filter.mp hfree).1
  have few : (gridPoints F).card ≤ 1 := (mem_filter.mp hfree).2
  let H := S.erase F
  have inS {L} (hi : L ∈ H) : L ∈ S := mem_of_mem_erase hi
  have sizeS := Finset.card_erase_add_one hF
  change H.card + 1 = S.card at sizeS
  have all : S.biUnion gridPoints = univ := eq_univ_of_forall fun p => by
    obtain ⟨L,hl,hp⟩ := hcover p
    exact mem_biUnion.mpr ⟨L,hl,(mem_gridPoints ..).mpr hp⟩
  have rem := union_remove S gridPoints hF
  rw [all] at rem
  change 27 ≤ (H.biUnion gridPoints).card + (gridPoints F).card at rem
  have cap (L) (h : L ∈ H) := gridPoints_card_le (hproper L (inS h))
  have maxH := union_capacity H gridPoints cap
  have sizeH : H.card = 9 := by omega
  obtain ⟨A,hA,h8,full,dis⟩ := eight_from_capacity H gridPoints sizeH cap (by omega)
  obtain ⟨C,hC,rest⟩ := eight A (fun L hi => ⟨hproper L (inS (hA hi)),full L hi⟩) h8 dis
  have u24 : (A.biUnion gridPoints).card = 24 := by
    rw [Finset.card_biUnion (show (A : Set Flat).PairwiseDisjoint gridPoints from dis),
      total_card_of_uniform A gridPoints full,h8]
  have rest3 : (gridPoints C).card = 3 := by
    rw [rest,Finset.card_sdiff_of_subset (subset_univ _),u24]
    decide
  obtain ⟨U,hsingle⟩ := (Finset.card_eq_one (s := H \ A)).mp (by
    rw [Finset.card_sdiff_of_subset hA,sizeH,h8])
  have hU : U ∈ H \ A := hsingle ▸ mem_singleton_self U
  have UH : U ∈ H := (mem_sdiff.mp hU).1
  have Uout := (mem_sdiff.mp hU).2
  have split {L} (h : L ∈ H) : L ∈ A ∨ L=U := by
    by_cases h' : L ∈ A
    · exact Or.inl h'
    · have hm : L ∈ H \ A := mem_sdiff.mpr ⟨h,h'⟩
      rw [hsingle,mem_singleton] at hm
      exact Or.inr hm
  have independent : gridPoints C ⊆ gridPoints U ∪ gridPoints F := by
    intro p hp
    have hn := (mem_sdiff.mp (rest ▸ hp)).2
    obtain ⟨L,hl,hpL⟩ := hcover p
    have hm := (mem_gridPoints ..).mpr hpL
    by_cases he : L=F
    · exact mem_union_right _ (he ▸ hm)
    rcases split (show L ∈ H from mem_erase.mpr ⟨he,hl⟩) with ha|rfl
    · exact False.elim (hn (mem_biUnion.mpr ⟨L,ha,hm⟩))
    · exact mem_union_left _ hm
  have twoshared : 1 < (gridPoints C ∩ gridPoints U).card := by
    have sub : gridPoints C ⊆ (gridPoints C ∩ gridPoints U) ∪ gridPoints F := by
      intro p hp
      rcases mem_union.mp (independent hp) with h|h
      · exact mem_union_left _ (mem_inter.mpr ⟨hp,h⟩)
      · exact mem_union_right _ h
    have h := (card_le_card sub).trans (Finset.card_union_le _ _)
    omega
  obtain ⟨p,hp,q,hq,hpq⟩ := Finset.one_lt_card.mp twoshared
  have eqUC : U = C :=
    (line_eq_grid_pair (hproper U (inS UH)) hpq
      ((mem_gridPoints ..).mp (mem_inter.mp hp).2) ((mem_gridPoints ..).mp (mem_inter.mp hq).2)).trans
      (line_eq_grid_pair hC hpq ((mem_gridPoints ..).mp (mem_inter.mp hp).1)
        ((mem_gridPoints ..).mp (mem_inter.mp hq).1)).symm
  subst C
  have outside {L} (hl : L ∈ A) : Disjoint (gridPoints L) (gridPoints U) := by
    apply disjoint_left.mpr
    intro p hp hu
    exact (mem_sdiff.mp (rest ▸ hu)).2 (mem_biUnion.mpr ⟨L,hl,hp⟩)
  have types (L) (h : L ∈ H) : ProperLine L ∧ (gridPoints L).card=3 := by
    refine ⟨hproper L (inS h),?_⟩
    rcases split h with hi|rfl
    · exact full L hi
    · exact rest3
  have pairwise (i) (hi : i ∈ H) (j) (hj : j ∈ H) (hne : i ≠ j) :
      Disjoint (gridPoints i) (gridPoints j) := by
    rcases split hi with hi|rfl <;> rcases split hj with hj|rfl
    · exact dis i hi j hj hne
    · exact outside hi
    · exact (outside hj).symm
    · exact (hne rfl).elim
  apply nine H types sizeH pairwise F (hproper F hF)
  intro L hL
  obtain ⟨M,hM,hmne,hcontact⟩ := has_neighbor_of_cover hcon hcover (inS hL) (hproper L (inS hL))
  by_cases he : M=F
  · obtain ⟨_,p,hpL,hpM⟩ := hcontact
    exact ⟨p,he ▸ hpM,hpL⟩
  have hMH : M ∈ H := mem_erase.mpr ⟨he,hM⟩
  obtain ⟨p,hp,hq⟩ := triples_share (types L hL).1 (types M hMH).1 (types L hL).2 (types M hMH).2 hcontact
  exact (disjoint_left.mp (pairwise L hL M hMH hmne.symm) hp hq).elim

end FelixGridTree

theorem OMA.solution : type_of% @OMA.S_mse_4848183.main := by
  refine ⟨FelixGridUpper.eleven_segment_tree, ?_⟩
  intro n hn a b hconnected hcover
  obtain ⟨S, hcard, proper, covers, connected⟩ :=
    FelixGridTree.lift_supports a b hconnected _ (FelixGridTree.grid_coverage hcover)
  exact FelixGridTree.exclude_ten FelixGridTree.eight_complement_line FelixGridTree.nine_no_common
    S proper connected (fun p => covers _ ⟨p,rfl⟩) (hcard.trans hn)
