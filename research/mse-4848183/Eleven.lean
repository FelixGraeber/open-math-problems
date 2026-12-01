/-
# Eleven straight segments covering the 27-point grid

Math.StackExchange 4848183, https://math.stackexchange.com/questions/4848183.
Felix Graeber, constructed and checked with Codex.

The last theorem uses Mathlib closed segments in real three-space. Every new
segment meets the union of the earlier ones in precisely one point.
The order-two irrational coefficients are evaluated exactly in the kernel.
-/

import Mathlib

namespace FelixGridTree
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

end FelixGridTree


/-! Eleven straight segments for the grid in MSE 4848183.
All arithmetic certificates below are verified by Lean's kernel over rational pairs. -/

namespace FelixGridTree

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

end FelixGridTree
