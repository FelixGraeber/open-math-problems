import OMAStatements.S_mo_207384
import Mathlib

/-!
# A corank-one subgroup without primitive elements

Ashot Minasyan proposed the subgroup below in his October 18, 2022 comment
on https://mathoverflow.net/questions/207384#comment1113864_207384. The proof that it contains no
primitive element uses affine actions on the plane over the field of order seven.
For the related crossed-homomorphism question MO-206946, Oceanswave had
already used a character on an index-two subgroup. See project note 833992
and commit 3a14858bfd1b1b969e78f52d7abdc4e007a57166.
-/

namespace FelixCorankCounterexample

private abbrev F := FreeGroup ℕ
private abbrev x : F := FreeGroup.of 0
private abbrev y (i : ℕ) : F := FreeGroup.of (i + 1)
private def generators : Set F :=
  Set.range (fun i => (y i) ^ 2) ∪ Set.range (fun i => x * (y i) ^ 3 * x⁻¹)
private abbrev subgroupH := Subgroup.closure generators

private theorem generates : Subgroup.closure ((subgroupH : Set F) ∪ {x}) = ⊤ := by
  let L := Subgroup.closure ((subgroupH : Set F) ∪ {x})
  have hx : x ∈ L := Subgroup.subset_closure (Or.inr rfl)
  have hgen : ∀ g ∈ generators, g ∈ L := fun _ hg =>
    Subgroup.subset_closure (Or.inl (Subgroup.subset_closure hg))
  apply top_unique
  rw [← FreeGroup.closure_range_of]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  cases j with
  | zero => exact hx
  | succ i =>
    have h₂ := hgen _ (Or.inl ⟨i, rfl⟩)
    have hxc := hgen _ (Or.inr ⟨i, rfl⟩)
    have h₃ : y i ^ 3 ∈ L := by
      convert L.mul_mem (L.mul_mem (L.inv_mem hx) hxc) hx using 1
      group
    change y i ∈ L
    convert L.mul_mem (L.inv_mem h₂) h₃ using 1
    group

private abbrev K := ZMod 7
private abbrev V := K × K
private abbrev Lin := V ≃ₗ[K] V
private abbrev Aff := V ≃ᵃ[K] V

private def sw : Lin := LinearEquiv.prodComm K K K
private def diag : Lin where
  toFun v := (-v.1, 2 * v.2)
  invFun v := (-v.1, 4 * v.2)
  left_inv v := by ext <;> simp [← mul_assoc, show (4:K)*2 = 1 by decide]
  right_inv v := by ext <;> simp [← mul_assoc, show (2:K)*4 = 1 by decide]
  map_add' a b := by ext <;> simp [mul_add, add_comm]
  map_smul' a v := by ext <;> simp [mul_left_comm]

private def rho : F →* Lin := FreeGroup.lift (fun n => if n = 0 then sw else diag)

private def preservesFirst : Subgroup Aff where
  carrier := {a | ∀ v : V, (a v).1 = v.1}
  one_mem' := fun _ => rfl
  mul_mem' {a b} ha hb v := (ha (b v)).trans (hb v)
  inv_mem' {a} ha v := by
    have h := ha (a.symm v)
    simpa [AffineEquiv.inv_def] using h.symm

private theorem affine_eval (a : Aff) (v : V) : a v = a.linear v + a 0 := by
  simpa using a.map_vadd (0 : V) v

private theorem obstruction (A : F →* Aff) (hA : ∀ g, (A g).linear = rho g) :
    subgroupH ≤ preservesFirst.comap A := by
  apply (Subgroup.closure_le _).mpr
  have hxlin : (A x).linear = sw := by simpa [rho] using hA x
  have hylin (i : ℕ) : (A (y i)).linear = diag := by simpa [rho] using hA (y i)
  have hx (v : V) : (A x v).1 = v.2 + (A x 0).1 := by
    rw [affine_eval (A x) v, hxlin]; rfl
  have hy₁ (i : ℕ) (v : V) : (A (y i) v).1 = -v.1 + (A (y i) 0).1 := by
    rw [affine_eval (A (y i)) v, hylin]; rfl
  have hy₂ (i : ℕ) (v : V) : (A (y i) v).2 = 2 * v.2 + (A (y i) 0).2 := by
    rw [affine_eval (A (y i)) v, hylin]; rfl
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) v
  · change (A ((y i) ^ 2) v).1 = v.1
    rw [map_pow, pow_two]
    change (A (y i) (A (y i) v)).1 = v.1
    rw [hy₁ i (A (y i) v), hy₁ i v]
    abel
  · let u : V := (A x).symm v
    have huv : A x u = v := (A x).apply_symm_apply v
    have h3 (w : V) : (A (y i) (A (y i) (A (y i) w))).2 = w.2 := by
      rw [hy₂ i (A (y i) (A (y i) w)), hy₂ i (A (y i) w), hy₂ i w]
      calc
        _ = w.2 + (7 : K) * (w.2 + (A (y i) 0).2) := by ring
        _ = _ := by rw [show (7 : K) = 0 by decide]; simp
    change (A (x * y i ^ 3 * x⁻¹) v).1 = v.1
    rw [map_mul, map_mul, map_inv, map_pow, pow_succ, pow_two]
    change (A x (A (y i) (A (y i) (A (y i) u)))).1 = v.1
    rw [hx, h3, ← hx, huv]

private theorem on_basis {ι : Type} (b : FreeGroupBasis ι F) (f : ι → Aff) (j : ι) :
    b.lift f (b j) = f j := by simp [FreeGroupBasis.lift]

theorem negative : ¬ (∀ H : Subgroup (FreeGroup ℕ),
    Subgroup.closure ((H : Set (FreeGroup ℕ)) ∪ {FreeGroup.of 0}) = ⊤ →
    ∃ (ι : Type) (b : FreeGroupBasis ι (FreeGroup ℕ)) (i : ι), b i ∈ H) := by
  rintro ht
  obtain ⟨ι, b, i, hi⟩ := ht subgroupH generates
  let v₁ : V := (1, 0)
  let f (j : ι) : Aff := AffineEquiv.ofLinearEquiv (rho (b j)) (0 : V) v₁
  let A : F →* Aff := b.lift f
  have hlin : (AffineEquiv.linearHom (k := K) (P₁ := V)).comp A = rho := by
    apply b.ext_hom
    intro j
    change (b.lift f (b j)).linear = rho (b j)
    rw [on_basis]; rfl
  have h := obstruction A (fun g => DFunLike.congr_fun hlin g) hi (0 : V)
  change (b.lift f (b i) 0).1 = 0 at h
  rw [on_basis] at h
  exact (by decide : (1 : K) ≠ 0) (by simpa [f, v₁] using h)

end FelixCorankCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_207384.main) := FelixCorankCounterexample.negative
