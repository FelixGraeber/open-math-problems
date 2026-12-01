import OMAStatements.S_mo_409036


open Finset Polynomial
open scoped Polynomial

namespace FelixTriples

private theorem reciprocal_product (H : Subgroup ℂˣ) [Fintype H] (t : ℂ) :
    (∏ x : H, (1 - (x.val : ℂ) * t)) = 1 - t ^ Fintype.card H := by
  classical
  let d := Fintype.card H
  have hd : 0 < d := Fintype.card_pos
  let e : H → ℂ := fun x => (x.val : ℂ)
  have hi : Function.Injective e := fun x y h => Subtype.ext (Units.ext h)
  have hz := Complex.isPrimitiveRoot_exp d hd.ne'
  have him : (univ.image e) = nthRootsFinset d (1:ℂ) := by
    apply eq_of_subset_of_card_le
    · intro z h
      obtain ⟨x, _, rfl⟩ := mem_image.mp h
      apply (Polynomial.mem_nthRootsFinset hd _).2
      have h := congrArg (fun u : H => (u.val : ℂ)) (pow_card_eq_one (x := x))
      exact h
    · rw [hz.card_nthRootsFinset, card_image_of_injective _ hi, card_univ]
  have hpoly := Polynomial.X_pow_sub_one_eq_prod hd hz
  rw [← him, prod_image hi.injOn] at hpoly
  by_cases ht : t = 0
  · subst t
    simp [hd.ne', d] at *
  have hval := congrArg (evalRingHom t⁻¹) hpoly
  simp only [map_sub, map_pow, map_prod, map_one, coe_evalRingHom, eval_X, eval_C] at hval
  calc
    _ = ∏ x : H, t * (t⁻¹ - e x) := by
      apply prod_congr rfl
      intro x _
      dsimp [e]
      field_simp
    _ = t ^ d * ((t⁻¹)^d - 1) := by rw [prod_mul_distrib, prod_const, card_univ, ← hval]
    _ = _ := by rw [mul_sub, ← mul_pow, mul_inv_cancel₀ ht, one_pow, mul_one]

theorem image_order {G : Type*} [CommGroup G] [Fintype G] (χ : G →* ℂˣ) :
    Nat.card χ.range = orderOf χ := by
  have h (m : ℕ) : Monoid.exponent χ.range ∣ m ↔ orderOf χ ∣ m := by
    rw [Monoid.exponent_dvd_iff_forall_pow_eq_one, orderOf_dvd_iff_pow_eq_one]
    constructor
    · intro h
      ext x : 1
      exact congrArg Subtype.val (h (χ.rangeRestrict x))
    · intro h x
      obtain ⟨a, rfl⟩ := χ.rangeRestrict_surjective x
      apply Subtype.ext
      exact DFunLike.congr_fun h a
  have : IsCyclic χ.range := inferInstance
  rw [← IsCyclic.exponent_eq_card]
  exact Nat.dvd_antisymm ((h _).mpr dvd_rfl) ((h _).mp dvd_rfl)

theorem character_polynomial {G : Type*} [CommGroup G] [Fintype G] (χ : G →* ℂˣ) :
    (∏ g : G, (1 - C (χ g : ℂ) * X)) =
    (1 - X ^ orderOf χ) ^ (Fintype.card G / orderOf χ) := by
  classical
  let : Fintype χ.range := Fintype.ofFinite _
  let : Fintype χ.ker := Fintype.ofFinite _
  have hcard : Fintype.card χ.range = orderOf χ := by
    simpa only [← Nat.card_eq_fintype_card] using image_order χ
  have hf (s : χ.range) : (univ.filter (fun g => χ.rangeRestrict g = s)).card =
      Fintype.card χ.ker := by
    obtain ⟨a, rfl⟩ := χ.rangeRestrict_surjective s
    rw [← Fintype.card_subtype]
    apply Fintype.card_congr
    exact (Equiv.subtypeEquivRight (fun g => Subtype.ext_iff)).trans (χ.fiberEquivKer a)
  have hn : Fintype.card G = Fintype.card χ.range * Fintype.card χ.ker := by
    calc
      _ = ∑ _ : G, 1 := by simp
      _ = ∑ s : χ.range, (univ.filter (fun g => χ.rangeRestrict g = s)).card := by
        simpa only [sum_const, smul_eq_mul, mul_one] using
          (Finset.sum_fiberwise' (M := ℕ) univ χ.rangeRestrict (fun _ => 1)).symm
      _ = _ := by simp [hf]
  have hh : Fintype.card G / orderOf χ = Fintype.card χ.ker := by
    rw [hn, ← hcard, Nat.mul_div_cancel_left _ Fintype.card_pos]
  apply Polynomial.funext
  intro t
  change (evalRingHom t) _ = (evalRingHom t) _
  simp only [map_prod, map_sub, map_one, map_pow, map_mul, coe_evalRingHom, eval_C, eval_X]
  rw [hh, ← hcard, ← reciprocal_product χ.range, ← prod_pow]
  calc
    _ = ∏ s : χ.range, ∏ g ∈ univ.filter (fun g => χ.rangeRestrict g = s),
          (1 - (s.val : ℂ) * t) := (prod_fiberwise' univ χ.rangeRestrict
            (fun s => 1 - (s.val : ℂ) * t)).symm
    _ = _ := by simp only [prod_const, hf]

end FelixTriples

open Finset Polynomial
open scoped Polynomial
namespace FelixTriples

open OMA.S_mo_409036 (weight)

private theorem one_sub_coeff (m k : ℕ) :
    (((1-X : ℂ[X])^m).coeff k) = (-1 : ℂ)^k * (m.choose k : ℂ) := by
  have h : (1 - X : ℂ[X]) = C (-1) * (X + C (-1)) := by simp [sub_eq_add_neg]
  rw [h, mul_pow, ← map_pow, coeff_C_mul, coeff_X_add_C_pow]
  by_cases hk : k ≤ m
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_sub_cancel_left, pow_add]
    have hs : ((-1:ℂ)^l)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    linear_combination (-1:ℂ)^k * ((k+l).choose k : ℂ) * hs
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]

private theorem poly_coeff {G : Type*} [CommGroup G] [Fintype G] (χ : G →* ℂˣ) (k : ℕ) :
    (∏ g : G, (1 - C (χ g : ℂ) * X)).coeff k =
    if orderOf χ ∣ k then (-1 : ℂ)^(k/orderOf χ) *
      ((Fintype.card G/orderOf χ).choose (k/orderOf χ) : ℂ) else 0 := by
  rw [character_polynomial]
  have he : (1 - X ^ orderOf χ : ℂ[X]) ^ (Fintype.card G / orderOf χ) =
      expand ℂ (orderOf χ) ((1 - X) ^ (Fintype.card G / orderOf χ)) := by simp
  rw [he, coeff_expand (orderOf_pos χ), one_sub_coeff]

theorem subset_character {G : Type*} [CommGroup G] [Fintype G] (χ : G →* ℂˣ) (k : ℕ) :
    (∑ s ∈ (univ : Finset G).powersetCard k, ∏ g ∈ s, (χ g : ℂ)) =
    (weight (Fintype.card G) (orderOf χ) k : ℂ) := by
  classical
  have hterm (s : Finset G) :
      (∏ g ∈ s, -(C (χ g : ℂ) * X)) = C ((-1 : ℂ)^s.card * ∏ g ∈ s, (χ g : ℂ)) * X^s.card := by
    simp [← neg_mul, prod_mul_distrib, prod_neg, map_prod]
  have he := poly_coeff χ k
  simp only [sub_eq_add_neg, prod_one_add, hterm, finsetSum_coeff, coeff_C_mul, coeff_X_pow,
    mul_ite, mul_one, mul_zero] at he
  have hf : (univ : Finset G).powersetCard k =
      (univ : Finset G).powerset.filter (fun s => s.card = k) := by ext; simp
  rw [hf, sum_filter]
  have hc : ((-1:ℂ)^k)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  calc
    _ = (-1:ℂ)^k * ∑ s ∈ (univ : Finset G).powerset,
         (if s.card = k then (-1:ℂ)^s.card * ∏ g ∈ s, (χ g : ℂ) else 0) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro s _
      split_ifs with hs
      · rw [hs]; linear_combination -(∏ g ∈ s, (χ g : ℂ)) * hc
      · simp
    _ = _ := by
      simp_rw [eq_comm (a := k)] at he
      rw [he]
      by_cases hd : orderOf χ ∣ k <;> simp [weight, hd, pow_add, mul_assoc]

end FelixTriples
open Finset
open OMA.S_mo_409036 (triples orderCount common weight)
namespace FelixTriples

noncomputable local instance dualFin (G : Type*) [CommGroup G] [Fintype G] :
    Fintype (G →* ℂˣ) := Fintype.ofFinite _

private theorem orthogonal {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] (x : G) :
    (∑ χ : G →* ℂˣ, (χ x : ℂ)) = if x = 1 then (Fintype.card G : ℂ) else 0 := by
  let e : AddChar (Additive G) ℂ ≃* (G →* ℂˣ) :=
    AddChar.toMonoidHomMulEquiv.trans MonoidHom.toHomUnitsMulEquiv
  calc
    _ = ∑ ψ : AddChar (Additive G) ℂ, ψ (Additive.ofMul x) :=
      Fintype.sum_equiv e.symm.toEquiv _ _ fun χ => rfl
    _ = _ := by simpa using AddChar.sum_apply_eq_ite (Additive.ofMul x)

theorem total_fourier (G : Type*) [CommGroup G] [Fintype G] (a b c : ℕ) :
    (Fintype.card G : ℂ) * triples G a b c =
    ∑ χ : G →* ℂˣ, ((weight (Fintype.card G) (orderOf χ) a : ℂ) *
     (weight (Fintype.card G) (orderOf χ) b : ℂ) * (weight (Fintype.card G) (orderOf χ) c : ℂ)) := by
  classical
  let T := (univ.powersetCard a : Finset (Finset G)) ×ˢ
            ((univ.powersetCard b : Finset (Finset G)) ×ˢ (univ.powersetCard c : Finset (Finset G)))
  let v (t : Finset G × Finset G × Finset G) := t.1.prod id * t.2.1.prod id * t.2.2.prod id
  have hc : (Fintype.card G : ℂ) * triples G a b c =
      ∑ t ∈ T, (if v t = 1 then (Fintype.card G : ℂ) else 0) := by
    rw [← sum_filter]
    simp [T, v, triples, mul_comm]
  rw [hc]
  simp_rw [← orthogonal]
  rw [sum_comm]
  apply sum_congr rfl
  intro χ _
  simp only [← subset_character]
  simp only [T, v, sum_product, map_mul, map_prod, Units.val_mul, Units.coe_prod,
    id_eq]
  simp_rw [← mul_sum]
  simp_rw [← sum_mul]
  simp_rw [← mul_sum, ← sum_mul]

theorem answer (G : Type*) [CommGroup G] [Fintype G] (a b c : ℕ) :
    (Fintype.card G : ℤ) * triples G a b c =
    ∑ d ∈ (common (Fintype.card G) a b c).divisors,
      (orderCount G d : ℤ) * (weight (Fintype.card G) d a *
        weight (Fintype.card G) d b * weight (Fintype.card G) d c) := by
  classical
  let e := (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G ℂ).some
  let w (d : ℕ) := weight (Fintype.card G) d a *
    weight (Fintype.card G) d b * weight (Fintype.card G) d c
  have H : (Fintype.card G : ℤ) * triples G a b c = ∑ χ : G →* ℂˣ, w (orderOf χ) := by
    exact_mod_cast total_fourier G a b c
  rw [H, Fintype.sum_equiv e.toEquiv (fun χ => w (orderOf χ)) (fun g => w (orderOf g))
    (fun χ => congrArg w (e.orderOf_eq χ).symm)]
  let D := (common (Fintype.card G) a b c).divisors
  have hzero (g : G) (hg : orderOf g ∉ D) : w (orderOf g) = 0 := by
    by_cases ha : orderOf g ∣ a <;> by_cases hb : orderOf g ∣ b <;> by_cases hc : orderOf g ∣ c
    all_goals try simp [w, weight, ha, hb, hc]
    exfalso
    apply hg
    apply Nat.mem_divisors.mpr
    exact ⟨Nat.dvd_gcd (orderOf_dvd_card) (Nat.dvd_gcd ha (Nat.dvd_gcd hb hc)),
      Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ Fintype.card_pos)⟩
  change (∑ g : G, w (orderOf g)) = ∑ d ∈ D, (orderCount G d : ℤ) * w d
  calc
    _ = ∑ g ∈ univ.filter (fun g : G => orderOf g ∈ D), w (orderOf g) := by
      apply (sum_subset (filter_subset _ _) ?_).symm
      intro g _ hg
      exact hzero g (by simpa using hg)
    _ = ∑ d ∈ D, ∑ _g ∈ univ.filter (fun g : G => orderOf g = d), w d :=
      (sum_fiberwise_eq_sum_filter' univ D orderOf w).symm
    _ = _ := by simp [orderCount]

end FelixTriples

theorem OMA.solution : type_of% @OMA.S_mo_409036.main := FelixTriples.answer
