import OMAStatements.S_mo_302741
import Mathlib

namespace FelixTakagi
open Matrix
open scoped Matrix ComplexConjugate
variable {n : ℕ}
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

lemma root_norm {s z : ℂ} {m : ℕ} (hm : 0 < m) (h : s ^ m = z) (hz : ‖z‖ = 1) :
    ‖s‖ = 1 :=
  (pow_left_inj₀ (norm_nonneg _) zero_le_one hm.ne').mp (by rw [← norm_pow, h, hz, one_pow])

lemma det_norm {U : Mat n} (hu : Uᴴ * U = 1) : ‖U.det‖ = 1 := by
  have h := congrArg (fun M : Mat n => ‖M.det‖) hu
  simp [det_mul, det_conjTranspose] at h
  nlinarith [norm_nonneg U.det]

lemma scaled_unitary {U : Mat n} {s : ℂ} (hu : Uᴴ * U = 1) (hs : ‖s‖ = 1) :
    (s • U)ᴴ * (s • U) = 1 := by
  have h : star s * s = 1 := by
    change conj s * s = 1
    rw [Complex.conj_mul', hs]; norm_num
  rw [conjTranspose_smul, smul_mul, Matrix.mul_smul, smul_smul, h, one_smul, hu]

lemma scaled_congr (A U : Mat n) (s : ℂ) :
    (s • U) * A * (s • U)ᵀ = s ^ 2 • (U * A * Uᵀ) := by
  rw [transpose_smul, smul_mul, smul_mul, Matrix.mul_smul, smul_smul, pow_two]

lemma prescribe {U A D : Mat n} (hn : 0 < n) (hu : Uᴴ * U = 1) (hD : U * A * Uᵀ = D)
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    ∃ (W : Mat n) (phase : ℂ), Wᴴ * W = 1 ∧ W.det = ζ ∧ ‖phase‖ = 1 ∧
       W * A * Wᵀ = phase • D ∧ phase ^ n * D.det = ζ ^ 2 * A.det := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (ζ/U.det) hn
  have hnU := det_norm hu
  have hU : U.det ≠ 0 := by intro h; simp [h] at hnU
  have hs1 := root_norm hn hs (by rw [norm_div, hζ, hnU, div_one])
  have hdet : (s • U).det = ζ := by simp [hs, hU]
  have hphase : (s • U) * A * (s • U)ᵀ = s ^ 2 • D := by rw [scaled_congr, hD]
  refine ⟨s • U, s ^ 2, scaled_unitary hu hs1, hdet, by simp [hs1], hphase, ?_⟩
  have e := congrArg Matrix.det hphase
  simp only [det_mul, det_transpose, det_smul, Fintype.card_fin] at e
  rw [← hdet, Matrix.det_smul, Fintype.card_fin]
  linear_combination -e

lemma forget_phase {W A D : Mat n} {p : ℂ} (hW : Wᴴ * W = 1) (hp : ‖p‖ = 1)
    (he : W * A * Wᵀ = p • D) : ∃ U : Mat n, Uᴴ * U = 1 ∧ U * A * Uᵀ = D := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq p⁻¹ zero_lt_two
  have hp0 : p ≠ 0 := by intro h; simp [h] at hp
  exact ⟨s • W, scaled_unitary hW (root_norm zero_lt_two hs (by simp [hp])),
    by rw [scaled_congr, hs, he, smul_smul, inv_mul_cancel₀ hp0, one_smul]⟩

def reflect (i : Fin n) : Mat n := diagonal (fun j => if i = j then -1 else 1)

lemma reflect_det (i : Fin n) : (reflect i).det = -1 := by
  simp [reflect, det_diagonal]

lemma reflect_unitary (i : Fin n) : (reflect i)ᴴ * (reflect i) = 1 := by
  simp only [reflect, diagonal_conjTranspose, diagonal_mul_diagonal]
  rw [← diagonal_one]
  congr 1
  funext j
  by_cases hij : i = j <;> simp [hij]

lemma reflect_diagonal (i : Fin n) (d : Fin n → ℂ) :
    reflect i * diagonal d * (reflect i)ᵀ = diagonal d := by
  simp only [reflect, diagonal_transpose, diagonal_mul_diagonal]
  congr 1
  funext j
  by_cases hij : i = j <;> simp [hij]

lemma allowed {U A : Mat n} (hn : 0 < n) (d : Fin n → ℂ) (hu : Uᴴ * U = 1)
    (hD : U * A * Uᵀ = diagonal d) (hA : A.det ≠ 0) {ζ p : ℂ} (hp : ‖p‖ = 1) :
    (∃ W : Mat n, Wᴴ * W = 1 ∧ W.det = ζ ∧ W * A * Wᵀ = p • diagonal d) ↔
      p ^ n * (diagonal d).det = ζ ^ 2 * A.det := by
  constructor
  · rintro ⟨W, _, hζ, h⟩
    have e := congrArg Matrix.det h
    simp only [det_mul, det_transpose, det_smul, Fintype.card_fin, hζ] at e
    linear_combination -e
  · intro h
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq p zero_lt_two
    let V := s • U
    have hV : Vᴴ * V = 1 := scaled_unitary hu (root_norm zero_lt_two hs hp)
    have he : V * A * Vᵀ = p • diagonal d := by
      change (s • U) * A * (s • U)ᵀ = p • diagonal d
      rw [scaled_congr, hs, hD]
    have ev := congrArg Matrix.det he
    simp only [det_mul, det_transpose, det_smul, Fintype.card_fin, h] at ev
    have ep : V.det ^ 2 = ζ ^ 2 := by
      apply mul_right_cancel₀ hA
      linear_combination ev
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ep with hv | hv
    · exact ⟨V,hV,hv,he⟩
    · let i : Fin n := ⟨0,hn⟩
      refine ⟨reflect i * V, ?_, by simp [det_mul, reflect_det, hv], ?_⟩
      · rw [conjTranspose_mul, mul_assoc, ← mul_assoc (reflect i)ᴴ, reflect_unitary, one_mul, hV]
      · rw [transpose_mul, mul_assoc (reflect i) V, ← mul_assoc _ Vᵀ, mul_assoc _ _ Vᵀ, he,
            Matrix.mul_smul, smul_mul, reflect_diagonal]

/-- The scalar image of SU(n) times the (n k)-th roots is precisely
the subgroup with k-th-root determinant. -/
lemma subgroup {k : ℕ} (hn : 0 < n) (hk : 0 < k) (W : Mat n) (hW : Wᴴ * W = 1) :
    W.det ^ k = 1 ↔ ∃ (s : ℂ) (V : Mat n), s ^ (n*k) = 1 ∧ Vᴴ * V = 1 ∧
      V.det = 1 ∧ W = s • V := by
  constructor
  · intro h
    obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq W.det hn
    have hsk : s ^ (n*k) = 1 := by rw [pow_mul, hs, h]
    have hs1 := Complex.norm_eq_one_of_pow_eq_one hsk (Nat.mul_pos hn hk).ne'
    have hs0 : s ≠ 0 := by intro e; simp [e] at hs1
    have hd : W.det ≠ 0 := by rw [← hs]; exact pow_ne_zero _ hs0
    refine ⟨s, s⁻¹ • W, hsk, scaled_unitary hW (by simp [hs1]), ?_, ?_⟩
    · simp [hs, hd]
    · simp [smul_smul, hs0]
  · rintro ⟨s,V,hs,_,hV,rfl⟩
    simpa [hV, pow_mul] using hs

end FelixTakagi

open Matrix
open scoped Matrix
theorem OMA.solution : type_of% @OMA.S_mo_302741.main := by
  intro n k hn hk A
  constructor
  · rintro ⟨U,d,hU,hd,he⟩ ζ hζ
    obtain ⟨W,p,hW,hw,hp,hwD,hdet⟩ := FelixTakagi.prescribe hn hU he ζ
      (Complex.norm_eq_one_of_pow_eq_one hζ hk.ne')
    exact ⟨W,d,p,hW,hw,hd,hp,hwD,hdet⟩
  · intro h
    obtain ⟨W,d,p,hW,_,hd,hp,he,_⟩ := h 1 (one_pow _)
    obtain ⟨U,hU,hu⟩ := FelixTakagi.forget_phase hW hp he
    exact ⟨U,d,hU,hd,hu⟩
