import OMAReductions.R_oeis_a338024_R1
import Mathlib

open OMA.S_oeis_a338024

/-! Encode boards in base four with the smallest disk in the units position. Packed labels certify the shortest distance: no legal edge raises a label by more than one. An explicit legal move list realizes each stated optimum. -/
private def numCode : {n : ℕ} → (Fin n → Fin 4) → ℕ
  | 0, _ => 0
  | _+1, s => (s 0).val + 4*numCode (Fin.tail s)

private def numDigit (x k : ℕ) : ℕ := (x/4^k)%4

private def numMove (x k : ℕ) : ℕ :=
  x - numDigit x k * 4^k + ((numDigit x k+1)%4)*4^k

private def numLegal (x k : ℕ) : Bool :=
  (List.range k).all fun j => numDigit x j != numDigit x k &&
    numDigit x j != (numDigit x k+1)%4

private theorem numCode_zero : numCode (fun _ : Fin 0 => (0 : Fin 4)) = 0 := rfl

private theorem numCode_succ {n : ℕ} (s : Fin (n+1) → Fin 4) :
    numCode s = (s 0).val+4*numCode (Fin.tail s) := rfl

private theorem numDigit_succ (x k : ℕ) : numDigit x (k+1)=numDigit (x/4) k := by
  simp only [numDigit,pow_succ',Nat.div_div_eq_div_mul]

private theorem numCode_div {n : ℕ} (s : Fin (n+1) → Fin 4) :
    numCode s/4=numCode (Fin.tail s) := by
  rw [numCode_succ,Nat.add_mul_div_left _ _ (by decide)]
  rw [Nat.div_eq_of_lt (s 0).isLt,zero_add]

private theorem numCode_digit {n : ℕ} (s : Fin n → Fin 4) (k : Fin n) :
    numDigit (numCode s) k.val=(s k).val := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    induction k using Fin.cases with
    | zero =>
      simp only [Fin.val_zero,numDigit,pow_zero,Nat.div_one,numCode_succ,
        Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (s 0).isLt]
    | succ k =>
      rw [Fin.val_succ,numDigit_succ,numCode_div,ih]
      rfl

private theorem numCode_lt {n : ℕ} (s : Fin n → Fin 4) : numCode s<4^n := by
  induction n with
  | zero => simp [numCode]
  | succ n ih =>
    rw [numCode_succ,pow_succ']
    have h := ih (Fin.tail s)
    have h0 := (s 0).isLt
    omega

private theorem numCode_injective {n : ℕ} : Function.Injective (@numCode n) := by
  intro s t h
  funext i
  apply Fin.ext
  rw [←numCode_digit s i,←numCode_digit t i,h]

private theorem numCode_update_add {n : ℕ} (s : Fin n → Fin 4) (k : Fin n) (a : Fin 4) :
    numCode (Function.update s k a)+(s k).val*4^k.val=
      numCode s+a.val*4^k.val := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    induction k using Fin.cases with
    | zero =>
      simp only [numCode_succ,Function.update_self,Fin.tail_update_zero,
        Fin.val_zero,pow_zero,mul_one]
      omega
    | succ k =>
      have h := ih (Fin.tail s) k
      rw [numCode_succ,numCode_succ,Fin.tail_update_succ]
      simp only [Function.update_of_ne (Fin.succ_ne_zero k).symm,Fin.val_succ,pow_succ']
      change (s 0).val+4*numCode (Function.update (Fin.tail s) k a)+
        (Fin.tail s k).val*(4*4^k.val)=
        (s 0).val+4*numCode (Fin.tail s)+a.val*(4*4^k.val)
      nlinarith

private theorem numCode_update {n : ℕ} (s : Fin n → Fin 4) (k : Fin n) :
    numCode (Function.update s k (s k+1))=numMove (numCode s) k.val := by
  have h := numCode_update_add s k (s k+1)
  have hle : (s k).val*4^k.val  ≤  numCode s := by
    have h0 := numCode_update_add s k 0
    simp only [Fin.val_zero,zero_mul,add_zero] at h0
    omega
  simp only [numMove,numCode_digit]
  have hv : (s k+1).val=((s k).val+1)%4 := by rfl
  rw [hv] at h
  omega

private theorem numLegal_spec {n : ℕ} (s : Fin n → Fin 4) (k : Fin n) :
    numLegal (numCode s) k.val=true ↔ Legal s k := by
  simp only [numLegal,List.all_eq_true,List.mem_range,Bool.and_eq_true,
    bne_iff_ne]
  constructor
  · intro h j hj
    have hh := h j.val hj
    rw [numCode_digit,numCode_digit] at hh
    constructor
    · exact fun he => hh.1 (congrArg Fin.val he)
    · intro he
      apply hh.2
      have he' := congrArg Fin.val he
      exact he'
  · intro h j hj
    let jj : Fin n := ⟨j,lt_trans hj k.isLt⟩
    have hh := h jj hj
    have hc : numDigit (numCode s) j=(s jj).val := numCode_digit s jj
    rw [hc,numCode_digit]
    constructor
    · exact fun he => hh.1 (Fin.ext he)
    · intro he
      apply hh.2
      apply Fin.ext
      exact he

private theorem numCode_step {n : ℕ} {s t : Fin n → Fin 4} (h : Step s t) :
    ∃ k : Fin n, numLegal (numCode s) k.val=true ∧
      numCode t=numMove (numCode s) k.val := by
  obtain ⟨k,hk,rfl⟩ := h
  exact ⟨k,(numLegal_spec s k).mpr hk,numCode_update s k⟩


private def runH {n : ℕ} (s : Fin n → Fin 4) : List (Fin n) → Option (Fin n → Fin 4)
  | [] => some s
  | i::is =>
    if ∀ j : Fin n, j < i → s j ≠ s i ∧ s j ≠ s i+1 then
      runH (Function.update s i (s i+1)) is
    else none

private lemma runH_path {n : ℕ} {s t : Fin n → Fin 4} (moves : List (Fin n))
    (h : runH s moves = some t) :
    ∃ f : Fin (moves.length + 1) → (Fin n → Fin 4),
      f 0 = s ∧ f (Fin.last moves.length) = t ∧ ∀ i : Fin moves.length, Step (f i.castSucc) (f i.succ) := by
  induction moves generalizing s with
  | nil =>
    simp only [runH, Option.some.injEq] at h
    exact ⟨fun _ => s,rfl,h,fun i => i.elim0⟩
  | cons k ks ih =>
    simp only [runH] at h
    split at h
    next hk =>
      obtain ⟨f,hz,hl,hf⟩ := ih h
      refine ⟨Fin.cons s f, rfl, ?_, ?_⟩
      · exact hl
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa [hz] using (show Step s (Function.update s k (s k+1)) from ⟨k,hk,rfl⟩)
        · exact hf j
    next => contradiction

private def runH_ok {n : ℕ} (moves : List (Fin n)) : Bool :=
  match runH (fun _ => 0) moves with
  | none => false
  | some t => decide (∀ i : Fin n, t i = 1)

private lemma runH_ok_spec {n : ℕ} (moves : List (Fin n)) (h : runH_ok moves = true) :
    Solvable n moves.length := by
  unfold runH_ok at h
  split at h
  next => contradiction
  next t ht =>
    have hh : t = fun _ => 1 := funext (of_decide_eq_true h)
    exact runH_path moves (hh ▸ ht)

private def hInterval (f : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => f lo
  | k+1 => hInterval f lo k && hInterval f (lo+2^k) k

private theorem hJoin {f : ℕ → Bool} {lo k : ℕ}
    (a : hInterval f lo k = true) (b : hInterval f (lo+2^k) k = true) :
    hInterval f lo (k+1) = true := by simp [hInterval, a, b]

private theorem hInterval_sound {f : ℕ → Bool} {lo k x : ℕ}
    (h : hInterval f lo k = true) (hx : lo ≤ x) (hxe : x < lo+2^k) : f x = true := by
  induction k generalizing lo with
  | zero =>
    have he : x = lo := by simp at hxe; omega
    simpa [he, hInterval] using h
  | succ k ih =>
    simp only [hInterval, Bool.and_eq_true] at h
    rw [pow_succ] at hxe
    by_cases hh : x < lo+2^k
    · exact ih h.1 hx hh
    · exact ih h.2 (by omega) (by omega)

private def numsOK (n : ℕ) (d : ℕ → ℕ) (x : ℕ) : Bool :=
  (List.range n).all fun k => !numLegal x k || decide (d (numMove x k) ≤ d x+1)

private theorem numLower {n : ℕ} (d : ℕ → ℕ) (hz : d (numCode (fun (_ : Fin n) => (0 : Fin 4))) = 0)
    (hc : hInterval (numsOK n d) 0 (2*n) = true) (len : ℕ) (hp : Solvable n len) :
    d (numCode (fun (_ : Fin n) => (1 : Fin 4))) ≤ len := by
  obtain ⟨f, hf, hl, hs⟩ := hp
  have hb (i : Fin (len+1)) : d (numCode (f i)) ≤ i.val := by
    induction i using Fin.induction with
    | zero => simp [hf, hz]
    | succ j ih =>
      obtain ⟨k, hk, hmv⟩ := numCode_step (hs j)
      have he : numCode (f j.castSucc) < 0+2^(2*n) := by
        simpa [pow_mul] using numCode_lt (f j.castSucc)
      have hg := hInterval_sound hc (x := numCode (f j.castSucc)) (Nat.zero_le _) he
      have hg' := List.all_eq_true.mp hg k.val (List.mem_range.mpr k.isLt)
      simp only [hk, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hg'
      rw [hmv]
      exact hg'.trans (Nat.add_le_add_right ih 1)
  simpa [hl] using hb (Fin.last len)

private def d0 (x : ℕ) := (0x0 >>> (1 * x)) % 2
private theorem t0_0_0 : hInterval (numsOK 0 d0) 0 0 = true := by decide +kernel
private def path0 : List (Fin 0) := []
set_option maxRecDepth 20000 in
private theorem res0 : a 0 = 0 := by
  have h : Solvable 0 0 := runH_ok_spec path0 (by decide +kernel)
  apply Nat.le_antisymm (Nat.sInf_le h)
  have hl := numLower d0 (by decide +kernel) t0_0_0 (a 0) (Nat.sInf_mem (s := {m | Solvable 0 m}) ⟨_,h⟩)
  exact (show d0 (numCode (fun _ : Fin 0 => (1 : Fin 4))) = 0 by decide +kernel) ▸ hl

private def d1 (x : ℕ) := (0xe4 >>> (2 * x)) % 4
private theorem t1_2_0 : hInterval (numsOK 1 d1) 0 2 = true := by decide +kernel
private def path1 : List (Fin 1) := [0]
set_option maxRecDepth 20000 in
private theorem res1 : a 1 = 1 := by
  have h : Solvable 1 1 := runH_ok_spec path1 (by decide +kernel)
  apply Nat.le_antisymm (Nat.sInf_le h)
  have hl := numLower d1 (by decide +kernel) t1_2_0 (a 1) (Nat.sInf_mem (s := {m | Solvable 1 m}) ⟨_,h⟩)
  exact (show d1 (numCode (fun _ : Fin 1 => (1 : Fin 4))) = 1 by decide +kernel) ▸ hl

private def d2 (x : ℕ) := (0xa987587643653210 >>> (4 * x)) % 16
private theorem t2_4_0 : hInterval (numsOK 2 d2) 0 4 = true := by decide +kernel
private def path2 : List (Fin 2) := [0,0,0,1,0,0]
set_option maxRecDepth 20000 in
private theorem res2 : a 2 = 6 := by
  have h : Solvable 2 6 := runH_ok_spec path2 (by decide +kernel)
  apply Nat.le_antisymm (Nat.sInf_le h)
  have hl := numLower d2 (by decide +kernel) t2_4_0 (a 2) (Nat.sInf_mem (s := {m | Solvable 2 m}) ⟨_,h⟩)
  exact (show d2 (numCode (fun _ : Fin 2 => (1 : Fin 4))) = 6 by decide +kernel) ▸ hl

private def d3 (x : ℕ) := (0xad27284e517ba307358f62d497ca307360f6b16e5a928325076b1ee62d4d525072a0e620cc518820 >>> (5 * x)) % 32
private theorem t3_6_0 : hInterval (numsOK 3 d3) 0 6 = true := by decide +kernel
private def path3 : List (Fin 3) := [0,0,0,1,0,1,0,1,0,2,1,0,1,0,0]
set_option maxRecDepth 20000 in
private theorem res3 : a 3 = 15 := by
  have h : Solvable 3 15 := runH_ok_spec path3 (by decide +kernel)
  apply Nat.le_antisymm (Nat.sInf_le h)
  have hl := numLower d3 (by decide +kernel) t3_6_0 (a 3) (Nat.sInf_mem (s := {m | Solvable 3 m}) ⟨_,h⟩)
  exact (show d3 (numCode (fun _ : Fin 3 => (1 : Fin 4))) = 15 by decide +kernel) ▸ hl

private def d4 (x : ℕ) := (0xa279a59e69649a59239648e27e28608a59238648e28238a179d81f75c7de81f8a17de76075c6da71b6996da65879d71b5d65545996175545d651349169d71b8648e281f8a17de76065c6da61b6997de86079d71f61b6995da65859561765c6da5955134544d25134914d245034c3ce4134913ce45038d40f6176995d665869971b6586da5d65585955175544d66175995544d24134913ce45038d30f30b2893d245038d40f34c2ce2ca24818920734c3ce30b28d2892071481c61031850c2040 >>> (6 * x)) % 64
private theorem t4_6_0 : hInterval (numsOK 4 d4) 0 6 = true := by decide +kernel
private theorem t4_6_64 : hInterval (numsOK 4 d4) 64 6 = true := by decide +kernel
private theorem t4_6_128 : hInterval (numsOK 4 d4) 128 6 = true := by decide +kernel
private theorem t4_6_192 : hInterval (numsOK 4 d4) 192 6 = true := by decide +kernel
private theorem t4_7_0 : hInterval (numsOK 4 d4) 0 7 = true := hJoin t4_6_0 t4_6_64
private theorem t4_7_128 : hInterval (numsOK 4 d4) 128 7 = true := hJoin t4_6_128 t4_6_192
private theorem t4_8_0 : hInterval (numsOK 4 d4) 0 8 = true := hJoin t4_7_0 t4_7_128
private def path4 : List (Fin 4) := [0,0,0,1,1,2,0,1,2,0,0,3,1,0,1,0,2,1,0,2,1,0,2,1,0,1,0,0]
set_option maxRecDepth 20000 in
private theorem res4 : a 4 = 28 := by
  have h : Solvable 4 28 := runH_ok_spec path4 (by decide +kernel)
  apply Nat.le_antisymm (Nat.sInf_le h)
  have hl := numLower d4 (by decide +kernel) t4_8_0 (a 4) (Nat.sInf_mem (s := {m | Solvable 4 m}) ⟨_,h⟩)
  exact (show d4 (numCode (fun _ : Fin 4 => (1 : Fin 4))) = 28 by decide +kernel) ▸ hl

private def d5 (x : ℕ) := (0x972a4c88d264478b123c6890e14185162438b223c6890e345870a0c083021c280fe141870a0c0850603f80fdf3d7ef9ebc7cf5e3b7af1dba6ce5c3772f1dba70ddd396ed9ab47b01fbe810e1417f0a0c07d0603f78edf3d76f9ebc7cf603f7af1fbe76e9cb874f5e3b72e1dba70edd396ad1bb668cdb356ed9ab46cd5a3360bd9315ec98b064c5a3362c19b276e9cb86cd5c377af1dba78edd3974e5c376ad1bb670ddb356ed9ab868cd93166c98b064c582f62c17ae5eb96ac5cc582f5ac17ae58bd72d5cb562b5ab15aa58ad52956a94ac6ad19b260cd9315eb96b06cd5a3354b562b52b15aa509d5294e992a44aa13a650ad5294ea94a84ca5427488d32546992a44c954274a913a646890a0449522342911a2408d12162d19b268ddb3566d9ab464d5a3370edd397f0a0c07cf603f7af1dbe6ee9cb874e5e3b7af1fbe78edd3d6ce5c3772e1bba70ddb396ee9cb860bd9315ec98b064c5a3362c17b256b96ac5cb582f62c19b260bd7316cd5c376ad1bb670ddd396ed9cb86ad19b668cd93566c9ab46cd5a375eb96ac5cc582f5ab15ae58bd72d54b562b5ab15ae58ad52d56b96ac52a13aa509d3294e994a854a542b60cd9315ec98b05cb562f62d19b252a15aa509d5294e994a84c95223408d12146992a44c954274a911a246892a444852234a911a2488d121448501f4280f9e407cf1d3e78ea0305cd192e68c983464e1b3260d9a3678e9c449522342811a2407cf213c7501f3a70f9e407d1213e790a03a70d9e386cd1d3668e9c3c74e1f5eb98b05cb582f62c17ae60bd72d54a562b52a15aa58ad72d56a96ac6ad19b260bd9316ed9cb86cd5a3768cd9315eb98b064c58336ad19b65cb562b5ab15aa58ad52956a94ac52a13a6509d3294e994a854a542b509d32546892a44c9522752a13aa5eb96b05cb562f5ab15ae60bd731509d3254e992a44c952234a911a23e890a0449522342911a2408d1213c7501f3a70f9e407d1213e78ea03a70d9a386cd193668c983c74e1b2e58a942c64c172a50b96284c9113474e1b42911a2407d1213e78ea03270d9a306cd193e790a03c74e1f306cd192e68c982c54c173270d9a2c54a132250992284c91126488901a3078e204c9111e388901c3480f305cd192e58c983464e1b3260d9a2e58a982c54a172a50996305cb192a50992204c9111e388901c3460f182c5091e488901c3480f1a3058e16284880c244071a3078e182c50d14244070a20386080c3050608080 >>> (7 * x)) % 128
private theorem t5_6_0 : hInterval (numsOK 5 d5) 0 6 = true := by decide +kernel
private theorem t5_6_64 : hInterval (numsOK 5 d5) 64 6 = true := by decide +kernel
private theorem t5_6_128 : hInterval (numsOK 5 d5) 128 6 = true := by decide +kernel
private theorem t5_6_192 : hInterval (numsOK 5 d5) 192 6 = true := by decide +kernel
private theorem t5_6_256 : hInterval (numsOK 5 d5) 256 6 = true := by decide +kernel
private theorem t5_6_320 : hInterval (numsOK 5 d5) 320 6 = true := by decide +kernel
private theorem t5_6_384 : hInterval (numsOK 5 d5) 384 6 = true := by decide +kernel
private theorem t5_6_448 : hInterval (numsOK 5 d5) 448 6 = true := by decide +kernel
private theorem t5_6_512 : hInterval (numsOK 5 d5) 512 6 = true := by decide +kernel
private theorem t5_6_576 : hInterval (numsOK 5 d5) 576 6 = true := by decide +kernel
private theorem t5_6_640 : hInterval (numsOK 5 d5) 640 6 = true := by decide +kernel
private theorem t5_6_704 : hInterval (numsOK 5 d5) 704 6 = true := by decide +kernel
private theorem t5_6_768 : hInterval (numsOK 5 d5) 768 6 = true := by decide +kernel
private theorem t5_6_832 : hInterval (numsOK 5 d5) 832 6 = true := by decide +kernel
private theorem t5_6_896 : hInterval (numsOK 5 d5) 896 6 = true := by decide +kernel
private theorem t5_6_960 : hInterval (numsOK 5 d5) 960 6 = true := by decide +kernel
private theorem t5_7_0 : hInterval (numsOK 5 d5) 0 7 = true := hJoin t5_6_0 t5_6_64
private theorem t5_7_128 : hInterval (numsOK 5 d5) 128 7 = true := hJoin t5_6_128 t5_6_192
private theorem t5_7_256 : hInterval (numsOK 5 d5) 256 7 = true := hJoin t5_6_256 t5_6_320
private theorem t5_7_384 : hInterval (numsOK 5 d5) 384 7 = true := hJoin t5_6_384 t5_6_448
private theorem t5_7_512 : hInterval (numsOK 5 d5) 512 7 = true := hJoin t5_6_512 t5_6_576
private theorem t5_7_640 : hInterval (numsOK 5 d5) 640 7 = true := hJoin t5_6_640 t5_6_704
private theorem t5_7_768 : hInterval (numsOK 5 d5) 768 7 = true := hJoin t5_6_768 t5_6_832
private theorem t5_7_896 : hInterval (numsOK 5 d5) 896 7 = true := hJoin t5_6_896 t5_6_960
private theorem t5_8_0 : hInterval (numsOK 5 d5) 0 8 = true := hJoin t5_7_0 t5_7_128
private theorem t5_8_256 : hInterval (numsOK 5 d5) 256 8 = true := hJoin t5_7_256 t5_7_384
private theorem t5_8_512 : hInterval (numsOK 5 d5) 512 8 = true := hJoin t5_7_512 t5_7_640
private theorem t5_8_768 : hInterval (numsOK 5 d5) 768 8 = true := hJoin t5_7_768 t5_7_896
private theorem t5_9_0 : hInterval (numsOK 5 d5) 0 9 = true := hJoin t5_8_0 t5_8_256
private theorem t5_9_512 : hInterval (numsOK 5 d5) 512 9 = true := hJoin t5_8_512 t5_8_768
private theorem t5_10_0 : hInterval (numsOK 5 d5) 0 10 = true := hJoin t5_9_0 t5_9_512
private def path5 : List (Fin 5) := [0,0,0,1,0,1,0,1,0,0,2,2,3,0,0,1,2,0,0,3,1,0,0,2,3,0,0,1,2,0,1,2,0,0,4,1,0,1,0,0,3,2,0,0,1,3,0,0,2,1,0,2,1,0,1,0,0]
set_option maxRecDepth 20000 in
private theorem res5 : a 5 = 57 := by
  have h : Solvable 5 57 := runH_ok_spec path5 (by decide +kernel)
  apply Nat.le_antisymm (Nat.sInf_le h)
  have hl := numLower d5 (by decide +kernel) t5_10_0 (a 5) (Nat.sInf_mem (s := {m | Solvable 5 m}) ⟨_,h⟩)
  exact (show d5 (numCode (fun _ : Fin 5 => (1 : Fin 4))) = 57 by decide +kernel) ▸ hl

private def d6 (x : ℕ) := (0x8685848381848382807f82817f7e7d7c7d807f7e808382817f7e81807e7d7c7b7c7b7e7d7b7a7d7c7e7d7c7b7d7c7b7a7b7a79787a7978777978777678777675797c7b7a7c7f7e7d7b7a7d7c7a797877787b7a797b7e7d7c7a7d7c7b797c7b7a777679787679787779787b7a78777a797675747375787776747776757376757478777a79777679787a79787779787776737275747275747375747776747376757675787775747776787776757776757475747372747372717372717072717073777675747675747375747372747372717271706f71747372707372716f72717071706f6e706f6e6d6f6e6d6c6e6d6c6f706f6e6d6f6e6d6c6e6d6c6b6d6c6b6a65646362646766656366656462656463686b6a696b6e6d6c6a6d6c6b696c6b6a676669686669686769686b6a68676a69666564636568676664676665636665646c6f6e6d6f7271706e71706f6d706f6e737675747a7d7c7b79787b7a78777679727574737574777678777a7977767578717473727473727573727174727574736b6a6d6c6a6d6c6b6d6c6f6e6c6b6e6d6e71706f71707372747376757372717471707372706f72717372757472717473706f6e716f6e6d706e6d706f71706f726a696867696c6b6a68676a69676665646d706f6e706f6e716f6e6d706e71706f6c6b6a6d6b6a696c6a696c6b6d6c6b6e6b6a69686a6d6c6b69686b6a686b6a69646362615f6261606261646361605f625b5e5d5c5e61605f61606362605f5e6166656867656467666867666567666564656463626463626163626160626160635b5a5d5c5a5d5c5b5d5c5f5e5c5b5a5d56595857595c5b5a5c5b5e5d5b5a595c61606362605f62616362656462616463605f5e615f5e5d605e5d605f61605f626a696c6b69686b6a6c6b6a696b6a696865646766646366656766696866656867706f6e6d6b6a6d6c6e6d706f6d6c6b6e6f6e6d6c6a696c6b6968676a6c6b6a6d6968676668676665676665646665646364636261636261646261646361646362636261605e61605f5d5c5b5e605f5e616a696867656867666463626567666568636261605e61605f5d5c5f5e5c5b5a595a5d5c5b5d605f5e5c5b5e5d5b5a595859585b5a58575a595b5a59585a595857585756555756555456555453555453525a595857595c5b5a58575a595756555455585756585b5a59575a59585659585754535655535655545655585755545756535251505255545351545352505352515958575658575655575655545655545354535251535655545255545351545352535251504e51504f51504f4e504f4e515251504f4d504f4e4c4b4a4d4f4e4d5064636261636261606261605f61605f5e5f5e5d5c5e61605f5d5c5f5e5c5f5e5d5e5d5c5b59585b5a585756595b5a595c5d5c5b5a5c5b5a595b5a59585a59585b4d4c4b4a4c4f4e4d4b4a4d4c4a494847484b4a494b4e4d4c4a4d4c4b494c4b4a474649484649484749484b4a48474a494645444345484746444346454342414044474645474a494846494847454847464b4e4d4c5255545351505352504f4e514a4d4c4b4d4c4f4e504f52514f4e4d50494c4b4a4c4b4a4d4b4a494c4a4d4c4b434245444245444345444746444342453e41403f41444342444346454342414449484b4a48474a494b4a4d4c4a494c4b4847464947464548464548474948474a4241403f41444342403f42413f3e3d3c3d403f3e404342413f4241403e41403f3c3b3e3d3b3e3d3c3e3d403f3d3c3f3e3b3a39383a3d3c3b393c3b3a383b3a3954575655575a595856595857555857565b5e5d5c5e61605f5d605f5e5c5f5e5d5a595c5b595c5b5a5c5b5e5d5b5a5d5c59585756585b5a59575a595856595857676a69686a6d6c6b696c6b6a686b6a696e71706f7578777674737675737271746d706f6e706f727173727574727170736c6f6e6d6f6e6d706e6d6c6f6d706f6e666568676568676668676a6967666568616463626463666567666968666564676c6b6e6d6b6a6d6c6e6d706f6d6c6f6e6b6a696c6a69686b69686b6a6c6b6a6d65646362646766656362616462656463606362616362616462616063616463625f5e5d605e5d5c5f5d5c5f5e605f5e61666968676568676664636265676a69685352555452555453555457565453565556595857595c5b5a5c5b5e5d5b5a595859585b5a58575a595b5a59585a595857585756555756555456555453555453564e4d504f4d504f4e504f52514f4e515051545352545756555756595856555457545356555352555456555857555457565352515452515053515053525453525565646766646366656766656466656463605f62615f5e616062616463616063626b6a6968666568676d6c6f6e6c6b6a6d6a69686765646766686766696b6a696c64636261636261606261605f61605f625f5e5d5c5e5d5c5f5d5c5f5e605f5e615e5d5c5b59585b5a5c5b5a5d5f5e5d60656463666463626563626164666564675251504f51545352504f52514f4e4d4c55585756585b5a59575a59585659585754535655535655545655545355545356535251505255545351504f52504f4e4d4d4c4b4a4c4f4e4d4b4e4d4c4a4d4c4b505352515356555452515453555453564f5251504e4d504f51505352545352554e51504f51504f52504f4e514f5251504c4b4a494b4a49484a4948474948474a474645484645444745444746484746494e4d4c4b49484b4a4c4b4e4d4f4e4d504d4c4b4e4c4b4a4d4b4a494c4e4d4c4f575655545659585755545756545352515a5d5c5b5d5c5b5e5c5b5a5d5b5e5d5c5958575a58575659575655585a59585b58575655575a5958565558575958575a4c4b4a49474a49484a494c4b49484746434645444649484749484b4a48474645464548474544474648474645474645444544434244434241434241404241403f373a39383a3d3c3b3d3c3f3e3c3b3a3d3e41403f41444342444346454342414441404342403f42414342454442414443403f3e3d3f3e3d403e3d403f3d403f3e424144434140434244434241434241403d3c3f3e3c3f3e3d3f3e41403e3d403f403f3e3d3b3e3d3c3e3d403f3d3c3b3e3f3e3d3c3a3d3c3b3938373a3c3b3a3d41403f3e403f3e3d3f3e3d3c3e3d3c3b3c3b3a393b3e3d3c3a3d3c3b393c3b3a3b3a39383639383739383736383736393a3938373538373634333235373635382b2e2d2c2a2d2c2b2d2c2f2e2c2b2a2d26292827292c2b2a2c2b2e2d2b2a292c31303332302f32313332353432313433302f2e312f2e2d302e2d302f31302f32323534333538373638373a3937363534393c3b3a404342413f3e41403e3d3c3f3c3b3e3d3b3a3d3c3e3d403f3d3c3f3e3b3a39383a39383b39383b3a3c3b3a3d35343736343336353736353436353433302f32312f2e313032313433313033323b3a3938363538373d3c3f3e3c3b3a3d3a39383735343736383736393b3a393c34333231333231303231302f31302f322f2e2d302e2d2c2f2d2c2f2e302f2e313635343331303332343336353736353835343336343332353332313436353437525154535150535254535251535251504d4c4f4e4c4f4e4d4f4e51504e4d504f54535655535255545655545355545352535251505251504f51504f4e504f4e5149484b4a484b4a494b4a4d4c4a494c4b48474a49474649484a494c4b49484b4a4f4e51504e4d504f51505352504f52514e4d4c4f4d4c4b4e4c4b4e4d4f4e4d5058575a59575659585a59585759585756535255545251545355545756545356555e5d5c5b59585b5a605f62615f5e5d605d5c5b5a58575a595b5a595c5e5d5c5f575655545655545355545352545352555251505351504f52504f5251535251545958575654535655575655585a59585b5857565957565558565554575958575a51504f4e504f4e4d4f4e4d4c4e4d4c4b4c4b4a494b4e4d4c4a4d4c4b494c4b4a4b4a49484a49484749484746484746495251504f4d504f4e4c4b4a4d4f4e4d4c48474645474a494846494847454847464746454446454447454447464847464946454443414043424443464547464548494c4b4a4c4b4a4d4b4a494c4a4d4c4b474645444645444345444342444342454241404341403f42403f42414342414441403f42403f3e413f3e4140424140434847464947464548464544474948474a5655545351545352504f4e51535251504d504f4e504f4e514f4e4d504e51504f4c4b4a4d4b4a494c4a49484b4d4c4b4e575655545255545351504f52585756594b4a49484649484745444746444342414245444345484746444346454342414041404342403f4241434241404241403f403f3e3d3f3e3d3c3e3d3c3b3d3c3b3a36393837393c3b3a38373a39373635343d403f3e404342413f4241403e41403f3c3b3e3d3b3e3d3c3e3d403f3d3c3f3e3b3a39383a3d3c3b39383b3a383b3a3935343736343336353736353436353433302f32312f32313032313433313033323b3a3938363538373d3c3b3a3c3b3a393a39383735343736383736353736353834333231333231303231302f31302f2e2f2e2d2c2e31302f2d302f2e2c2f2e2d2e2d2c2b2d2c2b2a2c2b2a292b2a292c35343332303332312f2e2d30363534332a2d2c2b292c2b2a28272a292726252425282726282b2a29272a292826292827242326252326252426252827252427262322212022252423212423222023222131343332343736353336353432353433383b3a393f4241403e3d403f3d3c3b3e373a39383a393c3b3d3c3f3e3c3b3a3d363938373938373a38373639373a3938302f32312f3231303231343331302f322b2e2d2c2e2d302f31303332302f2e31363538373534373638373a3937363938353433363433323533323534363534372f2e2d2c2e31302f2d2c2b2e2c2f2e2d2a2d2c2b2d2c2b2e2c2b2a2d2b2e2d2c2928272a28272629272629282a29282b303332312f3231302e2d2c2f3134333229282b2a28272a29272629282625242320232221232625242625282725242322232225242221242325242322242322212221201f21201f1e201f1e1d1f1e1d2018171a19171a19181a191c1b19181b1a1b1e1d1c2225242321202322201f1e211e1d201f1d1c1f1e201f22211f1e21201d1c1b1e1c1b1a1d1b1a1d1c1e1d1c1f2f2e31302e2d302f31302f2e302f2e2d2a292c2b29282b2a2c2b2e2d2b2a2d2c35343332302f32313736393836353437343332312f2e313032313033353433362e2d2c2b2d2c2b2a2c2b2a292b2a292c2928272628272629272629282a29282b2827262523222524262524272928272a2f2e2d302e2d2c2f2d2c2b2e302f2e31282726252726252426252423252423221f2221202225242321242322202322211e1d201f1d1c1f1e201f22211f1e1d201d1c1b1a1c1b1a191b1a19181e1d1c1b171615141619181715141716141312111a1d1c1b21242322201f22211f1e1d20191c1b1a181b1a191f1e21201e1d1c1f181b1a19171a191816151817191c1b1a161514131114131214131211131211100d0c0f0e101312110f0e11100e0d100f18171a19171619181a191c1b19181b1a1716151816151417151413161817161915141312101312110f0e11100e0d0c0f0c0b0a090f1211100e0d100f0d0c0b0e0b0a0908060908070d0c0f0e0c0b0a0d0a090807050807060403060503020100 >>> (8 * x)) % 256
private theorem t6_6_0 : hInterval (numsOK 6 d6) 0 6 = true := by decide +kernel
private theorem t6_6_64 : hInterval (numsOK 6 d6) 64 6 = true := by decide +kernel
private theorem t6_6_128 : hInterval (numsOK 6 d6) 128 6 = true := by decide +kernel
private theorem t6_6_192 : hInterval (numsOK 6 d6) 192 6 = true := by decide +kernel
private theorem t6_6_256 : hInterval (numsOK 6 d6) 256 6 = true := by decide +kernel
private theorem t6_6_320 : hInterval (numsOK 6 d6) 320 6 = true := by decide +kernel
private theorem t6_6_384 : hInterval (numsOK 6 d6) 384 6 = true := by decide +kernel
private theorem t6_6_448 : hInterval (numsOK 6 d6) 448 6 = true := by decide +kernel
private theorem t6_6_512 : hInterval (numsOK 6 d6) 512 6 = true := by decide +kernel
private theorem t6_6_576 : hInterval (numsOK 6 d6) 576 6 = true := by decide +kernel
private theorem t6_6_640 : hInterval (numsOK 6 d6) 640 6 = true := by decide +kernel
private theorem t6_6_704 : hInterval (numsOK 6 d6) 704 6 = true := by decide +kernel
private theorem t6_6_768 : hInterval (numsOK 6 d6) 768 6 = true := by decide +kernel
private theorem t6_6_832 : hInterval (numsOK 6 d6) 832 6 = true := by decide +kernel
private theorem t6_6_896 : hInterval (numsOK 6 d6) 896 6 = true := by decide +kernel
private theorem t6_6_960 : hInterval (numsOK 6 d6) 960 6 = true := by decide +kernel
private theorem t6_6_1024 : hInterval (numsOK 6 d6) 1024 6 = true := by decide +kernel
private theorem t6_6_1088 : hInterval (numsOK 6 d6) 1088 6 = true := by decide +kernel
private theorem t6_6_1152 : hInterval (numsOK 6 d6) 1152 6 = true := by decide +kernel
private theorem t6_6_1216 : hInterval (numsOK 6 d6) 1216 6 = true := by decide +kernel
private theorem t6_6_1280 : hInterval (numsOK 6 d6) 1280 6 = true := by decide +kernel
private theorem t6_6_1344 : hInterval (numsOK 6 d6) 1344 6 = true := by decide +kernel
private theorem t6_6_1408 : hInterval (numsOK 6 d6) 1408 6 = true := by decide +kernel
private theorem t6_6_1472 : hInterval (numsOK 6 d6) 1472 6 = true := by decide +kernel
private theorem t6_6_1536 : hInterval (numsOK 6 d6) 1536 6 = true := by decide +kernel
private theorem t6_6_1600 : hInterval (numsOK 6 d6) 1600 6 = true := by decide +kernel
private theorem t6_6_1664 : hInterval (numsOK 6 d6) 1664 6 = true := by decide +kernel
private theorem t6_6_1728 : hInterval (numsOK 6 d6) 1728 6 = true := by decide +kernel
private theorem t6_6_1792 : hInterval (numsOK 6 d6) 1792 6 = true := by decide +kernel
private theorem t6_6_1856 : hInterval (numsOK 6 d6) 1856 6 = true := by decide +kernel
private theorem t6_6_1920 : hInterval (numsOK 6 d6) 1920 6 = true := by decide +kernel
private theorem t6_6_1984 : hInterval (numsOK 6 d6) 1984 6 = true := by decide +kernel
private theorem t6_6_2048 : hInterval (numsOK 6 d6) 2048 6 = true := by decide +kernel
private theorem t6_6_2112 : hInterval (numsOK 6 d6) 2112 6 = true := by decide +kernel
private theorem t6_6_2176 : hInterval (numsOK 6 d6) 2176 6 = true := by decide +kernel
private theorem t6_6_2240 : hInterval (numsOK 6 d6) 2240 6 = true := by decide +kernel
private theorem t6_6_2304 : hInterval (numsOK 6 d6) 2304 6 = true := by decide +kernel
private theorem t6_6_2368 : hInterval (numsOK 6 d6) 2368 6 = true := by decide +kernel
private theorem t6_6_2432 : hInterval (numsOK 6 d6) 2432 6 = true := by decide +kernel
private theorem t6_6_2496 : hInterval (numsOK 6 d6) 2496 6 = true := by decide +kernel
private theorem t6_6_2560 : hInterval (numsOK 6 d6) 2560 6 = true := by decide +kernel
private theorem t6_6_2624 : hInterval (numsOK 6 d6) 2624 6 = true := by decide +kernel
private theorem t6_6_2688 : hInterval (numsOK 6 d6) 2688 6 = true := by decide +kernel
private theorem t6_6_2752 : hInterval (numsOK 6 d6) 2752 6 = true := by decide +kernel
private theorem t6_6_2816 : hInterval (numsOK 6 d6) 2816 6 = true := by decide +kernel
private theorem t6_6_2880 : hInterval (numsOK 6 d6) 2880 6 = true := by decide +kernel
private theorem t6_6_2944 : hInterval (numsOK 6 d6) 2944 6 = true := by decide +kernel
private theorem t6_6_3008 : hInterval (numsOK 6 d6) 3008 6 = true := by decide +kernel
private theorem t6_6_3072 : hInterval (numsOK 6 d6) 3072 6 = true := by decide +kernel
private theorem t6_6_3136 : hInterval (numsOK 6 d6) 3136 6 = true := by decide +kernel
private theorem t6_6_3200 : hInterval (numsOK 6 d6) 3200 6 = true := by decide +kernel
private theorem t6_6_3264 : hInterval (numsOK 6 d6) 3264 6 = true := by decide +kernel
private theorem t6_6_3328 : hInterval (numsOK 6 d6) 3328 6 = true := by decide +kernel
private theorem t6_6_3392 : hInterval (numsOK 6 d6) 3392 6 = true := by decide +kernel
private theorem t6_6_3456 : hInterval (numsOK 6 d6) 3456 6 = true := by decide +kernel
private theorem t6_6_3520 : hInterval (numsOK 6 d6) 3520 6 = true := by decide +kernel
private theorem t6_6_3584 : hInterval (numsOK 6 d6) 3584 6 = true := by decide +kernel
private theorem t6_6_3648 : hInterval (numsOK 6 d6) 3648 6 = true := by decide +kernel
private theorem t6_6_3712 : hInterval (numsOK 6 d6) 3712 6 = true := by decide +kernel
private theorem t6_6_3776 : hInterval (numsOK 6 d6) 3776 6 = true := by decide +kernel
private theorem t6_6_3840 : hInterval (numsOK 6 d6) 3840 6 = true := by decide +kernel
private theorem t6_6_3904 : hInterval (numsOK 6 d6) 3904 6 = true := by decide +kernel
private theorem t6_6_3968 : hInterval (numsOK 6 d6) 3968 6 = true := by decide +kernel
private theorem t6_6_4032 : hInterval (numsOK 6 d6) 4032 6 = true := by decide +kernel
private theorem t6_7_0 : hInterval (numsOK 6 d6) 0 7 = true := hJoin t6_6_0 t6_6_64
private theorem t6_7_128 : hInterval (numsOK 6 d6) 128 7 = true := hJoin t6_6_128 t6_6_192
private theorem t6_7_256 : hInterval (numsOK 6 d6) 256 7 = true := hJoin t6_6_256 t6_6_320
private theorem t6_7_384 : hInterval (numsOK 6 d6) 384 7 = true := hJoin t6_6_384 t6_6_448
private theorem t6_7_512 : hInterval (numsOK 6 d6) 512 7 = true := hJoin t6_6_512 t6_6_576
private theorem t6_7_640 : hInterval (numsOK 6 d6) 640 7 = true := hJoin t6_6_640 t6_6_704
private theorem t6_7_768 : hInterval (numsOK 6 d6) 768 7 = true := hJoin t6_6_768 t6_6_832
private theorem t6_7_896 : hInterval (numsOK 6 d6) 896 7 = true := hJoin t6_6_896 t6_6_960
private theorem t6_7_1024 : hInterval (numsOK 6 d6) 1024 7 = true := hJoin t6_6_1024 t6_6_1088
private theorem t6_7_1152 : hInterval (numsOK 6 d6) 1152 7 = true := hJoin t6_6_1152 t6_6_1216
private theorem t6_7_1280 : hInterval (numsOK 6 d6) 1280 7 = true := hJoin t6_6_1280 t6_6_1344
private theorem t6_7_1408 : hInterval (numsOK 6 d6) 1408 7 = true := hJoin t6_6_1408 t6_6_1472
private theorem t6_7_1536 : hInterval (numsOK 6 d6) 1536 7 = true := hJoin t6_6_1536 t6_6_1600
private theorem t6_7_1664 : hInterval (numsOK 6 d6) 1664 7 = true := hJoin t6_6_1664 t6_6_1728
private theorem t6_7_1792 : hInterval (numsOK 6 d6) 1792 7 = true := hJoin t6_6_1792 t6_6_1856
private theorem t6_7_1920 : hInterval (numsOK 6 d6) 1920 7 = true := hJoin t6_6_1920 t6_6_1984
private theorem t6_7_2048 : hInterval (numsOK 6 d6) 2048 7 = true := hJoin t6_6_2048 t6_6_2112
private theorem t6_7_2176 : hInterval (numsOK 6 d6) 2176 7 = true := hJoin t6_6_2176 t6_6_2240
private theorem t6_7_2304 : hInterval (numsOK 6 d6) 2304 7 = true := hJoin t6_6_2304 t6_6_2368
private theorem t6_7_2432 : hInterval (numsOK 6 d6) 2432 7 = true := hJoin t6_6_2432 t6_6_2496
private theorem t6_7_2560 : hInterval (numsOK 6 d6) 2560 7 = true := hJoin t6_6_2560 t6_6_2624
private theorem t6_7_2688 : hInterval (numsOK 6 d6) 2688 7 = true := hJoin t6_6_2688 t6_6_2752
private theorem t6_7_2816 : hInterval (numsOK 6 d6) 2816 7 = true := hJoin t6_6_2816 t6_6_2880
private theorem t6_7_2944 : hInterval (numsOK 6 d6) 2944 7 = true := hJoin t6_6_2944 t6_6_3008
private theorem t6_7_3072 : hInterval (numsOK 6 d6) 3072 7 = true := hJoin t6_6_3072 t6_6_3136
private theorem t6_7_3200 : hInterval (numsOK 6 d6) 3200 7 = true := hJoin t6_6_3200 t6_6_3264
private theorem t6_7_3328 : hInterval (numsOK 6 d6) 3328 7 = true := hJoin t6_6_3328 t6_6_3392
private theorem t6_7_3456 : hInterval (numsOK 6 d6) 3456 7 = true := hJoin t6_6_3456 t6_6_3520
private theorem t6_7_3584 : hInterval (numsOK 6 d6) 3584 7 = true := hJoin t6_6_3584 t6_6_3648
private theorem t6_7_3712 : hInterval (numsOK 6 d6) 3712 7 = true := hJoin t6_6_3712 t6_6_3776
private theorem t6_7_3840 : hInterval (numsOK 6 d6) 3840 7 = true := hJoin t6_6_3840 t6_6_3904
private theorem t6_7_3968 : hInterval (numsOK 6 d6) 3968 7 = true := hJoin t6_6_3968 t6_6_4032
private theorem t6_8_0 : hInterval (numsOK 6 d6) 0 8 = true := hJoin t6_7_0 t6_7_128
private theorem t6_8_256 : hInterval (numsOK 6 d6) 256 8 = true := hJoin t6_7_256 t6_7_384
private theorem t6_8_512 : hInterval (numsOK 6 d6) 512 8 = true := hJoin t6_7_512 t6_7_640
private theorem t6_8_768 : hInterval (numsOK 6 d6) 768 8 = true := hJoin t6_7_768 t6_7_896
private theorem t6_8_1024 : hInterval (numsOK 6 d6) 1024 8 = true := hJoin t6_7_1024 t6_7_1152
private theorem t6_8_1280 : hInterval (numsOK 6 d6) 1280 8 = true := hJoin t6_7_1280 t6_7_1408
private theorem t6_8_1536 : hInterval (numsOK 6 d6) 1536 8 = true := hJoin t6_7_1536 t6_7_1664
private theorem t6_8_1792 : hInterval (numsOK 6 d6) 1792 8 = true := hJoin t6_7_1792 t6_7_1920
private theorem t6_8_2048 : hInterval (numsOK 6 d6) 2048 8 = true := hJoin t6_7_2048 t6_7_2176
private theorem t6_8_2304 : hInterval (numsOK 6 d6) 2304 8 = true := hJoin t6_7_2304 t6_7_2432
private theorem t6_8_2560 : hInterval (numsOK 6 d6) 2560 8 = true := hJoin t6_7_2560 t6_7_2688
private theorem t6_8_2816 : hInterval (numsOK 6 d6) 2816 8 = true := hJoin t6_7_2816 t6_7_2944
private theorem t6_8_3072 : hInterval (numsOK 6 d6) 3072 8 = true := hJoin t6_7_3072 t6_7_3200
private theorem t6_8_3328 : hInterval (numsOK 6 d6) 3328 8 = true := hJoin t6_7_3328 t6_7_3456
private theorem t6_8_3584 : hInterval (numsOK 6 d6) 3584 8 = true := hJoin t6_7_3584 t6_7_3712
private theorem t6_8_3840 : hInterval (numsOK 6 d6) 3840 8 = true := hJoin t6_7_3840 t6_7_3968
private theorem t6_9_0 : hInterval (numsOK 6 d6) 0 9 = true := hJoin t6_8_0 t6_8_256
private theorem t6_9_512 : hInterval (numsOK 6 d6) 512 9 = true := hJoin t6_8_512 t6_8_768
private theorem t6_9_1024 : hInterval (numsOK 6 d6) 1024 9 = true := hJoin t6_8_1024 t6_8_1280
private theorem t6_9_1536 : hInterval (numsOK 6 d6) 1536 9 = true := hJoin t6_8_1536 t6_8_1792
private theorem t6_9_2048 : hInterval (numsOK 6 d6) 2048 9 = true := hJoin t6_8_2048 t6_8_2304
private theorem t6_9_2560 : hInterval (numsOK 6 d6) 2560 9 = true := hJoin t6_8_2560 t6_8_2816
private theorem t6_9_3072 : hInterval (numsOK 6 d6) 3072 9 = true := hJoin t6_8_3072 t6_8_3328
private theorem t6_9_3584 : hInterval (numsOK 6 d6) 3584 9 = true := hJoin t6_8_3584 t6_8_3840
private theorem t6_10_0 : hInterval (numsOK 6 d6) 0 10 = true := hJoin t6_9_0 t6_9_512
private theorem t6_10_1024 : hInterval (numsOK 6 d6) 1024 10 = true := hJoin t6_9_1024 t6_9_1536
private theorem t6_10_2048 : hInterval (numsOK 6 d6) 2048 10 = true := hJoin t6_9_2048 t6_9_2560
private theorem t6_10_3072 : hInterval (numsOK 6 d6) 3072 10 = true := hJoin t6_9_3072 t6_9_3584
private theorem t6_11_0 : hInterval (numsOK 6 d6) 0 11 = true := hJoin t6_10_0 t6_10_1024
private theorem t6_11_2048 : hInterval (numsOK 6 d6) 2048 11 = true := hJoin t6_10_2048 t6_10_3072
private theorem t6_12_0 : hInterval (numsOK 6 d6) 0 12 = true := hJoin t6_11_0 t6_11_2048
private def path6 : List (Fin 6) := [0,0,0,1,0,1,0,1,0,0,2,2,3,0,0,1,2,0,0,3,1,1,4,0,0,2,1,1,3,0,0,4,1,1,2,0,0,3,1,0,1,0,0,4,2,0,2,0,0,1,1,3,0,1,3,0,0,5,1,1,2,0,1,2,0,0,4,1,1,3,0,0,2,1,1,4,0,0,3,1,0,3,1,0,1,0,2,1,0,2,1,0,2,1,0,1,0,0]
set_option maxRecDepth 20000 in
private theorem res6 : a 6 = 98 := by
  have h : Solvable 6 98 := runH_ok_spec path6 (by decide +kernel)
  apply Nat.le_antisymm (Nat.sInf_le h)
  have hl := numLower d6 (by decide +kernel) t6_12_0 (a 6) (Nat.sInf_mem (s := {m | Solvable 6 m}) ⟨_,h⟩)
  exact (show d6 (numCode (fun _ : Fin 6 => (1 : Fin 4))) = 98 by decide +kernel) ▸ hl

private def d7 (x : ℕ) := (0xe9e8e7e6e4e7e6e5e3e2e5e4e2e1e0dfe0e3e2e1e3e6e5e4e2e1e4e3e1e0dfdedfdee1e0dedde0dfe1e0dfdee0dfdedddedddcdbdddcdbdadcdbdad9dbdad9d8d8d7d6d5d7dad9d8d6d9d8d7d5d8d7d6dbdedddcdee1e0dfdde0dfdedcdfdedddad9dcdbd9dcdbdadcdbdedddbdadddcd9d8d7d6d8dbdad9d7dad9d8d6d9d8d7d7d6d5d4d2d5d4d3d5d4d7d6d4d3d2d5ced1d0cfd1d4d3d2d4d3d6d5d3d2d1d4d9d8dbdad8d7dad9dbdad9d8dad9d8d7d8d7d6d5d7d6d5d4d6d5d4d3d5d4d3d6d6d5d4d3d1d4d3d2d0cfd2d1cfcecdcccdd0cfced0d3d2d1cfced1d0cecdcccbcccbcecdcbcacdcccecdcccbcdcccbcacbcac9c8cac9c8c7c9c8c7c6c8c7c6c5d0cfcecdcfd2d1d0ced1d0cfcdd0cfced3d6d5d4d6d9d8d7d5d8d7d6d4d7d6d5d2d1d4d3d1d4d3d2d4d3d6d5d3d2d5d4d1d0cfced0d3d2d1cfced1d0cecdcccbcfd2d1d0d2d5d4d3d1d4d3d2d0d3d2d1d6d9d8d7dde0dfdedcdbdedddbdad9dcd5d8d7d6d8d7dad9dbdadddcdad9d8dbd4d7d6d5d7d6d5d8d6d5d4d7d5d8d7d6cecdd0cfcdd0cfced0cfd2d1cfcecdd0c9cccbcacccfcecdcfced1d0cecdcccfd4d3d6d5d3d2d5d4d6d5d8d7d5d4d7d6d3d2d1d4d2d1d0d3d1d0d3d2d4d3d2d5cdcccbcacccfcecdcbcacdcccac9c8c7c8cbcac9cbcecdcccacdcccbc9cccbcac7c6c9c8c6c9c8c7c9c8cbcac8c7cac9c6c5c4c3c5c8c7c6c4c7c6c5c3c6c5c4cfcecdcccacdcccbcdcccfcecccbcacdc6c9c8c7c9cccbcacccbcecdcbcac9ccd1d0d3d2d0cfd2d1d3d2d1d0d2d1d0cfd0cfcecdcfcecdcccecdcccbcdcccbcac2c5c4c3c5c8c7c6c8c7cac9c7c6c5c8c1c4c3c2c4c7c6c5c7c6c9c8c6c5c4c7cccbcecdcbcacdcccecdd0cfcdcccfcecbcac9c8cac9c8cbc9c8cbcac8cbcac9cdcccfcecccbcecdcfcecdcccecdcccbc8c7cac9c7cac9c8cac9cccbc9c8cbcacbcac9c8c6c9c8c7c9c8cbcac8c7c6c9cac9c8c7c5c8c7c6c4c3c2c5c7c6c5c8cccbcac9cbcac9c8cac9c8c7c9c8c7c6c7c6c5c4c6c9c8c7c5c8c7c6c4c7c6c5c6c5c4c3c1c4c3c2c4c3c2c1c3c2c1c4c5c4c3c2c0c3c2c1bfbebdc0c2c1c0c3cecdcccbc9cccbcac8c7cac9c7c6c5c4c5c8c7c6c8cbcac9c7c6c9c8c6c5c4c3c4c3c6c5c3c2c5c4c6c5c4c3c5c4c3c2c3c2c1c0c2c1c0bfc1c0bfbec0bfbebdc1c4c3c2c4c7c6c5c3c2c5c4c2c1c0bfc0c3c2c1c3c6c5c4c2c5c4c3c1c4c3c2bfbec1c0bec1c0bfc1c0c3c2c0bfc2c1bebdbcbbbdc0bfbebcbfbebdbbbebdbcc0bfc2c1bfbec1c0c2c1c0bfc1c0bfbebbbabdbcbabdbcbbbdbcbfbebcbbbebdbebdbcbbb9bcbbbabcbbbab9bbbab9bcbdbcbbbab8bbbab9b7b6b5b8bab9b8bbbfbebdbcbebdbcbbbdbcbbbabcbbbab9bab9b8b7b9bcbbbab8bbbab9b7bab9b8b9b8b7b6b8b7b6b5b7b6b5b4b6b5b4b7b8b7b6b5b7b6b5b4b6b5b4b3b5b4b3b6a8a7a6a5a7aaa9a8a6a9a8a7a5a8a7a6abaeadacaeb1b0afadb0afaeacafaeadaaa9acaba9acabaaacabaeadabaaadaca9a8a7a6a8abaaa9a7aaa9a8a6a9a8a7afb2b1b0b2b5b4b3b1b4b3b2b0b3b2b1b6b9b8b7bdc0bfbebcbbbebdbbbab9bcb5b8b7b6b8b7bab9bbbabdbcbab9b8bbb4b7b6b5b7b6b5b8b6b5b4b7b5b8b7b6aeadb0afadb0afaeb0afb2b1afaeadb0a9acabaaacafaeadafaeb1b0aeadacafb4b3b6b5b3b2b5b4b6b5b8b7b5b4b7b6b3b2b1b4b2b1b0b3b1b0b3b2b4b3b2b5adacabaaacafaeadabaaadacaaa9a8a7a8abaaa9abaeadacaaadacaba9acabaaa7a6a9a8a6a9a8a7a9a8abaaa8a7aaa9a6a5a4a3a5a8a7a6a4a7a6a5a3a6a5a4b7bab9b8babdbcbbb9bcbbbab8bbbab9bec1c0bfc5c8c7c6c4c3c6c5c3c2c1c4bdc0bfbec0bfc2c1c3c2c5c4c2c1c0c3bcbfbebdbfbebdc0bebdbcbfbdc0bfbec2c5c4c3c5c8c7c6c4c7c6c5c3c6c5c4c9cccbcad0d3d2d1cfced1d0cecdcccfc8cbcac9cbcacdcccecdd0cfcdcccbcec7cac9c8cac9c8cbc9c8c7cac8cbcac9c1c0c3c2c0c3c2c1c3c2c5c4c2c1c4c3c4c7c6c5c7cac9c8cac9cccbc9c8c7cac7c6c9c8c6c5c8c7c9c8cbcac8c7cac9c6c5c4c7c5c4c3c6c4c3c6c5c7c6c5c8c0bfbebdbfc2c1c0bec1c0bfbdc0bfbec3c6c5c4c6c9c8c7c5c4c7c6c8c7c6c9c2c5c4c3c1c0c3c2c4c3c6c5c7c6c5c8c1c4c3c2c4c3c2c5c3c2c1c4c2c5c4c3b6b5b8b7b5b8b7b6b8b7bab9b7b6b5b8b1b4b3b2b4b7b6b5b7b6b9b8b6b5b4b7bcbbbebdbbbabdbcbebdc0bfbdbcbfbebbbab9bcbab9b8bbb9b8bbbabcbbbabdb5b8b7b6b8bbbab9bbbabdbcbab9b8bbbcbfbebdbfc2c1c0c2c1c4c3c1c0bfc2bfbec1c0bebdc0bfc1c0c3c2c0bfc2c1bebdbcbfbdbcbbbebcbbbebdbfbebdc0c0bfc2c1bfbec1c0c2c1c0bfc1c0bfbebbbabdbcbab9bcbbbdbcbfbebcbbbebdc6c5c4c3c1c0c3c2c8c7cac9c7c6c5c8c5c4c3c2c0bfc2c1c3c2c1c4c6c5c4c7bfbebdbcbebdbcbbbdbcbbbabcbbbabdbab9b8bbb9b8b7bab8b7bab9bbbab9bcc1c0bfbebcbbbebdbfbec1c0c2c1c0c3c0bfbec1bfbebdc0bebdbcbfc1c0bfc2b5b4b3b2b4b7b6b5b3b2b5b4b2b1b0afb0b3b2b1b3b6b5b4b2b5b4b3b1b4b3b2afaeb1b0aeb1b0afb1b0b3b2b0afb2b1aeadacabadb0afaeacabaeadabaaa9a8b4b7b6b5b7bab9b8b6b9b8b7b5b8b7b6bbbebdbcbec1c0bfbdbcbfbec0bfbec1babdbcbbb9b8bbbabcbbbebdbfbebdc0b9bcbbbabcbbbabdbbbab9bcbabdbcbbb3b2b5b4b2b5b4b3b5b4b3b2b4b3b2b5b2b1b0b3b1b0afb2b0afb2b1b3b2b1b4b9b8b7b6b4b3b6b5b7b6b9b8bab9b8bbb8b7b6b9b7b6b5b8b6b5b4b7b9b8b7bab2b1b0afb1b4b3b2b0afb2b1afaeadacb5b8b7b6b8b7b6b9b7b6b5b8b6b9b8b7b4b3b2b5b3b2b1b4b2b1b4b3b5b4b3b6b3b2b1b0b2b5b4b3b1b0b3b2b4b3b2b5a7a6a5a4a2a5a4a3a5a4a7a6a4a3a2a59ea1a09fa1a4a3a2a4a3a6a5a3a2a1a4a9a8abaaa8a7aaa9abaaa9a8aaa9a8a7a8a7a6a5a7a6a5a4a6a5a4a3a5a4a3a69e9da09f9da09f9ea09fa2a19f9e9da0999c9b9a9c9f9e9d9f9ea1a09e9d9c9fa4a3a6a5a3a2a5a4a6a5a8a7a5a4a7a6a3a2a1a4a2a1a0a3a1a0a3a2a4a3a2a5adacafaeacabaeadafaeadacaeadacaba8a7aaa9a7a6a9a8aaa9acaba9a8abaaabaaa9a8a6a9a8a7a9a8abaaa8a7a6a9aaa9a8a7a5a8a7a6a4a3a2a5a7a6a5a8acabaaa9abaaa9a8aaa9a8a7a9a8a7a6a7a6a5a4a6a5a4a7a5a4a7a6a4a7a6a5a6a5a4a3a1a4a3a2a09f9ea1a3a2a1a4a5a4a3a2a0a3a2a19f9e9da0a2a1a0a39a9998979598979698979a9997969598919493929497969597969998969594979c9b9e9d9b9a9d9c9e9d9c9b9d9c9b9a9b9a99989a99989799989796989796998d908f8e909392919392959492919093949796959b9e9d9c9a999c9b9998979a979699989695989799989b9a98979a9996959497959493969493969597969598a09fa2a19f9ea1a0a2a1a09fa1a09f9e9b9a9d9c9a999c9b9d9c9f9e9c9b9e9da6a5a4a3a1a0a3a2a8a7aaa9a7a6a5a8a5a4a3a2a09fa2a1a3a2a1a4a6a5a4a79f9e9d9c9e9d9c9b9d9c9b9a9c9b9a9d9a99989b9998979a98979a999b9a999ca1a09f9e9c9b9e9d9f9e9da0a2a1a0a3a09f9ea19f9e9da09e9d9c9fa1a09fa2b5b4b7b6b4b3b6b5b7b6b5b4b6b5b4b3b0afb2b1afb2b1b0b2b1b4b3b1b0b3b2b3b2b1b0aeb1b0afb1b0b3b2b0afaeb1b2b1b0afadb0afaeacabaaadafaeadb0a8a7aaa9a7a6a9a8aaa9a8a7a9a8a7a6a3a2a5a4a2a1a4a3a5a4a7a6a4a3a6a5aeadacaba9a8abaab0afb2b1afaeadb0adacabaaa8a7aaa9abaaa9acaeadacafbbbabdbcbab9bcbbbdbcbbbabcbbbab9b6b5b8b7b5b4b7b6b8b7bab9b7b6b9b8bdbcbbbab8bbbab9bbbabdbcbab9b8bbbcbbbab9b7bab9b8b6b5b4b7b9b8b7babab9b8b7b9b8b7b6b8b7b6b5b7b6b5b8b5b4b3b6b4b3b2b5b3b2b5b4b6b5b4b7b4b3b2b5b3b2b1b4b2b1b0b3b5b4b3b6b7b6b5b4b2b5b4b3b1b0afb2b4b3b2b5b4b3b2b1b3b2b1b0b2b1b0afb1b0afaeafaeadacaeb1b0afadb0afaeacafaeadaeadacaba9acabaaacabaaa9abaaa9acadacabaaa8abaaa9a7a6a5a8aaa9a8a7a7a6a5a4a6a5a4a3a5a4a3a2a4a3a2a5a2a1a0a3a1a09fa2a09fa2a1a3a2a1a4a9a8a7a6a4a3a6a5a7a6a9a8aaa9a8aba8a7a6a5a7a6a5a8a6a5a4a7a5a8a7a6aeadacabadacabaaacabaaa9abaaa9a8a9a8a7a6a8a7aaa9a7aaa9a8a6a9a8a7a8a7a6a5a3a6a5a4a6a5a4a3a5a4a3a6a7a6a5a4a2a5a4a3a1a09fa2a4a3a2a5b1b0afaeb0afaeadafaeadacaeadacabacabaaa9abaeadacaaadacaba9acabaaabaaa9a8a6a9a8a7a5a4a3a6a8a7a6a9b2b1b0afadb0afaeacabaaadb3b2b1b4a6a5a4a3a1a4a3a2a09fa2a19f9e9d9c9da09f9ea0a3a2a19f9ea1a09e9d9c9b9c9b9e9d9b9a9d9c9e9d9c9b9d9c9b9a9b9a99989a99989799989796989796959d9c9b9a9c9f9e9d9b9a9d9c9a999897989b9a999b9e9d9c9a9d9c9b999c9b9a979699989699989799989b9a98979a99969594939598979694979695939695949c9b9a99979a99989a999c9b99989796939695949699989799989b9a9897969596959897959497969897969597969594959493929493929193929190929190939b9a99989699989795949796949392919295949395989796949396959392919091909392908f9291939291909291908f908f8e8d8f8e8d8c8e8d8c8b8d8c8b8e9998979694979695939295949291908f909392919396959492959493919493928f8e91908e91908f91909392908f92918e8d8c8b8d908f8e8c8b8e8d8b8a89888c8f8e8d8f9291908e91908f8d908f8e939695949a9d9c9b99989b9a98979699929594939594979698979a9997969598919493929493929593929194929594938b8a8d8c8a8d8c8b8d8c8f8e8c8b8e8d8e91908f91949392949396959392919491909392908f92919392959492919493908f8e918f8e8d908e8d908f91908f928a898887898c8b8a88878a89878685848d908f8e909392918f9291908e91908f8c8b8e8d8b8e8d8c8e8d908f8d8c8f8e8b8a89888a8d8c8b89888b8a8c8b8a8d98979695939695949291949391908f8e8f9291909295949391909392908f8e8d8e8d908f8d8c8f8e908f8e8d8f8e8d8c8d8c8b8a8c8b8a898b8a89888a8988878b8e8d8c8e91908f8d8c8f8e8c8b8a898a8d8c8b8d908f8e8c8f8e8d8b8e8d8c89888b8a888b8a898b8a8d8c8a898c8b88878685878a898886898887858887868a898c8b89888b8a8c8b8a898b8a89888584878684878685878689888685888788878685838685848685888785848386878685848285848381807f82848382858988878688878685878685848685848384838281838685848285848381848382838281807e81807f7d7c7b7e807f7e818a89888785888786848382858b8a898ca7a6a5a4a6a5a4a3a5a4a3a2a4a3a2a1a2a1a09fa1a4a3a2a0a3a2a19fa2a1a0a1a09f9ea09f9e9d9f9e9d9c9e9d9c9fa09f9e9d9f9e9d9c9e9d9c9b9d9c9b9e9a999897999c9b9a98979a99979695949da09f9ea09f9ea19f9e9da09ea1a09f9c9b9a9d9b9a999c9a999c9b9d9c9b9e9b9a99989a9d9c9b99989b9a9c9b9a9d9998979698979695979695949695949394939291939695949295949391949392939291908e91908f8d8c8b8e908f8e919a99989795989796949392959b9a999ca8a7a6a5a7a6a5a4a6a5a4a3a5a4a3a2a3a2a1a0a2a5a4a3a1a4a3a2a0a3a2a1a2a1a09fa1a09f9ea09f9e9d9f9e9da0a1a09f9ea09f9e9d9f9e9d9c9e9d9c9f88878685878a89888689888785888786878a89888a8d8c8b898c8b8a888b8a89868588878588878688878a89878685888584838284878685838281848281807f7f7e7d7c7e81807f7d807f7e7c7f7e7d82858483898c8b8a88878a898786858881848382848386858786898886858487808382818382818482818083818483827e7d7c7b797c7b7a7c7b7e7d7b7a797c75787776787b7a797b7a7d7c7a79787b807f82817f7e818082818483818083827f7e7d807e7d7c7f7d7c7f7e807f7e817d7c7b7a787b7a79777679787675747374777675777a79787679787775787776737275747275747375747776747376757271706f71747372706f72716f6e6d6c777675747679787775787776747776757a7d7c7b7d807f7e7c7f7e7d7b7e7d7c79787b7a787b7a797b7a7d7c7a797c7b78777675777a797876797877757877767e81807f81848382808382817f828180858887868c8f8e8d8b8a8d8c8a89888b84878685878689888a898c8b8988878a838685848685848785848386848786857d7c7f7e7c7f7e7d7f7e81807e7d807f80838281838285848685888785848386838285848281848385848786848386858281808381807f82807f8281838281847c7b7a797b7e7d7c7a7d7c7b797c7b7a7f8281808281808381807f82808382817e7d7c7f7d7c7b7e7c7b7e7d7f7e7d807d807f7e807f7e817f7e7d807e81807f767574737174737274737675737271746d706f6e70737271737275747271707378777a79777679787a7978777978777677767574767574737574737274737275696c6b6a6c6f6e6d6f6e71706e6d6c6f70737271777a79787675787775747376737275747271747375747776747376757271707371706f72706f7271737271747c7b7e7d7b7a7d7c7e7d7c7b7d7c7b7a777679787675787779787b7a78777a798281807f7d7c7f7e848386858382818481807f7e7c7b7e7d7f7e7d80828180837b7a79787a7978777978777678777679767574777574737674737675777675787d7c7b7a78777a797b7a797c7e7d7c7f7c7b7a7d7b7a797c7a79787b7d7c7b7e75747372707372716f6e71706e6d6c6b6c6f6e6d6f7271706e71706f6d706f6e6b6a6d6c6a6d6c6b6d6c6f6e6c6b6e6d6a696867696c6b6a68676a6967666564686b6a696b6e6d6c6a6d6c6b696c6b6a6f7271707679787775747776747372756e71706f7170737274737675737271746d706f6e706f6e716f6e6d706e71706f676669686669686769686b6a68676a696a6d6c6b6d706f6e706f72716f6e6d706d6c6f6e6c6b6e6d6f6e71706e6d706f6c6b6a6d6b6a696c6a696c6b6d6c6b6e66656463656867666463666563626160696c6b6a6c6f6e6d6b6e6d6c6a6d6c6b68676a69676a69686a696c6b69686b6a67666564666968676564676668676669979695949699989795989796949796959a9d9c9ba1a4a3a2a09fa2a19f9e9da0999c9b9a9c9b9e9d9f9ea1a09e9d9c9f989b9a999b9a999c9a99989b999c9b9a9ea1a09fa1a4a3a2a0a3a2a19fa2a1a0a5a8a7a6acafaeadabaaadacaaa9a8aba4a7a6a5a7a6a9a8aaa9acaba9a8a7aaa3a6a5a4a6a5a4a7a5a4a3a6a4a7a6a59d9c9f9e9c9f9e9d9f9ea1a09e9da09fa0a3a2a1a3a6a5a4a6a5a8a7a5a4a3a6a3a2a5a4a2a1a4a3a5a4a7a6a4a3a6a5a2a1a0a3a1a09fa2a09fa2a1a3a2a1a49c9b9a999b9e9d9c9a999c9b999897969fa2a1a0a2a5a4a3a1a0a3a2a0a3a2a19e9da09f9d9c9f9ea09fa2a19f9ea1a09d9c9b9a9c9f9e9d9b9a9d9c9a9d9c9baeb1b0afb1b4b3b2b0b3b2b1afb2b1b0b5b8b7b6bcbfbebdbbbabdbcbab9b8bbb4b7b6b5b7b6b9b8bab9bcbbb9b8b7bab3b6b5b4b6b5b4b7b5b4b3b6b4b7b6b5c1c4c3c2c4c7c6c5c3c6c5c4c2c5c4c3c8cbcac9cfd2d1d0cecdd0cfcdcccbcec7cac9c8cac9cccbcdcccfcecccbcacdc6c9c8c7c9c8c7cac8c7c6c9c7cac9c8c0bfc2c1bfc2c1c0c2c1c4c3c1c0c3c2bfbec1c0bec1c0bfc1c0c3c2c0bfc2c1c6c5c8c7c5c4c7c6c8c7cac9c7c6c9c8c5c4c3c6c4c3c2c5c3c2c5c4c6c5c4c7bfbebdbcbec1c0bfbdc0bfbebcbfbebdbebdbcbbbdc0bfbebcbbbebdbfbebdc0bdbcbbbab8b7bab9bbbabdbcbebdbcbfc0c3c2c1c3c2c1c4c2c1c0c3c1c4c3c2adacafaeacafaeadafaeb1b0aeadb0afb0b3b2b1b3b6b5b4b6b5b8b7b5b4b3b6b3b2b5b4b2b1b4b3b5b4b7b6b4b3b6b5b2b1b0b3b1b0afb2b0afb2b1b3b2b1b4b0afb2b1afb2b1b0b2b1b4b3b1b0b3b2afaeb1b0aeb1b0afb1b0b3b2b0afb2b1b6b5b8b7b5b4b7b6b8b7bab9b7b6b9b8b5b4b3b6b4b3b2b5b3b2b5b4b6b5b4b7bfbec1c0bebdc0bfc1c0bfbec0bfbebdbab9bcbbb9b8bbbabcbbbebdbbbabdbcc5c4c3c2c0bfc2c1c7c6c9c8c6c5c4c7c4c3c2c1bfbec1c0c2c1c0c3c5c4c3c6bebdbcbbbdbcbbbabcbbbab9bbbab9bcb9b8b7b6b8b7b6b9b7b6b9b8bab9b8bbb8b7b6b5b3b2b5b4b6b5b8b7b9b8b7babfbebdc0bebdbcbfbdbcbbbec0bfbec1acabaaa9abaeadacaaa9acaba9a8a7a6afb2b1b0b2b5b4b3b1b4b3b2b0b3b2b1aeadb0afadb0afaeb0afaeadafaeadb0adacabaaacafaeadabaaadacaaa9a8a7afaeadacaeb1b0afadb0afaeacafaeadaeadacabadb0afaeacabaeadafaeadb0adacabaaa8a7aaa9abaaadacaeadacafb0b3b2b1b3b2b1b4b2b1b0b3b1b4b3b2aeadacabadacabaaacabaaa9abaaa9aca9a8a7a6a8a7a6a9a7a6a9a8aaa9a8aba8a7a6a5a3a2a5a4a6a5a8a7a9a8a7aaafaeadb0aeadacafadacabaeb0afaeb1b1b0afaeb0b3b2b1afaeb1b0aeadacabb4b7b6b5b7b6b5b8b6b5b4b7b5b8b7b6b3b2b1b4b2b1b0b3b1b0afb2b4b3b2b5b2b1b0afb1b4b3b2b0afb2b1b3b2b1b4969594939194939294939695939291948d908f8e90939291939295949291909398979a99979699989a999c9b99989b9a9796959896959497959497969897969991949392949796959796999896959497989b9a999b9e9d9c9e9da09f9d9c9b9e9b9a9d9c9a999c9b9d9c9f9e9c9b9e9d9a99989b9998979a98979a999b9a999c9c9b9e9d9b9a9d9c9e9d9c9b9d9c9b9a979699989695989799989b9a98979a99a2a1a09f9d9c9f9ea09fa2a19f9e9da0a1a09f9e9c9b9e9d9b9a999c9e9d9c9f9b9a99989a999897999897969897969596959493959493969493969593969594959493929493929193929190929190939c9b9a99979a9998969594979998979a85848786848786858786898886858887888b8a898b8e8d8c8e8d908f8d8c8b8e8b8a8d8c8a898c8b8d8c8f8e8c8b8e8d8a89888b8988878a88878a898b8a898c8c8f8e8d8f9291909291949391908f928f8e91908e91908f91909392908f9291969598979594979698979a99979699989594939694939295939295949695949797969998969598979998979698979695929194939190939294939695939295949d9c9b9a98979a999f9ea1a09e9d9c9f9c9b9a99979699989a99989b9d9c9b9e9695949395949392949392919392919491908f8e908f8e918f8e919092919093908f8e8d8b8a8d8c8e8d908f91908f9297969598969594979594939698979699acabaeadabaaadacaeadacabadacabaaa7a6a9a8a6a9a8a7a9a8abaaa8a7aaa9aeadb0afadacafaeb0afaeadafaeadacadacabaaacabaaa9abaaa9a8aaa9a8aba3a2a5a4a2a5a4a3a5a4a7a6a4a3a6a5a2a1a4a3a1a0a3a2a4a3a6a5a3a2a5a4a9a8abaaa8a7aaa9abaaadacaaa9acaba8a7a6a9a7a6a5a8a6a5a8a7a9a8a7aab2b1b4b3b1b0b3b2b4b3b2b1b3b2b1b0adacafaeacabaeadafaeb1b0aeadb0afb8b7b6b5b3b2b5b4bab9bcbbb9b8b7bab7b6b5b4b2b1b4b3b5b4b3b6b8b7b6b9b1b0afaeb0afaeadafaeadacaeadacafacabaaadabaaa9acaaa9acabadacabaeb3b2b1b0aeadb0afb1b0afb2b4b3b2b5b2b1b0b3b1b0afb2b0afaeb1b3b2b1b4abaaa9a8aaa9a8a7a9a8a7a6a8a7a6a5a6a5a4a3a5a8a7a6a4a7a6a5a3a6a5a4a5a4a3a2a4a3a2a1a3a2a1a0a2a1a0a3acabaaa9a7aaa9a8a6a5a4a7a9a8a7a6a2a1a09fa1a4a3a2a0a3a2a19fa2a1a0a1a09f9ea09f9ea19f9ea1a0a2a1a0a3a09f9e9d9b9a9d9c9e9da09fa1a09fa2a3a6a5a4a6a5a4a7a5a4a3a6a4a7a6a5a1a09f9ea09f9e9d9f9e9d9c9e9d9c9f9c9b9a99979699989a999c9b9d9c9b9ea3a2a1a09e9da09fa1a0a3a2a4a3a2a5a2a1a0a3a1a09fa2a09f9ea1a3a2a1a4b0afaeadabaeadacaaa9a8abadacabaaa7aaa9a8aaa9a8aba9a8a7aaa8abaaa9a6a5a4a7a5a4a3a6a4a3a2a5a7a6a5a8b1b0afaeacafaeadabaaa9acb2b1b0b395949392909392918f8e91908e8d8c8b8c8f8e8d8f9291908e91908f8d908f8e8b8a8d8c8a8d8c8b8d8c8f8e8c8b8e8d8a898887898c8b8a88878a898786858490939291939695949291949391908f8e979a99989a9d9c9b999c9b9a989b9a99969598979598979698979a9997969998959493929497969593929594929594938f8e91908e91908f91908f8e908f8e8d8e8d8c8b8d908f8e8c8f8e8d8b8e8d8c8d8c8b8a8c8b8a898b8a89888a89888b949392918f9291908e8d8c8f91908f928e8d8c8b8d908f8e8c8b8e8d8b8a898891908f8e909392918f9291908e91908f908f8e8d8f8e8d8c8e8d8c8b8d8c8b8e8f8e8d8c8e8d8c8b8d8c8b8a8c8b8a8d84838281838685848281848381807f7e878a89888a8d8c8b898c8b8a888b8a89868588878588878688878a8987868988858483828487868583828584828584838b8e8d8c8e91908f8d908f8e8c8f8e8d8e8d8c8b8d908f8e8c8b8e8d8f8e8d908d8c8b8a88878a898b8a8d8c8e8d8c8f909392919392919492919093919493928a898c8b898c8b8a8c8b8a898b8a898c8988878684838685878689888a89888b8887868583828584868588878988878a8f8e8d908e8d8c8f8d8c8b8e908f8e9189888786888b8a8987868988868584838c8f8e8d8f8e8d908e8d8c8f8d908f8e8b8a898c8a89888b89888b8a8c8b8a8d8a898887898c8b8a88878a898b8a898c838281808281807f81807f7e807f7e7d7e7d7c7b7d807f7e7c7f7e7d7b7e7d7c7d7c7b7a7c7b7a797b7a79787a79787b848382817f8281807e7d7c7f81807f827e7d7c7b7d7c7b7a7c7b7a797b7a797c79787776787b7a79777679787a79787b7877767573727574767578777978777a7f7e7d807e7d7c7f7d7c7b7e807f7e8181807f7e807f7e7d7f7e7d7c7e7d7c7f7c7b7a79777679787a797c7b7d7c7b7e838281807e7d807f85848786848382858281808381807f82807f7e8183828184888786858386858482818083858483827f8281808281808381807f82808382817e7d7c7f7d7c7b7e7c7b7a7d7f7e7d808988878684878685838281848a89888b96959493959897969493969593929190999c9b9a9c9f9e9d9b9e9d9c9a9d9c9b98979a99979a99989a999c9b99989b9a9796959496999897959497969497969599989796989b9a9997969998969594939c9f9e9d9f9e9da09e9d9c9f9da09f9e9b9a999c9a99989b99989b9a9c9b9a9d9a999897999c9b9a98979a999b9a999c989796959396959492919093959493928f9291909291909391908f92909392918e8d8c8f8d8c8b8e8c8b8a8d8f8e8d909998979694979695939291949a99989b9b9a99989a9d9c9b99989b9a989796959ea1a09fa1a09fa2a09f9ea19fa2a1a09d9c9b9e9c9b9a9d9b9a9d9c9e9d9c9f9c9b9a999b9e9d9c9a999c9b9d9c9b9e878685848285848385848786848382857e81807f8184838284838685838281848584878684838685878685848685848384838281838281808281807f81807f7e7a7d7c7b7d807f7e7c7f7e7d7b7e7d7c797c7b7a7c7f7e7d7f7e81807e7d7c7f807f82817f82818082818483818083827f7e7d7c7e81807f7d807f7e7c7f7e7d7d7c7b7a787b7a797b7a7d7c7a79787b74777675777a79787a797c7b7978777a7f7e81807e7d807f81807f7e807f7e7d7e7d7c7b7d7c7b7a7c7b7a797b7a797c7c7b7a79777a79787675787775747372737675747679787775747776747372717271747371707372747372717372717071706f6e706f6e6d6f6e6d6c6e6d6c6b666568676568676668676a6967666968696c6b6a6c6f6e6d6f6e71706e6d6c6f6c6b6e6d6b6a6d6c6e6d706f6d6c6f6e6b6a696c6a69686b69686b6a6c6b6a6d6d706f6e707372717372757472717073747776757b7e7d7c7a797c7b7978777a777679787675787779787b7a78777a7976757477757473767473767577767578747376757376757476757877757473766f7271707271747375747776747372757a797c7b79787b7a7c7b7e7d7b7a7d7c7978777a78777679777679787a79787b737271707275747371707372706f6e6d6e71706f71706f72706f72716f7271706d6c6f6e6c6b6e6d6f6e71706e6d706f6c6b6a696b6e6d6c6a6d6c6b696c6b6a757473727073727173727574727170736c6f6e6d6f7271707271747371706f727776797876757877797877767877767576757473757473727473727173727170686b6a696b6e6d6c6e6d706f6d6c6b6e676a69686a6d6c6b6d6c6f6e6c6b6a6d7271747371707372747376757372757471706f6e706f6e716f6e71706e71706f737275747271747375747372747372716e6d706f6d706f6e706f72716f6e717071706f6e6c6f6e6d6f6e71706e6d6c6f706f6e6d6b6e6d6c6a69686b6d6c6b6e7271706f71706f6e706f6e6d6f6e6d6c6d6c6b6a6c6f6e6d6b6e6d6c6a6d6c6b6c6b6a69676a69686a6968676968676a6b6a6968666968676564636668676669747372716f7271706e6d706f6d6c6b6a6b6e6d6c6e71706f6d6c6f6e6c6b6a696a696c6b69686b6a6c6b6a696b6a696869686766686766656766656466656463676a69686a6d6c6b69686b6a6867666566696867696c6b6a686b6a69676a696865646766646766656766696866656867646362616366656462656463616463626665686765646766686766656766656461606362606362616362656462616463646362615f6261606261646361605f62636261605e61605f5d5c5b5e605f5e616564636264636261636261606261605f605f5e5d5f6261605e61605f5d605f5e5f5e5d5c5a5d5c5b5958575a5c5b5a5d6665646361646362605f5e61676665684e4d504f4d504f4e504f52514f4e4d50494c4b4a4c4f4e4d4f4e51504e4d4c4f54535655535255545655545355545352535251505251504f51504f4e504f4e5145484746484b4a494b4a4d4c4a49484b4c4f4e4d535655545251545351504f524f4e51504e4d504f51505352504f52514e4d4c4f4d4c4b4e4c4b4e4d4f4e4d5058575a59575659585a59585759585756535255545251545355545756545356555e5d5c5b59585b5a605f62615f5e5d605d5c5b5a58575a595b5a595c5e5d5c5f575655545655545355545352545352555251505351504f52504f5251535251545958575654535655575655585a59585b5857565957565558565554575958575a55585756585b5a595b5a5d5c5a59585b5c5f5e5d5f6261606261646361605f625f5e61605e5d605f61606362605f62615e5d5c5f5d5c5b5e5c5b5e5d5f5e5d60686b6a696b6e6d6c6a6d6c6b696c6b6a6f7271707679787775747776747372756e71706f7170737274737675737271746d706f6e706f6e716f6e6d706e71706f676669686669686769686b6a68676a69666568676564676668676a69676669686d6c6f6e6c6b6e6d6f6e71706e6d706f6c6b6a6d6b6a696c6a696c6b6d6c6b6e6665646365686766646766656366656465646362646362656362656466656467646362615f5e61606261646365646366676a69686a69686b6968676a686b6a69605f62615f5e61606261605f61605f5e5b5a5d5c5a5d5c5b5d5c5f5e5c5b5e5d6665646361606362646366656362616465646362605f62615f5e5d60626160635b5a5d5c5a595c5b5d5c5b5a5c5b5a59565558575558575658575a595756595861605f5e5c5b5e5d6362656462616063605f5e5d5b5a5d5c5e5d5c5f61605f626665686765646766686766656766656461606362605f626163626564626164636c6b6a69676669686e6d706f6d6c6b6e6b6a6968666568676968676a6c6b6a6d65646362646362616362616062616063605f5e615f5e5d605e5d605f61605f6267666564626164636564676668676669666564676564636664636265676665685f5e5d5c5e5d5c5b5d5c5b5a5c5b5a595a595857595c5b5a585b5a59575a595859585756585756555756555456555457605f5e5d5b5e5d5c5a59585b5d5c5b5e5a59585759585756585756555756555855545352545756555352555456555457545352514f4e515052515453555453565b5a595c5a59585b5958575a5c5b5a5d5d5c5b5a5c5b5a595b5a59585a59585b5857565553525554565558575958575a5f5e5d5c5a595c5b61606362605f5e615e5d5c5f5d5c5b5e5c5b5a5d5f5e5d60646362615f6261605e5d5c5f61605f5e5b5e5d5c5e5d5c5f5d5c5b5e5c5f5e5d5a59585b5958575a585756595b5a595c65646362606362615f5e5d6066656467959493929093929193929594929190938c8f8e8d8f9291909291949391908f9297969998969598979998979698979695969594939594939294939291939291948c8b8e8d8b8e8d8c8e8d908f8d8c8b8e878a89888a8d8c8b8d8c8f8e8c8b8a8d9291949391909392949396959392959491908f92908f8e918f8e9190929190939b9a9d9c9a999c9b9d9c9b9a9c9b9a99969598979594979698979a999796999899989796949796959796999896959497989796959396959492919093959493969a99989799989796989796959796959495949392949392959392959492959493949392918f9291908e8d8c8f91908f92939291908e91908f8d8c8b8e908f8e91848386858386858486858887858483867f8281808285848385848786848382858a898c8b89888b8a8c8b8a898b8a8988898887868887868587868584868584877f7e81807e81807f81808382807f82817e7d807f7d807f7e807f82817f7e818085848786848386858786898886858887848382858382818482818483858483868e8d908f8d8c8f8e908f8e8d8f8e8d8c89888b8a88878a898b8a8d8c8a898c8b949392918f8e91909695989795949396939291908e8d908f91908f92949392958d8c8b8a8c8b8a898b8a89888a89888b8887868987868588868588878988878a8f8e8d8c8a898c8b8d8c8b8e908f8e918e8d8c8f8d8c8b8e8c8b8a8d8f8e8d90a3a2a5a4a2a1a4a3a5a4a3a2a4a3a2a19e9da09f9da09f9ea09fa2a19f9ea1a0a1a09f9e9c9f9e9d9f9ea1a09e9d9c9fa09f9e9d9b9e9d9c9a99989b9d9c9b9e9695989795949796989796959796959491909392908f929193929594929194939c9b9a99979699989e9da09f9d9c9b9e9b9a9998969598979998979a9c9b9a9da9a8abaaa8a7aaa9abaaa9a8aaa9a8a7a4a3a6a5a3a2a5a4a6a5a8a7a5a4a7a6afaeadacaaa9acabb1b0b3b2b0afaeb1aeadacaba9a8abaaacabaaadafaeadb0a8a7a6a5a7a6a5a4a6a5a4a3a5a4a3a6a3a2a1a4a2a1a0a3a1a0a3a2a4a3a2a5a2a1a0a3a1a09fa2a09fa2a1a3a2a1a4a9a8a7aaa8a7a6a9a7a6a5a8aaa9a8aba2a1a09fa1a09f9ea09f9e9d9f9e9d9c9d9c9b9a9c9f9e9d9b9e9d9c9a9d9c9b9c9b9a99979a99989a9998979998979a9b9a999896999897959493969897969995949392949392919392919092919093908f8e918f8e8d908e8d908f91908f929796959492919493959497969897969996959497959493969493929597969598a09f9e9d9f9e9d9c9e9d9c9b9d9c9b9e9b9a99989695989799989b9a9c9b9a9d9a99989b9998979a98979a999b9a999ca1a09fa2a09f9ea19f9e9da0a2a1a0a3a7a6a5a4a2a5a4a3a1a09fa2a4a3a2a19ea1a09fa1a09fa2a09f9ea19fa2a1a09d9c9b9e9c9b9a9d9b9a999c9e9d9c9fa8a7a6a5a3a6a5a4a2a1a0a3a9a8a7aa949392918f9291908e8d908f8d8c8b8a8b8e8d8c8e91908f8d8c8f8e8c8b8a898a898c8b89888b8a8c8b8a898b8a8988898887868887868587868584868584838b8a89888a8d8c8b89888b8a8887868586898887898c8b8a888b8a89878a898885848786848786858786898886858887848382818386858482858483818483828a89888789888786888786858786858485848382848786858386858482858483848382817f8281808281807f81807f82838281807e81807f7d7c7b7e807f7e818d8c8b8a8c8b8a898b8a89888a89888788878685878a89888689888785888786878685848285848381807f82848382858e8d8c8b898c8b8a888786898b8a898c838281808285848381808382807f7e7d7e81807f81848382808382817f8281807d7c7f7e7c7f7e7d7f7e7d7c7e7d7c7f7c7b7a797b7e7d7c7a7d7c7b797c7b7a7e7d7c7b7d807f7e7c7f7e7d7b7e7d7c7d7c7b7a7c7f7e7d7b7a7d7c7e7d7c7f7c7b7a79777679787a797c7b7d7c7b7e7f8281808281808381807f82808382817d7c7b7a7c7b7a797b7a79787a79787b7877767573727574767578777978777a7f7e7d7c7a797c7b7d7c7f7e807f7e817e7d7c7f7d7c7b7e7c7b7a7d7f7e7d8088878685878a89888685848785848382838685848685848785848386848786858281808381807f82807f7e818382818489888786888b8a89878685888a89888b8281807f81807f7e807f7e7d7f7e7d7c7d7c7b7a7c7f7e7d7b7e7d7c7a7d7c7b7c7b7a79777a79787a7978777978777a7b7a797876797877757473767877767975747372747372717372717072717073706f6e716f6e6d706e6d706f71706f72777675747271747375747776787776797675747775747376747372757776757878777675777675747675747375747376737271747271707371707372747372757271707371706f72706f7271737271747978777a78777679777675787a79787b878685848285848381807f82848382817e81807f81807f82807f7e817f8281807d7c7b7e7c7b7a7d7b7a797c7e7d7c7f8887868583868584828180838988878a9594939294939291939291909291908f908f8e8d8f9291908e91908f8d908f8e8f8e8d8c8e8d8c8b8d8c8b8a8c8b8a8d9695949391949392908f8e9193929194908f8e8d8f9291908e8d8c8f8d8c8b8a8b8e8d8c8e8d8c8f8d8c8b8e8c8f8e8d8a89888b8988878a88878a898b8a898c91908f8e909392918f8e8d90929190938f8e8d8c8a8d8c8b8988878a8c8b8a89868988878988878a88878689878a898885848386848382858382818486858487908f8e8d8b8e8d8c8a89888b91908f929a99989795989796949392959796959491949392949392959392919492959493908f8e918f8e8d908e8d8c8f91908f929b9a999896999897959493969c9b9a9d8685848381848382807f82817f7e7d7c7d807f7e808382817f7e81807e7d7c7b7c7b7e7d7b7a7d7c7e7d7c7b7d7c7b7a7b7a79787a7978777978777678777675797c7b7a7c7f7e7d7b7a7d7c7a797877787b7a797b7e7d7c7a7d7c7b797c7b7a777679787679787779787b7a78777a797675747375787776747776757376757478777a79777679787a79787779787776737275747275747375747776747376757675787775747776787776757776757475747372747372717372717072717073777675747675747375747372747372717271706f71747372707372716f72717071706f6e706f6e6d6f6e6d6c6e6d6c6f706f6e6d6f6e6d6c6e6d6c6b6d6c6b6a65646362646766656366656462656463686b6a696b6e6d6c6a6d6c6b696c6b6a676669686669686769686b6a68676a69666564636568676664676665636665646c6f6e6d6f7271706e71706f6d706f6e737675747a7d7c7b79787b7a78777679727574737574777678777a7977767578717473727473727573727174727574736b6a6d6c6a6d6c6b6d6c6f6e6c6b6e6d6e71706f71707372747376757372717471707372706f72717372757472717473706f6e716f6e6d706e6d706f71706f726a696867696c6b6a68676a69676665646d706f6e706f6e716f6e6d706e71706f6c6b6a6d6b6a696c6a696c6b6d6c6b6e6b6a69686a6d6c6b69686b6a686b6a69646362615f6261606261646361605f625b5e5d5c5e61605f61606362605f5e6166656867656467666867666567666564656463626463626163626160626160635b5a5d5c5a5d5c5b5d5c5f5e5c5b5a5d56595857595c5b5a5c5b5e5d5b5a595c61606362605f62616362656462616463605f5e615f5e5d605e5d605f61605f626a696c6b69686b6a6c6b6a696b6a696865646766646366656766696866656867706f6e6d6b6a6d6c6e6d706f6d6c6b6e6f6e6d6c6a696c6b6968676a6c6b6a6d6968676668676665676665646665646364636261636261646261646361646362636261605e61605f5d5c5b5e605f5e616a696867656867666463626567666568636261605e61605f5d5c5f5e5c5b5a595a5d5c5b5d605f5e5c5b5e5d5b5a595859585b5a58575a595b5a59585a595857585756555756555456555453555453525a595857595c5b5a58575a595756555455585756585b5a59575a59585659585754535655535655545655585755545756535251505255545351545352505352515958575658575655575655545655545354535251535655545255545351545352535251504e51504f51504f4e504f4e515251504f4d504f4e4c4b4a4d4f4e4d5064636261636261606261605f61605f5e5f5e5d5c5e61605f5d5c5f5e5c5f5e5d5e5d5c5b59585b5a585756595b5a595c5d5c5b5a5c5b5a595b5a59585a59585b4d4c4b4a4c4f4e4d4b4a4d4c4a494847484b4a494b4e4d4c4a4d4c4b494c4b4a474649484649484749484b4a48474a494645444345484746444346454342414044474645474a494846494847454847464b4e4d4c5255545351505352504f4e514a4d4c4b4d4c4f4e504f52514f4e4d50494c4b4a4c4b4a4d4b4a494c4a4d4c4b434245444245444345444746444342453e41403f41444342444346454342414449484b4a48474a494b4a4d4c4a494c4b4847464947464548464548474948474a4241403f41444342403f42413f3e3d3c3d403f3e404342413f4241403e41403f3c3b3e3d3b3e3d3c3e3d403f3d3c3f3e3b3a39383a3d3c3b393c3b3a383b3a3954575655575a595856595857555857565b5e5d5c5e61605f5d605f5e5c5f5e5d5a595c5b595c5b5a5c5b5e5d5b5a5d5c59585756585b5a59575a595856595857676a69686a6d6c6b696c6b6a686b6a696e71706f7578777674737675737271746d706f6e706f727173727574727170736c6f6e6d6f6e6d706e6d6c6f6d706f6e666568676568676668676a6967666568616463626463666567666968666564676c6b6e6d6b6a6d6c6e6d706f6d6c6f6e6b6a696c6a69686b69686b6a6c6b6a6d65646362646766656362616462656463606362616362616462616063616463625f5e5d605e5d5c5f5d5c5f5e605f5e61666968676568676664636265676a69685352555452555453555457565453565556595857595c5b5a5c5b5e5d5b5a595859585b5a58575a595b5a59585a595857585756555756555456555453555453564e4d504f4d504f4e504f52514f4e515051545352545756555756595856555457545356555352555456555857555457565352515452515053515053525453525565646766646366656766656466656463605f62615f5e616062616463616063626b6a6968666568676d6c6f6e6c6b6a6d6a69686765646766686766696b6a696c64636261636261606261605f61605f625f5e5d5c5e5d5c5f5d5c5f5e605f5e615e5d5c5b59585b5a5c5b5a5d5f5e5d60656463666463626563626164666564675251504f51545352504f52514f4e4d4c55585756585b5a59575a59585659585754535655535655545655545355545356535251505255545351504f52504f4e4d4d4c4b4a4c4f4e4d4b4e4d4c4a4d4c4b505352515356555452515453555453564f5251504e4d504f51505352545352554e51504f51504f52504f4e514f5251504c4b4a494b4a49484a4948474948474a474645484645444745444746484746494e4d4c4b49484b4a4c4b4e4d4f4e4d504d4c4b4e4c4b4a4d4b4a494c4e4d4c4f575655545659585755545756545352515a5d5c5b5d5c5b5e5c5b5a5d5b5e5d5c5958575a58575659575655585a59585b58575655575a5958565558575958575a4c4b4a49474a49484a494c4b49484746434645444649484749484b4a48474645464548474544474648474645474645444544434244434241434241404241403f373a39383a3d3c3b3d3c3f3e3c3b3a3d3e41403f41444342444346454342414441404342403f42414342454442414443403f3e3d3f3e3d403e3d403f3d403f3e424144434140434244434241434241403d3c3f3e3c3f3e3d3f3e41403e3d403f403f3e3d3b3e3d3c3e3d403f3d3c3b3e3f3e3d3c3a3d3c3b3938373a3c3b3a3d41403f3e403f3e3d3f3e3d3c3e3d3c3b3c3b3a393b3e3d3c3a3d3c3b393c3b3a3b3a39383639383739383736383736393a3938373538373634333235373635382b2e2d2c2a2d2c2b2d2c2f2e2c2b2a2d26292827292c2b2a2c2b2e2d2b2a292c31303332302f32313332353432313433302f2e312f2e2d302e2d302f31302f32323534333538373638373a3937363534393c3b3a404342413f3e41403e3d3c3f3c3b3e3d3b3a3d3c3e3d403f3d3c3f3e3b3a39383a39383b39383b3a3c3b3a3d35343736343336353736353436353433302f32312f2e313032313433313033323b3a3938363538373d3c3f3e3c3b3a3d3a39383735343736383736393b3a393c34333231333231303231302f31302f322f2e2d302e2d2c2f2d2c2f2e302f2e313635343331303332343336353736353835343336343332353332313436353437525154535150535254535251535251504d4c4f4e4c4f4e4d4f4e51504e4d504f54535655535255545655545355545352535251505251504f51504f4e504f4e5149484b4a484b4a494b4a4d4c4a494c4b48474a49474649484a494c4b49484b4a4f4e51504e4d504f51505352504f52514e4d4c4f4d4c4b4e4c4b4e4d4f4e4d5058575a59575659585a59585759585756535255545251545355545756545356555e5d5c5b59585b5a605f62615f5e5d605d5c5b5a58575a595b5a595c5e5d5c5f575655545655545355545352545352555251505351504f52504f5251535251545958575654535655575655585a59585b5857565957565558565554575958575a51504f4e504f4e4d4f4e4d4c4e4d4c4b4c4b4a494b4e4d4c4a4d4c4b494c4b4a4b4a49484a49484749484746484746495251504f4d504f4e4c4b4a4d4f4e4d4c48474645474a494846494847454847464746454446454447454447464847464946454443414043424443464547464548494c4b4a4c4b4a4d4b4a494c4a4d4c4b474645444645444345444342444342454241404341403f42403f42414342414441403f42403f3e413f3e4140424140434847464947464548464544474948474a5655545351545352504f4e51535251504d504f4e504f4e514f4e4d504e51504f4c4b4a4d4b4a494c4a49484b4d4c4b4e575655545255545351504f52585756594b4a49484649484745444746444342414245444345484746444346454342414041404342403f4241434241404241403f403f3e3d3f3e3d3c3e3d3c3b3d3c3b3a36393837393c3b3a38373a39373635343d403f3e404342413f4241403e41403f3c3b3e3d3b3e3d3c3e3d403f3d3c3f3e3b3a39383a3d3c3b39383b3a383b3a3935343736343336353736353436353433302f32312f32313032313433313033323b3a3938363538373d3c3b3a3c3b3a393a39383735343736383736353736353834333231333231303231302f31302f2e2f2e2d2c2e31302f2d302f2e2c2f2e2d2e2d2c2b2d2c2b2a2c2b2a292b2a292c35343332303332312f2e2d30363534332a2d2c2b292c2b2a28272a292726252425282726282b2a29272a292826292827242326252326252426252827252427262322212022252423212423222023222131343332343736353336353432353433383b3a393f4241403e3d403f3d3c3b3e373a39383a393c3b3d3c3f3e3c3b3a3d363938373938373a38373639373a3938302f32312f3231303231343331302f322b2e2d2c2e2d302f31303332302f2e31363538373534373638373a3937363938353433363433323533323534363534372f2e2d2c2e31302f2d2c2b2e2c2f2e2d2a2d2c2b2d2c2b2e2c2b2a2d2b2e2d2c2928272a28272629272629282a29282b303332312f3231302e2d2c2f3134333229282b2a28272a29272629282625242320232221232625242625282725242322232225242221242325242322242322212221201f21201f1e201f1e1d1f1e1d2018171a19171a19181a191c1b19181b1a1b1e1d1c2225242321202322201f1e211e1d201f1d1c1f1e201f22211f1e21201d1c1b1e1c1b1a1d1b1a1d1c1e1d1c1f2f2e31302e2d302f31302f2e302f2e2d2a292c2b29282b2a2c2b2e2d2b2a2d2c35343332302f32313736393836353437343332312f2e313032313033353433362e2d2c2b2d2c2b2a2c2b2a292b2a292c2928272628272629272629282a29282b2827262523222524262524272928272a2f2e2d302e2d2c2f2d2c2b2e302f2e31282726252726252426252423252423221f2221202225242321242322202322211e1d201f1d1c1f1e201f22211f1e1d201d1c1b1a1c1b1a191b1a19181e1d1c1b171615141619181715141716141312111a1d1c1b21242322201f22211f1e1d20191c1b1a181b1a191f1e21201e1d1c1f181b1a19171a191816151817191c1b1a161514131114131214131211131211100d0c0f0e101312110f0e11100e0d100f18171a19171619181a191c1b19181b1a1716151816151417151413161817161915141312101312110f0e11100e0d0c0f0c0b0a090f1211100e0d100f0d0c0b0e0b0a0908060908070d0c0f0e0c0b0a0d0a090807050807060403060503020100 >>> (8 * x)) % 256
private theorem t7_6_0 : hInterval (numsOK 7 d7) 0 6 = true := by decide +kernel
private theorem t7_6_64 : hInterval (numsOK 7 d7) 64 6 = true := by decide +kernel
private theorem t7_6_128 : hInterval (numsOK 7 d7) 128 6 = true := by decide +kernel
private theorem t7_6_192 : hInterval (numsOK 7 d7) 192 6 = true := by decide +kernel
private theorem t7_6_256 : hInterval (numsOK 7 d7) 256 6 = true := by decide +kernel
private theorem t7_6_320 : hInterval (numsOK 7 d7) 320 6 = true := by decide +kernel
private theorem t7_6_384 : hInterval (numsOK 7 d7) 384 6 = true := by decide +kernel
private theorem t7_6_448 : hInterval (numsOK 7 d7) 448 6 = true := by decide +kernel
private theorem t7_6_512 : hInterval (numsOK 7 d7) 512 6 = true := by decide +kernel
private theorem t7_6_576 : hInterval (numsOK 7 d7) 576 6 = true := by decide +kernel
private theorem t7_6_640 : hInterval (numsOK 7 d7) 640 6 = true := by decide +kernel
private theorem t7_6_704 : hInterval (numsOK 7 d7) 704 6 = true := by decide +kernel
private theorem t7_6_768 : hInterval (numsOK 7 d7) 768 6 = true := by decide +kernel
private theorem t7_6_832 : hInterval (numsOK 7 d7) 832 6 = true := by decide +kernel
private theorem t7_6_896 : hInterval (numsOK 7 d7) 896 6 = true := by decide +kernel
private theorem t7_6_960 : hInterval (numsOK 7 d7) 960 6 = true := by decide +kernel
private theorem t7_6_1024 : hInterval (numsOK 7 d7) 1024 6 = true := by decide +kernel
private theorem t7_6_1088 : hInterval (numsOK 7 d7) 1088 6 = true := by decide +kernel
private theorem t7_6_1152 : hInterval (numsOK 7 d7) 1152 6 = true := by decide +kernel
private theorem t7_6_1216 : hInterval (numsOK 7 d7) 1216 6 = true := by decide +kernel
private theorem t7_6_1280 : hInterval (numsOK 7 d7) 1280 6 = true := by decide +kernel
private theorem t7_6_1344 : hInterval (numsOK 7 d7) 1344 6 = true := by decide +kernel
private theorem t7_6_1408 : hInterval (numsOK 7 d7) 1408 6 = true := by decide +kernel
private theorem t7_6_1472 : hInterval (numsOK 7 d7) 1472 6 = true := by decide +kernel
private theorem t7_6_1536 : hInterval (numsOK 7 d7) 1536 6 = true := by decide +kernel
private theorem t7_6_1600 : hInterval (numsOK 7 d7) 1600 6 = true := by decide +kernel
private theorem t7_6_1664 : hInterval (numsOK 7 d7) 1664 6 = true := by decide +kernel
private theorem t7_6_1728 : hInterval (numsOK 7 d7) 1728 6 = true := by decide +kernel
private theorem t7_6_1792 : hInterval (numsOK 7 d7) 1792 6 = true := by decide +kernel
private theorem t7_6_1856 : hInterval (numsOK 7 d7) 1856 6 = true := by decide +kernel
private theorem t7_6_1920 : hInterval (numsOK 7 d7) 1920 6 = true := by decide +kernel
private theorem t7_6_1984 : hInterval (numsOK 7 d7) 1984 6 = true := by decide +kernel
private theorem t7_6_2048 : hInterval (numsOK 7 d7) 2048 6 = true := by decide +kernel
private theorem t7_6_2112 : hInterval (numsOK 7 d7) 2112 6 = true := by decide +kernel
private theorem t7_6_2176 : hInterval (numsOK 7 d7) 2176 6 = true := by decide +kernel
private theorem t7_6_2240 : hInterval (numsOK 7 d7) 2240 6 = true := by decide +kernel
private theorem t7_6_2304 : hInterval (numsOK 7 d7) 2304 6 = true := by decide +kernel
private theorem t7_6_2368 : hInterval (numsOK 7 d7) 2368 6 = true := by decide +kernel
private theorem t7_6_2432 : hInterval (numsOK 7 d7) 2432 6 = true := by decide +kernel
private theorem t7_6_2496 : hInterval (numsOK 7 d7) 2496 6 = true := by decide +kernel
private theorem t7_6_2560 : hInterval (numsOK 7 d7) 2560 6 = true := by decide +kernel
private theorem t7_6_2624 : hInterval (numsOK 7 d7) 2624 6 = true := by decide +kernel
private theorem t7_6_2688 : hInterval (numsOK 7 d7) 2688 6 = true := by decide +kernel
private theorem t7_6_2752 : hInterval (numsOK 7 d7) 2752 6 = true := by decide +kernel
private theorem t7_6_2816 : hInterval (numsOK 7 d7) 2816 6 = true := by decide +kernel
private theorem t7_6_2880 : hInterval (numsOK 7 d7) 2880 6 = true := by decide +kernel
private theorem t7_6_2944 : hInterval (numsOK 7 d7) 2944 6 = true := by decide +kernel
private theorem t7_6_3008 : hInterval (numsOK 7 d7) 3008 6 = true := by decide +kernel
private theorem t7_6_3072 : hInterval (numsOK 7 d7) 3072 6 = true := by decide +kernel
private theorem t7_6_3136 : hInterval (numsOK 7 d7) 3136 6 = true := by decide +kernel
private theorem t7_6_3200 : hInterval (numsOK 7 d7) 3200 6 = true := by decide +kernel
private theorem t7_6_3264 : hInterval (numsOK 7 d7) 3264 6 = true := by decide +kernel
private theorem t7_6_3328 : hInterval (numsOK 7 d7) 3328 6 = true := by decide +kernel
private theorem t7_6_3392 : hInterval (numsOK 7 d7) 3392 6 = true := by decide +kernel
private theorem t7_6_3456 : hInterval (numsOK 7 d7) 3456 6 = true := by decide +kernel
private theorem t7_6_3520 : hInterval (numsOK 7 d7) 3520 6 = true := by decide +kernel
private theorem t7_6_3584 : hInterval (numsOK 7 d7) 3584 6 = true := by decide +kernel
private theorem t7_6_3648 : hInterval (numsOK 7 d7) 3648 6 = true := by decide +kernel
private theorem t7_6_3712 : hInterval (numsOK 7 d7) 3712 6 = true := by decide +kernel
private theorem t7_6_3776 : hInterval (numsOK 7 d7) 3776 6 = true := by decide +kernel
private theorem t7_6_3840 : hInterval (numsOK 7 d7) 3840 6 = true := by decide +kernel
private theorem t7_6_3904 : hInterval (numsOK 7 d7) 3904 6 = true := by decide +kernel
private theorem t7_6_3968 : hInterval (numsOK 7 d7) 3968 6 = true := by decide +kernel
private theorem t7_6_4032 : hInterval (numsOK 7 d7) 4032 6 = true := by decide +kernel
private theorem t7_6_4096 : hInterval (numsOK 7 d7) 4096 6 = true := by decide +kernel
private theorem t7_6_4160 : hInterval (numsOK 7 d7) 4160 6 = true := by decide +kernel
private theorem t7_6_4224 : hInterval (numsOK 7 d7) 4224 6 = true := by decide +kernel
private theorem t7_6_4288 : hInterval (numsOK 7 d7) 4288 6 = true := by decide +kernel
private theorem t7_6_4352 : hInterval (numsOK 7 d7) 4352 6 = true := by decide +kernel
private theorem t7_6_4416 : hInterval (numsOK 7 d7) 4416 6 = true := by decide +kernel
private theorem t7_6_4480 : hInterval (numsOK 7 d7) 4480 6 = true := by decide +kernel
private theorem t7_6_4544 : hInterval (numsOK 7 d7) 4544 6 = true := by decide +kernel
private theorem t7_6_4608 : hInterval (numsOK 7 d7) 4608 6 = true := by decide +kernel
private theorem t7_6_4672 : hInterval (numsOK 7 d7) 4672 6 = true := by decide +kernel
private theorem t7_6_4736 : hInterval (numsOK 7 d7) 4736 6 = true := by decide +kernel
private theorem t7_6_4800 : hInterval (numsOK 7 d7) 4800 6 = true := by decide +kernel
private theorem t7_6_4864 : hInterval (numsOK 7 d7) 4864 6 = true := by decide +kernel
private theorem t7_6_4928 : hInterval (numsOK 7 d7) 4928 6 = true := by decide +kernel
private theorem t7_6_4992 : hInterval (numsOK 7 d7) 4992 6 = true := by decide +kernel
private theorem t7_6_5056 : hInterval (numsOK 7 d7) 5056 6 = true := by decide +kernel
private theorem t7_6_5120 : hInterval (numsOK 7 d7) 5120 6 = true := by decide +kernel
private theorem t7_6_5184 : hInterval (numsOK 7 d7) 5184 6 = true := by decide +kernel
private theorem t7_6_5248 : hInterval (numsOK 7 d7) 5248 6 = true := by decide +kernel
private theorem t7_6_5312 : hInterval (numsOK 7 d7) 5312 6 = true := by decide +kernel
private theorem t7_6_5376 : hInterval (numsOK 7 d7) 5376 6 = true := by decide +kernel
private theorem t7_6_5440 : hInterval (numsOK 7 d7) 5440 6 = true := by decide +kernel
private theorem t7_6_5504 : hInterval (numsOK 7 d7) 5504 6 = true := by decide +kernel
private theorem t7_6_5568 : hInterval (numsOK 7 d7) 5568 6 = true := by decide +kernel
private theorem t7_6_5632 : hInterval (numsOK 7 d7) 5632 6 = true := by decide +kernel
private theorem t7_6_5696 : hInterval (numsOK 7 d7) 5696 6 = true := by decide +kernel
private theorem t7_6_5760 : hInterval (numsOK 7 d7) 5760 6 = true := by decide +kernel
private theorem t7_6_5824 : hInterval (numsOK 7 d7) 5824 6 = true := by decide +kernel
private theorem t7_6_5888 : hInterval (numsOK 7 d7) 5888 6 = true := by decide +kernel
private theorem t7_6_5952 : hInterval (numsOK 7 d7) 5952 6 = true := by decide +kernel
private theorem t7_6_6016 : hInterval (numsOK 7 d7) 6016 6 = true := by decide +kernel
private theorem t7_6_6080 : hInterval (numsOK 7 d7) 6080 6 = true := by decide +kernel
private theorem t7_6_6144 : hInterval (numsOK 7 d7) 6144 6 = true := by decide +kernel
private theorem t7_6_6208 : hInterval (numsOK 7 d7) 6208 6 = true := by decide +kernel
private theorem t7_6_6272 : hInterval (numsOK 7 d7) 6272 6 = true := by decide +kernel
private theorem t7_6_6336 : hInterval (numsOK 7 d7) 6336 6 = true := by decide +kernel
private theorem t7_6_6400 : hInterval (numsOK 7 d7) 6400 6 = true := by decide +kernel
private theorem t7_6_6464 : hInterval (numsOK 7 d7) 6464 6 = true := by decide +kernel
private theorem t7_6_6528 : hInterval (numsOK 7 d7) 6528 6 = true := by decide +kernel
private theorem t7_6_6592 : hInterval (numsOK 7 d7) 6592 6 = true := by decide +kernel
private theorem t7_6_6656 : hInterval (numsOK 7 d7) 6656 6 = true := by decide +kernel
private theorem t7_6_6720 : hInterval (numsOK 7 d7) 6720 6 = true := by decide +kernel
private theorem t7_6_6784 : hInterval (numsOK 7 d7) 6784 6 = true := by decide +kernel
private theorem t7_6_6848 : hInterval (numsOK 7 d7) 6848 6 = true := by decide +kernel
private theorem t7_6_6912 : hInterval (numsOK 7 d7) 6912 6 = true := by decide +kernel
private theorem t7_6_6976 : hInterval (numsOK 7 d7) 6976 6 = true := by decide +kernel
private theorem t7_6_7040 : hInterval (numsOK 7 d7) 7040 6 = true := by decide +kernel
private theorem t7_6_7104 : hInterval (numsOK 7 d7) 7104 6 = true := by decide +kernel
private theorem t7_6_7168 : hInterval (numsOK 7 d7) 7168 6 = true := by decide +kernel
private theorem t7_6_7232 : hInterval (numsOK 7 d7) 7232 6 = true := by decide +kernel
private theorem t7_6_7296 : hInterval (numsOK 7 d7) 7296 6 = true := by decide +kernel
private theorem t7_6_7360 : hInterval (numsOK 7 d7) 7360 6 = true := by decide +kernel
private theorem t7_6_7424 : hInterval (numsOK 7 d7) 7424 6 = true := by decide +kernel
private theorem t7_6_7488 : hInterval (numsOK 7 d7) 7488 6 = true := by decide +kernel
private theorem t7_6_7552 : hInterval (numsOK 7 d7) 7552 6 = true := by decide +kernel
private theorem t7_6_7616 : hInterval (numsOK 7 d7) 7616 6 = true := by decide +kernel
private theorem t7_6_7680 : hInterval (numsOK 7 d7) 7680 6 = true := by decide +kernel
private theorem t7_6_7744 : hInterval (numsOK 7 d7) 7744 6 = true := by decide +kernel
private theorem t7_6_7808 : hInterval (numsOK 7 d7) 7808 6 = true := by decide +kernel
private theorem t7_6_7872 : hInterval (numsOK 7 d7) 7872 6 = true := by decide +kernel
private theorem t7_6_7936 : hInterval (numsOK 7 d7) 7936 6 = true := by decide +kernel
private theorem t7_6_8000 : hInterval (numsOK 7 d7) 8000 6 = true := by decide +kernel
private theorem t7_6_8064 : hInterval (numsOK 7 d7) 8064 6 = true := by decide +kernel
private theorem t7_6_8128 : hInterval (numsOK 7 d7) 8128 6 = true := by decide +kernel
private theorem t7_6_8192 : hInterval (numsOK 7 d7) 8192 6 = true := by decide +kernel
private theorem t7_6_8256 : hInterval (numsOK 7 d7) 8256 6 = true := by decide +kernel
private theorem t7_6_8320 : hInterval (numsOK 7 d7) 8320 6 = true := by decide +kernel
private theorem t7_6_8384 : hInterval (numsOK 7 d7) 8384 6 = true := by decide +kernel
private theorem t7_6_8448 : hInterval (numsOK 7 d7) 8448 6 = true := by decide +kernel
private theorem t7_6_8512 : hInterval (numsOK 7 d7) 8512 6 = true := by decide +kernel
private theorem t7_6_8576 : hInterval (numsOK 7 d7) 8576 6 = true := by decide +kernel
private theorem t7_6_8640 : hInterval (numsOK 7 d7) 8640 6 = true := by decide +kernel
private theorem t7_6_8704 : hInterval (numsOK 7 d7) 8704 6 = true := by decide +kernel
private theorem t7_6_8768 : hInterval (numsOK 7 d7) 8768 6 = true := by decide +kernel
private theorem t7_6_8832 : hInterval (numsOK 7 d7) 8832 6 = true := by decide +kernel
private theorem t7_6_8896 : hInterval (numsOK 7 d7) 8896 6 = true := by decide +kernel
private theorem t7_6_8960 : hInterval (numsOK 7 d7) 8960 6 = true := by decide +kernel
private theorem t7_6_9024 : hInterval (numsOK 7 d7) 9024 6 = true := by decide +kernel
private theorem t7_6_9088 : hInterval (numsOK 7 d7) 9088 6 = true := by decide +kernel
private theorem t7_6_9152 : hInterval (numsOK 7 d7) 9152 6 = true := by decide +kernel
private theorem t7_6_9216 : hInterval (numsOK 7 d7) 9216 6 = true := by decide +kernel
private theorem t7_6_9280 : hInterval (numsOK 7 d7) 9280 6 = true := by decide +kernel
private theorem t7_6_9344 : hInterval (numsOK 7 d7) 9344 6 = true := by decide +kernel
private theorem t7_6_9408 : hInterval (numsOK 7 d7) 9408 6 = true := by decide +kernel
private theorem t7_6_9472 : hInterval (numsOK 7 d7) 9472 6 = true := by decide +kernel
private theorem t7_6_9536 : hInterval (numsOK 7 d7) 9536 6 = true := by decide +kernel
private theorem t7_6_9600 : hInterval (numsOK 7 d7) 9600 6 = true := by decide +kernel
private theorem t7_6_9664 : hInterval (numsOK 7 d7) 9664 6 = true := by decide +kernel
private theorem t7_6_9728 : hInterval (numsOK 7 d7) 9728 6 = true := by decide +kernel
private theorem t7_6_9792 : hInterval (numsOK 7 d7) 9792 6 = true := by decide +kernel
private theorem t7_6_9856 : hInterval (numsOK 7 d7) 9856 6 = true := by decide +kernel
private theorem t7_6_9920 : hInterval (numsOK 7 d7) 9920 6 = true := by decide +kernel
private theorem t7_6_9984 : hInterval (numsOK 7 d7) 9984 6 = true := by decide +kernel
private theorem t7_6_10048 : hInterval (numsOK 7 d7) 10048 6 = true := by decide +kernel
private theorem t7_6_10112 : hInterval (numsOK 7 d7) 10112 6 = true := by decide +kernel
private theorem t7_6_10176 : hInterval (numsOK 7 d7) 10176 6 = true := by decide +kernel
private theorem t7_6_10240 : hInterval (numsOK 7 d7) 10240 6 = true := by decide +kernel
private theorem t7_6_10304 : hInterval (numsOK 7 d7) 10304 6 = true := by decide +kernel
private theorem t7_6_10368 : hInterval (numsOK 7 d7) 10368 6 = true := by decide +kernel
private theorem t7_6_10432 : hInterval (numsOK 7 d7) 10432 6 = true := by decide +kernel
private theorem t7_6_10496 : hInterval (numsOK 7 d7) 10496 6 = true := by decide +kernel
private theorem t7_6_10560 : hInterval (numsOK 7 d7) 10560 6 = true := by decide +kernel
private theorem t7_6_10624 : hInterval (numsOK 7 d7) 10624 6 = true := by decide +kernel
private theorem t7_6_10688 : hInterval (numsOK 7 d7) 10688 6 = true := by decide +kernel
private theorem t7_6_10752 : hInterval (numsOK 7 d7) 10752 6 = true := by decide +kernel
private theorem t7_6_10816 : hInterval (numsOK 7 d7) 10816 6 = true := by decide +kernel
private theorem t7_6_10880 : hInterval (numsOK 7 d7) 10880 6 = true := by decide +kernel
private theorem t7_6_10944 : hInterval (numsOK 7 d7) 10944 6 = true := by decide +kernel
private theorem t7_6_11008 : hInterval (numsOK 7 d7) 11008 6 = true := by decide +kernel
private theorem t7_6_11072 : hInterval (numsOK 7 d7) 11072 6 = true := by decide +kernel
private theorem t7_6_11136 : hInterval (numsOK 7 d7) 11136 6 = true := by decide +kernel
private theorem t7_6_11200 : hInterval (numsOK 7 d7) 11200 6 = true := by decide +kernel
private theorem t7_6_11264 : hInterval (numsOK 7 d7) 11264 6 = true := by decide +kernel
private theorem t7_6_11328 : hInterval (numsOK 7 d7) 11328 6 = true := by decide +kernel
private theorem t7_6_11392 : hInterval (numsOK 7 d7) 11392 6 = true := by decide +kernel
private theorem t7_6_11456 : hInterval (numsOK 7 d7) 11456 6 = true := by decide +kernel
private theorem t7_6_11520 : hInterval (numsOK 7 d7) 11520 6 = true := by decide +kernel
private theorem t7_6_11584 : hInterval (numsOK 7 d7) 11584 6 = true := by decide +kernel
private theorem t7_6_11648 : hInterval (numsOK 7 d7) 11648 6 = true := by decide +kernel
private theorem t7_6_11712 : hInterval (numsOK 7 d7) 11712 6 = true := by decide +kernel
private theorem t7_6_11776 : hInterval (numsOK 7 d7) 11776 6 = true := by decide +kernel
private theorem t7_6_11840 : hInterval (numsOK 7 d7) 11840 6 = true := by decide +kernel
private theorem t7_6_11904 : hInterval (numsOK 7 d7) 11904 6 = true := by decide +kernel
private theorem t7_6_11968 : hInterval (numsOK 7 d7) 11968 6 = true := by decide +kernel
private theorem t7_6_12032 : hInterval (numsOK 7 d7) 12032 6 = true := by decide +kernel
private theorem t7_6_12096 : hInterval (numsOK 7 d7) 12096 6 = true := by decide +kernel
private theorem t7_6_12160 : hInterval (numsOK 7 d7) 12160 6 = true := by decide +kernel
private theorem t7_6_12224 : hInterval (numsOK 7 d7) 12224 6 = true := by decide +kernel
private theorem t7_6_12288 : hInterval (numsOK 7 d7) 12288 6 = true := by decide +kernel
private theorem t7_6_12352 : hInterval (numsOK 7 d7) 12352 6 = true := by decide +kernel
private theorem t7_6_12416 : hInterval (numsOK 7 d7) 12416 6 = true := by decide +kernel
private theorem t7_6_12480 : hInterval (numsOK 7 d7) 12480 6 = true := by decide +kernel
private theorem t7_6_12544 : hInterval (numsOK 7 d7) 12544 6 = true := by decide +kernel
private theorem t7_6_12608 : hInterval (numsOK 7 d7) 12608 6 = true := by decide +kernel
private theorem t7_6_12672 : hInterval (numsOK 7 d7) 12672 6 = true := by decide +kernel
private theorem t7_6_12736 : hInterval (numsOK 7 d7) 12736 6 = true := by decide +kernel
private theorem t7_6_12800 : hInterval (numsOK 7 d7) 12800 6 = true := by decide +kernel
private theorem t7_6_12864 : hInterval (numsOK 7 d7) 12864 6 = true := by decide +kernel
private theorem t7_6_12928 : hInterval (numsOK 7 d7) 12928 6 = true := by decide +kernel
private theorem t7_6_12992 : hInterval (numsOK 7 d7) 12992 6 = true := by decide +kernel
private theorem t7_6_13056 : hInterval (numsOK 7 d7) 13056 6 = true := by decide +kernel
private theorem t7_6_13120 : hInterval (numsOK 7 d7) 13120 6 = true := by decide +kernel
private theorem t7_6_13184 : hInterval (numsOK 7 d7) 13184 6 = true := by decide +kernel
private theorem t7_6_13248 : hInterval (numsOK 7 d7) 13248 6 = true := by decide +kernel
private theorem t7_6_13312 : hInterval (numsOK 7 d7) 13312 6 = true := by decide +kernel
private theorem t7_6_13376 : hInterval (numsOK 7 d7) 13376 6 = true := by decide +kernel
private theorem t7_6_13440 : hInterval (numsOK 7 d7) 13440 6 = true := by decide +kernel
private theorem t7_6_13504 : hInterval (numsOK 7 d7) 13504 6 = true := by decide +kernel
private theorem t7_6_13568 : hInterval (numsOK 7 d7) 13568 6 = true := by decide +kernel
private theorem t7_6_13632 : hInterval (numsOK 7 d7) 13632 6 = true := by decide +kernel
private theorem t7_6_13696 : hInterval (numsOK 7 d7) 13696 6 = true := by decide +kernel
private theorem t7_6_13760 : hInterval (numsOK 7 d7) 13760 6 = true := by decide +kernel
private theorem t7_6_13824 : hInterval (numsOK 7 d7) 13824 6 = true := by decide +kernel
private theorem t7_6_13888 : hInterval (numsOK 7 d7) 13888 6 = true := by decide +kernel
private theorem t7_6_13952 : hInterval (numsOK 7 d7) 13952 6 = true := by decide +kernel
private theorem t7_6_14016 : hInterval (numsOK 7 d7) 14016 6 = true := by decide +kernel
private theorem t7_6_14080 : hInterval (numsOK 7 d7) 14080 6 = true := by decide +kernel
private theorem t7_6_14144 : hInterval (numsOK 7 d7) 14144 6 = true := by decide +kernel
private theorem t7_6_14208 : hInterval (numsOK 7 d7) 14208 6 = true := by decide +kernel
private theorem t7_6_14272 : hInterval (numsOK 7 d7) 14272 6 = true := by decide +kernel
private theorem t7_6_14336 : hInterval (numsOK 7 d7) 14336 6 = true := by decide +kernel
private theorem t7_6_14400 : hInterval (numsOK 7 d7) 14400 6 = true := by decide +kernel
private theorem t7_6_14464 : hInterval (numsOK 7 d7) 14464 6 = true := by decide +kernel
private theorem t7_6_14528 : hInterval (numsOK 7 d7) 14528 6 = true := by decide +kernel
private theorem t7_6_14592 : hInterval (numsOK 7 d7) 14592 6 = true := by decide +kernel
private theorem t7_6_14656 : hInterval (numsOK 7 d7) 14656 6 = true := by decide +kernel
private theorem t7_6_14720 : hInterval (numsOK 7 d7) 14720 6 = true := by decide +kernel
private theorem t7_6_14784 : hInterval (numsOK 7 d7) 14784 6 = true := by decide +kernel
private theorem t7_6_14848 : hInterval (numsOK 7 d7) 14848 6 = true := by decide +kernel
private theorem t7_6_14912 : hInterval (numsOK 7 d7) 14912 6 = true := by decide +kernel
private theorem t7_6_14976 : hInterval (numsOK 7 d7) 14976 6 = true := by decide +kernel
private theorem t7_6_15040 : hInterval (numsOK 7 d7) 15040 6 = true := by decide +kernel
private theorem t7_6_15104 : hInterval (numsOK 7 d7) 15104 6 = true := by decide +kernel
private theorem t7_6_15168 : hInterval (numsOK 7 d7) 15168 6 = true := by decide +kernel
private theorem t7_6_15232 : hInterval (numsOK 7 d7) 15232 6 = true := by decide +kernel
private theorem t7_6_15296 : hInterval (numsOK 7 d7) 15296 6 = true := by decide +kernel
private theorem t7_6_15360 : hInterval (numsOK 7 d7) 15360 6 = true := by decide +kernel
private theorem t7_6_15424 : hInterval (numsOK 7 d7) 15424 6 = true := by decide +kernel
private theorem t7_6_15488 : hInterval (numsOK 7 d7) 15488 6 = true := by decide +kernel
private theorem t7_6_15552 : hInterval (numsOK 7 d7) 15552 6 = true := by decide +kernel
private theorem t7_6_15616 : hInterval (numsOK 7 d7) 15616 6 = true := by decide +kernel
private theorem t7_6_15680 : hInterval (numsOK 7 d7) 15680 6 = true := by decide +kernel
private theorem t7_6_15744 : hInterval (numsOK 7 d7) 15744 6 = true := by decide +kernel
private theorem t7_6_15808 : hInterval (numsOK 7 d7) 15808 6 = true := by decide +kernel
private theorem t7_6_15872 : hInterval (numsOK 7 d7) 15872 6 = true := by decide +kernel
private theorem t7_6_15936 : hInterval (numsOK 7 d7) 15936 6 = true := by decide +kernel
private theorem t7_6_16000 : hInterval (numsOK 7 d7) 16000 6 = true := by decide +kernel
private theorem t7_6_16064 : hInterval (numsOK 7 d7) 16064 6 = true := by decide +kernel
private theorem t7_6_16128 : hInterval (numsOK 7 d7) 16128 6 = true := by decide +kernel
private theorem t7_6_16192 : hInterval (numsOK 7 d7) 16192 6 = true := by decide +kernel
private theorem t7_6_16256 : hInterval (numsOK 7 d7) 16256 6 = true := by decide +kernel
private theorem t7_6_16320 : hInterval (numsOK 7 d7) 16320 6 = true := by decide +kernel
private theorem t7_7_0 : hInterval (numsOK 7 d7) 0 7 = true := hJoin t7_6_0 t7_6_64
private theorem t7_7_128 : hInterval (numsOK 7 d7) 128 7 = true := hJoin t7_6_128 t7_6_192
private theorem t7_7_256 : hInterval (numsOK 7 d7) 256 7 = true := hJoin t7_6_256 t7_6_320
private theorem t7_7_384 : hInterval (numsOK 7 d7) 384 7 = true := hJoin t7_6_384 t7_6_448
private theorem t7_7_512 : hInterval (numsOK 7 d7) 512 7 = true := hJoin t7_6_512 t7_6_576
private theorem t7_7_640 : hInterval (numsOK 7 d7) 640 7 = true := hJoin t7_6_640 t7_6_704
private theorem t7_7_768 : hInterval (numsOK 7 d7) 768 7 = true := hJoin t7_6_768 t7_6_832
private theorem t7_7_896 : hInterval (numsOK 7 d7) 896 7 = true := hJoin t7_6_896 t7_6_960
private theorem t7_7_1024 : hInterval (numsOK 7 d7) 1024 7 = true := hJoin t7_6_1024 t7_6_1088
private theorem t7_7_1152 : hInterval (numsOK 7 d7) 1152 7 = true := hJoin t7_6_1152 t7_6_1216
private theorem t7_7_1280 : hInterval (numsOK 7 d7) 1280 7 = true := hJoin t7_6_1280 t7_6_1344
private theorem t7_7_1408 : hInterval (numsOK 7 d7) 1408 7 = true := hJoin t7_6_1408 t7_6_1472
private theorem t7_7_1536 : hInterval (numsOK 7 d7) 1536 7 = true := hJoin t7_6_1536 t7_6_1600
private theorem t7_7_1664 : hInterval (numsOK 7 d7) 1664 7 = true := hJoin t7_6_1664 t7_6_1728
private theorem t7_7_1792 : hInterval (numsOK 7 d7) 1792 7 = true := hJoin t7_6_1792 t7_6_1856
private theorem t7_7_1920 : hInterval (numsOK 7 d7) 1920 7 = true := hJoin t7_6_1920 t7_6_1984
private theorem t7_7_2048 : hInterval (numsOK 7 d7) 2048 7 = true := hJoin t7_6_2048 t7_6_2112
private theorem t7_7_2176 : hInterval (numsOK 7 d7) 2176 7 = true := hJoin t7_6_2176 t7_6_2240
private theorem t7_7_2304 : hInterval (numsOK 7 d7) 2304 7 = true := hJoin t7_6_2304 t7_6_2368
private theorem t7_7_2432 : hInterval (numsOK 7 d7) 2432 7 = true := hJoin t7_6_2432 t7_6_2496
private theorem t7_7_2560 : hInterval (numsOK 7 d7) 2560 7 = true := hJoin t7_6_2560 t7_6_2624
private theorem t7_7_2688 : hInterval (numsOK 7 d7) 2688 7 = true := hJoin t7_6_2688 t7_6_2752
private theorem t7_7_2816 : hInterval (numsOK 7 d7) 2816 7 = true := hJoin t7_6_2816 t7_6_2880
private theorem t7_7_2944 : hInterval (numsOK 7 d7) 2944 7 = true := hJoin t7_6_2944 t7_6_3008
private theorem t7_7_3072 : hInterval (numsOK 7 d7) 3072 7 = true := hJoin t7_6_3072 t7_6_3136
private theorem t7_7_3200 : hInterval (numsOK 7 d7) 3200 7 = true := hJoin t7_6_3200 t7_6_3264
private theorem t7_7_3328 : hInterval (numsOK 7 d7) 3328 7 = true := hJoin t7_6_3328 t7_6_3392
private theorem t7_7_3456 : hInterval (numsOK 7 d7) 3456 7 = true := hJoin t7_6_3456 t7_6_3520
private theorem t7_7_3584 : hInterval (numsOK 7 d7) 3584 7 = true := hJoin t7_6_3584 t7_6_3648
private theorem t7_7_3712 : hInterval (numsOK 7 d7) 3712 7 = true := hJoin t7_6_3712 t7_6_3776
private theorem t7_7_3840 : hInterval (numsOK 7 d7) 3840 7 = true := hJoin t7_6_3840 t7_6_3904
private theorem t7_7_3968 : hInterval (numsOK 7 d7) 3968 7 = true := hJoin t7_6_3968 t7_6_4032
private theorem t7_7_4096 : hInterval (numsOK 7 d7) 4096 7 = true := hJoin t7_6_4096 t7_6_4160
private theorem t7_7_4224 : hInterval (numsOK 7 d7) 4224 7 = true := hJoin t7_6_4224 t7_6_4288
private theorem t7_7_4352 : hInterval (numsOK 7 d7) 4352 7 = true := hJoin t7_6_4352 t7_6_4416
private theorem t7_7_4480 : hInterval (numsOK 7 d7) 4480 7 = true := hJoin t7_6_4480 t7_6_4544
private theorem t7_7_4608 : hInterval (numsOK 7 d7) 4608 7 = true := hJoin t7_6_4608 t7_6_4672
private theorem t7_7_4736 : hInterval (numsOK 7 d7) 4736 7 = true := hJoin t7_6_4736 t7_6_4800
private theorem t7_7_4864 : hInterval (numsOK 7 d7) 4864 7 = true := hJoin t7_6_4864 t7_6_4928
private theorem t7_7_4992 : hInterval (numsOK 7 d7) 4992 7 = true := hJoin t7_6_4992 t7_6_5056
private theorem t7_7_5120 : hInterval (numsOK 7 d7) 5120 7 = true := hJoin t7_6_5120 t7_6_5184
private theorem t7_7_5248 : hInterval (numsOK 7 d7) 5248 7 = true := hJoin t7_6_5248 t7_6_5312
private theorem t7_7_5376 : hInterval (numsOK 7 d7) 5376 7 = true := hJoin t7_6_5376 t7_6_5440
private theorem t7_7_5504 : hInterval (numsOK 7 d7) 5504 7 = true := hJoin t7_6_5504 t7_6_5568
private theorem t7_7_5632 : hInterval (numsOK 7 d7) 5632 7 = true := hJoin t7_6_5632 t7_6_5696
private theorem t7_7_5760 : hInterval (numsOK 7 d7) 5760 7 = true := hJoin t7_6_5760 t7_6_5824
private theorem t7_7_5888 : hInterval (numsOK 7 d7) 5888 7 = true := hJoin t7_6_5888 t7_6_5952
private theorem t7_7_6016 : hInterval (numsOK 7 d7) 6016 7 = true := hJoin t7_6_6016 t7_6_6080
private theorem t7_7_6144 : hInterval (numsOK 7 d7) 6144 7 = true := hJoin t7_6_6144 t7_6_6208
private theorem t7_7_6272 : hInterval (numsOK 7 d7) 6272 7 = true := hJoin t7_6_6272 t7_6_6336
private theorem t7_7_6400 : hInterval (numsOK 7 d7) 6400 7 = true := hJoin t7_6_6400 t7_6_6464
private theorem t7_7_6528 : hInterval (numsOK 7 d7) 6528 7 = true := hJoin t7_6_6528 t7_6_6592
private theorem t7_7_6656 : hInterval (numsOK 7 d7) 6656 7 = true := hJoin t7_6_6656 t7_6_6720
private theorem t7_7_6784 : hInterval (numsOK 7 d7) 6784 7 = true := hJoin t7_6_6784 t7_6_6848
private theorem t7_7_6912 : hInterval (numsOK 7 d7) 6912 7 = true := hJoin t7_6_6912 t7_6_6976
private theorem t7_7_7040 : hInterval (numsOK 7 d7) 7040 7 = true := hJoin t7_6_7040 t7_6_7104
private theorem t7_7_7168 : hInterval (numsOK 7 d7) 7168 7 = true := hJoin t7_6_7168 t7_6_7232
private theorem t7_7_7296 : hInterval (numsOK 7 d7) 7296 7 = true := hJoin t7_6_7296 t7_6_7360
private theorem t7_7_7424 : hInterval (numsOK 7 d7) 7424 7 = true := hJoin t7_6_7424 t7_6_7488
private theorem t7_7_7552 : hInterval (numsOK 7 d7) 7552 7 = true := hJoin t7_6_7552 t7_6_7616
private theorem t7_7_7680 : hInterval (numsOK 7 d7) 7680 7 = true := hJoin t7_6_7680 t7_6_7744
private theorem t7_7_7808 : hInterval (numsOK 7 d7) 7808 7 = true := hJoin t7_6_7808 t7_6_7872
private theorem t7_7_7936 : hInterval (numsOK 7 d7) 7936 7 = true := hJoin t7_6_7936 t7_6_8000
private theorem t7_7_8064 : hInterval (numsOK 7 d7) 8064 7 = true := hJoin t7_6_8064 t7_6_8128
private theorem t7_7_8192 : hInterval (numsOK 7 d7) 8192 7 = true := hJoin t7_6_8192 t7_6_8256
private theorem t7_7_8320 : hInterval (numsOK 7 d7) 8320 7 = true := hJoin t7_6_8320 t7_6_8384
private theorem t7_7_8448 : hInterval (numsOK 7 d7) 8448 7 = true := hJoin t7_6_8448 t7_6_8512
private theorem t7_7_8576 : hInterval (numsOK 7 d7) 8576 7 = true := hJoin t7_6_8576 t7_6_8640
private theorem t7_7_8704 : hInterval (numsOK 7 d7) 8704 7 = true := hJoin t7_6_8704 t7_6_8768
private theorem t7_7_8832 : hInterval (numsOK 7 d7) 8832 7 = true := hJoin t7_6_8832 t7_6_8896
private theorem t7_7_8960 : hInterval (numsOK 7 d7) 8960 7 = true := hJoin t7_6_8960 t7_6_9024
private theorem t7_7_9088 : hInterval (numsOK 7 d7) 9088 7 = true := hJoin t7_6_9088 t7_6_9152
private theorem t7_7_9216 : hInterval (numsOK 7 d7) 9216 7 = true := hJoin t7_6_9216 t7_6_9280
private theorem t7_7_9344 : hInterval (numsOK 7 d7) 9344 7 = true := hJoin t7_6_9344 t7_6_9408
private theorem t7_7_9472 : hInterval (numsOK 7 d7) 9472 7 = true := hJoin t7_6_9472 t7_6_9536
private theorem t7_7_9600 : hInterval (numsOK 7 d7) 9600 7 = true := hJoin t7_6_9600 t7_6_9664
private theorem t7_7_9728 : hInterval (numsOK 7 d7) 9728 7 = true := hJoin t7_6_9728 t7_6_9792
private theorem t7_7_9856 : hInterval (numsOK 7 d7) 9856 7 = true := hJoin t7_6_9856 t7_6_9920
private theorem t7_7_9984 : hInterval (numsOK 7 d7) 9984 7 = true := hJoin t7_6_9984 t7_6_10048
private theorem t7_7_10112 : hInterval (numsOK 7 d7) 10112 7 = true := hJoin t7_6_10112 t7_6_10176
private theorem t7_7_10240 : hInterval (numsOK 7 d7) 10240 7 = true := hJoin t7_6_10240 t7_6_10304
private theorem t7_7_10368 : hInterval (numsOK 7 d7) 10368 7 = true := hJoin t7_6_10368 t7_6_10432
private theorem t7_7_10496 : hInterval (numsOK 7 d7) 10496 7 = true := hJoin t7_6_10496 t7_6_10560
private theorem t7_7_10624 : hInterval (numsOK 7 d7) 10624 7 = true := hJoin t7_6_10624 t7_6_10688
private theorem t7_7_10752 : hInterval (numsOK 7 d7) 10752 7 = true := hJoin t7_6_10752 t7_6_10816
private theorem t7_7_10880 : hInterval (numsOK 7 d7) 10880 7 = true := hJoin t7_6_10880 t7_6_10944
private theorem t7_7_11008 : hInterval (numsOK 7 d7) 11008 7 = true := hJoin t7_6_11008 t7_6_11072
private theorem t7_7_11136 : hInterval (numsOK 7 d7) 11136 7 = true := hJoin t7_6_11136 t7_6_11200
private theorem t7_7_11264 : hInterval (numsOK 7 d7) 11264 7 = true := hJoin t7_6_11264 t7_6_11328
private theorem t7_7_11392 : hInterval (numsOK 7 d7) 11392 7 = true := hJoin t7_6_11392 t7_6_11456
private theorem t7_7_11520 : hInterval (numsOK 7 d7) 11520 7 = true := hJoin t7_6_11520 t7_6_11584
private theorem t7_7_11648 : hInterval (numsOK 7 d7) 11648 7 = true := hJoin t7_6_11648 t7_6_11712
private theorem t7_7_11776 : hInterval (numsOK 7 d7) 11776 7 = true := hJoin t7_6_11776 t7_6_11840
private theorem t7_7_11904 : hInterval (numsOK 7 d7) 11904 7 = true := hJoin t7_6_11904 t7_6_11968
private theorem t7_7_12032 : hInterval (numsOK 7 d7) 12032 7 = true := hJoin t7_6_12032 t7_6_12096
private theorem t7_7_12160 : hInterval (numsOK 7 d7) 12160 7 = true := hJoin t7_6_12160 t7_6_12224
private theorem t7_7_12288 : hInterval (numsOK 7 d7) 12288 7 = true := hJoin t7_6_12288 t7_6_12352
private theorem t7_7_12416 : hInterval (numsOK 7 d7) 12416 7 = true := hJoin t7_6_12416 t7_6_12480
private theorem t7_7_12544 : hInterval (numsOK 7 d7) 12544 7 = true := hJoin t7_6_12544 t7_6_12608
private theorem t7_7_12672 : hInterval (numsOK 7 d7) 12672 7 = true := hJoin t7_6_12672 t7_6_12736
private theorem t7_7_12800 : hInterval (numsOK 7 d7) 12800 7 = true := hJoin t7_6_12800 t7_6_12864
private theorem t7_7_12928 : hInterval (numsOK 7 d7) 12928 7 = true := hJoin t7_6_12928 t7_6_12992
private theorem t7_7_13056 : hInterval (numsOK 7 d7) 13056 7 = true := hJoin t7_6_13056 t7_6_13120
private theorem t7_7_13184 : hInterval (numsOK 7 d7) 13184 7 = true := hJoin t7_6_13184 t7_6_13248
private theorem t7_7_13312 : hInterval (numsOK 7 d7) 13312 7 = true := hJoin t7_6_13312 t7_6_13376
private theorem t7_7_13440 : hInterval (numsOK 7 d7) 13440 7 = true := hJoin t7_6_13440 t7_6_13504
private theorem t7_7_13568 : hInterval (numsOK 7 d7) 13568 7 = true := hJoin t7_6_13568 t7_6_13632
private theorem t7_7_13696 : hInterval (numsOK 7 d7) 13696 7 = true := hJoin t7_6_13696 t7_6_13760
private theorem t7_7_13824 : hInterval (numsOK 7 d7) 13824 7 = true := hJoin t7_6_13824 t7_6_13888
private theorem t7_7_13952 : hInterval (numsOK 7 d7) 13952 7 = true := hJoin t7_6_13952 t7_6_14016
private theorem t7_7_14080 : hInterval (numsOK 7 d7) 14080 7 = true := hJoin t7_6_14080 t7_6_14144
private theorem t7_7_14208 : hInterval (numsOK 7 d7) 14208 7 = true := hJoin t7_6_14208 t7_6_14272
private theorem t7_7_14336 : hInterval (numsOK 7 d7) 14336 7 = true := hJoin t7_6_14336 t7_6_14400
private theorem t7_7_14464 : hInterval (numsOK 7 d7) 14464 7 = true := hJoin t7_6_14464 t7_6_14528
private theorem t7_7_14592 : hInterval (numsOK 7 d7) 14592 7 = true := hJoin t7_6_14592 t7_6_14656
private theorem t7_7_14720 : hInterval (numsOK 7 d7) 14720 7 = true := hJoin t7_6_14720 t7_6_14784
private theorem t7_7_14848 : hInterval (numsOK 7 d7) 14848 7 = true := hJoin t7_6_14848 t7_6_14912
private theorem t7_7_14976 : hInterval (numsOK 7 d7) 14976 7 = true := hJoin t7_6_14976 t7_6_15040
private theorem t7_7_15104 : hInterval (numsOK 7 d7) 15104 7 = true := hJoin t7_6_15104 t7_6_15168
private theorem t7_7_15232 : hInterval (numsOK 7 d7) 15232 7 = true := hJoin t7_6_15232 t7_6_15296
private theorem t7_7_15360 : hInterval (numsOK 7 d7) 15360 7 = true := hJoin t7_6_15360 t7_6_15424
private theorem t7_7_15488 : hInterval (numsOK 7 d7) 15488 7 = true := hJoin t7_6_15488 t7_6_15552
private theorem t7_7_15616 : hInterval (numsOK 7 d7) 15616 7 = true := hJoin t7_6_15616 t7_6_15680
private theorem t7_7_15744 : hInterval (numsOK 7 d7) 15744 7 = true := hJoin t7_6_15744 t7_6_15808
private theorem t7_7_15872 : hInterval (numsOK 7 d7) 15872 7 = true := hJoin t7_6_15872 t7_6_15936
private theorem t7_7_16000 : hInterval (numsOK 7 d7) 16000 7 = true := hJoin t7_6_16000 t7_6_16064
private theorem t7_7_16128 : hInterval (numsOK 7 d7) 16128 7 = true := hJoin t7_6_16128 t7_6_16192
private theorem t7_7_16256 : hInterval (numsOK 7 d7) 16256 7 = true := hJoin t7_6_16256 t7_6_16320
private theorem t7_8_0 : hInterval (numsOK 7 d7) 0 8 = true := hJoin t7_7_0 t7_7_128
private theorem t7_8_256 : hInterval (numsOK 7 d7) 256 8 = true := hJoin t7_7_256 t7_7_384
private theorem t7_8_512 : hInterval (numsOK 7 d7) 512 8 = true := hJoin t7_7_512 t7_7_640
private theorem t7_8_768 : hInterval (numsOK 7 d7) 768 8 = true := hJoin t7_7_768 t7_7_896
private theorem t7_8_1024 : hInterval (numsOK 7 d7) 1024 8 = true := hJoin t7_7_1024 t7_7_1152
private theorem t7_8_1280 : hInterval (numsOK 7 d7) 1280 8 = true := hJoin t7_7_1280 t7_7_1408
private theorem t7_8_1536 : hInterval (numsOK 7 d7) 1536 8 = true := hJoin t7_7_1536 t7_7_1664
private theorem t7_8_1792 : hInterval (numsOK 7 d7) 1792 8 = true := hJoin t7_7_1792 t7_7_1920
private theorem t7_8_2048 : hInterval (numsOK 7 d7) 2048 8 = true := hJoin t7_7_2048 t7_7_2176
private theorem t7_8_2304 : hInterval (numsOK 7 d7) 2304 8 = true := hJoin t7_7_2304 t7_7_2432
private theorem t7_8_2560 : hInterval (numsOK 7 d7) 2560 8 = true := hJoin t7_7_2560 t7_7_2688
private theorem t7_8_2816 : hInterval (numsOK 7 d7) 2816 8 = true := hJoin t7_7_2816 t7_7_2944
private theorem t7_8_3072 : hInterval (numsOK 7 d7) 3072 8 = true := hJoin t7_7_3072 t7_7_3200
private theorem t7_8_3328 : hInterval (numsOK 7 d7) 3328 8 = true := hJoin t7_7_3328 t7_7_3456
private theorem t7_8_3584 : hInterval (numsOK 7 d7) 3584 8 = true := hJoin t7_7_3584 t7_7_3712
private theorem t7_8_3840 : hInterval (numsOK 7 d7) 3840 8 = true := hJoin t7_7_3840 t7_7_3968
private theorem t7_8_4096 : hInterval (numsOK 7 d7) 4096 8 = true := hJoin t7_7_4096 t7_7_4224
private theorem t7_8_4352 : hInterval (numsOK 7 d7) 4352 8 = true := hJoin t7_7_4352 t7_7_4480
private theorem t7_8_4608 : hInterval (numsOK 7 d7) 4608 8 = true := hJoin t7_7_4608 t7_7_4736
private theorem t7_8_4864 : hInterval (numsOK 7 d7) 4864 8 = true := hJoin t7_7_4864 t7_7_4992
private theorem t7_8_5120 : hInterval (numsOK 7 d7) 5120 8 = true := hJoin t7_7_5120 t7_7_5248
private theorem t7_8_5376 : hInterval (numsOK 7 d7) 5376 8 = true := hJoin t7_7_5376 t7_7_5504
private theorem t7_8_5632 : hInterval (numsOK 7 d7) 5632 8 = true := hJoin t7_7_5632 t7_7_5760
private theorem t7_8_5888 : hInterval (numsOK 7 d7) 5888 8 = true := hJoin t7_7_5888 t7_7_6016
private theorem t7_8_6144 : hInterval (numsOK 7 d7) 6144 8 = true := hJoin t7_7_6144 t7_7_6272
private theorem t7_8_6400 : hInterval (numsOK 7 d7) 6400 8 = true := hJoin t7_7_6400 t7_7_6528
private theorem t7_8_6656 : hInterval (numsOK 7 d7) 6656 8 = true := hJoin t7_7_6656 t7_7_6784
private theorem t7_8_6912 : hInterval (numsOK 7 d7) 6912 8 = true := hJoin t7_7_6912 t7_7_7040
private theorem t7_8_7168 : hInterval (numsOK 7 d7) 7168 8 = true := hJoin t7_7_7168 t7_7_7296
private theorem t7_8_7424 : hInterval (numsOK 7 d7) 7424 8 = true := hJoin t7_7_7424 t7_7_7552
private theorem t7_8_7680 : hInterval (numsOK 7 d7) 7680 8 = true := hJoin t7_7_7680 t7_7_7808
private theorem t7_8_7936 : hInterval (numsOK 7 d7) 7936 8 = true := hJoin t7_7_7936 t7_7_8064
private theorem t7_8_8192 : hInterval (numsOK 7 d7) 8192 8 = true := hJoin t7_7_8192 t7_7_8320
private theorem t7_8_8448 : hInterval (numsOK 7 d7) 8448 8 = true := hJoin t7_7_8448 t7_7_8576
private theorem t7_8_8704 : hInterval (numsOK 7 d7) 8704 8 = true := hJoin t7_7_8704 t7_7_8832
private theorem t7_8_8960 : hInterval (numsOK 7 d7) 8960 8 = true := hJoin t7_7_8960 t7_7_9088
private theorem t7_8_9216 : hInterval (numsOK 7 d7) 9216 8 = true := hJoin t7_7_9216 t7_7_9344
private theorem t7_8_9472 : hInterval (numsOK 7 d7) 9472 8 = true := hJoin t7_7_9472 t7_7_9600
private theorem t7_8_9728 : hInterval (numsOK 7 d7) 9728 8 = true := hJoin t7_7_9728 t7_7_9856
private theorem t7_8_9984 : hInterval (numsOK 7 d7) 9984 8 = true := hJoin t7_7_9984 t7_7_10112
private theorem t7_8_10240 : hInterval (numsOK 7 d7) 10240 8 = true := hJoin t7_7_10240 t7_7_10368
private theorem t7_8_10496 : hInterval (numsOK 7 d7) 10496 8 = true := hJoin t7_7_10496 t7_7_10624
private theorem t7_8_10752 : hInterval (numsOK 7 d7) 10752 8 = true := hJoin t7_7_10752 t7_7_10880
private theorem t7_8_11008 : hInterval (numsOK 7 d7) 11008 8 = true := hJoin t7_7_11008 t7_7_11136
private theorem t7_8_11264 : hInterval (numsOK 7 d7) 11264 8 = true := hJoin t7_7_11264 t7_7_11392
private theorem t7_8_11520 : hInterval (numsOK 7 d7) 11520 8 = true := hJoin t7_7_11520 t7_7_11648
private theorem t7_8_11776 : hInterval (numsOK 7 d7) 11776 8 = true := hJoin t7_7_11776 t7_7_11904
private theorem t7_8_12032 : hInterval (numsOK 7 d7) 12032 8 = true := hJoin t7_7_12032 t7_7_12160
private theorem t7_8_12288 : hInterval (numsOK 7 d7) 12288 8 = true := hJoin t7_7_12288 t7_7_12416
private theorem t7_8_12544 : hInterval (numsOK 7 d7) 12544 8 = true := hJoin t7_7_12544 t7_7_12672
private theorem t7_8_12800 : hInterval (numsOK 7 d7) 12800 8 = true := hJoin t7_7_12800 t7_7_12928
private theorem t7_8_13056 : hInterval (numsOK 7 d7) 13056 8 = true := hJoin t7_7_13056 t7_7_13184
private theorem t7_8_13312 : hInterval (numsOK 7 d7) 13312 8 = true := hJoin t7_7_13312 t7_7_13440
private theorem t7_8_13568 : hInterval (numsOK 7 d7) 13568 8 = true := hJoin t7_7_13568 t7_7_13696
private theorem t7_8_13824 : hInterval (numsOK 7 d7) 13824 8 = true := hJoin t7_7_13824 t7_7_13952
private theorem t7_8_14080 : hInterval (numsOK 7 d7) 14080 8 = true := hJoin t7_7_14080 t7_7_14208
private theorem t7_8_14336 : hInterval (numsOK 7 d7) 14336 8 = true := hJoin t7_7_14336 t7_7_14464
private theorem t7_8_14592 : hInterval (numsOK 7 d7) 14592 8 = true := hJoin t7_7_14592 t7_7_14720
private theorem t7_8_14848 : hInterval (numsOK 7 d7) 14848 8 = true := hJoin t7_7_14848 t7_7_14976
private theorem t7_8_15104 : hInterval (numsOK 7 d7) 15104 8 = true := hJoin t7_7_15104 t7_7_15232
private theorem t7_8_15360 : hInterval (numsOK 7 d7) 15360 8 = true := hJoin t7_7_15360 t7_7_15488
private theorem t7_8_15616 : hInterval (numsOK 7 d7) 15616 8 = true := hJoin t7_7_15616 t7_7_15744
private theorem t7_8_15872 : hInterval (numsOK 7 d7) 15872 8 = true := hJoin t7_7_15872 t7_7_16000
private theorem t7_8_16128 : hInterval (numsOK 7 d7) 16128 8 = true := hJoin t7_7_16128 t7_7_16256
private theorem t7_9_0 : hInterval (numsOK 7 d7) 0 9 = true := hJoin t7_8_0 t7_8_256
private theorem t7_9_512 : hInterval (numsOK 7 d7) 512 9 = true := hJoin t7_8_512 t7_8_768
private theorem t7_9_1024 : hInterval (numsOK 7 d7) 1024 9 = true := hJoin t7_8_1024 t7_8_1280
private theorem t7_9_1536 : hInterval (numsOK 7 d7) 1536 9 = true := hJoin t7_8_1536 t7_8_1792
private theorem t7_9_2048 : hInterval (numsOK 7 d7) 2048 9 = true := hJoin t7_8_2048 t7_8_2304
private theorem t7_9_2560 : hInterval (numsOK 7 d7) 2560 9 = true := hJoin t7_8_2560 t7_8_2816
private theorem t7_9_3072 : hInterval (numsOK 7 d7) 3072 9 = true := hJoin t7_8_3072 t7_8_3328
private theorem t7_9_3584 : hInterval (numsOK 7 d7) 3584 9 = true := hJoin t7_8_3584 t7_8_3840
private theorem t7_9_4096 : hInterval (numsOK 7 d7) 4096 9 = true := hJoin t7_8_4096 t7_8_4352
private theorem t7_9_4608 : hInterval (numsOK 7 d7) 4608 9 = true := hJoin t7_8_4608 t7_8_4864
private theorem t7_9_5120 : hInterval (numsOK 7 d7) 5120 9 = true := hJoin t7_8_5120 t7_8_5376
private theorem t7_9_5632 : hInterval (numsOK 7 d7) 5632 9 = true := hJoin t7_8_5632 t7_8_5888
private theorem t7_9_6144 : hInterval (numsOK 7 d7) 6144 9 = true := hJoin t7_8_6144 t7_8_6400
private theorem t7_9_6656 : hInterval (numsOK 7 d7) 6656 9 = true := hJoin t7_8_6656 t7_8_6912
private theorem t7_9_7168 : hInterval (numsOK 7 d7) 7168 9 = true := hJoin t7_8_7168 t7_8_7424
private theorem t7_9_7680 : hInterval (numsOK 7 d7) 7680 9 = true := hJoin t7_8_7680 t7_8_7936
private theorem t7_9_8192 : hInterval (numsOK 7 d7) 8192 9 = true := hJoin t7_8_8192 t7_8_8448
private theorem t7_9_8704 : hInterval (numsOK 7 d7) 8704 9 = true := hJoin t7_8_8704 t7_8_8960
private theorem t7_9_9216 : hInterval (numsOK 7 d7) 9216 9 = true := hJoin t7_8_9216 t7_8_9472
private theorem t7_9_9728 : hInterval (numsOK 7 d7) 9728 9 = true := hJoin t7_8_9728 t7_8_9984
private theorem t7_9_10240 : hInterval (numsOK 7 d7) 10240 9 = true := hJoin t7_8_10240 t7_8_10496
private theorem t7_9_10752 : hInterval (numsOK 7 d7) 10752 9 = true := hJoin t7_8_10752 t7_8_11008
private theorem t7_9_11264 : hInterval (numsOK 7 d7) 11264 9 = true := hJoin t7_8_11264 t7_8_11520
private theorem t7_9_11776 : hInterval (numsOK 7 d7) 11776 9 = true := hJoin t7_8_11776 t7_8_12032
private theorem t7_9_12288 : hInterval (numsOK 7 d7) 12288 9 = true := hJoin t7_8_12288 t7_8_12544
private theorem t7_9_12800 : hInterval (numsOK 7 d7) 12800 9 = true := hJoin t7_8_12800 t7_8_13056
private theorem t7_9_13312 : hInterval (numsOK 7 d7) 13312 9 = true := hJoin t7_8_13312 t7_8_13568
private theorem t7_9_13824 : hInterval (numsOK 7 d7) 13824 9 = true := hJoin t7_8_13824 t7_8_14080
private theorem t7_9_14336 : hInterval (numsOK 7 d7) 14336 9 = true := hJoin t7_8_14336 t7_8_14592
private theorem t7_9_14848 : hInterval (numsOK 7 d7) 14848 9 = true := hJoin t7_8_14848 t7_8_15104
private theorem t7_9_15360 : hInterval (numsOK 7 d7) 15360 9 = true := hJoin t7_8_15360 t7_8_15616
private theorem t7_9_15872 : hInterval (numsOK 7 d7) 15872 9 = true := hJoin t7_8_15872 t7_8_16128
private theorem t7_10_0 : hInterval (numsOK 7 d7) 0 10 = true := hJoin t7_9_0 t7_9_512
private theorem t7_10_1024 : hInterval (numsOK 7 d7) 1024 10 = true := hJoin t7_9_1024 t7_9_1536
private theorem t7_10_2048 : hInterval (numsOK 7 d7) 2048 10 = true := hJoin t7_9_2048 t7_9_2560
private theorem t7_10_3072 : hInterval (numsOK 7 d7) 3072 10 = true := hJoin t7_9_3072 t7_9_3584
private theorem t7_10_4096 : hInterval (numsOK 7 d7) 4096 10 = true := hJoin t7_9_4096 t7_9_4608
private theorem t7_10_5120 : hInterval (numsOK 7 d7) 5120 10 = true := hJoin t7_9_5120 t7_9_5632
private theorem t7_10_6144 : hInterval (numsOK 7 d7) 6144 10 = true := hJoin t7_9_6144 t7_9_6656
private theorem t7_10_7168 : hInterval (numsOK 7 d7) 7168 10 = true := hJoin t7_9_7168 t7_9_7680
private theorem t7_10_8192 : hInterval (numsOK 7 d7) 8192 10 = true := hJoin t7_9_8192 t7_9_8704
private theorem t7_10_9216 : hInterval (numsOK 7 d7) 9216 10 = true := hJoin t7_9_9216 t7_9_9728
private theorem t7_10_10240 : hInterval (numsOK 7 d7) 10240 10 = true := hJoin t7_9_10240 t7_9_10752
private theorem t7_10_11264 : hInterval (numsOK 7 d7) 11264 10 = true := hJoin t7_9_11264 t7_9_11776
private theorem t7_10_12288 : hInterval (numsOK 7 d7) 12288 10 = true := hJoin t7_9_12288 t7_9_12800
private theorem t7_10_13312 : hInterval (numsOK 7 d7) 13312 10 = true := hJoin t7_9_13312 t7_9_13824
private theorem t7_10_14336 : hInterval (numsOK 7 d7) 14336 10 = true := hJoin t7_9_14336 t7_9_14848
private theorem t7_10_15360 : hInterval (numsOK 7 d7) 15360 10 = true := hJoin t7_9_15360 t7_9_15872
private theorem t7_11_0 : hInterval (numsOK 7 d7) 0 11 = true := hJoin t7_10_0 t7_10_1024
private theorem t7_11_2048 : hInterval (numsOK 7 d7) 2048 11 = true := hJoin t7_10_2048 t7_10_3072
private theorem t7_11_4096 : hInterval (numsOK 7 d7) 4096 11 = true := hJoin t7_10_4096 t7_10_5120
private theorem t7_11_6144 : hInterval (numsOK 7 d7) 6144 11 = true := hJoin t7_10_6144 t7_10_7168
private theorem t7_11_8192 : hInterval (numsOK 7 d7) 8192 11 = true := hJoin t7_10_8192 t7_10_9216
private theorem t7_11_10240 : hInterval (numsOK 7 d7) 10240 11 = true := hJoin t7_10_10240 t7_10_11264
private theorem t7_11_12288 : hInterval (numsOK 7 d7) 12288 11 = true := hJoin t7_10_12288 t7_10_13312
private theorem t7_11_14336 : hInterval (numsOK 7 d7) 14336 11 = true := hJoin t7_10_14336 t7_10_15360
private theorem t7_12_0 : hInterval (numsOK 7 d7) 0 12 = true := hJoin t7_11_0 t7_11_2048
private theorem t7_12_4096 : hInterval (numsOK 7 d7) 4096 12 = true := hJoin t7_11_4096 t7_11_6144
private theorem t7_12_8192 : hInterval (numsOK 7 d7) 8192 12 = true := hJoin t7_11_8192 t7_11_10240
private theorem t7_12_12288 : hInterval (numsOK 7 d7) 12288 12 = true := hJoin t7_11_12288 t7_11_14336
private theorem t7_13_0 : hInterval (numsOK 7 d7) 0 13 = true := hJoin t7_12_0 t7_12_4096
private theorem t7_13_8192 : hInterval (numsOK 7 d7) 8192 13 = true := hJoin t7_12_8192 t7_12_12288
private theorem t7_14_0 : hInterval (numsOK 7 d7) 0 14 = true := hJoin t7_13_0 t7_13_8192
private def path7 : List (Fin 7) := [0,0,0,1,0,1,0,1,0,0,2,2,3,0,0,1,2,0,0,3,1,1,4,0,0,2,1,0,2,1,0,0,3,2,0,2,0,0,4,1,0,1,0,0,5,2,0,2,0,0,3,1,0,1,0,0,4,2,0,2,0,0,5,1,0,1,0,0,3,2,0,2,0,0,4,1,0,1,0,0,5,2,0,2,0,0,3,1,1,4,0,0,2,1,1,3,0,0,4,1,1,2,0,1,2,0,0,6,1,1,3,0,0,2,1,0,0,3,2,0,2,0,0,5,1,0,1,0,0,4,2,0,2,0,0,3,1,0,1,0,0,5,2,0,2,0,0,4,1,1,3,0,0,2,1,1,4,0,0,3,1,0,3,1,0,1,0,2,1,0,2,1,0,2,1,0,1,0,0]
set_option maxRecDepth 20000 in
private theorem res7 : a 7 = 179 := by
  have h : Solvable 7 179 := runH_ok_spec path7 (by decide +kernel)
  apply Nat.le_antisymm (Nat.sInf_le h)
  have hl := numLower d7 (by decide +kernel) t7_14_0 (a 7) (Nat.sInf_mem (s := {m | Solvable 7 m}) ⟨_,h⟩)
  exact (show d7 (numCode (fun _ : Fin 7 => (1 : Fin 4))) = 179 by decide +kernel) ▸ hl

theorem OMA.solution : OMA.R_oeis_a338024_R1.H1 := by
  intro n hn
  interval_cases n
  · rw [res0]; decide
  · rw [res1]; decide
  · rw [res2]; decide
  · rw [res3]; decide
  · rw [res4]; decide
  · rw [res5]; decide
  · rw [res6]; decide
  · rw [res7]; decide
