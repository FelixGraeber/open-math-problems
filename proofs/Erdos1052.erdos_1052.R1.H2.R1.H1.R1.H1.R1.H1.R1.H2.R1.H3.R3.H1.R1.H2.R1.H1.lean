import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R1
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Factorization.Basic

/-!
The Fermat-divisor theorem gives q = k · 2^(t+2) + 1. For every level from 20 to
256 and every multiplier at most 2048, the modular-square computation below
leaves only fourteen candidates consistent with primality, q ≡ 2 mod 3 and
the size bound. Their (t, k) pairs are (23, 5), (36, 10), (55, 29), (58, 190),
(62, 697), (71, 683), (73, 5), (77, 425), (81, 542), (91, 1421), (117, 14),
(125, 5), (144, 34) and (228, 58). For each candidate, distinct successors
supply the same odd prime twice, one successor supplies its square, or the successors supply eight
factors of three. Each possibility contradicts the product divisibility.
-/

namespace OMA.FermatSmallMultiplier

def exceptions : List ℕ := [167772161, 2748779069441, 4179340454199820289, 219055085875300925441, 12857380619375557476353, 6450752615599935361908737, 188894659314785808547841, 256896736668108699625062401, 5241902353849032101525979137, 14072902366596202965053244178433, 9304595970494411110326649421962412033, 850705917302346158658436518579420528641, 3032901347000164747248857685080177164813336577, 100075322028463174917803960003016869060541080096470605049856601245089793]

def fermatResidue (q : ℕ) : ℕ → ℕ
  | 0 => 2 % q
  | t + 1 => let x := fermatResidue q t; (x * x) % q

def iterate (t : ℕ) (base : ℕ) (allow : List ℕ) (k : ℕ) : Bool :=
  let q := k * base + 1
  q % 3 != 2 || q >= 2^258 || allow.contains q || q.gcd 3943289336823952517761816069660925311475679888435866316473712666221797249817016714601521420059923119520886060694598194151288213951213185525309633124764149655567314286353816586186984944719612228107258321201270166459320656137141474266387621212037869516201606287027897843301130159520851620311758504293980894611113948118519486873600000000000000000000000000000000000000000000000 != 1 || fermatResidue q t != q - 1

def window (t : ℕ) (allow : List ℕ) : Bool :=
  (List.range 2049).all (iterate t (2^(t+2)) allow)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem windows (t : ℕ) (lo : 20 ≤ t) (hi : t ≤ 256) : window t exceptions = true := by
  interval_cases t <;> decide +kernel

end OMA.FermatSmallMultiplier

namespace OMA.FermatSmallMultiplier

private theorem successor {P : Finset ℕ} {a p r : ℕ}
    (pr : ∀ v ∈ P, v.Prime ∧ 3 < v)
    (ledger : (∏ v ∈ P, (v+1)) ∣ 2^a*3^7*∏ v ∈ P.erase 547, v)
    (hp : p ∈ P) (hr : r.Prime) (large : 3 < r) (div : r ∣ p+1) : r ∈ P := by
  have hd := (div.trans (Finset.dvd_prod_of_mem (fun v : ℕ => v+1) hp)).trans ledger
  rcases hr.dvd_mul.mp hd with small | rest
  · rcases hr.dvd_mul.mp small with s | s
    · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow s)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow s)
      omega
  · obtain ⟨v, hv, hrv⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp rest
    have hvm := Finset.mem_of_mem_erase hv
    have eq := (Nat.prime_dvd_prime_iff_eq hr (pr v hvm).1).mp hrv
    exact eq ▸ hvm

private theorem collision {P C : Finset ℕ} {a r : ℕ}
    (pr : ∀ v ∈ P, v.Prime ∧ 3 < v)
    (ledger : (∏ v ∈ P, (v+1)) ∣ 2^a*3^7*∏ v ∈ P.erase 547, v)
    (hr : r.Prime) (large : 3 ≤ r) (incl : C ⊆ P)
    (hdiv : r^(if r = 3 then 8 else 2) ∣ ∏ v ∈ C, (v+1)) : False := by
  let S := P.erase 547
  have hp : ∀ v ∈ S, v.Prime ∧ 3 < v := fun v h => pr v (Finset.mem_of_mem_erase h)
  have hpos : (∏ v ∈ S, v) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun v h => (hp v h).1.ne_zero)
  have htotal : 2^a*3^7*(∏ v ∈ S, v) ≠ 0 := mul_ne_zero (by positivity) hpos
  have hd := (hdiv.trans (Finset.prod_dvd_prod_of_subset C P (fun v : ℕ => v+1) incl)).trans ledger
  have val := (hr.pow_dvd_iff_le_factorization htotal).mp hd
  have vf : (∏ v ∈ S, v).factorization r = if r ∈ S then 1 else 0 := by
    rw [Nat.factorization_prod_apply (fun v h => (hp v h).1.ne_zero)]
    calc
      _ = ∑ v ∈ S, (if v = r then (1:ℕ) else 0) := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [(hp v hv).1.factorization, Finsupp.single_apply]
      _ = _ := Finset.sum_ite_eq' S r (fun _ => 1)
  have hr2 : (2:ℕ) ≠ r := by omega
  rw [Nat.factorization_mul (by positivity) hpos, Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
    Nat.prime_two.factorization, Nat.prime_three.factorization, Finsupp.single_apply,
    Finsupp.single_apply, if_neg hr2, vf] at val
  by_cases h : r = 3
  · subst r
    have no3 : 3 ∉ S := fun hm => (lt_irrefl 3) (hp 3 hm).2
    simp [no3] at val
  · have ht : (3:ℕ) ≠ r := Ne.symm h
    simp [h, ht] at val
    split at val <;> omega

end OMA.FermatSmallMultiplier

-- Lucas certificate verifier adapted from the merged Erdős 313 proof by @ivillar.
namespace OMA.FermatSmallMultiplier
def pm (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f+1, e => (if e % 2 = 1 then a else 1) * pm a m f (e/2) ^ 2 % m

theorem pm_eq (a m : ℕ) : ∀ f e, e < 2^f → pm a m f e ≡ a^e [MOD m]
  | 0, e, h => by
    obtain rfl : e = 0 := by simpa using h
    rfl
  | f+1, e, h => by
    have ih := pm_eq a m f (e/2) (by rw [pow_succ] at h; omega)
    have hx : (if e % 2 = 1 then a else 1) ≡ a^(e%2) [MOD m] := by
      rcases Nat.mod_two_eq_zero_or_one e with h | h <;> simp [h] <;> rfl
    rw [show a^e = a^(e%2) * (a^(e/2))^2 by rw [← pow_mul, ← pow_add]; congr 1; omega]
    exact (Nat.mod_modEq _ _).trans (hx.mul (ih.pow 2))

theorem L (p a : ℕ) (l : List ℕ) (hl : ∀ q ∈ l, q.Prime)
    (h : 1 < p ∧ p < 2^256 ∧ l.prod ^ 256 % (p-1) = 0 ∧ pm a p 256 (p-1) = 1 ∧
      l.all (fun q => pm a p 256 ((p-1)/q) ≠ 1) := by decide +kernel) : p.Prime := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  have k (e) (he : e ≤ p - 1) : (a : ZMod p)^e = 1 ↔ pm a p 256 e = 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', ← pm_eq a p 256 e (by omega),
      Nat.one_mod_eq_one.mpr (by omega), show pm a p 256 e % p = pm a p 256 e from Nat.mod_mod _ _]
  refine lucas_primality p a ((k _ le_rfl).mpr h3) fun q hq hd => ?_
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp
    (hq.dvd_of_dvd_pow (hd.trans (Nat.dvd_of_mod_eq_zero h2)))
  rw [(Nat.prime_dvd_prime_iff_eq hq (hl r hr)).mp hqr, Ne, k _ (Nat.div_le_self _ _)]
  simpa using List.all_eq_true.mp h4 r hr


private theorem prime_280711 : Nat.Prime 280711 :=
  L _ 3 [2, 3, 5, 3119] (by norm_num)

private theorem prime_690233 : Nat.Prime 690233 :=
  L _ 3 [2, 19, 239] (by norm_num)

private theorem prime_749423 : Nat.Prime 749423 :=
  L _ 5 [2, 97, 3863] (by norm_num)

private theorem prime_247069 : Nat.Prime 247069 :=
  L _ 2 [2, 3, 6863] (by norm_num)

private theorem prime_5435519 : Nat.Prime 5435519 :=
  L _ 11 [2, 11, 247069] (by simp [prime_247069] <;> norm_num)

private theorem prime_291271 : Nat.Prime 291271 :=
  L _ 15 [2, 3, 5, 7, 19, 73] (by norm_num)

private theorem prime_3495253 : Nat.Prime 3495253 :=
  L _ 2 [2, 3, 291271] (by simp [prime_291271] <;> norm_num)

private theorem prime_13981013 : Nat.Prime 13981013 :=
  L _ 2 [2, 3495253] (by simp [prime_3495253] <;> norm_num)

private theorem prime_27962027 : Nat.Prime 27962027 :=
  L _ 2 [2, 13981013] (by simp [prime_13981013] <;> norm_num)

private theorem prime_101055959 : Nat.Prime 101055959 :=
  L _ 7 [2, 97, 193, 2699] (by norm_num)

private theorem prime_131101 : Nat.Prime 131101 :=
  L _ 17 [2, 3, 5, 19, 23] (by norm_num)

private theorem prime_160969 : Nat.Prime 160969 :=
  L _ 11 [2, 3, 19, 353] (by norm_num)

private theorem prime_174763 : Nat.Prime 174763 :=
  L _ 17 [2, 3, 7, 19, 73] (by norm_num)

private theorem prime_524287 : Nat.Prime 524287 :=
  L _ 3 [2, 3, 7, 19, 73] (by norm_num)

private theorem prime_525313 : Nat.Prime 525313 :=
  L _ 5 [2, 3, 19] (by norm_num)

private theorem prime_1212847 : Nat.Prime 1212847 :=
  L _ 5 [2, 3, 19, 10639] (by norm_num)

private theorem prime_175949 : Nat.Prime 175949 :=
  L _ 2 [2, 43987] (by norm_num)

private theorem prime_160465489 : Nat.Prime 160465489 :=
  L _ 17 [2, 3, 19, 175949] (by simp [prime_175949] <;> norm_num)

private theorem prime_275415303169 : Nat.Prime 275415303169 :=
  L _ 7 [2, 3, 19, 174763] (by simp [prime_174763] <;> norm_num)

private theorem prime_427672316360953738964974188047080637010859316651583782264344449765341 : Nat.Prime 427672316360953738964974188047080637010859316651583782264344449765341 :=
  L _ 2 [2, 5, 7, 29, 229, 457, 571, 32377, 131101, 160969, 174763, 524287, 525313, 1212847, 160465489, 275415303169] (by simp [prime_131101, prime_160969, prime_174763, prime_524287, prime_525313, prime_1212847, prime_160465489, prime_275415303169] <;> norm_num)

end OMA.FermatSmallMultiplier

namespace OMA.FermatSmallMultiplier

private theorem exceptions_impossible {P : Finset ℕ} {a q : ℕ}
    (pr : ∀ v ∈ P, v.Prime ∧ 3 < v)
    (ledger : (∏ v ∈ P, (v+1)) ∣ 2^a*3^7*∏ v ∈ P.erase 547, v)
    (anchors : ({5,7,23,137,547}:Finset ℕ) ⊆ P) (hq : q ∈ P) (bad : q ∈ exceptions) : False := by
  simp only [exceptions, List.mem_cons, List.not_mem_nil, or_false] at bad
  rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h27962027 : 27962027 ∈ P := successor pr ledger hq prime_27962027 (by decide) (by decide +kernel)
    have h103 : 103 ∈ P := successor pr ledger h27962027 (by norm_num) (by decide) (by decide +kernel)
    have h13 : 13 ∈ P := successor pr ledger h103 (by norm_num) (by decide) (by decide +kernel)
    have h7541 : 7541 ∈ P := successor pr ledger h27962027 (by norm_num) (by decide) (by decide +kernel)
    have h419 : 419 ∈ P := successor pr ledger h7541 (by norm_num) (by decide) (by decide +kernel)
    apply collision (C := {13,419}) pr ledger (r := 7) (by norm_num) (by decide)
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · decide +kernel
  · have h137 : 137 ∈ P := anchors (by decide)
    apply collision (C := {137,2748779069441}) pr ledger (r := 23) (by norm_num) (by decide)
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · decide +kernel
  · have h11299 : 11299 ∈ P := successor pr ledger hq (by norm_num) (by decide) (by decide +kernel)
    apply collision (C := {4179340454199820289,11299}) pr ledger (r := 5) (by norm_num) (by decide)
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · decide +kernel
  · have h1667 : 1667 ∈ P := successor pr ledger hq (by norm_num) (by decide) (by decide +kernel)
    apply collision (C := {219055085875300925441,1667}) pr ledger (r := 139) (by norm_num) (by decide)
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · decide +kernel
  · have h101055959 : 101055959 ∈ P := successor pr ledger hq prime_101055959 (by decide) (by decide +kernel)
    have h280711 : 280711 ∈ P := successor pr ledger h101055959 prime_280711 (by decide) (by decide +kernel)
    have h35089 : 35089 ∈ P := successor pr ledger h280711 (by norm_num) (by decide) (by decide +kernel)
    apply collision (C := {12857380619375557476353,35089}) pr ledger (r := 11) (by norm_num) (by decide)
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · decide +kernel
  · have h5435519 : 5435519 ∈ P := successor pr ledger hq prime_5435519 (by decide) (by decide +kernel)
    apply collision (C := {6450752615599935361908737,5435519}) pr ledger (r := 19) (by norm_num) (by decide)
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · decide +kernel
  · apply collision (C := {188894659314785808547841}) pr ledger (r := 7) (by norm_num) (by decide)
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      subst x
      assumption
    · decide +kernel
  · apply collision (C := {256896736668108699625062401}) pr ledger (r := 11) (by norm_num) (by decide)
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      subst x
      assumption
    · decide +kernel
  · have h13 : 13 ∈ P := successor pr ledger hq (by norm_num) (by decide) (by decide +kernel)
    apply collision (C := {5241902353849032101525979137,13}) pr ledger (r := 7) (by norm_num) (by decide)
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · decide +kernel
  · have h690233 : 690233 ∈ P := successor pr ledger hq prime_690233 (by decide) (by decide +kernel)
    have h67 : 67 ∈ P := successor pr ledger h690233 (by norm_num) (by decide) (by decide +kernel)
    apply collision (C := {690233,67}) pr ledger (r := 17) (by norm_num) (by decide)
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · decide +kernel
  · have h5 : 5 ∈ P := anchors (by decide)
    have h23 : 23 ∈ P := anchors (by decide)
    have h137 : 137 ∈ P := anchors (by decide)
    have h971 : 971 ∈ P := successor pr ledger hq (by norm_num) (by decide) (by decide +kernel)
    apply collision (C := {5,23,137,9304595970494411110326649421962412033,971}) pr ledger (r := 3) (by norm_num) (by decide)
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    · decide +kernel
  · have h137 : 137 ∈ P := anchors (by decide)
    apply collision (C := {137,850705917302346158658436518579420528641}) pr ledger (r := 23) (by norm_num) (by decide)
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · decide +kernel
  · have h167 : 167 ∈ P := successor pr ledger hq (by norm_num) (by decide) (by decide +kernel)
    have h749423 : 749423 ∈ P := successor pr ledger hq prime_749423 (by decide) (by decide +kernel)
    have h13 : 13 ∈ P := successor pr ledger h749423 (by norm_num) (by decide) (by decide +kernel)
    apply collision (C := {167,13}) pr ledger (r := 7) (by norm_num) (by decide)
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · decide +kernel
  · have h427672316360953738964974188047080637010859316651583782264344449765341 : 427672316360953738964974188047080637010859316651583782264344449765341 ∈ P := successor pr ledger hq prime_427672316360953738964974188047080637010859316651583782264344449765341 (by decide) (by decide +kernel)
    apply collision (C := {100075322028463174917803960003016869060541080096470605049856601245089793,427672316360953738964974188047080637010859316651583782264344449765341}) pr ledger (r := 13) (by norm_num) (by decide)
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · decide +kernel

end OMA.FermatSmallMultiplier

namespace OMA.FermatSmallMultiplier

private theorem residue_correct (q t : ℕ) : fermatResidue q t = (2 ^ (2^t)) % q := by
  induction t with
  | zero => simp [fermatResidue]
  | succ t ih =>
    rw [fermatResidue, ih, ← Nat.mul_mod, pow_succ 2 t, pow_mul, pow_two]

set_option maxRecDepth 5000 in
private theorem interpret {k t q : ℕ} (hw : window t exceptions = true)
    (form : q = k*2^(t+2)+1) (hk : k ≤ 2048) (lo : 20 ≤ t)
    (hq : q.Prime) (three : q % 3 = 2) (cap : q < 2^258)
    (hd : q ∣ 2 ^ (2^t)+1) : q ∈ exceptions := by
  have base : 2^20 ≤ (2:ℕ)^(t+2) := Nat.pow_le_pow_right (by decide) (by omega)
  have posk : 0 < k := by
    by_contra! h
    have : k = 0 := by omega
    simp [this] at form
    exact hq.ne_one form
  have big : 199 < q := by
    have grow := Nat.mul_le_mul_right (2^(t+2)) posk
    omega
  have nf : ∀ (j : ℕ), j < q → ¬ q ∣ j.factorial := by
    intro j hj
    induction j with
    | zero => simpa using hq.not_dvd_one
    | succ j ih =>
      rw [Nat.factorial_succ, hq.dvd_mul]
      rintro (h | h)
      · exact (by omega : ¬ q ≤ j + 1) (Nat.le_of_dvd (by omega) h)
      · exact ih (by omega) h
  have g := (hq.coprime_iff_not_dvd.mpr (nf 199 big)).gcd_eq_one
  have check := List.all_eq_true.mp hw k (List.mem_range.mpr (by omega))
  have rem := Nat.mod_lt (2^(2^t)) hq.pos
  have eq : (2^(2^t)) % q + 1 = q := by
    by_contra he
    have lt : (2^(2^t)) % q + 1 < q := by omega
    have he1 := Nat.mod_eq_zero_of_dvd hd
    rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt lt] at he1
    omega
  have test : fermatResidue q t = q - 1 := by rw [residue_correct]; omega
  simp only [iterate, ← form] at check
  change q.gcd (199 : ℕ).factorial = 1 at g
  rw [show (199 : ℕ).factorial = 3943289336823952517761816069660925311475679888435866316473712666221797249817016714601521420059923119520886060694598194151288213951213185525309633124764149655567314286353816586186984944719612228107258321201270166459320656137141474266387621212037869516201606287027897843301130159520851620311758504293980894611113948118519486873600000000000000000000000000000000000000000000000 from by decide] at g
  simpa [three, Nat.not_le.mpr cap, g, test] using check

end OMA.FermatSmallMultiplier

namespace OMA.FermatSmallMultiplier

private theorem multiplier_form {q t : ℕ} (hq : q.Prime) (lo : 20 ≤ t)
    (div : q ∣ 2 ^ (2^t) + 1) : ∃ k, q = k*2^(t+2)+1 := by
  have hq2 : q ≠ 2 := by
    rintro rfl
    have odd : Odd (2 ^ (2^t) + 1) := (even_two.pow_of_ne_zero (Nat.two_pow_pos t).ne').add_one
    exact (odd.ne_two_of_dvd_nat div) rfl
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (2 < q) := ⟨lt_of_le_of_ne hq.two_le hq2.symm⟩
  have htwo : (2 : ZMod q) ^ (2^t) = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff (2 ^ (2^t) + 1) q).mpr div
  obtain ⟨j,rfl⟩ : ∃ j, t = j+2 := ⟨t-2,by omega⟩
  let x : ZMod q := 2^(2^j)
  have hx : x^4 = -1 := by simpa [x, ← pow_mul, pow_add] using htwo
  let y := x-x^3
  have hsq : y^2 = 2 := by
    dsimp [y]
    linear_combination (x^2-2)*hx
  have hy : y^(2^(j+2+1)) = -1 := by rw [pow_succ' (2:ℕ) (j+2),pow_mul,hsq,htwo]
  have hn : y ≠ 0 := by
    rintro h
    rw [h,zero_pow (pow_ne_zero _ two_ne_zero)] at hy
    exact one_ne_zero (neg_eq_zero.mp hy.symm)
  have ord : orderOf y = 2^(j+2+2) := by
    apply orderOf_eq_prime_pow
    · rw [hy]
      exact ZMod.neg_one_ne_one
    · rw [pow_succ, pow_mul, hy, neg_one_sq]
  simpa [ord, dvd_def, Nat.sub_eq_iff_eq_add hq.one_le, mul_comm] using ZMod.orderOf_dvd_card_sub_one hn

end OMA.FermatSmallMultiplier

namespace OMA.FermatSmallMultiplier

private theorem finish : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R1.H1 := by
  intro P q t pr anchors ledger hq cap three lo hi div
  obtain ⟨a, ledger⟩ := ledger
  obtain ⟨k, form⟩ := multiplier_form (pr q hq).1 lo div
  refine ⟨k, ?_, form⟩
  by_contra! small
  have bad := interpret (windows t lo hi) form small lo (pr q hq).1 three cap div
  exact exceptions_impossible pr ledger anchors hq bad

end OMA.FermatSmallMultiplier

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R1.H1 := OMA.FermatSmallMultiplier.finish
