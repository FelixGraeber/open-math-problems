import OMAStatements.S_mo_419683

/-!
# Wave-packet disproof of the unrestricted uniform kernel estimate

For Dapao Zhang's original question, https://mathoverflow.net/questions/419683.
Set d = 1, s = 1/8. Pair the truncated integral against a compactly supported
modulated wave packet. Fourier inversion gives a nonzero limit after multiplying
the pairing by a small parameter. Rescaling the spatial variable to 1 changes the
Bessel weight by a uniformly integrable remainder.

For earlier affirmative estimates in a different range of s see Sjölin and
Soria, Lemma 2.2 of https://arxiv.org/abs/1305.3114, and Rogers and Villarroya,
Lemma 2 of https://www.acadsci.fi/mathematica/Vol32/vol32pp425-435.pdf.
Those estimates cover part of the complementary range. This formal proof concerns
only the counterexample at s = 1/8 and does not assert estimates for other s.
-/

section
open Filter Topology MeasureTheory
namespace FelixSch
noncomputable section
def eighth (a : ℝ) := Real.sqrt (Real.sqrt (Real.sqrt a))

lemma eighth_pow (a : ℝ) (ha : 0 ≤ a) : eighth a ^ 8 = a := by
  unfold eighth
  rw [show (8:ℕ) = 2*2*2 by norm_num, pow_mul, pow_mul]
  simp [Real.sq_sqrt, ha]

lemma eighth_nonneg (a : ℝ) : 0 ≤ eighth a := Real.sqrt_nonneg _
lemma eighth_pos {a : ℝ} (ha : 0 < a) : 0 < eighth a := by
  exact Real.sqrt_pos.2 (Real.sqrt_pos.2 (Real.sqrt_pos.2 ha))

lemma eighth_mono {a b : ℝ} (h : a ≤ b) : eighth a ≤ eighth b :=
  Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h))

lemma eighth_pow8 {a : ℝ} (ha : 0 ≤ a) : eighth (a^8) = a := by
  apply (pow_left_inj₀ (eighth_nonneg _) ha (by norm_num : (8:ℕ)≠0)).mp
  exact eighth_pow _ (by positivity)

lemma eighth_mul {a b : ℝ} (ha : 0 ≤ a) : eighth (a*b) = eighth a * eighth b := by
  simp [eighth, Real.sqrt_mul ha, Real.sqrt_mul (Real.sqrt_nonneg _)]

def weight (b z : ℝ) := (eighth (b^24 + (1 + b^8*z)^2))⁻¹

lemma weight_dom {b : ℝ} (hb : 0<b) (hb1 : b≤1) (z : ℝ) :
    |weight b z| ≤ 2*(1+|z|) := by
  have hbase : 0 < b^24 + (1+b^8*z)^2 := by positivity
  rw [weight, abs_of_pos (inv_pos.mpr (eighth_pos hbase))]
  by_cases h : 1/2 ≤ 1+b^8*z
  · have hl : (1/2:ℝ)^8 ≤ b^24 + (1+b^8*z)^2 := by
      nlinarith [sq_nonneg (1+b^8*z-1/2), show 0 ≤ b^24 by positivity]
    have he := eighth_mono hl
    rw [eighth_pow8 (by norm_num)] at he
    calc
      _ ≤ (2:ℝ) := (inv_le_comm₀ (eighth_pos hbase) (by norm_num)).mpr (by simpa using he)
      _ ≤ _ := by linarith [abs_nonneg z]
  · have hb8 : b^8 ≤ b^3 := pow_le_pow_of_le_one hb.le hb1 (by norm_num)
    have hneg : z ≤ 0 := by
      by_contra! hz
      linarith [show 0 < b^8*z by positivity]
    have h1 : 1/2 ≤ b^8*|z| := by rw [abs_of_nonpos hneg]; linarith
    have h2 : 1/2 ≤ b^3*|z| := h1.trans (mul_le_mul_of_nonneg_right hb8 (abs_nonneg z))
    have he := eighth_mono (show (b^3)^8 ≤ b^24 + (1+b^8*z)^2 by
      rw [←pow_mul]; exact le_add_of_nonneg_right (sq_nonneg _))
    rw [eighth_pow8 (by positivity)] at he
    calc
      _ ≤ (b^3)⁻¹ := inv_anti₀ (by positivity) he
      _ ≤ 2 * |z| := (inv_le_iff_one_le_mul₀ (by positivity)).mpr (by linarith)
      _ ≤ _ := by linarith

lemma weight_lim (z : ℝ) : Tendsto (fun b => weight b z) (𝓝 0) (𝓝 1) := by
  have h : ContinuousAt (fun b : ℝ => weight b z) 0 := by
    unfold weight eighth
    fun_prop (disch := norm_num)
  simpa [weight,eighth] using h.tendsto

lemma weight_orig {b : ℝ} (hb : 0<b) (z : ℝ) :
    weight b z = b⁻¹^3 * (eighth (1 + (b⁻¹^12 + b⁻¹^4*z)^2))⁻¹ := by
  have hid : b^24 + (1+b^8*z)^2 = (b^3)^8 * (1+(b⁻¹^12+b⁻¹^4*z)^2) := by
    field_simp
  rw [weight, hid, eighth_mul (by positivity), eighth_pow8 (by positivity)]
  simp [mul_comm]

end
end FelixSch
end

section
open Filter Topology MeasureTheory Real FourierTransform
open scoped SchwartzMap
namespace FelixSch
noncomputable section
def osc (r : ℝ) : ℂ := Complex.exp ((r:ℂ)*Complex.I)
lemma osc_cont : Continuous osc := by unfold osc; fun_prop
@[simp] lemma osc_norm (r:ℝ) : ‖osc r‖=1 := by simp [osc,Complex.norm_exp]
lemma osc_add (a b:ℝ) : osc (a+b)=osc a*osc b := by simp [osc,add_mul,Complex.exp_add]
def kern (f : ℝ → ℂ) (w v : ℝ) :=
  ∫ x : ℝ, osc (2*π*v*x-w*x^2) * f x
def packet (ψ f : ℝ → ℂ) (R K w : ℝ) :=
  ∫ u : ℝ, (ψ u * osc (-2*π*R*u/K)) * kern f w (1+u/K)
lemma packet_fourier (ψ : 𝓢(ℝ,ℂ)) (f : ℝ → ℂ) (hf : Continuous f)
    (hfi : Integrable f) (R K w : ℝ) :
    packet ψ f R K w = ∫ x : ℝ, (osc (2*π*x-w*x^2) * f x) *
      (𝓕 ψ) ((R-x)/K) := by
  let G := fun (u x : ℝ) => (ψ u * osc (-2*π*R*u/K)) * (osc (2*π*(1+u/K)*x-w*x^2) * f x)
  have hg : Integrable (Function.uncurry G) (volume.prod volume) := by
    apply (ψ.integrable.norm.mul_prod hfi.norm).mono'
    · apply Continuous.aestronglyMeasurable
      dsimp [Function.uncurry,G]
      fun_prop [osc]
    · filter_upwards with p
      simp [G,Function.uncurry]
  calc
    _ = ∫ u, ∫ x, G u x := by simp [packet,kern,G,integral_const_mul]
    _ = ∫ x, ∫ u, G u x := integral_integral_swap hg
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with u
      change _ = _ * (osc (-2*π*u*((R-x)/K)) * ψ u)
      dsimp [G]
      have hid : osc (-2*π*R*u/K) * osc (2*π*(1+u/K)*x-w*x^2) =
          osc (2*π*x-w*x^2) * osc (-2*π*u*((R-x)/K)) := by
        rw [← osc_add,← osc_add]
        congr 1
        ring
      linear_combination ψ u * f x * hid

def amp (η : ℝ → ℂ) (N x : ℝ) := η (x/N) * ((eighth (1+x^2))⁻¹ : ℝ)
lemma eighth_cont : Continuous eighth := by unfold eighth; fun_prop
lemma amp_cont (η : 𝓢(ℝ,ℂ)) (N : ℝ) : Continuous (amp η N) := by
  unfold amp
  have hn (x : ℝ) : eighth (1+x^2) ≠ 0 := (eighth_pos (by positivity)).ne'
  fun_prop (disch := exact hn) [eighth]
lemma amp_int (η : 𝓢(ℝ,ℂ)) {N : ℝ} (hN : N ≠ 0) : Integrable (amp η N) := by
  have hi : Integrable (fun x : ℝ => ‖η (x/N)‖) := by
    simpa [div_eq_mul_inv,mul_comm] using (η.integrable.comp_mul_left' (inv_ne_zero hN)).norm
  apply hi.mono' (amp_cont η N).aestronglyMeasurable
  filter_upwards with x
  have he := eighth_mono (show (1:ℝ)^8 ≤ 1+x^2 by nlinarith [sq_nonneg x])
  rw [eighth_pow8 (by norm_num)] at he
  have he' : 0 ≤ (eighth (1+x^2))⁻¹ := inv_nonneg.2 (eighth_nonneg _)
  simp only [amp,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he']
  exact mul_le_of_le_one_right (norm_nonneg _) ((inv_le_one₀ (eighth_pos (by positivity))).mpr he)

def core (η ψ : 𝓢(ℝ,ℂ)) (b z : ℝ) : ℂ :=
  osc (-π*b^4*z^2) * η ((1-b^8*z)/2) * (weight b (-z) : ℂ) * (𝓕 ψ) z

lemma packet_scaled (η ψ : 𝓢(ℝ,ℂ)) {b : ℝ} (hb : 0<b) :
    (b:ℂ) * packet ψ (amp η (2*b⁻¹^12)) (b⁻¹^12) (b⁻¹^4) (π*b^12) =
    osc (π*b⁻¹^12) * ∫ z, core η ψ b z := by
  let R := b⁻¹^12
  let K := b⁻¹^4
  let g := fun (x : ℝ) => (osc (2*π*x-π*b^12*x^2) * amp η (2*R) x) * (𝓕 ψ) ((R-x)/K)
  rw [packet_fourier ψ _ (amp_cont η _) (amp_int η (by positivity))]
  change (b:ℂ) * (∫ x, g x) = _
  have hs : (∫ z : ℝ, g (R + (-K)*z)) = (b^4 : ℂ) * ∫ x, g x := by
    rw [Measure.integral_comp_mul_left (fun x => g (R+x)), integral_add_left_eq_self g R]
    simp [K, abs_of_pos hb,Complex.real_smul]
  have hz (z : ℝ) : (b⁻¹^3 : ℂ) * g (R + (-K)*z) = osc (π*R) * core η ψ b z := by
    have h1 : (R-(R+(-K)*z))/K = z := by dsimp [K]; field_simp; ring
    have h2 : (R+(-K)*z)/(2*R)=(1-b^8*z)/2 := by dsimp [K,R]; field_simp; ring
    have h3 : 2*π*(R+(-K)*z)-π*b^12*(R+(-K)*z)^2 = π*R + (-π*b^4*z^2) := by
      dsimp [R,K]; field_simp; ring
    simp only [g,amp,h1,h2,h3,osc_add,core,weight_orig hb]
    push_cast
    simp only [R,K,neg_mul,mul_neg]
    ring
  calc
    _ = (b⁻¹^3 : ℂ) * (b^4 : ℂ) * (∫ x, g x) := by
      congr 1
      push_cast
      field_simp
    _ = (b⁻¹^3 : ℂ) * ∫ z, g (R+(-K)*z) := by rw [hs, mul_assoc]
    _ = _ := by rw [←integral_const_mul,←integral_const_mul]; exact integral_congr_ae (.of_forall hz)
end
end FelixSch
end

section
open Filter Topology MeasureTheory Real FourierTransform
open scoped SchwartzMap
namespace FelixSch
noncomputable section

lemma core_limit (η ψ : 𝓢(ℝ,ℂ)) (hη : ∀ x, ‖η x‖ ≤ 1) (hhalf : η (1/2)=1) :
    Tendsto (fun b => ∫ z, core η ψ b z) (𝓝[>] 0) (𝓝 (ψ 0)) := by
  have hinv : ∫ z, (𝓕 ψ) z = ψ 0 := by
    have h := congrArg (fun f : 𝓢(ℝ,ℂ) => f 0) (FourierTransform.fourierInv_fourier_eq (F:=𝓢(ℝ,ℂ)) ψ)
    change (𝓕⁻ (𝓕 ψ) : 𝓢(ℝ,ℂ)) 0 = ψ 0 at h
    rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq'] at h
    simpa using h
  rw [←hinv]
  let L := fun z : ℝ => 2*(1+|z|)*‖(𝓕 ψ) z‖
  apply tendsto_integral_filter_of_dominated_convergence L
  · filter_upwards [self_mem_nhdsWithin (a:=0) (s:=Set.Ioi 0)] with b hb
    have hh (z : ℝ) : eighth (b^24+(1+b^8*(-z))^2) ≠ 0 :=
      (eighth_pos (add_pos_of_pos_of_nonneg (pow_pos hb 24) (sq_nonneg _))).ne'
    apply Continuous.aestronglyMeasurable
    unfold core weight
    fun_prop (disch := exact hh) [osc,eighth]
  · filter_upwards [self_mem_nhdsWithin (a:=0) (s:=Set.Ioi 0),
        (eventually_le_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with b hb hb1
    filter_upwards with z
    simp only [core,norm_mul,osc_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,L]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hh := weight_dom hb hb1 (-z)
    rw [abs_neg] at hh
    exact (mul_le_mul_of_nonneg_right (hη _) (abs_nonneg _)).trans (by simpa using hh)
  · have h1 := (𝓕 ψ).integrable_pow_mul volume 1
    have hi := ((𝓕 ψ).integrable.norm.add h1).const_mul 2
    have hd : L = fun x : ℝ => 2*(‖(𝓕 ψ) x‖ + ‖x‖ ^ 1*‖(𝓕 ψ) x‖) := by
      funext x
      simp [L,Real.norm_eq_abs]; ring
    rw [hd]; exact hi
  · filter_upwards with z
    have w0 : weight 0 (-z) = 1 := by simp [weight,eighth]
    have hw : ContinuousAt (fun b => weight b (-z)) 0 := by
      change Tendsto _ _ (𝓝 (weight 0 (-z)))
      rw [w0]; exact weight_lim (-z)
    have hc : ContinuousAt (fun b => core η ψ b z) 0 := by
      unfold core
      fun_prop [osc]
    have hh : η (2:ℝ)⁻¹=1 := by simpa using hhalf
    simpa [core,weight,eighth,osc,hh] using hc.continuousWithinAt.tendsto

lemma packet_bounded (ψ f : ℝ → ℂ) (hi : Integrable ψ) (hs : ∀ u, 2 < |u| → ψ u=0)
    {K R w C : ℝ} (hK : 4 ≤ K) (_hC : 0 ≤ C)
    (hbound : ∀ v ∈ Set.Icc (1/2:ℝ) 2, ‖kern f w v‖ ≤ C) :
    ‖packet ψ f R K w‖ ≤ C * ∫ u, ‖ψ u‖ := by
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hi.norm.const_mul _)
  filter_upwards with u
  by_cases hu : 2 < |u|
  · simp [hs u hu]
  · have hab := abs_le.mp (le_of_not_gt hu)
    have hk : 0<K := by linarith
    have hv : 1+u/K ∈ Set.Icc (1/2:ℝ) 2 := by
      constructor <;> field_simp <;> linarith [hab.1,hab.2]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (hbound _ hv) (norm_nonneg (ψ u))

lemma unbounded (η : 𝓢(ℝ,ℂ)) (hη : ∀ x, ‖η x‖ ≤ 1)
    (hhalf : η (1/2)=1) (h0 : η 0=1) (hs : ∀ u, 2 < |u| → η u=0) (N₀ C : ℝ) :
    ∃ N w v : ℝ, N₀ ≤ N ∧ |w| ≤ 1/4 ∧ v∈Set.Icc (1/2:ℝ) 2 ∧
        C < ‖kern (amp η N) w v‖ := by
  by_contra! hn
  let J := fun b : ℝ => ∫ z, core η η b z
  have hJ : Tendsto (fun b => ‖J b‖) (𝓝[>] 0) (𝓝 1) := by
    simpa [J,h0] using (core_limit η η hη hhalf).norm
  have hk : Tendsto (fun b : ℝ => b⁻¹^4) (𝓝[>] 0) atTop :=
    (tendsto_pow_atTop (by norm_num : (4:ℕ) ≠ 0)).comp tendsto_inv_nhdsGT_zero
  have hN : Tendsto (fun b : ℝ => 2*b⁻¹^12) (𝓝[>] 0) atTop :=
    ((tendsto_pow_atTop (by norm_num : (12:ℕ) ≠ 0)).comp
      tendsto_inv_nhdsGT_zero).const_mul_atTop (by norm_num)
  have hw : ∀ᶠ b : ℝ in 𝓝[>] 0, |π*b^12|≤1/4 := by
    have hl : ContinuousAt (fun b : ℝ => |π*b^12|) 0 := by fun_prop
    exact (hl.continuousWithinAt.tendsto.eventually_le_const (by norm_num : |π*(0:ℝ)^12|<1/4))
  let M := max C 0 * ∫ u, ‖η u‖
  have hlim : Tendsto (fun b : ℝ => b*M) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_id.mul continuous_const).continuousAt (x:=0)
      (f:=fun b:ℝ => b*M)).continuousWithinAt.tendsto
  have he : ∀ᶠ b : ℝ in 𝓝[>] 0, ‖J b‖ ≤ b*M := by
    filter_upwards [self_mem_nhdsWithin (a:=0) (s:=Set.Ioi 0), hk.eventually_ge_atTop 4,
      hN.eventually_ge_atTop N₀,hw] with b hb hk' hN' hw'
    change 0<b at hb
    have h := congrArg norm (packet_scaled η η hb)
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb,osc_norm,one_mul] at h
    change ‖∫ z, core η η b z‖ ≤ _
    rw [← h]
    apply mul_le_mul_of_nonneg_left _ hb.le
    apply packet_bounded _ _ η.integrable hs hk' (le_max_right _ _)
    intro v hv
    exact (hn _ _ _ hN' hw' hv).trans (le_max_left _ _)
  exact (by norm_num : ¬(1:ℝ)≤0) (le_of_tendsto_of_tendsto hJ hlim he)
end
end FelixSch
end

section
open Filter Topology MeasureTheory Real FourierTransform
open scoped SchwartzMap
namespace FelixSch
noncomputable section

lemma powers_diff {A B : ℝ} (hA : 0≤A) (hB : 0≤B) :
    |B-A| * A^7 ≤ |B^8-A^8| := by
  let S := B^7+B^6*A+B^5*A^2+B^4*A^3+B^3*A^4+B^2*A^5+B*A^6+A^7
  have hid : B^8-A^8=(B-A)*S := by dsimp [S]; ring
  have hS : A^7≤ S := by dsimp [S]; apply le_add_of_nonneg_left; positivity
  rw [hid,abs_mul,abs_of_nonneg ((pow_nonneg hA 7).trans hS)]
  gcongr

lemma damp_diff (x v : ℝ) (hv : v∈Set.Icc (1/2:ℝ) 2) :
    |(eighth (v^2+x^2))⁻¹ - (eighth (1+x^2))⁻¹| ≤ 12*(1+x^2)⁻¹ := by
  rcases hv with ⟨hl,hr⟩
  let A := eighth (v^2+x^2)
  let B := eighth (1+x^2)
  have hv' : 0 < v := by linarith
  have hA : 0<A := eighth_pos (by positivity)
  have hB : 0<B := eighth_pos (by positivity)
  have h1B : 1≤ B := by
    simpa [B,eighth] using eighth_mono (show 1≤1+x^2 by linarith [sq_nonneg x])
  have hA8 : A^8 = v^2+x^2 := eighth_pow _ (by positivity)
  have hB8 : B^8 = 1+x^2 := eighth_pow _ (by positivity)
  have hpow := powers_diff hA.le hB.le
  rw [hA8,hB8] at hpow
  have hab : |1+x^2-(v^2+x^2)| ≤ 3 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg v, mul_nonneg hv'.le (sub_nonneg.mpr hr),
      mul_nonneg (sub_nonneg.mpr hr) (show 0≤2+v by linarith)]
  have hbase : 1+x^2 ≤ 4*A^8 := by rw [hA8]; nlinarith [sq_nonneg (v-1/2),sq_nonneg x]
  change |A⁻¹-B⁻¹| ≤ _
  rw [inv_sub_inv hA.ne' hB.ne',abs_div,abs_of_pos (mul_pos hA hB)]
  apply (div_le_iff₀ (mul_pos hA hB)).mpr
  rw [←div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  calc
    _ ≤ |B-A| * (4*A^8) := by gcongr
    _ = (|B-A| * A^7)*4*A := by ring
    _ ≤ 3*4*A := by gcongr; exact hpow.trans hab
    _ ≤ 12*(A*B) := by nlinarith [mul_nonneg hA.le (sub_nonneg.mpr h1B)]

def remainder (η : ℝ → ℂ) (N w v x : ℝ) :=
  (osc (2*π*x-w*x^2) * η (x/N)) *
       (((eighth (v^2+x^2))⁻¹ - (eighth (1+x^2))⁻¹ : ℝ) : ℂ)

lemma rem_int (η : 𝓢(ℝ,ℂ)) (hη : ∀ x, ‖η x‖≤1) (N w v : ℝ)
    (hv : v∈Set.Icc (1/2:ℝ) 2) :
    Integrable (remainder η N w v) ∧
      ‖∫ x, remainder η N w v x‖ ≤ ∫ x:ℝ, 12*(1+x^2)⁻¹ := by
  have hi := integrable_inv_one_add_sq.const_mul (12:ℝ)
  have hp : 0<v := by linarith [hv.1]
  have hn (x : ℝ) : eighth (v^2+x^2) ≠ 0 := (eighth_pos (by positivity)).ne'
  have hn' (x : ℝ) : eighth (1+x^2) ≠ 0 := (eighth_pos (by positivity)).ne'
  have hc : Continuous (remainder η N w v) := by unfold remainder; fun_prop (disch := first | exact hn | exact hn') [osc,eighth]
  have hd (x : ℝ) : ‖remainder η N w v x‖ ≤ 12*(1+x^2)⁻¹ := by
    simp only [remainder,norm_mul,osc_norm,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (hη _) (abs_nonneg _)).trans (by simpa using damp_diff x v hv)
  exact ⟨hi.mono' hc.aestronglyMeasurable (.of_forall hd), norm_integral_le_of_norm_le hi (.of_forall hd)⟩

lemma scaled_kernel (η : 𝓢(ℝ,ℂ)) (hη : ∀ x, ‖η x‖ ≤ 1) (N w v : ℝ)
    (hN : 0<N) (hv : v∈Set.Icc (1/2:ℝ) 2) :
    (v:ℂ) * kern (amp η N) w v = (eighth (v^2) : ℂ) *
      (kern (amp η (v*N)) (w/v^2) 1 + ∫ x, remainder η (v*N) (w/v^2) v x) := by
  have hp : 0<v := by linarith [hv.1]
  let f := fun x : ℝ => osc (2*π*v*x-w*x^2) * amp η N x
  let g := fun x : ℝ => osc (2*π*1*x-(w/v^2)*x^2) * amp η (v*N) x
  have hgi : Integrable g := by
    apply (amp_int η (mul_pos hp hN).ne').norm.mono'
    · apply Continuous.aestronglyMeasurable
      dsimp [g]; exact (osc_cont.comp (by fun_prop)).mul (amp_cont η _)
    · filter_upwards with x; simp [g]
  have hs : (∫ x, f (v⁻¹*x)) = (v:ℂ)*∫ x, f x := by
    rw [Measure.integral_comp_inv_mul_left, abs_of_pos hp,Complex.real_smul]
  change _ * (∫ x, f x) = _ * ((∫ x, g x) + _)
  rw [←hs,←integral_add hgi (rem_int η hη _ _ _ hv).1,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have h1 : 2*π*v*(v⁻¹*x)-w*(v⁻¹*x)^2=2*π*x-(w/v^2)*x^2 := by field_simp
  have h2 : v⁻¹*x/N = x/(v*N) := by field_simp
  have h3 : eighth (v^2+x^2) = eighth (v^2)*eighth (1+(v⁻¹*x)^2) := by
    rw [←eighth_mul (sq_nonneg _)]
    congr 1; field_simp
  have h4 : (eighth (1+(v⁻¹*x)^2))⁻¹ = eighth (v^2)*(eighth (v^2+x^2))⁻¹ := by
    rw [h3,mul_inv_rev,←mul_assoc,mul_comm (eighth _),mul_assoc,
        mul_inv_cancel₀ (eighth_pos (sq_pos_of_pos hp)).ne',mul_one]
  simp only [f,g,amp,remainder,h1,h2,h4,mul_one]
  push_cast; ring

lemma fixed_unbounded (η : 𝓢(ℝ,ℂ)) (hη : ∀ x, ‖η x‖ ≤ 1)
    (hhalf : η (1/2)=1) (h0 : η 0=1) (hs : ∀ u, 2 < |u| → η u=0) (N₀ C : ℝ) :
    ∃ N w : ℝ, N₀ ≤ N ∧ |w| ≤ 1 ∧ C < ‖kern (amp η N) w 1‖ := by
  let D := ∫ x:ℝ, 12*(1+x^2)⁻¹
  have hD : 0≤D := integral_nonneg (fun x=>by positivity)
  let M := max C 0 + D
  have hM : 0≤M := add_nonneg (le_max_right _ _) hD
  obtain ⟨N,w,v,hN,hw,hv,h⟩ := unbounded η hη hhalf h0 hs (2*(max N₀ 1)) (4*M)
  have hn : 0<N := by linarith [le_max_right N₀ 1]
  have hp : 0<v := by linarith [hv.1]
  refine ⟨v*N,w/v^2,?_,?_,?_⟩
  · nlinarith [hv.1,le_max_left N₀ 1,mul_nonneg (sub_nonneg.mpr hv.1) hn.le]
  · rw [abs_div,abs_of_pos (sq_pos_of_pos hp),div_le_iff₀ (sq_pos_of_pos hp)]
    nlinarith [hv.1,sq_nonneg (v-1/2)]
  · by_contra! hC
    have hz := congrArg norm (scaled_kernel η hη N w v hn hv)
    have he : eighth (v^2) ≤ 2 := by
      have h' := eighth_mono (show v^2 ≤ (2:ℝ)^8 by nlinarith [hv.2, mul_nonneg (sub_nonneg.mpr hv.2) (show 0≤2+v by linarith)])
      rwa [eighth_pow8 (by norm_num)] at h'
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,abs_of_nonneg (eighth_nonneg _)] at hz
    have hr := (rem_int η hη (v*N) (w/v^2) v hv).2
    have ht := norm_add_le (kern (amp η (v*N)) (w/v^2) 1) (∫ x, remainder η (v*N) (w/v^2) v x)
    have hu : ‖kern (amp η (v*N)) (w/v^2) 1 + ∫ x, remainder η (v*N) (w/v^2) v x‖ ≤ M :=
      ht.trans (add_le_add (hC.trans (le_max_left _ _)) hr)
    have hf := mul_le_mul he hu (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
    have hv2 := mul_le_mul_of_nonneg_right hv.1 (norm_nonneg (kern (amp η N) w v))
    linarith
end
end FelixSch
end

section
open MeasureTheory Real
open scoped SchwartzMap ContDiff
namespace FelixSch
noncomputable section
lemma eighth_rpow {x : ℝ} (hx : 0≤x) : eighth x = x ^ (1/8 : ℝ) := by
  simp only [eighth, Real.sqrt_eq_rpow, ←Real.rpow_mul hx]
  norm_num

theorem source_disproof (η : ℝ → ℝ) (hd : ContDiff ℝ ∞ η)
    (hr : ∀ x, η x ∈ Set.Icc (0:ℝ) 1) (hi : ∀ x, |x| ≤ 1 → η x=1)
    (ho : ∀ x, 2 ≤ |x| → η x=0) (N₀ C : ℝ) :
    ∃ N w : ℝ, max 1 N₀ ≤ N ∧ |w| ≤ 1 ∧ C < ‖∫ ξ : ℝ,
        Complex.exp (((2*π*ξ-w*ξ^2 : ℝ) : ℂ)*Complex.I) *
        (η (ξ/N) : ℂ) / (((1+ξ^2)^(1/8 : ℝ) : ℝ) : ℂ)‖ := by
  let f := fun x : ℝ => (η x : ℂ)
  have hs : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (α:=ℝ) (a:=-2) (b:=2))
    intro x hx
    change (η x : ℂ) ≠ 0 at hx
    apply abs_le.mp
    by_contra! hn
    simp [ho x hn.le] at hx
  have hd' : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hd
  let φ := hs.toSchwartzMap hd'
  have he (x:ℝ) : φ x = (η x:ℂ) := rfl
  have hb (x:ℝ) : ‖φ x‖ ≤ 1 := by simpa [he,abs_of_nonneg (hr x).1] using (hr x).2
  have hu (x:ℝ) (hx : |x| ≤ 1) : φ x = 1 := by simp [he,hi x hx]
  have hz (x:ℝ) (hx : 2 < |x|) : φ x=0 := by simp [he,ho x hx.le]
  obtain ⟨N,w,hN,hw,hv⟩ := fixed_unbounded φ hb (hu _ (by norm_num)) (hu _ (by norm_num)) hz (max 1 N₀) C
  refine ⟨N,w,hN,hw,?_⟩
  convert hv using 2
  apply integral_congr_ae
  filter_upwards with ξ
  simp [amp,osc,he,eighth_rpow (x:=1+ξ^2) (by positivity),div_eq_mul_inv,mul_assoc]
end
end FelixSch

theorem OMA.solution : type_of% @OMA.S_mo_419683.main := FelixSch.source_disproof
end
