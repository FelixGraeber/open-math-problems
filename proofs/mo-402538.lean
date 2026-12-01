import OMAStatements.S_mo_402538

/-! Proof of the rank-uniform estimates for uniform samples. The source idea for the early regime is due to fedja. The kernel proof below includes the finite occupancy estimate, transfer from Lebesgue measure, both tail bounds, and integration to obtain the mean. -/

section
open OMA.S_mo_402538
open MeasureTheory Set ProbabilityTheory
open scoped unitInterval ENNReal

namespace FelixGreedy






def Close (r : ℝ) (x y : Square) : Prop :=
  ∀ j, |(x j : ℝ) - (y j : ℝ)| ≤ r

theorem close_of_dist {r : ℝ} {x y : Square} (h : dist (embed x) (embed y) ≤ r) :
    Close r x y := fun j => (PiLp.dist_apply_le (embed x) (embed y) j).trans h

theorem close_meas (r : ℝ) : MeasurableSet {p : Square × Square | Close r p.1 p.2} := by
  change MeasurableSet {p : Square × Square | ∀ j, |((p.1 j : I) : ℝ) - (p.2 j : ℝ)| ≤ r}
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  apply measurableSet_le _ measurable_const
  fun_prop

theorem small_interval (x : ℝ) (r : ℝ) :
    (volume : Measure I) {y | |x - (y:ℝ)| ≤ r} ≤ ENNReal.ofReal (2*r) := by
  rw [unitInterval.volume_apply]
  calc
    _ ≤ volume (Icc (x-r) (x+r)) := measure_mono (by
      rintro _ ⟨y,hy,rfl⟩
      change |x - (y:ℝ)| ≤ r at hy
      rw [abs_le] at hy
      exact ⟨by linarith, by linarith⟩)
    _ = _ := by rw [Real.volume_Icc]; congr 1; ring

theorem point_box (x : Square) (r : ℝ) :
    (volume : Measure Square) {y | Close r x y} ≤ (ENNReal.ofReal (2*r))^2 := by
  have h : {y | Close r x y} = Set.univ.pi
      (fun j : Fin 2 => {y : I | |(x j : ℝ) - (y:ℝ)| ≤ r}) := by ext; simp [Close]
  rw [h, volume_pi, Measure.pi_pi, Fin.prod_univ_two, sq]
  exact mul_le_mul' (small_interval ..) (small_interval ..)

theorem pair_box {n : ℕ} (u v : Fin n) (huv : u ≠ v) (r : ℝ) :
    (volume : Measure (Sample n)) {ω | Close r (ω u) (ω v)} ≤ (ENNReal.ofReal (2*r))^2 := by
  have hi : iIndepFun (fun i (ω : Sample n) => ω i) volume :=
    iIndepFun_pi (μ := fun _ : Fin n => (volume : Measure Square))
      (X := fun _ x => x) (fun _ => aemeasurable_id)
  let F : Sample n → Square × Square := fun ω => (ω u, ω v)
  have hf : Measurable F := (measurable_pi_apply u).prodMk (measurable_pi_apply v)
  have hp : MeasurePreserving F volume ((volume : Measure Square).prod volume) := by
    refine ⟨hf, ?_⟩
    exact ((hi.indepFun huv).map_prod_eq_prod_map_map
      (measurable_pi_apply u).aemeasurable (measurable_pi_apply v).aemeasurable).trans
      (congrArg₂ Measure.prod ((measurePreserving_eval (fun _ => volume) u).map_eq)
        ((measurePreserving_eval (fun _ => volume) v).map_eq))
  change volume (F ⁻¹' {p : Square × Square | Close r p.1 p.2}) ≤ _
  rw [hp.measure_preimage (close_meas r).nullMeasurableSet, Measure.prod_apply (close_meas r)]
  calc
    _ ≤ ∫⁻ _ : Square, (ENNReal.ofReal (2*r))^2 := lintegral_mono (fun x => point_box x r)
    _ = _ := by simp

end FelixGreedy
end

section
open OMA.S_mo_402538
open Finset

namespace FelixGreedy

noncomputable section

variable {n : ℕ} [NeZero n]







theorem maximizers_nonempty (ω : Sample n) (S : Finset (Fin n)) :
    (maximizers ω S).Nonempty := by
  obtain ⟨i,hi,he⟩ := univ.exists_mem_eq_sup' univ_nonempty (nearest ω S)
  exact ⟨i,mem_filter.mpr ⟨hi,he.symm⟩⟩







theorem nearest_farthest (ω : Sample n) (S : Finset (Fin n)) :
    nearest ω S (farthest ω S) = coverRadius ω S := by
  have hm := maximizers_nonempty ω S
  suffices h : farthest ω S ∈ maximizers ω S from (mem_filter.mp h).2
  change pickNew S (maximizers ω S) ∈ maximizers ω S
  by_cases h : (maximizers ω S \ S).Nonempty
  · rw [pickNew,if_pos h,firstIndex,dif_pos h]
    exact (mem_sdiff.mp (Finset.min'_mem _ _)).1
  · rw [pickNew,if_neg h,firstIndex,dif_pos hm]
    exact Finset.min'_mem _ _

theorem nearest_le (ω : Sample n) (S : Finset (Fin n)) (j : Fin n) :
    nearest ω S j ≤ coverRadius ω S := le_sup' (f := nearest ω S) (mem_univ j)

omit [NeZero n] in
theorem nearest_le_dist (ω : Sample n) {S : Finset (Fin n)} {u : Fin n} (hu : u∈S) (j : Fin n) :
    nearest ω S j ≤ dist (embed (ω j)) (embed (ω u)) := by
  rw [nearest, dif_pos ⟨u,hu⟩]
  exact inf'_le _ hu

omit [NeZero n] in
theorem attain_nearest (ω : Sample n) {S : Finset (Fin n)} (hS : S.Nonempty) (j : Fin n) :
    ∃ u ∈ S, nearest ω S j = dist (embed (ω j)) (embed (ω u)) := by
  rw [nearest, dif_pos hS]
  exact S.exists_mem_eq_inf' hS _

theorem radius_decreases (ω : Sample n) {S T : Finset (Fin n)} (hs : S.Nonempty)
    (hst : S ⊆ T) : coverRadius ω T ≤ coverRadius ω S := by
  apply sup'_le
  intro j _
  obtain ⟨u,hu,h⟩ := attain_nearest ω hs j
  exact (nearest_le_dist ω (hst hu) j).trans (h ▸ nearest_le ω S j)






theorem selected_nonempty (ω : Sample n) (m : ℕ) : (selected ω m).Nonempty := by
  cases m <;> simp [selected]

theorem selected_size (ω : Sample n) (m : ℕ) : (selected ω m).card ≤ m+1 := by
  induction m with
  | zero => simp [selected]
  | succ m ih => exact (card_insert_le ..).trans (Nat.add_le_add_right ih 1)

theorem R_decrease (ω : Sample n) (m : ℕ) : R ω (m+1) ≤ R ω m :=
  radius_decreases ω (selected_nonempty ω m) (subset_insert ..)

theorem R_cover (ω : Sample n) (m : ℕ) (j : Fin n) :
    ∃ u ∈ selected ω m, dist (embed (ω j)) (embed (ω u)) ≤ R ω m := by
  obtain ⟨u,hu,h⟩ := attain_nearest ω (selected_nonempty ω m) j
  exact ⟨u,hu,h ▸ nearest_le ω _ j⟩

theorem R_packing (ω : Sample n) (m : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (hR : r < R ω m) :
    (selected ω (m+1)).card = m+2 ∧
      ∀ u∈selected ω (m+1), ∀ v∈selected ω (m+1), u≠v →
        r < dist (embed (ω u)) (embed (ω v)) := by
  have H (k : ℕ) (hk : r < R ω k) : (selected ω k).card = k+1 ∧
      ∀ u∈selected ω k, ∀ v∈selected ω k, u≠v →
        r < dist (embed (ω u)) (embed (ω v)) := by
    induction k with
    | zero => simp [selected]
    | succ k ih =>
      have hrk := hk.trans_le (R_decrease ω k)
      obtain ⟨hc,hsep⟩ := ih hrk
      let f := farthest ω (selected ω k)
      have hfar (u) (hu : u∈selected ω k) : r < dist (embed (ω f)) (embed (ω u)) :=
        hrk.trans_le ((nearest_farthest ω (selected ω k)).symm.le.trans (nearest_le_dist ω hu f))
      have hnot : f ∉ selected ω k := fun hf => by simpa using hr.trans_lt (hfar _ hf)
      change (insert f (selected ω k)).card = _ ∧ _
      rw [card_insert_of_notMem hnot, hc]
      refine ⟨rfl, ?_⟩
      intro u hu v hv huv
      rcases mem_insert.mp hu with rfl|hu <;> rcases mem_insert.mp hv with rfl|hv
      · exact (huv rfl).elim
      · exact hfar _ hv
      · simpa [dist_comm] using hfar _ hu
      · exact hsep _ hu _ hv huv
  obtain ⟨hc,hsep⟩ := H m hR
  let f := farthest ω (selected ω m)
  have hfar (u) (hu : u∈selected ω m) : r < dist (embed (ω f)) (embed (ω u)) :=
    hR.trans_le ((nearest_farthest ω (selected ω m)).symm.le.trans (nearest_le_dist ω hu f))
  have hnot : f ∉ selected ω m := fun hf => by simpa using hr.trans_lt (hfar _ hf)
  change (insert f (selected ω m)).card = _ ∧ _
  rw [card_insert_of_notMem hnot, hc]
  refine ⟨rfl, ?_⟩
  intro u hu v hv huv
  rcases mem_insert.mp hu with rfl|hu <;> rcases mem_insert.mp hv with rfl|hv
  · exact (huv rfl).elim
  · exact hfar _ hv
  · simpa [dist_comm] using hfar _ hu
  · exact hsep _ hu _ hv huv

end
end FelixGreedy
end

section
open OMA.S_mo_402538
open MeasureTheory Set
open scoped unitInterval ENNReal

namespace FelixGreedy

noncomputable section

variable (m : ℕ) [NeZero m]

def strip (x : I) : Fin m :=
  ⟨min ⌊(m : ℝ) * x⌋₊ (m-1), (min_le_right ..).trans_lt (by have := NeZero.pos m; omega)⟩

theorem strip_meas : Measurable (strip m) := by
  let g (k : ℕ) : Fin m := ⟨min k (m-1), (min_le_right ..).trans_lt (by have := NeZero.pos m; omega)⟩
  exact (measurable_of_countable g).comp (show Measurable (fun x : I => ⌊(m:ℝ)*x⌋₊) by fun_prop)

theorem strip_bounds (x : I) : ((strip m x).val : ℝ) ≤ m * (x:ℝ) ∧
    m * (x:ℝ) ≤ (strip m x).val + 1 := by
  have hm : 1 ≤ m := NeZero.pos m
  have hmx : 0 ≤ (m:ℝ) * x := mul_nonneg (by positivity) x.property.1
  unfold strip
  dsimp only
  constructor
  · exact (Nat.cast_le.mpr (min_le_left ..)).trans (Nat.floor_le hmx)
  · rcases le_total ⌊(m:ℝ)*x⌋₊ (m-1) with hl|hr
    · rw [min_eq_left hl]; exact (Nat.lt_floor_add_one _).le
    · rw [min_eq_right hr, Nat.cast_sub hm, Nat.cast_one]
      nlinarith [mul_le_mul_of_nonneg_left x.property.2 (Nat.cast_nonneg m : 0≤(m:ℝ))]

private def endpoint (i : ℕ) (hi : i ≤ m) : I :=
  ⟨(i : ℝ)/m, div_nonneg (by positivity) (by positivity),
    (div_le_one (by exact_mod_cast NeZero.pos m)).mpr (by exact_mod_cast hi)⟩

theorem strip_preserves :
    MeasurePreserving (strip m) volume (PMF.uniformOfFintype (Fin m)).toMeasure := by
  classical
  refine ⟨strip_meas m, Measure.ext_of_singleton fun j => ?_⟩
  rw [Measure.map_apply (strip_meas m) (measurableSet_singleton _)]
  let lo := endpoint m j j.isLt.le
  let hi := endpoint m (j+1) j.isLt
  have hm : (0:ℝ) < m := by exact_mod_cast NeZero.pos m
  have he : (strip m ⁻¹' ({j} : Set (Fin m))) =ᵐ[volume] Ico lo hi := by
    have ha : ∀ᵐ x : I ∂volume, x ≠ 1 := by
      rw [ae_iff]; simp
    filter_upwards [ha] with x hx
    have hxl : (x:ℝ)<1 := lt_of_le_of_ne x.property.2 (fun hh => hx (Subtype.ext hh))
    have hf : ⌊(m:ℝ)*x⌋₊ < m := (Nat.floor_lt (mul_nonneg hm.le x.property.1)).mpr (by nlinarith)
    apply propext
    change (strip m x = j) ↔ (j.val:ℝ)/m ≤ (x:ℝ) ∧ (x:ℝ)<((j.val+1:ℕ):ℝ)/m
    rw [← Fin.val_inj]
    change min _ (m-1) = j.val ↔ _
    rw [min_eq_left (by omega : ⌊(m:ℝ)*x⌋₊ ≤ m-1),
      Nat.floor_eq_iff (mul_nonneg hm.le x.property.1), div_le_iff₀ hm, lt_div_iff₀ hm]
    push_cast
    rw [mul_comm (m:ℝ)]
  rw [measure_congr he, unitInterval.volume_Ico,
    PMF.toMeasure_uniformOfFintype_apply _ (measurableSet_singleton _)]
  simp only [Fintype.card_unique, Nat.cast_one, Fintype.card_fin, one_div]
  have heq : (hi:ℝ) - lo = (m:ℝ)⁻¹ := by
    change ((j.val+1:ℕ):ℝ)/m - j.val/m = _
    push_cast
    field_simp
    ring
  rw [heq, ENNReal.ofReal_inv_of_pos hm]
  simp

abbrev Cell (m : ℕ) := Fin 2 → Fin m

def cell (x : Square) : Cell m := fun j => strip m (x j)

theorem cell_diameter {x y : Square} (he : cell m x = cell m y) :
    dist (embed x) (embed y) ≤ 2/(m:ℝ) := by
  have hm : (0:ℝ) < m := by exact_mod_cast NeZero.pos m
  have hj (j : Fin 2) : |(x j:ℝ)-(y j:ℝ)| ≤ 1/m := by
    have hh : strip m (x j) = strip m (y j) := congrFun he j
    obtain ⟨a,b⟩ := strip_bounds m (x j)
    obtain ⟨c,d⟩ := strip_bounds m (y j)
    rw [hh] at a b
    rw [abs_le, ← neg_div, div_le_iff₀ hm, le_div_iff₀ hm]
    constructor <;> nlinarith
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  change √(dist (x 0:ℝ) (y 0:ℝ) ^ 2 + dist (x 1:ℝ) (y 1:ℝ) ^ 2) ≤ _
  rw [Real.sqrt_le_iff, Real.dist_eq, Real.dist_eq]
  refine ⟨by positivity, ?_⟩
  have h0 := pow_le_pow_left₀ (abs_nonneg _) (hj 0) 2
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (hj 1) 2
  calc
    _ ≤ (1 / (m:ℝ))^2 + (1 / (m:ℝ))^2 := add_le_add h0 h1
    _ ≤ (2 / (m:ℝ))^2 := by rw [div_pow, div_pow, ← add_div]; gcongr; norm_num

theorem uniform_pi (J A : Type*) [Fintype J] [DecidableEq J] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] :
    (Measure.pi fun _ : J => (PMF.uniformOfFintype A).toMeasure) =
      (PMF.uniformOfFintype (J → A)).toMeasure := by
  classical
  apply Measure.ext_of_singleton
  intro f
  rw [Measure.pi_singleton, PMF.toMeasure_uniformOfFintype_apply _ (measurableSet_singleton _)]
  simp only [PMF.toMeasure_uniformOfFintype_apply _ (measurableSet_singleton _),
    Fintype.card_unique, Nat.cast_one, one_div, Finset.prod_const, Finset.card_univ,
    Fintype.card_fun, Nat.cast_pow, ENNReal.inv_pow]

theorem cell_preserves : MeasurePreserving (cell m) volume
    (PMF.uniformOfFintype (Cell m)).toMeasure := by
  rw [← uniform_pi]
  exact measurePreserving_pi _ _ (fun _ => strip_preserves m)

theorem words_preserve (n : ℕ) : MeasurePreserving
    (fun ω : Sample n => fun i => cell m (ω i)) volume
    (PMF.uniformOfFintype (Fin n → Cell m)).toMeasure := by
  rw [← uniform_pi]
  exact measurePreserving_pi _ _ (fun _ => cell_preserves m)

end
end FelixGreedy
end

section
open OMA.S_mo_402538
open MeasureTheory Finset Set
open scoped ENNReal Classical

namespace FelixGreedy

noncomputable section

theorem packing_cells {n : ℕ} [NeZero n] (m a : ℕ) [NeZero a] {r : ℝ}
    (hr : 2/(a:ℝ) ≤ r) (ω : Sample n) (h : r < R ω m) :
    m+2 ≤ (Finset.univ.image fun j => cell a (ω j)).card := by
  obtain ⟨hsize,hsep⟩ := R_packing ω m r ((by positivity : 0≤2/(a:ℝ)).trans hr) h
  let S := selected ω (m+1)
  have hi : Set.InjOn (fun j => cell a (ω j)) S := by
    intro u hu v hv he
    by_contra huv
    exact (hsep _ hu _ hv huv).not_ge ((cell_diameter a he).trans hr)
  calc
    _ = S.card := hsize.symm
    _ = (S.image fun j => cell a (ω j)).card := (card_image_of_injOn hi).symm
    _ ≤ _ := card_le_card (image_subset_image (subset_univ _))

theorem radius_le_two {n : ℕ} [NeZero n] (ω : Sample n) (m : ℕ) : R ω m ≤ 2 := by
  by_contra! h
  have H := packing_cells m 1 (r := 2) (by norm_num) ω h
  have hh := Finset.card_le_univ (univ.image fun j => cell 1 (ω j))
  simp [Cell] at hh
  omega

theorem cell_event {n : ℕ} [NeZero n] (m a : ℕ) [NeZero a] {r : ℝ}
    (hr : 2/(a:ℝ) ≤ r) :
    (volume : Measure (Sample n)).real {ω | r < R ω m} ≤
      ((Finset.univ.filter (fun w : Fin n → Cell a => m+2 ≤ (Finset.univ.image w).card)).card:ℝ)
      / (Fintype.card (Cell a):ℝ)^n := by
  let B : Set (Fin n → Cell a) := {w | m+2 ≤ (Finset.univ.image w).card}
  have hm : MeasurableSet B := Set.to_countable B |>.measurableSet
  let word := fun (ω : Sample n) i => cell a (ω i)
  have hs : {ω : Sample n | r < R ω m} ⊆ word ⁻¹' B :=
    fun ω hh => packing_cells m a hr ω hh
  apply (measureReal_mono hs).trans
  rw [Measure.real, (words_preserve a n).measure_preimage hm.nullMeasurableSet,
    PMF.toMeasure_uniformOfFintype_apply _ hm, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact le_of_eq (congrArg (fun c : ℕ => (c:ℝ)/(Fintype.card (Cell a):ℝ)^n) (Fintype.card_subtype _))

end
end FelixGreedy
end

section
open OMA.S_mo_402538
open MeasureTheory Set Finset
open scoped ENNReal Classical

namespace FelixGreedy

noncomputable section

/-- If L sample points are assigned to a centres, then at least L-a sample
points share their centre with another observation. -/
theorem shared_lower {n L m : ℕ} [NeZero n] (hL : L ≤ n) (ω : Sample n) (r : ℝ)
    (hr : R ω m ≤ r) :
    L-(m+1) ≤ (Finset.univ.filter (fun u : Fin L =>
      ∃ v : Fin L, u ≠ v ∧ Close (2*r) (ω (u.castLE hL)) (ω (v.castLE hL)))).card := by
  classical
  let bad := Finset.univ.filter (fun u : Fin L =>
      ∃ v : Fin L, u ≠ v ∧ Close (2*r) (ω (u.castLE hL)) (ω (v.castLE hL)))
  choose f hf hd using fun j : Fin L => R_cover ω m (j.castLE hL)
  have hinj : Set.InjOn f (↑(Finset.univ \ bad) : Set (Fin L)) := by
    intro u hu v _ he
    by_contra hn
    have hc := dist_triangle_right (embed (ω (u.castLE hL))) (embed (ω (v.castLE hL))) (embed (ω (f u)))
    have h := hd v
    rw [← he] at h
    have hbad : u∈bad := mem_filter.mpr ⟨mem_univ _, v, hn, close_of_dist (hc.trans (by linarith [hd u]))⟩
    exact (mem_sdiff.mp hu).2 hbad
  have hcard := Finset.card_le_card_of_injOn f (fun j _ => hf j) hinj
  have ha := card_sdiff_add_card_eq_card (s := bad) (t := Finset.univ) (subset_univ _)
  rw [card_univ, Fintype.card_fin] at ha
  have hb := selected_size ω m
  change _ ≤ bad.card
  omega

theorem lower_raw {n L m : ℕ} [NeZero n] (hL : L ≤ n) (r : ℝ) :
    ((L-(m+1):ℕ) : ℝ≥0∞) * (volume : Measure (Sample n)) {ω | R ω m ≤ r}
      ≤ (L:ℝ≥0∞)^2 * (ENNReal.ofReal (4*r))^2 := by
  classical
  let B (u : Fin L) : Set (Sample n) :=
    {ω | ∃ v : Fin L, u ≠ v ∧ Close (2*r) (ω (u.castLE hL)) (ω (v.castLE hL))}
  let A (u v : Fin L) : Set (Sample n) :=
    {ω | u ≠ v ∧ Close (2*r) (ω (u.castLE hL)) (ω (v.castLE hL))}
  have hBeq (u : Fin L) : B u = ⋃ v, A u v := by ext; simp [B,A]
  have hAm (u v) : MeasurableSet (A u v) := by
    by_cases he : u = v
    · simp [A,he]
    · have hset : A u v = (fun ω : Sample n => (ω (u.castLE hL),ω (v.castLE hL))) ⁻¹' {p : Square × Square | Close (2*r) p.1 p.2} := by ext; simp [A,he]
      rw [hset]
      exact (close_meas _).preimage
        ((measurable_pi_apply (u.castLE hL)).prodMk (measurable_pi_apply (v.castLE hL)))
  have hBm (u) : MeasurableSet (B u) := hBeq u ▸ MeasurableSet.iUnion (hAm u)
  have hA (u v) : (volume : Measure (Sample n)) (A u v) ≤ (ENNReal.ofReal (4*r))^2 := by
    by_cases he : u = v
    · simp [A,he]
    · have hset : A u v = {ω : Sample n | Close (2*r) (ω (u.castLE hL)) (ω (v.castLE hL))} := by ext; simp [A,he]
      rw [hset, show (4:ℝ)*r=2*(2*r) by ring]
      exact pair_box _ _ (fun h => he (Fin.ext (congrArg (fun i : Fin n => i.val) h))) _
  have hB (u) : (volume : Measure (Sample n)) (B u) ≤ L * (ENNReal.ofReal (4*r))^2 := by
    rw [hBeq]
    calc
      _ ≤ _ := measure_iUnion_le (A u)
      _ = _ := tsum_fintype _
      _ ≤ ∑ _ : Fin L, (ENNReal.ofReal (4*r))^2 := sum_le_sum fun v _ => hA u v
      _ = _ := by simp
  let count (ω : Sample n) : ℝ≥0∞ := ∑ u : Fin L, (B u).indicator (fun _ => (1:ℝ≥0∞)) ω
  have hm : Measurable count := by
    exact Finset.measurable_sum _ (fun u _ => measurable_const.indicator (hBm u))
  have hevent : {ω : Sample n | R ω m ≤ r} ⊆ {ω | ((L-(m+1):ℕ):ℝ≥0∞) ≤ count ω} := by
    intro ω hw
    have h := shared_lower hL ω r hw
    change _ ≤ ∑ u : Fin L, (B u).indicator (fun _ => (1:ℝ≥0∞)) ω
    apply (show ((L-(m+1):ℕ):ℝ≥0∞) ≤ ((Finset.univ.filter (fun u => ω ∈ B u)).card:ℝ≥0∞) by exact_mod_cast h).trans_eq
    rw [Finset.natCast_card_filter]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hh : ω ∈ B u <;> simp [hh]
  calc
    _ ≤ _ := mul_le_mul' le_rfl (measure_mono hevent)
    _ ≤ ∫⁻ ω, count ω := mul_meas_ge_le_lintegral hm _
    _ = ∑ u : Fin L, volume (B u) := by
      rw [show (fun ω => count ω) = (fun ω => ∑ u : Fin L, (B u).indicator (fun _ => (1:ℝ≥0∞)) ω) from rfl,
        lintegral_finsetSum _ (fun u _ => measurable_const.indicator (hBm u))]
      simp [hBm]
    _ ≤ ∑ _ : Fin L, (L:ℝ≥0∞)*(ENNReal.ofReal (4*r))^2 := sum_le_sum fun u _ => hB u
    _ = _ := by simp [sq, mul_assoc]

end
end FelixGreedy
end

section
open OMA.S_mo_402538
open MeasureTheory
open scoped ENNReal

namespace FelixGreedy

noncomputable section



theorem scale_pos {n i : ℕ} (hi : 0 < i) (hn : i ≤ n) : 0 < scale n i := by
  unfold scale
  have nn : 0 < n := hi.trans_le hn
  positivity

theorem scale_sq {n i : ℕ} : scale n i ^ 2 = ((n-i+1:ℕ):ℝ)/((n:ℝ)*i) :=
  Real.sq_sqrt (by positivity)

theorem lower_tail {n i : ℕ} [NeZero n] (hi : 2 ≤ i) (hn : i ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    (volume : Measure (Sample n)).real {ω | R ω (i-2) ≤ t*scale n i} ≤ 64*t^2 := by
  let L := min n (2*i)
  let k := n-i+1
  let d := L-(i-2+1)
  have hit : 0 < i := by omega
  have hnt : 0 < n := hit.trans_le hn
  have hLt : L ≤ n := min_le_left .. 
  have hLis : i ≤ L := le_min hn (by omega)
  have hdt : 0 < d := by dsimp [d]; omega
  have hkn : k ≤ n := by dsimp [k]; omega
  have hratio : k * L^2 ≤ 4 * (n*i) * d := by
    by_cases h : 2*i ≤ n
    · have hL : L = 2*i := min_eq_right h
      have hi' : i ≤ d := by dsimp [d]; omega
      calc
        _ = 4*(k*i)*i := by rw [hL]; ring
        _ ≤ _ := by gcongr
    · have hL : L=n := min_eq_left (by omega)
      have hd : d=k := by dsimp [d,k]; omega
      rw [hL,hd]
      have hsmall : n ≤ 4*i := by omega
      calc
        k*n^2 = (k*n)*n := by ring
        _ ≤ (k*n)*(4*i) := Nat.mul_le_mul_left _ hsmall
        _ = _ := by ring
  have hr := lower_raw (m:=i-2) hLt (t*scale n i)
  have hreal := ENNReal.toReal_mono (by finiteness) hr
  have hnon : 0 ≤ 4*(t*scale n i) := by have := scale_pos hit hn; positivity
  change (d * volume {ω : Sample n | R ω (i-2) ≤ t*scale n i}).toReal ≤ _ at hreal
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hnon] at hreal
  have hpos : (0:ℝ) < n*i := by positivity
  have hratio' : (k:ℝ) * L^2 ≤ 4 * ((n:ℝ)*i) * d := by exact_mod_cast hratio
  apply (le_of_mul_le_mul_left _ (show (0:ℝ) < d by exact_mod_cast hdt))
  calc
    _ ≤ _ := hreal
    _ = 16*t^2*((k:ℝ)*L^2/((n:ℝ)*i)) := by
      rw [show (4*(t*scale n i))^2 = 16*t^2*(scale n i)^2 by ring, scale_sq]
      dsimp [k]; ring
    _ ≤ 16*t^2*(4*d) := by
      gcongr
      apply (div_le_iff₀ hpos).mpr
      linarith only [hratio']
    _ = _ := by ring

end
end FelixGreedy
end

section
open OMA.S_mo_402538
open Finset Real
noncomputable section
namespace FelixGreedy

private def pay {α : Type*} [DecidableEq α] (S : Finset α) (x : α) : ℝ :=
  if x∈S then 1/2 else 1

private lemma pay_sum {α : Type*} [DecidableEq α] [Fintype α] (S : Finset α) :
    ∑ x : α, pay S x = (Fintype.card α:ℝ)-S.card/2 := by
  classical
  simp only [pay,Finset.sum_ite,Finset.sum_const,Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  have he : (univ.filter (fun x : α => x ∉ S)) = Sᶜ := by ext; simp
  rw [he,Finset.card_compl]
  have h := S.card_le_univ
  simp only [nsmul_eq_mul,mul_one,Nat.cast_sub h]
  ring

private lemma pay_prod {α : Type*} [DecidableEq α] (S : Finset α) {b : ℕ} (w : Fin b → α) :
    ∏ t, pay S (w t) = ((2:ℝ)^((univ.filter (fun t => w t∈S)).card))⁻¹ := by
  simp [pay,Finset.prod_ite]

private lemma distinct_hits {α : Type*} [DecidableEq α] {a b : ℕ}
    (u : Fin a → α) (w : Fin b → α) :
    (univ.image (Fin.append u w)).card + (univ.filter (fun t => w t ∈ univ.image u)).card
 ≤ (univ.image u).card + b := by
  let S := univ.image u
  let N := univ.filter (fun t => w t ∉ S)
  have hsub : univ.image (Fin.append u w) ⊆ S ∪ N.image w := by
    intro x h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    induction j using Fin.addCases with
    | left i => exact mem_union_left _ (by simp [S])
    | right j =>
      simp only [Fin.append_right]
      by_cases h : w j∈S
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_image_of_mem w (by simp [N,h]))
  have hc := (card_le_card hsub).trans (card_union_le ..)
  have hh := card_image_le (s:=N) (f:=w)
  have het : (univ.filter (fun t => w t∈S)).card + N.card = b := by
    simpa [N] using card_filter_add_card_filter_not (s:= (univ : Finset (Fin b))) (p:=fun t => w t∈S)
  change (univ.image (Fin.append u w)).card + (univ.filter (fun t => w t∈S)).card ≤ S.card+b
  omega

private lemma occupancy_numeric {n i b s M : ℕ} (hb : 2*b ≤ n)
    (hb' : n ≤ 3*b) (hbig : 3*n < 4*i) (hs : i ≤ s+b)
    (hsM : s ≤ M) (hM : 0 < M) (hmean : 24*M*(n-i+1) ≤ n^2) :
    (2:ℝ)^(n-i)*((M:ℝ)-s/2)^b ≤ (M:ℝ)^b * exp (-(n:ℝ)^2/(96*M)) := by
  have hMs : 0 < (M:ℝ) := by exact_mod_cast hM
  have hsb : (n:ℝ)^2 ≤ 12*(b:ℝ)*s := by
    have h1 : (n:ℝ) ≤ 3*b := by exact_mod_cast hb'
    have h2 : (n:ℝ) ≤ 4*s := by exact_mod_cast (show n ≤ 4*s by omega)
    nlinarith [mul_le_mul h1 h2 (Nat.cast_nonneg n) (by positivity : 0 ≤ 3*(b:ℝ))]
  have hsn : (s:ℝ) ≤ M := by exact_mod_cast hsM
  have hmn : 24*(M:ℝ)*((n-i:ℕ):ℝ) ≤ (n:ℝ)^2 := by
    exact_mod_cast (show 24*M*(n-i) ≤ n^2 from (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans hmean)
  have hlg : log 2 ≤ 3/4 := by linarith [log_two_lt_d9]
  have hx : 0 ≤ 1 - (s:ℝ)/(2*M) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have hbase : ((M:ℝ)-s/2) = M*(1-s/(2*(M:ℝ))) := by field_simp
  rw [hbase,mul_pow,show (2:ℝ)^(n-i) = exp (((n-i:ℕ):ℝ)*log 2) by rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]]
  calc
    _ ≤ exp (((n-i:ℕ):ℝ)*log 2) * ((M:ℝ)^b * exp (-((s:ℝ)/(2*M)))^b) := by
      gcongr
      linarith [Real.add_one_le_exp (-((s:ℝ)/(2*M)))]
    _ = (M:ℝ)^b*exp (((n-i:ℕ):ℝ)*log 2 -(b:ℝ)*s/(2*M)) := by
      rw [←Real.exp_nat_mul,show (((n-i:ℕ):ℝ)*log 2 -(b:ℝ)*s/(2*M)) =
        ((n-i:ℕ):ℝ)*log 2 + (b:ℝ)*(-((s:ℝ)/(2*M))) by ring,Real.exp_add]
      ring
    _ ≤ _ := by
      gcongr
      apply (le_div_iff₀ (by positivity : (0:ℝ)<96*M)).mpr
      have ht := mul_le_mul_of_nonneg_left hlg (Nat.cast_nonneg (n-i))
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (M:ℝ))]

private lemma suffix_sum {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {a b n i : ℕ} (hab : a+b=n) (hb : 2*b ≤ n) (hb' : n ≤ 3*b) (hi : i ≤ n)
    (hbig : 3*n < 4*i) (hmean : 24*Fintype.card α*(n-i+1) ≤ n^2) (u : Fin a → α) :
    (∑ w : Fin b → α, if i ≤ (univ.image (Fin.append u w)).card then (1:ℝ) else 0) ≤ 
       (Fintype.card α:ℝ)^b *exp (-(n:ℝ)^2/(96*Fintype.card α)) := by
  classical
  let S := univ.image u
  have hs : S.card ≤ a := by simpa [S] using card_image_le (s:=univ) (f:=u)
  by_cases h : i ≤ S.card+b
  · calc
      _ ≤ ∑ w : Fin b → α, (2:ℝ)^(n-i) * ∏ t, pay S (w t) := by
        apply sum_le_sum
        intro w _
        rw [pay_prod]
        split_ifs with hgood
        · have he := distinct_hits u w
          have hcnt : (univ.filter (fun t => w t∈S)).card ≤ n-i := by dsimp [S] at hs ⊢; omega
          rw [←div_eq_mul_inv,one_le_div₀ (by positivity)]
          exact pow_le_pow_right₀ (by norm_num) hcnt
        · positivity
      _ = (2:ℝ)^(n-i)*((Fintype.card α:ℝ)-S.card/2)^b := by
        rw [←mul_sum,←Fintype.prod_sum (fun (_ : Fin b) (x : α) => pay S x),pay_sum]
        simp
      _ ≤ _ := occupancy_numeric hb hb' hbig h S.card_le_univ Fintype.card_pos hmean
  · have he (w : Fin b → α) : ¬i ≤ (univ.image (Fin.append u w)).card := by
      have := distinct_hits u w
      dsimp [S] at h
      omega
    simp [he]; positivity

theorem occupancy_upper {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (n i : ℕ) (hn : 2 ≤ n) (hi : i ≤ n) (hbig : 3*n < 4*i)
    (hmean : 24*Fintype.card α*(n-i+1) ≤ n^2) :
    ((Finset.univ.filter (fun w : Fin n → α => i ≤ (Finset.univ.image w).card)).card : ℝ)/
      (Fintype.card α)^n ≤ Real.exp (-(n:ℝ)^2/(96*Fintype.card α)) := by
  classical
  let b := n/2
  let a := n-b
  have hab : a+b=n := by dsimp [a,b];omega
  have hb : 2*b ≤ n := by dsimp [b];omega
  have hb' : n ≤ 3*b := by dsimp [b];omega
  let P {m : ℕ} (v : Fin m → α) : ℝ := if i ≤ (univ.image v).card then 1 else 0
  have hsplit : (∑ v : Fin n → α, P v) =
      ∑ u : Fin a → α, ∑ w : Fin b → α, P (Fin.append u w) := by
    conv_lhs => rw [←hab]
    rw [←Equiv.sum_comp (Fin.appendEquiv (α:=α) a b),Fintype.sum_prod_type]
    rfl
  rw [div_le_iff₀ (by positivity)]
  calc
    _ = ∑ v : Fin n → α, P v := by simp [P,Finset.sum_boole]
    _ = _ := hsplit
    _ ≤ ∑ _u : Fin a → α, (Fintype.card α:ℝ)^b *exp (-(n:ℝ)^2/(96*Fintype.card α)) :=
      sum_le_sum fun u _ => suffix_sum hab hb hb' hi hbig hmean u
    _ = _ := by simp [←hab,pow_add]; ring

end FelixGreedy
end

section
open OMA.S_mo_402538
open MeasureTheory Finset
open scoped ENNReal Classical

namespace FelixGreedy

noncomputable section

theorem upper_tail {n i : ℕ} [NeZero n] (hi : 2 ≤ i) (hn : i ≤ n) {t : ℝ} (ht : 32 ≤ t) :
    (volume : Measure (Sample n)).real {ω | t * scale n i < R ω (i-2)} ≤
      Real.exp (-((n-i+1:ℕ):ℝ)*t^2/1536) := by
  let k := n-i+1
  let r := t*scale n i
  have hnp : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hip : (0:ℝ) < i := by exact_mod_cast (by omega : 0 < i)
  have hkp : (0:ℝ) < k := by dsimp [k]; positivity
  have hp : 0 < r := mul_pos (by linarith) (scale_pos (by omega) hn)
  have hmn : 2 ≤ n := hi.trans hn
  have hid : (n:ℝ)*i*r^2 = (k:ℝ)*t^2 := by
    dsimp [r,k]
    rw [mul_pow,scale_sq]
    field_simp
  have hmid : i-2+2 = i := by omega
  change (volume : Measure (Sample n)).real {ω | r < R ω (i-2)} ≤ _
  by_cases hmax : 2 < r
  · have he : {ω : Sample n | r < R ω (i-2)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]
      exact (lt_trans (by linarith) · |> (radius_le_two ω (i-2)).not_gt)
    rw [he,measureReal_empty]
    positivity
  have hr2 : r ≤ 2 := le_of_not_gt hmax
  let a : ℕ := ⌈2/r⌉₊
  have hap : 0 < a := Nat.ceil_pos.mpr (by positivity)
  let : NeZero a := ⟨hap.ne'⟩
  have ha0 : (0:ℝ) < a := by exact_mod_cast hap
  have har : 2/(a:ℝ) ≤ r := by
    rw [div_le_iff₀ ha0, mul_comm]
    exact (div_le_iff₀ hp).mp (Nat.le_ceil (2/r))
  have hasmall : (a:ℝ)*r ≤ 4 := by
    have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2/r)).le hp.le
    dsimp [a]
    calc
      _ ≤ _ := h
      _ = 2+r := by field_simp
      _ ≤ 4 := by linarith
  let M := Fintype.card (Cell a)
  have hM : M = a^2 := by simp [M]
  have hMpos : (0:ℝ) < M := by exact_mod_cast Fintype.card_pos
  have hbound : (M:ℝ)*r^2 ≤ 16 := by
    rw [hM, Nat.cast_pow, ← mul_pow]
    exact (pow_le_pow_left₀ (by positivity : 0≤(a:ℝ)*r) hasmall 2).trans_eq (by norm_num)
  have ht2 : 1024 ≤ t^2 := by nlinarith [sq_nonneg (t-32)]
  have hns : (k:ℝ)*t^2 ≤ (n:ℝ)^2*r^2 := by
    rw [← hid, sq (n:ℝ)]
    gcongr
  by_cases hbig : 3*n < 4*i
  · have hmean : 24*M*k ≤ n^2 := by
      have hs : (24*(M:ℝ)*k)*r^2 ≤ (n:ℝ)^2*r^2 := calc
        _ = 24*k*((M:ℝ)*r^2) := by ring
        _ ≤ 24*k*16 := by gcongr
        _ ≤ (k:ℝ)*t^2 := by nlinarith [mul_le_mul_of_nonneg_left ht2 hkp.le]
        _ ≤ _ := hns
      exact_mod_cast (le_of_mul_le_mul_right hs (sq_pos_of_pos hp))
    have hc := cell_event (n:=n) (i-2) a har
    rw [hmid] at hc
    refine hc.trans ((occupancy_upper (α:=Cell a) n i hmn hn hbig hmean).trans ?_)
    apply Real.exp_le_exp.mpr
    change -(n:ℝ)^2/(96*M) ≤ -(k:ℝ)*t^2/1536
    have he : ((k:ℝ)*t^2)*M ≤ (n:ℝ)^2*16 := calc
      _ ≤ ((n:ℝ)^2*r^2)*M := by gcongr
      _ = (n:ℝ)^2*((M:ℝ)*r^2) := by ring
      _ ≤ _ := by gcongr
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    nlinarith only [he]
  · have hsmall : n ≤ 4*k := by dsimp [k]; omega
    have hnone : {ω : Sample n | r < R ω (i-2)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hh
      have hpack := (packing_cells _ _ har ω hh).trans (card_le_univ _)
      rw [hmid] at hpack
      have him : (i:ℝ) ≤ M := by exact_mod_cast hpack
      have hir : (i:ℝ)*r^2 ≤ 16 := (mul_le_mul_of_nonneg_right him (sq_nonneg r)).trans hbound
      have hn4 : (n:ℝ) ≤ 4*k := by exact_mod_cast hsmall
      nlinarith [mul_le_mul_of_nonneg_left hir hnp.le, mul_le_mul_of_nonneg_left ht2 hkp.le]
    rw [hnone, measureReal_empty]
    positivity

end
end FelixGreedy
end

section
open OMA.S_mo_402538
open MeasureTheory Finset
namespace FelixGreedy

theorem embed_cont : Continuous embed :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j))

theorem nearest_cont {n : ℕ} (S : Finset (Fin n)) (j : Fin n) :
    Continuous (fun ω : Sample n => nearest ω S j) := by
  by_cases h : S.Nonempty
  · simp only [nearest, dif_pos h]
    exact Continuous.finset_inf'_apply h (f:=fun i (ω : Sample n) => dist (embed (ω j)) (embed (ω i)))
      (fun i _ => (embed_cont.comp (continuous_apply j)).dist (embed_cont.comp (continuous_apply i)))
  · simpa only [nearest, dif_neg h] using (continuous_const (y:=(0:ℝ)) : Continuous (fun _ : Sample n => (0:ℝ)))

theorem cover_meas {n : ℕ} [NeZero n] (S : Finset (Fin n)) :
    Measurable (fun ω : Sample n => coverRadius ω S) :=
  (Continuous.finset_sup'_apply (s:=Finset.univ) Finset.univ_nonempty
    (f:=fun j (ω : Sample n) => nearest ω S j) (fun j _ => nearest_cont S j)).measurable

theorem farthest_meas {n : ℕ} [NeZero n] (S : Finset (Fin n)) :
    Measurable (fun ω : Sample n => farthest ω S) := by
  apply (measurable_of_countable (pickNew S)).comp
  apply measurable_finset_iff.mpr
  intro j
  apply measurableSet_setOfPred.mp
  simpa only [maximizers, Finset.mem_filter, Finset.mem_univ, true_and] using
    measurableSet_eq_fun (nearest_cont S j).measurable (cover_meas S)

theorem farthest_joint {n : ℕ} [NeZero n] :
    Measurable (fun p : Sample n × Finset (Fin n) => farthest p.1 p.2) :=
  measurable_from_prod_countable_left (f:=fun p : Sample n × Finset (Fin n) => farthest p.1 p.2)
    fun S => farthest_meas S

theorem cover_joint {n : ℕ} [NeZero n] :
    Measurable (fun p : Sample n × Finset (Fin n) => coverRadius p.1 p.2) :=
  measurable_from_prod_countable_left (f:=fun p : Sample n × Finset (Fin n) => coverRadius p.1 p.2)
    fun S => cover_meas S

theorem selected_meas {n : ℕ} [NeZero n] (k : ℕ) : Measurable (fun ω : Sample n => selected ω k) := by
  induction k with
  | zero => exact (measurable_const (a:=({0}:Finset (Fin n))))
  | succ k ih =>
    have hpair : Measurable (fun ω : Sample n => (ω, selected ω k)) := measurable_id.prodMk ih
    have hnext : Measurable (fun ω : Sample n => farthest ω (selected ω k)) :=
      by simpa only [Function.comp_def] using (farthest_joint (n:=n)).comp hpair
    have hp' : Measurable (fun ω : Sample n => (farthest ω (selected ω k), selected ω k)) :=
      hnext.prodMk ih
    simpa only [selected,Function.comp_def] using (measurable_of_countable (fun p : Fin n × Finset (Fin n) => insert p.1 p.2)).comp hp'

theorem R_meas {n : ℕ} [NeZero n] (m : ℕ) : Measurable (fun ω : Sample n => R ω m) := by
  have hp : Measurable (fun ω : Sample n => (ω, selected ω m)) := measurable_id.prodMk (selected_meas m)
  simpa only [R,Function.comp_def] using (cover_joint (n:=n)).comp hp

end FelixGreedy
end

section
open OMA.S_mo_402538
open MeasureTheory Set Filter

namespace FelixGreedy

theorem expectation_of_tails {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (hm : Measurable X) (hint : Integrable X μ)
    (hpos : ∀ ω, 0 ≤ X ω)
    (hl : μ.real {ω | X ω ≤ 1/16} ≤ 1/4)
    (hu : ∀ t : ℝ, 32 ≤ t → μ.real {ω | t < X ω} ≤ Real.exp (-t^2/1536)) :
    1/32 ≤ ∫ ω, X ω ∂μ ∧ (∫ ω, X ω ∂μ) ≤ 3072 := by
  constructor
  · let A : Set Ω := {ω | (1:ℝ)/16 < X ω}
    have hA : MeasurableSet A := measurableSet_lt measurable_const hm
    have hAc : Aᶜ = {ω | X ω ≤ 1/16} := by ext; simp [A]
    have hc := measureReal_add_measureReal_compl (μ:=μ) hA
    rw [hAc,probReal_univ] at hc
    have ht : (∫ ω, A.indicator (fun _ => (1:ℝ)/16) ω ∂μ) ≤ ∫ ω, X ω ∂μ :=
      integral_mono_of_nonneg (Eventually.of_forall (fun ω => by
        by_cases hh : ω ∈ A <;> simp [hh])) hint (Eventually.of_forall (fun ω => by
          by_cases hh : ω ∈ A
          · simpa [hh] using (show (1:ℝ)/16 ≤ X ω from hh.le)
          · simpa [hh] using hpos ω))
    rw [integral_indicator hA, setIntegral_const, smul_eq_mul] at ht
    linarith
  · rw [hint.integral_eq_integral_meas_lt (Eventually.of_forall hpos)]
    let a : ℝ := -1/1536
    have ha : a < 0 := by norm_num [a]
    have hdom (t : ℝ) (ht : 0 < t) : μ.real {ω | t < X ω} ≤ 2 * Real.exp (a*t) := by
      by_cases h : 32 ≤ t
      · have hh : -t^2/1536 ≤ a*t := by dsimp [a]; nlinarith [mul_nonneg (by linarith : 0 ≤ t-1) ht.le]
        exact (hu t h).trans ((Real.exp_le_exp.mpr hh).trans (by linarith [Real.exp_pos (a*t)]))
      · apply measureReal_le_one.trans
        have h := Real.add_one_le_exp (a*t)
        dsimp [a] at *
        linarith
    calc
      _ ≤ ∫ t : ℝ in Ioi 0, 2 * Real.exp (a*t) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => measureReal_nonneg)
          ((integrableOn_exp_mul_Ioi ha 0).const_mul 2)
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hdom))
      _ = _ := by rw [integral_const_mul, integral_exp_mul_Ioi ha]; norm_num [a]

end FelixGreedy
end

section
open OMA.S_mo_402538
open MeasureTheory Set Filter
namespace FelixGreedy

theorem R_nonneg {n : ℕ} [NeZero n] (ω : Sample n) (m : ℕ) : 0 ≤ R ω m := by
  obtain ⟨u,_,h⟩ := R_cover ω m 0
  exact dist_nonneg.trans h

theorem mean_range {n i : ℕ} [NeZero n] (hi : 2 ≤ i) (hn : i ≤ n) :
    scale n i / 32 ≤ ∫ ω : Sample n, R ω (i-2) ∧
      (∫ ω : Sample n, R ω (i-2)) ≤ 3072 * scale n i := by
  let s := scale n i
  let m := i-2
  have hs : 0 < s := scale_pos (by omega) hn
  let X := fun ω : Sample n => R ω m / s
  have hX : Measurable X := (R_meas m).div_const s
  have hpos (ω) : 0 ≤ X ω := div_nonneg (R_nonneg ω m) hs.le
  have hI : Integrable X volume := Integrable.of_bound hX.aestronglyMeasurable (2/s) (Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hpos ω)]
    exact div_le_div_of_nonneg_right (radius_le_two ω m) hs.le)
  have hl : (volume : Measure (Sample n)).real {ω | X ω ≤ 1/16} ≤ 1/4 := by
    have hw : {ω | X ω ≤ 1/16} = {ω : Sample n | R ω (i-2) ≤ (1/16)*scale n i} := by
      ext ω
      exact div_le_iff₀ hs
    rw [hw]
    apply (lower_tail hi hn (t:=1/16) (by norm_num)).trans
    norm_num
  have hu (t : ℝ) (ht : 32 ≤ t) :
      (volume : Measure (Sample n)).real {ω | t < X ω} ≤ Real.exp (-t^2/1536) := by
    have hw : {ω | t < X ω} = {ω : Sample n | t*scale n i < R ω (i-2)} := by
      ext ω
      exact lt_div_iff₀ hs
    rw [hw]
    apply (upper_tail hi hn ht).trans
    apply Real.exp_le_exp.mpr
    have hk : (1:ℝ) ≤ ((n-i+1:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ n-i+1)
    nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg t)]
  have HH := expectation_of_tails volume X hX hI hpos hl hu
  dsimp only [X] at HH
  rw [integral_div] at HH
  constructor
  · have h := (le_div_iff₀ hs).mp HH.1
    linarith only [h]
  · exact (div_le_iff₀ hs).mp HH.2

end FelixGreedy
end

theorem OMA.solution : type_of% @OMA.S_mo_402538.main := by
  intro n i _ hi hn
  exact ⟨(FelixGreedy.mean_range hi hn).1, (FelixGreedy.mean_range hi hn).2,
    fun _ ht => FelixGreedy.lower_tail hi hn ht, fun _ ht => FelixGreedy.upper_tail hi hn ht⟩
