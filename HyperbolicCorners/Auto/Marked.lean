module

public import HyperbolicCorners.Auto.Frames
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# A positive supply of marked affine lattices

In the second moment calculation of §2, single out a point in W and take it
as the origin of the affine frame. We work in a small box of matrices near
a scalar matrix. For fixed translation z, the union bound on all possible
extra points in F = W ∪ E costs at most 36 |F| in the four matrix variables.
The estimate is uniform in z, and no quotient integration formula is needed.
-/

@[expose] public section

noncomputable section
namespace HyperbolicCorners.Shear
open Set MeasureTheory
open scoped ENNReal

private abbrev P := ℝ × ℝ
private abbrev Mat := P × P

/-- Each column is constrained to a small square. -/
def MatrixBox : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (Icc (11/10) (12/10) ×ˢ Icc 0 (1/10)) ×ˢ
    (Icc 0 (1/10) ×ˢ Icc (11/10) (12/10))

/-- The translation is the unique lattice point in the union of the two regions. -/
def Marked (Q η : ℝ) : Set Raw :=
  {x | (x.1,x.2.1) ∈ MatrixBox ∧ x.2.2 ∈ W Q η ∧
    ∀ m n : ℤ, (m,n) ≠ (0,0) → (frame x).point m n ∉ W Q η ∪ E Q η}

private theorem measurable_matrixBox : MeasurableSet MatrixBox :=
  (measurableSet_Icc.prod measurableSet_Icc).prod (measurableSet_Icc.prod measurableSet_Icc)

theorem measurableSet_marked {Q η : ℝ} (hW : MeasurableSet (W Q η))
    (hE : MeasurableSet (E Q η)) : MeasurableSet (Marked Q η) := by
  let f (m n : ℤ) := fun x : Raw => (frame x).point m n
  have hf (m n : ℤ) : Measurable (f m n) := by
    unfold f Frame.point frame
    fun_prop
  have he : Marked Q η =
      ((fun x : Raw => (x.1,x.2.1)) ⁻¹' MatrixBox) ∩
        (((fun x : Raw => x.2.2) ⁻¹' W Q η) ∩
          ⋂ m : ℤ, ⋂ n : ℤ, ⋂ (_ : (m,n) ≠ (0,0)), (f m n ⁻¹' (W Q η ∪ E Q η))ᶜ) := by
    ext x
    simp only [Marked, f, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter, mem_compl_iff]
  rw [he]
  refine MeasurableSet.inter (measurable_matrixBox.preimage (by fun_prop)) ?_
  refine MeasurableSet.inter (hW.preimage (by fun_prop)) ?_
  exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => ((hf m n) (hW.union hE)).compl

theorem marked_valid {Q η : ℝ} {x : Raw} (hx : x ∈ Marked Q η) : Valid x := by
  rcases x with ⟨⟨a,c⟩,⟨b,d⟩,u,v⟩
  obtain ⟨⟨⟨ha, ha'⟩, ⟨hc, hc'⟩⟩, ⟨⟨hb, hb'⟩, ⟨hd, hd'⟩⟩⟩ := hx.1
  change 1 ≤ a*d - b*c ∧ a*d - b*c ≤ 2
  dsimp only at *
  have ha0 : 0 ≤ a := by linarith
  have hd0 : 0 ≤ d := by linarith
  constructor
  · linarith [mul_le_mul ha hd (by norm_num) ha0, mul_le_mul hb' hc' hc (by norm_num)]
  · linarith [mul_le_mul ha' hd' hd0 (by norm_num), mul_nonneg hb hc]

private def height (k : ℤ × ℤ) : ℝ := max |(k.1 : ℝ)| |(k.2 : ℝ)|
private def rad (z y : P) : ℝ := max |y.1-z.1| |y.2-z.2|
private def move (g : Mat) (z : P) (k : ℤ × ℤ) : P :=
  (k.1 : ℝ) • g.1 + (k.2 : ℝ) • g.2 + z

private theorem move_eq (g : Mat) (z : P) (k : ℤ × ℤ) :
    move g z k = (frame (g.1,g.2,z)).point k.1 k.2 := by
  simp [move, Frame.point, frame, Prod.ext_iff, mul_comm]

private theorem height_ge {k : ℤ × ℤ} (hk : k ≠ (0,0)) : 1 ≤ height k := by
  have h : 1 ≤ max |k.1| |k.2| := by
    by_contra! h
    have h₁ := abs_lt.mp ((le_max_left _ _).trans_lt h)
    have h₂ := abs_lt.mp ((le_max_right _ _).trans_lt h)
    exact hk (Prod.ext (by dsimp; omega) (by dsimp; omega))
  unfold height
  exact_mod_cast h

private theorem col_bounds {a b m n : ℝ} (ha : a ∈ Icc (11 / 10) (12 / 10))
    (hb : b ∈ Icc 0 (1 / 10)) :
    (|n| ≤ |m| → |m| ≤ |m*a + n*b|) ∧ |m*a + n*b| ≤ 2 * max |m| |n| := by
  obtain ⟨ha, ha'⟩ := ha
  obtain ⟨hb, hb'⟩ := hb
  have ha0 : 0 ≤ a := by linarith
  have hx : |m*a| = |m| * a := by rw [abs_mul, abs_of_nonneg ha0]
  have hy : |n*b| = |n| * b := by rw [abs_mul, abs_of_nonneg hb]
  constructor
  · intro hn
    have hu := abs_add_le (m*a+n*b) (-(n*b))
    rw [add_neg_cancel_right, abs_neg, hx, hy] at hu
    linarith [mul_le_mul_of_nonneg_left ha (abs_nonneg m),
      mul_le_mul hn hb' hb (abs_nonneg m)]
  · refine (abs_add_le ..).trans ?_
    rw [hx, hy]
    linarith [mul_le_mul_of_nonneg_left ha' (abs_nonneg m),
      mul_le_mul_of_nonneg_left hb' (abs_nonneg n), le_max_left |m| |n|,
      le_max_right |m| |n|, abs_nonneg m]

private theorem move_rad {g : Mat} (hg : g ∈ MatrixBox) (z : P) (k : ℤ × ℤ) :
    height k ≤ rad z (move g z k) ∧ rad z (move g z k) ≤ 2 * height k := by
  obtain ⟨hx, hx'⟩ := col_bounds (m := (k.1 : ℝ)) (n := (k.2 : ℝ)) hg.1.1 hg.2.1
  obtain ⟨hy, hy'⟩ := col_bounds (m := (k.2 : ℝ)) (n := (k.1 : ℝ)) hg.2.2 hg.1.2
  rw [add_comm, max_comm] at hy'
  rw [add_comm] at hy
  simp only [rad, move, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    add_sub_cancel_right, height]
  refine ⟨?_, max_le hx' hy'⟩
  rcases le_total |(k.2 : ℝ)| |(k.1 : ℝ)| with h | h
  · rw [max_eq_left h]
    exact (hx h).trans (le_max_left _ _)
  · rw [max_eq_right h]
    exact (hy h).trans (le_max_right _ _)

private theorem separated {x : Raw} (hx : (x.1,x.2.1) ∈ MatrixBox)
    {p q : P} (hp : p ∈ (frame x).lattice) (hq : q ∈ (frame x).lattice) (h : rad q p < 1) :
    p = q := by
  obtain ⟨m,n,rfl⟩ := hp
  obtain ⟨m',n',rfl⟩ := hq
  by_cases e : (m-m',n-n') = (0,0)
  · simp only [Prod.mk.injEq, sub_eq_zero] at e
    rw [e.1, e.2]
  have hr := (height_ge e).trans (move_rad hx ((frame x).point m' n') (m-m',n-n')).1
  have he : move (x.1,x.2.1) ((frame x).point m' n') (m-m',n-n') = (frame x).point m n := by
    rw [move_eq]
    ext <;> simp [Frame.point,frame] <;> ring
  exact False.elim (h.not_ge (he ▸ hr))

theorem marked_inj {Q η : ℝ} {x y : Raw} (hx : x ∈ Marked Q η) (hy : y ∈ Marked Q η)
    (hr : Related x y) : x = y := by
  have hxy : ∀ m n : ℤ, (frame x).point m n ∈ (frame y).lattice := by
    intro m n
    rw [← show (frame x).lattice = (frame y).lattice from hr]
    exact ⟨m, n, rfl⟩
  have hs : x.2.2 = y.2.2 := by
    obtain ⟨m, n, he⟩ := hxy 0 0
    have e : (frame y).point m n = x.2.2 := by simpa [Frame.point,frame] using he
    have hmn : (m,n) = (0,0) := by
      by_contra hmn
      exact hy.2.2 m n hmn (e.symm ▸ (Or.inl hx.2.1 : x.2.2 ∈ W Q η ∪ E Q η))
    simp only [Prod.mk.injEq] at hmn
    rw [hmn.1, hmn.2] at e
    simpa [Frame.point,frame] using e.symm
  have hlocal (m n : ℤ)
      (h : rad ((frame y).point m n) ((frame x).point m n) < 1) :
      (frame x).point m n = (frame y).point m n :=
    separated hy.1 (hxy m n) ⟨m,n,rfl⟩ h
  obtain ⟨⟨⟨ha, ha'⟩, ⟨hc, hc'⟩⟩, ⟨⟨hb, hb'⟩, ⟨hd, hd'⟩⟩⟩ := hx.1
  obtain ⟨⟨⟨hA, hA'⟩, ⟨hC, hC'⟩⟩, ⟨⟨hB, hB'⟩, ⟨hD, hD'⟩⟩⟩ := hy.1
  dsimp only at ha ha' hb hb' hc hc' hd hd' hA hA' hB hB' hC hC' hD hD'
  have e₁ := hlocal 1 0 (by
    simp [rad, Frame.point, frame, hs, max_lt_iff, abs_lt]
    constructor <;> constructor <;> linarith)
  have e₂ := hlocal 0 1 (by
    simp [rad, Frame.point, frame, hs, max_lt_iff, abs_lt]
    constructor <;> constructor <;> linarith)
  simp [Frame.point, frame, hs] at e₁ e₂
  exact Prod.ext (Prod.ext e₁.1 e₁.2) (Prod.ext (Prod.ext e₂.1 e₂.2) hs)

/-! ## The density estimate

At a point y at sup distance r from the marked point z, each possible
nonzero index k contributes at most 4 / r². There are at most 9 r²
indices. -/

private def annulus (z : P) (k : ℤ × ℤ) : Set P :=
  {y | 1 ≤ rad z y ∧ height k ≤ rad z y ∧ rad z y ≤ 2 * height k}

private theorem measurable_annulus (z : P) (k : ℤ × ℤ) : MeasurableSet (annulus z k) := by
  have hm : Measurable (rad z) := by unfold rad; fun_prop
  exact (measurableSet_le measurable_const hm).inter
    ((measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const))

private def kernel (z : P) (k : ℤ × ℤ) : P → ℝ≥0∞ :=
  (annulus z k).indicator fun _ => ENNReal.ofReal ((height k ^ 2)⁻¹)

private theorem kernel_bound (z y : P) (k : ℤ × ℤ) :
    kernel z k y ≤ ENNReal.ofReal (4 / rad z y ^ 2) := by
  unfold kernel
  by_cases hk : y ∈ annulus z k
  · rw [indicator_of_mem hk]
    apply ENNReal.ofReal_le_ofReal
    obtain ⟨hl, _, hu⟩ := hk
    have hr : 0 < rad z y := by linarith
    have hh : 0 < height k := by linarith
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [indicator_of_notMem hk]
    exact bot_le

private theorem index_mem {r : ℝ} {a : ℤ} (ha : |(a : ℝ)| ≤ r) :
    a ∈ Finset.Icc (-⌊r⌋) ⌊r⌋ := by
  rw [Finset.mem_Icc, neg_le, Int.le_floor, Int.le_floor, Int.cast_neg]
  exact ⟨neg_le.mpr (abs_le.mp ha).1, (abs_le.mp ha).2⟩

private theorem index_card {r : ℝ} (hr : 1 ≤ r) :
    ((Finset.Icc (-⌊r⌋) ⌊r⌋).card : ℝ) ≤ 3*r := by
  have hp := Int.floor_nonneg.mpr (show 0 ≤ r by linarith)
  rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [Int.floor_le r]

private theorem kernel_sum (z y : P) : ∑' k, kernel z k y ≤ 36 := by
  by_cases hr : 1 ≤ rad z y
  case neg =>
    have hz (k : ℤ × ℤ) : kernel z k y = 0 :=
      indicator_of_notMem (s := annulus z k) (fun h => hr h.1) _
    simp [hz]
  let r := rad z y
  let I := Finset.Icc (-⌊r⌋) ⌊r⌋
  let S := I ×ˢ I
  have hs : ∀ k ∉ S, kernel z k y = 0 := by
    intro k hk
    apply indicator_of_notMem
    intro hy
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp hy.2.1
    exact hk (Finset.mem_product.mpr ⟨index_mem h₁, index_mem h₂⟩)
  rw [tsum_eq_sum hs]
  apply le_trans (Finset.sum_le_card_nsmul S _ _ (fun k _ => kernel_bound z y k))
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_ofNat]
  apply ENNReal.ofReal_le_ofReal
  have hp : 0 < r := by unfold r; linarith
  have hi : (I.card : ℝ) ≤ 3*r := index_card hr
  have hcard : (S.card : ℝ) ≤ 9 * r^2 := by
    unfold S
    rw [Finset.card_product, Nat.cast_mul]
    nlinarith [mul_self_le_mul_self (Nat.cast_nonneg I.card) hi]
  change (S.card : ℝ) * (4 / r ^ 2) ≤ 36
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

private def Col₁ : Set P := Icc (11/10) (12/10) ×ˢ Icc 0 (1/10)
private def Col₂ : Set P := Icc 0 (1/10) ×ˢ Icc (11/10) (12/10)

private theorem cols_volume :
    volume Col₁ = ENNReal.ofReal (1/100) ∧ volume Col₂ = ENNReal.ofReal (1/100) := by
  unfold Col₁ Col₂
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod, Real.volume_Icc,
    Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

private theorem matrix_volume : volume MatrixBox = ENNReal.ofReal (1/10000) := by
  change volume (Col₁ ×ˢ Col₂) = _
  rw [Measure.volume_eq_prod, Measure.prod_prod, cols_volume.1, cols_volume.2,
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

private theorem translated_column (T : Set P) (u : P) {a : ℝ} (ha : a ≠ 0) :
    volume {x : P | a • x + u ∈ T} = ENNReal.ofReal ((|a|^2)⁻¹) * volume T := by
  change volume ((a • ·) ⁻¹' ((fun p => p + u) ⁻¹' T)) = _
  rw [Measure.volume_eq_prod, Measure.addHaar_preimage_smul _ ha, measure_preimage_add_right,
    Module.finrank_prod, Module.finrank_self, abs_inv, abs_pow]

private theorem one_slice (T C : Set P) (u v : P) {a : ℝ} (ha : a ≠ 0)
    {A : Set P} (hA : ∀ x ∈ A, v ∈ C ∧ a • x + u ∈ T) :
    volume A ≤ C.indicator (fun _ => ENNReal.ofReal ((|a|^2)⁻¹) * volume T) v := by
  by_cases hv : v ∈ C
  · rw [indicator_of_mem hv, ← translated_column T u ha]
    exact measure_mono fun x hx => (hA x hx).2
  · have e : A = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => hv (hA x hx).1
    rw [e, measure_empty]
    exact bot_le

private theorem column_bound {T : Set P} (hm : MeasurableSet T)
    (z : P) {k : ℤ × ℤ} (hk : k ≠ (0,0)) :
    volume {g ∈ MatrixBox | move g z k ∈ T} ≤ ENNReal.ofReal ((height k ^ 2)⁻¹) * volume T := by
  have he : MeasurableSet {g ∈ MatrixBox | move g z k ∈ T} :=
    measurable_matrixBox.inter (hm.preimage (show Measurable (fun g => move g z k) by
      unfold move; fun_prop))
  have hk' := height_ge hk
  unfold height at hk' ⊢
  let c := ENNReal.ofReal (1/100)
  have hc : c ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  rw [Measure.volume_eq_prod]
  rcases le_total |(k.2 : ℝ)| |(k.1 : ℝ)| with h | h
  · rw [max_eq_left h] at hk' ⊢
    have hne : (k.1 : ℝ) ≠ 0 := by intro e; rw [e, abs_zero] at hk'; linarith
    rw [Measure.prod_apply_symm he]
    let t := ENNReal.ofReal ((|(k.1 : ℝ)| ^ 2)⁻¹) * volume T
    refine le_trans (b := ∫⁻ v, Col₂.indicator (fun _ => t) v ∂volume) ?_ ?_
    · apply lintegral_mono
      intro v
      refine one_slice T Col₂ ((k.2 : ℝ) • v + z) v hne ?_
      intro x hx
      exact ⟨hx.1.2, by rw [← add_assoc]; exact hx.2⟩
    · rw [lintegral_indicator_const (show MeasurableSet Col₂ from measurableSet_Icc.prod measurableSet_Icc), cols_volume.2]
      exact (mul_le_mul_right hc t).trans_eq (mul_one t)
  · rw [max_eq_right h] at hk' ⊢
    have hne : (k.2 : ℝ) ≠ 0 := by intro e; rw [e, abs_zero] at hk'; linarith
    rw [Measure.prod_apply he]
    let t := ENNReal.ofReal ((|(k.2 : ℝ)| ^ 2)⁻¹) * volume T
    refine le_trans (b := ∫⁻ v, Col₁.indicator (fun _ => t) v ∂volume) ?_ ?_
    · apply lintegral_mono
      intro v
      refine one_slice T Col₁ ((k.1 : ℝ) • v + z) v hne ?_
      intro x hx
      exact ⟨hx.1.1, by rw [← add_assoc, add_comm ((k.2 : ℝ) • x)]; exact hx.2⟩
    · rw [lintegral_indicator_const (show MeasurableSet Col₁ from measurableSet_Icc.prod measurableSet_Icc), cols_volume.1]
      exact (mul_le_mul_right hc t).trans_eq (mul_one t)

private def hit (F : Set P) (z : P) (k : ℤ × ℤ) : Set Mat :=
  {g ∈ MatrixBox | k ≠ (0,0) ∧ move g z k ∈ F}

private theorem hit_bound {F : Set P} (hF : MeasurableSet F) (z : P) (k : ℤ × ℤ) :
    volume (hit F z k) ≤ ∫⁻ y in F, kernel z k y := by
  by_cases hk : k = (0,0)
  · simp [hit, hk]
  unfold kernel
  rw [lintegral_indicator_const (measurable_annulus z k), Measure.restrict_apply (measurable_annulus z k)]
  refine le_trans (measure_mono ?_) (column_bound ((measurable_annulus z k).inter hF) z hk)
  rintro g ⟨hg, _, hgy⟩
  have hb := move_rad hg z k
  exact ⟨hg, ⟨(height_ge hk).trans hb.1, hb⟩, hgy⟩

/-- Uniform in the translation z. This is the union-bound consequence
of the density estimate for nonzero differences in §2. -/
theorem extra_points_bound {F : Set (ℝ × ℝ)} (hF : MeasurableSet F) (z : ℝ × ℝ) :
    volume {g ∈ MatrixBox | ∃ m n : ℤ, (m,n) ≠ (0,0) ∧
      (frame (g.1,g.2,z)).point m n ∈ F} ≤ 36 * volume F := by
  have hm (k : ℤ × ℤ) : Measurable (kernel z k) :=
    measurable_const.indicator (measurable_annulus _ _)
  have he : {g ∈ MatrixBox | ∃ m n : ℤ, (m,n) ≠ (0,0) ∧
      (frame (g.1,g.2,z)).point m n ∈ F} ⊆ ⋃ k, hit F z k := by
    rintro g ⟨hg, m, n, hne, h⟩
    exact mem_iUnion.mpr ⟨(m,n), hg, hne, by rwa [move_eq]⟩
  refine (measure_mono he).trans ((measure_iUnion_le _).trans ?_)
  refine (tsum_le_tsum (f := fun k => volume (hit F z k)) (g := fun k => ∫⁻ y in F, kernel z k y) (hit_bound hF z)).trans ?_
  rw [← lintegral_tsum (fun k => (hm k).aemeasurable), ← setLIntegral_const]
  exact lintegral_mono fun y => kernel_sum z y

private theorem marked_slice {Q η : ℝ} (hW : MeasurableSet (W Q η))
    (hE : MeasurableSet (E Q η)) (hF : volume (W Q η ∪ E Q η) ≤ 1 / 720000)
    {z : P} (hz : z ∈ W Q η) :
    (1 / 20000 : ℝ≥0∞) ≤ volume {g : Mat | (g.1,g.2,z) ∈ Marked Q η} := by
  let T := {g : Mat | (g.1,g.2,z) ∈ Marked Q η}
  let U := {g ∈ MatrixBox | ∃ m n : ℤ, (m,n) ≠ (0,0) ∧
    (frame (g.1,g.2,z)).point m n ∈ W Q η ∪ E Q η}
  have hsub : MatrixBox ⊆ T ∪ U := by
    intro g hg
    by_cases h : g ∈ U
    · exact Or.inr h
    · exact Or.inl ⟨hg, hz, fun m n hne hmem => h ⟨hg, m, n, hne, hmem⟩⟩
  have hb : volume U ≤ ENNReal.ofReal (1/20000) := by
    refine (extra_points_bound (hW.union hE) z).trans ?_
    have hF' : volume (W Q η ∪ E Q η) ≤ ENNReal.ofReal (1/720000) := by
      rwa [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    refine le_trans (mul_le_mul_right hF' 36) ?_
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hc : volume MatrixBox ≤ volume T + ENNReal.ofReal (1/20000) :=
    ((measure_mono hsub).trans (measure_union_le _ _)).trans (add_le_add le_rfl hb)
  refine le_trans ?_ (tsub_le_iff_right.mpr hc)
  apply ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top
  rw [matrix_volume, ← show ENNReal.ofReal (1/20000) = (1/20000 : ℝ≥0∞) by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat],
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- A positive fraction of the translation window gives genuinely good
frames. The marked point is unique even modulo changes of basis. -/
theorem marked_volume {Q η : ℝ} (hW : MeasurableSet (W Q η))
    (hE : MeasurableSet (E Q η)) (hF : volume (W Q η ∪ E Q η) ≤ 1 / 720000) :
    (1 / 20000 : ℝ≥0∞) * volume (W Q η) ≤ volume (Marked Q η) := by
  let e : Mat × P ≃ᵐ Raw := MeasurableEquiv.prodAssoc
  have he : MeasurePreserving e volume volume := volume_preserving_prodAssoc
  have hm := measurableSet_marked hW hE
  rw [← he.measure_preimage hm.nullMeasurableSet, Measure.volume_eq_prod Mat P,
    Measure.prod_apply_symm (e.measurable hm), ← lintegral_indicator_const hW]
  apply lintegral_mono
  intro z
  by_cases hz : z ∈ W Q η
  · rw [indicator_of_mem hz]
    exact marked_slice hW hE hF hz
  · rw [indicator_of_notMem hz]
    exact bot_le

end HyperbolicCorners.Shear
