module

public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Shifted grids on a line

Section 3 averages an indicator in a single coordinate, keeping the other
one fixed. These lemmas use a positive mesh `h`, a shift `s`, and the
half-open convention of the paper. They apply whenever the parent mesh
is an integer multiple of the fine mesh, in particular at dyadic scales.
-/

@[expose] public section

namespace HyperbolicCorners.RandomGrid

open MeasureTheory Set
noncomputable section

/-- Left endpoint of the cell containing `x`. -/
def left (h s x : ℝ) : ℝ := s + (⌊(x - s) / h⌋ : ℝ) * h

/-- Cell of length `h` starting at `left h s x`. -/
def cell (h s x : ℝ) : Set ℝ := Ico (left h s x) (left h s x + h)

/-- The average on that cell, acting on a single line. -/
def avg (h s : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ y in cell h s x, f y) / h

theorem mem_cell {h : ℝ} (hh : 0 < h) (s x : ℝ) : x ∈ cell h s x := by
  have ha := (le_div_iff₀ hh).mp (Int.floor_le ((x - s) / h))
  have hb := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one ((x - s) / h))
  unfold cell left
  exact ⟨by linarith, by linarith⟩

theorem cell_eq {h s x y : ℝ} (hh : 0 < h) (hy : y ∈ cell h s x) :
    cell h s y = cell h s x := by
  have he : ⌊(y - s) / h⌋ = ⌊(x - s) / h⌋ := by
    obtain ⟨hy₁, hy₂⟩ := hy
    unfold left at hy₁ hy₂
    exact Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hh).mpr (by linarith),
      (div_lt_iff₀ hh).mpr (by linarith)⟩
  unfold cell left
  rw [he]

theorem same_cell {h s x y : ℝ} (hh : 0 < h) : y ∈ cell h s x ↔ x ∈ cell h s y := by
  constructor <;> intro hy <;> rw [cell_eq hh hy] <;> exact mem_cell hh _ _

theorem avg_constant {h s x y : ℝ} (hh : 0 < h) (hy : y ∈ cell h s x) (f : ℝ → ℝ) :
    avg h s f y = avg h s f x := by
  unfold avg
  rw [cell_eq hh hy]

theorem cell_volume {h : ℝ} (hh : 0 < h) (s x : ℝ) : volume.real (cell h s x) = h := by
  unfold cell
  rw [Real.volume_real_Ico, add_sub_cancel_left, max_eq_left hh.le]

theorem avg_range {h : ℝ} (hh : 0 < h) (s x : ℝ) {f : ℝ → ℝ}
    (hi : Integrable f) (hf : ∀ t, 0 ≤ f t ∧ f t ≤ 1) :
    0 ≤ avg h s f x ∧ avg h s f x ≤ 1 := by
  let _ : IsFiniteMeasure (volume.restrict (cell h s x)) := by unfold cell; infer_instance
  unfold avg
  constructor
  · exact div_nonneg (integral_nonneg (fun t => (hf t).1)) hh.le
  · rw [div_le_iff₀ hh, one_mul]
    have he := integral_mono (hi.integrableOn (s := cell h s x)) (integrable_const (1 : ℝ))
      (fun t => (hf t).2)
    rw [setIntegral_const, cell_volume hh, smul_eq_mul, mul_one] at he
    exact he

/-- Integer divisibility of the meshes ensures nesting even at boundaries. -/
theorem nested {h H : ℝ} (hh : 0 < h) (hH : 0 < H)
    {n : ℕ} (hm : H = (n : ℝ) * h) (s x : ℝ) :
    cell h s x ⊆ cell H s x := by
  let k := ⌊(x - s) / H⌋ * (n : ℤ)
  have he : left H s x = s + (k : ℝ) * h := by
    unfold left k
    rw [Int.cast_mul, Int.cast_natCast, mul_assoc, ← hm]
  have he' : left H s x + H = s + ((k + n : ℤ) : ℝ) * h := by
    rw [he, Int.cast_add, Int.cast_natCast, hm]
    ring
  obtain ⟨hx, hx'⟩ := mem_cell hH s x
  rw [he] at hx
  rw [he'] at hx'
  have ha : k ≤ ⌊(x - s) / h⌋ :=
    Int.le_floor.mpr ((le_div_iff₀ hh).mpr (by linarith))
  have hb : ⌊(x - s) / h⌋ < k + n :=
    Int.floor_lt.mpr ((div_lt_iff₀ hh).mpr (by linarith))
  have ha' := mul_le_mul_of_nonneg_right (Int.cast_le (R := ℝ) |>.mpr ha) hh.le
  have hb' : (⌊(x - s) / h⌋ : ℝ) + 1 ≤ ((k + n : ℤ) : ℝ) := by
    exact_mod_cast (show ⌊(x - s) / h⌋ + 1 ≤ k + n by omega)
  have hc := mul_le_mul_of_nonneg_right hb' hh.le
  intro y hy
  obtain ⟨hy₁, hy₂⟩ := hy
  unfold left at hy₁ hy₂
  unfold cell
  rw [he', he]
  exact ⟨by linarith, by linarith⟩

theorem nested_dyadic (i j : ℤ) (hij : i ≤ j) (s x : ℝ) :
    cell (2 ^ i) s x ⊆ cell (2 ^ j) s x := by
  apply nested (by positivity) (by positivity) (n := 2 ^ (j - i).toNat)
  rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast,
    Int.toNat_of_nonneg (sub_nonneg.mpr hij), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    sub_add_cancel]

theorem left_measurable {Ω : Type*} [MeasurableSpace Ω] {s x : Ω → ℝ}
    (hs : Measurable s) (hx : Measurable x) (h : ℝ) :
    Measurable (fun z => left h (s z) (x z)) := by
  have hk : Measurable (fun z => (⌊(x z - s z) / h⌋ : ℝ)) :=
    (measurable_of_countable (fun k : ℤ => (k : ℝ))).comp (((hx.sub hs).div_const h).floor)
  exact hs.add (hk.mul_const h)

theorem measurable_same {Ω : Type*} [MeasurableSpace Ω] {s x y : Ω → ℝ}
    (hs : Measurable s) (hx : Measurable x) (hy : Measurable y) (h : ℝ) :
    MeasurableSet {z | y z ∈ cell h (s z) (x z)} :=
  (measurableSet_le (left_measurable hs hx h) hy).inter
    (measurableSet_lt hy ((left_measurable hs hx h).add_const h))

theorem measurable_cell (h s x : ℝ) : MeasurableSet (cell h s x) := measurableSet_Ico

private theorem factor_indicator {Ω : Type*} (s x : Ω → ℝ) (h : ℝ) (f : ℝ → ℝ) :
    Function.uncurry (fun z y => (cell h (s z) (x z)).indicator f y) =
      {w : Ω × ℝ | w.2 ∈ cell h (s w.1) (x w.1)}.indicator (fun w => f w.2) := by
  ext ⟨z, y⟩
  by_cases hy : y ∈ cell h (s z) (x z) <;> simp [hy]

private theorem integrable_kernel {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {s x : Ω → ℝ} (hs : Measurable s) (hx : Measurable x)
    (h : ℝ) {f : ℝ → ℝ} (hi : Integrable f) :
    Integrable (Function.uncurry (fun z y => (cell h (s z) (x z)).indicator f y))
      (μ.prod volume) := by
  rw [factor_indicator]
  exact (hi.comp_snd μ).indicator
    (measurable_same (hs.comp measurable_fst) (hx.comp measurable_fst) measurable_snd h)

/-- Measurability in both shift and sampling position. -/
theorem avg_measurable {Ω : Type*} [MeasurableSpace Ω] {s x : Ω → ℝ}
    (hs : Measurable s) (hx : Measurable x) (h : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun z => avg h (s z) f (x z)) := by
  have hm : Measurable (Function.uncurry (fun z y => (cell h (s z) (x z)).indicator f y)) := by
    rw [factor_indicator]
    exact (hf.comp measurable_snd).indicator
      (measurable_same (hs.comp measurable_fst) (hx.comp measurable_fst) measurable_snd h)
  have he := hm.stronglyMeasurable.integral_prod_right (ν := volume)
  simp_rw [integral_indicator (measurable_cell _ _ _)] at he
  exact he.measurable.div_const h

theorem avg_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {s x : Ω → ℝ} (hs : Measurable s) (hx : Measurable x)
    (h : ℝ) {f : ℝ → ℝ} (hi : Integrable f) :
    Integrable (fun z => avg h (s z) f (x z)) μ := by
  have he := (integrable_kernel μ hs hx h hi).integral_prod_left
  simp only [Function.uncurry_apply_pair, integral_indicator (measurable_cell _ _ _)] at he
  exact he.div_const h

/-- The average preserves the integral over each finite-measure union of cells. -/
theorem avg_mass {h s : ℝ} (hh : 0 < h) {f : ℝ → ℝ} (hi : Integrable f)
    {I : Set ℝ} (hI : MeasurableSet I) [IsFiniteMeasure (volume.restrict I)]
    (hs : ∀ x ∈ I, cell h s x ⊆ I) :
    (∫ x in I, avg h s f x) = ∫ x in I, f x := by
  have inner (y : ℝ) : (∫ x in I, (cell h s x).indicator f y) = h * I.indicator f y := by
    by_cases hy : y ∈ I
    · have hfun : (fun x => (cell h s x).indicator f y) =
          (cell h s y).indicator (fun _ => f y) := by
        ext x
        by_cases hx : x ∈ cell h s y
        · rw [indicator_of_mem ((same_cell hh).mpr hx), indicator_of_mem hx]
        · rw [indicator_of_notMem (mt (same_cell hh).mp hx), indicator_of_notMem hx]
      rw [hfun, setIntegral_indicator (measurable_cell _ _ _), inter_eq_right.mpr (hs y hy),
        setIntegral_const, cell_volume hh, smul_eq_mul, indicator_of_mem hy]
    · rw [indicator_of_notMem hy, mul_zero]
      exact setIntegral_eq_zero_of_forall_eq_zero (fun x hx =>
        indicator_of_notMem (show y ∉ cell h s x from fun hyx => hy (hs x hx hyx)) _)
  have hc := integral_integral_swap
    (integrable_kernel (volume.restrict I) (measurable_const (a := s)) measurable_id h hi)
  simp only [id_eq, integral_indicator (measurable_cell _ _ _), inner, integral_const_mul,
    integral_indicator hI] at hc
  unfold avg
  rw [integral_div, hc, mul_div_cancel_left₀ _ hh.ne']

/-- The averaging identity used for the entropy increment. -/
theorem avg_parent {h H : ℝ} (hh : 0 < h) (hH : 0 < H)
    {n : ℕ} (hm : H = (n : ℝ) * h) (s x : ℝ) {f : ℝ → ℝ} (hi : Integrable f) :
    (∫ t in cell H s x, avg h s f t) = H * avg H s f x := by
  let _ : IsFiniteMeasure (volume.restrict (cell H s x)) := by unfold cell; infer_instance
  rw [avg_mass hh hi (measurable_cell _ _ _) (fun t ht =>
    (nested hh hH hm s t).trans (cell_eq hH ht).subset)]
  unfold avg
  rw [mul_div_cancel₀ _ hH.ne']

/-- There is no positive fine average in a zero-density parent. -/
theorem avg_zero_parent {h H : ℝ} (hh : 0 < h) (hH : 0 < H)
    {n : ℕ} (hm : H = (n : ℝ) * h) (s x : ℝ) {f : ℝ → ℝ} (hi : Integrable f)
    (hf : ∀ y, 0 ≤ f y) (hz : avg H s f x = 0) : avg h s f x = 0 := by
  have he := setIntegral_mono_set (hi.integrableOn (s := cell H s x))
    (ae_of_all _ hf) (ae_of_all _ (fun _ => @nested h H hh hH n hm s x _))
  unfold avg at hz ⊢
  have hz' := (div_eq_zero_iff.mp hz).resolve_right hH.ne'
  rw [le_antisymm (he.trans hz'.le) (integral_nonneg hf), zero_div]

/-- Vanishing of the parent-measurable linear correction on a parent. -/
theorem avg_correction {h H : ℝ} (hh : 0 < h) (hH : 0 < H)
    {n : ℕ} (hm : H = (n : ℝ) * h) (s x : ℝ) {f : ℝ → ℝ} (hi : Integrable f)
    (w : ℝ → ℝ) :
    (∫ t in cell H s x, w (avg H s f t) * (avg h s f t - avg H s f t)) = 0 := by
  let _ : IsFiniteMeasure (volume.restrict (cell H s x)) := by unfold cell; infer_instance
  have ha : IntegrableOn (avg h s f) (cell H s x) :=
    avg_integrable _ measurable_const measurable_id _ hi
  calc
    _ = ∫ t in cell H s x, w (avg H s f x) * (avg h s f t - avg H s f x) := by
      refine setIntegral_congr_fun (measurable_cell _ _ _) ?_
      intro t ht
      dsimp only
      rw [avg_constant hH ht]
    _ = 0 := by
      rw [integral_const_mul, integral_sub ha (integrable_const _),
        avg_parent hh hH hm s x hi, setIntegral_const, cell_volume hH, smul_eq_mul, sub_self,
        mul_zero]

/-! ## Random shifts -/

theorem left_periodic {h : ℝ} (hh : 0 < h) (s x : ℝ) :
    left h (s + h) x = left h s x := by
  have he : (x - (s + h)) / h = (x - s) / h - 1 := by field_simp; ring
  unfold left
  rw [he, Int.floor_sub_one, Int.cast_sub, Int.cast_one]
  ring

theorem left_on_period {h s x : ℝ} (hh : 0 < h) (hs : s ∈ Ioc (x - h) x) :
    left h s x = s := by
  have hk : ⌊(x - s) / h⌋ = 0 := by
    obtain ⟨hl, hr⟩ := hs
    rw [Int.floor_eq_iff, Int.cast_zero]
    exact ⟨div_nonneg (by linarith) hh.le, (div_lt_iff₀ hh).mpr (by linarith)⟩
  simp [left, hk]

/-- Integration of a periodic indicator over a whole number of periods.
The right-hand side uses a convenient choice of period ending at `x`. -/
theorem period_sum {h : ℝ} (hh : 0 < h) (n : ℕ) (x : ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) (hp : ∀ s, s + h ∈ S ↔ s ∈ S) (a : ℝ) :
    (∫ s in Ico 0 ((n : ℝ) * h), S.indicator (fun _ => a) s) =
      n * ∫ s in Ioc (x - h) x, S.indicator (fun _ => a) s := by
  let F := S.indicator (fun _ => a)
  have he : Function.Periodic F h := by
    intro s
    by_cases hs : s ∈ S <;> simp [F, hp s, hs]
  have hi (r t : ℝ) : IntervalIntegrable F volume r t := by
    rw [intervalIntegrable_iff]
    exact (intervalIntegrable_iff.mp (intervalIntegrable_const (c := a))).indicator hS
  have hsum := he.intervalIntegral_add_zsmul_eq n 0 hi
  simp only [zero_add, zsmul_eq_mul, Int.cast_natCast] at hsum
  have hper := he.intervalIntegral_add_eq 0 (x - h)
  rw [zero_add, sub_add_cancel] at hper
  rw [hper, intervalIntegral.integral_of_le (by positivity),
    intervalIntegral.integral_of_le (by linarith)] at hsum
  rw [integral_Ico_eq_integral_Ioc]
  exact hsum

/-- At each fixed point, the phase measured from the left endpoint is
uniform over the cell. The integral is taken before division by `n h`. -/
theorem phase_tail {h a : ℝ} (hh : 0 < h) (ha : 0 ≤ a) (ha' : a ≤ h)
    (n : ℕ) (x : ℝ) :
    (∫ s in Ico 0 ((n : ℝ) * h), {t | a ≤ x - left h t x}.indicator (fun _ => (1 : ℝ)) s) =
      (n : ℝ) * (h - a) := by
  let S := {t | a ≤ x - left h t x}
  have hS : MeasurableSet S := measurableSet_le measurable_const
    (measurable_const.sub (left_measurable measurable_id measurable_const h))
  have hp (s : ℝ) : s + h ∈ S ↔ s ∈ S := by simp [S, left_periodic hh]
  have he : Ioc (x - h) x ∩ S = Ioc (x - h) (x - a) := by
    ext s
    constructor
    · rintro ⟨hs, hs'⟩
      change a ≤ x - left h s x at hs'
      rw [left_on_period hh hs] at hs'
      exact ⟨hs.1, by linarith⟩
    · rintro ⟨hl, hr⟩
      have hs : s ∈ Ioc (x - h) x := ⟨hl, by linarith⟩
      refine ⟨hs, ?_⟩
      change a ≤ x - left h s x
      rw [left_on_period hh hs]
      linarith
  rw [period_sum hh n x hS hp, setIntegral_indicator hS, he, setIntegral_const,
    Real.volume_real_Ioc, max_eq_left (by linarith), smul_eq_mul, mul_one]
  ring

/-- The measure of shifts putting `x` and `y` in the same interval. -/
theorem shared_cell_integral {h : ℝ} (hh : 0 < h) (n : ℕ) (x y : ℝ) (f : ℝ → ℝ) :
    (∫ s in Ico 0 ((n : ℝ) * h), (cell h s x).indicator f y) =
      (n : ℝ) * (max (h - |x - y|) 0 * f y) := by
  let S := {s | y ∈ cell h s x}
  have hS : MeasurableSet S := measurable_same measurable_id measurable_const measurable_const h
  have hp (s : ℝ) : s + h ∈ S ↔ s ∈ S := by simp [S, cell, left_periodic hh]
  have hfun : (fun s => (cell h s x).indicator f y) = S.indicator (fun _ => f y) := by
    ext s
    by_cases hy : y ∈ cell h s x <;> simp [S, hy]
  have he : Ioc (x - h) x ∩ S = Ioc (x - h) x ∩ Ioc (y - h) y := by
    ext s
    simp only [mem_inter_iff]
    refine and_congr_right fun hs => ?_
    change y ∈ Ico (left h s x) (left h s x + h) ↔ _
    rw [left_on_period hh hs, mem_Ico, mem_Ioc]
    constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨by linarith, by linarith⟩
  have hl : min x y - max (x - h) (y - h) = h - |x - y| := by
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left hxy, max_eq_right (by linarith), abs_of_nonpos (by linarith)]
      ring
    · rw [min_eq_right hyx, max_eq_left (by linarith), abs_of_nonneg (by linarith)]
      ring
  rw [hfun, period_sum hh n x hS hp, setIntegral_indicator hS, he, Ioc_inter_Ioc,
    setIntegral_const, Real.volume_real_Ioc, hl, smul_eq_mul]

/-- The triangular probability density `τ_h` in the paper. -/
def tent (h v : ℝ) : ℝ := h⁻¹ * max (1 - |v| / h) 0

/-- Averaging over a uniform shift in any positive integral number of mesh
lengths is exactly convolution against the tent density. -/
theorem shift_average {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n)
    (x : ℝ) {f : ℝ → ℝ} (hi : Integrable f) :
    (∫ s in Ico 0 ((n : ℝ) * h), avg h s f x) / ((n : ℝ) * h) =
      ∫ y, tent h (x - y) * f y := by
  have hc := integral_integral_swap
    (integrable_kernel (volume.restrict (Ico 0 ((n : ℝ) * h))) measurable_id
      (measurable_const (a := x)) h hi)
  simp only [id_eq, integral_indicator (measurable_cell _ _ _), shared_cell_integral hh n x] at hc
  have hn' : 0 < (n : ℝ) := by positivity
  unfold avg
  rw [integral_div, hc, ← integral_div, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only [tent]
  have hmax : max (1 - |x - y| / h) 0 = max (h - |x - y|) 0 / h := by
    rw [← max_div_div_right hh.le, zero_div, sub_div, div_self hh.ne']
  rw [hmax]
  field_simp

end
end HyperbolicCorners.RandomGrid
