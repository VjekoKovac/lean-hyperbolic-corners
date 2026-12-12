module

public import HyperbolicCorners.Auto.Entropy
public import HyperbolicCorners.Auto.RandomGrids

/-!
# Constructing the entropy profile

We write a line in coordinates `(u,x)`, where `x` is the coordinate being
averaged. The shift and the other coordinate are integrated against a
finite measure `ρ` that includes the reciprocal mass normalization.
The grid space is ordered as `(x,s,u)`. These conventions work for either leg.
-/

@[expose] public section

namespace HyperbolicCorners.RandomGrid

open MeasureTheory Set
noncomputable section

/-- All averages with mesh at most `R` are supported in this interval. -/
def expanded (R : ℝ) : Set ℝ := Icc (-R) (2 * R)

theorem avg_support {R h : ℝ} (hh : 0 < h) (hr : h ≤ R)
    {f : ℝ → ℝ} (hs : ∀ x ∉ Icc 0 R, f x = 0) (s : ℝ) :
    ∀ x ∉ expanded R, avg h s f x = 0 := by
  intro x hx
  unfold avg
  rw [setIntegral_eq_zero_of_forall_eq_zero, zero_div]
  intro y hy
  apply hs
  rintro ⟨hl, hu⟩
  apply hx
  obtain ⟨hx₁, hx₂⟩ := mem_cell hh s x
  obtain ⟨hy₁, hy₂⟩ := hy
  exact ⟨by linarith, by linarith⟩

/-- Integrate by summing over the disjoint half-open cells. -/
theorem partition_integral {h : ℝ} (hh : 0 < h) (s : ℝ) {f : ℝ → ℝ} (hi : Integrable f) :
    (∫ x, f x) = ∑' k : ℤ, ∫ x in cell h s (s + k * h), f x := by
  let I := fun k : ℤ => cell h s (s + k * h)
  have he (k : ℤ) (x : ℝ) : x ∈ I k ↔ ⌊(x - s) / h⌋ = k := by
    have hl : left h s (s + k * h) = s + k * h := by
      unfold left
      rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hh.ne', Int.floor_intCast]
    unfold I cell
    rw [hl, mem_Ico, Int.floor_eq_iff, le_div_iff₀ hh, div_lt_iff₀ hh]
    constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨by linarith, by linarith⟩
  have hu : ⋃ k, I k = univ := by
    exact eq_univ_of_forall fun x => mem_iUnion.mpr ⟨_, (he _ x).mpr rfl⟩
  have hd : Pairwise (Function.onFun Disjoint I) := by
    intro i j hij
    exact disjoint_left.mpr fun x hi hj => hij (((he i x).mp hi).symm.trans ((he j x).mp hj))
  have hs := integral_iUnion (fun k : ℤ => measurable_cell h s (s + k * h)) hd hi.integrableOn
  change (∫ x in ⋃ k, I k, f x) = _ at hs
  rw [hu, setIntegral_univ] at hs
  exact hs

theorem line_mass {R h : ℝ} (hh : 0 < h) (hr : h ≤ R) {f : ℝ → ℝ} (hi : Integrable f)
    (hs : ∀ x ∉ Icc 0 R, f x = 0) (s : ℝ) :
    (∫ x in expanded R, avg h s f x) = ∫ x, f x := by
  let _ : IsFiniteMeasure (volume.restrict (expanded R)) := by unfold expanded; infer_instance
  have ha : IntegrableOn (avg h s f) (expanded R) :=
    avg_integrable _ measurable_const measurable_id _ hi
  have hav := ha.integrable_of_forall_notMem_eq_zero (avg_support hh hr hs s)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (avg_support hh hr hs s),
    partition_integral hh s hav, partition_integral hh s hi]
  refine tsum_congr fun k => ?_
  let _ : IsFiniteMeasure (volume.restrict (cell h s (s + k * h))) := by
    unfold cell
    infer_instance
  exact avg_mass hh hi (measurable_cell _ _ _) (fun _ hx => (cell_eq hh hx).subset)

/-- Vanishing of the correction, with the sum over all parents performed. -/
theorem line_correction {R h H : ℝ} (hh : 0 < h) (hH : 0 < H) (hr : h ≤ R) (hR : H ≤ R)
    {n : ℕ} (hm : H = (n : ℝ) * h) {f : ℝ → ℝ} (hi : Integrable f)
    (hs : ∀ x ∉ Icc 0 R, f x = 0) (s : ℝ) (w : ℝ → ℝ)
    (hw : IntegrableOn (fun x => w (avg H s f x) * (avg h s f x - avg H s f x)) (expanded R)) :
    (∫ x in expanded R, w (avg H s f x) * (avg h s f x - avg H s f x)) = 0 := by
  let g := fun x => w (avg H s f x) * (avg h s f x - avg H s f x)
  have hg : ∀ x ∉ expanded R, g x = 0 := by
    intro x hx
    dsimp [g]
    rw [avg_support hh hr hs s x hx, avg_support hH hR hs s x hx, sub_zero, mul_zero]
  have hi' := hw.integrable_of_forall_notMem_eq_zero hg
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hg, partition_integral hH s hi']
  simp_rw [avg_correction hh hH hm _ _ hi w]
  simp

/-- A fine average can exceed its parent by at most the ratio of their lengths. -/
theorem avg_le_ratio {h H : ℝ} (hh : 0 < h) (hH : 0 < H)
    {n : ℕ} (hm : H = (n : ℝ) * h) (s x : ℝ) {f : ℝ → ℝ} (hi : Integrable f)
    (hf : ∀ y, 0 ≤ f y) :
    avg h s f x ≤ (H / h) * avg H s f x := by
  have he := setIntegral_mono_set (hi.integrableOn (s := cell H s x))
    (ae_of_all _ hf) (ae_of_all _ (fun _ => @nested h H hh hH n hm s x _))
  unfold avg
  rw [div_mul_eq_mul_div, mul_div_cancel₀ _ hH.ne']
  exact div_le_div_of_nonneg_right he hh.le

/-- The factor `p log p` stays bounded up to zero. -/
theorem log_mass_bound {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) : |Real.log p| * p ≤ 1 := by
  rw [abs_of_nonpos (Real.log_nonpos hp hp1)]
  have he := entropyGap_nonneg hp (by norm_num : (0 : ℝ) < 1)
  simp only [entropyGap, div_one] at he
  linarith

theorem correction_bound {p q a : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hq : 0 ≤ q) (ha : 0 ≤ a) (h : q ≤ a * p) :
    |(Real.log p + 1) * (q - p)| ≤ (a + 1) * 2 := by
  have hsub : |q - p| ≤ (a + 1) * p := by
    rw [abs_sub_le_iff]
    constructor <;> nlinarith
  have hlog : |Real.log p + 1| * p ≤ 2 := by
    have h' := mul_le_mul_of_nonneg_right (abs_add_le (Real.log p) 1) hp
    rw [abs_one] at h'
    linarith [log_mass_bound hp hp1]
  rw [abs_mul]
  calc
    _ ≤ |Real.log p + 1| * ((a + 1) * p) :=
      mul_le_mul_of_nonneg_left hsub (abs_nonneg _)
    _ = (a + 1) * (|Real.log p + 1| * p) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)

/-- Average a measurable family of functions on lines. -/
theorem family_measurable {f : ℝ × ℝ → ℝ} (hf : Measurable f) (h : ℝ) :
    Measurable (fun z : GridSpace => avg h z.2.1 (fun t => f (z.2.2, t)) z.1) := by
  let S := {w : GridSpace × ℝ | w.2 ∈ cell h w.1.2.1 w.1.1}
  have hS : MeasurableSet S := measurable_same
    (measurable_fst.comp (measurable_snd.comp measurable_fst))
    (measurable_fst.comp measurable_fst) measurable_snd h
  have he : Measurable (fun w : GridSpace × ℝ => f (w.1.2.2, w.2)) :=
    hf.comp ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have hm := (he.indicator hS).stronglyMeasurable.integral_prod_right' (ν := volume)
  have hx (z : GridSpace) :
      (fun y => S.indicator (fun w => f (w.1.2.2, w.2)) (z, y)) =
        (cell h z.2.1 z.1).indicator (fun t => f (z.2.2, t)) := by
    ext y
    by_cases h' : y ∈ cell h z.2.1 z.1 <;> simp [S, h']
  simp_rw [hx, integral_indicator (measurable_cell _ _ _)] at hm
  exact hm.measurable.div_const h

/-- Line data for the grid construction. The shift and the coordinate
held fixed are distributed according to `ρ`, with the reciprocal area
normalization included. The total integral of the unaveraged function is 1. -/
structure LineFamily (R δ : ℝ) (N : ℤ) where
  scale : (2 : ℝ) ^ N ≤ R
  density : 0 < δ
  ρ : Measure (ℝ × ℝ)
  finite : IsFiniteMeasure ρ
  volume_bound : ρ.real univ ≤ 1 / (δ * R)
  f : ℝ × ℝ → ℝ
  measurable : Measurable f
  rangeF : ∀ z, 0 ≤ f z ∧ f z ≤ 1
  support : ∀ u x, x ∉ Icc 0 R → f (u, x) = 0
  normalized : (∫ z, (∫ x, f (z.2, x)) ∂ρ) = 1

/-- Truncate the level at the coarsest grid. -/
def mesh (N i : ℤ) : ℝ := 2 ^ min i N

theorem mesh_pos (N i : ℤ) : 0 < mesh N i := by unfold mesh; positivity

theorem mesh_ratio {i j : ℤ} (hij : i ≤ j) (N : ℤ) :
    ∃ n : ℕ, mesh N j = (n : ℝ) * mesh N i := by
  refine ⟨2 ^ (min j N - min i N).toNat, ?_⟩
  have he : min i N ≤ min j N := min_le_min_right _ hij
  unfold mesh
  rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast,
    Int.toNat_of_nonneg (sub_nonneg.mpr he), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    sub_add_cancel]

namespace LineFamily

variable {R δ : ℝ} {N : ℤ} (D : LineFamily R δ N)

include D in
theorem R_pos : 0 < R := lt_of_lt_of_le (by positivity) D.scale

include D in
theorem mesh_le (i : ℤ) : mesh N i ≤ R :=
  (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (min_le_right i N)).trans D.scale

theorem slice_integrable (u : ℝ) : Integrable (fun x => D.f (u, x)) := by
  have hm : Measurable (fun x => D.f (u, x)) := D.measurable.comp
    (measurable_const.prodMk measurable_id)
  have hi : IntegrableOn (fun x => D.f (u, x)) (Icc 0 R) :=
    (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun x => by
      simp only [Real.norm_eq_abs, abs_of_nonneg (D.rangeF (u, x)).1]
      exact (D.rangeF (u, x)).2)
  exact hi.integrable_of_forall_notMem_eq_zero (D.support u)

def ν : Measure GridSpace := (volume.restrict (expanded R)).prod D.ρ

instance finite_ν : IsFiniteMeasure D.ν := by
  let _ := D.finite
  unfold ν expanded
  infer_instance

theorem volume_ν : D.ν.real univ ≤ 3 / δ := by
  have hR := D.R_pos
  have hδ := D.density
  let _ := D.finite
  unfold ν
  rw [← univ_prod_univ, measureReal_prod_prod, measureReal_restrict_apply_univ,
    expanded, Real.volume_real_Icc, max_eq_left (by linarith)]
  apply (mul_le_mul_of_nonneg_left D.volume_bound (by linarith : 0 ≤ 2 * R - -R)).trans
  apply le_of_eq
  field_simp
  ring

/-- Actual shifted averages, ordered as (spatial coordinate, shift, other coordinate). -/
def F (i : ℤ) (z : GridSpace) := avg (mesh N i) z.2.1 (fun t => D.f (z.2.2, t)) z.1

theorem measurable_F (i : ℤ) : Measurable (D.F i) := family_measurable D.measurable _

theorem F_range (i : ℤ) (z : GridSpace) : 0 ≤ D.F i z ∧ D.F i z ≤ 1 :=
  avg_range (mesh_pos _ _) _ _ (D.slice_integrable _) (fun _ => D.rangeF _)

theorem F_int (i : ℤ) : Integrable (D.F i) D.ν :=
  (integrable_const (1 : ℝ)).mono' (D.measurable_F i).aestronglyMeasurable
    (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (D.F_range i z).1]
      exact (D.F_range i z).2)

theorem F_entropy (i : ℤ) : Integrable (fun z => D.F i z * Real.log (D.F i z)) D.ν := by
  have hm := (D.measurable_F i).mul (D.measurable_F i).log
  refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (D.F_range i z).1, mul_comm]
  exact log_mass_bound (D.F_range i z).1 (D.F_range i z).2

theorem F_mass (i : ℤ) : (∫ z, D.F i z ∂D.ν) = 1 := by
  let _ := D.finite
  rw [ν, integral_prod_symm _ (D.F_int i), ← D.normalized]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  exact line_mass (mesh_pos N i) (D.mesh_le i) (D.slice_integrable z.2)
    (D.support z.2) z.1

theorem F_ratio {i j : ℤ} (hij : i ≤ j) (z : GridSpace) :
    D.F i z ≤ mesh N j / mesh N i * D.F j z := by
  obtain ⟨n, hn⟩ := mesh_ratio hij N
  exact avg_le_ratio (mesh_pos _ _) (mesh_pos _ _) hn _ _ (D.slice_integrable _)
    (fun _ => (D.rangeF _).1)

theorem F_zero {i j : ℤ} (hij : i ≤ j) (z : GridSpace) (hz : D.F j z = 0) : D.F i z = 0 := by
  have h := D.F_ratio hij z
  rw [hz, mul_zero] at h
  exact le_antisymm h (D.F_range i z).1

theorem correction_int {i j : ℤ} (hij : i ≤ j) :
    Integrable (fun z => (Real.log (D.F j z) + 1) * (D.F i z - D.F j z)) D.ν := by
  have hm := ((D.measurable_F j).log.add_const 1).mul ((D.measurable_F i).sub (D.measurable_F j))
  refine (integrable_const ((mesh N j / mesh N i + 1) * 2)).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs]
  exact correction_bound (D.F_range j z).1 (D.F_range j z).2 (D.F_range i z).1
    (div_nonneg (mesh_pos _ _).le (mesh_pos _ _).le) (D.F_ratio hij z)

theorem correction_zero {i j : ℤ} (hij : i ≤ j) :
    (∫ z, (Real.log (D.F j z) + 1) * (D.F i z - D.F j z) ∂D.ν) = 0 := by
  let _ := D.finite
  obtain ⟨n, hn⟩ := mesh_ratio hij N
  have hi := D.correction_int hij
  unfold ν at hi ⊢
  rw [integral_prod_symm _ hi]
  apply integral_eq_zero_of_ae
  filter_upwards [hi.prod_left_ae] with z hz
  exact line_correction (mesh_pos N i) (mesh_pos N j) (D.mesh_le i) (D.mesh_le j)
    hn (D.slice_integrable z.2) (D.support z.2) z.1 (fun p => Real.log p + 1) hz

/-- All the budget and nesting hypotheses in the entropy argument, realized
on the actual dyadic grids. -/
def toProfile : GridProfile δ where
  ν := D.ν
  finite := D.finite_ν
  volume := D.volume_ν
  F := D.F
  measurable := D.measurable_F
  rangeF := D.F_range
  mass := D.F_mass
  integrable := D.F_int
  integrable_entropy := D.F_entropy
  zero_parent := fun _ _ hij => D.F_zero hij
  correction_int := fun _ _ hij => D.correction_int hij
  correction_zero := fun _ _ hij => D.correction_zero hij

end LineFamily
end
end HyperbolicCorners.RandomGrid
