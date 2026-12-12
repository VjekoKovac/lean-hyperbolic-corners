module

public import HyperbolicCorners.Auto.RandomGrids

/-!
# Displacements staying in their parent interval

Section 3.2 of Bulj and Kovač. Fubini with the symmetric relation
"belongs to the same parent cell" handles all the parents on one line
at once. The endpoint set can have infinite measure.
-/

@[expose] public section
noncomputable section
namespace HyperbolicCorners.RandomGrid
open MeasureTheory Set
open scoped ENNReal

private def kernel (h s : ℝ) (f : ℝ → ℝ) (S : Set ℝ) (x y : ℝ) : ℝ :=
  (cell h s x ∩ S).indicator (fun _ => f x) y

private theorem target_finite (h s x : ℝ) (S : Set ℝ) :
    volume (cell h s x ∩ S) ≠ ⊤ := by
  refine ((measure_mono inter_subset_left).trans_lt ?_).ne
  unfold cell
  exact measure_Ico_lt_top

private theorem kernel_mass (h s x : ℝ) (f : ℝ → ℝ)
    {S : Set ℝ} (hS : MeasurableSet S) :
    (∫ y, kernel h s f S x y) = f x * volume.real (cell h s x ∩ S) := by
  unfold kernel
  rw [integral_indicator_const _ ((measurable_cell _ _ _).inter hS), smul_eq_mul, mul_comm]

private theorem kernel_integrable {h : ℝ} (hh : 0 < h) (s : ℝ)
    {f : ℝ → ℝ} (hi : Integrable f) {S : Set ℝ} (hS : MeasurableSet S) :
    Integrable (Function.uncurry (kernel h s f S)) (volume.prod volume) := by
  have hm : AEStronglyMeasurable (Function.uncurry (kernel h s f S)) (volume.prod volume) := by
    have e : Function.uncurry (kernel h s f S) =
        {z : ℝ × ℝ | z.2 ∈ cell h s z.1 ∩ S}.indicator (fun z => f z.1) := by
      rfl
    rw [e]
    exact (hi.aestronglyMeasurable.comp_fst).indicator
      ((measurable_same measurable_const measurable_fst measurable_snd h).inter
        (measurable_snd hS))
  apply (integrable_prod_iff hm).mpr
  constructor
  · refine ae_of_all _ fun x => ?_
    exact (integrable_indicator_iff ((measurable_cell h s x).inter hS)).mpr
      (integrableOn_const (C := f x) (target_finite h s x S))
  · apply (hi.norm.mul_const h).mono_nonneg hm.norm.integral_prod_right'
      (ae_of_all _ (fun x => integral_nonneg (fun _ => norm_nonneg _)))
    refine ae_of_all _ fun x => ?_
    have he (y : ℝ) : ‖kernel h s f S x y‖ = kernel h s (fun t => ‖f t‖) S x y := by
      by_cases hy : y ∈ cell h s x ∩ S <;> simp [kernel, hy]
    simp only [Function.uncurry_apply_pair, he, kernel_mass _ _ _ _ hS]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    apply le_trans _ (cell_volume hh s x).le
    exact measureReal_mono inter_subset_left (by unfold cell; exact measure_Ico_lt_top.ne)

/-- A line integral with cell intersection length as weight can be evaluated
exactly using the average on each cell. -/
theorem line_target_mass {h : ℝ} (hh : 0 < h) (s : ℝ)
    {f : ℝ → ℝ} (hi : Integrable f) {S : Set ℝ} (hS : MeasurableSet S) :
    Integrable (fun x => f x * volume.real (cell h s x ∩ S)) ∧
    (∫ x, f x * volume.real (cell h s x ∩ S)) = h * ∫ y in S, avg h s f y := by
  have hk := kernel_integrable hh s hi hS
  have hi' := hk.integral_prod_left
  simp only [Function.uncurry_apply_pair, kernel_mass _ _ _ _ hS] at hi'
  refine ⟨hi', ?_⟩
  have he (y : ℝ) : (∫ x, kernel h s f S x y) = h * S.indicator (avg h s f) y := by
    by_cases hy : y ∈ S
    · have hfun : (fun x => kernel h s f S x y) = (cell h s y).indicator f := by
        ext x
        by_cases hx : x ∈ cell h s y
        · exact (indicator_of_mem (show y ∈ cell h s x ∩ S from ⟨(same_cell hh).mpr hx, hy⟩) (fun _ => f x)).trans
            (indicator_of_mem hx f).symm
        · have hn : y ∉ cell h s x ∩ S := fun hz => hx ((same_cell hh).mp hz.1)
          exact (indicator_of_notMem hn (fun _ => f x)).trans (indicator_of_notMem hx f).symm
      rw [hfun, integral_indicator (measurable_cell _ _ _), indicator_of_mem hy]
      unfold avg
      rw [mul_div_cancel₀ _ hh.ne']
    · rw [indicator_of_notMem hy, mul_zero]
      have hzero (x : ℝ) : kernel h s f S x y = 0 :=
        indicator_of_notMem (show y ∉ cell h s x ∩ S from fun hz => hy hz.2) _
      simp [hzero]
  have hswap := integral_integral_swap hk
  simp only [kernel_mass _ _ _ _ hS, he, integral_const_mul, integral_indicator hS] at hswap
  exact hswap

/-- Domination for any displacement law, expressed by its pointwise
chance `p x` of staying in the parent and landing inside `S`. -/
theorem line_displacement (s : ℝ) {b C : ℝ} (hb : 0 < b) (_hC : 0 ≤ C)
    {f : ℝ → ℝ} (hi : Integrable f) (hf : ∀ x, 0 ≤ f x)
    {S : Set ℝ} (hS : MeasurableSet S) {p : ℝ → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hbound : ∀ x, p x ≤ (C / b) * volume.real (cell (32*b) s x ∩ S)) :
    (∫ x, f x * p x) ≤ 32*C * ∫ y in S, avg (32*b) s f y := by
  obtain ⟨hI, he⟩ := line_target_mass (show 0 < 32*b by positivity) s hi hS
  calc
    _ ≤ ∫ x, C / b * (f x * volume.real (cell (32*b) s x ∩ S)) := by
      apply integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (hf x) (hp x))
        (hI.const_mul _)
      refine ae_of_all _ fun x => ?_
      exact (mul_le_mul_of_nonneg_left (hbound x) (hf x)).trans_eq (mul_left_comm _ _ _)
    _ = _ := by
      rw [integral_const_mul, he]
      field_simp

/-- A displacement with density bounded by `C / b` in the sense of measures.
The parameter may enter through any measurable map, including the reciprocal. -/
theorem line_displacement_law (s : ℝ) {b C : ℝ} (hb : 0 < b) (hC : 0 ≤ C)
    {f : ℝ → ℝ} (hi : Integrable f) (hf : ∀ x, 0 ≤ f x)
    {S : Set ℝ} (hS : MeasurableSet S) {μ : Measure ℝ} {d : ℝ → ℝ}
    (hd : ∀ T : Set ℝ, MeasurableSet T → volume T ≠ ⊤ →
      μ.real {u | d u ∈ T} ≤ C / b * volume.real T) :
    (∫ x, f x * μ.real {u | x + d u ∈ cell (32*b) s x ∩ S}) ≤
      32*C * ∫ y in S, avg (32*b) s f y := by
  refine line_displacement s hb hC hi hf hS (fun _ => measureReal_nonneg) ?_
  intro x
  have hm := (measurable_cell (32*b) s x).inter hS
  have hm' := measurePreserving_add_left (volume : Measure ℝ) x
  have hh := hd _ (hm'.measurable hm)
    (by rw [hm'.measure_preimage hm.nullMeasurableSet]; exact target_finite _ _ _ _)
  rw [hm'.measureReal_preimage hm.nullMeasurableSet] at hh
  exact hh

/-- The same estimate for an ordinary Lebesgue density `u`. -/
theorem line_displacement_density (s : ℝ) {b C : ℝ} (hb : 0 < b) (hC : 0 ≤ C)
    {f : ℝ → ℝ} (hi : Integrable f) (hf : ∀ x, 0 ≤ f x)
    {S : Set ℝ} (hS : MeasurableSet S) {u : ℝ → ℝ}
    (hu : ∀ t, 0 ≤ u t ∧ u t ≤ C / b) :
    (∫ x, f x * ∫ t, (cell (32*b) s x ∩ S).indicator (fun _ => (1 : ℝ)) (x+t) * u t) ≤
      32*C * ∫ y in S, avg (32*b) s f y := by
  refine line_displacement s hb hC hi hf hS
    (fun _ => integral_nonneg (fun t => mul_nonneg
      (indicator_nonneg (fun _ _ => zero_le_one) _) (hu t).1)) ?_
  intro x
  let T := cell (32*b) s x ∩ S
  let U := (fun t : ℝ => x+t) ⁻¹' T
  have hm : MeasurableSet T := (measurable_cell (32*b) s x).inter hS
  have hm' := measurePreserving_add_left (volume : Measure ℝ) x
  have hU : MeasurableSet U := hm'.measurable hm
  have hU' : volume U ≠ ⊤ := by
    unfold U
    rw [hm'.measure_preimage hm.nullMeasurableSet]
    exact target_finite _ _ _ _
  have hI : Integrable (U.indicator (fun _ => C / b)) :=
    (integrable_indicator_iff hU).mpr (integrableOn_const (C := C/b) hU')
  calc
    _ ≤ ∫ t, U.indicator (fun _ => C/b) t := by
      refine integral_mono_of_nonneg (ae_of_all _ (fun t => mul_nonneg
        (indicator_nonneg (fun _ _ => zero_le_one) _) (hu t).1)) hI ?_
      refine ae_of_all _ fun t => ?_
      change T.indicator (fun _ => (1 : ℝ)) (x+t) * u t ≤ U.indicator _ t
      by_cases h : x + t ∈ T
      · rw [indicator_of_mem h, indicator_of_mem (show t ∈ U from h), one_mul]
        exact (hu t).2
      · rw [indicator_of_notMem h, indicator_of_notMem (show t ∉ U from h), zero_mul]
    _ = _ := by
      rw [integral_indicator_const _ hU, smul_eq_mul, mul_comm, show volume.real U = volume.real T
        from hm'.measureReal_preimage hm.nullMeasurableSet]

end HyperbolicCorners.RandomGrid
