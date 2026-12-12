module

public import HyperbolicCorners.Auto.Frames
public import HyperbolicCorners.Auto.Law
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! # The areas of the two regions and reduction of the lattice translation -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace HyperbolicCorners.Shear

private def window (l r c : ℝ) : Set (ℝ × ℝ) :=
  {p | l < p.1 ∧ p.1 < r ∧ |p.1 * p.2| < c}

private theorem measurable_window (l r c : ℝ) : MeasurableSet (window l r c) :=
  (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_const).inter
      (measurableSet_lt (continuous_abs.measurable.comp
        (measurable_fst.mul measurable_snd)) measurable_const))

/-- Integrate vertical sections of length 2c/x over x in (l,r). -/
private theorem window_area {l r c : ℝ} (hl : 0 < l) (hlr : l ≤ r) (hc : 0 < c) :
    volume (window l r c) = ENNReal.ofReal (2 * c * Real.log (r / l)) := by
  let f (x : ℝ) := -c / x
  let g (x : ℝ) := c / x
  have he : window l r c = regionBetween f g (Ioo l r) := by
    ext ⟨x, y⟩
    change (l < x ∧ x < r ∧ |x * y| < c) ↔
      (l < x ∧ x < r) ∧ -c / x < y ∧ y < c / x
    by_cases h : l < x
    · have hx := hl.trans h
      rw [abs_lt, div_lt_iff₀ hx, lt_div_iff₀ hx, mul_comm y x, and_assoc]
    · simp [h]
  have cont (v : ℝ) : ContinuousOn (fun x => v / x) (Icc l r) :=
    continuousOn_const.div continuousOn_id (fun _ hx => (hl.trans_le hx.1).ne')
  have hf : IntegrableOn f (Ioo l r) volume :=
    (cont (-c)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hg : IntegrableOn g (Ioo l r) volume :=
    (cont c).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hfg (x : ℝ) (hx : x ∈ Ioo l r) : f x ≤ g x :=
    div_le_div_of_nonneg_right (by linarith) (hl.trans hx.1).le
  have hdiff : g - f = fun x => 2 * c * x⁻¹ := by
    ext x
    dsimp [f, g]
    simp only [div_eq_mul_inv]
    ring
  rw [he, Measure.volume_eq_prod, volume_regionBetween_eq_integral hf hg measurableSet_Ioo hfg,
    hdiff, MeasureTheory.integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hlr, integral_inv_of_pos hl (hl.trans_le hlr)]

/-- Area of the witness region. -/
theorem volume_W {Q α : ℝ} (hQ : 1 < Q) (hα : 0 < α) :
    volume (W Q (α / Real.log Q)) = ENNReal.ofReal (2 * α) := by
  have hq : 0 < Q := by linarith
  have hlog := Real.log_pos hQ
  have hswap : MeasurePreserving Prod.swap
      (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) := Measure.measurePreserving_swap
  have he : W Q (α / Real.log Q) =
      Prod.swap ⁻¹' window (1 / Q ^ 3) (1 / Q ^ 2) (α / Real.log Q) := by
    ext ⟨x,y⟩
    simp only [W, window, mem_preimage, mem_ofPred, Prod.fst_swap, Prod.snd_swap, mul_comm x y]
  have hle : 1 / Q ^ 3 ≤ 1 / Q ^ 2 :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_right₀ hQ.le (by decide))
  rw [he, hswap.measure_preimage (measurable_window _ _ _).nullMeasurableSet,
    window_area (by positivity) hle (div_pos hα hlog),
    show 1 / Q ^ 2 / (1 / Q ^ 3) = Q by field_simp]
  congr 1
  field_simp

/-- Area of the excluded region. -/
theorem volume_E {Q α : ℝ} (hQ : 1 < Q) (hα : 0 < α) :
    volume (E Q (α / Real.log Q)) = ENNReal.ofReal (20 * α) := by
  have hq : 0 < Q := by linarith
  have hlog := Real.log_pos hQ
  have hle : Q ^ 3 ≤ Q ^ 8 := pow_le_pow_right₀ hQ.le (by decide)
  change volume (window (Q ^ 3) (Q ^ 8) (2 * (α / Real.log Q))) = _
  rw [window_area (by positivity) hle (by positivity), show Q ^ 8 / Q ^ 3 = Q ^ 5 by field_simp,
    Real.log_pow]
  congr 1
  push_cast
  field_simp
  ring

private theorem shift_related (x : Raw) (m n : ℤ) :
    Related x (x.1, x.2.1, (frame x).point m n) := by
  unfold Related
  ext p
  constructor
  · rintro ⟨i, j, rfl⟩
    refine ⟨i - m, j - n, ?_⟩
    apply Prod.ext <;> dsimp [Frame.point,frame] <;> push_cast <;> ring
  · rintro ⟨i, j, rfl⟩
    refine ⟨i + m, j + n, ?_⟩
    apply Prod.ext <;> dsimp [Frame.point,frame] <;> push_cast <;> ring

/-- Reduce the coordinates of the translation in the given basis modulo
one, retaining both basis columns and all lattice points. -/
theorem bound_shift {x : Raw} (hx : Valid x) (h1 : ‖x.1‖ ≤ 2) (h2 : ‖x.2.1‖ ≤ 2) :
    ∃ y : Raw, Valid y ∧ Related x y ∧ ‖y‖ ≤ 4 := by
  let G := frame x
  let r := (G.d * G.u - G.b * G.v) / G.det
  let s := (G.a * G.v - G.c * G.u) / G.det
  have hd : G.det ≠ 0 := (lt_of_lt_of_le zero_lt_one hx.1).ne'
  have hu : G.a * r + G.b * s = G.u := by
    dsimp [r, s]
    field_simp
    unfold Frame.det
    ring
  have hv : G.c * r + G.d * s = G.v := by
    dsimp [r, s]
    field_simp
    unfold Frame.det
    ring
  let u := G.point (-⌊r⌋) (-⌊s⌋)
  have he : u = Int.fract r • x.1 + Int.fract s • x.2.1 := by
    apply Prod.ext
    · change G.a * ↑(-⌊r⌋) + G.b * ↑(-⌊s⌋) + G.u =
        Int.fract r * G.a + Int.fract s * G.b
      rw [← hu]
      unfold Int.fract
      push_cast
      ring
    · change G.c * ↑(-⌊r⌋) + G.d * ↑(-⌊s⌋) + G.v =
        Int.fract r * G.c + Int.fract s * G.d
      rw [← hv]
      unfold Int.fract
      push_cast
      ring
  have hnorm (p : ℝ × ℝ) (a : ℝ) (h : ‖p‖ ≤ 2) : ‖Int.fract a • p‖ ≤ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg a)]
    exact (mul_le_of_le_one_left (norm_nonneg p) (Int.fract_lt_one a).le).trans h
  have hu' : ‖u‖ ≤ 4 := by
    rw [he]
    exact (norm_add_le ..).trans ((add_le_add (hnorm _ r h1) (hnorm _ s h2)).trans (by norm_num))
  refine ⟨(x.1, x.2.1, u), hx, shift_related x (-⌊r⌋) (-⌊s⌋), ?_⟩
  rw [Prod.norm_def, max_le_iff]
  refine ⟨h1.trans (by norm_num), ?_⟩
  rw [Prod.norm_def, max_le_iff]
  exact ⟨h2.trans (by norm_num), hu'⟩

end HyperbolicCorners.Shear
