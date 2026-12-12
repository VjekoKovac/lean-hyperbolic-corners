module

public import HyperbolicCorners.Defs
public import HyperbolicCorners.Auto.RandomGrids
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FunProp

/-!
# Localization and the two smoothing scales

Section 4.1 of Bulj and Kovač. We average over translates of the unit
square instead of summing over a tiling. The larger concentric squares
of side 16 then have overlap integral exactly 256. Compactness makes
the smoothed product vanish at a sufficiently fine positive mesh.
-/

@[expose] public section

noncomputable section
namespace HyperbolicCorners.Smoothing
open Set MeasureTheory RandomGrid
open scoped ENNReal

/-- Tent average of a line slice. -/
def conv (h x : ℝ) (f : ℝ → ℝ) : ℝ := ∫ t, tent h (x-t) * f t

/-- The averaged product at the starting point p. Here b is the
horizontal scale, and its reciprocal is the vertical scale. -/
def smoothed (ν : Measure ℝ) (A : Set (ℝ × ℝ)) (b ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ u, conv (ε*b) (p.1+b*u) (fun t => A.indicator (fun _ => 1) (t,p.2)) *
    conv (ε*b⁻¹) (p.2+b⁻¹/u) (fun t => A.indicator (fun _ => 1) (p.1,t)) ∂ν

/-- Closed square of radius r in the sup norm. -/
def box (r : ℝ) (z : ℝ × ℝ) : Set (ℝ × ℝ) :=
  Icc (z.1-r) (z.1+r) ×ˢ Icc (z.2-r) (z.2+r)

/-- The local analytic estimate after pairing with a test indicator
inside the corner-free set. Both indicators are supported on the same
square of side 16. -/
def LocalIndicatorEstimate (ν : Measure ℝ) (C σ : ℝ) : Prop :=
  ∀ A U : Set (ℝ × ℝ), IsCompact A → CornerFree A → (∃ z, A ⊆ box 8 z) →
    IsCompact U → U ⊆ A → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∫ p in U, smoothed ν A 1 ε p) ≤ C * ε ^ σ * volume.real A

variable {A U : Set (ℝ × ℝ)} {ν : Measure ℝ} {C σ b ε : ℝ}

/-! ## Support and compactness -/

theorem tent_zero {h x : ℝ} (hh : 0 < h) (hx : h ≤ |x|) : tent h x = 0 := by
  have hb : 1 - |x| / h ≤ 0 := sub_nonpos.mpr ((one_le_div hh).mpr hx)
  rw [tent, max_eq_right hb, mul_zero]

theorem conv_congr {h x : ℝ} (hh : 0 < h) {f g : ℝ → ℝ}
    (hfg : ∀ t, |t-x| < h → f t = g t) : conv h x f = conv h x g := by
  unfold conv
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  dsimp only
  by_cases ht : |t-x| < h
  · rw [hfg t ht]
  · rw [tent_zero hh (by rw [abs_sub_comm]; exact le_of_not_gt ht), zero_mul, zero_mul]

theorem conv_eq_zero {h x : ℝ} (hh : 0 < h) {f : ℝ → ℝ}
    (hf : ∀ t, |t-x| < h → f t = 0) : conv h x f = 0 := by
  rw [conv_congr hh (g := fun _ => 0) hf]
  simp [conv]

/-- Compactness gives a single radius that works for all base points
and all displacements with parameter between one and two. -/
theorem corner_margin (hA : IsCompact A) (hf : CornerFree A) :
    ∃ r : ℝ, 0 < r ∧ ∀ p ∈ A, ∀ u ∈ Icc (1 : ℝ) 2, ∀ s t : ℝ,
      |s - (p.1+u)| < r → |t - (p.2+1/u)| < r → (s,p.2) ∈ A → (p.1,t) ∉ A := by
  let L : (ℝ × ℝ) × ((ℝ × ℝ) × ℝ) → (ℝ × ℝ) :=
    fun w => (w.2.1.1 + w.2.2 + w.1.1, w.2.1.2)
  let R : (ℝ × ℝ) × ((ℝ × ℝ) × ℝ) → (ℝ × ℝ) :=
    fun w => (w.2.1.1, w.2.1.2 + 1 / max 1 w.2.2 + w.1.2)
  have hl : Continuous L := by unfold L; fun_prop
  have hr : Continuous R := by
    unfold R
    fun_prop (disch := intro w; exact (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne')
  let B := (L ⁻¹' A) ∩ (R ⁻¹' A)
  have hB : IsOpen Bᶜ := ((hA.isClosed.preimage hl).inter (hA.isClosed.preimage hr)).isOpen_compl
  have hsub : ({(0,0)} : Set (ℝ × ℝ)) ×ˢ (A ×ˢ Icc (1 : ℝ) 2) ⊆ Bᶜ := by
    rintro ⟨w,p,u⟩ ⟨hw,hp,hu⟩ ⟨ha,hb⟩
    obtain rfl : w = (0,0) := hw
    have hu' : 1 ≤ u := hu.1
    apply hf p.1 p.2 u (by linarith) hp
    · simpa [L] using ha
    · simpa [R, max_eq_right hu'] using hb
  obtain ⟨S, T, hS, _, h₀, hT, hST⟩ :=
    generalized_tube_lemma isCompact_singleton (hA.prod isCompact_Icc) hB hsub
  obtain ⟨r, hr', hrS⟩ := Metric.isOpen_iff.mp hS (0,0) (h₀ rfl)
  refine ⟨r, hr', ?_⟩
  intro p hp u hu s t hs ht ha hb
  let w := (s - (p.1+u), t - (p.2+1/u))
  have hw : w ∈ S := hrS (by
    simp only [Metric.mem_ball, Prod.dist_eq, w, Real.dist_eq, sub_zero, max_lt_iff]
    exact ⟨hs,ht⟩)
  have hu' : 1 ≤ u := hu.1
  apply hST (a := (w,p,u)) ⟨hw, hT ⟨hp,hu⟩⟩
  constructor
  · simpa [L, w] using ha
  · simpa [R, w, max_eq_right hu'] using hb

/-- One may compare two *positive* smoothing scales, however small
the coarse scale is, without any limiting argument at zero. -/
theorem vanishing (hν : ∀ᵐ u ∂ν, u ∈ Icc 1 2) (hA : IsCompact A)
    (hf : CornerFree A) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ ∀ p ∈ A, smoothed ν A 1 η p = 0 := by
  obtain ⟨r, hr, hm⟩ := corner_margin hA hf
  let η := min r ε
  have hη : 0 < η := lt_min hr he
  have hη' : η ≤ r := min_le_left _ _
  refine ⟨η, hη, min_le_right _ _, ?_⟩
  intro p hp
  unfold smoothed
  simp only [one_mul, mul_one, inv_one]
  apply integral_eq_zero_of_ae
  filter_upwards [hν] with u hu
  rw [Pi.zero_apply, mul_eq_zero]
  by_cases hx : ∃ s, |s-(p.1+u)| < η ∧ (s,p.2) ∈ A
  · obtain ⟨s, hs, hsa⟩ := hx
    right
    exact conv_eq_zero hη fun t ht =>
      indicator_of_notMem (hm p hp u hu s t (hs.trans_le hη') (ht.trans_le hη') hsa) _
  · left
    exact conv_eq_zero hη fun s hs =>
      indicator_of_notMem (fun hsa => hx ⟨s, hs, hsa⟩) _

/-! ## Positivity, measurability and finiteness -/

theorem conv_nonneg {h : ℝ} (hh : 0 < h) (x : ℝ) {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) :
    0 ≤ conv h x f :=
  integral_nonneg fun t => mul_nonneg
    (mul_nonneg (inv_nonneg.mpr hh.le) (le_max_right _ _)) (hf t)

theorem conv_le_two {h : ℝ} (hh : 0 < h) (x : ℝ) {f : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ f t ∧ f t ≤ 1) : conv h x f ≤ 2 := by
  let I := Icc (x-h) (x+h)
  have hi : Integrable (I.indicator (fun _ => h⁻¹)) :=
    IntegrableOn.integrable_indicator (integrable_const h⁻¹ (μ := volume.restrict (Icc (x-h) (x+h))))
      measurableSet_Icc
  have hn (t : ℝ) : 0 ≤ tent h (x-t) :=
    mul_nonneg (inv_nonneg.mpr hh.le) (le_max_right _ _)
  have hu (t : ℝ) : tent h (x-t) * f t ≤ I.indicator (fun _ => h⁻¹) t := by
    by_cases ht : t ∈ I
    · rw [indicator_of_mem ht]
      refine (mul_le_of_le_one_right (hn t) (hf t).2).trans ?_
      apply mul_le_of_le_one_right (inv_nonneg.mpr hh.le)
      exact max_le (sub_le_self _ (div_nonneg (abs_nonneg _) hh.le)) zero_le_one
    · have hzero : h ≤ |x-t| := by
        by_contra! h
        obtain ⟨ha,hb⟩ := abs_lt.mp h
        exact ht ⟨by linarith, by linarith⟩
      rw [indicator_of_notMem ht, tent_zero hh hzero, zero_mul]
  have hnn : ∀ t, 0 ≤ tent h (x-t) * f t := fun t => mul_nonneg (hn _) (hf t).1
  refine (integral_mono_of_nonneg (ae_of_all _ hnn) hi (ae_of_all _ hu)).trans_eq ?_
  unfold I
  rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith),
    smul_eq_mul]
  field_simp
  ring

theorem conv_measurable {Ω : Type} [MeasurableSpace Ω] {x : Ω → ℝ}
    (hx : Measurable x) (h : ℝ) {f : Ω → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) : Measurable (fun z => conv h (x z) (f z)) := by
  have hm : Measurable (Function.uncurry (fun z t => tent h (x z-t) * f z t)) := by
    have ht : Measurable (fun p : Ω × ℝ => tent h (x p.1-p.2)) := by
      unfold tent
      fun_prop
    exact ht.mul hf
  exact hm.stronglyMeasurable.integral_prod_right.measurable

theorem smoothed_measurable [SFinite ν] (hA : MeasurableSet A) (b ε : ℝ) :
    Measurable (smoothed ν A b ε) := by
  let f := A.indicator (fun _ => (1 : ℝ))
  have hm : Measurable f := measurable_const.indicator hA
  have hl : Measurable (fun z : (ℝ × ℝ) × ℝ =>
      conv (ε*b) (z.1.1 + b*z.2) (fun t => f (t,z.1.2))) :=
    conv_measurable (by fun_prop) _ (hm.comp (show Measurable
      (fun p : ((ℝ × ℝ) × ℝ) × ℝ => (p.2,p.1.1.2)) by fun_prop))
  have hr : Measurable (fun z : (ℝ × ℝ) × ℝ =>
      conv (ε*b⁻¹) (z.1.2 + b⁻¹/z.2) (fun t => f (z.1.1,t))) :=
    conv_measurable (by fun_prop) _ (hm.comp (show Measurable
      (fun p : ((ℝ × ℝ) × ℝ) × ℝ => (p.1.1.1,p.2)) by fun_prop))
  exact (hl.mul hr).stronglyMeasurable.integral_prod_right'.measurable

theorem smoothed_nonneg (ν : Measure ℝ) (A : Set (ℝ × ℝ)) (hb : 0 < b) (he : 0 < ε)
    (p : ℝ × ℝ) : 0 ≤ smoothed ν A b ε p := by
  have hn (p : ℝ × ℝ) : 0 ≤ A.indicator (fun _ => (1 : ℝ)) p :=
    indicator_nonneg (fun _ _ => zero_le_one) p
  apply integral_nonneg
  intro u
  exact mul_nonneg (conv_nonneg (mul_pos he hb) _ (fun t => hn (t,p.2)))
    (conv_nonneg (mul_pos he (inv_pos.mpr hb)) _ (fun t => hn (p.1,t)))

theorem smoothed_le_four [IsProbabilityMeasure ν] (A : Set (ℝ × ℝ))
    (hb : 0 < b) (he : 0 < ε) (p : ℝ × ℝ) : smoothed ν A b ε p ≤ 4 := by
  have hn (p : ℝ × ℝ) : 0 ≤ A.indicator (fun _ => (1 : ℝ)) p ∧
      A.indicator (fun _ => (1 : ℝ)) p ≤ 1 := by by_cases h : p ∈ A <;> simp [h]
  unfold smoothed
  refine le_trans (integral_mono_of_nonneg ?_ (integrable_const (4 : ℝ)) ?_) (by simp)
  · refine ae_of_all _ fun u => ?_
    exact mul_nonneg (conv_nonneg (mul_pos he hb) _ (fun t => (hn (t,p.2)).1))
      (conv_nonneg (mul_pos he (inv_pos.mpr hb)) _ (fun t => (hn (p.1,t)).1))
  · refine ae_of_all _ fun u => ?_
    exact (mul_le_mul (conv_le_two (mul_pos he hb) _ (fun t => hn (t,p.2)))
      (conv_le_two (mul_pos he (inv_pos.mpr hb)) _ (fun t => hn (p.1,t)))
      (conv_nonneg (by positivity) _ (fun t => (hn (p.1,t)).1)) (by norm_num)).trans
        (by norm_num)

theorem smoothed_integrable [IsProbabilityMeasure ν] (hA : MeasurableSet A)
    (hU : IsCompact U) (hb : 0 < b) (he : 0 < ε) : IntegrableOn (smoothed ν A b ε) U := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU.measure_lt_top.ne
  refine (integrable_const (4 : ℝ)).mono'
    (smoothed_measurable hA b ε).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (smoothed_nonneg ν A hb he _)]
  exact smoothed_le_four A hb he p

/-! ## The factor b disappears by reciprocal scaling -/

private def dilate (hb : 0 < b) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (b*p.1, b⁻¹*p.2)
  invFun p := (b⁻¹*p.1, b*p.2)
  left_inv p := by simp [hb.ne']
  right_inv p := by simp [hb.ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem dilate_preserving (hb : 0 < b) :
    MeasurePreserving (dilate hb) volume volume := by
  refine ⟨(dilate hb).measurable, ?_⟩
  rw [Measure.volume_eq_prod]
  symm
  apply Measure.prod_eq
  intro s t hs ht
  rw [Measure.map_apply (dilate hb).measurable (hs.prod ht)]
  change (volume.prod volume) (((b * ·) ⁻¹' s) ×ˢ ((b⁻¹ * ·) ⁻¹' t)) = _
  rw [Measure.prod_prod, Real.volume_preimage_mul_left hb.ne',
    Real.volume_preimage_mul_left (inv_ne_zero hb.ne'), mul_mul_mul_comm,
    ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, inv_inv, inv_mul_cancel₀ hb.ne',
    abs_one, ENNReal.ofReal_one, one_mul]

private theorem dilate_cornerFree (hb : 0 < b) (hf : CornerFree A) :
    CornerFree (dilate hb ⁻¹' A) := by
  intro x y t ht ha hx hy
  refine hf (b*x) (b⁻¹*y) (b*t) (mul_pos hb ht) ha ?_ ?_
  · rw [← mul_add]
    exact hx
  · rw [show b⁻¹*y+1/(b*t) = b⁻¹*(y+1/t) by field_simp]
    exact hy

theorem conv_scale (hb : 0 < b) (ε x : ℝ) (f : ℝ → ℝ) :
    conv (ε*b) (b*x) f = conv ε x (fun y => f (b*y)) := by
  have ht (y : ℝ) : tent (ε*b) (b*x-b*y) = b⁻¹ * tent ε (x-y) := by
    unfold tent
    rw [← mul_sub, abs_mul, abs_of_pos hb, mul_comm ε b, mul_div_mul_left _ _ hb.ne',
      mul_inv, mul_assoc]
  have hi := Measure.integral_comp_mul_left (fun t => tent (ε*b) (b*x-t)*f t) b
  simp only [ht, mul_assoc, integral_const_mul, abs_of_pos (inv_pos.mpr hb), smul_eq_mul] at hi
  exact mul_left_cancel₀ (inv_ne_zero hb.ne') hi.symm

private theorem smoothed_scale (ν : Measure ℝ) (A : Set (ℝ × ℝ)) (hb : 0 < b)
    (ε : ℝ) (p : ℝ × ℝ) :
    smoothed ν A b ε (dilate hb p) = smoothed ν (dilate hb ⁻¹' A) 1 ε p := by
  unfold smoothed
  simp only [show dilate hb p = (b*p.1,b⁻¹*p.2) from rfl, inv_one, mul_one, one_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  dsimp only
  rw [← mul_add, show b⁻¹*p.2 + b⁻¹/u = b⁻¹*(p.2+1/u) by rw [mul_add,mul_one_div],
    conv_scale hb, conv_scale (inv_pos.mpr hb)]
  have he (q : ℝ × ℝ) :
      (dilate hb ⁻¹' A).indicator (fun _ => (1 : ℝ)) q =
        A.indicator (fun _ => 1) (b*q.1,b⁻¹*q.2) :=
    indicator_comp_right (s := A) (dilate hb) (g := fun _ => (1 : ℝ))
  simp only [he]

/-! ## The continuous unit square average -/

theorem compact_box (r : ℝ) (z : ℝ × ℝ) : IsCompact (box r z) :=
  isCompact_Icc.prod isCompact_Icc

private theorem box_volume {r : ℝ} (hr : 0 ≤ r) (z : ℝ × ℝ) :
    volume (box r z) = ENNReal.ofReal ((2*r)^2) := by
  rw [box, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    show z.1+r-(z.1-r) = 2*r by ring, show z.2+r-(z.2-r) = 2*r by ring,
    ← ENNReal.ofReal_mul (by positivity), sq]

private theorem box_average {r : ℝ} (hr : 0 ≤ r) (A : Set (ℝ × ℝ))
    {f : (ℝ × ℝ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, ∫⁻ p in A ∩ box r z, f p) = ENNReal.ofReal ((2*r)^2) * ∫⁻ p in A, f p := by
  let g (z p : ℝ × ℝ) := (box r z).indicator f p
  have hm : Measurable (Function.uncurry g) := by
    let B : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {w | w.2 ∈ box r w.1}
    have hB : MeasurableSet B :=
      ((measurableSet_le (measurable_fst.fst.sub_const _) measurable_snd.fst).inter
        (measurableSet_le measurable_snd.fst (measurable_fst.fst.add_const _))).inter
      ((measurableSet_le (measurable_fst.snd.sub_const _) measurable_snd.snd).inter
        (measurableSet_le measurable_snd.snd (measurable_fst.snd.add_const _)))
    have eq : Function.uncurry g = B.indicator (fun w => f w.2) := by
      ext w
      exact show (box r w.1).indicator f w.2 = B.indicator (fun w => f w.2) w from
        by by_cases h : w.2 ∈ box r w.1 <;> simp [h,B]
    rw [eq]
    exact (hf.comp measurable_snd).indicator hB
  have e₁ (z : ℝ × ℝ) : (∫⁻ p in A ∩ box r z, f p) = ∫⁻ p in A, g z p := by
    unfold g
    rw [lintegral_indicator (compact_box _ _).measurableSet, Measure.restrict_restrict
      (compact_box _ _).measurableSet, inter_comm]
  have e₂ (p : ℝ × ℝ) : (∫⁻ z, g z p) = ENNReal.ofReal ((2*r)^2) * f p := by
    have e : (fun z => g z p) = (box r p).indicator fun _ => f p := by
      ext z
      have h : p ∈ box r z ↔ z ∈ box r p := by
        simp only [box, mem_prod, mem_Icc]
        constructor <;> rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ <;> exact
          ⟨⟨by linarith, by linarith⟩,⟨by linarith, by linarith⟩⟩
      change (box r z).indicator f p = (box r p).indicator (fun _ => f p) z
      by_cases hp : p ∈ box r z
      · rw [indicator_of_mem hp, indicator_of_mem (h.mp hp)]
      · rw [indicator_of_notMem hp, indicator_of_notMem (mt h.mpr hp)]
    rw [e, lintegral_indicator_const (compact_box _ _).measurableSet, box_volume hr, mul_comm]
  simp_rw [e₁]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [e₂]
  exact lintegral_const_mul _ hf

private theorem local_agree (hν : ∀ᵐ u ∂ν, u ∈ Icc 1 2)
    (he : 0 < ε) (he' : ε ≤ 1) (A : Set (ℝ × ℝ)) {p z : ℝ × ℝ}
    (hp : p ∈ box (1/2) z) :
    smoothed ν A 1 ε p = smoothed ν (A ∩ box 8 z) 1 ε p := by
  obtain ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩ := hp
  have heq (q : ℝ × ℝ) (hq : q ∈ box 8 z) :
      A.indicator (fun _ => (1 : ℝ)) q = (A ∩ box 8 z).indicator (fun _ => 1) q := by
    by_cases h : q ∈ A <;> simp [h,hq]
  unfold smoothed
  simp only [inv_one, mul_one, one_mul]
  apply integral_congr_ae
  filter_upwards [hν] with u hu
  obtain ⟨hu,hu'⟩ := hu
  have hu₀ : 0 < u := by linarith
  have hu₁ : 1/u ≤ 1 := (div_le_iff₀ hu₀).mpr (by linarith)
  have hu₂ : 0 < 1/u := by positivity
  apply congrArg₂ (· * ·)
  · apply conv_congr he
    intro t ht
    obtain ⟨ht,ht'⟩ := abs_lt.mp ht
    exact heq (t,p.2) ⟨⟨by dsimp; linarith, by dsimp; linarith⟩,
      ⟨by dsimp; linarith, by dsimp; linarith⟩⟩
  · apply conv_congr he
    intro t ht
    obtain ⟨ht,ht'⟩ := abs_lt.mp ht
    exact heq (p.1,t) ⟨⟨by dsimp; linarith, by dsimp; linarith⟩,
      ⟨by dsimp; linarith, by dsimp; linarith⟩⟩

private theorem local_mass [IsProbabilityMeasure ν] (hν : ∀ᵐ u ∂ν, u ∈ Icc 1 2)
    (hC : 0 < C) (hlocal : LocalIndicatorEstimate ν C σ) (hA : IsCompact A)
    (hf : CornerFree A) (he : 0 < ε) (he' : ε ≤ 1) (z : ℝ × ℝ) :
    (∫⁻ p in A ∩ box (1/2) z, ENNReal.ofReal (smoothed ν A 1 ε p)) ≤
      ENNReal.ofReal (C * ε ^ σ) * volume (A ∩ box 8 z) := by
  let U := A ∩ box (1/2) z
  let B := A ∩ box 8 z
  have hU : IsCompact U := hA.inter (compact_box _ _)
  have hB : IsCompact B := hA.inter (compact_box _ _)
  have hfB : CornerFree B := fun x y t ht ha hb hc => hf x y t ht ha.1 hb.1 hc.1
  have hs : U ⊆ B := by
    rintro p ⟨hp, ⟨hx,hx'⟩,⟨hy,hy'⟩⟩
    exact ⟨hp, ⟨by linarith, by linarith⟩,⟨by linarith, by linarith⟩⟩
  have heq : (∫ p in U, smoothed ν A 1 ε p) = ∫ p in U, smoothed ν B 1 ε p :=
    setIntegral_congr_fun hU.measurableSet fun _ hp => local_agree hν he he' A hp.2
  have hi := smoothed_integrable (ν := ν) hA.measurableSet hU zero_lt_one he
  have hnn := ae_of_all (volume.restrict U) (smoothed_nonneg ν A zero_lt_one he)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn, heq]
  have h := ENNReal.ofReal_le_ofReal (hlocal B U hB hfB ⟨z,inter_subset_right⟩ hU hs ε he he')
  rw [ENNReal.ofReal_mul (by positivity), measureReal_def, ENNReal.ofReal_toReal hB.measure_lt_top.ne] at h
  exact h

private theorem smoothing_one [IsProbabilityMeasure ν] (hν : ∀ᵐ u ∂ν, u ∈ Icc 1 2)
    (hC : 0 < C) (hlocal : LocalIndicatorEstimate ν C σ) (hA : IsCompact A)
    (hf : CornerFree A) (he : 0 < ε) (he' : ε ≤ 1) :
    (∫ p in A, smoothed ν A 1 ε p) ≤ 256 * C * ε ^ σ * volume.real A := by
  have hm := (smoothed_measurable (ν := ν) hA.measurableSet 1 ε).ennreal_ofReal
  have hi := smoothed_integrable (ν := ν) hA.measurableSet hA zero_lt_one he
  have hnn := ae_of_all (volume.restrict A) (smoothed_nonneg ν A zero_lt_one he)
  have small := box_average (r := 1/2) (by norm_num) A hm
  have large := box_average (r := 8) (by norm_num) A
    (measurable_const (a := (1 : ℝ≥0∞)))
  simp only [show (2 * (1/2 : ℝ))^2 = 1 by norm_num, ENNReal.ofReal_one, one_mul] at small
  simp only [show (2 * (8 : ℝ))^2 = 256 by norm_num, setLIntegral_one] at large
  have h := lintegral_mono (μ := volume)
    (f := fun z => ∫⁻ p in A ∩ box (1/2) z, ENNReal.ofReal (smoothed ν A 1 ε p))
    (g := fun z => ENNReal.ofReal (C * ε ^ σ) * volume (A ∩ box 8 z))
    (local_mass hν hC hlocal hA hf he he')
  rw [small, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, large] at h
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hi hnn,
    show 256*C*ε^σ*volume.real A = C*ε^σ*(256*volume.real A) by ring,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (p := 256) (by norm_num),
    measureReal_def, ENNReal.ofReal_toReal hA.measure_lt_top.ne]
  exact h

/-- Smoothing at any horizontal scale, from the analytic estimate for
compactly supported indicators. All changes of variables are exact. -/
theorem smoothing [IsProbabilityMeasure ν] (hν : ∀ᵐ u ∂ν, u ∈ Icc 1 2)
    (hC : 0 < C) (hlocal : LocalIndicatorEstimate ν C σ) (hA : IsCompact A)
    (hf : CornerFree A) (hb : 0 < b) (he : 0 < ε) (he' : ε ≤ 1) :
    (∫ p in A, smoothed ν A b ε p) ≤ 256 * C * ε ^ σ * volume.real A := by
  have hp := dilate_preserving hb
  have hi := (hp.restrict_preimage hA.measurableSet).integral_comp
    (dilate hb).toMeasurableEquiv.measurableEmbedding (smoothed ν A b ε)
  simp_rw [smoothed_scale ν A hb ε] at hi
  rw [← hi]
  have h := smoothing_one hν hC hlocal ((dilate hb).isCompact_preimage.mpr hA)
    (dilate_cornerFree hb hf) he he'
  rw [measureReal_def, hp.measure_preimage hA.measurableSet.nullMeasurableSet] at h
  exact h

end HyperbolicCorners.Smoothing
