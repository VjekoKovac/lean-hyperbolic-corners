module

public import HyperbolicCorners.Auto.Slices
public import HyperbolicCorners.Auto.Trunc

/-! # The energy inequalities with bounded multipliers -/
@[expose] public section
noncomputable section
namespace HyperbolicCorners.Fourier
open Set MeasureTheory Smoothing
open scoped ENNReal

variable {A : Set (ℝ × ℝ)}

theorem xCoeff_weighted (hA : IsCompact A) (hbox : ∃ z, A ⊆ box 8 z)
    {w : ℝ → ℂ} {N : ℝ} (hw : Measurable w) (hb : ∀ ξ ∈ Ioo (-N) N, ‖w ξ‖ ≤ 1) :
    Coeff (trunc N (weighted w (xCoeff A))) (volume.real A) := by
  let c := trunc N (weighted w (xCoeff A))
  have hn (ξ y : ℝ) : ‖c ξ y‖ ≤ ‖xCoeff A ξ y‖ := by
    by_cases h : ξ ∈ Ioo (-N) N
    · simp only [c,trunc,cut,indicator_of_mem h,weighted,norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb ξ h)
    · simp [c,trunc,cut,h]
  have hi (y : ℝ) : (∫ ξ, ‖c ξ y‖ ^ 2) ≤ volume.real (fiber A y) := by
    apply le_trans _ (xCoeff_energy hA hbox y).2.le
    exact integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (xCoeff_energy hA hbox y).1 (ae_of_all _ fun ξ => pow_le_pow_left₀ (norm_nonneg _) (hn ξ y) 2)
  refine ⟨?_,fun ξ y => (hn ξ y).trans (xCoeff_bound hA hbox ξ y),?_,
    fun y => (hi y).trans (fiber_area hbox y),?_⟩
  · have he : Function.uncurry c =
        (Prod.fst ⁻¹' Ioo (-N) N).indicator (fun z : ℝ × ℝ => w z.1 * xCoeff A z.1 z.2) := by
      funext p
      by_cases hp : p.1 ∈ Ioo (-N) N <;> simp [Function.uncurry,c,trunc,cut,weighted,hp]
    change Measurable (Function.uncurry c)
    rw [he]
    exact ((hw.comp measurable_fst).mul (xCoeff_meas hA)).indicator
      (measurableSet_Ioo.preimage measurable_fst)
  · obtain ⟨z,hz⟩ := hbox
    refine ⟨max N (|z.2| + 8),le_trans (by positivity) (le_max_right ..),?_⟩
    intro ξ y h
    obtain ⟨hξ,hy⟩ := cut_ne h
    refine ⟨(abs_lt.mpr hξ).le.trans (le_max_left ..), le_trans ?_ (le_max_right ..)⟩
    by_contra! hgt
    have hh (t : ℝ) : (t,y) ∉ A := by
      intro ht
      have hh := (hz ht).2
      exact hgt.not_ge (abs_le.mpr ⟨by linarith [hh.1,neg_le_abs z.2],by linarith [hh.2,le_abs_self z.2]⟩)
    exact hy (by simp [weighted,xCoeff,hh])
  · have hm : AEMeasurable (fun y => volume (fiber A y)) volume :=
      (measurable_measure_prodMk_right hA.measurableSet).aemeasurable
    have he : volume A = ∫⁻ y, volume (fiber A y) := by
      rw [Measure.volume_eq_prod, Measure.prod_apply_symm hA.measurableSet]
      rfl
    have hf := integrable_toReal_of_lintegral_ne_top hm (he ▸ hA.measure_lt_top.ne)
    have he' : (∫ y, volume.real (fiber A y)) = volume.real A := by
      rw [measureReal_def,he]
      exact integral_toReal hm (ae_of_all _ fun y => (fiber_fin hbox y).lt_top)
    apply le_trans _ he'.le
    exact integral_mono_of_nonneg (ae_of_all _ fun _ => integral_nonneg fun _ => sq_nonneg _)
      hf (ae_of_all _ hi)

theorem yCoeff_weighted (hA : IsCompact A) (hbox : ∃ z, A ⊆ box 8 z)
    {w : ℝ → ℂ} {N : ℝ} (hw : Measurable w) (hb : ∀ ξ ∈ Ioo (-N) N, ‖w ξ‖ ≤ 1) :
    Coeff (trunc N (weighted w (yCoeff A))) (volume.real A) := by
  have he : volume.real (Prod.swap ⁻¹' A) = volume.real A := by
    rw [measureReal_def, measureReal_def, Measure.volume_eq_prod,
      Measure.measurePreserving_swap.measure_preimage hA.measurableSet.nullMeasurableSet]
  exact he ▸ xCoeff_weighted (swap_compact hA) (swap_box hbox) hw hb

end HyperbolicCorners.Fourier
