module

public import HyperbolicCorners.Auto.Cutoff
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # The two displacement densities

The concrete probability density of the smoothing calculation is bounded
by 12012. The reciprocal loses a factor of at most four on the support.
-/

@[expose] public section
noncomputable section
namespace HyperbolicCorners.Fourier
open Set MeasureTheory
open scoped ENNReal

private theorem ζLaw_map {b C : ℝ} (hb : 0 < b) (hC : 48048 ≤ C)
    (d d' : ℝ → ℝ) (hm : Measurable d)
    (hi : InjOn d (Ioc 1 2)) (hd : ∀ x ∈ Ioc (1:ℝ) 2, HasDerivAt d (d' x) x)
    (hl : ∀ x ∈ Ioc (1:ℝ) 2, b/4 ≤ |d' x|)
    (T : Set ℝ) (hT : MeasurableSet T) (hT' : volume T ≠ ⊤) :
    ζLaw.real {u | d u ∈ T} ≤ C / b * volume.real T := by
  let S := (d ⁻¹' T) ∩ Ioc 1 2
  have hs : MeasurableSet S := (hm hT).inter measurableSet_Ioc
  have hc : 0 ≤ C / b := div_nonneg (by linarith) hb.le
  have hchange : volume (d '' S) = ∫⁻ x in S, ENNReal.ofReal (|d' x|) := by
    simpa using lintegral_image_eq_lintegral_abs_deriv_mul hs
      (fun x hx => (hd x hx.2).hasDerivWithinAt) (hi.mono inter_subset_right) (fun _ => 1)
  have he : ζLaw (d ⁻¹' T) ≤ ENNReal.ofReal (C/b) * volume T := by
    rw [ζLaw, withDensity_apply _ (hm hT), Measure.restrict_restrict (hm hT)]
    apply le_trans _ (mul_le_mul_right (measure_mono (show d '' S ⊆ T from
      by rintro _ ⟨x,hx,rfl⟩; exact hx.1)) (ENNReal.ofReal (C/b)))
    rw [hchange, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hs fun x hx => ?_
    rw [← ENNReal.ofReal_mul hc]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ 12012 := ζ_le (Ioc_subset_Icc_self hx.2)
      _ ≤ C/4 := by linarith
      _ = C/b * (b/4) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hl x hx.2) hc
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT') he
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at ht
  exact ht

/-- Bounded arrival density of the horizontal displacement. -/
theorem ζLaw_mul {b C : ℝ} (hb : 0 < b) (hC : 48048 ≤ C)
    (T : Set ℝ) (hT : MeasurableSet T) (hT' : volume T ≠ ⊤) :
    ζLaw.real {u | b * u ∈ T} ≤ C / b * volume.real T := by
  refine ζLaw_map hb hC (fun u => b*u) (fun _ => b) (by fun_prop)
    (mul_right_injective₀ hb.ne').injOn ?_ ?_ T hT hT'
  · intro x _
    simpa using (hasDerivAt_id' x).const_mul b
  · intro x _
    rw [abs_of_pos hb]
    linarith

/-- Bounded arrival density of the reciprocal vertical displacement. -/
theorem ζLaw_div {b C : ℝ} (hb : 0 < b) (hC : 48048 ≤ C)
    (T : Set ℝ) (hT : MeasurableSet T) (hT' : volume T ≠ ⊤) :
    ζLaw.real {u | b / u ∈ T} ≤ C / b * volume.real T := by
  refine ζLaw_map hb hC (fun u => b/u) (fun x => -b/x^2) (by fun_prop) ?_ ?_ ?_ T hT hT'
  · intro x _ y _ h
    change b / x = b / y at h
    rw [div_eq_mul_inv, div_eq_mul_inv] at h
    exact inv_injective (mul_right_injective₀ hb.ne' h)
  · intro x hx
    have hx' : 0 < x := by linarith [hx.1]
    simpa only [zero_mul, mul_one, zero_sub, Pi.div_def] using
      (hasDerivAt_const x b).div (hasDerivAt_id' x) hx'.ne'
  · intro x hx
    have hx' : 0 < x := by linarith [hx.1]
    have hsq : x^2 ≤ 4 := by nlinarith [hx.2]
    rw [abs_div, abs_neg, abs_of_pos hb, abs_of_pos (sq_pos_of_pos hx')]
    exact div_le_div_of_nonneg_left hb.le (sq_pos_of_pos hx') hsq

end HyperbolicCorners.Fourier
