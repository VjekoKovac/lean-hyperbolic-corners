module

public import HyperbolicCorners.Auto.Coefficient
public import HyperbolicCorners.Auto.Localization

/-! # Partial transforms of a compact set in a square of side 16
The integrated Plancherel identity is from the DFR project. We only need
bounded, frequency-truncated multiples of the extended transforms.
-/

@[expose] public section
noncomputable section
namespace HyperbolicCorners.Fourier
open Set MeasureTheory Smoothing FourierTransform
open scoped ENNReal

def xCoeff (A : Set (ℝ × ℝ)) (ξ y : ℝ) : ℂ :=
  ∫ t : ℝ, character (-(t*ξ)) * A.indicator (fun _ => (1:ℂ)) (t,y)

def yCoeff (A : Set (ℝ × ℝ)) : ℝ → ℝ → ℂ := xCoeff (Prod.swap ⁻¹' A)

def weighted (w : ℝ → ℂ) (c : ℝ → ℝ → ℂ) (ξ y : ℝ) := w ξ * c ξ y

variable {A : Set (ℝ × ℝ)}

theorem xCoeff_meas (hA : IsCompact A) : Measurable (Function.uncurry (xCoeff A)) := by
  have hm : Measurable (fun z : (ℝ × ℝ) × ℝ =>
      character (-(z.2 * z.1.1)) * A.indicator (fun _ => (1:ℂ)) (z.2,z.1.2)) :=
    (by fun_prop : Measurable (fun z : (ℝ × ℝ) × ℝ => character (-(z.2*z.1.1)))).mul
      ((measurable_const.indicator hA.measurableSet).comp (measurable_snd.prodMk measurable_fst.snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem swap_compact (hA : IsCompact A) : IsCompact (Prod.swap ⁻¹' A) := by
  rw [show Prod.swap ⁻¹' A = Prod.swap '' A by ext ⟨x,y⟩; simp]
  exact hA.image continuous_swap

theorem swap_box (hbox : ∃ z, A ⊆ box 8 z) : ∃ z, Prod.swap ⁻¹' A ⊆ box 8 z := by
  obtain ⟨z,h⟩ := hbox
  exact ⟨z.swap,fun _ hp => ⟨(h hp).2,(h hp).1⟩⟩

theorem yCoeff_meas (hA : IsCompact A) : Measurable (Function.uncurry (yCoeff A)) :=
  xCoeff_meas (swap_compact hA)

def fiber (A : Set (ℝ × ℝ)) (y : ℝ) : Set ℝ := (fun x => (x,y)) ⁻¹' A

theorem fiber_meas (hA : IsCompact A) (y : ℝ) : MeasurableSet (fiber A y) :=
  hA.measurableSet.preimage (measurable_id.prodMk measurable_const)

theorem fiber_sub {z : ℝ × ℝ} (hz : A ⊆ box 8 z) (y : ℝ) :
    fiber A y ⊆ Icc (z.1-8) (z.1+8) := fun _ h => (hz h).1

theorem fiber_fin (hbox : ∃ z, A ⊆ box 8 z) (y : ℝ) : volume (fiber A y) ≠ ⊤ := by
  obtain ⟨z,hz⟩ := hbox
  exact measure_ne_top_of_subset (fiber_sub hz y) isCompact_Icc.measure_lt_top.ne

theorem fiber_area (hbox : ∃ z, A ⊆ box 8 z) (y : ℝ) : volume.real (fiber A y) ≤ 16 := by
  obtain ⟨z,hz⟩ := hbox
  apply (measureReal_mono (μ := volume) (fiber_sub hz y) isCompact_Icc.measure_lt_top.ne).trans
  rw [measureReal_def, Real.volume_Icc, show z.1 + 8 - (z.1 - 8) = 16 by ring]
  norm_num

theorem xCoeff_bound (hA : IsCompact A) (hbox : ∃ z, A ⊆ box 8 z) (ξ y : ℝ) :
    ‖xCoeff A ξ y‖ ≤ 16 := by
  unfold xCoeff
  apply (norm_integral_le_integral_norm _).trans
  have he (t : ℝ) : ‖character (-(t*ξ)) * A.indicator (fun _ => (1:ℂ)) (t,y)‖ =
      (fiber A y).indicator (fun _ => (1:ℝ)) t := by
    by_cases h : (t,y) ∈ A <;> simp [fiber,h]
  simp_rw [he]
  simpa [integral_indicator_const _ (fiber_meas hA y)] using fiber_area hbox y

theorem yCoeff_bound (hA : IsCompact A) (hbox : ∃ z, A ⊆ box 8 z) (ξ y : ℝ) :
    ‖yCoeff A ξ y‖ ≤ 16 := xCoeff_bound (swap_compact hA) (swap_box hbox) ξ y

theorem xCoeff_energy (hA : IsCompact A) (hbox : ∃ z, A ⊆ box 8 z) (y : ℝ) :
    Integrable (fun ξ => ‖xCoeff A ξ y‖ ^ 2) ∧
    (∫ ξ, ‖xCoeff A ξ y‖ ^ 2) = volume.real (fiber A y) := by
  let f := (fiber A y).indicator (fun _ => (1:ℂ))
  have hm := fiber_meas hA y
  have hf : Integrable f := (integrable_indicator_iff hm).mpr (integrableOn_const (fiber_fin hbox y))
  have he (x : ℝ) : ‖f x‖ ^ 2 = (fiber A y).indicator (fun _ => (1:ℝ)) x := by
    by_cases h : x ∈ fiber A y <;> simp [f,h]
  have h2 : MemLp f 2 := by
    apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
    simp_rw [he]
    exact (integrable_indicator_iff hm).mpr (integrableOn_const (fiber_fin hbox y))
  have heq : (fun ξ => xCoeff A ξ y) = 𝓕 f := by
    funext ξ
    rw [Real.fourier_real_eq]
    apply integral_congr_ae
    refine ae_of_all _ fun t => ?_
    by_cases h : (t,y) ∈ A <;> simp [Circle.smul_def,character,f,fiber,h]
  change Integrable (fun ξ => ‖(fun r => xCoeff A r y) ξ‖ ^ 2) ∧
    (∫ ξ, ‖(fun r => xCoeff A r y) ξ‖ ^ 2) = _
  rw [heq, Auto.integral_norm_sq_fourier hf h2]
  refine ⟨(memLp_two_iff_integrable_sq_norm (Auto.continuous_fourier_of_integrable hf).aestronglyMeasurable).mp (Auto.memLp_two_fourier hf h2), ?_⟩
  simp_rw [he]
  rw [integral_indicator_const _ hm, smul_eq_mul, mul_one]

end HyperbolicCorners.Fourier
