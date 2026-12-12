module

public import HyperbolicCorners.Auto.Gram
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The L² estimate on the normalized rectangle

The Gram identity below expands a squared integral and uses Fubini.
Taking the square root of the Schur bound with ρ = L^(-1/4) then gives
the L^(-1/8) factor. The input functions can be arbitrary measurable
complex functions with finite L² norm on the indicated intervals.
-/

@[expose] public section

noncomputable section

namespace HyperbolicCorners.Fourier

open Real Set MeasureTheory

variable {N A B a b c d C ρ : ℝ} {α dα : ℝ → ℝ → ℂ} {f g : ℝ → ℂ}

/-- L¹ integrability on a finite interval from L² integrability. -/
private theorem int_of_sq {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Measurable f)
    (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ) : Integrable f μ := by
  refine ((integrable_const (1 : ℝ)).add hf2).mono' hf.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => by
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖f x‖ - 1)]

/-- Expanding the norm square as a double integral does not yet exchange
any integrations. -/
private theorem expand_product (μ : Measure ℝ) [SFinite μ] (u : ℝ → ℂ) :
    (↑(‖∫ x, u x ∂μ‖^2) : ℂ) = ∫ p, u p.1 * star (u p.2) ∂(μ.prod μ) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [Complex.star_def]
  rw [integral_prod_mul u (fun x => (starRingEnd ℂ) (u x)), integral_conj]

namespace RowAmplitude

variable (h : RowAmplitude A B a b c d C α dα)
include h

theorem image_measurable (N : ℝ) (hf : Measurable f) :
    Measurable (fun y => ∫ x in Icc a b, kernel N A B α x y * f x) := by
  have hm : Measurable (fun p : ℝ × ℝ => kernel N A B α p.2 p.1 * f p.2) :=
    ((h.kernel_measurable N).comp measurable_swap).mul (hf.comp measurable_snd)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Icc a b))).measurable

theorem image_sq_integrable (N : ℝ) (hf : Measurable f)
    (hf2 : Integrable (fun x => ‖f x‖ ^ 2) (volume.restrict (Icc a b))) :
    Integrable (fun y => ‖∫ x in Icc a b, kernel N A B α x y * f x‖^2)
      (volume.restrict (Icc c d)) := by
  let μ := volume.restrict (Icc a b)
  have hi := (int_of_sq hf hf2).norm.const_mul C
  refine (integrable_const ((∫ x, C * ‖f x‖ ∂μ)^2)).mono'
    (((h.image_measurable N hf).norm.pow_const 2).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_of_norm_le hi ?_) 2
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (h.kernel_norm N hx hy) (norm_nonneg _)

/-- The Gram identity uses the product of two row intervals. The integrability
proof dominates the expansion by C² times the product of two L¹ functions. -/
theorem gram_identity (N : ℝ) (hf : Measurable f)
    (hf2 : Integrable (fun x => ‖f x‖ ^ 2) (volume.restrict (Icc a b))) :
    let μ := volume.restrict (Icc a b)
    let ν := volume.restrict (Icc c d)
    let K := kernel N A B α
    (∫ y, ‖∫ x, K x y * f x ∂μ‖^2 ∂ν) =
      ‖∫ p, gram ν K p.1 p.2 * f p.1 * star (f p.2) ∂(μ.prod μ)‖ := by
  let μ := volume.restrict (Icc a b)
  let ν := volume.restrict (Icc c d)
  let K := kernel N A B α
  let F := fun (y : ℝ) (p : ℝ × ℝ) => (K p.1 y * f p.1) * star (K p.2 y * f p.2)
  have hK : Measurable (Function.uncurry K) := h.kernel_measurable N
  have hm : Measurable (Function.uncurry F) := by
    have hu : Measurable (fun z : ℝ × (ℝ × ℝ) => K z.2.1 z.1 * f z.2.1) :=
      (hK.comp (measurable_snd.fst.prodMk measurable_fst)).mul (hf.comp measurable_snd.fst)
    have hv : Measurable (fun z : ℝ × (ℝ × ℝ) => K z.2.2 z.1 * f z.2.2) :=
      (hK.comp (measurable_snd.snd.prodMk measurable_fst)).mul (hf.comp measurable_snd.snd)
    exact hu.mul (continuous_star.measurable.comp hv)
  have hi : Integrable (Function.uncurry F) (ν.prod (μ.prod μ)) := by
    have hf1 := (int_of_sq hf hf2).norm
    refine (((hf1.mul_prod hf1).comp_snd ν).const_mul (C^2)).mono' hm.aestronglyMeasurable ?_
    unfold ν
    rw [Measure.prod_restrict, Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod
      (measurableSet_Icc.prod measurableSet_Icc))] with z hz
    simp only [Function.uncurry, F, norm_mul, norm_star]
    have h₁ : ‖K z.2.1 z.1‖ ≤ C := h.kernel_norm N hz.2.1 hz.1
    have h₂ : ‖K z.2.2 z.1‖ ≤ C := h.kernel_norm N hz.2.2 hz.1
    calc
      _ = (‖K z.2.1 z.1‖ * ‖K z.2.2 z.1‖) * (‖f z.2.1‖ * ‖f z.2.2‖) := by ring
      _ ≤ _ := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (norm_nonneg _) h.nonneg) (by positivity)
  have inner (p : ℝ × ℝ) :
      (∫ y, F y p ∂ν) = gram ν K p.1 p.2 * f p.1 * star (f p.2) := by
    unfold gram
    rw [← integral_mul_const, ← integral_mul_const]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun y => ?_
    dsimp only [F]
    rw [star_mul]
    ring
  have heq : (↑(∫ y, ‖∫ x, K x y * f x ∂μ‖^2 ∂ν) : ℂ) =
      ∫ p, gram ν K p.1 p.2 * f p.1 * star (f p.2) ∂(μ.prod μ) := by
    rw [← integral_complex_ofReal]
    simp_rw [expand_product μ]
    exact (integral_integral_swap hi).trans (integral_congr_ae (Filter.Eventually.of_forall inner))
  have heq' := congrArg norm heq
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))] at heq'
  exact heq'

theorem image_sq_le (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hL : 1 ≤ ρ^4 * (|N * A| + |N * B|))
    (hf : Measurable f) (hf2 : Integrable (fun x => ‖f x‖ ^ 2) (volume.restrict (Icc a b))) :
    (∫ y in Icc c d, ‖∫ x in Icc a b, kernel N A B α x y * f x‖^2) ≤
      gramConstant C * ρ * ∫ x in Icc a b, ‖f x‖ ^ 2 := by
  have hf' : Measurable (fun x => star (f x)) := continuous_star.measurable.comp hf
  have hf2' : Integrable (fun x => ‖star (f x)‖ ^ 2) (volume.restrict (Icc a b)) := by
    simpa only [norm_star] using hf2
  refine (h.gram_identity N hf hf2).le.trans ?_
  simpa only [star_star, norm_star] using h.gram_form_le hρ hρ' hL hf' hf2'

/-- The transpose operator estimate in normalized coordinates. -/
theorem operator_le (hL : 1 ≤ |N * A| + |N * B|)
    (hf : Measurable f) (hf2 : Integrable (fun x => ‖f x‖ ^ 2) (volume.restrict (Icc a b))) :
    √(∫ y in Icc c d, ‖∫ x in Icc a b, kernel N A B α x y * f x‖^2) ≤
      √(gramConstant C) * (|N * A| + |N * B|)^(-1/8:ℝ) * √(∫ x in Icc a b, ‖f x‖ ^ 2) := by
  let L := |N * A| + |N * B|
  let r := L ^ (-1/4:ℝ)
  have hpos : 0 < L := zero_lt_one.trans_le hL
  have hr : 0 < r := Real.rpow_pos_of_pos hpos _
  have hr' : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have heq : r^4 * L = 1 := by
    unfold r
    rw [← Real.rpow_mul_natCast hpos.le, show (-1/4:ℝ)*(↑(4:ℕ):ℝ) = -1 by norm_num,
      Real.rpow_neg_one, inv_mul_cancel₀ hpos.ne']
  have hs : √r = L ^ (-1/8:ℝ) := by
    unfold r
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hpos.le]
    norm_num
  refine (Real.sqrt_le_sqrt (h.image_sq_le hr hr' heq.ge hf hf2)).trans_eq ?_
  rw [Real.sqrt_mul (mul_nonneg (gramConstant_nonneg C) hr.le),
    Real.sqrt_mul (gramConstant_nonneg C), hs]

/-- Bilinear form of the operator estimate on the normalized rectangle. -/
theorem bilinear_le (hL : 1 ≤ |N * A| + |N * B|)
    (hf : Measurable f) (hf2 : Integrable (fun x => ‖f x‖ ^ 2) (volume.restrict (Icc a b)))
    (hg : Measurable g) (hg2 : Integrable (fun y => ‖g y‖ ^ 2) (volume.restrict (Icc c d))) :
    ‖∫ p, kernel N A B α p.1 p.2 * f p.1 * g p.2
      ∂((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d)))‖ ≤
      √(gramConstant C) * (|N * A| + |N * B|)^(-1/8:ℝ) *
      √(∫ x in Icc a b, ‖f x‖ ^ 2) * √(∫ y in Icc c d, ‖g y‖ ^ 2) := by
  let μ := volume.restrict (Icc a b)
  let ν := volume.restrict (Icc c d)
  let K := kernel N A B α
  let F := fun y => ∫ x, K x y * f x ∂μ
  have hi : Integrable (fun p => K p.1 p.2 * f p.1 * g p.2) (μ.prod ν) := by
    have hm := (((h.kernel_measurable N).mul (hf.comp measurable_fst)).mul (hg.comp measurable_snd))
    refine (((int_of_sq hf hf2).norm.mul_prod
      (int_of_sq hg hg2).norm).const_mul C).mono' hm.aestronglyMeasurable ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
    rw [norm_mul, norm_mul, ← mul_assoc C]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (h.kernel_norm N hp.1 hp.2) (norm_nonneg _)) (norm_nonneg _)
  have heq : (∫ p, K p.1 p.2 * f p.1 * g p.2 ∂(μ.prod ν)) = ∫ y, F y * g y ∂ν := by
    rw [integral_prod_symm _ hi]
    simp only [F, integral_mul_const]
  have hF : MemLp F (ENNReal.ofReal 2) ν := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    exact (memLp_two_iff_integrable_sq_norm (h.image_measurable N hf).aestronglyMeasurable).2
      (h.image_sq_integrable N hf hf2)
  have hg' : MemLp g (ENNReal.ofReal 2) ν := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    exact (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).2 hg2
  have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hF hg'
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
  rw [heq]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul]
  exact hcs.trans (mul_le_mul_of_nonneg_right (h.operator_le hL hf hf2) (sqrt_nonneg _))

end RowAmplitude
end HyperbolicCorners.Fourier
