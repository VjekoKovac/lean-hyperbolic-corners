module

public import HyperbolicCorners.Auto.Schur
public import HyperbolicCorners.Auto.RowIntegral
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Absolute integrals of the Gram kernel

We work on a single rectangle in the normalized frequency variables.
All smoothness conditions on the amplitude are imposed on this rectangle.
-/

@[expose] public section

noncomputable section

namespace HyperbolicCorners.Fourier

open Real Set MeasureTheory

/-- Kernel after rescaling the two frequency intervals. -/
def kernel (N A B : ℝ) (α : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  α x y * oscillation (fun z => 2 * π * phase N A B x z) y

/-- Kernel obtained by taking inner products of rows. -/
def gram (ν : Measure ℝ) (K : ℝ → ℝ → ℂ) (x x' : ℝ) : ℂ :=
  ∫ y, K x y * star (K x' y) ∂ν

/-- A rectangle in the supporting region with amplitude α and specified
partial derivative dα in the second coordinate. -/
structure RowAmplitude (A B a b c d C : ℝ) (α dα : ℝ → ℝ → ℂ) : Prop where
  nonneg : 0 ≤ C
  rows : a ≤ b
  cols : c ≤ d
  row : ∀ x ∈ Icc a b, x ∈ window ∧ x - A ∈ window
  col : ∀ y ∈ Icc c d, y ∈ window ∧ y - B ∈ window
  meas : Measurable (Function.uncurry α)
  deriv : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, HasDerivAt (α x) (dα x y) y
  cont : ∀ x ∈ Icc a b, ContinuousOn (dα x) (Icc c d)
  bound : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, ‖α x y‖ ≤ C ∧ ‖dα x y‖ ≤ C

variable {N A B a b c d C ρ x x' : ℝ} {α dα K : ℝ → ℝ → ℂ}

theorem gram_measurable (ν : Measure ℝ) [SFinite ν] (hK : Measurable (Function.uncurry K)) :
    Measurable (Function.uncurry (gram ν K)) := by
  have hm : Measurable (fun z : (ℝ × ℝ) × ℝ => K z.1.1 z.2 * star (K z.1.2 z.2)) :=
    (hK.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (continuous_star.measurable.comp (hK.comp (measurable_fst.snd.prodMk measurable_snd)))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

namespace RowAmplitude

variable (h : RowAmplitude A B a b c d C α dα)
include h

theorem kernel_measurable (N : ℝ) : Measurable (Function.uncurry (kernel N A B α)) := by
  have hc : Continuous (fun z : ℝ × ℝ => oscillation (fun t => 2 * π * phase N A B z.1 t) z.2) := by
    unfold oscillation phase
    fun_prop
  exact h.meas.mul hc.measurable

theorem kernel_norm (N : ℝ) (hx : x ∈ Icc a b) {y : ℝ} (hy : y ∈ Icc c d) :
    ‖kernel N A B α x y‖ ≤ C := by
  rw [kernel, norm_mul, norm_oscillation, mul_one]
  exact (h.bound x hx y hy).1

private theorem product_eq (N y : ℝ) (hx : x ∈ Icc a b) (hx' : x' ∈ Icc a b) :
    kernel N A B α x y * star (kernel N A B α x' y) =
      (α x y * star (α x' y)) * oscillation (fun z => 2 * π * rowPhase N A B x x' z) y := by
  have hd : oscillation (fun z => 2 * π * phase N A B x z) y *
      star (oscillation (fun z => 2 * π * phase N A B x' z) y) =
      oscillation (fun z => 2 * π * rowPhase N A B x x' z) y := by
    simp only [oscillation]
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.exp_add, rowPhase_eq N B y (h.row x hx).1 (h.row x' hx').1
        (h.row x hx).2 (h.row x' hx').2]
    congr 1
    push_cast
    ring
  rw [kernel, kernel, star_mul, ← hd]
  ring

theorem gram_near (N : ℝ) (hx : x ∈ Icc a b) (hx' : x' ∈ Icc a b) :
    ‖gram (volume.restrict (Icc c d)) (kernel N A B α) x x'‖ ≤ 2 * C^2 := by
  unfold gram
  refine (norm_setIntegral_le_of_norm_le_const (C := C^2)
    (isCompact_Icc.measure_lt_top (μ := volume)) ?_).trans ?_
  · intro y hy
    rw [norm_mul, norm_star, sq]
    exact mul_le_mul (h.kernel_norm N hx hy) (h.kernel_norm N hx' hy) (norm_nonneg _) h.nonneg
  · rw [volume_real_Icc_of_le h.cols, mul_comm]
    have hl : d-c ≤ 2 := by
      linarith [(h.col c (left_mem_Icc.mpr h.cols)).1.1, (h.col d (right_mem_Icc.mpr h.cols)).1.2]
    exact mul_le_mul_of_nonneg_right hl (sq_nonneg _)

/-- Away from the diagonal use the integral bound with the product amplitude. -/
theorem gram_far (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hL : 1 ≤ ρ^4 * (|N * A| + |N * B|))
    (hx : x ∈ Icc a b) (hx' : x' ∈ Icc a b) (hd : ρ ≤ |x-x'|) :
    ‖gram (volume.restrict (Icc c d)) (kernel N A B α) x x'‖ ≤
      (2 * outerConstant + 2) * (2 * C^2) * ρ := by
  let g := fun y => α x y * star (α x' y)
  let g' := fun y => dα x y * star (α x' y) + α x y * star (dα x' y)
  have hc (z : ℝ) (hz : z ∈ Icc a b) : ContinuousOn (α z) (Icc c d) :=
    fun y hy => (h.deriv z hz y hy).continuousAt.continuousWithinAt
  have hg (y : ℝ) (hy : y ∈ Icc c d) : HasDerivAt g (g' y) y :=
    (h.deriv x hx y hy).mul (h.deriv x' hx' y hy).star
  have hgc : ContinuousOn g' (Icc c d) :=
    ((h.cont x hx).mul (hc x' hx').star).add ((hc x hx).mul (h.cont x' hx').star)
  have hb (y : ℝ) (hy : y ∈ Icc c d) : ‖g y‖ ≤ 2 * C^2 ∧ ‖g' y‖ ≤ 2 * C^2 := by
    have h₁ := h.bound x hx y hy
    have h₂ := h.bound x' hx' y hy
    constructor
    · unfold g
      rw [norm_mul, norm_star]
      refine (mul_le_mul h₁.1 h₂.1 (norm_nonneg _) h.nonneg).trans ?_
      nlinarith [sq_nonneg C]
    · unfold g'
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_star, norm_star, sq, two_mul]
      exact add_le_add (mul_le_mul h₁.2 h₂.1 (norm_nonneg _) h.nonneg)
        (mul_le_mul h₁.1 h₂.2 (norm_nonneg _) h.nonneg)
  unfold gram
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h.cols]
  simp_rw [h.product_eq N _ hx hx']
  exact row_integral_le h.cols (by positivity) (h.row x hx).1 (h.row x' hx').1
    (h.row x hx).2 (h.row x' hx').2 h.col hg hgc hb hρ hρ' hL hd

end RowAmplitude

/-- Integrate a diagonal bound M and an off-diagonal bound Dρ on an interval
of length at most two. The diagonal strip has length at most 2ρ. -/
private theorem integrate_strip {f : ℝ → ℂ} {M D : ℝ}
    (hab : a ≤ b) (hlen : b-a ≤ 2) (hρ : 0 < ρ) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hf : Measurable f) (hn : ∀ t ∈ Icc a b, ‖f t‖ ≤ M)
    (hd : ∀ t ∈ Icc a b, ρ ≤ |x-t| → ‖f t‖ ≤ D*ρ) :
    Integrable f (volume.restrict (Icc a b)) ∧ ∫ t in Icc a b, ‖f t‖ ≤ (2*M + 2*D)*ρ := by
  let μ := volume.restrict (Icc a b)
  let S := Icc (x-ρ) (x+ρ)
  have hi : Integrable f μ := by
    refine (integrable_const M).mono' hf.aestronglyMeasurable ?_
    exact (ae_restrict_mem measurableSet_Icc).mono fun t ht => hn t ht
  refine ⟨hi, ?_⟩
  have hc : Integrable (fun _ : ℝ => M) μ := integrable_const _
  have hI : Integrable (S.indicator (fun _ => M)) μ := hc.indicator measurableSet_Icc
  have hle : ∀ᵐ t ∂μ, ‖f t‖ ≤ S.indicator (fun _ => M) t + D*ρ := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := a) (b := b))] with t ht
    by_cases hz : t ∈ S
    · rw [indicator_of_mem hz]
      exact (hn t ht).trans (le_add_of_nonneg_right (by positivity))
    · rw [indicator_of_notMem hz, zero_add]
      apply hd t ht
      by_contra! h
      rw [abs_lt] at h
      exact hz ⟨by linarith, by linarith⟩
  have hS : μ.real S ≤ 2*ρ := by
    calc
      _ ≤ volume.real S := ENNReal.toReal_mono (isCompact_Icc.measure_lt_top).ne
        (Measure.restrict_le_self S)
      _ = _ := by unfold S; rw [volume_real_Icc_of_le (by linarith)]; ring
  refine (integral_mono_ae hi.norm (hI.add (integrable_const (D*ρ))) hle).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hI (integrable_const (D*ρ)), integral_indicator measurableSet_Icc,
    setIntegral_const, smul_eq_mul]
  have hconst : (∫ _t : ℝ, D*ρ ∂μ) = (b-a) * (D*ρ) := by
    unfold μ
    rw [setIntegral_const, volume_real_Icc_of_le hab, smul_eq_mul]
  rw [hconst]
  linarith only [mul_le_mul_of_nonneg_right hS hM,
    mul_le_mul_of_nonneg_right hlen (by positivity : 0 ≤ D*ρ)]

/-- Bound on the absolute row or column integral divided by ρ. -/
def gramConstant (C : ℝ) : ℝ :=
  2 * (2 * C^2) + 2 * ((2 * outerConstant + 2) * (2 * C^2))

theorem gramConstant_nonneg (C : ℝ) : 0 ≤ gramConstant C := by
  unfold gramConstant outerConstant
  positivity

namespace RowAmplitude

variable (h : RowAmplitude A B a b c d C α dα)
include h

theorem gram_rows (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hL : 1 ≤ ρ^4 * (|N * A| + |N * B|)) :
    let G := gram (volume.restrict (Icc c d)) (kernel N A B α)
    ∀ᵐ x ∂volume.restrict (Icc a b), Integrable (G x) (volume.restrict (Icc a b)) ∧
      ∫ x' in Icc a b, ‖G x x'‖ ≤ gramConstant C * ρ := by
  dsimp only
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have hl : b-a ≤ 2 := by
    linarith [(h.row a (left_mem_Icc.mpr h.rows)).1.1, (h.row b (right_mem_Icc.mpr h.rows)).1.2]
  have hm := gram_measurable (volume.restrict (Icc c d)) (h.kernel_measurable N)
  exact integrate_strip (x := x) (M := 2 * C^2) (D := (2 * outerConstant + 2) * (2 * C^2))
    h.rows hl hρ (by positivity) (by unfold outerConstant; positivity)
    (hm.comp measurable_prodMk_left) (fun _ hx' => h.gram_near N hx hx')
    (fun _ hx' hd => h.gram_far hρ hρ' hL hx hx' hd)

theorem gram_cols (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hL : 1 ≤ ρ^4 * (|N * A| + |N * B|)) :
    let G := gram (volume.restrict (Icc c d)) (kernel N A B α)
    ∀ᵐ x' ∂volume.restrict (Icc a b), Integrable (fun x => G x x') (volume.restrict (Icc a b)) ∧
      ∫ x in Icc a b, ‖G x x'‖ ≤ gramConstant C * ρ := by
  dsimp only
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x' hx'
  have hl : b-a ≤ 2 := by
    linarith [(h.row a (left_mem_Icc.mpr h.rows)).1.1, (h.row b (right_mem_Icc.mpr h.rows)).1.2]
  have hm := gram_measurable (volume.restrict (Icc c d)) (h.kernel_measurable N)
  exact integrate_strip (x := x') (M := 2 * C^2) (D := (2 * outerConstant + 2) * (2 * C^2))
    h.rows hl hρ (by positivity) (by unfold outerConstant; positivity)
    (hm.comp measurable_prodMk_right) (fun _ hx => h.gram_near N hx hx')
    (fun _ hx hd => h.gram_far hρ hρ' hL hx hx' (by rwa [abs_sub_comm]))

/-- The quadratic form of the rescaled operator times its adjoint. -/
theorem gram_form_le (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hL : 1 ≤ ρ^4 * (|N * A| + |N * B|))
    {f : ℝ → ℂ} (hf : Measurable f)
    (hf2 : Integrable (fun x => ‖f x‖ ^ 2) (volume.restrict (Icc a b))) :
    let G := gram (volume.restrict (Icc c d)) (kernel N A B α)
    let μ := volume.restrict (Icc a b)
    ‖∫ p, G p.1 p.2 * star (f p.1) * f p.2 ∂(μ.prod μ)‖ ≤
      gramConstant C * ρ * ∫ x, ‖f x‖ ^ 2 ∂μ :=
  schur_quadratic (mul_nonneg (gramConstant_nonneg C) hρ.le)
    (gram_measurable _ (h.kernel_measurable N)) hf hf2
    (h.gram_rows hρ hρ' hL) (h.gram_cols hρ hρ' hL)

end RowAmplitude
end HyperbolicCorners.Fourier
