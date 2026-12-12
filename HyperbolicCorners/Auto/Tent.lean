module

public import HyperbolicCorners.Auto.Coefficient
public import HyperbolicCorners.Auto.RandomGrids
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The tent multiplier and its pointwise inversion

The normalized tent is the autocorrelation of a normalized interval.
We apply the Parseval identity from lean-dfr, via IntegralPlancherel.lean,
to this interval and its translate. This also proves absolute convergence
of the inverse integral.
-/

@[expose] public section
noncomputable section
namespace HyperbolicCorners.Fourier
open Set MeasureTheory Real FourierTransform
open scoped ComplexConjugate

def tentInterval (ε : ℝ) : Set ℝ := Icc (-ε/2) (ε/2)

def tentBox (ε : ℝ) : ℝ → ℂ :=
  (tentInterval ε).indicator (fun _ => (ε : ℂ)⁻¹)

private theorem box_L1 (ε : ℝ) : Integrable (tentBox ε) :=
  (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (show volume (tentInterval ε) < ⊤ from isCompact_Icc.measure_lt_top).ne)

private theorem box_L2 (ε : ℝ) : MemLp (tentBox ε) 2 :=
  memLp_indicator_const _ measurableSet_Icc.nullMeasurableSet _ (Or.inr (show volume (tentInterval ε) < ⊤ from isCompact_Icc.measure_lt_top).ne)

/-- Squared Fourier magnitude of the centered interval of mass one. -/
def tentWeight (ε ξ : ℝ) : ℂ := 𝓕 (tentBox ε) ξ * star (𝓕 (tentBox ε) ξ)

theorem tentWeight_measurable (ε : ℝ) : Measurable (tentWeight ε) := by
  have hc := Auto.continuous_fourier_of_integrable (box_L1 ε)
  exact (hc.mul hc.star).measurable

theorem tentWeight_integrable {ε : ℝ} (_hε : 0 < ε) : Integrable (tentWeight ε) := by
  have h := Auto.memLp_two_fourier (box_L1 ε) (box_L2 ε)
  exact h.integrable_mul h.star

private theorem box_transform (ε ξ : ℝ) :
    𝓕 (tentBox ε) ξ = ∫ y in tentInterval ε, character (-(y*ξ)) * (ε : ℂ)⁻¹ := by
  rw [Real.fourier_real_eq, ← integral_indicator (show MeasurableSet (tentInterval ε) from measurableSet_Icc)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  by_cases hy : y ∈ tentInterval ε
  · rw [indicator_of_mem hy, tentBox, indicator_of_mem hy]
    rfl
  · rw [indicator_of_notMem hy, tentBox, indicator_of_notMem hy, smul_zero]

private theorem base_mass {ε : ℝ} (hε : 0 < ε) : volume.real (tentInterval ε) = ε := by
  rw [tentInterval, volume_real_Icc, show ε / 2 - -ε / 2 = ε by ring, max_eq_left hε.le]

private theorem box_bound {ε : ℝ} (hε : 0 < ε) (ξ : ℝ) : ‖𝓕 (tentBox ε) ξ‖ ≤ 1 := by
  rw [box_transform]
  apply (norm_setIntegral_le_of_norm_le_const (C := ε⁻¹) (show volume (tentInterval ε) < ⊤ from isCompact_Icc.measure_lt_top) ?_).trans_eq
  · rw [base_mass hε, inv_mul_cancel₀ hε.ne']
  intro y _
  rw [norm_mul, norm_character, one_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hε]

theorem tentWeight_norm {ε : ℝ} (hε : 0 < ε) (ξ : ℝ) : ‖tentWeight ε ξ‖ ≤ 1 := by
  rw [tentWeight, norm_mul, norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (box_bound hε ξ)).trans (box_bound hε ξ)

private theorem character_error (t : ℝ) : ‖1 - character t‖ ≤ 8 * |t| := by
  change ‖1 - Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I)‖ ≤ _
  rw [norm_sub_rev, mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * π)]
  exact mul_le_mul_of_nonneg_right (by linarith [pi_le_four]) (abs_nonneg _)

private theorem box_error {ε : ℝ} (hε : 0 < ε) (ξ : ℝ) :
    ‖1 - 𝓕 (tentBox ε) ξ‖ ≤ 4 * ε * |ξ| := by
  have hi : IntegrableOn (fun y => character (-(y*ξ)) * (ε : ℂ)⁻¹) (tentInterval ε) :=
    (show Continuous (fun y => character (-(y*ξ)) * (ε : ℂ)⁻¹) by fun_prop).integrableOn_Icc
  have hone : (∫ _ in tentInterval ε, (ε : ℂ)⁻¹) = 1 := by
    rw [setIntegral_const, base_mass hε, Complex.real_smul,
      mul_inv_cancel₀ (by exact_mod_cast hε.ne')]
  rw [box_transform, ← hone, ← integral_sub (integrableOn_const (show volume (tentInterval ε) < ⊤ from isCompact_Icc.measure_lt_top).ne) hi]
  apply (norm_setIntegral_le_of_norm_le_const (C := 4 * |ξ|) (show volume (tentInterval ε) < ⊤ from isCompact_Icc.measure_lt_top) ?_).trans_eq
  · rw [base_mass hε]
    ring
  intro y hy
  have hy' : |y| ≤ ε/2 := abs_le.mpr ⟨by linarith [hy.1],hy.2⟩
  rw [show (ε:ℂ)⁻¹ - character (-(y*ξ)) * (ε:ℂ)⁻¹ = (1 - character (-(y*ξ))) * (ε:ℂ)⁻¹ by ring, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hε]
  apply (mul_le_mul_of_nonneg_right (character_error _) (inv_nonneg.mpr hε.le)).trans
  rw [abs_neg, abs_mul, ← div_eq_mul_inv]
  apply (div_le_iff₀ hε).mpr
  linarith [mul_le_mul_of_nonneg_right hy' (abs_nonneg ξ)]

theorem tentWeight_error {ε : ℝ} (hε : 0 < ε) (ξ : ℝ) :
    ‖1 - tentWeight ε ξ‖ ≤ 8 * ε * |ξ| := by
  let z := 𝓕 (tentBox ε) ξ
  have h : 1 - tentWeight ε ξ = (1-z) + z * star (1-z) := by
    rw [star_sub, star_one]
    unfold tentWeight z
    ring
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_star]
  have hz : ‖z‖ ≤ 1 := box_bound hε ξ
  have hz' : ‖1-z‖ ≤ 4 * ε * |ξ| := box_error hε ξ
  linarith [mul_le_of_le_one_left (norm_nonneg (1-z)) hz]

private theorem translate_transform (f : ℝ → ℂ) (x ξ : ℝ) :
    𝓕 (f ∘ fun u => u + x) ξ = character (x*ξ) * 𝓕 f ξ := by
  have h := congrFun (VectorFourier.fourierIntegral_comp_add_right
    Real.fourierChar volume (innerₗ ℝ) f x) ξ
  simp only [innerₗ_apply_apply, Real.inner_apply, Circle.smul_def, smul_eq_mul] at h
  exact h

private theorem overlap {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    (∫ y, tentBox ε (y+x) * conj (tentBox ε y)) = (RandomGrid.tent ε x : ℂ) := by
  let S := Icc (max (-ε/2) (-ε/2-x)) (min (ε/2) (ε/2-x))
  have hs : MeasurableSet S := measurableSet_Icc
  have he (y : ℝ) : y ∈ S ↔ y+x ∈ tentInterval ε ∧ y ∈ tentInterval ε := by
    simp only [S, tentInterval, mem_Icc, max_le_iff, le_min_iff]
    constructor <;> intro h <;> rcases h with ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hbox (y : ℝ) : tentBox ε (y+x) * conj (tentBox ε y) =
      S.indicator (fun _ => ((ε:ℂ)⁻¹)^2) y := by
    by_cases h : y+x ∈ tentInterval ε <;> by_cases k : y ∈ tentInterval ε <;>
      simp [tentBox, indicator, he, h, k, sq]
  simp_rw [hbox]
  rw [integral_indicator_const _ hs, Complex.real_smul]
  have hvol : volume.real S = max (ε - |x|) 0 := by
    unfold S
    rw [volume_real_Icc]
    congr 1
    rcases le_total 0 x with hx|hx
    · rw [max_eq_left (by linarith), min_eq_right (by linarith), abs_of_nonneg hx]
      ring
    · rw [max_eq_right (by linarith), min_eq_left (by linarith), abs_of_nonpos hx]
      ring
  rw [hvol, RandomGrid.tent]
  have hm : max (ε - |x|) 0 = ε * max (1 - |x| / ε) 0 := by
    rw [mul_max_of_nonneg _ _ hε.le, mul_sub, mul_one, mul_zero, mul_div_cancel₀ _ hε.ne']
  rw [hm]
  push_cast
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  field_simp

/-- Parseval for the interval and a translate gives inversion of the tent
at every point, including both endpoints of its support. -/
theorem tentWeight_inversion {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    (∫ ξ, tentWeight ε ξ * character (x*ξ)) = (RandomGrid.tent ε x : ℂ) := by
  have he := Auto.integral_mul_conj_fourier (f := tentBox ε ∘ fun u => u + x)
    ((box_L1 ε).comp_add_right x)
    ((box_L2 ε).comp_measurePreserving (measurePreserving_add_right volume x))
    (box_L1 ε) (box_L2 ε)
  refine Eq.trans ?_ (he.trans (overlap hε x))
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [translate_transform, tentWeight, Complex.star_def]
  ring

end HyperbolicCorners.Fourier
