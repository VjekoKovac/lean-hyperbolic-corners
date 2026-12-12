module

public import HyperbolicCorners.Auto.RowIntegral
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # A concrete density on the integration interval

We use a polynomial weight on the closed interval [1,2], with an order-six
zero at each endpoint. The restriction to that interval is part of the law
and the multiplier. The formulas for derivatives use the polynomial extension.
-/

@[expose] public section
noncomputable section
namespace HyperbolicCorners.Fourier
open Set MeasureTheory Real

def ζ (u : ℝ) : ℝ := 12012 * (u-1)^6 * (2-u)^6

def ζ₁ (u : ℝ) : ℝ := 72072 * (u-1)^5 * (2-u)^5 * (3-2*u)

def ζ₂ (u : ℝ) : ℝ := 72072 * (5*(u-1)^4 * (2-u)^4 * (3-2*u)^2 - 2*(u-1)^5*(2-u)^5)

def multiplier (ξ ν : ℝ) : ℂ :=
  ∫ u in (1:ℝ)..2, (ζ u : ℂ) * oscillation (fun t => 2 * π * (ξ * t + ν / t)) u

def ζLaw : Measure ℝ :=
  (volume.restrict (Ioc 1 2)).withDensity (fun u => ENNReal.ofReal (ζ u))

theorem ζ_deriv (u : ℝ) : HasDerivAt ζ (ζ₁ u) u := by
  have ha := (hasDerivAt_id' u).sub_const 1
  have hb := (hasDerivAt_id' u).const_sub 2
  convert ((ha.pow 6).const_mul 12012).mul (hb.pow 6) using 1
  · rfl
  simp only [Pi.pow_apply]
  unfold ζ₁
  ring

theorem ζ₁_deriv (u : ℝ) : HasDerivAt ζ₁ (ζ₂ u) u := by
  have ha := (hasDerivAt_id' u).sub_const 1
  have hb := (hasDerivAt_id' u).const_sub 2
  have hc := ((hasDerivAt_id' u).const_mul 2).const_sub 3
  convert (((ha.pow 5).const_mul 72072).mul (hb.pow 5)).mul hc using 1
  · rfl
  simp only [Pi.pow_apply, Pi.mul_apply]
  unfold ζ₂
  ring

@[fun_prop] theorem continuous_ζ : Continuous ζ := by unfold ζ; fun_prop
@[fun_prop] theorem continuous_ζ₁ : Continuous ζ₁ := by unfold ζ₁; fun_prop
@[fun_prop] theorem continuous_ζ₂ : Continuous ζ₂ := by unfold ζ₂; fun_prop

theorem ζ_nonneg (u : ℝ) : 0 ≤ ζ u := by unfold ζ; positivity

theorem ζ_le {u : ℝ} (hu : u ∈ Icc 1 2) : ζ u ≤ 12012 := by
  have h₁ : 0 ≤ u-1 := by linarith [hu.1]
  have h₂ : 0 ≤ 2-u := by linarith [hu.2]
  unfold ζ
  calc
    _ ≤ 12012 * (1:ℝ)^6 * 1^6 := by gcongr <;> linarith
    _ = _ := by norm_num

theorem ζ_bounds {u : ℝ} (hu : u ∈ Icc (1:ℝ) 2) :
    |ζ u| ≤ 10^6 ∧ |ζ₁ u| ≤ 10^6 ∧ |ζ₂ u| ≤ 10^6 := by
  have h₁ : |u-1| ≤ 1 := abs_le.mpr (by constructor <;> linarith [hu.1,hu.2])
  have h₂ : |2-u| ≤ 1 := abs_le.mpr (by constructor <;> linarith [hu.1,hu.2])
  have h₃ : |3-2*u| ≤ 1 := abs_le.mpr (by constructor <;> linarith [hu.1,hu.2])
  refine ⟨?_,?_,?_⟩
  · rw [abs_of_nonneg (ζ_nonneg _)]
    linarith [ζ_le hu]
  · simp only [ζ₁, abs_mul, abs_pow]
    calc
      _ ≤ |(72072:ℝ)| * (1:ℝ)^5 * 1^5 * 1 := by gcongr
      _ ≤ _ := by norm_num
  · rw [ζ₂, abs_mul]
    apply (mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)).trans
    simp only [abs_mul, abs_pow]
    calc
      _ ≤ |(72072:ℝ)| * (|(5:ℝ)| * 1^4 * 1^4 * 1^2 + |(2:ℝ)| * 1^5 * 1^5) := by gcongr
      _ ≤ _ := by norm_num

/-- Exact normalization by a polynomial primitive in the shifted variable. -/
theorem integral_ζ : (∫ u in (1:ℝ)..2, ζ u) = 1 := by
  let p := fun u : ℝ => (1716) * (u-1)^7 +
    (-9009) * (u-1)^8 +
    (20020) * (u-1)^9 +
    (-24024) * (u-1)^10 +
    (16380) * (u-1)^11 +
    (-6006) * (u-1)^12 +
    (924) * (u-1)^13
  have hd (u : ℝ) : HasDerivAt p (ζ u) u := by
    have h := (hasDerivAt_id' u).sub_const 1
    convert ((((((((h.pow 7).const_mul 1716).add
      ((h.pow 8).const_mul (-9009))).add
      ((h.pow 9).const_mul (20020))).add
      ((h.pow 10).const_mul (-24024))).add
      ((h.pow 11).const_mul (16380))).add
      ((h.pow 12).const_mul (-6006))).add
      ((h.pow 13).const_mul (924))) using 1
    unfold ζ
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (continuous_ζ.intervalIntegrable _ _)]
  norm_num [p]

instance : IsProbabilityMeasure ζLaw where
  measure_univ := by
    have hi : IntegrableOn ζ (Ioc 1 2) := continuous_ζ.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have he := integral_ζ
    rw [intervalIntegral.integral_of_le (by norm_num)] at he
    rw [ζLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall ζ_nonneg), he,
      ENNReal.ofReal_one]

theorem ζLaw_support : ∀ᵐ u ∂ζLaw, u ∈ Icc (1:ℝ) 2 := by
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  exact (ae_restrict_mem measurableSet_Ioc).mono (fun _ hx => Ioc_subset_Icc_self hx)

theorem integral_ζLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) :
    (∫ u, g u ∂ζLaw) = ∫ u in (1:ℝ)..2, ζ u • g u := by
  rw [ζLaw, integral_withDensity_eq_integral_toReal_smul continuous_ζ.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le (by norm_num)]
  simp_rw [ENNReal.toReal_ofReal (ζ_nonneg _)]

end HyperbolicCorners.Fourier
