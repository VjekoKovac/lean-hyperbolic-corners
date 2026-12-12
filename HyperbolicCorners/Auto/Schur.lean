/-
The first two lemmas are adapted from Auto.mfk_sqrt_sq and Auto.mfk_schur
in DFR/Auto/MonomialSmoothing/GlobalSmoothingAndOriginalMonomials.lean,
roos-j/lean-dfr, revision ae7ca1ad73ec28df0d92641b573f792bd4d6c7de.
Copyright (c) 2026 Joris Roos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
The source file credits Codex. Here we permit exceptional null sets of rows
and columns and use the product measure on the left.
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Tactic.Ring

/-! # The Schur estimate used after comparing two rows

The measure may be Lebesgue measure restricted to the row interval.
All row and column estimates are almost-everywhere statements.
-/

@[expose] public section

namespace HyperbolicCorners.Fourier
open MeasureTheory
open scoped ENNReal

private theorem sqrt_sq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x := by
  rw [← ENNReal.rpow_mul]
  norm_num

/-- Schur's test by weighted Cauchy–Schwarz. -/
theorem schur_weighted {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {a b : α → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b)
    {K : α → α → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
    {R S : α → ℝ≥0∞} (hR : ∀ᵐ ξ ∂μ, ∫⁻ η, K ξ η ∂μ ≤ R ξ)
    (hS : ∀ᵐ η ∂μ, ∫⁻ ξ, K ξ η ∂μ ≤ S η) :
    ∫⁻ z, a z.1 * b z.2 * K z.1 z.2 ∂(μ.prod μ)
      ≤ (∫⁻ ξ, a ξ ^ 2 * R ξ ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ η, b η ^ 2 * S η ∂μ) ^ (1 / 2 : ℝ) := by
  have hK' : Measurable (fun z : α × α => K z.1 z.2) := hK
  have hsq : Measurable (fun z : α × α => K z.1 z.2 ^ (1 / 2 : ℝ)) := hK'.pow_const _
  set f := fun z : α × α => a z.1 * K z.1 z.2 ^ (1 / 2 : ℝ)
  set g := fun z : α × α => b z.2 * K z.1 z.2 ^ (1 / 2 : ℝ)
  have hf : Measurable f := (ha.comp measurable_fst).mul hsq
  have hg : Measurable g := (hb.comp measurable_snd).mul hsq
  have hfg : ∀ z : α × α, (f * g) z = a z.1 * b z.2 * K z.1 z.2 := by
    intro z
    simp only [f, g, Pi.mul_apply]
    have : K z.1 z.2 ^ (1 / 2 : ℝ) * K z.1 z.2 ^ (1 / 2 : ℝ) = K z.1 z.2 := by
      rw [← sq, ← ENNReal.rpow_two, sqrt_sq]
    calc
      _ = a z.1 * b z.2 * (K z.1 z.2 ^ (1 / 2 : ℝ) * K z.1 z.2 ^ (1 / 2 : ℝ)) := by ring
      _ = _ := by rw [this]
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.prod μ) Real.HolderConjugate.two_two
    hf.aemeasurable hg.aemeasurable
  simp_rw [hfg] at hH
  refine hH.trans ?_
  have hf2 : ∀ z : α × α, f z ^ (2 : ℝ) = a z.1 ^ 2 * K z.1 z.2 := by
    intro z
    simp only [f]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), sqrt_sq, ENNReal.rpow_two]
  have hg2 : ∀ z : α × α, g z ^ (2 : ℝ) = b z.2 ^ 2 * K z.1 z.2 := by
    intro z
    simp only [g]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), sqrt_sq, ENNReal.rpow_two]
  simp_rw [hf2, hg2]
  gcongr
  · rw [lintegral_prod (fun z : α × α => a z.1 ^ 2 * K z.1 z.2)
      (((ha.comp measurable_fst).pow_const 2).mul hK').aemeasurable]
    apply lintegral_mono_ae
    filter_upwards [hR] with ξ hξ
    rw [lintegral_const_mul _ (show Measurable (fun η => K ξ η) from hK'.comp
      measurable_prodMk_left)]
    exact mul_le_mul_right hξ _
  · rw [lintegral_prod_symm (fun z : α × α => b z.2 ^ 2 * K z.1 z.2)
      (((hb.comp measurable_snd).pow_const 2).mul hK').aemeasurable]
    apply lintegral_mono_ae
    filter_upwards [hS] with η hη
    rw [lintegral_const_mul _ (show Measurable (fun ξ => K ξ η) from hK'.comp
      measurable_prodMk_right)]
    exact mul_le_mul_right hη _

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
  {K : X → X → ℂ} {f : X → ℂ} {L : ℝ}

omit [SFinite μ] in
private theorem lower_integral_le {g : X → ℂ} (h : Integrable g μ ∧ ∫ y, ‖g y‖ ∂μ ≤ L) :
    ∫⁻ y, ‖g y‖ₑ ∂μ ≤ ENNReal.ofReal L := by
  have h' := ofReal_integral_eq_lintegral_ofReal h.1.norm
    (Filter.Eventually.of_forall fun x => norm_nonneg (g x))
  simp_rw [ofReal_norm] at h'
  exact h'.symm.le.trans (ENNReal.ofReal_le_ofReal h.2)

/-- The absolute quadratic form bound for a complex kernel. The left side
is the form of the operator `T T*` when `K` consists of row inner products. -/
theorem schur_quadratic (hL : 0 ≤ L)
    (hK : Measurable (Function.uncurry K)) (hf : Measurable f)
    (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hr : ∀ᵐ x ∂μ, Integrable (K x) μ ∧ ∫ y, ‖K x y‖ ∂μ ≤ L)
    (hc : ∀ᵐ y ∂μ, Integrable (fun x => K x y) μ ∧ ∫ x, ‖K x y‖ ∂μ ≤ L) :
    ‖∫ p, K p.1 p.2 * star (f p.1) * f p.2 ∂(μ.prod μ)‖ ≤ L * ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h := schur_weighted (μ := μ) hf.eNorm hf.eNorm (K := fun x y => ‖K x y‖ₑ)
    hK.eNorm (R := fun _ => ENNReal.ofReal L) (S := fun _ => ENNReal.ofReal L)
    (hr.mono fun _ hx => lower_integral_le hx)
    (hc.mono fun _ hy => lower_integral_le hy)
  rw [← sq, ← ENNReal.rpow_two, sqrt_sq,
    lintegral_mul_const' _ _ ENNReal.ofReal_ne_top] at h
  have he := ofReal_integral_eq_lintegral_ofReal hf2
    (Filter.Eventually.of_forall fun x => sq_nonneg ‖f x‖)
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at he
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL (integral_nonneg (fun _ => sq_nonneg _))),
    ENNReal.ofReal_mul hL, he, mul_comm, ofReal_norm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono ?_).trans h)
  intro p
  dsimp only
  rw [eNorm_mul, eNorm_mul, ← ofReal_norm (star _), norm_star, ofReal_norm]
  exact le_of_eq (by ring)

end HyperbolicCorners.Fourier
