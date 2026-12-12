module

public import HyperbolicCorners.Auto.Slices
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Inverting the weighted partial Fourier transforms

An integrable frequency weight representing the tent permits absolute
integration. We first invert each slice and then use Fubini to obtain
the hyperbolic multiplier. No smoothness of the indicator is required.
-/

@[expose] public section

noncomputable section
namespace HyperbolicCorners.Fourier
open Set MeasureTheory Smoothing RandomGrid

variable {A : Set (ℝ × ℝ)} {w : ℝ → ℂ} {ε : ℝ}

private theorem invert_slice (hw : Measurable w) (hi : Integrable w)
    (hinv : ∀ x : ℝ, (∫ ξ, w ξ * character (x*ξ)) = (tent ε x : ℂ))
    (hA : IsCompact A) (x y : ℝ) :
    (∫ ξ, weighted w (xCoeff A) ξ y * character (x*ξ)) =
      (conv ε x (fun t => A.indicator (fun _ => 1) (t,y)) : ℂ) := by
  let f (t : ℝ) := A.indicator (fun _ => (1 : ℂ)) (t,y)
  let T := (fun t => (t,y)) ⁻¹' A
  have hm : MeasurableSet T := hA.measurableSet.preimage (measurable_id.prodMk measurable_const)
  have ht : volume T ≠ ⊤ := measure_ne_top_of_subset
    (show T ⊆ Prod.fst '' A from fun t h => ⟨(t,y),h,rfl⟩) (hA.image continuous_fst).measure_lt_top.ne
  have hf : Measurable f :=
    (measurable_const.indicator hA.measurableSet).comp (measurable_id.prodMk measurable_const)
  have hfi : Integrable f := by
    have e : f = T.indicator (fun _ => (1 : ℂ)) := by
      ext t
      by_cases h : (t,y) ∈ A <;> simp [f,T,h]
    rw [e]
    exact (integrable_indicator_iff hm).mpr (integrableOn_const ht)
  let g (ξ t : ℝ) := w ξ * character ((x-t)*ξ) * f t
  have hg : Measurable (Function.uncurry g) :=
    ((hw.comp measurable_fst).mul
      (show Measurable (fun z : ℝ × ℝ => character ((x-z.2)*z.1)) by fun_prop)).mul
      (hf.comp measurable_snd)
  have hgi : Integrable (Function.uncurry g) (volume.prod volume) := by
    refine (hi.norm.mul_prod hfi.norm).mono' hg.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    simp [Function.uncurry, g]
  have first (ξ : ℝ) :
      weighted w (xCoeff A) ξ y * character (x*ξ) = ∫ t, g ξ t := by
    rw [weighted, xCoeff, ← integral_const_mul, ← integral_mul_const]
    apply integral_congr_ae
    refine ae_of_all _ fun t => ?_
    dsimp only [g, f]
    rw [sub_mul, sub_eq_add_neg, character_add]
    ring
  have second (t : ℝ) :
      (∫ ξ, g ξ t) = ((tent ε (x-t) * A.indicator (fun _ => (1 : ℝ)) (t,y) : ℝ) : ℂ) := by
    unfold g
    rw [integral_mul_const, hinv]
    by_cases h : (t,y) ∈ A <;> simp [f,h]
  simp_rw [first]
  rw [integral_integral_swap hgi]
  simp_rw [second]
  exact integral_complex_ofReal

/-- Separate two partial inversions by the multiplier identity. -/
private theorem piece_factor {c d : ℝ → ℝ → ℂ}
    (hc : Measurable (Function.uncurry c)) (hd : Measurable (Function.uncurry d))
    {u : ℝ → ℝ} (hu : Integrable u) (hc' : ∀ ξ y, ‖c ξ y‖ ≤ u ξ)
    (hd' : ∀ ξ x, ‖d ξ x‖ ≤ u ξ) (p : ℝ × ℝ) :
    piece c d p = ∫ t,
      (∫ ξ, c ξ p.2 * character ((p.1+t)*ξ)) *
      (∫ η, d η p.1 * character ((p.2+1/t)*η)) ∂ζLaw := by
  let g (t : ℝ) (q : ℝ × ℝ) :=
    c q.1 p.2 * character ((p.1+t)*q.1) * (d q.2 p.1 * character ((p.2+1/t)*q.2))
  have hm : Measurable (Function.uncurry g) := by
    have h₁ : Measurable (fun z : ℝ × ℝ × ℝ => character ((p.1+z.1)*z.2.1)) := by fun_prop
    have h₂ : Measurable (fun z : ℝ × ℝ × ℝ => character ((p.2+1/z.1)*z.2.2)) := by fun_prop
    exact ((hc.comp (measurable_snd.fst.prodMk measurable_const)).mul h₁).mul
      ((hd.comp (measurable_snd.snd.prodMk measurable_const)).mul h₂)
  have hi : Integrable (Function.uncurry g) (ζLaw.prod volume) := by
    have hv : Integrable (fun q : ℝ × ℝ => u q.1 * u q.2) := hu.mul_prod hu
    refine (hv.comp_snd ζLaw).mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    simp only [Function.uncurry, g, norm_mul, norm_character, mul_one]
    exact mul_le_mul (hc' _ _) (hd' _ _) (norm_nonneg _) ((norm_nonneg _).trans (hc' _ p.2))
  have first (t : ℝ) : (∫ q, g t q) =
      (∫ ξ, c ξ p.2 * character ((p.1+t)*ξ)) * (∫ η, d η p.1 * character ((p.2+1/t)*η)) :=
    integral_prod_mul (fun ξ => c ξ p.2 * character ((p.1+t)*ξ))
      (fun η => d η p.1 * character ((p.2+1/t)*η))
  have second (q : ℝ × ℝ) :
      multiplier q.1 q.2 * c q.1 p.2 * d q.2 p.1 * character (p.1*q.1 + p.2*q.2) =
        ∫ t, g t q ∂ζLaw := by
    rw [multiplier_integral, ← integral_mul_const, ← integral_mul_const, ← integral_mul_const]
    apply integral_congr_ae
    refine ae_of_all _ fun t => ?_
    dsimp only [g]
    rw [show (p.1+t)*q.1 = p.1*q.1 + q.1*t by ring,
      show (p.2+1/t)*q.2 = p.2*q.2 + q.2/t by ring]
    simp only [character_add]
    ring
  unfold piece
  simp_rw [second, ← first]
  exact (integral_integral_swap hi).symm

theorem weighted_piece_inverse (hw : Measurable w) (hi : Integrable w)
    (hinv : ∀ x : ℝ, (∫ ξ, w ξ * character (x*ξ)) = (tent ε x : ℂ))
    (hA : IsCompact A) (hbox : ∃ z, A ⊆ box 8 z) (p : ℝ × ℝ) :
    piece (weighted w (xCoeff A)) (weighted w (yCoeff A)) p =
      (smoothed ζLaw A 1 ε p : ℂ) := by
  have hm {c : ℝ → ℝ → ℂ} (hc : Measurable (Function.uncurry c)) :
      Measurable (Function.uncurry (weighted w c)) := (hw.comp measurable_fst).mul hc
  have hb {c : ℝ → ℝ → ℂ} (hc : ∀ ξ y, ‖c ξ y‖ ≤ 16) (ξ y : ℝ) :
      ‖weighted w c ξ y‖ ≤ ‖w ξ‖ * 16 := by
    rw [weighted, norm_mul]
    exact mul_le_mul_of_nonneg_left (hc _ _) (norm_nonneg _)
  have hA' : IsCompact (Prod.swap ⁻¹' A) := by
    rw [show Prod.swap ⁻¹' A = Prod.swap '' A by ext ⟨x,y⟩; simp]
    exact hA.image continuous_swap
  rw [piece_factor (hm (xCoeff_meas hA)) (hm (yCoeff_meas hA)) (hi.norm.mul_const 16)
    (hb (xCoeff_bound hA hbox)) (hb (yCoeff_bound hA hbox))]
  unfold yCoeff smoothed
  simp only [mul_one, inv_one, one_mul]
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  dsimp only
  rw [invert_slice hw hi hinv hA, invert_slice hw hi hinv hA', Complex.ofReal_mul]
  have he (v : ℝ) :
      (Prod.swap ⁻¹' A).indicator (fun _ => (1 : ℝ)) (v,p.1) =
        A.indicator (fun _ => 1) (p.1,v) :=
    indicator_comp_right (s := A) Prod.swap (g := fun _ => (1 : ℝ)) (x := (v,p.1))
  simp only [he]

end HyperbolicCorners.Fourier
