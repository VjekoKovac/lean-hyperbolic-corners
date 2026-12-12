/-
Parts adapted from DFR/Auto/VanDerCorput.lean in roos-j/lean-dfr,
revision ae7ca1ad73ec28df0d92641b573f792bd4d6c7de.
Copyright (c) 2026 Joris Roos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
The original file identifies Claude as the generator. The adaptations below
allow local phase regularity and a complex amplitude and use the explicit
hyperbolic phase. The named source lemmas are listed at the corresponding proofs.
-/
module

public import HyperbolicCorners.Auto.Fourier
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Oscillatory integrals for a pair of rows

We use the integration by parts and interval splitting arguments of
`DFR/Auto/VanDerCorput.lean`. The hypotheses here are local to the rectangle
and include a continuously differentiable complex amplitude. In particular,
monotonicity of the first derivative is unnecessary.
-/

@[expose] public section

noncomputable section

namespace HyperbolicCorners.Fourier

open Real Set MeasureTheory intervalIntegral

/-- An oscillation with argument in radians, as in DFR's `Auto.expPhase`. -/
def oscillation (φ : ℝ → ℝ) (x : ℝ) : ℂ := Complex.exp ((φ x : ℂ) * Complex.I)

theorem norm_oscillation (φ : ℝ → ℝ) (x : ℝ) : ‖oscillation φ x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

-- Adapted from Auto.hasDerivAt_expPhase.
theorem oscillation_deriv {φ : ℝ → ℝ} {d x : ℝ} (hd : HasDerivAt φ d x) :
    HasDerivAt (oscillation φ) (((d : ℂ) * Complex.I) * oscillation φ x) x := by
  have hd' := (hd.ofReal_comp.mul_const Complex.I).cexp
  rw [mul_comm] at hd'
  exact hd'

variable {a b C K μ M : ℝ} {φ D H : ℝ → ℝ} {g g' : ℝ → ℂ}

/-- Integration by parts with a nonstationary real phase. Both g and its first
derivative have norm at most C. The constants μ and M bound the magnitude of the
phase derivative from below and the magnitude of its second derivative from above. -/
theorem weighted_ibp (hab : a ≤ b) (hμ : 0 < μ) (hC : 0 ≤ C)
    (hφ : ∀ x ∈ Icc a b, HasDerivAt φ (D x) x)
    (hD : ∀ x ∈ Icc a b, HasDerivAt D (H x) x)
    (hH : ContinuousOn H (Icc a b))
    (hlow : ∀ x ∈ Icc a b, μ ≤ |D x|) (hhigh : ∀ x ∈ Icc a b, |H x| ≤ M)
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hgc : ContinuousOn g' (Icc a b))
    (hbound : ∀ x ∈ Icc a b, ‖g x‖ ≤ C ∧ ‖g' x‖ ≤ C) :
    ‖∫ x in a..b, g x * oscillation φ x‖ ≤
      2 * (C * μ⁻¹) + (C * μ⁻¹ + C * (M * (μ⁻¹)^2)) * (b-a) := by
  -- With a weight, the IBP multiplier in Auto.norm_integral_expPhase_ibp
  -- becomes g times the reciprocal of iD. Differentiate both factors.
  rw [← uIcc_of_le hab] at hφ hD hH hlow hhigh hg hgc hbound
  let f := fun x => (D x : ℂ) * Complex.I
  let f' := fun x => (H x : ℂ) * Complex.I
  let w := fun x => (f x)⁻¹
  let w' := fun x => -(f' x) / (f x)^2
  let v' := fun x => f x * oscillation φ x
  let u := fun x => g x * w x
  let u' := fun x => g' x * w x + g x * w' x
  have hn (x : ℝ) : ‖f x‖ = |D x| := by
    simp [f]
  have hne (x : ℝ) (hx : x ∈ uIcc a b) : f x ≠ 0 :=
    norm_pos_iff.mp ((hμ.trans_le (hlow x hx)).trans_eq (hn x).symm)
  have hf (x : ℝ) (hx : x ∈ uIcc a b) : HasDerivAt f (f' x) x :=
    (hD x hx).ofReal_comp.mul_const Complex.I
  have hw (x : ℝ) (hx : x ∈ uIcc a b) : HasDerivAt w (w' x) x :=
    (hf x hx).inv (hne x hx)
  have hu (x : ℝ) (hx : x ∈ uIcc a b) : HasDerivAt u (u' x) x :=
    (hg x hx).mul (hw x hx)
  have hv (x : ℝ) (hx : x ∈ uIcc a b) : HasDerivAt (oscillation φ) (v' x) x :=
    oscillation_deriv (hφ x hx)
  have hfc : ContinuousOn f (uIcc a b) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hwc : ContinuousOn w (uIcc a b) := fun x hx => (hw x hx).continuousAt.continuousWithinAt
  have hvc : ContinuousOn (oscillation φ) (uIcc a b) :=
    fun x hx => (hv x hx).continuousAt.continuousWithinAt
  have hgc₀ : ContinuousOn g (uIcc a b) :=
    fun x hx => (hg x hx).continuousAt.continuousWithinAt
  have hfc' : ContinuousOn f' (uIcc a b) :=
    (Complex.continuous_ofReal.comp_continuousOn hH).mul continuousOn_const
  have hwc' : ContinuousOn w' (uIcc a b) :=
    hfc'.neg.div (hfc.pow 2) (fun x hx => pow_ne_zero 2 (hne x hx))
  have huc' : ContinuousOn u' (uIcc a b) := (hgc.mul hwc).add (hgc₀.mul hwc')
  have hvc' : ContinuousOn v' (uIcc a b) := hfc.mul hvc
  have hparts := integral_mul_deriv_eq_deriv_mul hu hv huc'.intervalIntegrable
    hvc'.intervalIntegrable
  have hkey : (∫ x in a..b, u x * v' x) = ∫ x in a..b, g x * oscillation φ x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    change g x * (f x)⁻¹ * (f x * oscillation φ x) = _
    rw [← mul_assoc, mul_assoc (g x), inv_mul_cancel₀ (hne x hx), mul_one]
  rw [hkey] at hparts
  have hwinv (x : ℝ) (hx : x ∈ uIcc a b) : ‖w x‖ ≤ μ⁻¹ := by
    unfold w
    rw [norm_inv, hn]
    exact inv_anti₀ hμ (hlow x hx)
  have hwd (x : ℝ) (hx : x ∈ uIcc a b) : ‖w' x‖ ≤ M * (μ⁻¹)^2 := by
    have hfn : ‖f' x‖ = |H x| := by simp [f']
    unfold w'
    rw [norm_div, norm_neg, hfn, norm_pow, div_eq_mul_inv, ← inv_pow, ← norm_inv]
    exact mul_le_mul (hhigh x hx) (pow_le_pow_left₀ (norm_nonneg _) (hwinv x hx) 2)
      (sq_nonneg _) ((abs_nonneg _).trans (hhigh x hx))
  have hb (x : ℝ) (hx : x ∈ uIcc a b) : ‖u x * oscillation φ x‖ ≤ C * μ⁻¹ := by
    unfold u
    rw [norm_mul, norm_oscillation, mul_one, norm_mul]
    exact mul_le_mul (hbound x hx).1 (hwinv x hx) (norm_nonneg _) hC
  have hr (x : ℝ) (hx : x ∈ uIcc a b) :
      ‖u' x * oscillation φ x‖ ≤ C * μ⁻¹ + C * (M * (μ⁻¹)^2) := by
    rw [norm_mul, norm_oscillation, mul_one]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul (hbound x hx).2 (hwinv x hx) (norm_nonneg _) hC)
      (mul_le_mul (hbound x hx).1 (hwd x hx) (norm_nonneg _) hC)
  have hrem := norm_integral_le_of_norm_le_const (a := a) (b := b)
    (f := fun x => u' x * oscillation φ x) (fun x hx => hr x (uIoc_subset_uIcc hx))
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hrem
  rw [hparts]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) hrem).trans ?_)
  linarith only [hb a left_mem_uIcc, hb b right_mem_uIcc]

/-- Remove the interval of radius ρ around c, clipping it at the endpoints.
The centre may lie outside the original interval. -/
theorem split_exceptional {c ρ : ℝ} (hab : a ≤ b) (hρ : 0 < ρ) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hc : ContinuousOn g (Icc a b)) (hg : ∀ x ∈ Icc a b, ‖g x‖ ≤ C)
    (hoff : ∀ s t : ℝ, a ≤ s → s ≤ t → t ≤ b → (∀ x ∈ Icc s t, ρ ≤ |x-c|) →
      ‖∫ x in s..t, g x‖ ≤ K) :
    ‖∫ x in a..b, g x‖ ≤ 2 * K + 2 * C * ρ := by
  -- The clipping and interval decomposition adapt Auto.norm_integral_expPhase_split.
  let p := max a (min b (c-ρ))
  let q := min b (max a (c+ρ))
  have hap : a ≤ p := le_max_left _ _
  have hpb : p ≤ b := max_le hab (min_le_left _ _)
  have haq : a ≤ q := le_min hab (le_max_left _ _)
  have hqb : q ≤ b := min_le_left _ _
  have hpq : p ≤ q := by
    refine max_le haq (le_min (min_le_left _ _) ?_)
    exact (min_le_right _ _).trans ((by linarith : c-ρ ≤ c+ρ).trans (le_max_right _ _))
  have hlen : q - p ≤ 2 * ρ := by
    simp only [p, q, min_def, max_def]
    split_ifs <;> linarith
  have hint (s t : ℝ) (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
      IntervalIntegrable g volume s t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hst]
    exact hc.mono (Icc_subset_Icc hs ht)
  have hleft : ‖∫ x in a..p, g x‖ ≤ K := by
    rcases hap.eq_or_lt with he | hl
    · simpa [he] using hK
    refine hoff a p le_rfl hap hpb fun x hx => ?_
    have hpa : a < min b (c-ρ) := lt_of_not_ge fun h => hl.not_ge (max_le le_rfl h)
    have hxp : x ≤ c-ρ := hx.2.trans ((max_eq_right hpa.le).le.trans (min_le_right _ _))
    linarith only [hxp, neg_le_abs (x-c)]
  have hright : ‖∫ x in q..b, g x‖ ≤ K := by
    rcases hqb.eq_or_lt with he | hl
    · simpa [he] using hK
    refine hoff q b haq hqb le_rfl fun x hx => ?_
    have hqb' : max a (c+ρ) < b := lt_of_not_ge fun h => hl.not_ge (le_min le_rfl h)
    have hqx : c+ρ ≤ x := (le_max_right _ _).trans ((min_eq_right hqb'.le).ge.trans hx.1)
    linarith only [hqx, le_abs_self (x-c)]
  have hmid : ‖∫ x in p..q, g x‖ ≤ 2 * C * ρ := by
    have h := norm_integral_le_of_norm_le_const (a := p) (b := q) (f := g) (C := C) <|
      fun x hx => hg x (Icc_subset_Icc hap hqb (by
        rw [← uIcc_of_le hpq]
        exact uIoc_subset_uIcc hx))
    rw [abs_of_nonneg (sub_nonneg.mpr hpq)] at h
    linarith only [h, mul_le_mul_of_nonneg_left hlen hC]
  rw [← integral_add_adjacent_intervals (hint a q le_rfl haq hqb) (hint q b haq hqb le_rfl),
    ← integral_add_adjacent_intervals (hint a p le_rfl hap hpb) (hint p q hap hpq hqb)]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) hright).trans ?_)
  linarith only [hleft, hmid]

/-- Constant for one outer interval, with the normalization ρ³T ≥ 1 and
T equal to the angular frequency times the row spacing. -/
def outerConstant : ℝ := 4 * 14336 + 2 * 786432 * 14336^2

private theorem outer_bound {ρ T : ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hT : 0 < T) (hmin : 1 ≤ ρ^3 * T) (hlen : b-a ≤ 2) :
    2 * (C * (ρ*T/14336)⁻¹) +
      (C * (ρ*T/14336)⁻¹ + C * (786432*T * ((ρ*T/14336)⁻¹)^2)) * (b-a) ≤
      outerConstant * C * ρ := by
  have h₀ : (ρ*T/14336)⁻¹ ≤ 14336 * ρ^2 := by
    rw [inv_div, div_le_iff₀ (by positivity)]
    linarith only [hmin]
  have h₁ : (ρ*T/14336)⁻¹ ≤ 14336 * ρ := by nlinarith only [h₀, mul_le_mul_of_nonneg_left hρ' hρ.le]
  have h₂ : 786432*T * ((ρ*T/14336)⁻¹)^2 ≤ 786432 * 14336^2 * ρ := by
    calc
      _ = 786432 * 14336 / ρ * (ρ*T/14336)⁻¹ := by field_simp
      _ ≤ 786432 * 14336 / ρ * (14336 * ρ^2) := mul_le_mul_of_nonneg_left h₀ (by positivity)
      _ = _ := by field_simp
  calc
    _ ≤ 2 * (C * (14336 * ρ)) + (C * (14336 * ρ) + C * (786432 * 14336^2 * ρ)) * 2 := by
      refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ hC)
        (by norm_num)) ?_
      refine (mul_le_mul_of_nonneg_left hlen (by positivity)).trans ?_
      exact mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left h₁ hC) (mul_le_mul_of_nonneg_left h₂ hC))
        (by norm_num)
    _ = _ := by unfold outerConstant; ring

variable {N A B x x' ρ : ℝ}

private theorem curvature_continuous (N : ℝ) (hx : x ∈ window) (hx' : x' ∈ window)
    (hu : x - A ∈ window) (hu' : x' - A ∈ window)
    (hy : ∀ y ∈ Icc a b, y ∈ window ∧ y - B ∈ window) :
    ContinuousOn (rowCurvature N A B x x') (Icc a b) := by
  have hp : 0 < rootSum x x' := by
    unfold rootSum
    exact add_pos (sqrt_pos.2 (by linarith [hx.1])) (sqrt_pos.2 (by linarith [hx'.1]))
  have hq : 0 < rootSum (x - A) (x' - A) := by
    unfold rootSum
    exact add_pos (sqrt_pos.2 (by linarith [hu.1])) (sqrt_pos.2 (by linarith [hu'.1]))
  unfold rowCurvature
  refine continuousOn_const.mul (ContinuousOn.sub ?_ ?_)
  · refine continuousOn_const.div
      (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).sqrt.pow 3)) ?_
    intro y h
    exact (mul_pos hq (pow_pos (sqrt_pos.2 (by linarith [(hy y h).2.1])) 3)).ne'
  · refine continuousOn_const.div (continuousOn_const.mul (continuousOn_id.sqrt.pow 3)) ?_
    intro y h
    exact (mul_pos hp (pow_pos (sqrt_pos.2 (by linarith [(hy y h).1.1])) 3)).ne'

/-- The bound on a pair of well-separated rows, with standard Fourier
normalization. A choice of ρ satisfying ρ⁴L = 1 gives the power L^(-1/4).
The amplitude g can incorporate the product of the amplitudes of the two rows. -/
theorem row_integral_le (hab : a ≤ b) (hC : 0 ≤ C)
    (hx : x ∈ window) (hx' : x' ∈ window) (hu : x - A ∈ window) (hu' : x' - A ∈ window)
    (hy : ∀ y ∈ Icc a b, y ∈ window ∧ y - B ∈ window)
    (hg : ∀ y ∈ Icc a b, HasDerivAt g (g' y) y)
    (hgc : ContinuousOn g' (Icc a b))
    (hbound : ∀ y ∈ Icc a b, ‖g y‖ ≤ C ∧ ‖g' y‖ ≤ C)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hL : 1 ≤ ρ^4 * (|N * A| + |N * B|)) (hd : ρ ≤ |x-x'|) :
    ‖∫ y in a..b, g y * oscillation (fun z => 2 * π * rowPhase N A B x x' z) y‖ ≤
      (2 * outerConstant + 2) * C * ρ := by
  let L := |N * A| + |N * B|
  let T := 2 * π * L * |x-x'|
  let ψ := fun z => 2 * π * rowPhase N A B x x' z
  let D := fun z => 2 * π * rowDerivative N A B x x' z
  let H := fun z => 2 * π * rowCurvature N A B x x' z
  have hL₀ : 0 ≤ L := by unfold L; positivity
  have hTmin : 1 ≤ ρ^3 * T := by
    have hπ : 1 ≤ 2 * π := by linarith [two_le_pi]
    calc
      _ ≤ ρ^4 * L := hL
      _ = ρ^3 * (1 * L * ρ) := by ring
      _ ≤ _ := by unfold T; gcongr
  have hT : 0 < T := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hTmin) (by positivity)
  have hlo : 0 < ρ*T/14336 := by positivity
  obtain ⟨c, hrow⟩ := row_estimates N B hρ hρ' hx hx' hu hu'
  have hψ (y : ℝ) (h : y ∈ Icc a b) : HasDerivAt ψ (D y) y :=
    (hrow y (hy y h).1 (hy y h).2).1.const_mul (2 * π)
  have hD (y : ℝ) (h : y ∈ Icc a b) : HasDerivAt D (H y) y :=
    (hrow y (hy y h).1 (hy y h).2).2.1.const_mul (2 * π)
  have hH : ContinuousOn H (Icc a b) :=
    continuousOn_const.mul (curvature_continuous N hx hx' hu hu' hy)
  have hl (y : ℝ) (h : y ∈ Icc a b) (hfar : ρ ≤ |y-c|) : ρ*T/14336 ≤ |D y| := by
    have hr := (hrow y (hy y h).1 (hy y h).2).2.2.2 hfar
    unfold T L D
    rw [abs_mul (2 * π), abs_of_pos (by positivity : 0 < 2 * π)]
    linarith only [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 2 * π)]
  have hh (y : ℝ) (h : y ∈ Icc a b) : |H y| ≤ 786432*T := by
    have hr := (hrow y (hy y h).1 (hy y h).2).2.2.1
    unfold T L H
    rw [abs_mul (2 * π), abs_of_pos (by positivity : 0 < 2 * π)]
    linarith only [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 2 * π)]
  have hab' : b-a ≤ 2 := by
    linarith [(hy a (left_mem_Icc.mpr hab)).1.1, (hy b (right_mem_Icc.mpr hab)).1.2]
  have hcont : ContinuousOn (fun y => g y * oscillation ψ y) (Icc a b) :=
    fun y h => ((hg y h).continuousAt.mul (oscillation_deriv (hψ y h)).continuousAt).continuousWithinAt
  have hnorm (y : ℝ) (h : y ∈ Icc a b) : ‖g y * oscillation ψ y‖ ≤ C := by
    rw [norm_mul, norm_oscillation, mul_one]
    exact (hbound y h).1
  have hK : 0 ≤ outerConstant * C * ρ := by unfold outerConstant; positivity
  rw [show (2 * outerConstant + 2) * C * ρ = 2 * (outerConstant * C * ρ) + 2 * C * ρ by ring]
  refine split_exceptional (c := c) hab hρ hK hC hcont hnorm ?_
  intro s t hs hst ht hfar
  have hsub := Icc_subset_Icc hs ht
  exact (weighted_ibp hst hlo hC (fun y h => hψ y (hsub h)) (fun y h => hD y (hsub h))
    (hH.mono hsub) (fun y h => hl y (hsub h) (hfar y h)) (fun y h => hh y (hsub h))
    (fun y h => hg y (hsub h)) (hgc.mono hsub) (fun y h => hbound y (hsub h))).trans
      (outer_bound hC hρ hρ' hT hTmin (by linarith))

end HyperbolicCorners.Fourier
