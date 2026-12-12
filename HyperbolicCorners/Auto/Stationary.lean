/-
The monotone derivative estimate adapts Auto.norm_integral_expPhase_le_of_deriv_pos
from roos-j/lean-dfr, DFR/Auto/VanDerCorput.lean,
revision ae7ca1ad73ec28df0d92641b573f792bd4d6c7de.
Copyright (c) 2026 Joris Roos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
The original file identifies Claude as the generator. We use the weighted
integration by parts argument of RowIntegral.lean on subintervals.
-/
module

public import HyperbolicCorners.Auto.StationaryWeight
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Stationary phase for the hyperbolic multiplier

We remove the phase at its critical point. To estimate the derivative in
the second frequency, the ratio of the parameter derivative and the spatial
derivative has a removable singularity there. The resulting integration by
parts leaves a bounded weight independent of the large parameter.
-/

@[expose] public section
noncomputable section
namespace HyperbolicCorners.Fourier
open Set MeasureTheory Real intervalIntegral Filter
open scoped Topology

variable {a b C μ : ℝ} {φ D H : ℝ → ℝ} {g g' : ℝ → ℂ}
private theorem monotone_ibp (hlen : b-a ≤ 1) (hab : a ≤ b) (hμ : 0 < μ) (hC : 0 ≤ C)
    (hφ : ∀ x ∈ Icc a b, HasDerivAt φ (D x) x)
    (hD : ∀ x ∈ Icc a b, HasDerivAt D (H x) x)
    (hH : ContinuousOn H (Icc a b))
    (hlow : ∀ x ∈ Icc a b, μ ≤ |D x|) (hhigh : ∀ x ∈ Icc a b, 0 ≤ H x)
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hgc : ContinuousOn g' (Icc a b))
    (hbound : ∀ x ∈ Icc a b, ‖g x‖ ≤ C ∧ ‖g' x‖ ≤ C) :
    ‖∫ x in a..b, g x * oscillation φ x‖ ≤
      5 * (C * μ⁻¹) := by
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

  have hD₀ (x : ℝ) (hx : x ∈ uIcc a b) : D x ≠ 0 :=
    abs_pos.mp (hμ.trans_le (hlow x hx))
  let q := fun x => H x / D x ^ 2
  have hqc : ContinuousOn q (uIcc a b) :=
    hH.div ((show ContinuousOn D (uIcc a b) from fun x hx =>
      (hD x hx).continuousAt.continuousWithinAt).pow 2)
      (fun x hx => pow_ne_zero 2 (hD₀ x hx))
  have hwd (x : ℝ) (hx : x ∈ uIcc a b) : ‖w' x‖ = q x := by
    have hfn : ‖f' x‖ = |H x| := by simp [f']
    unfold w' q
    rw [norm_div, norm_neg, hfn, norm_pow, hn, sq_abs, abs_of_nonneg (hhigh x hx)]
  have hb (x : ℝ) (hx : x ∈ uIcc a b) : ‖u x * oscillation φ x‖ ≤ C * μ⁻¹ := by
    unfold u
    rw [norm_mul, norm_oscillation, mul_one, norm_mul]
    exact mul_le_mul (hbound x hx).1 (hwinv x hx) (norm_nonneg _) hC
  have hr (x : ℝ) (hx : x ∈ uIcc a b) :
      ‖u' x * oscillation φ x‖ ≤ C * μ⁻¹ + C * q x := by
    rw [norm_mul, norm_oscillation, mul_one]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul (hbound x hx).2 (hwinv x hx) (norm_nonneg _) hC)
      (mul_le_mul (hbound x hx).1 (hwd x hx).le (norm_nonneg _) hC)
  have he (x : ℝ) (hx : x ∈ uIcc a b) : HasDerivAt (fun y => -(D y)⁻¹) (q x) x := by
    convert ((hD x hx).inv (hD₀ x hx)).neg using 1
    unfold q
    ring
  have hq : (∫ x in a..b, q x) ≤ 2 * μ⁻¹ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt he hqc.intervalIntegrable]
    have hinv (x : ℝ) (hx : x ∈ uIcc a b) : |(D x)⁻¹| ≤ μ⁻¹ := by
      rw [abs_inv]
      exact inv_anti₀ hμ (hlow x hx)
    linarith [(abs_le.mp (hinv a left_mem_uIcc)).2, (abs_le.mp (hinv b right_mem_uIcc)).1]
  have hrem := intervalIntegral.norm_integral_le_of_norm_le
    (μ := volume) (a := a) (b := b) (f := fun x => u' x * oscillation φ x)
    (g := fun x => C * μ⁻¹ + C * q x) hab
    (Eventually.of_forall fun x hx => hr x (by rw [uIcc_of_le hab]; exact Ioc_subset_Icc_self hx))
    (continuousOn_const.add (continuousOn_const.mul hqc)).intervalIntegrable
  rw [intervalIntegral.integral_add (f := fun _ => C * μ⁻¹) (g := fun y => C * q y) intervalIntegrable_const
      (continuousOn_const.mul hqc).intervalIntegrable,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hrem
  rw [hparts]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) hrem).trans ?_)
  linarith only [hb a left_mem_uIcc, hb b right_mem_uIcc, mul_le_mul_of_nonneg_left hq hC,
    mul_le_mul_of_nonneg_right hlen (by positivity : 0 ≤ C * μ⁻¹)]

private def theta (N r s u : ℝ) : ℝ :=
  2 * π * N * (r*u + s/u - 2*√r*√s)

private def thetaU (N r s u : ℝ) : ℝ := 2 * π * N * (r-s/u^2)
private def thetaUU (N s u : ℝ) : ℝ := 2 * π * N * (2*s/u^3)
private def thetaS (N r s u : ℝ) : ℝ := 2 * π * N * (1/u-√r/√s)
private def expo (N r s : ℝ) := oscillation (theta N r s)

variable {N r s u : ℝ}

private theorem u_pos (hu : u ∈ Icc (1:ℝ) 2) : 0 < u := zero_lt_one.trans_le hu.1
private theorem w_pos (hr : r ∈ window) : 0 < r := lt_of_lt_of_le (by norm_num) hr.1

private theorem theta_du (N r s : ℝ) (hu : u ∈ Icc (1:ℝ) 2) :
    HasDerivAt (theta N r s) (thetaU N r s u) u := by
  have hd := (hasDerivAt_const u s).div (hasDerivAt_id' u) (u_pos hu).ne'
  convert ((((hasDerivAt_id' u).const_mul r).add hd).sub_const (2*√r*√s)).const_mul
    (2 * π * N) using 1
  all_goals first | rfl | (unfold thetaU; ring)

private theorem theta_duu (N r s : ℝ) (hu : u ∈ Icc (1:ℝ) 2) :
    HasDerivAt (thetaU N r s) (thetaUU N s u) u := by
  have hu0 := u_pos hu
  have hd := (hasDerivAt_const u s).div ((hasDerivAt_id' u).pow 2) (pow_ne_zero 2 hu0.ne')
  convert (hd.const_sub r).const_mul (2 * π * N) using 1
  all_goals first | rfl | (unfold thetaUU; norm_num; field_simp)

private theorem theta_ds (N r u : ℝ) (hs : 0 < s) :
    HasDerivAt (fun v => theta N r v u) (thetaS N r s u) s := by
  have hd := (Real.hasDerivAt_sqrt hs.ne').const_mul (2 * √r)
  convert ((((hasDerivAt_id' s).div_const u).const_add (r*u)).sub hd).const_mul
    (2 * π * N) using 1
  all_goals first | rfl | (unfold thetaS; ring)

private theorem center_sq (hr : 0 < r) (hs : 0 < s) : r * center r s ^ 2 = s := by
  rw [center, div_pow, sq_sqrt hr.le, sq_sqrt hs.le]
  field_simp

private theorem theta_factor (N : ℝ) (hr : 0 < r) (hs : 0 < s) (hu : 0 < u) :
    thetaU N r s u =
      2 * π * N * r * (u - center r s) * (u + center r s) / u^2 := by
  unfold thetaU
  field_simp
  linear_combination N * center_sq hr hs

private theorem theta_away (hN : 0 < N) (hr : r ∈ window) (hs : s ∈ window)
    (hu : u ∈ Icc (1:ℝ) 2) (hfar : (√N)⁻¹ ≤ |u-center r s|) :
    √N / 32 ≤ |thetaU N r s u| := by
  have hr0 := w_pos hr
  have hs0 := w_pos hs
  have hu0 := u_pos hu
  have hc : 0 ≤ center r s := by unfold center; positivity
  have hu1 : 1 ≤ u + center r s := by linarith [hu.1]
  have hπ : 1 ≤ 2 * π := by linarith [two_le_pi]
  rw [theta_factor N hr0 hs0 hu0, abs_div, abs_of_nonneg (sq_nonneg u), abs_mul,
    abs_of_pos (by positivity : 0 < u + center r s), abs_mul,
    abs_of_pos (by positivity : 0 < 2 * π * N * r)]
  calc
    _ = 1 * N * (1/8) * (√N)⁻¹ * 1 / 2^2 := by
      field_simp
      nlinarith [sq_sqrt hN.le]
    _ ≤ _ := by gcongr; exact hr.1; exact hu.2

private theorem expo_cont (N r s : ℝ) : ContinuousOn (expo N r s) (Icc 1 2) :=
  fun _ hu => (oscillation_deriv (theta_du N r s hu)).continuousAt.continuousWithinAt

/-- A radius N^(-1/2) about the critical point costs that much trivially.
Outside, the derivative is increasing and is bounded below in absolute value. -/
private theorem oscillatory_bound (hN : 0 < N) (hr : r ∈ window) (hs : s ∈ window)
    {w w' : ℝ → ℝ} (hC : 0 ≤ C)
    (hd : ∀ u ∈ Icc (1:ℝ) 2, HasDerivAt w (w' u) u)
    (hcont : ContinuousOn w' (Icc 1 2))
    (hw : ∀ u ∈ Icc (1:ℝ) 2, |w u| ≤ C ∧ |w' u| ≤ C) :
    ‖(√N : ℂ) * ∫ u in (1:ℝ)..2, (w u : ℂ) * expo N r s u‖ ≤ 322 * C := by
  have hs0 := w_pos hs
  have hN0 : 0 < √N := by positivity
  have hwc : ContinuousOn w (Icc 1 2) := fun _ h => (hd _ h).continuousAt.continuousWithinAt
  have hH : ContinuousOn (thetaUU N s) (Icc 1 2) := by
    unfold thetaUU
    exact continuousOn_const.mul (continuousOn_const.div (continuousOn_id.pow 3)
      fun x hx => pow_ne_zero 3 (u_pos hx).ne')
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN0]
  have hk : 0 ≤ 5 * (C * (√N / 32)⁻¹) := by positivity
  let G := fun u => (w u : ℂ) * expo N r s u
  have hb : ‖∫ u in (1:ℝ)..2, G u‖ ≤ 2 * (5 * (C * (√N / 32)⁻¹)) + 2 * C * (√N)⁻¹ := by
    apply split_exceptional (c := center r s) (by norm_num) (by positivity) hk hC
      ((Complex.continuous_ofReal.comp_continuousOn hwc).mul (expo_cont N r s))
    · intro u hu
      change ‖(w u : ℂ) * oscillation _ u‖ ≤ C
      rw [norm_mul, norm_oscillation, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact (hw u hu).1
    intro a b ha hab hb hfar
    have hsub := Icc_subset_Icc ha hb
    apply monotone_ibp (φ := theta N r s) (D := thetaU N r s) (H := thetaUU N s)
      (g := fun u => (w u : ℂ)) (g' := fun u => (w' u : ℂ)) (by linarith)
      hab (by positivity) hC (fun u hu => theta_du _ _ _ (hsub hu))
      (fun u hu => theta_duu _ _ _ (hsub hu)) (hH.mono hsub)
      (fun u hu => theta_away hN hr hs (hsub hu) (hfar u hu))
    · intro u hu
      have := u_pos (hsub hu)
      unfold thetaUU
      positivity
    · exact fun u hu => (hd u (hsub hu)).ofReal_comp
    · exact Complex.continuous_ofReal.comp_continuousOn (hcont.mono hsub)
    · intro u hu
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hw u (hsub hu)
  exact (mul_le_mul_of_nonneg_left hb hN0.le).trans_eq (by field_simp; ring)

private def amp0 (N r s u : ℝ) : ℂ := (ζ u : ℂ) * expo N r s u

private def damp0 (N r s u : ℝ) : ℂ :=
  (ζ u : ℂ) * (((thetaS N r s u : ℝ) : ℂ) * Complex.I * expo N r s u)

private def amp (N r s : ℝ) : ℂ :=
  (√N : ℂ) * ∫ u in (1:ℝ)..2, amp0 N r s u

private def damp (N r s : ℝ) : ℂ :=
  (√N : ℂ) * ∫ u in (1:ℝ)..2, damp0 N r s u

private theorem amp0_meas (N : ℝ) :
    Measurable (fun z : (ℝ × ℝ) × ℝ => amp0 N z.1.1 z.1.2 z.2) := by
  unfold amp0 expo oscillation theta
  fun_prop

private theorem amp_meas (N : ℝ) : Measurable (Function.uncurry (amp N)) := by
  unfold Function.uncurry amp
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2)]
  exact measurable_const.mul
    ((amp0_meas N).stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 1 2))).measurable

private theorem damp0_meas (N r s : ℝ) : Measurable (damp0 N r s) := by
  unfold damp0 expo oscillation theta thetaS
  fun_prop

private theorem damp0_bound (N r : ℝ) :
    ∃ B : ℝ, ∀ s ∈ Icc (1/16:ℝ) 3, ∀ u ∈ Icc (1:ℝ) 2, ‖damp0 N r s u‖ ≤ B := by
  let R := Icc (1/16:ℝ) 3 ×ˢ Icc (1:ℝ) 2
  have hc : ContinuousOn (Function.uncurry (damp0 N r)) R := by
    have hu (x : ℝ × ℝ) (hx : x ∈ R) : x.2 ≠ 0 := (u_pos hx.2).ne'
    have hs (x : ℝ × ℝ) (hx : x ∈ R) : √x.1 ≠ 0 := (Real.sqrt_pos.mpr
      (show 0 < x.1 by linarith [hx.1.1])).ne'
    unfold Function.uncurry damp0 expo oscillation theta thetaS
    fun_prop (disch := assumption)
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  exact ⟨B,fun s hs u hu => hB (s,u) ⟨hs,hu⟩⟩

private theorem damp_cont (N r : ℝ) : ContinuousOn (damp N r) window := by
  obtain ⟨B,hB⟩ := damp0_bound N r
  unfold damp
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2)]
  refine continuousOn_const.mul (MeasureTheory.continuousOn_of_dominated
    (F := damp0 N r) (bound := fun _ => B) (fun s _ =>
      (damp0_meas N r s).aestronglyMeasurable) ?_ (integrable_const _) ?_)
  · intro s hs
    have h : s ∈ Icc (1/16:ℝ) 3 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact (ae_restrict_mem measurableSet_Ioc).mono (fun u hu => hB s h u (Ioc_subset_Icc_self hu))
  · refine Eventually.of_forall fun u => ?_
    have h (s : ℝ) (hs : s ∈ window) : √s ≠ 0 := (Real.sqrt_pos.mpr (w_pos hs)).ne'
    unfold damp0 expo oscillation theta thetaS
    simp only [div_eq_mul_inv]
    fun_prop (disch := assumption)

private theorem amp_deriv (N r : ℝ) (hs : s ∈ window) :
    HasDerivAt (amp N r) (damp N r s) s := by
  have hns : Icc (1/16:ℝ) 3 ∈ 𝓝 s := Icc_mem_nhds (by linarith [hs.1]) (by linarith [hs.2])
  obtain ⟨B,hB⟩ := damp0_bound N r
  apply HasDerivAt.const_mul
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := amp0 N r) (F' := damp0 N r) (bound := fun _ => B) hns
    ?_ ?_ (damp0_meas _ _ _).aestronglyMeasurable ?_ intervalIntegrable_const ?_).2
  · exact Eventually.of_forall fun s =>
      ((amp0_meas N).comp (measurable_const (a := (r,s)) |>.prodMk measurable_id)).aestronglyMeasurable
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num)]
    exact (Complex.continuous_ofReal.comp_continuousOn continuous_ζ.continuousOn).mul
      (expo_cont _ _ _)
  · refine Eventually.of_forall fun u hu v hv => hB v hv u ?_
    rw [uIoc_of_le (by norm_num)] at hu
    exact Ioc_subset_Icc_self hu
  · refine Eventually.of_forall fun u _ v hv => ?_
    exact (oscillation_deriv (theta_ds N r u (show 0 < v by linarith [hv.1]))).const_mul (ζ u : ℂ)

private theorem derivative_identity (N : ℝ) (hr : r ∈ window) (hs : s ∈ window)
    (hu : u ∈ Icc (1:ℝ) 2) :
    ζ u * thetaS N r s u = -(weight r s u * thetaU N r s u) := by
  have hr0 := w_pos hr
  have hs0 := w_pos hs
  have hu0 := u_pos hu
  have hc := center_pos hr hs
  have he : √r / √s = 1 / center r s := by rw [center, one_div, inv_div]
  rw [theta_factor N hr0 hs0 hu0, thetaS, he, weight]
  field_simp
  ring

/-- Differentiate the parameter oscillation, then transfer one spatial
derivative to the weight. Its endpoints vanish and the new weight contains
no factor `N`. -/
private theorem derivative_weight (N : ℝ) (hr : r ∈ window) (hs : s ∈ window) :
    damp N r s = (√N : ℂ) * ∫ u in (1:ℝ)..2, (weight₁ r s u : ℂ) * expo N r s u := by
  let W := fun u => (weight r s u : ℂ)
  let W' := fun u => (weight₁ r s u : ℂ)
  let E' := fun u => (thetaU N r s u : ℂ) * Complex.I * expo N r s u
  have hI : uIcc (1:ℝ) 2 = Icc 1 2 := uIcc_of_le (by norm_num)
  have hw (u : ℝ) (hu : u ∈ uIcc (1:ℝ) 2) : HasDerivAt W (W' u) u :=
    (weight_deriv hr hs (hI ▸ hu)).ofReal_comp
  have hE (u : ℝ) (hu : u ∈ uIcc (1:ℝ) 2) : HasDerivAt (expo N r s) (E' u) u :=
    oscillation_deriv (theta_du N r s (hI ▸ hu))
  have hw' : ContinuousOn W' (uIcc 1 2) := by
    rw [hI]
    exact fun u hu => (weight₁_deriv hr hs hu).ofReal_comp.continuousAt.continuousWithinAt
  have hE' : ContinuousOn E' (uIcc 1 2) := by
    rw [hI]
    have hD : ContinuousOn (thetaU N r s) (Icc 1 2) :=
      fun u hu => (theta_duu N r s hu).continuousAt.continuousWithinAt
    exact ((Complex.continuous_ofReal.comp_continuousOn hD).mul continuousOn_const).mul
      (expo_cont _ _ _)
  have hparts := integral_mul_deriv_eq_deriv_mul hw hE hw'.intervalIntegrable
    hE'.intervalIntegrable
  have hw₁ : W 1 = 0 := by simp [W, weight, ζ]
  have hw₂ : W 2 = 0 := by simp [W, weight, ζ]
  rw [hw₁, hw₂, zero_mul, zero_mul, sub_zero, zero_sub] at hparts
  have hi : (∫ u in (1:ℝ)..2, damp0 N r s u) = ∫ u in (1:ℝ)..2, -(W u * E' u) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    have he := congrArg Complex.ofReal (derivative_identity N hr hs (hI ▸ hu))
    simp only [Complex.ofReal_mul, Complex.ofReal_neg] at he
    unfold damp0 W E'
    rw [← mul_assoc, ← mul_assoc, he]
    ring
  unfold damp
  rw [hi, intervalIntegral.integral_neg, hparts, neg_neg]

private theorem factor (hN : 0 < N) (hr : r ∈ window) (s : ℝ) :
    multiplier (N*r) (N*s) = (√N : ℂ)⁻¹ * amp N r s *
      oscillation (fun t => 2*π*(2*N*√(r*t))) s := by
  unfold multiplier amp
  rw [← mul_assoc (√N : ℂ)⁻¹, inv_mul_cancel₀ (by exact_mod_cast (Real.sqrt_pos.mpr hN).ne'),
    one_mul, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun u hu => ?_
  unfold amp0 expo oscillation
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  unfold theta
  dsimp only
  rw [Real.sqrt_mul (w_pos hr).le]
  push_cast
  ring

/-- The normalized hyperbolic multiplier and its second-frequency derivative
are bounded uniformly on the rectangle `[1/8,2]²` for `N ≥ 1`. -/
theorem stationaryPhase : ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 ≤ N →
    ∃ α dα : ℝ → ℝ → ℂ, Measurable (Function.uncurry α) ∧
      (∀ r ∈ window, ContinuousOn (dα r) window) ∧
      (∀ r ∈ window, ∀ s ∈ window, HasDerivAt (α r) (dα r s) s ∧
        ‖α r s‖ ≤ C ∧ ‖dα r s‖ ≤ C ∧
        multiplier (N*r) (N*s) = (√N : ℂ)⁻¹ * α r s *
          oscillation (fun t => 2*π*(2*N*√(r*t))) s) := by
  obtain ⟨C,hC,hb⟩ := weight_bounds
  refine ⟨322 * max (10^6) C, by positivity, ?_⟩
  intro N hN
  have hn := zero_lt_one.trans_le hN
  refine ⟨amp N, damp N, amp_meas N, fun r _ => damp_cont N r, ?_⟩
  intro r hr s hs
  refine ⟨amp_deriv N r hs, ?_, ?_, factor hn hr s⟩
  · have h := oscillatory_bound (C := 10^6) hn hr hs (by norm_num)
      (fun u _ => ζ_deriv u) continuous_ζ₁.continuousOn
      (fun u hu => ⟨(ζ_bounds hu).1, (ζ_bounds hu).2.1⟩)
    exact h.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
  · rw [derivative_weight N hr hs]
    have h := oscillatory_bound hn hr hs hC.le (fun u hu => weight₁_deriv hr hs hu)
      (weight₂_cont hr hs) (hb r hr s hs)
    exact h.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))

end HyperbolicCorners.Fourier
