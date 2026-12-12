module

public import HyperbolicCorners.Auto.ShiftBlock
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Displaced frequencies in the original coordinates

The product integral scales by N², whereas each one-dimensional L² norm
scales by √N. Simultaneous reflection negates both Fourier phases and is
therefore handled by complex conjugation.
-/

@[expose] public section

noncomputable section

namespace HyperbolicCorners.Fourier
open Real Set MeasureTheory

variable {N a b C ξ ν : ℝ} {α dα : ℝ → ℝ → ℂ} {f g : ℝ → ℂ}

theorem multiplier_reflect (ξ ν : ℝ) :
    multiplier (-ξ) (-ν) = star (multiplier ξ ν) := by
  unfold multiplier
  rw [Complex.star_def, intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2),
    intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2), ← integral_conj]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun u => ?_
  simp only [oscillation, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
  congr 2
  push_cast
  ring

private theorem to_window (hN : 0 < N) (hx : ξ ∈ Icc (N/8) (2*N)) : ξ/N ∈ window :=
  ⟨(le_div_iff₀ hN).mpr (by linarith [hx.1]), (div_le_iff₀ hN).mpr hx.2⟩

private theorem to_block (hN : 0 < N)
    (hs : ∀ᵐ x, f x ≠ 0 → x ∈ Icc (N/8) (2*N) ∧ x-a ∈ Icc (N/8) (2*N)) :
    ∀ᵐ x, f (N*x) ≠ 0 → x ∈ block (a/N) := by
  filter_upwards [(Measure.quasiMeasurePreserving_smul volume hN.ne').ae hs] with x hx
  intro hn
  have hh := hx hn
  rw [mem_block]
  simpa only [smul_eq_mul, sub_div, mul_div_cancel_left₀ _ hN.ne'] using
    And.intro (to_window hN hh.1) (to_window hN hh.2)

private theorem unscale (hN : 0 < N) {D E F : ℝ} {v : ℝ}
    (h : (N^2)⁻¹ * v ≤ D * √(N⁻¹ * E) * √(N⁻¹ * F)) :
    v ≤ D * N * √E * √F := by
  rw [sqrt_mul (inv_nonneg.mpr hN.le), sqrt_mul (inv_nonneg.mpr hN.le)] at h
  have hs : √(N⁻¹)*√(N⁻¹) = N⁻¹ := mul_self_sqrt (inv_nonneg.mpr hN.le)
  calc
    v = N^2 * ((N^2)⁻¹ * v) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = N^2 * (√(N⁻¹)*√(N⁻¹)) * D * √E * √F := by ring
    _ = _ := by rw [hs]; field_simp

theorem ShellData.positive_shift (h : ShellData N C α dα) (hL : 1 ≤ |a|+|b|)
    (hf : Measurable f) (hg : Measurable g)
    (hf2 : Integrable (fun x => ‖f x‖^2)) (hg2 : Integrable (fun y => ‖g y‖^2))
    (hs : ∀ᵐ x, f x ≠ 0 → x ∈ Icc (N/8) (2*N) ∧ x-a ∈ Icc (N/8) (2*N))
    (ht : ∀ᵐ y, g y ≠ 0 → y ∈ Icc (N/8) (2*N) ∧ y-b ∈ Icc (N/8) (2*N)) :
    ‖∫ p : ℝ × ℝ, shiftMult N a b p.1 p.2 * f p.1 * g p.2‖ ≤
      √(gramConstant (2*C^2)) * N * (|a|+|b|)^(-1/8:ℝ) *
      √(∫ x, ‖f x‖^2) * √(∫ y, ‖g y‖^2) := by
  have hN := zero_lt_one.trans_le h.shell
  have hL' : 1 ≤ |N*(a/N)| + |N*(b/N)| := by
    rwa [mul_div_cancel₀ _ hN.ne', mul_div_cancel₀ _ hN.ne']
  have hb := h.normalized hL' (hf.comp (measurable_const.mul measurable_id))
    (hg.comp (measurable_const.mul measurable_id)) (hf2.comp_mul_left' hN.ne')
    (hg2.comp_mul_left' hN.ne') (to_block hN hs) (to_block hN ht)
  let F : ℝ × ℝ → ℂ := fun p => shiftMult N a b p.1 p.2 * f p.1 * g p.2
  let : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hscale := congrArg norm (Measure.integral_comp_smul_of_nonneg volume F N (hR := hN.le))
  rw [Module.finrank_prod, Module.finrank_self, norm_smul, Real.norm_of_nonneg (by positivity),
    show (1:ℕ)+1=2 by rfl] at hscale
  simp only [Function.comp_apply, Pi.mul_apply, id_eq, mul_div_cancel₀ _ hN.ne'] at hb
  rw [Measure.integral_comp_mul_left (fun x => ‖f x‖^2) N,
    Measure.integral_comp_mul_left (fun y => ‖g y‖^2) N,
    abs_of_pos (inv_pos.mpr hN), smul_eq_mul, smul_eq_mul] at hb
  rw [mul_right_comm _ N]
  exact unscale hN (hscale.ge.trans hb)

private def reflected (f : ℝ → ℂ) (x : ℝ) : ℂ := star (f (-x))

private theorem reflected_meas (hf : Measurable f) : Measurable (reflected f) :=
  continuous_star.measurable.comp (hf.comp measurable_neg)

private theorem reflected_integrable (hf2 : Integrable (fun x => ‖f x‖^2)) :
    Integrable (fun x => ‖reflected f x‖^2) := by
  simpa only [reflected, norm_star, neg_one_mul] using
    (hf2.comp_mul_left' (by norm_num : (-1:ℝ) ≠ 0))

private theorem reflected_sq (f : ℝ → ℂ) :
    (∫ x, ‖reflected f x‖^2) = ∫ x, ‖f x‖^2 := by
  simpa [reflected] using Measure.integral_comp_mul_left (fun x => ‖f x‖^2) (-1)

private theorem reflected_support
    (hs : ∀ᵐ x, f x ≠ 0 → -x ∈ Icc (N/8) (2*N) ∧ -(x-a) ∈ Icc (N/8) (2*N)) :
    ∀ᵐ x, reflected f x ≠ 0 → x ∈ Icc (N/8) (2*N) ∧ x-(-a) ∈ Icc (N/8) (2*N) := by
  filter_upwards [(Measure.quasiMeasurePreserving_smul volume (by norm_num : (-1:ℝ) ≠ 0)).ae hs]
    with x hx
  intro hn
  have hn' : f (-x) ≠ 0 := by simpa [reflected] using hn
  simp only [neg_one_smul] at hx
  simpa only [neg_neg, neg_sub, sub_neg_eq_add, add_comm] using hx hn'

private theorem reflected_integral (N a b : ℝ) (f g : ℝ → ℂ) :
    ‖∫ p : ℝ × ℝ, shiftMult N (-a) (-b) p.1 p.2 * reflected f p.1 * reflected g p.2‖ =
      ‖∫ p : ℝ × ℝ, shiftMult N a b p.1 p.2 * f p.1 * g p.2‖ := by
  let : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  let F : ℝ × ℝ → ℂ := fun p => shiftMult N a b p.1 p.2 * f p.1 * g p.2
  have he : (∫ p : ℝ × ℝ, F (-p)) = ∫ p, F p := by
    simpa [Module.finrank_prod] using Measure.integral_comp_smul volume F (-1)
  have heq : (∫ p : ℝ × ℝ, shiftMult N (-a) (-b) p.1 p.2 * reflected f p.1 * reflected g p.2) =
      star (∫ p, F p) := by
    rw [← he, Complex.star_def, ← integral_conj]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun p => ?_
    dsimp only [F, reflected, shiftMult, Prod.fst_neg, Prod.snd_neg]
    rw [show -p.1-a = -(p.1-(-a)) by ring, show -p.2-b = -(p.2-(-b)) by ring,
      multiplier_reflect, multiplier_reflect]
    simp only [← Complex.star_def, star_mul, star_star, show star (N : ℂ) = (N : ℂ)
      from Complex.conj_ofReal N]
    ring
  rw [heq, norm_star]

/-- On either sign block the amplitude bound alone controls the original multiplier. -/
theorem StationaryBound.small (hs : StationaryBound) : SmallShiftBound := by
  obtain ⟨C,hC,h⟩ := hs
  refine ⟨C,hC,?_⟩
  intro N ε ξ ν hN hε hx hy
  obtain ⟨α,dα,hm,hc,he⟩ := h N hN
  have hp := zero_lt_one.trans_le hN
  have hd : ShellData N C α dα := ⟨hN,hC,hm,hc,he⟩
  have hb := hd.pointwise (to_window hp hx) (to_window hp hy)
  rw [mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hp.ne'] at hb
  rcases hε with rfl | rfl
  · simpa only [one_mul] using hb
  · simpa only [neg_one_mul, multiplier_reflect, norm_star] using hb

/-- The full shifted operator bound including the unscaled N factor.
The negative rectangle is reduced to the positive rectangle by reflection
of both inputs and both shifts. -/
theorem StationaryBound.shift (hs : StationaryBound) : ShiftBound := by
  obtain ⟨C,hC,h⟩ := hs
  have hpos : 0 < gramConstant (2*C^2) := by unfold gramConstant outerConstant; positivity
  refine ⟨√(gramConstant (2*C^2)), sqrt_pos.2 hpos, ?_⟩
  intro N a b ε hN hL hε f g hf hg hf2 hg2 hfS hgS
  obtain ⟨α,dα,hm,hc,he⟩ := h N hN
  have hd : ShellData N C α dα := ⟨hN,hC,hm,hc,he⟩
  rcases hε with rfl | rfl
  · simp only [one_mul] at hfS hgS
    exact hd.positive_shift hL hf hg hf2 hg2 hfS hgS
  · simp only [neg_one_mul] at hfS hgS
    have hL' : 1 ≤ |-a| + |-b| := by simpa only [abs_neg] using hL
    have hb := hd.positive_shift hL' (reflected_meas hf) (reflected_meas hg)
      (reflected_integrable hf2) (reflected_integrable hg2) (reflected_support hfS)
      (reflected_support hgS)
    rw [reflected_integral, reflected_sq, reflected_sq, abs_neg, abs_neg] at hb
    exact hb

end HyperbolicCorners.Fourier
