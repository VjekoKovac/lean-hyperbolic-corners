module

public import HyperbolicCorners.Auto.Cutoff

/-! # The amplitude obtained after differentiating the stationary multiplier -/

@[expose] public section
noncomputable section

namespace HyperbolicCorners.Fourier
open Real Set

def center (r s : ℝ) : ℝ := √s / √r

def weight (r s u : ℝ) : ℝ :=
  ζ u * u / (r * center r s * (u + center r s))

def weight₁ (r s u : ℝ) : ℝ :=
  (ζ₁ u * u + ζ u) / (r * center r s * (u + center r s)) -
    ζ u * u / (r * center r s * (u + center r s)^2)

def weight₂ (r s u : ℝ) : ℝ :=
  (ζ₂ u * u + 2 * ζ₁ u) / (r * center r s * (u + center r s)) -
    2 * (ζ₁ u * u + ζ u) / (r * center r s * (u + center r s)^2) +
    2 * ζ u * u / (r * center r s * (u + center r s)^3)

variable {r s u : ℝ}

private theorem win_pos (hr : r ∈ window) : 0 < r := lt_of_lt_of_le (by norm_num) hr.1

theorem center_pos (hr : r ∈ window) (hs : s ∈ window) : 0 < center r s :=
  div_pos (sqrt_pos.mpr (win_pos hs)) (sqrt_pos.mpr (win_pos hr))

theorem weight_deriv (hr : r ∈ window) (hs : s ∈ window) (hu : u ∈ Icc 1 2) :
    HasDerivAt (weight r s) (weight₁ r s u) u := by
  have hr0 := win_pos hr
  have hp := center_pos hr hs
  have hu0 : 0 < u := by linarith [hu.1]
  have hnum := (ζ_deriv u).mul (hasDerivAt_id' u)
  have hden := ((hasDerivAt_id' u).add_const (center r s)).const_mul (r * center r s)
  convert hnum.div hden (by positivity) using 1
  · rfl
  unfold weight₁
  simp only [Pi.mul_apply]
  field_simp

theorem weight₁_deriv (hr : r ∈ window) (hs : s ∈ window) (hu : u ∈ Icc 1 2) :
    HasDerivAt (weight₁ r s) (weight₂ r s u) u := by
  have hr0 := win_pos hr
  have hp := center_pos hr hs
  have hu0 : 0 < u := by linarith [hu.1]
  have hnum := (ζ_deriv u).mul (hasDerivAt_id' u)
  have hnum' := ((ζ₁_deriv u).mul (hasDerivAt_id' u)).add (ζ_deriv u)
  have hden := ((hasDerivAt_id' u).add_const (center r s)).const_mul (r * center r s)
  have hden' := (((hasDerivAt_id' u).add_const (center r s)).pow 2).const_mul (r * center r s)
  convert (hnum'.div hden (by positivity)).sub
    (hnum.div hden' (by simp only [Pi.pow_apply]; positivity)) using 1
  · rfl
  unfold weight₂
  simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
  push_cast
  field_simp
  ring

theorem weight₂_cont (hr : r ∈ window) (hs : s ∈ window) :
    ContinuousOn (weight₂ r s) (Icc 1 2) := by
  have hr0 := win_pos hr
  have hp := center_pos hr hs
  unfold weight₂ ζ₂ ζ₁
  fun_prop (disch := intro x hx; have : 0 < x := zero_lt_one.trans_le hx.1; positivity)

theorem weight_bounds : ∃ C : ℝ, 0 < C ∧ ∀ r ∈ window, ∀ s ∈ window, ∀ u ∈ Icc (1:ℝ) 2,
    |weight₁ r s u| ≤ C ∧ |weight₂ r s u| ≤ C := by
  let S := window ×ˢ window ×ˢ Icc (1:ℝ) 2
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have h (x : ℝ × ℝ × ℝ) (hx : x ∈ S) :
      0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2 :=
    ⟨win_pos hx.1, win_pos hx.2.1, zero_lt_one.trans_le hx.2.2.1⟩
  let F (x : ℝ × ℝ × ℝ) :=
    (weight₁ x.1 x.2.1 x.2.2, weight₂ x.1 x.2.1 x.2.2)
  have hF : ContinuousOn F S := by
    unfold F weight₁ weight₂ center ζ₂ ζ₁ ζ
    fun_prop (disch := intro x hx; obtain ⟨h₁,h₂,h₃⟩ := h x hx; positivity)
  obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn hF
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro r hr s hs u hu
  have hb := (hC (r,s,u) ⟨hr,hs,hu⟩).trans (le_max_left C 1)
  simpa only [F, Prod.norm_def, max_le_iff, Real.norm_eq_abs] using hb

end HyperbolicCorners.Fourier
