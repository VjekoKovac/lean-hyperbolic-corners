module

public import HyperbolicCorners.Auto.Cutoff

/-!
# Off-diagonal decay of the multiplier

Two integrations by parts give O(N⁻²) on the nonstationary part of the shell,
sufficient for O(N⁻¹) after paying the square root of the shell area. The
first integration uses the vanishing endpoints of the cutoff. The second
uses the general weighted integration by parts bound of RowIntegral.
-/

@[expose] public section
noncomputable section

namespace HyperbolicCorners.Fourier
open Real Set MeasureTheory intervalIntegral

variable {N ξ ν C : ℝ}

private theorem normMul {a b : ℂ} {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) :
    ‖a * b‖ ≤ A * B := by
  rw [norm_mul]
  exact mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)

private theorem normAdd {a b : ℂ} {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) :
    ‖a + b‖ ≤ A + B := (norm_add_le ..).trans (add_le_add ha hb)

/-- First and second derivatives of one over the complex phase derivative.
Products are left factored for the estimates. -/
private theorem reciprocalBounds {f f' f'' w w' w'' : ℂ}
    (hN : 0 < N) (hf : N / 2 ≤ ‖f‖) (hf' : ‖f'‖ ≤ 100 * N)
    (hf'' : ‖f''‖ ≤ 100 * N) (hw : w = f⁻¹) (hw' : w' = -f' * (w * w))
    (hw'' : w'' = -f'' * (w * w) + -f' * (w' * w + w * w')) :
    ‖w‖ ≤ 10^6 / N ∧ ‖w'‖ ≤ 10^6 / N ∧ ‖w''‖ ≤ 10^6 / N := by
  have h₀ : ‖w‖ ≤ 2 / N := by
    rw [hw, norm_inv, ← inv_div]
    exact inv_anti₀ (by positivity) hf
  have h₁ : ‖w'‖ ≤ 400 / N := by
    rw [hw']
    apply (normMul (show ‖-f'‖ ≤ 100 * N by rwa [norm_neg]) (normMul h₀ h₀)).trans
    field_simp
    norm_num
  have h₂ : ‖w''‖ ≤ 10^6 / N := by
    rw [hw'']
    apply (normAdd
      (normMul (show ‖-f''‖ ≤ 100 * N by rwa [norm_neg]) (normMul h₀ h₀))
      (normMul (show ‖-f'‖ ≤ 100 * N by rwa [norm_neg])
        (normAdd (normMul h₁ h₀) (normMul h₀ h₁)))).trans
    field_simp
    norm_num
  exact ⟨h₀.trans (div_le_div_of_nonneg_right (by norm_num) hN.le),
    h₁.trans (div_le_div_of_nonneg_right (by norm_num) hN.le), h₂⟩

/-- Two integrations by parts, with explicit derivative and amplitude
bounds on the unit interval [1,2]. -/
theorem twice_ibp {φ D H J : ℝ → ℝ} {g g' g'' : ℝ → ℂ}
    (hN : 0 < N) (hC : 0 ≤ C)
    (hφ : ∀ x ∈ Icc (1:ℝ) 2, HasDerivAt φ (D x) x)
    (hD : ∀ x ∈ Icc (1:ℝ) 2, HasDerivAt D (H x) x)
    (hH : ∀ x ∈ Icc (1:ℝ) 2, HasDerivAt H (J x) x)
    (hJ : ContinuousOn J (Icc 1 2))
    (hlow : ∀ x ∈ Icc (1:ℝ) 2, N / 2 ≤ |D x|)
    (hhigh : ∀ x ∈ Icc (1:ℝ) 2, |H x| ≤ 100 * N ∧ |J x| ≤ 100 * N)
    (hg : ∀ x ∈ Icc (1:ℝ) 2, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Icc (1:ℝ) 2, HasDerivAt g' (g'' x) x)
    (hgc : ContinuousOn g'' (Icc 1 2)) (hg₁ : g 1 = 0) (hg₂ : g 2 = 0)
    (hbound : ∀ x ∈ Icc (1:ℝ) 2, ‖g x‖ ≤ C ∧ ‖g' x‖ ≤ C ∧ ‖g'' x‖ ≤ C) :
    ‖∫ x in (1:ℝ)..2, g x * oscillation φ x‖ ≤ 10^10 * C / N^2 := by
  let f (x : ℝ) := (D x : ℂ) * Complex.I
  let f' (x : ℝ) := (H x : ℂ) * Complex.I
  let f'' (x : ℝ) := (J x : ℂ) * Complex.I
  let w (x : ℝ) := (f x)⁻¹
  let w' (x : ℝ) := -f' x * (w x * w x)
  let w'' (x : ℝ) := -f'' x * (w x * w x) + -f' x * (w' x * w x + w x * w' x)
  let v' (x : ℝ) := f x * oscillation φ x
  let u (x : ℝ) := g x * w x
  let u' (x : ℝ) := g' x * w x + g x * w' x
  let u'' (x : ℝ) := (g'' x * w x + g' x * w' x) + (g' x * w' x + g x * w'' x)
  have hlo (x : ℝ) (hx : x ∈ Icc (1:ℝ) 2) : N / 2 ≤ ‖f x‖ := by
    simpa [f] using hlow x hx
  have hne (x : ℝ) (hx : x ∈ Icc (1:ℝ) 2) : f x ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hlo x hx))
  have hf (x : ℝ) (hx : x ∈ Icc (1:ℝ) 2) : HasDerivAt f (f' x) x :=
    (hD x hx).ofReal_comp.mul_const Complex.I
  have hf' (x : ℝ) (hx : x ∈ Icc (1:ℝ) 2) : HasDerivAt f' (f'' x) x :=
    (hH x hx).ofReal_comp.mul_const Complex.I
  have hw (x : ℝ) (hx : x ∈ Icc (1:ℝ) 2) : HasDerivAt w (w' x) x := by
    have hh := (hf x hx).inv (hne x hx)
    rw [div_eq_mul_inv, ← inv_pow, pow_two] at hh
    exact hh
  have hw' (x : ℝ) (hx : x ∈ Icc (1:ℝ) 2) : HasDerivAt w' (w'' x) x :=
    (hf' x hx).neg.mul ((hw x hx).mul (hw x hx))
  have hu (x : ℝ) (hx : x ∈ Icc (1:ℝ) 2) : HasDerivAt u (u' x) x :=
    (hg x hx).mul (hw x hx)
  have hu' (x : ℝ) (hx : x ∈ Icc (1:ℝ) 2) : HasDerivAt u' (u'' x) x :=
    ((hg' x hx).mul (hw x hx)).add ((hg x hx).mul (hw' x hx))
  have hv (x : ℝ) (hx : x ∈ Icc (1:ℝ) 2) : HasDerivAt (oscillation φ) (v' x) x :=
    oscillation_deriv (hφ x hx)
  have hc {F : ℝ → ℂ} {F' : ℝ → ℂ}
      (h : ∀ x ∈ Icc (1:ℝ) 2, HasDerivAt F (F' x) x) : ContinuousOn F (Icc 1 2) :=
    fun x hx => (h x hx).continuousAt.continuousWithinAt
  have hfc'' : ContinuousOn f'' (Icc 1 2) :=
    (Complex.continuous_ofReal.comp_continuousOn hJ).mul continuousOn_const
  have hwc'' : ContinuousOn w'' (Icc 1 2) :=
    (hfc''.neg.mul ((hc hw).mul (hc hw))).add
      ((hc hf').neg.mul (((hc hw').mul (hc hw)).add ((hc hw).mul (hc hw'))))
  have huc'' : ContinuousOn u'' (Icc 1 2) :=
    ((hgc.mul (hc hw)).add ((hc hg').mul (hc hw'))).add
      (((hc hg').mul (hc hw')).add ((hc hg).mul hwc''))
  have hfirst : (∫ x in (1:ℝ)..2, g x * oscillation φ x) =
      -(∫ x in (1:ℝ)..2, u' x * oscillation φ x) := by
    have huc' := hc hu'
    have hvc' : ContinuousOn v' (Icc 1 2) := (hc hf).mul (hc hv)
    rw [← uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hu hv huc' hvc' hne
    have hb := integral_mul_deriv_eq_deriv_mul hu hv huc'.intervalIntegrable
      hvc'.intervalIntegrable
    have he : (∫ x in (1:ℝ)..2, u x * v' x) = ∫ x in (1:ℝ)..2, g x * oscillation φ x := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      change g x * (f x)⁻¹ * (f x * oscillation φ x) = _
      rw [← mul_assoc, mul_assoc (g x), inv_mul_cancel₀ (hne x hx), mul_one]
    rw [he] at hb
    simpa [u, hg₁, hg₂] using hb
  have hbound' (x : ℝ) (hx : x ∈ Icc (1:ℝ) 2) :
      ‖u' x‖ ≤ 4 * (C * (10^6 / N)) ∧ ‖u'' x‖ ≤ 4 * (C * (10^6 / N)) := by
    obtain ⟨hg₀, hg₁', hg₂'⟩ := hbound x hx
    obtain ⟨hb₀,hb₁,hb₂⟩ := reciprocalBounds (w := w x) (w' := w' x) (w'' := w'' x)
      (f' := f' x) (f'' := f'' x) hN (hlo x hx)
      (by simpa [f'] using (hhigh x hx).1) (by simpa [f''] using (hhigh x hx).2) rfl rfl rfl
    have hsum := normAdd (normMul hg₁' hb₀) (normMul hg₀ hb₁)
    have hsum' := normAdd (normAdd (normMul hg₂' hb₀) (normMul hg₁' hb₁))
      (normAdd (normMul hg₁' hb₁) (normMul hg₀ hb₂))
    exact ⟨hsum.trans (by linarith only [show 0 ≤ C * (10^6 / N) by positivity]),
      hsum'.trans (by linarith only)⟩
  have hHc : ContinuousOn H (Icc 1 2) := fun x hx => (hH x hx).continuousAt.continuousWithinAt
  rw [hfirst, norm_neg]
  apply (weighted_ibp (by norm_num) (by positivity) (by positivity)
    hφ hD hHc hlow (fun x hx => (hhigh x hx).1) hu' huc'' hbound').trans
  field_simp
  linarith only [hC]

/-- Uniform nonstationarity on the portion of a shell outside the positive
and negative comparable-frequency rectangles. -/
theorem derivative_gap (hN : 0 < N) (hl : N ≤ max |ξ| |ν|)
    (hoff : ξ * ν ≤ 0 ∨ |ξ| ≤ N / 8 ∨ |ν| ≤ N / 8)
    {t : ℝ} (ht : t ∈ Icc (1:ℝ) 2) :
    N / 2 ≤ |2 * π * (ξ - ν / t^2)| := by
  have ht0 : 0 < t := by linarith [ht.1]
  have h₁ : 1 ≤ t^2 := one_le_pow₀ ht.1
  have h₂ : t^2 ≤ 4 := (pow_le_pow_left₀ ht0.le ht.2 2).trans (by norm_num)
  have hlo : |ν| / 4 ≤ |ν / t^2| := by
    rw [abs_div, abs_of_pos (by positivity : 0 < t^2)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) h₂
  have hhi : |ν / t^2| ≤ |ν| := by
    rw [abs_div, abs_of_pos (by positivity : 0 < t^2)]
    exact div_le_self (abs_nonneg _) h₁
  have hgap : N / 8 ≤ |ξ - ν / t^2| := by
    rcases hoff with h | h | h
    · have hprod : ξ * (ν / t^2) ≤ 0 := by
        rw [← mul_div_assoc]
        exact div_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)
      rcases le_max_iff.mp hl with ha | ha
      · have hb : |ξ| ≤ |ξ - ν / t^2| := sq_le_sq.mp (by
          nlinarith only [hprod, sq_nonneg (ν / t^2)])
        linarith
      · have hb : |ν / t^2| ≤ |ξ - ν / t^2| := sq_le_sq.mp (by
          nlinarith only [hprod, sq_nonneg ξ])
        linarith
    · have hm := abs_sub_abs_le_abs_sub (ν / t^2) ξ
      rw [abs_sub_comm] at hm
      rcases le_max_iff.mp hl with ha | ha <;> linarith
    · have hm := abs_sub_abs_le_abs_sub ξ (ν / t^2)
      rcases le_max_iff.mp hl with ha | ha <;> linarith
  rw [abs_mul, abs_of_pos two_pi_pos]
  exact (show N / 2 ≤ 4 * (N / 8) by linarith).trans
    (mul_le_mul (by linarith [two_le_pi]) hgap (by positivity) two_pi_pos.le)

private theorem high_derivatives (hN : 0 < N) (hν : |ν| ≤ 2 * N)
    {t : ℝ} (ht : t ∈ Icc (1:ℝ) 2) :
    |2 * π * (2 * ν / t^3)| ≤ 100 * N ∧ |2 * π * (-6 * ν / t^4)| ≤ 100 * N := by
  have ht0 : 0 < t := by linarith [ht.1]
  have hp : |2 * π| ≤ 8 := by rw [abs_of_pos two_pi_pos]; linarith [pi_le_four]
  constructor
  · rw [abs_mul, abs_div, abs_mul 2 ν, abs_of_pos (by positivity : 0 < t^3)]
    calc
      _ ≤ 8 * (|(2:ℝ)| * (2 * N) / 1) := by gcongr; exact one_le_pow₀ ht.1
      _ ≤ 100 * N := by norm_num; linarith
  · rw [abs_mul, abs_div, abs_mul (-6) ν, abs_of_pos (by positivity : 0 < t^4)]
    calc
      _ ≤ 8 * (|(-6:ℝ)| * (2 * N) / 1) := by gcongr; exact one_le_pow₀ ht.1
      _ ≤ 100 * N := by norm_num; linarith

/-- Two powers of decay for the actual multiplier of the polynomial
cutoff, valid for either orientation of the nonstationary shell. -/
theorem nonstationary (hN : 0 < N) (hl : N ≤ max |ξ| |ν|) (hu : max |ξ| |ν| ≤ 2 * N)
    (hoff : ξ * ν ≤ 0 ∨ |ξ| ≤ N / 8 ∨ |ν| ≤ N / 8) :
    ‖multiplier ξ ν‖ ≤ 10^16 / N^2 := by
  let φ (x : ℝ) := 2 * π * (ξ * x + ν / x)
  let D (x : ℝ) := 2 * π * (ξ - ν / x^2)
  let H (x : ℝ) := 2 * π * (2 * ν / x^3)
  let J (x : ℝ) := 2 * π * (-6 * ν / x^4)
  have hφ (x : ℝ) (hx : x ∈ Icc (1:ℝ) 2) : HasDerivAt φ (D x) x := by
    have hc := (hasDerivAt_const x ν).div (hasDerivAt_id' x) (by linarith [hx.1])
    convert (((hasDerivAt_id' x).const_mul ξ).add hc).const_mul (2 * π) using 1
    unfold D
    ring
  have hD (x : ℝ) (hx : x ∈ Icc (1:ℝ) 2) : HasDerivAt D (H x) x := by
    have hpos : 0 < x := by linarith [hx.1]
    have hc := (hasDerivAt_const x ν).div ((hasDerivAt_id' x).pow 2) (pow_ne_zero 2 hpos.ne')
    convert (hc.const_sub ξ).const_mul (2 * π) using 1
    unfold H
    simp only [Pi.pow_apply]
    push_cast
    field_simp
    ring
  have hH (x : ℝ) (hx : x ∈ Icc (1:ℝ) 2) : HasDerivAt H (J x) x := by
    have hpos : 0 < x := by linarith [hx.1]
    have hc := (hasDerivAt_const x (2 * ν)).div ((hasDerivAt_id' x).pow 3) (pow_ne_zero 3 hpos.ne')
    convert hc.const_mul (2 * π) using 1
    unfold J
    simp only [Pi.pow_apply]
    push_cast
    field_simp
    ring
  have hJ : ContinuousOn J (Icc 1 2) := by
    unfold J
    exact continuousOn_const.mul (continuousOn_const.div (continuousOn_id.pow 4)
      (fun x hx => pow_ne_zero 4 (show x ≠ 0 by linarith [hx.1])))
  have hζ (x : ℝ) (_ : x ∈ Icc (1:ℝ) 2) :
      HasDerivAt (fun t => (ζ t : ℂ)) (ζ₁ x : ℂ) x := (ζ_deriv x).ofReal_comp
  have hζ' (x : ℝ) (_ : x ∈ Icc (1:ℝ) 2) :
      HasDerivAt (fun t => (ζ₁ t : ℂ)) (ζ₂ x : ℂ) x := (ζ₁_deriv x).ofReal_comp
  have hζc : ContinuousOn (fun t => (ζ₂ t : ℂ)) (Icc (1:ℝ) 2) :=
    (Complex.continuous_ofReal.comp continuous_ζ₂).continuousOn
  have hb (x : ℝ) (hx : x ∈ Icc (1:ℝ) 2) :
      ‖(ζ x : ℂ)‖ ≤ 10^6 ∧ ‖(ζ₁ x : ℂ)‖ ≤ 10^6 ∧ ‖(ζ₂ x : ℂ)‖ ≤ 10^6 := by
    simpa using ζ_bounds hx
  have h := twice_ibp hN (show (0:ℝ) ≤ 10^6 by positivity) hφ hD hH hJ
    (fun _ hx => derivative_gap hN hl hoff hx)
    (fun _ hx => high_derivatives hN (max_le_iff.mp hu).2 hx)
    hζ hζ' hζc (by norm_num [ζ]) (by norm_num [ζ]) hb
  exact h.trans (by norm_num)

end HyperbolicCorners.Fourier
