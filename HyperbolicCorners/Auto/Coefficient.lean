module

public import HyperbolicCorners.Auto.Cutoff
public import HyperbolicCorners.Auto.IntegralPlancherel

/-! # Partial Fourier coefficients on bounded frequency intervals
The two energy bounds use area m and the side length 16 of the local square.
The frequency variable always precedes the remaining spatial variable.
-/
@[expose] public section
noncomputable section
namespace HyperbolicCorners.Fourier
open MeasureTheory Real Set

def character (t : ℝ) : ℂ := (Real.fourierChar t : ℂ)

@[simp] theorem norm_character (t : ℝ) : ‖character t‖ = 1 :=
  norm_oscillation (fun u => 2 * π * u) t

@[fun_prop] theorem continuous_character : Continuous character := by
  change Continuous (fun t => Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I))
  fun_prop

theorem character_add (s t : ℝ) : character (s + t) = character s * character t := by
  simp [character, Real.fourierChar_apply, mul_add, add_mul, Complex.exp_add]

theorem character_neg (s : ℝ) : character (-s) = star (character s) := by
  simp [character, Real.fourierChar_apply, ← Complex.exp_conj, map_ofNat]

theorem character_sub (s t : ℝ) : character (s - t) = character s * star (character t) := by
  rw [sub_eq_add_neg, character_add, character_neg]

theorem multiplier_integral (ξ ν : ℝ) :
    multiplier ξ ν = ∫ u, character (ξ * u + ν / u) ∂ζLaw := by
  rw [integral_ζLaw]
  simp only [Complex.real_smul]
  rfl

theorem multiplier_le_one (ξ ν : ℝ) : ‖multiplier ξ ν‖ ≤ 1 := by
  rw [multiplier_integral]
  exact (norm_integral_le_integral_norm _).trans (by simp)

theorem multiplier_meas : Measurable (Function.uncurry multiplier) := by
  change Measurable (fun z : ℝ × ℝ => multiplier z.1 z.2)
  simp_rw [multiplier_integral]
  exact (show Measurable (fun z : (ℝ × ℝ) × ℝ =>
    character (z.1.1 * z.2 + z.1.2 / z.2)) by fun_prop).stronglyMeasurable.integral_prod_right'.measurable

structure Coeff (c : ℝ → ℝ → ℂ) (m : ℝ) : Prop where
  meas : Measurable (Function.uncurry c)
  bound : ∀ ξ y, ‖c ξ y‖ ≤ 16
  box : ∃ R : ℝ, 0 ≤ R ∧ ∀ ξ y, c ξ y ≠ 0 → |ξ| ≤ R ∧ |y| ≤ R
  slice : ∀ y, (∫ ξ, ‖c ξ y‖ ^ 2) ≤ 16
  energy : (∫ y, ∫ ξ, ‖c ξ y‖ ^ 2) ≤ m

def corr (c : ℝ → ℝ → ℂ) (a b ξ : ℝ) : ℂ :=
  ∫ y, c ξ y * star (c (ξ-a) y) * character (b*y)

def piece (c d : ℝ → ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ∫ q : ℝ × ℝ, multiplier q.1 q.2 * c q.1 p.2 * d q.2 p.1 *
    character (p.1*q.1 + p.2*q.2)

def shifted (c d : ℝ → ℝ → ℂ) (v : ℝ × ℝ) : ℂ :=
  ∫ q : ℝ × ℝ, (multiplier q.1 q.2 * star (multiplier (q.1-v.1) (q.2-v.2))) *
    corr c v.1 v.2 q.1 * corr d v.2 v.1 q.2

/-- The squared estimate on a same-sign rectangle. -/
def OnSign : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ {N m e : ℝ} {c d : ℝ → ℝ → ℂ},
    1 ≤ N → 0 ≤ m → m ≤ 256 → (e=1 ∨ e= -1) → Coeff c m → Coeff d m →
    (∀ ξ y, c ξ y ≠ 0 → e*ξ ∈ Set.Icc (N/8) (2*N)) →
    (∀ ξ y, d ξ y ≠ 0 → e*ξ ∈ Set.Icc (N/8) (2*N)) →
    (∫ p, ‖piece c d p‖^2) ≤ K * N ^ (-1/32:ℝ) * m

/-- Squaring a rectangular contribution and changing to frequency differences. -/
def Expansion : Prop := ∀ {m : ℝ} {c d : ℝ → ℝ → ℂ}, Coeff c m → Coeff d m →
    Integrable (shifted c d) ∧ (↑(∫ p, ‖piece c d p‖^2) : ℂ) = ∫ v, shifted c d v

end HyperbolicCorners.Fourier
