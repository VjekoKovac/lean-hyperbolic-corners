module

public import HyperbolicCorners.Auto.Cutoff

/-!
# Frequency estimates before normalization

The two signs are encoded by ε = 1 or ε = -1. Restricting the two inputs
to a smaller rectangle is allowed through the almost-everywhere support
conditions. The constants are uniform in the shell and the shifts.
-/

@[expose] public section

namespace HyperbolicCorners.Fourier
open Real Set MeasureTheory

/-- Pointwise multiplier estimate used for shifts smaller than N^(1/4). -/
def SmallShiftBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {N ε ξ ν : ℝ}, 1 ≤ N → (ε = 1 ∨ ε = -1) →
    ε * ξ ∈ Icc (N/8) (2*N) → ε * ν ∈ Icc (N/8) (2*N) →
    ‖multiplier ξ ν‖ ≤ C / √N

/-- The shifted bilinear form inequality on either same-sign region. -/
def ShiftBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {N a b ε : ℝ}, 1 ≤ N → 1 ≤ |a| + |b| → (ε = 1 ∨ ε = -1) →
    ∀ {f g : ℝ → ℂ}, Measurable f → Measurable g →
    Integrable (fun x => ‖f x‖^2) → Integrable (fun y => ‖g y‖^2) →
    (∀ᵐ x : ℝ, f x ≠ 0 → ε*x ∈ Icc (N/8) (2*N) ∧ ε*(x-a) ∈ Icc (N/8) (2*N)) →
    (∀ᵐ y : ℝ, g y ≠ 0 → ε*y ∈ Icc (N/8) (2*N) ∧ ε*(y-b) ∈ Icc (N/8) (2*N)) →
    ‖∫ p : ℝ × ℝ, ((N:ℂ) * multiplier p.1 p.2 * star (multiplier (p.1-a) (p.2-b))) *
        f p.1 * g p.2‖ ≤
      C * N * (|a|+|b|)^(-1/8:ℝ) * √(∫ x, ‖f x‖^2) * √(∫ y, ‖g y‖^2)

/-- The normalized phase expansion from the preceding subsection of the paper. -/
def StationaryBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 ≤ N → ∃ α dα : ℝ → ℝ → ℂ,
    Measurable (Function.uncurry α) ∧ (∀ r ∈ window, ContinuousOn (dα r) window) ∧
    (∀ r ∈ window, ∀ s ∈ window, HasDerivAt (α r) (dα r s) s ∧ ‖α r s‖ ≤ C ∧
      ‖dα r s‖ ≤ C ∧ multiplier (N*r) (N*s) = (√N : ℂ)⁻¹ * α r s *
        oscillation (fun t => 2*π*(2*N*√(r*t))) s)

end HyperbolicCorners.Fourier
