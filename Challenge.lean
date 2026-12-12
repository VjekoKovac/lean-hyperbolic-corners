module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

/-! # The maximum density of a planar set without hyperbolic corners
Specification of Theorem 1 of Bulj and Kovač, 12 December 2026.
This standalone Comparator input imports only Mathlib. The proof is in Solution.
-/
@[expose] public section
namespace HyperbolicCorners
open Set MeasureTheory

/-- The area is 1/2 and the lower left point is the right-angle vertex. -/
def CornerFree (A : Set (ℝ × ℝ)) : Prop :=
  ∀ x y t : ℝ, 0 < t → (x,y) ∈ A → (x+t,y) ∈ A → (x,y+1/t) ∈ A → False

/-- Measurability in the Lebesgue completion, with pointwise containment. -/
def Admissible (R : ℝ) (A : Set (ℝ × ℝ)) : Prop :=
  NullMeasurableSet A volume ∧ A ⊆ Icc 0 R ×ˢ Icc 0 R ∧ CornerFree A

/-- The supremum runs over all admissible areas. -/
noncomputable def M (R : ℝ) : ℝ :=
  sSup {a : ℝ | ∃ A : Set (ℝ × ℝ), Admissible R A ∧ a = volume.real A}

/-- Theorem 1. Both constants are absolute and the bounds hold simultaneously. -/
theorem theorem1 :
    ∃ c C R₀ : ℝ, 0 < c ∧ 0 < C ∧ ∀ R : ℝ, R₀ ≤ R →
      R ^ 2 * Real.exp (-C * Real.sqrt (Real.log R)) ≤ M R ∧
      M R ≤ R ^ 2 * Real.exp (-c * Real.sqrt (Real.log R)) := by
  sorry

end HyperbolicCorners
