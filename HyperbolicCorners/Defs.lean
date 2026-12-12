module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

/-! # The extremal problem in Theorem 1

The definitions use the completion of Lebesgue measure on the product. Membership
of all three points is literal, even when the set contains part of a null set.
-/

@[expose] public section
namespace HyperbolicCorners
open Set MeasureTheory

/-- No positively oriented hyperbolic corner with the right angle at the lower left. -/
def CornerFree (A : Set (ℝ × ℝ)) : Prop :=
  ∀ x y t : ℝ, 0 < t → (x,y) ∈ A → (x+t,y) ∈ A → (x,y+1/t) ∈ A → False

/-- The measure, containment and avoidance conditions in the definition of M. -/
def Admissible (R : ℝ) (A : Set (ℝ × ℝ)) : Prop :=
  NullMeasurableSet A volume ∧ A ⊆ Icc 0 R ×ˢ Icc 0 R ∧ CornerFree A

/-- Supremum of the planar Lebesgue measures of admissible sets. -/
noncomputable def M (R : ℝ) : ℝ :=
  sSup {a : ℝ | ∃ A : Set (ℝ × ℝ), Admissible R A ∧ a = volume.real A}

/-- The exact, unconditional target of Theorem 1, expressed as a proposition. -/
def Theorem1 : Prop :=
  ∃ c C R₀ : ℝ, 0 < c ∧ 0 < C ∧ ∀ R : ℝ, R₀ ≤ R →
    R ^ 2 * Real.exp (-C * Real.sqrt (Real.log R)) ≤ M R ∧
    M R ≤ R ^ 2 * Real.exp (-c * Real.sqrt (Real.log R))

end HyperbolicCorners
