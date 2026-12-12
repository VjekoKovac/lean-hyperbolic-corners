module

public import HyperbolicCorners.Auto.Shears
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.FunProp

/-! # Coordinates on the space of affine frames
Each pair is one column. The third pair is the translation vector.
-/

@[expose] public section
noncomputable section
namespace HyperbolicCorners.Shear
open Set MeasureTheory

abbrev Raw := (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)

def frame (x : Raw) : Frame :=
  ⟨x.1.1,x.2.1.1,x.1.2,x.2.1.2,x.2.2.1,x.2.2.2⟩

def Valid (x : Raw) : Prop := 1 ≤ (frame x).det ∧ (frame x).det ≤ 2

def Related (x y : Raw) : Prop := (frame x).lattice = (frame y).lattice

theorem measurableSet_valid : MeasurableSet {x : Raw | Valid x} := by
  have hm : Measurable (fun x : Raw => (frame x).det) := by
    unfold Frame.det frame
    fun_prop
  exact hm measurableSet_Icc

/-- A volume preserving action on frames lifting a given shear on points. -/
def Lifts (S : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∃ e : Raw ≃ᵐ Raw, MeasurePreserving e volume volume ∧
    (∀ x, Valid (e x) ↔ Valid x) ∧
    (∀ x, (frame (e x)).lattice = S '' (frame x).lattice) ∧ Function.Injective S

end HyperbolicCorners.Shear
