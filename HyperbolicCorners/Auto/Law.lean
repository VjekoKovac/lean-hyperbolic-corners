module

public import HyperbolicCorners.Auto.Shears
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# The invariant-law input of the graph construction

The probability space need not be a quotient space. We use a measurable
choice of affine lattice representatives, allowing changes of basis and
of the translation by a lattice vector after applying a shear.
-/

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace HyperbolicCorners.Shear

variable {Ω : Type} [MeasurableSpace Ω]

/-- Joint measurability in the six coordinates. -/
def MeasurableFrame (rep : Ω → Frame) : Prop :=
  Measurable (fun ω => (rep ω).a) ∧ Measurable (fun ω => (rep ω).b) ∧
  Measurable (fun ω => (rep ω).c) ∧ Measurable (fun ω => (rep ω).d) ∧
  Measurable (fun ω => (rep ω).u) ∧ Measurable (fun ω => (rep ω).v)

/-- Points retained before cell matching. -/
def Useful (Q η : ℝ) (G : Frame) : Prop :=
  1 ≤ G.det ∧ G.bounded Q ∧ Good Q η G.lattice

/-- An invariant probability law giving a positive mass of good samples.
For the matching argument the law may depend on the scale. -/
def HasLaw (Q α δ : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (rep : Ω → Frame) (left right : ℝ → Ω → Ω),
    MeasurableFrame rep ∧
    (∀ i, MeasurePreserving (left i) μ μ) ∧
    (∀ i, MeasurePreserving (right i) μ μ) ∧
    (∀ i ω, (rep (left i ω)).lattice = A i '' (rep ω).lattice) ∧
    (∀ i ω, (rep (right i ω)).lattice = B (Q ^ 16) i '' (rep ω).lattice) ∧
    δ ≤ μ.real {ω | Useful Q (α / Real.log Q) (rep ω)}

theorem MeasurableFrame.point {rep : Ω → Frame} (hr : MeasurableFrame rep) (m n : ℤ) :
    Measurable (fun ω => (rep ω).point m n) := by
  obtain ⟨ha, hb, hc, hd, hu, hv⟩ := hr
  exact (((ha.mul_const _).add (hb.mul_const _)).add hu).prodMk
    (((hc.mul_const _).add (hd.mul_const _)).add hv)

/-- A lattice hits a measurable set if and only if one of countably many
measurable points lands in that set. -/
theorem MeasurableFrame.hit {rep : Ω → Frame} (hr : MeasurableFrame rep)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    MeasurableSet {ω | ((rep ω).lattice ∩ S).Nonempty} := by
  have heq : {ω | ((rep ω).lattice ∩ S).Nonempty} =
      ⋃ m : ℤ, ⋃ n : ℤ, (fun ω => (rep ω).point m n) ⁻¹' S := by
    ext ω
    simp only [mem_ofPred, mem_iUnion, mem_preimage]
    constructor
    · rintro ⟨p, ⟨m, n, rfl⟩, hp⟩
      exact ⟨m, n, hp⟩
    · rintro ⟨m, n, hp⟩
      exact ⟨_, ⟨m, n, rfl⟩, hp⟩
  rw [heq]
  exact MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun n => hr.point m n hS

theorem measurableSet_W (Q η : ℝ) : MeasurableSet (W Q η) :=
  (measurableSet_lt measurable_const measurable_snd).inter
    ((measurableSet_lt measurable_snd measurable_const).inter
      (measurableSet_lt (continuous_abs.measurable.comp (measurable_fst.mul measurable_snd)) measurable_const))

theorem measurableSet_E (Q η : ℝ) : MeasurableSet (E Q η) :=
  (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_const).inter
      (measurableSet_lt (continuous_abs.measurable.comp (measurable_fst.mul measurable_snd)) measurable_const))

theorem measurableSet_good {rep : Ω → Frame} (hr : MeasurableFrame rep) (Q η : ℝ) :
    MeasurableSet {ω | Good Q η (rep ω).lattice} := by
  have heq : {ω | Good Q η (rep ω).lattice} =
      {ω | ((rep ω).lattice ∩ W Q η).Nonempty} ∩
        {ω | ((rep ω).lattice ∩ E Q η).Nonempty}ᶜ := by
    ext ω
    simp only [mem_ofPred, mem_inter_iff, mem_compl_iff, Good, not_nonempty_iff_eq_empty,
      disjoint_iff_inter_eq_empty]
  rw [heq]
  exact (hr.hit (measurableSet_W Q η)).inter (hr.hit (measurableSet_E Q η)).compl

theorem measurableSet_useful {rep : Ω → Frame} (hr : MeasurableFrame rep) (Q η : ℝ) :
    MeasurableSet {ω | Useful Q η (rep ω)} := by
  have hg := measurableSet_good hr Q η
  obtain ⟨ha, hb, hc, hd, hu, hv⟩ := hr
  have hdet := measurableSet_le (measurable_const (a := (1 : ℝ))) ((ha.mul hd).sub (hb.mul hc))
  have bnd {f : Ω → ℝ} (hf : Measurable f) : MeasurableSet {ω | |f ω| ≤ Q} :=
    measurableSet_le (continuous_abs.measurable.comp hf) measurable_const
  have hbnd : MeasurableSet {ω | (rep ω).bounded Q} :=
    (bnd ha).inter ((bnd hb).inter ((bnd hc).inter ((bnd hd).inter ((bnd hu).inter (bnd hv)))))
  exact hdet.inter (hbnd.inter hg)

end HyperbolicCorners.Shear
