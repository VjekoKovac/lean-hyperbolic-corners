module

public import HyperbolicCorners.Auto.Walks
public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.UniformOn
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Retaining a large set of points by random shifts

Section 2.1 of Bulj and Kovač. We use a finite uniform grid of half-integer
shifts in place of Haar shifts. Every open strip of width one contains
a shifted value, so the change only increases the absolute cost per step.
-/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

noncomputable section
namespace HyperbolicCorners

/-- Tonelli and the first moment method, applied to the open square.
There is no loss from its boundary, even if the hypothesis on the retention
probability is only known at interior points. -/
theorem exists_retained_shift {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {R w : ℝ} (hR : 0 ≤ R) (hw : 0 ≤ w)
    {E : Set (Ω × (ℝ × ℝ))} (hE : MeasurableSet E)
    (hp : ∀ p ∈ (Ioo 0 R ×ˢ Ioo 0 R), w ≤ μ.real {ω | (ω,p) ∈ E}) :
    ∃ ω : Ω, ∃ A : Set (ℝ × ℝ), MeasurableSet A ∧ A ⊆ Icc 0 R ×ˢ Icc 0 R ∧
      (∀ p ∈ A, (ω,p) ∈ E) ∧ w * R^2 ≤ volume.real A := by
  let S := Ioo 0 R ×ˢ Ioo 0 R
  have hS : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hvol : volume S = ENNReal.ofReal R * ENNReal.ofReal R := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, sub_zero]
  let ν := volume.restrict S
  have : IsFiniteMeasure ν := by
    refine isFiniteMeasure_restrict.mpr ?_
    rw [hvol]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have lower : ENNReal.ofReal w * volume S ≤ (μ.prod ν) E := by
    rw [Measure.prod_apply_symm hE, ← setLIntegral_const]
    apply setLIntegral_mono' hS
    intro p hpS
    exact (ENNReal.ofReal_le_ofReal (hp p hpS)).trans ENNReal.ofReal_toReal_le
  have hfin := measure_ne_top (μ.prod ν) E
  rw [Measure.prod_apply hE] at hfin lower
  obtain ⟨ω, hω⟩ := exists_lintegral_le hfin
  have hm : MeasurableSet (Prod.mk ω ⁻¹' E) := measurable_prodMk_left hE
  refine ⟨ω, (Prod.mk ω ⁻¹' E) ∩ S, hm.inter hS, ?_, fun _ hp' => hp'.1, ?_⟩
  · exact fun _ hp' => ⟨Ioo_subset_Icc_self hp'.2.1, Ioo_subset_Icc_self hp'.2.2⟩
  have bound := ENNReal.toReal_mono (measure_ne_top ν _) (lower.trans hω)
  rw [hvol, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hw,
    ENNReal.toReal_ofReal hR, ← pow_two] at bound
  rw [measureReal_def, ← Measure.restrict_apply hm]
  exact bound

/-- A grid of integer indices for half-integer shifts. -/
private abbrev ShiftIndex (Q : ℝ) := Fin (⌈8 * Q ^ 16⌉₊ + 1)

/-- Round *up strictly* on a grid of mesh one half. In particular a point
exactly on the left endpoint of an open strip causes no exceptional case. -/
private theorem shift_index_exists {Q : ℝ} (hQ : 2 ≤ Q) (x b : ℝ) :
    ∃ r : ShiftIndex Q, ∃ m : ℤ,
      b + 4 * Q ^ 16 * (m : ℝ) < x + r.val / 2 ∧
      x + r.val / 2 < b + 4 * Q ^ 16 * (m : ℝ) + 1 := by
  have : 0 < Q := by linarith
  have hD : 0 < 4 * Q ^ 16 := by positivity
  let m := ⌈(x - b) / (4 * Q ^ 16)⌉
  let y := b + 4 * Q ^ 16 * (m : ℝ) - x
  have hlo : 0 ≤ y := by
    have := (div_le_iff₀ hD).mp (Int.le_ceil ((x - b) / (4 * Q ^ 16)))
    dsimp [y, m]
    linarith
  have hhi : y < 4 * Q ^ 16 := by
    have hc : (m : ℝ) - 1 < (x - b) / (4 * Q ^ 16) := by
      exact sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one _)
    have := (lt_div_iff₀ hD).mp hc
    dsimp [y]
    linarith
  have hf := Nat.floor_le (show 0 ≤ 2 * y by linarith)
  have hlt : ⌊2 * y⌋₊ < ⌈8 * Q ^ 16⌉₊ := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    linarith [Nat.le_ceil (8 * Q ^ 16)]
  refine ⟨⟨⌊2 * y⌋₊ + 1, Nat.succ_lt_succ hlt⟩, m, ?_⟩
  have hfrac := Nat.lt_floor_add_one (2 * y)
  simp only [Nat.cast_add, Nat.cast_one]
  dsimp [y] at hf hfrac
  constructor <;> linarith

private abbrev ShiftGrid (Q : ℝ) (J : ℕ) :=
  ↥(Finset.Icc (-(J : ℤ)) (J : ℤ)) → ShiftIndex Q

private def shift {Q : ℝ} {J : ℕ} (r : ShiftGrid Q J) (j : ℤ) : ℝ :=
  if h : j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ) then (r ⟨j,h⟩).val / 2 else 0

private theorem grid_cost {Q : ℝ} (hQ : 2 ≤ Q) (J : ℕ) :
    (Fintype.card (ShiftGrid Q J) : ℝ) ≤ (10 * Q ^ 16) ^ (2*J+1) := by
  have hc : (Finset.Icc (-(J : ℤ)) (J : ℤ)).card = 2*J+1 := by
    rw [Int.card_Icc]
    omega
  have hD : 1 ≤ Q ^ 16 := one_le_pow₀ (by linarith)
  unfold ShiftGrid ShiftIndex
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hc, Nat.cast_pow]
  apply pow_le_pow_left₀ (Nat.cast_nonneg _)
  rw [Nat.cast_add, Nat.cast_one]
  linarith [Nat.ceil_lt_add_one (show 0 ≤ 8 * Q ^ 16 by linarith)]

/-- At each point and for each word choose one successful vector of shifts. -/
private theorem realize_word {Q : ℝ} (hQ : 2 ≤ Q) (J : ℕ) (p : ℝ × ℝ) (i : ℤ → ℤ) :
    ∃ r : ShiftGrid Q J, ∀ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
      WalkStrip Q (i j) (walkForm Q (shift r) j p) := by
  have h : ∀ j : ℤ, ∃ r : ShiftIndex Q, WalkStrip Q (i j)
      (Q ^ (8 + 2 * j : ℤ) * p.1 + Q ^ (8 + 2 * (-j) : ℤ) * p.2 + r.val / 2) :=
    fun j => shift_index_exists hQ _ (4 * (i j : ℝ))
  refine ⟨fun j => (h j.val).choose, ?_⟩
  intro j hj
  simpa only [walkForm, shift, dite_eq_left hj] using (h j).choose_spec

/-- Distinct accepted words force distinct shifts at any fixed point, since
each shifted value can receive at most one label. -/
private theorem pointwise_retention {V : Type} {Q : ℝ} {J : ℕ}
    (hQ : 2 ≤ Q) (G : WalkGraph V Q) (start finish : ℤ → V)
    (W : Finset (ℤ → ℤ)) (hW : ∀ i ∈ W, WalkWord G J start finish i)
    (hdiff : ∀ i ∈ W, ∀ i' ∈ W,
      (∀ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), i j = i' j) → i = i') (p : ℝ × ℝ) :
    (W.card : ℝ) / (10 * Q ^ 16) ^ (2*J+1) ≤
      (uniformOn (univ : Set (ShiftGrid Q J))).real
        {r | Retained G J start finish (shift r) p} := by
  classical
  let f : ↥W → ShiftGrid Q J := fun i => (realize_word hQ J p i.val).choose
  have hf (i : ↥W) : ∀ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
      WalkStrip Q (i.val j) (walkForm Q (shift (f i)) j p) :=
    (realize_word hQ J p i.val).choose_spec
  have hinj : Function.Injective f := by
    intro i i' he
    refine Subtype.ext (hdiff _ i.property _ i'.property ?_)
    intro j hj
    obtain ⟨u, hu⟩ := hW _ i.property
    obtain ⟨u', hu'⟩ := hW _ i'.property
    apply walk_strip_unique hQ (G.bounds (hu j hj).1) (G.bounds (hu' j hj).1) (hf i j hj)
    rw [he]
    exact hf i' j hj
  let T := Finset.univ.image f
  have hsub : (↑T : Set (ShiftGrid Q J)) ⊆ {r | Retained G J start finish (shift r) p} := by
    intro r hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨i.val, hW _ i.property, hf i⟩
  have ht : T.card = W.card := by
    rw [show T = Finset.univ.image f from rfl, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Fintype.card_coe]
  refine le_trans ?_ (measureReal_mono hsub)
  rw [measureReal_def, uniformOn_univ, Measure.count_apply_finset, ht, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr Fintype.card_pos)
    (grid_cost hQ J)

/-- The retention estimate in §2.1, with a discrete shift cost of 10 D
per index. This holds for every finite family of distinct accepted words. -/
theorem exists_retained_walks {V : Type} {Q R : ℝ} {J : ℕ} (hQ : 2 ≤ Q)
    (hR : 0 ≤ R) (G : WalkGraph V Q) (start finish : ℤ → V) (W : Finset (ℤ → ℤ))
    (hW : ∀ i ∈ W, WalkWord G J start finish i)
    (hdiff : ∀ i ∈ W, ∀ i' ∈ W,
      (∀ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), i j = i' j) → i = i') :
    ∃ θ : ℤ → ℝ, ∃ A : Set (ℝ × ℝ), MeasurableSet A ∧ A ⊆ Icc 0 R ×ˢ Icc 0 R ∧
      (∀ p ∈ A, Retained G J start finish θ p) ∧
        (W.card : ℝ) / (10 * Q ^ 16) ^ (2*J+1) * R ^ 2 ≤ volume.real A := by
  let E : Set (ShiftGrid Q J × (ℝ × ℝ)) :=
    {z | Retained G J start finish (shift z.1) z.2}
  have hE : MeasurableSet E := by
    have e : E = ⋃ r : ShiftGrid Q J, {r} ×ˢ {p | Retained G J start finish (shift r) p} := by
      ext z
      simp [E]
    rw [e]
    exact MeasurableSet.iUnion fun r => (measurableSet_singleton r).prod
      (isOpen_retained G J start finish (shift r)).measurableSet
  have hw : 0 ≤ (W.card : ℝ) / (10 * Q ^ 16) ^ (2*J+1) := by positivity
  obtain ⟨r, hr⟩ := exists_retained_shift (uniformOn (univ : Set (ShiftGrid Q J))) hR hw hE
    (fun p _ => pointwise_retention hQ G start finish W hW hdiff p)
  exact ⟨shift r, hr⟩

end HyperbolicCorners
