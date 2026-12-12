module

public import HyperbolicCorners.Defs
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.Linarith

/-! # Supremum and inner regularity
The pattern of applying the order lemmas for the real supremum and bounding
the planar measure follows V. Kovač, lean-carbery-rectangle, Carbery/Extrema.lean.
-/
@[expose] public section
namespace HyperbolicCorners
open MeasureTheory Set
open scoped ENNReal

theorem square_finite (R : ℝ) : volume (Icc 0 R ×ˢ Icc 0 R) ≠ ∞ :=
  (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne

theorem square_area {R : ℝ} (hR : 0 ≤ R) : volume.real (Icc 0 R ×ˢ Icc 0 R) = R ^ 2 := by
  rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod]
  simp [Real.volume_Icc, hR, pow_two]

theorem area_le_square {R : ℝ} {A : Set (ℝ × ℝ)} (hR : 0 ≤ R)
    (hs : A ⊆ Icc 0 R ×ˢ Icc 0 R) : volume.real A ≤ R ^ 2 :=
  (measureReal_mono hs (square_finite R)).trans_eq (square_area hR)

theorem M_le {R B : ℝ} (h : ∀ A, Admissible R A → volume.real A ≤ B) : M R ≤ B := by
  apply csSup_le
  · exact ⟨_, ∅, ⟨MeasurableSet.empty.nullMeasurableSet, empty_subset _, by simp [CornerFree]⟩, rfl⟩
  rintro a ⟨A, hA, rfl⟩
  exact h A hA

theorem area_le_M {R : ℝ} {A : Set (ℝ × ℝ)} (hA : Admissible R A) : volume.real A ≤ M R := by
  apply le_csSup _ (show ∃ B, Admissible R B ∧ volume.real A = volume.real B from ⟨A, hA, rfl⟩)
  refine ⟨volume.real (Icc 0 R ×ˢ Icc 0 R), ?_⟩
  rintro a ⟨B,hB,rfl⟩
  exact measureReal_mono hB.2.1 (square_finite R)

theorem CornerFree.mono {A B : Set (ℝ × ℝ)} (h : CornerFree A) (hs : B ⊆ A) :
    CornerFree B :=
  fun x y t ht ha hb hc => h x y t ht (hs ha) (hs hb) (hs hc)

/-- Passing to compact subsets does not introduce any new triples. In particular
one may take an actual subset of a completed-measurable set before approximating. -/
theorem M_le_of_compact {R B : ℝ} (hB : 0 ≤ B)
    (h : ∀ A : Set (ℝ × ℝ), IsCompact A → A ⊆ Icc 0 R ×ˢ Icc 0 R →
      CornerFree A → 0 < volume.real A → volume.real A ≤ B) :
    M R ≤ B := by
  apply M_le
  rintro A ⟨hm,hs,hf⟩
  obtain ⟨S,hSA,hS,heq⟩ := hm.exists_measurable_subset_ae_eq
  have hfin : volume S ≠ ∞ := ((measure_mono (hSA.trans hs)).trans_lt (square_finite R).lt_top).ne
  by_contra! hlt
  rw [measureReal_def, ← measure_congr heq] at hlt
  have hb : ENNReal.ofReal B < volume S := (ENNReal.ofReal_lt_iff_lt_toReal hB hfin).mpr hlt
  obtain ⟨K,hKS,hK,hv⟩ := hS.exists_lt_isCompact_of_ne_top hfin hb
  have hKfin : volume K ≠ ∞ := hK.measure_lt_top.ne
  have hl : B < volume.real K := (ENNReal.ofReal_lt_iff_lt_toReal hB hKfin).mp hv
  exact hl.not_ge (h K hK (hKS.trans (hSA.trans hs)) (hf.mono (hKS.trans hSA)) (hB.trans_lt hl))

end HyperbolicCorners
