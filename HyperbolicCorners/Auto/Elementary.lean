module

public import HyperbolicCorners.Extrema

/-! # An unconditional one-scale density bound

This argument uses the corner obstruction directly and serves as a check on
the geometric definitions. It is independent of the entropy argument.
-/

@[expose] public section
namespace HyperbolicCorners
open Set MeasureTheory

private theorem box_measure (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    volume.real (Icc 0 a ×ˢ Icc 0 b) = a * b := by
  rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc, Real.volume_Icc, sub_zero, sub_zero,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

/-- At each fixed leg length, at least one of the three potential vertices
is missing. Pulling back the missing set by the two translations gives
three sets of the same area which cover the rectangle of starting points. -/
theorem area_upper_at_scale {R t : ℝ} (ht : 0 < t) (htR : t ≤ R) (htR' : 1/t ≤ R)
    {A : Set (ℝ × ℝ)} (hA : Admissible R A) :
    volume.real A ≤ R ^ 2 - (R - t) * (R - 1/t) / 3 := by
  obtain ⟨hmeas, hsub, hfree⟩ := hA
  let S := Icc 0 R ×ˢ Icc 0 R
  let D := Icc 0 (R - t) ×ˢ Icc 0 (R - 1/t)
  let B := S \ A
  let X := (fun z : ℝ × ℝ => z + (t, 0)) ⁻¹' B
  let Y := (fun z : ℝ × ℝ => z + (0, 1/t)) ⁻¹' B
  have hn : 0 < 1 / t := one_div_pos.mpr ht
  have cover : D ⊆ B ∪ X ∪ Y := by
    rintro ⟨x, y⟩ ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩⟩
    have hxR : x ≤ R := by linarith
    have hyR : y ≤ R := by linarith
    by_cases h : (x,y) ∈ A
    · by_cases h' : (x+t,y) ∈ A
      · right
        change (x,y) + (0,1/t) ∈ B
        rw [Prod.mk_add_mk, add_zero]
        exact ⟨⟨⟨hx,hxR⟩, ⟨add_nonneg hy hn.le, by linarith⟩⟩, hfree x y t ht h h'⟩
      · left
        right
        change (x,y) + (t,0) ∈ B
        rw [Prod.mk_add_mk, add_zero]
        exact ⟨⟨⟨add_nonneg hx ht.le, by linarith⟩, ⟨hy,hyR⟩⟩, h'⟩
    · exact Or.inl (Or.inl ⟨⟨⟨hx,hxR⟩, ⟨hy,hyR⟩⟩, h⟩)
  have trans_eq (u : ℝ × ℝ) : volume ((fun z => z + u) ⁻¹' B) = volume B := by
    rw [Measure.volume_eq_prod, measure_preimage_add_right]
  have hX : volume X = volume B := trans_eq (t,0)
  have hY : volume Y = volume B := trans_eq (0,1/t)
  have hD : volume D ≤ volume B + volume B + volume B := by
    calc
      volume D ≤ volume (B ∪ X ∪ Y) := measure_mono cover
      _ ≤ volume (B ∪ X) + volume Y := measure_union_le _ _
      _ ≤ volume B + volume X + volume Y := add_le_add_left (measure_union_le _ _) _
      _ = _ := by rw [hX, hY]
  have hS : volume S ≠ ⊤ := square_finite R
  have hB : volume B ≠ ⊤ := measure_ne_top_of_subset sdiff_subset hS
  have hBB := ENNReal.add_ne_top.mpr ⟨hB,hB⟩
  have hsum := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hBB,hB⟩) hD
  rw [ENNReal.toReal_add hBB hB, ENNReal.toReal_add hB hB] at hsum
  have hdiff : volume.real B = volume.real S - volume.real A := by
    rw [measureReal_def, measureReal_def, measureReal_def,
      measure_sdiff hsub hmeas (measure_ne_top_of_subset hsub hS),
      ENNReal.toReal_sub_of_le (measure_mono hsub) hS]
  have hbox : volume.real S = R * R := box_measure R R (ht.le.trans htR) (ht.le.trans htR)
  have hrect : volume.real D = (R-t) * (R-1/t) :=
    box_measure _ _ (sub_nonneg.mpr htR) (sub_nonneg.mpr htR')
  change volume.real D ≤ volume.real B + volume.real B + volume.real B at hsum
  rw [hdiff, hbox, hrect] at hsum
  linarith

/-- The unit-leg case, passed to the supremum of all admissible areas. -/
theorem elementary_upper {R : ℝ} (hR : 1 ≤ R) :
    M R ≤ R ^ 2 - (R - 1) ^ 2 / 3 := by
  apply M_le
  intro A hA
  simpa only [one_div, inv_one, pow_two] using
    area_upper_at_scale (t := 1) zero_lt_one hR (by simpa using hR) hA

end HyperbolicCorners
