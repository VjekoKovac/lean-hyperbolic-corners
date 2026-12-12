module

public import HyperbolicCorners.Extrema
public import Mathlib.Tactic.Ring

/-! # A comparison construction
The open band of width two in the difference coordinate has area 2R − 1
in the closed square. Its two deleted triangles translate into a smaller
square and overlap only on a null diagonal.
-/

@[expose] public section
namespace HyperbolicCorners
open Set MeasureTheory

private theorem diagonal_null : volume {p : ℝ × ℝ | p.1 = p.2} = 0 := by
  rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
  have he (x : ℝ) : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by
    ext y
    exact eq_comm
  simp [he]

/-- Every hyperbolic corner spans at least two in the difference coordinate. -/
theorem band_free : CornerFree {p : ℝ × ℝ | |p.1 - p.2| < 1} := by
  intro x y t ht _ hx hy
  have hh : x + t - y < 1 := (abs_lt.mp hx).2
  have hv : -1 < x - (y + 1 / t) := (abs_lt.mp hy).1
  have h : t + 1/t < 2 := by linarith
  have hc := mul_lt_mul_of_pos_right h ht
  rw [add_mul, div_mul_cancel₀ _ ht.ne'] at hc
  nlinarith [sq_nonneg (t-1)]

theorem band_lower {R : ℝ} (hR : 1 ≤ R) : 2 * R - 1 ≤ M R := by
  let S := Icc 0 R ×ˢ Icc 0 R
  let X := S ∩ {p : ℝ × ℝ | p.2 + 1 ≤ p.1}
  let Y := S ∩ {p : ℝ × ℝ | p.1 + 1 ≤ p.2}
  let X' := (fun z : ℝ × ℝ => z + (1,0)) ⁻¹' X
  let Y' := (fun z : ℝ × ℝ => z + (0,1)) ⁻¹' Y
  have hS : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hX : MeasurableSet X := hS.inter (measurableSet_le (measurable_snd.add_const _) measurable_fst)
  have hY : MeasurableSet Y := hS.inter (measurableSet_le (measurable_fst.add_const _) measurable_snd)
  have hY' : MeasurableSet Y' := hY.preimage (measurable_id.add_const _)
  have h1 (x y : ℝ) (hp : (x,y) ∈ X') :
      (x,y) ∈ Icc 0 (R-1) ×ˢ Icc 0 (R-1) ∧ y ≤ x := by
    change (x,y) + (1,0) ∈ X at hp
    rw [Prod.mk_add_mk, add_zero] at hp
    rcases hp with ⟨⟨⟨_,hx⟩,hy,_⟩,hh⟩
    change y + 1 ≤ x + 1 at hh
    exact ⟨⟨⟨by linarith, by linarith⟩,hy,by linarith⟩, by linarith⟩
  have h2 (x y : ℝ) (hp : (x,y) ∈ Y') :
      (x,y) ∈ Icc 0 (R-1) ×ˢ Icc 0 (R-1) ∧ x ≤ y := by
    change (x,y) + (0,1) ∈ Y at hp
    rw [Prod.mk_add_mk, add_zero] at hp
    rcases hp with ⟨⟨⟨hx,_⟩,_,hy⟩,hh⟩
    change x + 1 ≤ y + 1 at hh
    exact ⟨⟨⟨hx,by linarith⟩, by linarith, by linarith⟩, by linarith⟩
  have hsub : X' ∪ Y' ⊆ Icc 0 (R-1) ×ˢ Icc 0 (R-1) :=
    fun ⟨x,y⟩ h => h.elim (fun a => (h1 x y a).1) (fun b => (h2 x y b).1)
  have hd : AEDisjoint volume X' Y' := by
    apply measure_mono_null _ diagonal_null
    exact fun ⟨x,y⟩ h => le_antisymm (h2 x y h.2).2 (h1 x y h.1).2
  have hv : volume (X ∪ Y) ≤ volume (Icc 0 (R-1) ×ˢ Icc 0 (R-1)) := by
    have hu := measure_mono (μ := volume) hsub
    rw [measure_union₀ hY'.nullMeasurableSet hd] at hu
    have htrans (u : ℝ × ℝ) (A : Set (ℝ × ℝ)) : volume ((fun z => z + u) ⁻¹' A) = volume A := by
      rw [Measure.volume_eq_prod, measure_preimage_add_right]
    change volume ((fun z => z + (1,0)) ⁻¹' X) + volume ((fun z => z + (0,1)) ⁻¹' Y) ≤ _ at hu
    rw [htrans, htrans] at hu
    exact (measure_union_le _ _).trans hu
  have hc : volume.real (X ∪ Y) ≤ (R - 1) ^ 2 :=
    (ENNReal.toReal_mono (square_finite _) hv).trans_eq (square_area (sub_nonneg.mpr hR))
  have hs : X ∪ Y ⊆ S := union_subset inter_subset_left inter_subset_left
  have ha : S \ (X ∪ Y) ⊆ {p : ℝ × ℝ | |p.1 - p.2| < 1} := by
    rintro ⟨x,y⟩ ⟨hp, hn⟩
    have hx : ¬ y + 1 ≤ x := fun h => hn (.inl ⟨hp,h⟩)
    have hy : ¬ x + 1 ≤ y := fun h => hn (.inr ⟨hp,h⟩)
    change |x-y| < 1
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  apply le_trans _ (area_le_M (R := R) (A := S \ (X ∪ Y))
    ⟨(hS.diff (hX.union hY)).nullMeasurableSet,sdiff_subset,band_free.mono ha⟩)
  rw [measureReal_sdiff hs (hX.union hY) (square_finite _),
    show volume.real S = R ^ 2 from square_area (zero_le_one.trans hR)]
  linarith

end HyperbolicCorners
