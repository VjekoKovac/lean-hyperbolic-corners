module

public import HyperbolicCorners.Auto.Law
public import HyperbolicCorners.Auto.Matching
public import HyperbolicCorners.Auto.CellBalance
public import Mathlib.MeasureTheory.Function.Floor

/-!
# From a supply of good lattices to the graph in Lemma 2

We use the box [-Q,Q]⁶ so that the estimate applies to any fixed bounded
region once Q is large. There are at most Q²⁰⁴ cells of side D⁻². Taking
N = ⌈D¹⁴⌉ suffices for the sampling error.
-/

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace HyperbolicCorners.Shear

variable {Ω : Type} [MeasurableSpace Ω] {Q η α δ x y : ℝ}

private abbrev Bin (Q : ℝ) := Fin (⌊2 * Q * (Q ^ 16) ^ 2⌋₊ + 1)

private abbrev Cell (Q : ℝ) := Bin Q × Bin Q × Bin Q × Bin Q × Bin Q × Bin Q

private def bin (Q x : ℝ) : Bin Q :=
  ⟨min ⌊(x + Q) * (Q ^ 16) ^ 2⌋₊ ⌊2 * Q * (Q ^ 16) ^ 2⌋₊,
    Nat.lt_succ_of_le (min_le_right _ _)⟩

private theorem bin_val (hx : |x| ≤ Q) :
    (bin Q x).val = ⌊(x + Q) * (Q ^ 16) ^ 2⌋₊ :=
  min_eq_left (Nat.floor_mono (mul_le_mul_of_nonneg_right
    (by linarith [(abs_le.mp hx).2]) (sq_nonneg _)))

private theorem bin_measurable (Q : ℝ) : Measurable (bin Q) := by
  apply measurable_to_countable (f := bin Q)
  intro j
  have he : bin Q ⁻¹' {bin Q j} = {x | (bin Q x).val = (bin Q j).val} := by
    ext x
    exact Fin.ext_iff
  rw [he]
  refine measurableSet_eq_fun ?_ measurable_const
  exact ((measurable_id.add_const Q).mul_const ((Q ^ 16) ^ 2)).nat_floor.min measurable_const

private theorem bin_close (hQ : 0 < Q) (hx : |x| ≤ Q) (hy : |y| ≤ Q)
    (heq : bin Q x = bin Q y) : |y - x| ≤ 1 / (Q ^ 16) ^ 2 := by
  have he := congrArg Fin.val heq
  rw [bin_val hx, bin_val hy] at he
  have h₁ := Nat.floor_le (mul_nonneg (by linarith [(abs_le.mp hx).1] : 0 ≤ x + Q)
    (sq_nonneg (Q ^ 16)))
  have h₂ := Nat.floor_le (mul_nonneg (by linarith [(abs_le.mp hy).1] : 0 ≤ y + Q)
    (sq_nonneg (Q ^ 16)))
  have h₃ := Nat.lt_floor_add_one ((x + Q) * (Q ^ 16) ^ 2)
  have h₄ := Nat.lt_floor_add_one ((y + Q) * (Q ^ 16) ^ 2)
  rw [he] at h₁ h₃
  rw [le_div_iff₀ (by positivity), ← abs_of_pos (by positivity : 0 < (Q ^ 16) ^ 2),
    ← abs_mul, abs_le]
  constructor <;> linarith only [h₁, h₂, h₃, h₄]

private def code (Q : ℝ) (G : Frame) : Cell Q :=
  (bin Q G.a, bin Q G.b, bin Q G.c, bin Q G.d, bin Q G.u, bin Q G.v)

private theorem codeMeasurable {rep : Ω → Frame} (hr : MeasurableFrame rep) (Q : ℝ) :
    Measurable (fun ω => code Q (rep ω)) := by
  obtain ⟨ha, hb, hc, hd, hu, hv⟩ := hr
  have H := bin_measurable Q
  exact (H.comp ha).prodMk ((H.comp hb).prodMk ((H.comp hc).prodMk
    ((H.comp hd).prodMk ((H.comp hu).prodMk (H.comp hv)))))

private theorem codeClose {G H : Frame} (hQ : 0 < Q) (hG : G.bounded Q) (hH : H.bounded Q)
    (he : code Q G = code Q H) : G.close H (1 / (Q ^ 16) ^ 2) := by
  obtain ⟨ga, gb, gc, gd, gu, gv⟩ := hG
  obtain ⟨ha, hb, hc, hd, hu, hv⟩ := hH
  simp only [code, Prod.mk.injEq] at he
  obtain ⟨ea, eb, ec, ed, eu, ev⟩ := he
  exact ⟨bin_close hQ ga ha ea, bin_close hQ gb hb eb, bin_close hQ gc hc ec,
    bin_close hQ gd hd ed, bin_close hQ gu hu eu, bin_close hQ gv hv ev⟩

private theorem cardCell (hQ : 4 ≤ Q) : (Fintype.card (Cell Q) : ℝ) ≤ Q ^ 204 := by
  have hq : 1 ≤ Q := by linarith
  have hq' : 0 < Q := by linarith
  have h₁ : 1 ≤ Q ^ 33 := one_le_pow₀ hq
  have h₂ := mul_le_mul_of_nonneg_right hQ (show 0 ≤ Q ^ 33 by positivity)
  have hbin : (Fintype.card (Bin Q) : ℝ) ≤ Q ^ 34 := by
    rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    linarith only [h₁, h₂, Nat.floor_le (by positivity : 0 ≤ 2 * Q * (Q ^ 16) ^ 2)]
  calc
    _ = (Fintype.card (Bin Q) : ℝ) ^ 6 := by
      simp only [Cell, Fintype.card_prod, Nat.cast_mul]
      ring
    _ ≤ (Q ^ 34) ^ 6 := pow_le_pow_left₀ (by positivity) hbin _
    _ = Q ^ 204 := by rw [← pow_mul]

private abbrev Label (Q : ℝ) := Fin (⌊Q ^ 16 / 4⌋₊ + 1)

private def label (i : Label Q) : ℤ := i.val

private theorem label_inj (Q : ℝ) : Function.Injective (label (Q := Q)) := by
  intro i j h
  exact Fin.ext (Int.ofNat_inj.mp h)

private theorem label_bound (i : Label Q) :
    0 ≤ 4 * (label i : ℝ) ∧ 4 * (label i : ℝ) ≤ Q ^ 16 := by
  unfold label
  push_cast
  have hi : (i.val : ℝ) ≤ ⌊Q ^ 16 / 4⌋₊ :=
    Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)
  exact ⟨by positivity, by linarith [Nat.floor_le (by positivity : 0 ≤ Q ^ 16 / 4)]⟩

private theorem samplingBudget (hQ : 4 ≤ Q) (hδ : 0 < δ) (hQδ : 2 / δ ≤ Q) :
    2 * (Fintype.card (Cell Q) : ℝ) ≤ δ * ⌈Q ^ 224⌉₊ ∧
    2 * (⌈Q ^ 224⌉₊ : ℝ) ≤ Q ^ 225 ∧
    (δ / 32) * Q ^ 16 * (2 * ⌈Q ^ 224⌉₊) <
      δ / 2 * (Fintype.card (Label Q) : ℝ) * ⌈Q ^ 224⌉₊ := by
  have hq : 1 ≤ Q := by linarith
  have hq0 : 0 < Q := by linarith
  have hN := Nat.le_ceil (Q ^ 224)
  have hN' : (0 : ℝ) < ⌈Q ^ 224⌉₊ := lt_of_lt_of_le (by positivity) hN
  refine ⟨?_, ?_, ?_⟩
  · have hδQ : 2 ≤ δ * Q := by simpa [mul_comm] using (div_le_iff₀ hδ).mp hQδ
    calc
      _ ≤ 2 * Q ^ 204 := mul_le_mul_of_nonneg_left (cardCell hQ) (by norm_num)
      _ ≤ δ * Q * Q ^ 204 := mul_le_mul_of_nonneg_right hδQ (by positivity)
      _ = δ * Q ^ 205 := by ring
      _ ≤ δ * ⌈Q ^ 224⌉₊ :=
        mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hq (by decide)).trans hN) hδ.le
  · have hpow : 1 ≤ Q ^ 224 := one_le_pow₀ hq
    have hprod := mul_le_mul_of_nonneg_right hQ (show 0 ≤ Q ^ 224 by positivity)
    linarith only [hpow, hprod, Nat.ceil_lt_add_one (by positivity : 0 ≤ Q ^ 224)]
  · have hi : Q ^ 16 / 4 < (Fintype.card (Label Q) : ℝ) := by
      rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have hpos : 0 < δ * Q ^ 16 * ⌈Q ^ 224⌉₊ := by positivity
    linarith only [hpos, mul_lt_mul_of_pos_right hi (mul_pos hδ hN')]

private def event (rep : Ω → Frame) (Q η : ℝ) (j : Cell Q) : Set Ω :=
  {ω | Useful Q η (rep ω) ∧ code Q (rep ω) = j}

private theorem event_measurable {rep : Ω → Frame} (hr : MeasurableFrame rep)
    (Q η : ℝ) (j : Cell Q) : MeasurableSet (event rep Q η j) :=
  (measurableSet_useful hr Q η).inter (measurableSet_eq_fun (codeMeasurable hr Q) measurable_const)

private theorem event_mass {rep : Ω → Frame} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hr : MeasurableFrame rep) (h : δ ≤ μ.real {ω | Useful Q η (rep ω)})
    {f : Ω → Ω} (hf : MeasurePreserving f μ μ) :
    δ ≤ ∑ j : Cell Q, μ.real (f ⁻¹' event rep Q η j) := by
  have he : {ω | Useful Q η (rep ω)} ⊆ ⋃ j, event rep Q η j :=
    fun ω hω => mem_iUnion.mpr ⟨code Q (rep ω), hω, rfl⟩
  apply (h.trans (measureReal_mono he)).trans
  apply (measureReal_iUnion_fintype_le (event rep Q η)).trans
  apply Finset.sum_le_sum
  intro j _
  exact (hf.measureReal_preimage (event_measurable hr Q η j).nullMeasurableSet).symm.le

omit [MeasurableSpace Ω] in
private theorem sample_disjoint {N : ℕ} (rep : Ω → Frame) (f : Ω → Ω)
    (s : Fin N → Ω) {j k : Cell Q} {n : Fin N}
    (hj : n ∈ sampleSet s (f ⁻¹' event rep Q η j))
    (hk : n ∈ sampleSet s (f ⁻¹' event rep Q η k)) : j = k :=
  (mem_sampleSet.mp hj).2.symm.trans (mem_sampleSet.mp hk).2

/-- Lemma 2 from an invariant supply of good lattices. The sample size is
⌈Q²²⁴⌉ per side, the minimum degree is at least δQ¹⁶/32, and the number
of vertices after pruning is at most Q²²⁵. -/
theorem graph_of_law (hα : 0 < α) (hδ : 0 < δ) (hQ : 4 ≤ Q)
    (hbig : Real.exp α ≤ Q) (hlarge : (24 / α) ^ 2 ≤ Q) (hQδ : 2 / δ ≤ Q)
    (hlaw : HasLaw Q α δ) : HasGraph Q (δ / 32) 225 := by
  obtain ⟨Ω, inst, μ, hμ, rep, left, right, hr, hleft, hright, eleft, eright, hmass⟩ := hlaw
  let η := α / Real.log Q
  let t (i : Label Q) : ℝ := 4 * (label i : ℝ)
  let L (i : Label Q) (j : Cell Q) := left (t i) ⁻¹' event rep Q η j
  let R (i : Label Q) (j : Cell Q) := right (t i) ⁻¹' event rep Q η j
  have hL (i j) : MeasurableSet (L i j) :=
    (event_measurable hr Q η j).preimage (hleft (t i)).measurable
  have hR (i j) : MeasurableSet (R i j) :=
    (event_measurable hr Q η j).preimage (hright (t i)).measurable
  have heq (i j) : μ.real (L i j) = μ.real (R i j) := by
    have hj := (event_measurable hr Q η j).nullMeasurableSet (μ := μ)
    exact ((hleft (t i)).measureReal_preimage hj).trans
      ((hright (t i)).measureReal_preimage hj).symm
  have hsum (i) : δ ≤ ∑ j, μ.real (L i j) := event_mass hr hmass (hleft (t i))
  obtain ⟨hN, hsize, hbudget⟩ := samplingBudget hQ hδ hQδ
  obtain ⟨s, hs⟩ := balanced_samples μ L R hL hR heq hsum ⌈Q ^ 224⌉₊ hN
  obtain ⟨hη, hsmall⟩ := etaBounds hα hQ hbig hlarge
  let lattices := fun n => (rep (s n)).lattice
  apply matched_graph hQ hη hsmall lattices lattices label (label_inj Q) label_bound
    (fun i j => sampleSet s (L i j)) (fun i j => sampleSet s (R i j))
    _ _ _ _ _ hsize (hbudget.trans_le hs)
  · intro i j k n hj hk
    exact sample_disjoint rep (left (t i)) s hj hk
  · intro i j k n hj hk
    exact sample_disjoint rep (right (t i)) s hj hk
  · intro i j n hn
    rw [show lattices n = (rep (s n)).lattice from rfl, ← eleft]
    exact (mem_sampleSet.mp hn).1.2.2
  · intro i j n hn
    rw [show lattices n = (rep (s n)).lattice from rfl, ← eright]
    exact (mem_sampleSet.mp hn).1.2.2
  · intro i j l r hl hr'
    have h₁ := mem_sampleSet.mp hl
    have h₂ := mem_sampleSet.mp hr'
    refine ⟨rep (left (t i) (s l)), rep (right (t i) (s r)), eleft _ _, eright _ _,
      h₁.1.1, h₁.1.2.1, ?_⟩
    exact codeClose (by linarith : 0 < Q) h₁.1.2.1 h₂.1.2.1 (h₁.2.trans h₂.2.symm)

end HyperbolicCorners.Shear
