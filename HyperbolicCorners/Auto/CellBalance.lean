module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Sampling the cells of the affine-lattice construction

For each label, left and right shears put equal probability in each cell.
As in §2 of Bulj and Kovač, one needs many matched pairs in total. Instead of
working on the full product probability space, take one sample at a time
and control the same quadratic discrepancy that governs the variance.
This also allows the two sides to use copies of a common sample.
-/

@[expose] public section
open MeasureTheory Set

noncomputable section
namespace HyperbolicCorners

variable {Ω I C : Type} {N : ℕ}

/-- The indices of a sample that land in an event. Indices distinguish
repeated draws of the same element. -/
def sampleSet (s : Fin N → Ω) (T : Set Ω) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun k => s k ∈ T

@[simp] theorem mem_sampleSet {s : Fin N → Ω} {T : Set Ω} {k : Fin N} :
    k ∈ sampleSet s T ↔ s k ∈ T := by
  classical
  simp [sampleSet]

private theorem sample_succ (s : Fin N → Ω) (T : Set Ω) (ω : Ω) :
    ((sampleSet (Fin.cons ω s : Fin (N+1) → Ω) T).card : ℝ) =
      T.indicator (fun _ => (1 : ℝ)) ω + (sampleSet s T).card := by
  classical
  unfold sampleSet
  rw [← Finset.sum_boole, ← Finset.sum_boole, Fin.sum_univ_succ]
  simp [Set.indicator]

/-- The score is at most eight times the matched count plus four.
It penalizes the square of the discrepancy in the two counts. -/
private def score (s : Fin N → Ω) (A B : Set Ω) : ℝ :=
  let x : ℝ := (sampleSet s A).card
  let y : ℝ := (sampleSet s B).card
  4 * (x + y) - (x - y)^2

private theorem score_upper (s : Fin N → Ω) (A B : Set Ω) :
    score s A B ≤ 8 * (min (sampleSet s A).card (sampleSet s B).card : ℕ) + (4 : ℝ) := by
  rw [Nat.cast_min]
  unfold score
  generalize ((sampleSet s A).card : ℝ) = x
  generalize ((sampleSet s B).card : ℝ) = y
  dsimp only
  rcases le_total x y with h | h
  · rw [min_eq_left h]
    linarith [sq_nonneg (x - y + 2)]
  · rw [min_eq_right h]
    linarith [sq_nonneg (x - y - 2)]

/-- A lower bound for the gain in score after one more sample. Its
expectation is six times the common cell probability. -/
private def gain (s : Fin N → Ω) (A B : Set Ω) (ω : Ω) : ℝ :=
  let d : ℝ := (sampleSet s A).card - (sampleSet s B).card
  A.indicator (fun _ => 3 - 2*d) ω + B.indicator (fun _ => 3 + 2*d) ω

private theorem score_succ (s : Fin N → Ω) (A B : Set Ω) (ω : Ω) :
    score s A B + gain s A B ω ≤ score (Fin.cons ω s : Fin (N+1) → Ω) A B := by
  unfold score gain
  rw [sample_succ, sample_succ]
  by_cases ha : ω ∈ A <;> by_cases hb : ω ∈ B <;> simp [ha, hb] <;> linarith

variable [MeasurableSpace Ω] [Fintype I] [Fintype C]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

private theorem gain_integrable (s : Fin N → Ω) {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) : Integrable (gain s A B) μ :=
  ((integrable_const _).indicator hA).add ((integrable_const _).indicator hB)

private theorem gain_mean (s : Fin N → Ω) {A B : Set Ω} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (heq : μ.real A = μ.real B) :
    ∫ ω, gain s A B ω ∂μ = 6 * μ.real A := by
  unfold gain
  dsimp only
  rw [integral_add ((integrable_const _).indicator hA) ((integrable_const _).indicator hB),
    integral_indicator_const _ hA, integral_indicator_const _ hB, ← heq, smul_eq_mul,
    smul_eq_mul]
  ring

private theorem large_score (L R : I → C → Set Ω)
    (hL : ∀ i j, MeasurableSet (L i j)) (hR : ∀ i j, MeasurableSet (R i j))
    (heq : ∀ i j, μ.real (L i j) = μ.real (R i j))
    (N : ℕ) : ∃ s : Fin N → Ω, (N : ℝ) * (∑ i, ∑ j, 6 * μ.real (L i j)) ≤
      ∑ i, ∑ j, score s (L i j) (R i j) := by
  induction N with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    simp [score, sampleSet]
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih
    let g (i : I) (j : C) := gain s (L i j) (R i j)
    have hg (i : I) (j : C) : Integrable (g i j) μ :=
      gain_integrable μ s (hL i j) (hR i j)
    have ht (i : I) : Integrable (fun ω => ∑ j, g i j ω) μ :=
      integrable_finsetSum _ (fun j _ => hg i j)
    obtain ⟨ω, hω⟩ := exists_integral_le (integrable_finsetSum _ (fun i _ => ht i))
    have hmean (i : I) : ∫ t, ∑ j, g i j t ∂μ = ∑ j, 6 * μ.real (L i j) := by
      rw [integral_finsetSum _ (fun j _ => hg i j)]
      exact Finset.sum_congr rfl fun j _ => gain_mean μ s (hL i j) (hR i j) (heq i j)
    rw [integral_finsetSum _ (fun i _ => ht i)] at hω
    simp only [hmean] at hω
    refine ⟨Fin.cons ω s, ?_⟩
    rw [Nat.cast_succ, add_mul, one_mul]
    refine le_trans (add_le_add hs hω) ?_
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => score_succ s (L i j) (R i j) ω

/-- Enough matches over all labels and cells, given the mass and the sample
size. This result is valid without assuming independence between labels or
between the left and right events. -/
theorem balanced_samples (L R : I → C → Set Ω)
    (hL : ∀ i j, MeasurableSet (L i j)) (hR : ∀ i j, MeasurableSet (R i j))
    (heq : ∀ i j, μ.real (L i j) = μ.real (R i j))
    {δ : ℝ} (hδ : ∀ i, δ ≤ ∑ j, μ.real (L i j)) (N : ℕ)
    (hN : 2 * (Fintype.card C : ℝ) ≤ δ * N) :
    ∃ s : Fin N → Ω, δ / 2 * Fintype.card I * N ≤
      ((∑ i, ∑ j, min (sampleSet s (L i j)).card (sampleSet s (R i j)).card : ℕ) : ℝ) := by
  obtain ⟨s, hs⟩ := large_score μ L R hL hR heq N
  refine ⟨s, ?_⟩
  have hmass : (∑ _ : I, 6 * δ) ≤ ∑ i, ∑ j, 6 * μ.real (L i j) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hδ i) (by norm_num)
  have h := (mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg N)).trans hs
  have h' := h.trans (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => score_upper s (L i j) (R i j))
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum] at h'
  simp only [Nat.cast_sum]
  linarith [mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg (Fintype.card I))]

end HyperbolicCorners
