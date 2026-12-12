module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Entropy estimates for hyperbolic corners

This file follows Section 3 of Bulj and Kovač. The number `n` counts the
tested scales, so for a large square it is ⌊log₂ R⌋ − 4. Entropies may be
extended constantly above the coarsest grid. The same constant `K` majorizes
the cost of choosing the mesh and the reciprocal per-scale entropy loss.
-/

@[expose] public section

open Finset MeasureTheory
noncomputable section

namespace HyperbolicCorners

/-- The two entropy functions and the inequalities needed for the sum over scales.
The hypothesis `loss` includes the parent offset 5 and the fine offset `d`.
The argument of the second entropy runs in the opposite direction. -/
structure EntropyData (n : ℕ) (δ K : ℝ) where
  H₁ : ℤ → ℝ
  H₂ : ℤ → ℝ
  d : ℕ
  d_pos : 1 ≤ d
  width : (d : ℝ) + 5 ≤ K * Real.log (3 / δ)
  mono₁ : Antitone H₁
  mono₂ : Antitone H₂
  budget₁ : ∀ i, -Real.log (3 / δ) ≤ H₁ i ∧ H₁ i ≤ 0
  budget₂ : ∀ i, -Real.log (3 / δ) ≤ H₂ i ∧ H₂ i ≤ 0
  loss : ∀ j : ℕ, j < n →
    1 ≤ K * ((H₁ ((j : ℤ) - d) - H₁ ((j : ℤ) + 5)) +
              (H₂ (-(j : ℤ) - d) - H₂ (-(j : ℤ) + 5)))

/-- Sum all windows of given width. Increasing the width by one adds a
telescoping sum. No monotonicity of the sequence is needed. -/
theorem sum_windows_le (F : ℕ → ℝ) {B : ℝ}
    (hB : ∀ i j, F i - F j ≤ B) (n w : ℕ) :
    ∑ j ∈ range n, (F j - F (j + w)) ≤ (w : ℝ) * B := by
  induction w with
  | zero => simp
  | succ w ih =>
    have step : ∑ j ∈ range n, (F (j + w) - F (j + w.succ)) =
        F w - F (n + w) := by
      clear ih
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ, ih, Nat.succ_add, Nat.add_succ]
        ring
    calc
      _ = ∑ j ∈ range n, ((F j - F (j + w)) + (F (j + w) - F (j + w.succ))) := by
            refine sum_congr rfl fun j _ => ?_
            ring
      _ ≤ (w : ℝ) * B + B := by
            rw [sum_add_distrib, step]
            exact add_le_add ih (hB _ _)
      _ = _ := by rw [Nat.cast_succ]; ring

/-- The sum over all tested scales, including the two ends of the scale range. -/
theorem entropy_bound {n : ℕ} {δ K : ℝ} (hK : 0 ≤ K) (e : EntropyData n δ K) :
    (n : ℝ) ≤ 2 * K ^ 2 * (Real.log (3 / δ)) ^ 2 := by
  let L := Real.log (3 / δ)
  let F : ℕ → ℝ := fun i => e.H₁ ((i : ℤ) - e.d) - e.H₂ (-(i : ℤ) + 5)
  have hL : 0 ≤ L := by
    exact neg_nonpos.mp (le_trans (e.budget₁ 0).1 (e.budget₁ 0).2)
  have rangeF : ∀ i j, F i - F j ≤ 2 * L := by
    intro i j
    dsimp [F, L]
    linarith [(e.budget₁ ((i : ℤ) - e.d)).2, (e.budget₁ ((j : ℤ) - e.d)).1,
      (e.budget₂ (-(i : ℤ) + 5)).1, (e.budget₂ (-(j : ℤ) + 5)).2]
  have hsum : (n : ℝ) ≤ K * ∑ j ∈ range n, (F j - F (j + (e.d + 5))) := by
    rw [mul_sum]
    calc
      (n : ℝ) = ∑ _j ∈ range n, (1 : ℝ) := by simp
      _ ≤ _ := by
        refine sum_le_sum fun j hj => ?_
        apply (e.loss j (mem_range.mp hj)).trans
        apply le_of_eq
        dsimp only [F]
        rw [show ((↑(j + (e.d + 5)) : ℤ) - e.d) = (j : ℤ) + 5 by omega,
          show -(↑(j + (e.d + 5)) : ℤ) + 5 = -(j : ℤ) - e.d by omega]
        ring
  calc
    _ ≤ _ := hsum
    _ ≤ K * ((↑(e.d + 5) : ℝ) * (2 * L)) :=
      mul_le_mul_of_nonneg_left (sum_windows_le F rangeF _ _) hK
    _ ≤ K * ((K * L) * (2 * L)) := by
      apply mul_le_mul_of_nonneg_left _ hK
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa only [Nat.cast_add, Nat.cast_ofNat] using e.width
    _ = _ := by dsimp [L]; ring

/-! ## The entropy gap in a parent interval -/

/-- The entropy integrand above the tangent at `p`. -/
def entropyGap (q p : ℝ) : ℝ := q * Real.log (q / p) - q + p

/-- The zero case uses Lean's totalized logarithm. -/
theorem entropyGap_nonneg {q p : ℝ} (hq : 0 ≤ q) (hp : 0 < p) :
    0 ≤ entropyGap q p := by
  rcases hq.eq_or_lt with h | h
  · subst q
    simpa [entropyGap] using hp.le
  have hlog := Real.log_le_sub_one_of_pos (div_pos hp h)
  rw [show Real.log (p / q) = -Real.log (q / p) by rw [← Real.log_inv, inv_div]] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog h.le
  rw [mul_sub, mul_div_cancel₀ _ h.ne'] at hmul
  unfold entropyGap
  linarith

/-- A rational upper bound obtained by comparing 2 with (9/8)⁶. -/
theorem log_two_le_three_quarters : Real.log 2 ≤ 3 / 4 := by
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (2 : ℝ) ≤ (9 / 8 : ℝ) ^ 6)
  rw [Real.log_pow] at h
  norm_num at h
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 8)]

/-- The loss on each low-density subinterval is at least one eighth of
the parent density. Apply the supporting line at `p / 2`. -/
theorem entropyGap_low {q p : ℝ} (hq : 0 ≤ q) (hp : 0 < p) (h : q ≤ p / 2) :
    p / 8 ≤ entropyGap q p := by
  rcases hq.eq_or_lt with hq | hq
  · subst q
    simp [entropyGap]
    linarith
  have hhalf := entropyGap_nonneg hq.le (half_pos hp)
  unfold entropyGap at *
  rw [div_div_eq_mul_div, Real.log_div (by positivity) hp.ne',
    Real.log_mul hq.ne' (by norm_num)] at hhalf
  rw [Real.log_div hq.ne' hp.ne']
  linarith [mul_le_mul_of_nonneg_left log_two_le_three_quarters hq.le]

/-- Difference of entropy densities, with the linear correction that integrates
to zero on a parent interval. -/
theorem entropyGap_eq {q p : ℝ} (hq : 0 ≤ q) (hp : 0 < p) :
    entropyGap q p = q * Real.log q - p * Real.log p -
      (Real.log p + 1) * (q - p) := by
  rcases hq.eq_or_lt with h | h
  · subst q
    simp [entropyGap]
    ring
  unfold entropyGap
  rw [Real.log_div h.ne' hp.ne']
  ring

section Parent

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Integrating the entropy gap on a parent of mean density `p` controls the
area of its low-density children. Here `μ` may be Lebesgue measure restricted
to the parent. There is no discretization or limit in this estimate. -/
theorem parent_entropy_loss {q : Ω → ℝ} {β p : ℝ} (hp : 0 < p) (hβ : β ≤ p / 2)
    (hq : ∀ x, 0 ≤ q x) (hm : Measurable q) (hi : Integrable q μ)
    (he : Integrable (fun x => q x * Real.log (q x)) μ)
    (hmean : (∫ x, q x ∂μ) = μ.real Set.univ * p) :
    μ.real {x | q x < β} * (p / 8) ≤ ∫ x, q x * Real.log (q x) - p * Real.log p ∂μ := by
  let S := {x | q x < β}
  have hS : MeasurableSet S := measurableSet_lt hm measurable_const
  have ha : Integrable (fun x => q x * Real.log (q x) - p * Real.log p) μ :=
    he.sub (integrable_const (p * Real.log p))
  have hb : Integrable (fun x => (Real.log p + 1) * (q x - p)) μ :=
    (hi.sub (integrable_const p)).const_mul (Real.log p + 1)
  have hc : (∫ x, S.indicator (fun _ => p / 8) x ∂μ) ≤
      ∫ x, (q x * Real.log (q x) - p * Real.log p) -
        (Real.log p + 1) * (q x - p) ∂μ := by
    refine integral_mono ((integrable_const _).indicator hS) (ha.sub hb) ?_
    intro x
    change S.indicator (fun _ => p / 8) x ≤
      (q x * Real.log (q x) - p * Real.log p) - (Real.log p + 1) * (q x - p)
    rw [← entropyGap_eq (hq x) hp]
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      exact entropyGap_low (hq x) hp ((show q x < β from hx).le.trans hβ)
    · rw [Set.indicator_of_notMem hx]
      exact entropyGap_nonneg (hq x) hp
  rw [integral_indicator_const _ hS, smul_eq_mul,
    integral_sub ha hb, integral_const_mul, integral_sub hi (integrable_const p),
    hmean, integral_const p, smul_eq_mul, sub_self, mul_zero, sub_zero] at hc
  exact hc

/-- When the parent length is `32 b` and the displacement density is bounded
by `C / b`, the starting mass that can land in a low-density child is
bounded by `256 C` times the entropy drop. -/
theorem parent_displacement_bound {q : Ω → ℝ} {β p b C : ℝ}
    (hp : 0 < p) (hβ : β ≤ p / 2) (hb : 0 < b) (hC : 0 ≤ C)
    (hq : ∀ x, 0 ≤ q x) (hm : Measurable q) (hi : Integrable q μ)
    (he : Integrable (fun x => q x * Real.log (q x)) μ)
    (hmean : (∫ x, q x ∂μ) = μ.real Set.univ * p)
    (hlen : μ.real Set.univ = 32 * b) :
    C / b * (p * μ.real Set.univ) * μ.real {x | q x < β} ≤
      256 * C * ∫ x, q x * Real.log (q x) - p * Real.log p ∂μ := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (parent_entropy_loss hp hβ hq hm hi he hmean)
    (show 0 ≤ 256 * C by positivity))
  rw [hlen]
  apply le_of_eq
  field_simp
  ring

end Parent

section Probability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Markov's inequality at the product threshold, written directly with
indicators. The two endpoint densities need not be independent. -/
theorem rare_low_density {Q₁ Q₂ : Ω → ℝ} {β : ℝ} (hβ : 0 < β)
    (h₁ : ∀ x, 0 ≤ Q₁ x) (h₂ : ∀ x, 0 ≤ Q₂ x)
    (hm₁ : Measurable Q₁) (hm₂ : Measurable Q₂)
    (hi : Integrable (fun x => Q₁ x * Q₂ x) μ)
    (hs : (∫ x, Q₁ x * Q₂ x ∂μ) ≤ β ^ 2 / 4) :
    3 / 4 ≤ μ.real {x | Q₁ x < β} + μ.real {x | Q₂ x < β} := by
  let S := {x | Q₁ x < β}
  let T := {x | Q₂ x < β}
  have hS : MeasurableSet S := measurableSet_lt hm₁ measurable_const
  have hT : MeasurableSet T := measurableSet_lt hm₂ measurable_const
  have is := (integrable_const (μ := μ) (β ^ 2)).indicator hS
  have it := (integrable_const (μ := μ) (β ^ 2)).indicator hT
  have ist : Integrable (fun x =>
      S.indicator (fun _ => β ^ 2) x + T.indicator (fun _ => β ^ 2) x) μ := is.add it
  have h : (∫ _ : Ω, β ^ 2 ∂μ) ≤ ∫ x, Q₁ x * Q₂ x +
      (S.indicator (fun _ => β ^ 2) x + T.indicator (fun _ => β ^ 2) x) ∂μ := by
    refine integral_mono (integrable_const _) (hi.add (is.add it)) ?_
    intro x
    change β ^ 2 ≤ Q₁ x * Q₂ x +
      (S.indicator (fun _ => β ^ 2) x + T.indicator (fun _ => β ^ 2) x)
    have hq := mul_nonneg (h₁ x) (h₂ x)
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      have ht : 0 ≤ T.indicator (fun _ => β ^ 2) x := by
        by_cases hy : x ∈ T <;> simp [hy, sq_nonneg]
      linarith
    · rw [Set.indicator_of_notMem hx, zero_add]
      by_cases hy : x ∈ T
      · rw [Set.indicator_of_mem hy]
        linarith
      · rw [Set.indicator_of_notMem hy, add_zero, sq]
        exact mul_le_mul (le_of_not_gt hx) (le_of_not_gt hy) hβ.le (h₁ x)
  rw [integral_const, probReal_univ, one_smul,
    integral_add hi ist, integral_add is it,
    integral_indicator_const _ hS, integral_indicator_const _ hT,
    smul_eq_mul, smul_eq_mul] at h
  change 3 / 4 ≤ μ.real S + μ.real T
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hβ)
  linarith

/-- Combining the smoothed product bound with the two one-leg estimates
deducts a total probability of `1 / 4` for leaving a parent or starting
in a sparse parent. Thus the reciprocal loss constant is `2 C`. -/
theorem entropy_scale_loss {Q₁ Q₂ : Ω → ℝ} {β C Δ₁ Δ₂ : ℝ} (hβ : 0 < β)
    (h₁ : ∀ x, 0 ≤ Q₁ x) (h₂ : ∀ x, 0 ≤ Q₂ x)
    (hm₁ : Measurable Q₁) (hm₂ : Measurable Q₂)
    (hi : Integrable (fun x => Q₁ x * Q₂ x) μ)
    (hs : (∫ x, Q₁ x * Q₂ x ∂μ) ≤ β ^ 2 / 4)
    (hP₁ : μ.real {x | Q₁ x < β} ≤ 1 / 8 + C * Δ₁)
    (hP₂ : μ.real {x | Q₂ x < β} ≤ 1 / 8 + C * Δ₂) :
    1 ≤ 2 * C * (Δ₁ + Δ₂) := by
  linarith [rare_low_density hβ h₁ h₂ hm₁ hm₂ hi hs]

end Probability

/-! ## Choice of the fine scale -/

/-- One constant for both the mesh choice and the entropy loss, with `C`
simultaneously bounding the smoothing constant and the displacement densities. -/
def gridCost (C σ : ℝ) : ℝ :=
  max (512 * C) ((2 * Real.log (4096 * C) + 2) / (σ * Real.log 2) + 12)

theorem gridCost_pos {C σ : ℝ} (hC : 1 ≤ C) : 0 < gridCost C σ :=
  lt_of_lt_of_le (by linarith : 0 < 512 * C) (le_max_left _ _)

/-- A single mesh works for every tested scale. The cutoff is the ceiling of
`(log (4096 C) + 2 log (3/δ)) / (σ log 2)`. -/
theorem choose_mesh {δ C σ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hC : 1 ≤ C) (hσ : 0 < σ) :
    ∃ d : ℕ, 1 ≤ d ∧ (d : ℝ) + 5 ≤ gridCost C σ * Real.log (3 / δ) ∧
      C * (((2 : ℝ) ^ d)⁻¹) ^ σ ≤ (δ / 96) ^ 2 / 4 := by
  let L := Real.log (3 / δ)
  let A := Real.log (4096 * C)
  let D := σ * Real.log 2
  have hc : 0 < C := by linarith
  have hL : 1 / 2 ≤ L := by
    have hl := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3)
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 3)
      (show 3 ≤ 3 / δ from (le_div_iff₀ hδ).mpr (by linarith))
    dsimp [L]
    linarith
  have hL0 : 0 < L := by linarith
  have hA : 0 ≤ A := Real.log_nonneg (by linarith)
  have hD : 0 < D := mul_pos hσ (Real.log_pos (by norm_num))
  let t := (A + 2 * L) / D
  have ht : 0 < t := by unfold t; positivity
  let d := ⌈t⌉₊
  refine ⟨d, Nat.ceil_pos.mpr ht, ?_, ?_⟩
  · have hc' : (d : ℝ) < t + 1 := Nat.ceil_lt_add_one ht.le
    have hAL : A + 2 * L ≤ (2 * A + 2) * L := by nlinarith
    calc
      _ ≤ t + 6 := by linarith
      _ ≤ (2 * A + 2) * L / D + 12 * L :=
        add_le_add (div_le_div_of_nonneg_right hAL hD.le) (by linarith)
      _ = ((2 * A + 2) / D + 12) * L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hL0.le
  · have hd : A + 2 * L ≤ (d : ℝ) * D := (div_le_iff₀ hD).mp (Nat.le_ceil t)
    have hlog : Real.log C + σ * (-((d : ℝ) * Real.log 2)) ≤
        Real.log (1 / (4096 * (3 / δ) ^ 2)) := by
      dsimp [A, L, D] at hd
      rw [Real.log_mul (by norm_num) hc.ne'] at hd
      rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      norm_num
      linarith
    calc
      _ ≤ 1 / (4096 * (3 / δ) ^ 2) := by
        apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
        rw [Real.log_mul hc.ne' (by positivity), Real.log_rpow (by positivity), Real.log_inv,
          Real.log_pow]
        exact hlog
      _ = _ := by field_simp; ring

/-! ## Entropies of the shifted grids -/

/-- A shift and the two spatial coordinates. -/
abbrev GridSpace := ℝ × ℝ × ℝ

/-- One family of shifted interval averages, indexed by integer scales.
The measure `ν` is the product of the shift law and area divided by the set
mass, restricted to a common support box. The two correction conditions
are the integrated cancellation against the parent-measurable function
`log p + 1`. -/
structure GridProfile (δ : ℝ) where
  ν : Measure GridSpace
  finite : IsFiniteMeasure ν
  volume : ν.real Set.univ ≤ 3 / δ
  F : ℤ → GridSpace → ℝ
  measurable : ∀ i, Measurable (F i)
  rangeF : ∀ i x, 0 ≤ F i x ∧ F i x ≤ 1
  mass : ∀ i, (∫ x, F i x ∂ν) = 1
  integrable : ∀ i, Integrable (F i) ν
  integrable_entropy : ∀ i, Integrable (fun x => F i x * Real.log (F i x)) ν
  zero_parent : ∀ i j, i ≤ j → ∀ x, F j x = 0 → F i x = 0
  correction_int : ∀ i j, i ≤ j →
    Integrable (fun x => (Real.log (F j x) + 1) * (F i x - F j x)) ν
  correction_zero : ∀ i j, i ≤ j →
    (∫ x, (Real.log (F j x) + 1) * (F i x - F j x) ∂ν) = 0

namespace GridProfile

variable {δ : ℝ} (G : GridProfile δ)

/-- Since `ν` already contains the reciprocal mass, no further division
is needed. -/
def H (i : ℤ) := ∫ x, G.F i x * Real.log (G.F i x) ∂G.ν

/-- The entropy budget follows from the total mass and the volume of the
support by integrating the tangent at `δ / 3`. -/
theorem budget (hδ : 0 < δ) (i : ℤ) :
    -Real.log (3 / δ) ≤ G.H i ∧ G.H i ≤ 0 := by
  let _ : IsFiniteMeasure G.ν := G.finite
  let p := δ / 3
  have hp : 0 < p := by unfold p; positivity
  have hvol : G.ν.real Set.univ * p ≤ 1 := by
    apply (mul_le_mul_of_nonneg_right G.volume hp.le).trans
    unfold p
    have h : 3 / δ * (δ / 3) = 1 := by field_simp
    exact h.le
  constructor
  · have h : (∫ x, (Real.log p + 1) * G.F i x - p ∂G.ν) ≤ G.H i := by
      refine integral_mono (((G.integrable i).const_mul _).sub (integrable_const _))
        (G.integrable_entropy i) ?_
      intro x
      change (Real.log p + 1) * G.F i x - p ≤ G.F i x * Real.log (G.F i x)
      have hgap := entropyGap_nonneg (G.rangeF i x).1 hp
      rw [entropyGap_eq (G.rangeF i x).1 hp] at hgap
      linarith
    rw [integral_sub ((G.integrable i).const_mul _) (integrable_const _), integral_const_mul,
      G.mass, integral_const, smul_eq_mul] at h
    rw [← Real.log_inv, inv_div]
    change Real.log p ≤ G.H i
    linarith
  · apply integral_nonpos
    intro x
    exact mul_nonpos_of_nonneg_of_nonpos (G.rangeF i x).1
      (Real.log_nonpos (G.rangeF i x).1 (G.rangeF i x).2)

/-- Initial mass of parents below the cutoff `2β`. -/
def sparseMass (j : ℤ) (β : ℝ) :=
  ∫ x, {z | G.F j z < 2 * β}.indicator (G.F j) x ∂G.ν

/-- Parent density integrated over low-density children in the other parents. -/
def lowMass (i j : ℤ) (β : ℝ) :=
  ∫ x, {z | G.F i z < β ∧ 2 * β ≤ G.F j z}.indicator (G.F j) x ∂G.ν

/-- At `β = δ / 96`, sparse parents have probability at most `1 / 16`. -/
theorem sparseMass_le (hδ : 0 < δ) (j : ℤ) :
    G.sparseMass j (δ / 96) ≤ 1 / 16 := by
  let _ : IsFiniteMeasure G.ν := G.finite
  let β := δ / 96
  let S := {z | G.F j z < 2 * β}
  have hS : MeasurableSet S := measurableSet_lt (G.measurable j) measurable_const
  have hβ : 0 < β := by unfold β; positivity
  calc
    _ ≤ ∫ _ : GridSpace, 2 * β ∂G.ν := by
      refine integral_mono ((G.integrable j).indicator hS) (integrable_const _) ?_
      intro x
      change S.indicator (G.F j) x ≤ 2 * β
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx]
        exact (show G.F j x < 2 * β from hx).le
      · rw [Set.indicator_of_notMem hx]
        positivity
    _ ≤ 3 / δ * (2 * β) := by
      rw [integral_const, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right G.volume (by positivity)
    _ = _ := by unfold β; field_simp; ring

theorem lowMass_nonneg (i j : ℤ) (β : ℝ) : 0 ≤ G.lowMass i j β := by
  apply integral_nonneg
  intro x
  exact Set.indicator_nonneg (fun z _ => (G.rangeF j z).1) x

/-- Integrating the parent estimate over both spatial coordinates and the grid
shift. The parent correction has zero integral by the nesting identity. -/
theorem lowMass_le {i j : ℤ} (hij : i ≤ j) (β : ℝ) :
    G.lowMass i j β ≤ 8 * (G.H i - G.H j) := by
  let S := {z | G.F i z < β ∧ 2 * β ≤ G.F j z}
  have hS : MeasurableSet S :=
    (measurableSet_lt (G.measurable i) measurable_const).inter
      (measurableSet_le measurable_const (G.measurable j))
  let A := fun x => G.F i x * Real.log (G.F i x) - G.F j x * Real.log (G.F j x)
  let B := fun x => (Real.log (G.F j x) + 1) * (G.F i x - G.F j x)
  have ha : Integrable A G.ν := (G.integrable_entropy i).sub (G.integrable_entropy j)
  have hb : Integrable B G.ν := G.correction_int i j hij
  calc
    _ ≤ ∫ x, 8 * (A x - B x) ∂G.ν := by
      refine integral_mono ((G.integrable j).indicator hS) ((ha.sub hb).const_mul _) ?_
      intro x
      change S.indicator (G.F j) x ≤ 8 * (A x - B x)
      rcases (G.rangeF j x).1.eq_or_lt with hz | hp
      · have hz' := G.zero_parent i j hij x hz.symm
        by_cases hx : x ∈ S <;> simp [hx, A, B, ← hz, hz']
      · have hq := (G.rangeF i x).1
        dsimp only [A, B]
        rw [← entropyGap_eq hq hp]
        by_cases hx : x ∈ S
        · rw [Set.indicator_of_mem hx]
          have hs : G.F i x < β ∧ 2 * β ≤ G.F j x := hx
          linarith [entropyGap_low hq hp (by linarith)]
        · rw [Set.indicator_of_notMem hx]
          exact mul_nonneg (by norm_num) (entropyGap_nonneg hq hp)
    _ = _ := by
      rw [integral_const_mul, integral_sub ha hb]
      unfold A B
      rw [G.correction_zero i j hij, sub_zero, integral_sub (G.integrable_entropy i)
        (G.integrable_entropy j)]
      rfl

theorem antitone : Antitone G.H := by
  intro i j hij
  linarith [G.lowMass_nonneg i j 0, G.lowMass_le hij 0]

/-- The probability bound furnished by displacements of density ≤ C / b,
with parent length 32 b. The first term bounds exits from the parent. -/
def passageBound (i j : ℤ) (C : ℝ) : ℝ :=
  1 / 16 + G.sparseMass j (δ / 96) + 32 * C * G.lowMass i j (δ / 96)

theorem passageBound_le {C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) {i j : ℤ} (hij : i ≤ j) :
    G.passageBound i j C ≤ 1 / 8 + 256 * C * (G.H i - G.H j) := by
  unfold passageBound
  linarith [G.sparseMass_le hδ j, mul_le_mul_of_nonneg_left (G.lowMass_le hij (δ / 96)) hC]

end GridProfile

/-- Starting point, displacement parameter, and the two independent shifts. -/
abbrev SampleSpace := (ℝ × ℝ) × ℝ × ℝ × ℝ

/-- The properties of one displacement at parent length `32 b`. Here `X`
and `Y` retain the shift and the two spatial coordinates at the origin and
endpoint respectively. The phase measures distance from the left boundary.
The domination hypothesis on arbitrary targets expresses the bound on
arrival density after integrating out the starting point in a parent. -/
structure DisplacementLaw {δ : ℝ} (G : GridProfile δ) (i j : ℤ)
    (b C : ℝ) (μ : Measure SampleSpace) (Q : SampleSpace → ℝ) where
  X : SampleSpace → GridSpace
  Y : SampleSpace → GridSpace
  phase : SampleSpace → ℝ
  displacement : SampleSpace → ℝ
  size : ∀ x, 0 ≤ displacement x ∧ displacement x ≤ 2 * b
  uniform : ∀ a : ℝ, 0 ≤ a → a ≤ 32 * b →
    μ.real {x | a ≤ phase x} = (32 * b - a) / (32 * b)
  same : ∀ x, phase x + displacement x < 32 * b → G.F j (X x) = G.F j (Y x)
  endpoint : ∀ x, Q x = G.F i (Y x)
  origin : ∀ T : Set ℝ, MeasurableSet T →
    μ.real {x | G.F j (X x) ∈ T} =
      ∫ z, {u | G.F j u ∈ T}.indicator (G.F j) z ∂G.ν
  domination : ∀ S : Set GridSpace, MeasurableSet S →
    μ.real {x | phase x + displacement x < 32 * b ∧ Y x ∈ S} ≤
      32 * C * ∫ z, S.indicator (G.F j) z ∂G.ν

/-- Separate the last sixteenth of each parent, then sparse parents,
then the low-density target in the remaining parents. -/
theorem DisplacementLaw.passage {δ : ℝ} {G : GridProfile δ} {i j : ℤ}
    {b C : ℝ} {μ : Measure SampleSpace} [IsProbabilityMeasure μ] {Q : SampleSpace → ℝ}
    (law : DisplacementLaw G i j b C μ Q) (hb : 0 < b) :
    μ.real {x | Q x < δ / 96} ≤ G.passageBound i j C := by
  let β := δ / 96
  let S := {z | G.F i z < β ∧ 2 * β ≤ G.F j z}
  let E := {x | 30 * b ≤ law.phase x}
  let P := {x | G.F j (law.X x) < 2 * β}
  let L := {x | law.phase x + law.displacement x < 32 * b ∧ law.Y x ∈ S}
  have hS : MeasurableSet S :=
    (measurableSet_lt (G.measurable i) measurable_const).inter
      (measurableSet_le measurable_const (G.measurable j))
  have hE : μ.real E = 1 / 16 := by
    unfold E
    rw [law.uniform _ (by positivity) (by linarith)]
    field_simp
    ring
  have hP : μ.real P = G.sparseMass j β := law.origin (Set.Iio (2 * β)) measurableSet_Iio
  have hL : μ.real L ≤ 32 * C * G.lowMass i j β := law.domination S hS
  have hsub : {x | Q x < δ / 96} ⊆ (E ∪ P) ∪ L := by
    intro x hx
    by_cases h : x ∈ E
    · exact Or.inl (Or.inl h)
    by_cases h' : x ∈ P
    · exact Or.inl (Or.inr h')
    have he : law.phase x < 30 * b := lt_of_not_ge h
    have hs : law.phase x + law.displacement x < 32 * b := by linarith [(law.size x).2]
    have hp : 2 * β ≤ G.F j (law.X x) := le_of_not_gt h'
    rw [law.same x hs] at hp
    have hq : Q x < β := hx
    rw [law.endpoint] at hq
    exact Or.inr ⟨hs, hq, hp⟩
  calc
    _ ≤ μ.real ((E ∪ P) ∪ L) := measureReal_mono hsub
    _ ≤ μ.real (E ∪ P) + μ.real L := measureReal_union_le _ _
    _ ≤ μ.real E + μ.real P + 32 * C * G.lowMass i j β :=
      add_le_add (measureReal_union_le E P) hL
    _ = _ := by rw [hE, hP]; rfl

/-- The two displacement laws use opposite scales. The product estimate
is the analytic input after averaging the grid shifts. -/
structure ScaleData {δ : ℝ} (C σ : ℝ) (G₁ G₂ : GridProfile δ) (j d : ℕ) where
  μ : Measure SampleSpace
  prob : IsProbabilityMeasure μ
  Q₁ : SampleSpace → ℝ
  Q₂ : SampleSpace → ℝ
  nonneg₁ : ∀ x, 0 ≤ Q₁ x
  nonneg₂ : ∀ x, 0 ≤ Q₂ x
  measurable₁ : Measurable Q₁
  measurable₂ : Measurable Q₂
  integrable : Integrable (fun x => Q₁ x * Q₂ x) μ
  smooth : (∫ x, Q₁ x * Q₂ x ∂μ) ≤ C * (((2 : ℝ) ^ d)⁻¹) ^ σ
  law₁ : DisplacementLaw G₁ ((j : ℤ) - d) ((j : ℤ) + 5) (2 ^ j) C μ Q₁
  law₂ : DisplacementLaw G₂ (-(j : ℤ) - d) (-(j : ℤ) + 5) ((2 ^ j)⁻¹) C μ Q₂

/-- The grids are fixed across all scales and fine mesh choices. -/
structure GridData (n : ℕ) (δ C σ : ℝ) where
  G₁ : GridProfile δ
  G₂ : GridProfile δ
  scales : ∀ j : ℕ, j < n → ∀ d : ℕ, 1 ≤ d → ScaleData C σ G₁ G₂ j d

/-- From random-grid input to a pair of entropy functions with a uniform
lower bound on the loss at every tested scale. -/
def GridData.toEntropyData {n : ℕ} {δ C σ : ℝ} (g : GridData n δ C σ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hC : 1 ≤ C) (hσ : 0 < σ) :
    EntropyData n δ (gridCost C σ) := by
  let d := Classical.choose (choose_mesh hδ hδ1 hC hσ)
  obtain ⟨hd, hw, hm⟩ := Classical.choose_spec (choose_mesh hδ hδ1 hC hσ)
  refine ⟨g.G₁.H, g.G₂.H, d, hd, hw, g.G₁.antitone, g.G₂.antitone,
    g.G₁.budget hδ, g.G₂.budget hδ, ?_⟩
  intro j hj
  let e := g.scales j hj d hd
  let _ : IsProbabilityMeasure e.μ := e.prob
  have hc : 0 ≤ C := by linarith
  have hij₁ : (j : ℤ) - d ≤ (j : ℤ) + 5 := by omega
  have hij₂ : -(j : ℤ) - d ≤ -(j : ℤ) + 5 := by omega
  have hloss := entropy_scale_loss (by positivity : 0 < δ / 96)
    e.nonneg₁ e.nonneg₂ e.measurable₁ e.measurable₂ e.integrable (e.smooth.trans hm)
    ((e.law₁.passage (by positivity)).trans (g.G₁.passageBound_le hδ hc hij₁))
    ((e.law₂.passage (by positivity)).trans (g.G₂.passageBound_le hδ hc hij₂))
  apply hloss.trans
  apply mul_le_mul_of_nonneg_right
  · rw [show 2 * (256 * C) = 512 * C by ring]
    exact le_max_left _ _
  · exact add_nonneg (sub_nonneg.mpr (g.G₁.antitone hij₁)) (sub_nonneg.mpr (g.G₂.antitone hij₂))

/-- The scale count under the grid and smoothing hypotheses. -/
theorem grid_bound {n : ℕ} {δ C σ : ℝ} (g : GridData n δ C σ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hC : 1 ≤ C) (hσ : 0 < σ) :
    (n : ℝ) ≤ 2 * gridCost C σ ^ 2 * (Real.log (3 / δ)) ^ 2 :=
  entropy_bound (gridCost_pos hC).le (g.toEntropyData hδ hδ1 hC hσ)

end HyperbolicCorners
