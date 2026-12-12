module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Summing the smoothing errors of the dyadic shells

The multiplier estimate in Section 4 contributes a factor
`min 1 (ε * 2^j)` to the bound for shell `j`. We sum the resulting
series by induction on the number of shells, doubling `ε` until it
reaches `1/2`. This avoids rounding a real logarithm.
-/

@[expose] public section

namespace HyperbolicCorners
open Finset Filter

private theorem finite_dyadic_sum {σ r a K : ℝ} (hσ : 0 < σ) (hs : σ < 1)
    (hr : 0 < r) (hr' : r < 1) (hrσ : r * (2 : ℝ) ^ σ = 1)
    (ha : 0 < a) (ha' : (2 * r - 1) * a = 1)
    (hK : (1-r)⁻¹ + a ≤ K * r) (n : ℕ) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    (∑ j ∈ range n, min 1 (ε * 2 ^ j) * r ^ j) + a * ε ≤ K * ε ^ σ := by
  have hK0 : 0 < K := pos_of_mul_pos_left
    (lt_of_lt_of_le (add_pos (inv_pos.mpr (sub_pos.mpr hr')) ha) hK) hr.le
  have hpow : r = (2⁻¹ : ℝ) ^ σ := by
    rw [Real.inv_rpow (by norm_num)]
    exact eq_inv_of_mul_eq_one_left hrσ
  induction n generalizing ε with
  | zero =>
    simp only [range_zero, sum_empty, zero_add]
    have hεσ : ε ≤ ε ^ σ := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hε hε' hs.le
    have hak : a ≤ K := by
      linarith [inv_pos.mpr (sub_pos.mpr hr'), mul_lt_of_lt_one_right hK0 hr']
    exact mul_le_mul hak hεσ hε.le hK0.le
  | succ n ih =>
    by_cases h : 1 ≤ 2 * ε
    · have hεσ : r ≤ ε ^ σ := hpow.le.trans
        (Real.rpow_le_rpow (by norm_num) (by linarith : 2⁻¹ ≤ ε) hσ.le)
      have hsum : (∑ j ∈ range (n+1), min 1 (ε * 2 ^ j) * r ^ j) ≤ (1-r)⁻¹ := by
        calc
          _ ≤ ∑ j ∈ range (n+1), r ^ j := by
            exact sum_le_sum fun _ _ => mul_le_of_le_one_left (by positivity) (min_le_left _ _)
          _ ≤ ∑' j : ℕ, r ^ j := (summable_geometric_of_lt_one hr.le hr').sum_le_tsum _
            (by intros; positivity)
          _ = _ := tsum_geometric_of_lt_one hr.le hr'
      exact (add_le_add hsum (mul_le_of_le_one_right ha.le hε')).trans
        (hK.trans (mul_le_mul_of_nonneg_left hεσ hK0.le))
    · have hi := mul_le_mul_of_nonneg_left (ih (ε := 2 * ε) (by positivity) (le_of_not_ge h)) hr.le
      rw [Real.mul_rpow (by norm_num) hε.le] at hi
      have heq : r * (K * (2 ^ σ * ε ^ σ)) = K * ε ^ σ := by
        calc
          _ = (r * 2 ^ σ) * (K * ε ^ σ) := by ring
          _ = _ := by rw [hrσ, one_mul]
      rw [heq, mul_add] at hi
      rw [sum_range_succ', pow_zero, pow_zero, mul_one, mul_one, min_eq_right hε']
      have hshift :
          (∑ j ∈ range n, min 1 (ε * 2 ^ (j+1)) * r ^ (j+1)) =
          r * (∑ j ∈ range n, min 1 (2 * ε * 2 ^ j) * r ^ j) := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [pow_succ, pow_succ, show ε * (2 ^ j * 2) = 2 * ε * 2 ^ j by ring]
        ring
      rw [hshift]
      linarith [congrArg (fun u => u * ε) ha']

/-- The dyadic smoothing errors are summable with a constant uniform
over all positive smoothing radii up to one. In particular this applies
to the paper's shell exponent `σ = 1/64`. -/
theorem dyadic_smoothing_sum {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      Summable (fun j : ℕ => min 1 (ε * 2 ^ j) * ((2 : ℝ) ^ j) ^ (-σ)) ∧
      (∑' j : ℕ, min 1 (ε * 2 ^ j) * ((2 : ℝ) ^ j) ^ (-σ)) ≤ K * ε ^ σ := by
  let r := ((2 : ℝ) ^ σ)⁻¹
  let a := (2 * r - 1)⁻¹
  let K := ((1 - r)⁻¹ + a) / r
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hσ)
  have hrσ : r * (2 : ℝ) ^ σ = 1 := inv_mul_cancel₀ (by positivity)
  have hr2 : 0 < 2 * r - 1 := by
    have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hσ'
    rw [Real.rpow_one] at h
    linarith [mul_lt_mul_of_pos_left h hr]
  have ha : 0 < a := inv_pos.mpr hr2
  have ha' : (2 * r - 1) * a = 1 := mul_inv_cancel₀ hr2.ne'
  have hK : (1-r)⁻¹ + a ≤ K * r := (div_mul_cancel₀ _ hr.ne').symm.le
  have hK0 : 0 < K := div_pos (add_pos (inv_pos.mpr (sub_pos.mpr hr')) ha) hr
  refine ⟨K, hK0, ?_⟩
  intro ε hε hε'
  have term (j : ℕ) : ((2 : ℝ) ^ j) ^ (-σ) = r ^ j := by
    rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num),
      Real.rpow_neg (by norm_num)]
  simp_rw [term]
  have hs : Summable (fun j : ℕ => min 1 (ε * 2 ^ j) * r ^ j) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun _ => mul_le_of_le_one_left (by positivity) (min_le_left _ _))
      (summable_geometric_of_lt_one hr.le hr')
  refine ⟨hs, le_of_tendsto hs.tendsto_sum_tsum_nat (Eventually.of_forall fun n => ?_)⟩
  exact (le_add_of_nonneg_right (mul_nonneg ha.le hε.le)).trans
    (finite_dyadic_sum hσ hσ' hr hr' hrσ ha ha' hK n hε hε')

/-- A low-frequency error and a dyadic sequence of errors in any complete
normed additive group. The estimate uses the exponent `1/64` of Section 4.
For the local inequality the intended norm is the output `L²` norm, and
`C` includes the product of the two input norms. -/
theorem smoothing_of_shell_bounds {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] :
    ∃ K : ℝ, 0 < K ∧ ∀ ε C : ℝ, 0 < ε → ε ≤ 1 → 0 ≤ C →
      ∀ (low : E) (shell : ℕ → E), ‖low‖ ≤ C * ε →
      (∀ j, ‖shell j‖ ≤ C * (min 1 (ε * 2 ^ j) * ((2 : ℝ) ^ j) ^ (-(1/64 : ℝ)))) →
        Summable shell ∧ ‖low + ∑' j, shell j‖ ≤ K * C * ε ^ (1/64 : ℝ) := by
  obtain ⟨K, hK, h⟩ :=
    dyadic_smoothing_sum (σ := 1/64) (by norm_num) (by norm_num)
  refine ⟨1 + K, by positivity, ?_⟩
  intro ε C hε hε' hC low shell hl hs
  obtain ⟨hsum, hb⟩ := h ε hε hε'
  have hg := hsum.mul_left C
  have hn := Summable.of_nonneg_of_le (fun j => norm_nonneg (shell j)) hs hg
  refine ⟨hn.of_norm, ?_⟩
  have hd := (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hs hg)
  rw [tsum_mul_left] at hd
  have hεσ : ε ≤ ε ^ (1/64 : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hε hε' (by norm_num : (1/64 : ℝ) ≤ 1)
  apply (norm_add_le _ _).trans
  apply (add_le_add (hl.trans (mul_le_mul_of_nonneg_left hεσ hC))
    (hd.trans (mul_le_mul_of_nonneg_left hb hC))).trans_eq
  ring

end HyperbolicCorners
