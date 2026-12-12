module

public import HyperbolicCorners.Extrema
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-! # From the entropy scale count to the upper bound -/
@[expose] public section
namespace HyperbolicCorners
open Set MeasureTheory Real

/-- The number of j with 0 ≤ j ≤ ⌊log₂ R⌋ − 5. -/
noncomputable def scaleCount (R : ℝ) : ℕ := ⌊log R / log 2⌋₊ - 4

theorem count_lower {R : ℝ} (hR : 10 ≤ log R) : log R ≤ 2 * (scaleCount R : ℝ) := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have ht := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  have hle : log R ≤ log R / log 2 := by
    apply (le_div_iff₀ h₂).mpr
    nlinarith
  have hnat : ⌊log R / log 2⌋₊ ≤ scaleCount R + 4 := by unfold scaleCount; omega
  have hn := (Nat.cast_le (α := ℝ)).mpr hnat
  push_cast at hn
  linarith [Nat.lt_floor_add_one (log R / log 2)]

/-- The factor 3 inside the entropy logarithm is absorbed by enlarging
the threshold and taking c = 1/(4K). -/
theorem density_inversion {K R δ : ℝ} (hK : 0 < K) (hR : 10 ≤ log R)
    (hL : 4*K * log 3 ≤ √(log R)) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hb : (scaleCount R : ℝ) ≤ 2*K^2 * log (3/δ)^2) :
    δ ≤ exp (-(1/(4*K)) * √(log R)) := by
  have he : 0 ≤ log (3/δ) :=
    log_nonneg ((one_le_div hδ).mpr (by linarith))
  have hx : √(log R) ≤ 2*K * log (3/δ) := by
    apply (sqrt_le_left (by positivity)).mpr
    nlinarith [count_lower hR]
  rw [Real.log_div (by norm_num) hδ.ne'] at hx
  rw [← log_le_iff_le_exp hδ]
  field_simp
  linarith

theorem upper_of_scales {K : ℝ} (hK : 0 < K)
    (hb : ∀ {R : ℝ}, 1 ≤ R → ∀ A : Set (ℝ × ℝ), IsCompact A → A ⊆ Icc 0 R ×ˢ Icc 0 R →
      CornerFree A → 0 < volume.real A →
      (scaleCount R : ℝ) ≤ 2 * K ^ 2 * (log (3 / (volume.real A / R ^ 2))) ^ 2) :
    ∃ c R₀ : ℝ, 0 < c ∧ ∀ R : ℝ, R₀ ≤ R → M R ≤ R ^ 2 * exp (-c * √(log R)) := by
  refine ⟨1/(4*K),exp (max 10 ((4*K*log 3)^2)),by positivity,?_⟩
  intro R hR
  have hr : 0 < R := lt_of_lt_of_le (exp_pos _) hR
  have ht := (le_log_iff_exp_le hr).mpr hR
  have hu : 10 ≤ log R := (le_max_left ..).trans ht
  have hv : 4*K*log 3 ≤ √(log R) := le_sqrt_of_sq_le ((le_max_right ..).trans ht)
  have h1 : 1 ≤ R := by linarith [log_le_sub_one_of_pos hr]
  apply M_le_of_compact (by positivity)
  intro A hA hs hf hpos
  have hd : volume.real A / R^2 ≤ 1 := (div_le_one (by positivity)).mpr (area_le_square hr.le hs)
  rw [mul_comm, ← div_le_iff₀ (sq_pos_of_pos hr)]
  exact density_inversion hK hu hv (by positivity) hd (hb h1 A hA hs hf hpos)

end HyperbolicCorners
