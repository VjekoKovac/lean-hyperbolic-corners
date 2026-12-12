module

public import HyperbolicCorners.Auto.Supply
public import HyperbolicCorners.Auto.FromGraph

/-! # Optimizing the graph construction
Take Q = exp(√log R) and J = ⌈√log R / 2⌉. For large R the cost of the
five terminal vertices is at most 1125 √log R on the logarithmic scale.
-/
@[expose] public section
namespace HyperbolicCorners
open Real

theorem lower_bound :
    ∃ C R₀ : ℝ, 0 < C ∧ ∀ R : ℝ, R₀ ≤ R →
      R ^ 2 * exp (-C * √(log R)) ≤ M R := by
  obtain ⟨a,T,ha,hgraph⟩ := Shear.graph_lemma
  let C := 1125 + 4 * |log (a/10)|
  let L₀ := max 1 (max 2 T)
  refine ⟨C,exp (L₀ ^ 2),by unfold C; positivity,?_⟩
  intro R hR
  have hr : 0 < R := lt_of_lt_of_le (exp_pos _) hR
  let L := √(log R)
  let J := ⌈L / 2⌉₊
  have hL : L₀ ≤ L := le_sqrt_of_sq_le ((le_log_iff_exp_le hr).mpr hR)
  have hl : 1 ≤ L := (le_max_left ..).trans hL
  have hq : max 2 T ≤ exp L :=
    ((le_max_right ..).trans hL).trans (by linarith [add_one_le_exp L])
  have hL2 : L ^ 2 = log R :=
    sq_sqrt ((sq_nonneg L₀).trans ((le_log_iff_exp_le hr).mpr hR))
  have hJ : L ≤ 2 * (J:ℝ) := by
    have := Nat.le_ceil (L / 2)
    change L / 2 ≤ (J:ℝ) at this
    linarith
  have hJ' : (↑(2 * J + 1) : ℝ) ≤ 4 * L := by
    have h : (J:ℝ) < L / 2 + 1 := Nat.ceil_lt_add_one (by linarith)
    push_cast
    linarith
  have hrj : R ≤ exp L ^ (2*J) := by
    rw [← exp_nat_mul, ← log_le_iff_le_exp hr, ← hL2]
    push_cast
    nlinarith
  apply le_trans _ (lower_of_graph ((le_max_left ..).trans hq) hr.le hrj ha
    (hgraph _ ((le_max_right ..).trans hq)))
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg R)
  rw [← Real.le_log_iff_exp_le (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_exp]
  change -C * L ≤ _
  have hx := mul_le_mul_of_nonneg_right hJ' (abs_nonneg (log (a / 10)))
  have hy := mul_le_mul_of_nonneg_left (neg_abs_le (log (a/10))) (Nat.cast_nonneg (α := ℝ) (2*J+1))
  unfold C
  norm_num only [Nat.cast_ofNat]
  linarith

end HyperbolicCorners
