module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic.GCongr
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Comparing rows of the rescaled multiplier

This file treats the real phase in the last subsection of Section 4.
The shifts are written as `A = a / N`, `B = b / N`. Thus the original
shift size is `|N * A| + |N * B|`. The same exceptional interval works
for every admissible column. The estimates here concern phase derivatives.
-/

@[expose] public section

noncomputable section

namespace HyperbolicCorners.Fourier
open Real Set

/-- Range of each of the four normalized frequency coordinates. -/
def window : Set ℝ := Icc (1 / 8) 2

/-- Phase of the normalized kernel. -/
def phase (N A B x y : ℝ) : ℝ :=
  2 * N * (√(x * y) - √((x - A) * (y - B)))

/-- Difference of phases at two rows, factored to exhibit the dependence on the column. -/
def rowPhase (N A B x x' y : ℝ) : ℝ :=
  2 * N * ((√x - √x') * √y - (√(x-A) - √(x'-A)) * √(y-B))

/-- The factor denoted by P in the paper. -/
def rootSum (x x' : ℝ) : ℝ := √x + √x'

def rowDerivative (N A B x x' y : ℝ) : ℝ :=
  N * (x - x') * (1 / (rootSum x x' * √y) -
    1 / (rootSum (x - A) (x' - A) * √(y - B)))

def rowCurvature (N A B x x' y : ℝ) : ℝ :=
  N * (x - x') / 2 * (1 / (rootSum (x - A) (x' - A) * √(y - B) ^ 3) -
    1 / (rootSum x x' * √y ^ 3))

variable {N A B x x' y ρ : ℝ}

private lemma pos (hx : x ∈ window) : 0 < x :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 8) hx.1

private lemma root_bounds (hx : x ∈ window) : 1 / 4 ≤ √x ∧ √x ≤ 2 :=
  ⟨le_sqrt_of_sq_le (by linarith [hx.1]), sqrt_le_iff.mpr ⟨by norm_num, by linarith [hx.2]⟩⟩

private lemma sum_bounds (hx : x ∈ window) (hx' : x' ∈ window) :
    1 / 2 ≤ rootSum x x' ∧ rootSum x x' ≤ 4 := by
  unfold rootSum
  constructor <;> linarith [(root_bounds hx).1, (root_bounds hx').1, (root_bounds hx).2,
    (root_bounds hx').2]

private lemma sum_pos (hx : x ∈ window) (hx' : x' ∈ window) : 0 < rootSum x x' :=
  lt_of_lt_of_le (by norm_num) (sum_bounds hx hx').1

private lemma root_sub (hx : x ∈ window) (hx' : x' ∈ window) :
    √x - √x' = (x - x') / rootSum x x' := by
  apply (eq_div_iff (sum_pos hx hx').ne').mpr
  unfold rootSum
  nlinarith only [sq_sqrt (pos hx).le, sq_sqrt (pos hx').le]

theorem rowPhase_eq (N B y : ℝ) (hx : x ∈ window) (hx' : x' ∈ window)
    (hu : x - A ∈ window) (hu' : x' - A ∈ window) :
    rowPhase N A B x x' y = phase N A B x y - phase N A B x' y := by
  unfold rowPhase phase
  rw [sqrt_mul (pos hx).le, sqrt_mul (pos hx').le, sqrt_mul (pos hu).le,
    sqrt_mul (pos hu').le]
  ring

theorem rowPhase_hasDerivAt (N : ℝ) (hx : x ∈ window) (hx' : x' ∈ window)
    (hu : x - A ∈ window) (hu' : x' - A ∈ window)
    (hy : y ∈ window) (hv : y - B ∈ window) :
    HasDerivAt (rowPhase N A B x x') (rowDerivative N A B x x' y) y := by
  have du := hasDerivAt_sqrt (pos hy).ne'
  have dshift : HasDerivAt (fun z : ℝ => z - B) 1 y := (hasDerivAt_id' y).sub_const B
  have dv := dshift.sqrt (pos hv).ne'
  convert ((du.const_mul (√x - √x')).sub
    (dv.const_mul (√(x-A) - √(x'-A)))).const_mul (2 * N) using 1
  · rfl
  unfold rowDerivative
  rw [root_sub hx hx', root_sub hu hu', sub_sub_sub_cancel_right]
  have hp := sum_pos hx hx'
  have hq := sum_pos hu hu'
  have h1 := sqrt_pos.2 (pos hy)
  have h2 := sqrt_pos.2 (pos hv)
  field_simp

theorem rowDerivative_hasDerivAt (N : ℝ) (hx : x ∈ window) (hx' : x' ∈ window)
    (hu : x - A ∈ window) (hu' : x' - A ∈ window)
    (hy : y ∈ window) (hv : y - B ∈ window) :
    HasDerivAt (rowDerivative N A B x x') (rowCurvature N A B x x' y) y := by
  have hp := sum_pos hx hx'
  have hq := sum_pos hu hu'
  have h1 := sqrt_pos.2 (pos hy)
  have h2 := sqrt_pos.2 (pos hv)
  have du := hasDerivAt_sqrt (pos hy).ne'
  have dshift : HasDerivAt (fun z : ℝ => z - B) 1 y := (hasDerivAt_id' y).sub_const B
  have dv := dshift.sqrt (pos hv).ne'
  have dp := (du.const_mul (rootSum x x')).inv (mul_pos hp h1).ne'
  have dq := (dv.const_mul (rootSum (x - A) (x' - A))).inv (mul_pos hq h2).ne'
  unfold rowDerivative
  simp only [one_div]
  convert (dp.sub dq).const_mul (N * (x - x')) using 1
  unfold rowCurvature
  field_simp
  ring

private lemma inv_sum_bounds (hx : x ∈ window) (hx' : x' ∈ window) :
    1 / 4 ≤ 1 / rootSum x x' ∧ 1 / rootSum x x' ≤ 2 := by
  exact ⟨(le_div_iff₀ (sum_pos hx hx')).mpr (by linarith [(sum_bounds hx hx').2]),
    (div_le_iff₀ (sum_pos hx hx')).mpr (by linarith [(sum_bounds hx hx').1])⟩

/-- Both square roots move in the same direction when the rows are translated by A. -/
theorem sum_displacement (hx : x ∈ window) (hx' : x' ∈ window)
    (hu : x - A ∈ window) (hu' : x' - A ∈ window) :
    |A| / 2 ≤ |rootSum x x' - rootSum (x - A) (x' - A)| ∧
    |rootSum x x' - rootSum (x - A) (x' - A)| ≤ 4 * |A| := by
  let d := 1 / rootSum x (x - A) + 1 / rootSum x' (x' - A)
  have dl : 1 / 2 ≤ d := by
    unfold d
    linarith [(inv_sum_bounds hx hu).1, (inv_sum_bounds hx' hu').1]
  have dr : d ≤ 4 := add_le_add (inv_sum_bounds hx hu).2 (inv_sum_bounds hx' hu').2 |>.trans
    (by norm_num)
  have eq : rootSum x x' - rootSum (x - A) (x' - A) = A * d := by
    calc
      _ = (√x - √(x-A)) + (√x' - √(x'-A)) := by unfold rootSum; ring
      _ = _ := by rw [root_sub hx hu, root_sub hx' hu']; unfold d; ring
  rw [eq, abs_mul, abs_of_nonneg (by linarith : 0 ≤ d)]
  constructor
  · linarith [mul_le_mul_of_nonneg_left dl (abs_nonneg A)]
  · linarith [mul_le_mul_of_nonneg_left dr (abs_nonneg A)]

/-- Multiplication by a bounded positive denominator leaves a single affine
function of y. This is the rationalization in the paper. -/
theorem rationalize {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hy : y ∈ window) (hv : y - B ∈ window) :
    |1 / (p * √y) - 1 / (q * √(y-B))| *
        ((p * √y) * (q * √(y-B)) * (p * √y + q * √(y-B))) =
      |(q^2 - p^2) * y - B * q^2| := by
  have h1 := sqrt_pos.2 (pos hy)
  have h2 := sqrt_pos.2 (pos hv)
  have hd : 0 < (p * √y) * (q * √(y-B)) * (p * √y + q * √(y-B)) := by positivity
  rw [← abs_of_pos hd, ← abs_mul]
  congr 1
  calc
    _ = q^2 * √(y-B)^2 - p^2 * √y^2 := by field_simp; ring
    _ = _ := by rw [sq_sqrt (pos hy).le, sq_sqrt (pos hv).le]; ring

/-- Away from one interval the affine expression controls both coefficients.
When the slope is zero the estimate holds everywhere. -/
theorem affine_sublevel {m k : ℝ} (hr : 0 < ρ) (hr' : ρ ≤ 1) (hy : y ∈ window)
    (hm : |A| / 2 ≤ |m|) (hk : |B| / 4 ≤ |k|) (hfar : ρ ≤ |y - k / m|) :
    ρ * (|A| + |B|) ≤ 14 * |m * y - k| := by
  have hm' : ρ * |m| ≤ |m * y - k| := by
    by_cases hz : m = 0
    · simp [hz]
    calc
      _ ≤ |y - k / m| * |m| := mul_le_mul_of_nonneg_right hfar (abs_nonneg _)
      _ = _ := by rw [← abs_mul, sub_mul, div_mul_cancel₀ k hz, mul_comm y m]
  have hy' : |m * y| ≤ |m| * 2 := by
    rw [abs_mul, abs_of_pos (pos hy)]
    exact mul_le_mul_of_nonneg_left hy.2 (abs_nonneg _)
  have hk' : |k| ≤ |m| * 2 + |m * y - k| := by
    calc
      _ = |m * y + (k - m * y)| := by rw [add_sub_cancel]
      _ ≤ |m * y| + |k - m * y| := abs_add_le _ _
      _ ≤ _ := by rw [abs_sub_comm k]; exact add_le_add_left hy' _
  have aux : |A| + |B| ≤ 10 * |m| + 4 * |m * y - k| := by linarith
  linarith only [mul_le_mul_of_nonneg_left aux hr.le, hm',
    mul_le_mul_of_nonneg_right hr' (abs_nonneg (m * y - k))]

private lemma denom_bound {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hp' : p ≤ 4) (hq' : q ≤ 4) (hy : y ∈ window) (hv : y - B ∈ window) :
    p * √y * (q * √(y-B)) * (p * √y + q * √(y-B)) ≤ 1024 := by
  have huv := (root_bounds hy).2
  have hvv := (root_bounds hv).2
  calc
    _ ≤ 4 * (2:ℝ) * (4 * 2) * (4 * 2 + 4 * 2) := by gcongr
    _ = _ := by norm_num

private lemma slope_bound (hx : x ∈ window) (hx' : x' ∈ window)
    (hu : x - A ∈ window) (hu' : x' - A ∈ window) :
    |A| / 2 ≤ |rootSum (x - A) (x' - A)^2 - rootSum x x'^2| := by
  let p := rootSum x x'
  let q := rootSum (x - A) (x' - A)
  change |A| / 2 ≤ |q^2 - p^2|
  have h : 1 ≤ q + p := by
    unfold q p
    linarith [(sum_bounds hx hx').1, (sum_bounds hu hu').1]
  rw [show q^2 - p^2 = (q - p) * (q + p) by ring, abs_mul, abs_sub_comm q,
    abs_of_nonneg (by linarith : 0 ≤ q + p)]
  exact (sum_displacement hx hx' hu hu').1.trans (le_mul_of_one_le_right (abs_nonneg _) h)

private lemma intercept_bound (B : ℝ) (hu : x - A ∈ window) (hu' : x' - A ∈ window) :
    |B| / 4 ≤ |B * rootSum (x - A) (x' - A)^2| := by
  rw [abs_mul, abs_of_nonneg (sq_nonneg (rootSum (x - A) (x' - A)))]
  have h : 1 / 4 ≤ rootSum (x - A) (x' - A)^2 := by nlinarith [(sum_bounds hu hu').1]
  linarith only [mul_le_mul_of_nonneg_left h (abs_nonneg B)]

/-- One exceptional interval of length 2ρ suffices, even if the rows coincide
or exactly one of the shifts vanishes. -/
theorem derivative_sublevel (N B : ℝ) (hr : 0 < ρ) (hr' : ρ ≤ 1) (hx : x ∈ window)
    (hx' : x' ∈ window) (hu : x - A ∈ window) (hu' : x' - A ∈ window) :
    ∃ c : ℝ, ∀ y : ℝ, y ∈ window → y - B ∈ window → ρ ≤ |y - c| →
      ρ * (|N * A| + |N * B|) * |x - x'| ≤ 14336 * |rowDerivative N A B x x' y| := by
  let p := rootSum x x'
  let q := rootSum (x - A) (x' - A)
  refine ⟨B * q^2 / (q^2 - p^2), ?_⟩
  intro y hy hv hfar
  have hp := sum_pos hx hx'
  have hq := sum_pos hu hu'
  have ha := affine_sublevel hr hr' hy (slope_bound hx hx' hu hu')
    (intercept_bound B hu hu') hfar
  rw [← rationalize hp hq hy hv] at ha
  have hd := denom_bound hp hq (sum_bounds hx hx').2 (sum_bounds hu hu').2 hy hv
  let d := 1 / (p * √y) - 1 / (q * √(y-B))
  have hd' : ρ * (|A| + |B|) ≤ 14336 * |d| := by
    linarith only [ha, mul_le_mul_of_nonneg_left hd (abs_nonneg d)]
  unfold rowDerivative
  rw [abs_mul N A, abs_mul N B, abs_mul, abs_mul N (x-x')]
  linarith only [mul_le_mul_of_nonneg_right hd' (mul_nonneg (abs_nonneg N) (abs_nonneg (x-x')))]

private lemma cube_displacement (hy : y ∈ window) (hv : y - B ∈ window) :
    |√y ^ 3 - √(y-B) ^ 3| ≤ 24 * |B| := by
  have hs : |√y - √(y-B)| ≤ 2 * |B| := by
    rw [root_sub hy hv, sub_sub_cancel, abs_div, abs_of_pos (sum_pos hy hv)]
    apply (div_le_iff₀ (sum_pos hy hv)).mpr
    linarith only [mul_le_mul_of_nonneg_left (sum_bounds hy hv).1 (abs_nonneg B)]
  have h1 := (root_bounds hy).2
  have h2 := (root_bounds hv).2
  have ht : √y^2 + √y * √(y-B) + √(y-B)^2 ≤ 12 := by
    calc
      _ ≤ (2:ℝ)^2 + 2 * 2 + 2^2 := by gcongr
      _ = _ := by norm_num
  rw [show √y ^ 3 - √(y-B) ^ 3 =
    (√y - √(y-B)) * (√y^2 + √y * √(y-B) + √(y-B)^2) by ring, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ √y^2 + √y * √(y-B) + √(y-B)^2)]
  calc
    _ ≤ 2 * |B| * 12 := mul_le_mul hs ht (by positivity) (by positivity)
    _ = _ := by ring

private lemma cubic_diff {p q : ℝ} (hp : 1 / 2 ≤ p) (hq : 1 / 2 ≤ q) (hq' : q ≤ 4)
    (hd : |p - q| ≤ 4 * |A|) (hy : y ∈ window) (hv : y - B ∈ window) :
    |1 / (q * √(y-B)^3) - 1 / (p * √y^3)| ≤ 1572864 * (|A| + |B|) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hu0 := sqrt_pos.2 (pos hy)
  have hv0 := sqrt_pos.2 (pos hv)
  have hu1 := (root_bounds hy).1
  have hv1 := (root_bounds hv).1
  have hu2 := (root_bounds hy).2
  have hd' : 1 / 16384 ≤ p * √y^3 * (q * √(y-B)^3) := by
    calc
      _ = (1/2:ℝ) * (1/4)^3 * (1/2 * (1/4)^3) := by norm_num
      _ ≤ _ := by gcongr
  let d := 1 / (q * √(y-B)^3) - 1 / (p * √y^3)
  have hprod : 1 / 16384 * |d| ≤ |p * √y^3 - q * √(y-B)^3| := by
    refine (mul_le_mul_of_nonneg_right hd' (abs_nonneg d)).trans_eq ?_
    rw [← abs_of_pos (by positivity : 0 < p * √y^3 * (q * √(y-B)^3)), ← abs_mul]
    unfold d
    congr 1
    field_simp
  have hsum : |p * √y^3 - q * √(y-B)^3| ≤ 32 * |A| + 96 * |B| := by
    rw [show p * √y^3 - q * √(y-B)^3 =
      (p-q) * √y^3 + q * (√y^3 - √(y-B)^3) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul q, abs_of_pos hq0, abs_of_pos (pow_pos hu0 3)]
    have hc := cube_displacement hy hv
    calc
      _ ≤ 4 * |A| * 2^3 + 4 * (24 * |B|) := by gcongr
      _ = _ := by ring
  linarith only [hprod, hsum, abs_nonneg A]

/-- A direct difference-of-cubes estimate gives the curvature bound without
differentiating in the shift parameters. -/
theorem curvature_le (N : ℝ) (hx : x ∈ window)
    (hx' : x' ∈ window) (hu : x - A ∈ window) (hu' : x' - A ∈ window)
    (hy : y ∈ window) (hv : y - B ∈ window) :
    |rowCurvature N A B x x' y| ≤ 786432 * (|N * A| + |N * B|) * |x - x'| := by
  have hd := cubic_diff (sum_bounds hx hx').1 (sum_bounds hu hu').1
    (sum_bounds hu hu').2 (sum_displacement hx hx' hu hu').2 hy hv
  unfold rowCurvature
  rw [abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_mul N A, abs_mul N B]
  linarith only [mul_le_mul_of_nonneg_right hd (mul_nonneg (abs_nonneg N) (abs_nonneg (x-x')))]

/-- For all row pairs in the rescaled rectangle the row phase has the stated
derivatives. Its curvature is controlled everywhere. Its first derivative
satisfies a quantitative lower bound outside a single open interval. -/
theorem row_estimates (N B : ℝ) (hr : 0 < ρ) (hr' : ρ ≤ 1) (hx : x ∈ window)
    (hx' : x' ∈ window) (hu : x - A ∈ window) (hu' : x' - A ∈ window) :
    ∃ c : ℝ, ∀ y : ℝ, y ∈ window → y - B ∈ window →
      HasDerivAt (rowPhase N A B x x') (rowDerivative N A B x x' y) y ∧
      HasDerivAt (rowDerivative N A B x x') (rowCurvature N A B x x' y) y ∧
      |rowCurvature N A B x x' y| ≤ 786432 * (|N * A| + |N * B|) * |x - x'| ∧
      (ρ ≤ |y - c| →
        ρ * (|N * A| + |N * B|) * |x - x'| ≤ 14336 * |rowDerivative N A B x x' y|) := by
  obtain ⟨c, h⟩ := derivative_sublevel N B hr hr' hx hx' hu hu'
  exact ⟨c, fun y hy hv =>
    ⟨rowPhase_hasDerivAt N hx hx' hu hu' hy hv, rowDerivative_hasDerivAt N hx hx' hu hu' hy hv,
      curvature_le N hx hx' hu hu' hy hv, h y hy hv⟩⟩

end HyperbolicCorners.Fourier
