module

public import HyperbolicCorners.Auto.GridProfile
public import HyperbolicCorners.Auto.Displacement

/-! # The passage estimates integrated over the grid profile

The other coordinate and shift are kept fixed during the calculation on each line.
We then integrate in these two variables with the normalization of the profile.
-/

@[expose] public section
noncomputable section
namespace HyperbolicCorners.RandomGrid.LineFamily
open MeasureTheory Set
open scoped ENNReal

variable {R δ : ℝ} {N : ℤ} (D : LineFamily R δ N)

/-- The target integral of the parent average is unchanged if the spatial
variable is restricted to the expanded interval. -/
private theorem target_slice (j : ℤ) (z : ℝ × ℝ) {S : Set GridSpace} (hS : MeasurableSet S) :
    (∫ y in {y | (y,z.1,z.2) ∈ S}, avg (mesh N j) z.1 (fun t => D.f (z.2,t)) y) =
      ∫ y in expanded R, S.indicator (D.F j) (y,z) := by
  let T := {y | (y,z.1,z.2) ∈ S}
  have hT : MeasurableSet T := (measurable_id.prodMk measurable_const) hS
  have he (y : ℝ) : S.indicator (D.F j) (y,z) =
      T.indicator (avg (mesh N j) z.1 (fun t => D.f (z.2,t))) y := by
    by_cases h : (y,z) ∈ S
    · rw [indicator_of_mem h, indicator_of_mem (show y ∈ T from h)]
      rfl
    · rw [indicator_of_notMem h, indicator_of_notMem (show y ∉ T from h)]
  simp_rw [he]
  rw [← integral_indicator hT, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro y hy
  exact indicator_apply_eq_zero.mpr (fun _ =>
    avg_support (mesh_pos _ _) (D.mesh_le j) (D.support z.2) z.1 y hy)

/-- Before displacement, the distribution of the density of the starting
parent can equally be evaluated against the parent average itself. -/
theorem origin (j : ℤ) (T : Set ℝ) (hT : MeasurableSet T) :
    (∫ z, (∫ x, {x | D.F j (x,z.1,z.2) ∈ T}.indicator (fun x => D.f (z.2,x)) x) ∂D.ρ) =
      ∫ z, {z | D.F j z ∈ T}.indicator (D.F j) z ∂D.ν := by
  let _ := D.finite
  let S := {z | D.F j z ∈ T}
  have hS : MeasurableSet S := (D.measurable_F j) hT
  rw [ν, integral_prod_symm _ ((D.F_int j).indicator hS)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [← D.target_slice j z hS]
  let U := {x | (x,z.1,z.2) ∈ S}
  have hU : MeasurableSet U := (measurable_id.prodMk measurable_const) hS
  have hp := mesh_pos N j
  have e (x : ℝ) (y : ℝ) (h : y ∈ cell (mesh N j) z.1 x) : y ∈ U ↔ x ∈ U := by
    change avg (mesh N j) z.1 (fun t => D.f (z.2,t)) y ∈ T ↔
      avg (mesh N j) z.1 (fun t => D.f (z.2,t)) x ∈ T
    rw [avg_constant hp h]
  have h := (line_target_mass hp z.1 (D.slice_integrable z.2) hU).2
  apply mul_left_cancel₀ hp.ne'
  rw [← h, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change mesh N j * U.indicator (fun x => D.f (z.2,x)) x =
    D.f (z.2,x) * volume.real (cell (mesh N j) z.1 x ∩ U)
  by_cases hx : x ∈ U
  · have hs : cell (mesh N j) z.1 x ⊆ U := fun y hy => (e x y hy).mpr hx
    rw [indicator_of_mem hx, inter_eq_left.mpr hs, cell_volume hp, mul_comm]
  · have hs : Disjoint (cell (mesh N j) z.1 x) U :=
      disjoint_left.mpr fun y hy hu => hx ((e x y hy).mp hu)
    rw [indicator_of_notMem hx, disjoint_iff_inter_eq_empty.mp hs, measureReal_empty, mul_zero,
      mul_zero]

/-- At parent length `32 b` a displacement with density at most `C / b`
places at most `32 C` times the integrated parent mass in any measurable target,
when only arrivals staying in the same parent are counted. -/
theorem domination {b C : ℝ} {j : ℤ} (hb : 0 < b) (hC : 0 ≤ C) (hm : mesh N j = 32*b)
    {μ : Measure ℝ} {d : ℝ → ℝ}
    (hd : ∀ T : Set ℝ, MeasurableSet T → volume T ≠ ⊤ →
      μ.real {u | d u ∈ T} ≤ C / b * volume.real T)
    (S : Set GridSpace) (hS : MeasurableSet S) :
    (∫ z, (∫ x, D.f (z.2,x) * μ.real {t | x + d t ∈ cell (32*b) z.1 x ∧
      (x+d t,z.1,z.2) ∈ S}) ∂D.ρ) ≤ 32*C * ∫ z, S.indicator (D.F j) z ∂D.ν := by
  let _ := D.finite
  have hI := (D.F_int j).indicator hS
  unfold ν at hI ⊢
  rw [integral_prod_symm _ hI, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun z => integral_nonneg fun x =>
    mul_nonneg (D.rangeF _).1 measureReal_nonneg)
    (hI.integral_prod_right.const_mul _) ?_
  refine ae_of_all _ fun z => ?_
  have hU : MeasurableSet {y | (y,z.1,z.2) ∈ S} :=
    (measurable_id.prodMk measurable_const) hS
  have he := D.target_slice j z hS
  rw [hm] at he
  exact (line_displacement_law z.1 hb hC (D.slice_integrable z.2)
    (fun _ => (D.rangeF _).1) hU hd).trans_eq (congrArg (fun t => 32*C*t) he)

end HyperbolicCorners.RandomGrid.LineFamily
