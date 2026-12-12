module

public import HyperbolicCorners.Auto.GridProfile
public import HyperbolicCorners.Extrema

/-! # The uniform starting point and the two independent shifts -/

@[expose] public section
noncomputable section
namespace HyperbolicCorners.RandomGrid
open MeasureTheory Set
open scoped ENNReal

structure Source (R : ℝ) (N : ℤ) where
  A : Set (ℝ × ℝ)
  scale : (2 : ℝ) ^ N ≤ R
  compact : IsCompact A
  sub : A ⊆ Icc 0 R ×ˢ Icc 0 R
  mass : 0 < volume.real A

/-- The uniform law on one period of the coarsest grid. -/
def shift (N : ℤ) : Measure ℝ :=
  (volume (Ico 0 ((2 : ℝ)^N)))⁻¹ • (volume.restrict (Ico 0 ((2 : ℝ)^N)))

instance shift_prob (N : ℤ) : IsProbabilityMeasure (shift N) where
  measure_univ := by
    have h : 0 < volume.real (Ico 0 ((2 : ℝ)^N)) := by
      rw [Real.volume_real_Ico, sub_zero, max_eq_left (by positivity)]
      positivity
    rw [shift, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    have hfin : volume (Ico 0 ((2 : ℝ)^N)) ≠ ∞ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
    exact ENNReal.inv_mul_cancel ((measureReal_ne_zero_iff hfin).mp h.ne') hfin

theorem shift_integral (N : ℤ) (f : ℝ → ℝ) :
    (∫ s, f s ∂shift N) = (∫ s in Ico 0 ((2 : ℝ) ^ N), f s) / ((2 : ℝ) ^ N) := by
  rw [shift, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def, Real.volume_real_Ico,
    sub_zero, max_eq_left (by positivity), smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem mesh_count (N k : ℤ) : ∃ n : ℕ, 0 < n ∧ (2 : ℝ)^N = n * mesh N k := by
  obtain ⟨n, hn⟩ := mesh_ratio (min_le_right k N) N
  simp only [mesh, min_self, min_assoc] at hn
  refine ⟨n, ?_, hn⟩
  by_contra! h
  have hn' : n = 0 := by omega
  rw [hn', Nat.cast_zero, zero_mul] at hn
  exact (by positivity : 0 < (2 : ℝ)^N).ne' hn

theorem shift_avg (N k : ℤ) (x : ℝ) {f : ℝ → ℝ} (hi : Integrable f) :
    (∫ s, avg (mesh N k) s f x ∂shift N) = ∫ y, tent (mesh N k) (x - y) * f y := by
  obtain ⟨n, hn, he⟩ := mesh_count N k
  rw [shift_integral, he]
  exact shift_average (mesh_pos N k) hn x hi

theorem shift_phase (N k : ℤ) (x : ℝ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ mesh N k) :
    (∫ s, {t | a ≤ x - left (mesh N k) t x}.indicator (fun _ => (1 : ℝ)) s ∂shift N) =
      (mesh N k - a) / mesh N k := by
  obtain ⟨n, hn, he⟩ := mesh_count N k
  rw [shift_integral, he, phase_tail (mesh_pos N k) ha ha']
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ hn']

/-- Coordinates are ordered by the direction of averaging. -/
def orient (v : Bool) (x u : ℝ) : ℝ × ℝ := if v then (u,x) else (x,u)

namespace Source

variable {R : ℝ} {N : ℤ} (D : Source R N)

include D in
theorem R_pos : 0 < R := lt_of_lt_of_le (by positivity) D.scale

theorem density_pos : 0 < volume.real D.A / R^2 := div_pos D.mass (sq_pos_of_pos D.R_pos)

theorem density_le_one : volume.real D.A / R^2 ≤ 1 :=
  (div_le_one (sq_pos_of_pos D.R_pos)).mpr (area_le_square D.R_pos.le D.sub)

theorem mass_ne : volume D.A ≠ 0 :=
  (measureReal_ne_zero_iff D.compact.measure_lt_top.ne).mp D.mass.ne'

def point : Measure (ℝ × ℝ) := (volume D.A)⁻¹ • volume.restrict D.A

instance point_prob : IsProbabilityMeasure D.point where
  measure_univ := by
    rw [point, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel D.mass_ne D.compact.measure_lt_top.ne

theorem point_integral (g : ℝ × ℝ → ℝ) :
    (∫ p, g p ∂D.point) = (volume.real D.A)⁻¹ * ∫ p in D.A, g p := by
  rw [point, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  rfl

/-- Starting point, displacement, and independent shifts. -/
def sample (ν : Measure ℝ) : Measure SampleSpace :=
  D.point.prod (ν.prod ((shift N).prod (shift N)))

instance sample_prob {ν : Measure ℝ} [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (D.sample ν) := by unfold sample; infer_instance

def otherMeasure : Measure ℝ := (volume D.A)⁻¹ • volume.restrict (Icc 0 R)

instance finite_other : IsFiniteMeasure D.otherMeasure := by
  constructor
  rw [otherMeasure, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr D.mass_ne).lt_top
    isCompact_Icc.measure_lt_top

def ρ : Measure (ℝ × ℝ) := (shift N).prod D.otherMeasure

instance finite_ρ : IsFiniteMeasure D.ρ := by unfold ρ; infer_instance

theorem total : D.ρ.real univ = 1 / (volume.real D.A / R ^ 2 * R) := by
  have hR := D.R_pos
  have hA := D.mass
  rw [ρ, ← univ_prod_univ, measureReal_prod_prod, probReal_univ, one_mul, otherMeasure,
    measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    Measure.restrict_apply_univ, ← measureReal_def, ← measureReal_def, Real.volume_real_Icc,
    sub_zero, max_eq_left hR.le]
  field_simp

def input (v : Bool) (z : ℝ × ℝ) : ℝ := D.A.indicator (fun _ => 1) (orient v z.2 z.1)

theorem input_measurable (v : Bool) : Measurable (D.input v) := by
  have h : Measurable (fun z : ℝ × ℝ => orient v z.2 z.1) := by
    cases v <;> simp [orient] <;> fun_prop
  exact (measurable_const.indicator D.compact.measurableSet).comp h

theorem input_range (v : Bool) (z : ℝ × ℝ) : 0 ≤ D.input v z ∧ D.input v z ≤ 1 := by
  unfold input
  by_cases h : orient v z.2 z.1 ∈ D.A <;> simp [h]

theorem input_support (v : Bool) (u x : ℝ) (hx : x ∉ Icc 0 R) : D.input v (u,x) = 0 := by
  apply indicator_of_notMem
  intro h
  cases v
  · exact hx (D.sub h).1
  · exact hx (D.sub h).2

/-- Integrating one coordinate first in the law of the uniform starting point. -/
theorem point_slices (v : Bool) {g : ℝ × ℝ → ℝ} (hg : IntegrableOn g D.A) :
    (∫ p, g p ∂D.point) =
      ∫ u, (∫ x, D.input v (u,x) * g (orient v x u)) ∂D.otherMeasure := by
  have hi := hg.integrable_indicator D.compact.measurableSet
  have he (u x : ℝ) : D.input v (u,x) * g (orient v x u) =
      D.A.indicator g (orient v x u) := by
    by_cases h : orient v x u ∈ D.A <;> simp [input, h]
  rw [D.point_integral, ← integral_indicator D.compact.measurableSet,
    otherMeasure, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  simp_rw [he]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rw [Measure.volume_eq_prod] at hi
    rw [Measure.volume_eq_prod]
    cases v
    · exact congrArg (fun r => (volume.real D.A)⁻¹ * r) (integral_prod_symm _ hi)
    · exact congrArg (fun r => (volume.real D.A)⁻¹ * r) (integral_prod _ hi)
  · intro u hu
    apply integral_eq_zero_of_ae
    refine ae_of_all _ fun x => ?_
    apply indicator_of_notMem
    intro h
    cases v
    · exact hu (D.sub h).2
    · exact hu (D.sub h).1

theorem normalized (v : Bool) :
    (∫ z, (∫ x, D.input v (z.2,x)) ∂D.ρ) = 1 := by
  have he := D.point_slices v
    (integrableOn_const (C := (1 : ℝ)) D.compact.measure_lt_top.ne)
  simp only [mul_one, integral_const, probReal_univ, one_smul] at he
  rw [ρ]
  have h := integral_prod_mul (μ := shift N) (ν := D.otherMeasure)
    (fun _ => (1 : ℝ)) (fun u => ∫ x, D.input v (u,x))
  simp only [one_mul, integral_const, probReal_univ, one_smul] at h
  exact h.trans he.symm

def family (v : Bool) : LineFamily R (volume.real D.A / R^2) N where
  scale := D.scale
  density := D.density_pos
  ρ := D.ρ
  finite := D.finite_ρ
  volume_bound := D.total.le
  f := D.input v
  measurable := D.input_measurable v
  rangeF := D.input_range v
  support := D.input_support v
  normalized := D.normalized v

end Source
end HyperbolicCorners.RandomGrid
