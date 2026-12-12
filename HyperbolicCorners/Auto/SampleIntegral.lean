module

public import HyperbolicCorners.Auto.Sample

/-! # Marginals of the random-grid experiment

Integrate out the unused shift and then disintegrate over the remaining
shift and transverse coordinate. These are elementary product-measure
identities for the concrete sample law.
-/

@[expose] public section
noncomputable section
namespace HyperbolicCorners.RandomGrid
open MeasureTheory Set

def projection (v : Bool) (p : ℝ × ℝ) (s : ℝ) : GridSpace :=
  if v then (p.2,s,p.1) else (p.1,s,p.2)

def X (v : Bool) (w : SampleSpace) : GridSpace :=
  projection v w.1 (if v then w.2.2.2 else w.2.2.1)

theorem projection_orient (v : Bool) (x u s : ℝ) :
    projection v (orient v x u) s = (x,s,u) := by cases v <;> rfl

theorem projection_measurable {Ω : Type*} [MeasurableSpace Ω] (v : Bool)
    {p : Ω → ℝ × ℝ} {s : Ω → ℝ} (hp : Measurable p) (hs : Measurable s) :
    Measurable (fun z => projection v (p z) (s z)) := by
  cases v
  · exact hp.fst.prodMk (hs.prodMk hp.snd)
  · exact hp.snd.prodMk (hs.prodMk hp.fst)

theorem X_measurable (v : Bool) : Measurable (X v) :=
  projection_measurable v measurable_fst (by cases v <;> simp <;> fun_prop)

theorem bounded_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {g : Ω → ℝ} (hg : Measurable g) (hb : ∀ z, |g z| ≤ 1) :
    Integrable g μ :=
  (integrable_const (1 : ℝ)).mono' hg.aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hb z)

private theorem unused_shift (N : ℤ) (v : Bool) (g : ℝ → ℝ) :
    (∫ z, g (if v then z.2 else z.1) ∂(shift N).prod (shift N)) =
      ∫ s, g s ∂shift N := by
  cases v
  · simpa only [Bool.false_eq_true, ite_false, mul_one, integral_const, probReal_univ, one_smul]
      using integral_prod_mul (μ := shift N) (ν := shift N) g (fun _ => 1)
  · simpa only [ite_true, one_mul, integral_const, probReal_univ, one_smul]
      using integral_prod_mul (μ := shift N) (ν := shift N) (fun _ => 1) g

namespace Source

variable {R : ℝ} {N : ℤ} (D : Source R N) {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- Integrating out the unused shift. -/
theorem joint (v : Bool) {g : GridSpace × ℝ → ℝ} (hg : Measurable g) (hb : ∀ z, |g z| ≤ 1) :
    (∫ w, g (X v w,w.2.1) ∂D.sample ν) =
      ∫ s, ∫ p, ∫ t, g (projection v p s,t) ∂ν ∂D.point ∂shift N := by
  have hm : Measurable (fun w : SampleSpace => g (X v w, w.2.1)) :=
    hg.comp ((X_measurable v).prodMk measurable_snd.fst)
  have hi := bounded_integrable (μ := D.sample ν) hm (fun _ => hb _)
  let F := fun (p : ℝ × ℝ) (s t : ℝ) => g (projection v p s, t)
  have hi' : Integrable (fun z : ((ℝ × ℝ) × ℝ) × ℝ => F z.1.1 z.1.2 z.2)
      ((D.point.prod (shift N)).prod ν) :=
    bounded_integrable (hg.comp
      ((projection_measurable v measurable_fst.fst measurable_fst.snd).prodMk measurable_snd))
      (fun _ => hb _)
  rw [sample, integral_prod _ hi, ← integral_integral_swap
    (f := fun p s => ∫ t, F p s t ∂ν) hi'.integral_prod_left]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  have hit : Integrable (Function.uncurry (F p)) ((shift N).prod ν) :=
    bounded_integrable (hg.comp
      ((projection_measurable v measurable_const measurable_fst).prodMk measurable_snd))
      (fun _ => hb _)
  have hip : Integrable (fun z : ℝ × ℝ × ℝ => F p (if v then z.2.2 else z.2.1) z.1)
      (ν.prod ((shift N).prod (shift N))) := by
    refine bounded_integrable (hg.comp ((projection_measurable v measurable_const ?_).prodMk
      measurable_fst)) (fun _ => hb _)
    cases v <;> simp <;> fun_prop
  rw [integral_integral_swap hit]
  change (∫ z, F p (if v then z.2.2 else z.2.1) z.1 ∂ν.prod ((shift N).prod (shift N))) = _
  rw [integral_prod _ hip]
  exact integral_congr_ae (ae_of_all _ fun t => unused_shift N v (fun s => F p s t))

/-- The spatial part of the one-coordinate marginal. -/
theorem slices (v : Bool) {k : GridSpace → ℝ} (hk : Measurable k) (hb : ∀ z, |k z| ≤ 1) :
    (∫ s, ∫ p, k (projection v p s) ∂D.point ∂shift N) =
      ∫ z, (∫ x, D.input v (z.2,x) * k (x,z.1,z.2)) ∂D.ρ := by
  let G := fun z : (ℝ × ℝ) × ℝ => D.input v (z.1.2,z.2) * k (z.2,z.1.1,z.1.2)
  have hm : Measurable G :=
    ((D.input_measurable v).comp (measurable_fst.snd.prodMk measurable_snd)).mul
      (hk.comp (measurable_snd.prodMk measurable_fst))
  have hi : Integrable G (D.ρ.prod volume) := by
    have hI : Integrable ((Icc 0 R).indicator (fun _ => (1 : ℝ))) :=
      (integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc
    refine (hI.comp_snd D.ρ).mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    dsimp only [G]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (D.input_range _ _).1]
    by_cases hz : z.2 ∈ Icc 0 R
    · rw [indicator_of_mem hz]
      exact (mul_le_of_le_one_left (abs_nonneg _) (D.input_range _ _).2).trans (hb _)
    · rw [indicator_of_notMem hz, D.input_support v _ _ hz, zero_mul]
  have hi' : Integrable (fun z => ∫ x, D.input v (z.2,x) * k (x,z.1,z.2)) D.ρ :=
    hi.integral_prod_left
  rw [ρ, integral_prod _ hi']
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  have hs : IntegrableOn (fun p => k (projection v p s)) D.A := by
    let _ : IsFiniteMeasure (volume.restrict D.A) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact D.compact.measure_lt_top⟩
    exact bounded_integrable (hk.comp (projection_measurable v measurable_id measurable_const))
      (fun _ => hb _)
  rw [D.point_slices v hs]
  simp_rw [projection_orient]

/-- A measurable event in the projected starting point and displacement. -/
theorem joint_event (v : Bool) {E : Set (GridSpace × ℝ)} (hE : MeasurableSet E) :
    (D.sample ν).real {w | (X v w,w.2.1) ∈ E} =
      ∫ z, (∫ x, D.input v (z.2,x) * ν.real {t | ((x,z.1,z.2),t) ∈ E}) ∂D.ρ := by
  let g := E.indicator (fun _ => (1 : ℝ))
  have hm : Measurable g := measurable_const.indicator hE
  have hb (z) : |g z| ≤ 1 := by by_cases hz : z ∈ E <;> simp [g, hz]
  let S := {w : SampleSpace | (X v w,w.2.1) ∈ E}
  have hS : MeasurableSet S := ((X_measurable v).prodMk measurable_snd.fst) hE
  have he : S.indicator (fun _ => (1 : ℝ)) = fun w => g (X v w,w.2.1) := by
    ext w
    by_cases hw : (X v w,w.2.1) ∈ E <;> simp [S, g, hw]
  have hk : Measurable (fun z => ∫ t, g (z,t) ∂ν) :=
    hm.stronglyMeasurable.integral_prod_right'.measurable
  have hb' (z) : |∫ t, g (z,t) ∂ν| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    have hi := bounded_integrable (μ := ν) (hm.comp (measurable_const (a := z) |>.prodMk measurable_id))
      (fun _ => hb _)
    simpa using integral_mono hi.norm (integrable_const (1 : ℝ))
      (fun t => show ‖g (z,t)‖ ≤ 1 from (Real.norm_eq_abs _).trans_le (hb _))
  have hslice (z : GridSpace) : (∫ t, g (z,t) ∂ν) = ν.real {t | (z,t) ∈ E} := by
    have hT : MeasurableSet {t | (z,t) ∈ E} := (measurable_const.prodMk measurable_id) hE
    have eq : (fun t => g (z,t)) = {t | (z,t) ∈ E}.indicator (fun _ => (1 : ℝ)) := by
      ext t
      by_cases ht : (z,t) ∈ E <;> simp [g, ht]
    rw [eq, integral_indicator_const _ hT, smul_eq_mul, mul_one]
  calc
    _ = ∫ w, S.indicator (fun _ => (1 : ℝ)) w ∂D.sample ν := by
      rw [integral_indicator_const _ hS, smul_eq_mul, mul_one]
    _ = _ := by
      rw [he, D.joint v hm hb, D.slices v hk hb']
      simp_rw [hslice]

end Source
end HyperbolicCorners.RandomGrid
