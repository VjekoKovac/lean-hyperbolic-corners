module

public import HyperbolicCorners.Auto.SampleIntegral
public import HyperbolicCorners.Auto.Passage
public import HyperbolicCorners.Auto.DisplacementDensity

/-! # The two displacement laws on shifted grids

The parameter is clipped to [1,2] outside its almost-sure range. This
convention makes the two displacement length bounds pointwise.
-/

@[expose] public section
noncomputable section
namespace HyperbolicCorners.RandomGrid
open MeasureTheory Set Fourier

def clip (t : ℝ) : ℝ := max 1 (min 2 t)

theorem clip_id {t : ℝ} (ht : t ∈ Icc 1 2) : clip t = t := by
  rw [clip, min_eq_right ht.2, max_eq_right ht.1]

def step (v : Bool) (b t : ℝ) : ℝ := if v then b / clip t else b * clip t

theorem step_measurable (v : Bool) (b : ℝ) : Measurable (step v b) := by
  have hm : Measurable clip := measurable_const.max (measurable_const.min measurable_id)
  cases v
  · exact measurable_const.mul hm
  · exact measurable_const.div hm

theorem step_bounds (v : Bool) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    0 ≤ step v b t ∧ step v b t ≤ 2 * b := by
  have h₁ : 1 ≤ clip t := le_max_left _ _
  have h₂ : clip t ≤ 2 := max_le (by norm_num) (min_le_left _ _)
  have hc : 0 < clip t := by linarith
  cases v
  · exact ⟨mul_nonneg hb.le hc.le, by change b * clip t ≤ _; nlinarith⟩
  · exact ⟨div_nonneg hb.le hc.le, (div_le_iff₀ hc).mpr (by nlinarith)⟩

theorem step_density (v : Bool) {b C : ℝ} (hb : 0 < b) (hC : 48048 ≤ C)
    (T : Set ℝ) (hT : MeasurableSet T) (hfin : volume T ≠ ⊤) :
    ζLaw.real {u | step v b u ∈ T} ≤ C / b * volume.real T := by
  have he : {u | step v b u ∈ T} =ᵐ[ζLaw] {u | (if v then b/u else b*u) ∈ T} := by
    filter_upwards [ζLaw_support] with t ht
    simp [step, clip_id ht]
  rw [measureReal_congr he]
  cases v
  · exact ζLaw_mul hb hC T hT hfin
  · exact ζLaw_div hb hC T hT hfin

def phase (h : ℝ) (z : GridSpace) : ℝ := z.1 - left h z.2.1 z.1

theorem stays {h : ℝ} (hh : 0 < h) (z : GridSpace) {d : ℝ} (hd : 0 ≤ d)
    (he : phase h z + d < h) : z.1 + d ∈ cell h z.2.1 z.1 := by
  unfold phase at he
  exact ⟨(mem_cell hh z.2.1 z.1).1.trans (le_add_of_nonneg_right hd), by linarith⟩

def land (v : Bool) (b : ℝ) (z : GridSpace) (t : ℝ) : GridSpace :=
  (z.1 + step v b t, z.2)

def Y (v : Bool) (b : ℝ) (w : SampleSpace) : GridSpace := land v b (X v w) w.2.1

theorem Y_measurable (v : Bool) (b : ℝ) : Measurable (Y v b) :=
  ((X_measurable v).fst.add ((step_measurable v b).comp measurable_snd.fst)).prodMk
    (X_measurable v).snd

namespace Source

variable {R : ℝ} {N : ℤ} (D : Source R N)

theorem projected (v : Bool) {g : GridSpace → ℝ} (hg : Measurable g)
    (hb : ∀ z, |g z| ≤ 1) :
    (∫ w, g (X v w) ∂D.sample ζLaw) = ∫ p, ∫ s, g (projection v p s) ∂shift N ∂D.point := by
  have he := D.joint v (ν := ζLaw) (g := fun z => g z.1)
    (hg.comp measurable_fst) (fun _ => hb _)
  simp only [integral_const, probReal_univ, one_smul] at he
  rw [he]
  apply integral_integral_swap
  exact bounded_integrable
    (hg.comp (projection_measurable v measurable_snd measurable_fst)) (fun _ => hb _)

theorem phase_uniform (v : Bool) (j : ℤ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ mesh N j) :
    (D.sample ζLaw).real {w | a ≤ phase (mesh N j) (X v w)} =
      (mesh N j - a) / mesh N j := by
  let S := {z : GridSpace | a ≤ phase (mesh N j) z}
  let g := S.indicator (fun _ => (1 : ℝ))
  have hs : MeasurableSet S := measurableSet_le measurable_const
    (measurable_fst.sub (left_measurable measurable_snd.fst measurable_fst _))
  have hg : Measurable g := measurable_const.indicator hs
  have hb (z) : |g z| ≤ 1 := by by_cases hz : z ∈ S <;> simp [g, hz]
  have hw : (fun w => g (X v w)) = (X v ⁻¹' S).indicator (fun _ => (1 : ℝ)) := by
    ext w
    by_cases hw : X v w ∈ S <;> simp [g, hw]
  have hp (p : ℝ × ℝ) :
      (∫ s, g (projection v p s) ∂shift N) = (mesh N j - a) / mesh N j := by
    let x := if v then p.2 else p.1
    have e : (fun s => g (projection v p s)) =
        {t | a ≤ x - left (mesh N j) t x}.indicator (fun _ => (1 : ℝ)) := by
      ext t
      cases v <;> simp [g, S, projection, x, phase, indicator_apply]
    rw [e]
    exact shift_phase N j x ha ha'
  have he := D.projected v hg hb
  rw [hw, integral_indicator_const _ ((X_measurable v) hs), smul_eq_mul, mul_one] at he
  simp_rw [hp, integral_const, probReal_univ, one_smul] at he
  exact he

theorem parent_origin (v : Bool) (j : ℤ) (T : Set ℝ) (hT : MeasurableSet T) :
    (D.sample ζLaw).real {w | (D.family v).F j (X v w) ∈ T} =
      ∫ z, {z | (D.family v).F j z ∈ T}.indicator ((D.family v).F j) z ∂(D.family v).ν := by
  let E := {z : GridSpace × ℝ | (D.family v).F j z.1 ∈ T}
  have hm : MeasurableSet E := (((D.family v).measurable_F j).comp measurable_fst) hT
  rw [← (D.family v).origin j T hT]
  apply (D.joint_event v hm).trans
  refine integral_congr_ae (ae_of_all _ fun z => integral_congr_ae (ae_of_all _ fun x => ?_))
  dsimp only
  by_cases hx : (D.family v).F j (x,z) ∈ T
  · have he : {t : ℝ | ((x,z.1,z.2),t) ∈ E} = univ := eq_univ_of_forall (fun _ => hx)
    rw [he, probReal_univ, mul_one, indicator_of_mem (show x ∈
      {x | (D.family v).F j (x,z.1,z.2) ∈ T} from hx)]
    rfl
  · have he : {t : ℝ | ((x,z.1,z.2),t) ∈ E} = ∅ := eq_empty_of_forall_notMem (fun _ => hx)
    rw [he, measureReal_empty, mul_zero, indicator_of_notMem (show x ∉
      {x | (D.family v).F j (x,z.1,z.2) ∈ T} from hx)]

theorem within_domination (v : Bool) {b C : ℝ} (hb : 0 < b) (hC : 48048 ≤ C)
    {j : ℤ} (hj : mesh N j = 32*b) (S : Set GridSpace) (hS : MeasurableSet S) :
    (D.sample ζLaw).real {w | phase (32*b) (X v w) + step v b w.2.1 < 32*b ∧ Y v b w ∈ S}
      ≤ 32*C * ∫ z, S.indicator ((D.family v).F j) z ∂(D.family v).ν := by
  let E := {z : GridSpace × ℝ |
    z.1.1 + step v b z.2 ∈ cell (32*b) z.1.2.1 z.1.1 ∧ land v b z.1 z.2 ∈ S}
  have hm : Measurable (fun z : GridSpace × ℝ => z.1.1 + step v b z.2) :=
    measurable_fst.fst.add ((step_measurable v b).comp measurable_snd)
  have hE : MeasurableSet E :=
    (measurable_same measurable_fst.snd.fst measurable_fst.fst hm _).inter
      ((hm.prodMk measurable_fst.snd) hS)
  have hs : {w | phase (32*b) (X v w) + step v b w.2.1 < 32*b ∧ Y v b w ∈ S} ⊆
      {w | (X v w,w.2.1) ∈ E} := by
    rintro w ⟨h,h'⟩
    exact ⟨stays (by positivity) _ (step_bounds v hb w.2.1).1 h, h'⟩
  apply (measureReal_mono hs).trans
  rw [D.joint_event v hE]
  exact (D.family v).domination hb (by linarith : 0 ≤ C) hj (step_density v hb hC) S hS

/-- All displacement hypotheses used in the one-leg entropy argument. -/
def law (v : Bool) {b C : ℝ} (hb : 0 < b) (hC : 48048 ≤ C) (i j : ℤ)
    (hj : mesh N j = 32*b) :
    DisplacementLaw (D.family v).toProfile i j b C (D.sample ζLaw)
      (fun w => (D.family v).F i (Y v b w)) where
  X := X v
  Y := Y v b
  phase := fun w => phase (32*b) (X v w)
  displacement := fun w => step v b w.2.1
  size := fun w => step_bounds v hb w.2.1
  uniform := by
    intro a ha ha'
    rw [← hj] at ha' ⊢
    exact D.phase_uniform v j ha ha'
  same := by
    intro w h
    change (D.family v).F j (X v w) = (D.family v).F j (Y v b w)
    unfold LineFamily.F
    rw [hj]
    exact (avg_constant (by positivity : 0 < 32*b)
      (stays (by positivity) _ (step_bounds v hb w.2.1).1 h) _).symm
  endpoint := fun _ => rfl
  origin := D.parent_origin v j
  domination := D.within_domination v hb hC hj

end Source
end HyperbolicCorners.RandomGrid
