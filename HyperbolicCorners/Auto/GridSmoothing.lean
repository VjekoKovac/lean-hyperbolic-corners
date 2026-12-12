module

public import HyperbolicCorners.Auto.Localization
public import HyperbolicCorners.Auto.Sample

/-!
# Average over the two grid shifts

The two endpoints use independent shifts. The conditional expectation of
the product of the two fine densities is therefore the product of two
tent averages. Integrating out the displacement and starting point gives
the quantity estimated by the localization argument.
-/

@[expose] public section

noncomputable section
namespace HyperbolicCorners.RandomGrid.Source
open Set MeasureTheory

variable {R : ℝ} {N : ℤ}

theorem product (D : Source R N) {ν : Measure ℝ} [IsProbabilityMeasure ν] {b ε : ℝ}
    (_hb : 0 < b) (_he : 0 < ε) {k l : ℤ}
    (h₁ : mesh N k = ε*b) (h₂ : mesh N l = ε*b⁻¹) :
    (∫ w, (D.family false).F k (w.1.1 + b*w.2.1,w.2.2.1,w.1.2) *
      (D.family true).F l (w.1.2 + b⁻¹/w.2.1,w.2.2.2,w.1.1) ∂D.sample ν) =
        (volume.real D.A)⁻¹ * ∫ p in D.A, Smoothing.smoothed ν D.A b ε p := by
  let L : SampleSpace → GridSpace := fun w => (w.1.1 + b*w.2.1,w.2.2.1,w.1.2)
  let H : SampleSpace → GridSpace := fun w => (w.1.2 + b⁻¹/w.2.1,w.2.2.2,w.1.1)
  let f (w : SampleSpace) := (D.family false).F k (L w) * (D.family true).F l (H w)
  have hm : Measurable f :=
    (((D.family false).measurable_F k).comp (show Measurable L by unfold L; fun_prop)).mul
      (((D.family true).measurable_F l).comp (show Measurable H by unfold H; fun_prop))
  have hi : Integrable f (D.sample ν) := by
    refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun w => ?_)
    obtain ⟨hl,hl'⟩ := (D.family false).F_range k (L w)
    obtain ⟨hh,hh'⟩ := (D.family true).F_range l (H w)
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f w from mul_nonneg hl hh)]
    exact (mul_le_of_le_one_left hh hl').trans hh'
  unfold sample at hi ⊢
  rw [integral_prod f hi, ← D.point_integral]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with p hp
  rw [integral_prod _ hp]
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  have h := integral_prod_mul (μ := shift N) (ν := shift N)
    (fun s => (D.family false).F k (p.1+b*u,s,p.2))
    (fun s => (D.family true).F l (p.2+b⁻¹/u,s,p.1))
  unfold LineFamily.F at h
  rw [shift_avg N k _ ((D.family false).slice_integrable p.2),
    shift_avg N l _ ((D.family true).slice_integrable p.1)] at h
  rw [← h₁, ← h₂]
  exact h

end HyperbolicCorners.RandomGrid.Source
