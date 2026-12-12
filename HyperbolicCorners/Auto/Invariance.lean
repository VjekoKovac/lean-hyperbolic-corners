module

public import HyperbolicCorners.Auto.Domain

/-! # The volume of a set of representatives and invariance under the shears

The partition by the first available change of basis is countable. Its
pieces have disjoint images whenever the source contains at most one frame
per lattice. Applying this comparison to a shear gives invariance.
-/

@[expose] public section
noncomputable section
namespace HyperbolicCorners.Shear
open Set MeasureTheory

private theorem mp_image {e : Raw ≃ᵐ Raw} (h : MeasurePreserving e volume volume)
    {s : Set Raw} (hs : MeasurableSet s) : volume (e '' s) = volume s := by
  rw [e.image_eq_preimage_symm]
  exact (MeasurePreserving.symm e h).measure_preimage hs.nullMeasurableSet

/-- Injecting a measurable family of representatives into a covering region
by countably many volume preserving changes of coordinates. -/
theorem Changes.compare (C : Changes) {U V : Set Raw}
    (hu : MeasurableSet U) (hv : MeasurableSet V)
    (huv : ∀ x ∈ U, Valid x)
    (hinj : ∀ x ∈ U, ∀ y ∈ U, Related x y → x = y)
    (hcover : ∀ x ∈ U, ∃ y ∈ V, Valid y ∧ Related x y) :
    volume U ≤ volume V := by
  let Z := V ∩ {y | Valid y}
  let P := fun n => U ∩ (C.f n) ⁻¹' Z
  let D := disjointed P
  let E := fun n => C.f n '' D n
  have hp (n : ℕ) : MeasurableSet (P n) :=
    hu.inter ((C.f n).measurable (hv.inter measurableSet_valid))
  have hd (n : ℕ) : MeasurableSet (D n) := MeasurableSet.disjointed hp n
  have he (n : ℕ) : MeasurableSet (E n) := (C.f n).measurableSet_image.mpr (hd n)
  have heq : ⋃ n, D n = U := by
    unfold D
    rw [iUnion_disjointed]
    refine Subset.antisymm (iUnion_subset fun _ => inter_subset_left) ?_
    intro x hx
    obtain ⟨y,hy,hy',hr⟩ := hcover _ hx
    obtain ⟨n,rfl⟩ := (C.orbit x y (huv _ hx) hy').mp hr
    exact mem_iUnion.mpr ⟨n,hx,hy,hy'⟩
  have hsub : ⋃ n, E n ⊆ V := by
    apply iUnion_subset
    rintro n _ ⟨x,hx,rfl⟩
    exact (show C.f n x ∈ Z from (disjointed_subset P n hx).2).1
  have hrel {n : ℕ} {x : Raw} (h : x ∈ D n) : x ∈ U ∧ Related x (C.f n x) := by
    have hh := disjointed_subset P n h
    exact ⟨hh.1, (C.orbit _ _ (huv _ hh.1) (show C.f n x ∈ Z from hh.2).2).mpr ⟨_,rfl⟩⟩
  have hdis : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,heq'⟩
    obtain ⟨hxu,hrx⟩ := hrel hx
    obtain ⟨hyu,hry⟩ := hrel hy
    rw [heq'] at hry
    have hxy := hinj _ hxu _ hyu (Eq.trans hrx (Eq.symm hry))
    exact disjoint_left.mp (disjoint_disjointed P hij) hx (hxy ▸ hy)
  calc
    volume U = volume (⋃ n, D n) := by rw [heq]
    _ = ∑' n, volume (D n) := measure_iUnion (disjoint_disjointed P) hd
    _ = ∑' n, volume (E n) := tsum_congr fun n => (mp_image (C.mp n) (hd n)).symm
    _ = volume (⋃ n, E n) := (measure_iUnion hdis he).symm
    _ ≤ volume V := measure_mono hsub

theorem Changes.domain_finite (C : Changes) {T : Set Raw}
    (hT : MeasurableSet T) (hfin : volume T ≠ ⊤)
    (hc : ∀ x, Valid x → ∃ y ∈ T, Valid y ∧ Related x y) : volume domain ≠ ⊤ :=
  (lt_of_le_of_lt (C.compare C.domain_measurable hT (fun _ hx => hx.1)
    (fun _ hx _ hy => domain_unique hx hy) (fun x hx => hc x hx.1)) hfin.lt_top).ne

/-- Outside the determinant window use the identity. -/
def chooseFrame (x : Raw) : Raw := by
  classical
  exact if hx : Valid x then (domain_exists hx).choose else x

theorem chooseFrame_mem {x : Raw} (hx : Valid x) : chooseFrame x ∈ domain := by
  rw [chooseFrame, dite_eq_left hx]
  exact (domain_exists hx).choose_spec.1

theorem chooseFrame_related (x : Raw) : Related x (chooseFrame x) := by
  by_cases hx : Valid x
  · rw [chooseFrame, dite_eq_left hx]
    exact (domain_exists hx).choose_spec.2
  · rw [chooseFrame, dite_eq_right hx]
    rfl

theorem Changes.measurable_choose (C : Changes) : Measurable chooseFrame := by
  intro s hs
  have he : chooseFrame ⁻¹' s =
      ({x | Valid x}ᶜ ∩ s) ∪
        ({x | Valid x} ∩ ⋃ n, (C.f n) ⁻¹' (s ∩ domain)) := by
    ext x
    by_cases hx : Valid x
    · have hD := chooseFrame_mem hx
      simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq,
        hx, not_true_eq_false, false_and, false_or, true_and, mem_iUnion]
      constructor
      · intro hh
        obtain ⟨n,hn⟩ := (C.orbit _ _ hx hD.1).mp (chooseFrame_related x)
        exact ⟨n,hn.symm ▸ hh,hn.symm ▸ hD⟩
      · rintro ⟨n,hn,hd⟩
        have hr := (C.orbit _ _ hx hd.1).mpr ⟨n,rfl⟩
        rwa [domain_unique hD hd (Eq.trans (Eq.symm (chooseFrame_related x)) hr)]
    · simp [hx, chooseFrame]
  rw [he]
  exact (measurableSet_valid.compl.inter hs).union (measurableSet_valid.inter
    (MeasurableSet.iUnion fun n => (C.f n).measurable (hs.inter C.domain_measurable)))

/-- The probability measure is ordinary six-dimensional Lebesgue measure
restricted to the chosen domain, divided by its mass. -/
def latticeLaw : Measure Raw := (volume domain)⁻¹ • volume.restrict domain

theorem latticeLaw_prob (hn : volume domain ≠ 0) (hf : volume domain ≠ ⊤) :
    IsProbabilityMeasure latticeLaw := by
  constructor
  rw [latticeLaw, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, ENNReal.inv_mul_cancel hn hf]

theorem Changes.invariant (C : Changes) (hf : volume domain ≠ ⊤)
    {S : ℝ × ℝ → ℝ × ℝ} (hl : Lifts S) :
    ∃ t : Raw → Raw, MeasurePreserving t latticeLaw latticeLaw ∧
      ∀ x, (frame (t x)).lattice = S '' (frame x).lattice := by
  obtain ⟨e,he,hv,hlat,hinj⟩ := hl
  let t := chooseFrame ∘ e
  have ht : Measurable t := C.measurable_choose.comp e.measurable
  refine ⟨t,?_,fun x => Eq.trans (Eq.symm (chooseFrame_related (e x))) (hlat x)⟩
  suffices hh : MeasurePreserving t (volume.restrict domain) (volume.restrict domain) from
    hh.smul_measure (volume domain)⁻¹
  have : IsFiniteMeasure (volume.restrict domain) := isFiniteMeasure_restrict.mpr hf
  refine ⟨ht,Measure.eq_of_le_of_measure_univ_eq (Measure.le_iff.mpr ?_) ?_⟩
  · intro s hs
    rw [Measure.map_apply ht hs, Measure.restrict_apply (ht hs), Measure.restrict_apply hs]
    have hm := (ht hs).inter C.domain_measurable
    rw [← mp_image he hm]
    apply C.compare (e.measurableSet_image.mpr hm) (hs.inter C.domain_measurable)
    · rintro _ ⟨x,hx,rfl⟩
      exact (hv x).mpr hx.2.1
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hr
      unfold Related at hr
      rw [hlat, hlat] at hr
      exact congrArg e (domain_unique hx.2 hy.2 (hinj.image_injective hr))
    · rintro _ ⟨x,hx,rfl⟩
      have hh := chooseFrame_mem ((hv x).mpr hx.2.1)
      exact ⟨_,⟨hx.1,hh⟩,hh.1,chooseFrame_related _⟩
  · rw [Measure.map_apply ht MeasurableSet.univ, preimage_univ]

end HyperbolicCorners.Shear
