module

public import HyperbolicCorners.Auto.Frames
public import HyperbolicCorners.Auto.Law
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import Mathlib.Data.Set.Finite.Lemmas

/-! # Choosing a measurable representative
Select a valid frame of minimum sup norm and break ties with a Borel injection.
This variant of the domain in §2.3 separates the proof of measurability from
the geometric estimate on the volume of a covering region.
-/
@[expose] public section
noncomputable section
namespace HyperbolicCorners.Shear
open Set MeasureTheory

/-- Countable volume-preserving changes of representatives. -/
structure Changes where
  f : ℕ → Raw ≃ᵐ Raw
  mp : ∀ n, MeasurePreserving (f n) volume volume
  orbit : ∀ x y, Valid x → Valid y → (Related x y ↔ ∃ n, f n x = y)

theorem frame_measurable : MeasurableFrame frame :=
  ⟨measurable_fst.fst, measurable_snd.fst.fst, measurable_fst.snd,
    measurable_snd.fst.snd, measurable_snd.snd.fst, measurable_snd.snd.snd⟩

private theorem finite_integers {s : Set (ℝ × ℝ)} (hs : IsCompact s)
    (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
    {m : ℤ | ∃ y ∈ s, f y = m}.Finite := by
  obtain ⟨b,hb⟩ := hs.bddAbove_image hf.continuousOn
  obtain ⟨a,ha⟩ := hs.bddBelow_image hf.continuousOn
  apply (finite_Icc ⌈a⌉ ⌊b⌋).subset
  rintro m ⟨y,hy,he⟩
  exact ⟨Int.ceil_le.mpr (ha ⟨y,hy,he⟩), Int.le_floor.mpr (hb ⟨y,hy,he⟩)⟩

private theorem finite_lattice (G : Frame) (hG : 1 ≤ G.det) (s : Set (ℝ × ℝ))
    (hs : IsCompact s) : (G.lattice ∩ s).Finite := by
  have hn : G.det ≠ 0 := by linarith
  let f := fun y : ℝ × ℝ => (G.d * (y.1 - G.u) - G.b * (y.2 - G.v)) / G.det
  let g := fun y : ℝ × ℝ => (G.a * (y.2 - G.v) - G.c * (y.1 - G.u)) / G.det
  have F := finite_integers hs f (by unfold f; fun_prop)
  have H := finite_integers hs g (by unfold g; fun_prop)
  apply ((F.prod H).image (fun p => G.point p.1 p.2)).subset
  rintro _ ⟨⟨m,n,rfl⟩,hp⟩
  refine ⟨(m,n),⟨⟨_,hp,?_⟩,⟨_,hp,?_⟩⟩,rfl⟩
  · apply (div_eq_iff hn).mpr
    simp only [Frame.point, Frame.det]
    ring
  · apply (div_eq_iff hn).mpr
    simp only [Frame.point, Frame.det]
    ring

/-- A bounded set of frames contains only finitely many frames for a fixed lattice. -/
theorem finite_orbit {x : Raw} (hx : Valid x) (r : ℝ) :
    {y : Raw | Valid y ∧ Related x y ∧ ‖y‖ ≤ r}.Finite := by
  let p : Raw → ℝ × ℝ := fun y => y.1 + y.2.2
  let q : Raw → ℝ × ℝ := fun y => y.2.1 + y.2.2
  let u : Raw → ℝ × ℝ := fun y => y.2.2
  let s := Metric.closedBall (0 : Raw) r
  have hs : IsCompact s := isCompact_closedBall _ _
  have P := finite_lattice (frame x) hx.1 _ (hs.image (show Continuous p by unfold p; fun_prop))
  have Q := finite_lattice (frame x) hx.1 _ (hs.image (show Continuous q by unfold q; fun_prop))
  have U := finite_lattice (frame x) hx.1 _ (hs.image (show Continuous u by unfold u; fun_prop))
  apply ((P.prod (Q.prod U)).image (fun z => (z.1 - z.2.2, z.2.1 - z.2.2, z.2.2))).subset
  rintro y ⟨_,hy,hr⟩
  have hys : y ∈ s := by simpa [s, Metric.mem_closedBall] using hr
  change (frame x).lattice = (frame y).lattice at hy
  refine ⟨(p y,q y,u y),⟨⟨?_,y,hys,rfl⟩,⟨?_,y,hys,rfl⟩,⟨?_,y,hys,rfl⟩⟩,?_⟩
  · rw [hy]
    exact ⟨1,0,by simp [Frame.point, frame, p, Prod.ext_iff]⟩
  · rw [hy]
    exact ⟨0,1,by simp [Frame.point, frame, q, Prod.ext_iff]⟩
  · rw [hy]
    exact ⟨0,0,by simp [Frame.point, frame, u]⟩
  · simp [p,q,u]

def Before (x y : Raw) : Prop :=
  ‖x‖ < ‖y‖ ∨ (‖x‖ = ‖y‖ ∧ embeddingReal Raw x ≤ embeddingReal Raw y)

/-- One representative per lattice in the determinant window. -/
def domain : Set Raw :=
  {x | Valid x ∧ ∀ y, Valid y → Related x y → Before x y}

theorem domain_unique {x y : Raw} (hx : x ∈ domain) (hy : y ∈ domain)
    (hr : Related x y) : x = y := by
  have h1 := hx.2 y hy.1 hr
  have h2 := hy.2 x hx.1 (Eq.symm hr)
  rcases h1 with h|⟨h,h'⟩ <;> rcases h2 with k|⟨k,k'⟩
  · exact (h.not_ge k.le).elim
  · exact (h.ne k.symm).elim
  · exact (k.ne h.symm).elim
  · exact (measurableEmbedding_embeddingReal Raw).injective (le_antisymm h' k')

theorem domain_exists {x : Raw} (hx : Valid x) :
    ∃ y ∈ domain, Related x y := by
  obtain ⟨a,⟨ha,hxa,har⟩,hmin⟩ :=
    Set.exists_min_image _ (fun y : Raw => ‖y‖) (finite_orbit hx ‖x‖) ⟨x,hx,rfl,le_rfl⟩
  have hmin' (z : Raw) (hz : Valid z) (hxz : Related x z) : ‖a‖ ≤ ‖z‖ := by
    rcases le_total ‖z‖ ‖x‖ with h|h
    · exact hmin z ⟨hz,hxz,h⟩
    · exact har.trans h
  obtain ⟨y,⟨hy,hxy,hyr⟩,hcode⟩ :=
    Set.exists_min_image _ (embeddingReal Raw) (finite_orbit hx ‖a‖) ⟨a,ha,hxa,le_rfl⟩
  refine ⟨y,⟨hy,?_⟩,hxy⟩
  intro z hz hyz
  have hxz : Related x z := Eq.trans hxy hyz
  rcases (hyr.trans (hmin' z hz hxz)).eq_or_lt with h|h
  · exact .inr ⟨h, hcode z ⟨hz,hxz,h.symm.le.trans hyr⟩⟩
  · exact .inl h

theorem Changes.domain_measurable (C : Changes) : MeasurableSet domain := by
  have h : domain = {x | Valid x} ∩ ⋂ n, ({x | Valid (C.f n x)}ᶜ ∪ {x | Before x (C.f n x)}) := by
    ext x
    simp only [domain, mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
    constructor
    · rintro ⟨hx,h⟩
      refine ⟨hx,fun n => or_iff_not_imp_left.mpr ?_⟩
      intro hh
      have hy := not_not.mp hh
      exact h _ hy ((C.orbit _ _ hx hy).mpr ⟨n,rfl⟩)
    · rintro ⟨hx,h⟩
      refine ⟨hx,?_⟩
      intro y hy hr
      obtain ⟨n,rfl⟩ := (C.orbit _ _ hx hy).mp hr
      exact (h n).resolve_left (not_not.mpr hy)
  rw [h]
  refine measurableSet_valid.inter (MeasurableSet.iInter fun n => ?_)
  have hf := (C.f n).measurable
  exact (hf measurableSet_valid).compl.union
    ((measurableSet_lt measurable_id.norm hf.norm).union
      ((measurableSet_eq_fun measurable_id.norm hf.norm).inter
        (measurableSet_le (measurable_embeddingReal Raw) ((measurable_embeddingReal Raw).comp hf))))

end HyperbolicCorners.Shear
