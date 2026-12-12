module

public import HyperbolicCorners.Auto.Frames
public import Mathlib.Tactic.LinearCombination

/-! # Symmetries of affine lattice representatives

In the two columns and translation coordinates used in the paper, each
change of representative is a composition of volume-preserving shears.
The change of basis is factored over the reals solely for the volume
calculation. In the orbit calculation its entries are integers.
-/

@[expose] public section
noncomputable section
namespace HyperbolicCorners.Shear
open Set MeasureTheory

private abbrev Pt := ℝ × ℝ
private abbrev Pair := Pt × Pt

/-- A function presented by a measurable automorphism preserving volume. -/
private def Aut {X : Type} [MeasureSpace X] (g : X → X) : Prop :=
  ∃ e : X ≃ᵐ X, MeasurePreserving e volume volume ∧ ∀ x, e x = g x

private theorem Aut.comp {X : Type} [MeasureSpace X] {f g : X → X}
    (hf : Aut f) (hg : Aut g) : Aut (f ∘ g) := by
  obtain ⟨e, he, he'⟩ := hf
  obtain ⟨d, hd, hd'⟩ := hg
  exact ⟨d.trans e, he.comp hd, fun x => (he' (d x)).trans (congrArg f (hd' x))⟩

private theorem Aut.prod {X Y : Type} [MeasureSpace X] [MeasureSpace Y]
    [SFinite (volume : Measure X)] [SFinite (volume : Measure Y)]
    {f : X → X} {g : Y → Y} (hf : Aut f) (hg : Aut g) : Aut (Prod.map f g) := by
  obtain ⟨e, he, he'⟩ := hf
  obtain ⟨d, hd, hd'⟩ := hg
  exact ⟨e.prodCongr d, he.prod hd, fun x => Prod.ext (he' x.1) (hd' x.2)⟩

private theorem Aut.swap {X : Type} [MeasureSpace X] [SFinite (volume : Measure X)] :
    Aut (@Prod.swap X X) := by
  exact ⟨MeasurableEquiv.prodComm, Measure.measurePreserving_swap, fun x => rfl⟩

private theorem rightAdd {X Y : Type} [MeasureSpace X] [MeasureSpace Y]
    [SFinite (volume : Measure X)] [SFinite (volume : Measure Y)]
    [AddCommGroup Y] [MeasurableAdd₂ Y] [MeasurableNeg Y]
    (hy : Measure.IsAddLeftInvariant (volume : Measure Y))
    (g : X → Y) (hg : Measurable g) :
    Aut (fun p : X × Y => (p.1, g p.1 + p.2)) := by
  let e : (X × Y) ≃ᵐ X × Y :=
    { toFun := fun p => (p.1, g p.1 + p.2)
      invFun := fun p => (p.1, -g p.1 + p.2)
      left_inv := by intro p; simp
      right_inv := by intro p; simp
      measurable_toFun := measurable_fst.prodMk ((hg.comp measurable_fst).add measurable_snd)
      measurable_invFun := measurable_fst.prodMk ((hg.comp measurable_fst).neg.add measurable_snd) }
  refine ⟨e, ?_, fun _ => rfl⟩
  let _ := hy
  exact (MeasurePreserving.id (volume : Measure X)).skew_product
    (g := fun x y => g x + y) ((hg.comp measurable_fst).add measurable_snd)
    (Filter.Eventually.of_forall fun x => (measurePreserving_add_left volume (g x)).map_eq)

private theorem plane_inv : Measure.IsAddLeftInvariant (volume : Measure Pt) := by
  rw [Measure.volume_eq_prod]
  infer_instance

private theorem lift_of_aut (S : Pt → Pt) (hs : Aut S)
    (hdet : ∀ x : Raw, (frame (S x.1, S x.2.1, S x.2.2)).det = (frame x).det)
    (hpt : ∀ (x : Raw) (m n : ℤ), (frame (S x.1, S x.2.1, S x.2.2)).point m n =
      S ((frame x).point m n)) : Lifts S := by
  obtain ⟨e,he,he'⟩ := hs.prod (hs.prod hs)
  obtain ⟨d,_,hd⟩ := hs
  refine ⟨e, he, ?_, ?_, ?_⟩
  · intro x
    rw [he']
    change Valid (S x.1, S x.2.1, S x.2.2) ↔ _
    simp only [Valid, hdet]
  · intro x
    rw [he']
    change (frame (S x.1, S x.2.1, S x.2.2)).lattice = _
    ext p
    constructor
    · rintro ⟨m,n,rfl⟩
      exact ⟨_, ⟨m,n,rfl⟩, (hpt x m n).symm⟩
    · rintro ⟨_,⟨m,n,rfl⟩,rfl⟩
      exact ⟨m,n,hpt x m n⟩
  · intro x y heq
    apply d.injective
    rw [hd, hd, heq]

/-- Lift the horizontal shear by applying it to both columns and the shift. -/
theorem liftsA (i : ℝ) : Lifts (A i) := by
  have ha : Aut (A i) := by
    have h := rightAdd (X := ℝ) (Y := ℝ) inferInstance (fun v => -(i * v)) (by fun_prop)
    have h' := Aut.swap.comp (h.comp Aut.swap)
    convert h' using 1
    ext x <;> simp [A]
    ring
  apply lift_of_aut _ ha
  · intro x
    simp only [Frame.det,frame,A]
    ring
  · intro x m n
    ext <;> simp only [Frame.point,frame,A]
    ring

/-- Lift the vertical shear with scale `D`. -/
theorem liftsB (D i : ℝ) : Lifts (B D i) := by
  have hb : Aut (B D i) := by
    have h := rightAdd (X := ℝ) (Y := ℝ) inferInstance (fun v => -(i * v / D)) (by fun_prop)
    convert h using 1
    ext x <;> simp [B]
    ring
  apply lift_of_aut _ hb
  · intro x
    simp only [Frame.det,frame,B]
    ring
  · intro x m n
    ext <;> simp only [Frame.point,frame,B]
    ring

private def basisMap (a b c d : ℝ) (x : Pair) : Pair :=
  ((x.1.1 * a + x.2.1 * c, x.1.2 * a + x.2.2 * c),
   (x.1.1 * b + x.2.1 * d, x.1.2 * b + x.2.2 * d))

private theorem upper_basis (b : ℝ) : Aut (basisMap 1 b 0 1) := by
  have h := rightAdd plane_inv (fun v : Pt => (v.1 * b, v.2 * b)) (by fun_prop)
  convert h using 1
  ext <;> simp [basisMap]

private theorem lower_basis (c : ℝ) : Aut (basisMap 1 0 c 1) := by
  have h := Aut.swap.comp ((upper_basis c).comp Aut.swap)
  convert h using 1
  ext <;> simp [basisMap, add_comm]

/-- Factor the matrix into three elementary shears when its lower left
entry is nonzero. -/
private theorem nonzero_basis (a b c d : ℝ) (h : a * d - b * c = 1) (hc : c ≠ 0) :
    Aut (basisMap a b c d) := by
  have e := (upper_basis ((d - 1) / c)).comp
    ((lower_basis c).comp (upper_basis ((a - 1) / c)))
  have eq (s t : ℝ) : s + (s * ((a - 1)/c) + t) * c =
      s * a + t * c := by field_simp; ring
  have eq' (s t : ℝ) :
      (s * a + t * c) * ((d - 1) / c) + (s * ((a - 1) / c) + t) = s * b + t * d := by
    field_simp
    linear_combination s * h
  convert e using 1
  ext <;> simp only [Function.comp_apply, basisMap, mul_one, mul_zero, add_zero, zero_add, eq, eq']

private theorem aut_basis (a b c d : ℝ) (h : a * d - b * c = 1) : Aut (basisMap a b c d) := by
  by_cases hc : c = 0
  · subst c
    have hd : d ≠ 0 := by intro he; simp [he] at h
    have e := (lower_basis (-1)).comp
      (nonzero_basis (a+b) b d d (by linarith) hd)
    convert e using 1
    ext <;> simp [basisMap] <;> ring
  exact nonzero_basis a b c d h hc

private def replaceFrame (a b c d m n : ℤ) (x : Raw) : Raw :=
  let v := basisMap a b c d (x.1, x.2.1)
  (v.1, v.2, (frame x).point m n)

/-- An integral shift and an orientation preserving integral basis change
preserve the six-dimensional Lebesgue measure. -/
private theorem aut_replace (a b c d m n : ℤ) (h : a * d - b * c = 1) :
    Aut (replaceFrame a b c d m n) := by
  have h₁ := rightAdd plane_inv (fun p : Pair =>
    (p.1.1 * (m : ℝ) + p.2.1 * (n : ℝ), p.1.2 * (m : ℝ) + p.2.2 * (n : ℝ))) (by fun_prop)
  have h₂ := aut_basis a b c d (by exact_mod_cast h)
  have h₃ : Aut (@id Pt) := ⟨MeasurableEquiv.refl _, MeasurePreserving.id _, fun _ => rfl⟩
  obtain ⟨e,he,he'⟩ := (h₂.prod h₃).comp h₁
  let d₀ : (Pair × Pt) ≃ᵐ Raw := MeasurableEquiv.prodAssoc
  have hd : MeasurePreserving d₀ volume volume := measurePreserving_prodAssoc volume volume volume
  refine ⟨(d₀.symm.trans e).trans d₀, hd.comp (he.comp (hd.symm d₀)), ?_⟩
  intro x
  change d₀ (e (d₀.symm x)) = _
  rw [he']
  rfl

private theorem replace_point (x : Raw) (a b c d m n r s : ℤ) :
    (frame (replaceFrame a b c d m n x)).point r s =
    (frame x).point (a * r + b * s + m) (c * r + d * s + n) := by
  ext <;> simp [replaceFrame, basisMap, Frame.point, frame] <;> ring

private theorem replace_related (x : Raw) (a b c d m n : ℤ) (h : a * d - b * c = 1) :
    Related x (replaceFrame a b c d m n x) := by
  unfold Related
  ext p
  constructor
  · rintro ⟨r,s,rfl⟩
    refine ⟨d*(r-m)-b*(s-n), a*(s-n)-c*(r-m), ?_⟩
    rw [replace_point]
    congr 1
    · linear_combination (r-m) * h
    · linear_combination (s-n) * h
  · rintro ⟨r,s,rfl⟩
    exact ⟨_,_,(replace_point x a b c d m n r s).symm⟩

private theorem coordinates {x y : Raw} (h : Related x y) :
    ∃ a b c d m n : ℤ, replaceFrame a b c d m n x = y := by
  have hp (r s : ℤ) : (frame y).point r s ∈ (frame x).lattice := by
    rw [show (frame x).lattice = _ from h]
    exact ⟨r,s,rfl⟩
  obtain ⟨m,n,hu⟩ := hp 0 0
  obtain ⟨p,q,hv⟩ := hp 1 0
  obtain ⟨r,s,hw⟩ := hp 0 1
  refine ⟨p-m,r-m,q-n,s-n,m,n,?_⟩
  simp [Frame.point,frame] at hu hv hw
  have h₁ := congrArg Prod.fst hu
  have h₂ := congrArg Prod.snd hu
  dsimp only at h₁ h₂
  ext <;> simp [replaceFrame, basisMap, Frame.point, frame] <;> linarith

private theorem det_change (x : Raw) (a b c d m n : ℤ) :
    (frame (replaceFrame a b c d m n x)).det =
      (frame x).det * ((a*d-b*c : ℤ) : ℝ) := by
  simp [replaceFrame, basisMap, Frame.det, frame]
  ring

private theorem det_le {x y : Raw} (hx : Valid x) (hy : Valid y) (h : Related x y) :
    (frame x).det ≤ (frame y).det := by
  have hx0 : 0 < (frame x).det := lt_of_lt_of_le zero_lt_one hx.1
  have hy0 : 0 < (frame y).det := lt_of_lt_of_le zero_lt_one hy.1
  obtain ⟨a,b,c,d,m,n,rfl⟩ := coordinates h
  rw [det_change] at hy0 ⊢
  have hk : 0 < ((a*d-b*c : ℤ) : ℝ) := pos_of_mul_pos_right hy0 hx0.le
  have hk' : (0 : ℤ) < a*d-b*c := by exact_mod_cast hk
  apply le_mul_of_one_le_right hx0.le
  exact_mod_cast Int.add_one_le_of_lt hk'

private theorem coordinates_det_one {x y : Raw} (hx : Valid x) (hy : Valid y) (h : Related x y) :
    ∃ a b c d m n : ℤ, a*d - b*c = 1 ∧ replaceFrame a b c d m n x = y := by
  have he := le_antisymm (det_le hx hy h) (det_le hy hx (Eq.symm h))
  have hx0 : 0 < (frame x).det := lt_of_lt_of_le zero_lt_one hx.1
  obtain ⟨a,b,c,d,m,n,rfl⟩ := coordinates h
  refine ⟨a,b,c,d,m,n,?_,rfl⟩
  rw [det_change] at he
  have hh : ((a*d-b*c : ℤ) : ℝ) = 1 := mul_left_cancel₀ hx0.ne' (he.symm.trans (mul_one _).symm)
  exact_mod_cast hh

/-- Countably many volume-preserving changes of representatives generate
precisely the equivalence relation of equal affine lattices on valid frames.
The enumeration may repeat transformations. -/
theorem changes : ∃ f : ℕ → Raw ≃ᵐ Raw, (∀ n, MeasurePreserving (f n) volume volume) ∧
    (∀ x y, Valid x → Valid y → (Related x y ↔ ∃ n, f n x = y)) := by
  let T := {t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ // t.1 * t.2.2.2.1 - t.2.1 * t.2.2.1 = 1}
  have : Nonempty T := ⟨⟨(1,0,0,1,0,0), by norm_num⟩⟩
  obtain ⟨u,hu⟩ := exists_surjective_nat T
  have ha (j : ℕ) := aut_replace (u j).1.1 (u j).1.2.1 (u j).1.2.2.1
    (u j).1.2.2.2.1 (u j).1.2.2.2.2.1 (u j).1.2.2.2.2.2 (u j).2
  unfold Aut at ha
  choose e he he' using ha
  refine ⟨e,he,?_⟩
  intro x y hx hy
  constructor
  · intro h
    obtain ⟨a,b,c,d,m,n,hd,heq⟩ := coordinates_det_one hx hy h
    obtain ⟨j,hj⟩ := hu ⟨(a,b,c,d,m,n),hd⟩
    use j
    rw [he', hj]
    exact heq
  · rintro ⟨j,rfl⟩
    rw [he']
    exact replace_related x _ _ _ _ _ _ (u j).2

end HyperbolicCorners.Shear
