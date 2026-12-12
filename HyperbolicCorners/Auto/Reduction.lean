module

public import HyperbolicCorners.Auto.Frames
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Int.Interval

/-!
# A finite-volume cover for affine lattices

In the reduction argument of §2.3 we minimize the first column among
all oriented bases. This directly supplies a primitive vector and a
completing column. Ties need not be broken here because the conclusion
only requires a cover. After a second reduction along a coordinate axis,
the second column and the shift belong to rectangles of bounded area.
-/

@[expose] public section
noncomputable section
namespace HyperbolicCorners.Shear
open Set MeasureTheory
open scoped ENNReal

private def rebase (F : Frame) (i j k l p q : ℤ) : Frame :=
  ⟨F.a * i + F.b * j, F.a * k + F.b * l, F.c * i + F.d * j,
    F.c * k + F.d * l, F.a * p + F.b * q + F.u, F.c * p + F.d * q + F.v⟩

private theorem rebase_det (F : Frame) {i j k l : ℤ} (h : i * l - j * k = 1) (p q : ℤ) :
    (rebase F i j k l p q).det = F.det := by
  have hh : (i : ℝ) * l - (j : ℝ) * k = 1 := by exact_mod_cast h
  calc
    _ = F.det * ((i : ℝ) * l - (j : ℝ) * k) := by unfold Frame.det rebase; dsimp; ring
    _ = _ := by rw [hh, mul_one]

private theorem rebase_point (F : Frame) (i j k l p q m n : ℤ) :
    (rebase F i j k l p q).point m n =
      F.point (i*m + k*n + p) (j*m + l*n + q) := by
  apply Prod.ext <;> dsimp [Frame.point, rebase] <;> push_cast <;> ring

private theorem rebase_lattice (F : Frame) {i j k l : ℤ} (h : i * l - j * k = 1) (p q : ℤ) :
    F.lattice = (rebase F i j k l p q).lattice := by
  ext x
  constructor
  · rintro ⟨m,n,rfl⟩
    refine ⟨l*(m-p)-k*(n-q), i*(n-q)-j*(m-p), ?_⟩
    rw [rebase_point]
    congr 1
    · calc
        _ = (i*l-j*k)*(m-p)+p := by ring
        _ = m := by rw [h]; ring
    · calc
        _ = (i*l-j*k)*(n-q)+q := by ring
        _ = n := by rw [h]; ring
  · rintro ⟨m,n,rfl⟩
    exact ⟨_, _, (rebase_point F i j k l p q m n).symm⟩

private theorem reduce_real (x y : ℝ) (hy : y ≠ 0) :
    ∃ k : ℤ, |x + y*k| ≤ |y| / 2 := by
  refine ⟨-round (x/y), ?_⟩
  rw [Int.cast_neg, show x + y * -(round (x/y) : ℝ) = y * (x/y - round (x/y)) by
    field_simp; ring, abs_mul]
  exact (mul_le_mul_of_nonneg_left (abs_sub_round _) (abs_nonneg _)).trans_eq (by ring)

private def lengthSq (F : Frame) (p : ℤ × ℤ) : ℝ :=
  (F.a * p.1 + F.b * p.2) ^ 2 + (F.c * p.1 + F.d * p.2) ^ 2

private def size (F : Frame) : ℝ := |F.a| + |F.b| + |F.c| + |F.d|

private theorem coord_bound {x y a b r m : ℝ} (hr : 0 ≤ r) (ha : |a| + |b| ≤ r)
    (hx : x^2 + y^2 ≤ r^2) (hd : 1 ≤ m) :
    |(a*x-b*y)/m| ≤ r^2 := by
  have hx' : |x| ≤ r := abs_le_of_sq_le_sq (by linarith [sq_nonneg y]) hr
  have hy' : |y| ≤ r := abs_le_of_sq_le_sq (by linarith [sq_nonneg x]) hr
  rw [abs_div, abs_of_pos (by linarith : 0 < m)]
  apply (div_le_iff₀ (by linarith : 0 < m)).mpr
  calc
    _ ≤ |a*x| + |b*y| := abs_sub _ _
    _ ≤ |a| * r + |b| * r := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hx' (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hy' (abs_nonneg _))
    _ = (|a| + |b|)*r := by ring
    _ ≤ r^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right ha hr
    _ ≤ r^2 * m := le_mul_of_one_le_right (sq_nonneg _) hd

private theorem finite_radius (F : Frame) (hd : 1 ≤ F.det)
    (p : ℤ × ℤ) (hp : lengthSq F p ≤ F.a^2 + F.c^2) :
    p ∈ Finset.Icc (-⌈size F ^ 2⌉) ⌈size F ^ 2⌉ ×ˢ Finset.Icc (-⌈size F ^ 2⌉) ⌈size F ^ 2⌉ := by
  have hsize : 0 ≤ size F := by unfold size; positivity
  have hs₀ : |F.a| + |F.c| ≤ size F := by
    unfold size
    linarith [abs_nonneg F.b, abs_nonneg F.d]
  have hs₁ : |F.d| + |F.b| ≤ size F := by
    unfold size
    linarith [abs_nonneg F.a, abs_nonneg F.c]
  have hs : F.a^2 + F.c^2 ≤ size F ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hs₀ 2
    rw [add_sq, sq_abs, sq_abs] at h
    linarith [mul_nonneg (abs_nonneg F.a) (abs_nonneg F.c)]
  let x := F.a * p.1 + F.b * p.2
  let y := F.c * p.1 + F.d * p.2
  have hxy : x^2 + y^2 ≤ size F ^ 2 := hp.trans hs
  have hd' : F.det ≠ 0 := by linarith
  have h₁ : |(p.1 : ℝ)| ≤ size F ^ 2 := by
    have h := coord_bound hsize hs₁ hxy hd
    rwa [show (F.d * x - F.b * y) / F.det = (p.1 : ℝ) by
      apply (div_eq_iff hd').mpr; unfold x y Frame.det; ring] at h
  have h₂ : |(p.2 : ℝ)| ≤ size F ^ 2 := by
    have h := coord_bound hsize hs₀ (show y^2 + x^2 ≤ size F ^ 2 by rw [add_comm]; exact hxy) hd
    rwa [show (F.a * y - F.c * x) / F.det = (p.2 : ℝ) by
      apply (div_eq_iff hd').mpr; unfold x y Frame.det; ring] at h
  have hb (m : ℤ) (hm : |(m : ℝ)| ≤ size F ^ 2) :
      m ∈ Finset.Icc (-⌈size F ^ 2⌉) ⌈size F ^ 2⌉ := by
    refine Finset.mem_Icc.mpr ?_
    exact_mod_cast abs_le.mp (hm.trans (Int.le_ceil _))
  exact Finset.mem_product.mpr ⟨hb _ h₁, hb _ h₂⟩

private theorem minimal_basis (F : Frame) (hd : 1 ≤ F.det) :
    ∃ G : Frame, F.lattice = G.lattice ∧ G.det = F.det ∧
      ∀ t : ℤ, G.a^2 + G.c^2 ≤ (G.b + G.a*t)^2 + (G.d + G.c*t)^2 := by
  classical
  let I := Finset.Icc (-⌈size F ^ 2⌉ : ℤ) ⌈size F ^ 2⌉
  let S := (I ×ˢ I).filter fun r => ∃ k l : ℤ, r.1*l - r.2*k = 1
  have h₀ : (1, 0) ∈ S := by
    refine Finset.mem_filter.mpr ⟨finite_radius F hd (1, 0) ?_, 0, 1, by simp⟩
    simp [lengthSq]
  obtain ⟨⟨i,j⟩, hij, hmin⟩ := S.exists_min_image (lengthSq F) ⟨(1,0),h₀⟩
  obtain ⟨k, l, hk⟩ := (Finset.mem_filter.mp hij).2
  have hk' : i*l - j*k = 1 := hk
  have hbase : lengthSq F (i,j) ≤ F.a^2 + F.c^2 := by
    simpa [lengthSq] using hmin (1, 0) h₀
  refine ⟨rebase F i j k l 0 0, rebase_lattice F hk' 0 0, rebase_det F hk' 0 0, ?_⟩
  intro t
  have h : lengthSq F (i,j) ≤ lengthSq F (k+i*t,l+j*t) := by
    by_cases h : lengthSq F (k+i*t,l+j*t) ≤ F.a^2 + F.c^2
    · refine hmin _ (Finset.mem_filter.mpr ⟨finite_radius F hd _ h, -i, -j, ?_⟩)
      change (k+i*t)* -j - (l+j*t)* -i = 1
      rw [← hk']
      ring
    exact hbase.trans (le_of_not_ge h)
  dsimp [lengthSq] at h
  dsimp [rebase]
  push_cast at h
  exact h.trans_eq (by ring)

private theorem col_pos {F : Frame} (hd : 1 ≤ |F.det|) : 0 < F.a^2 + F.c^2 := by
  by_contra! h
  have ha : F.a = 0 := by nlinarith [sq_nonneg F.c]
  have hc : F.c = 0 := by nlinarith [sq_nonneg F.a]
  simp [Frame.det, ha, hc] at hd
  linarith

private theorem minimal_size (F : Frame) (hd : 1 ≤ F.det) (hd' : F.det ≤ 2)
    (hmin : ∀ t : ℤ, F.a^2 + F.c^2 ≤ (F.b + F.a*t)^2 + (F.d + F.c*t)^2) :
    F.a^2 + F.c^2 ≤ 3 := by
  let u := F.a^2 + F.c^2
  have hu : 0 < u := col_pos (hd.trans (le_abs_self _))
  obtain ⟨t, ht⟩ := reduce_real (F.a*F.b + F.c*F.d) u hu.ne'
  rw [abs_of_pos hu] at ht
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at h₁
  have h₂ : F.det^2 ≤ 2^2 := pow_le_pow_left₀ (by linarith) hd' 2
  have hid : u*((F.b + F.a*t)^2 + (F.d + F.c*t)^2) =
      (F.a*F.b + F.c*F.d + u*t)^2 + F.det^2 := by unfold u Frame.det; ring
  have h₃ : u * u ≤ u*((F.b + F.a*t)^2 + (F.d + F.c*t)^2) :=
    mul_le_mul_of_nonneg_left (hmin _) hu.le
  change u ≤ 3
  nlinarith only [h₁, h₂, hid, h₃, sq_nonneg (u-3)]

private def baseSquare : Set (ℝ × ℝ) := Icc (-2) 2 ×ˢ Icc (-2) 2

private def rectangle (a : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.1| ≤ |a| ∧ |p.2| ≤ 6 / |a|}

private def core : Set Raw :=
  {x | x.1 ∈ baseSquare ∧ x.2.1 ∈ rectangle x.1.1 ∧ x.2.2 ∈ rectangle x.1.1}

private theorem rectangle_volume (a : ℝ) :
    volume (rectangle a) ≤ ENNReal.ofReal 24 := by
  have hr : rectangle a = Icc (-|a|) |a| ×ˢ Icc (-(6 / |a|)) (6 / |a|) := by
    ext x
    exact and_congr abs_le abs_le
  rw [hr, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith [abs_nonneg a])]
  apply ENNReal.ofReal_le_ofReal
  by_cases ha : |a| = 0
  · rw [ha]; norm_num
  · apply le_of_eq
    field_simp
    ring

private theorem base_meas : MeasurableSet baseSquare :=
  measurableSet_Icc.prod measurableSet_Icc

private theorem core_meas : MeasurableSet core := by
  have hr (f : Raw → ℝ × ℝ) (hf : Measurable f) :
      MeasurableSet {x : Raw | f x ∈ rectangle x.1.1} :=
    (measurableSet_le (continuous_abs.measurable.comp hf.fst)
      (continuous_abs.measurable.comp measurable_fst.fst)).inter
      (measurableSet_le (continuous_abs.measurable.comp hf.snd)
        (measurable_const.div (continuous_abs.measurable.comp measurable_fst.fst)))
  exact (measurable_fst base_meas).inter
    ((hr _ measurable_snd.fst).inter (hr _ measurable_snd.snd))

private theorem core_finite : volume core < ⊤ := by
  have hbase : volume baseSquare ≠ ⊤ :=
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  rw [Measure.volume_eq_prod, Measure.prod_apply core_meas]
  let C := ENNReal.ofReal 24 * ENNReal.ofReal 24
  refine lt_of_le_of_lt (b := ∫⁻ y : ℝ × ℝ, baseSquare.indicator (fun _ => C) y) ?_ ?_
  · apply lintegral_mono
    intro y
    dsimp only
    by_cases h : y ∈ baseSquare
    · have hpre : Prod.mk y ⁻¹' core = rectangle y.1 ×ˢ rectangle y.1 := by
        ext p
        simp [core, h]
      rw [hpre, Measure.volume_eq_prod, Measure.prod_prod, indicator_of_mem h]
      exact mul_le_mul' (rectangle_volume _) (rectangle_volume _)
    · have hpre : Prod.mk y ⁻¹' core = ∅ := by
        ext p
        simp [core, h]
      rw [hpre, measure_empty]
      exact zero_le
  · rw [lintegral_indicator base_meas, setLIntegral_const]
    exact (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      hbase).lt_top

private theorem rectangle_mem {a c b d : ℝ} (ha : a ≠ 0) (h₁ : |a| ≤ 2)
    (h₂ : |c| ≤ 2) (hb : |b| ≤ |a|) (hd : |a*d-b*c| ≤ 2) :
    (b,d) ∈ rectangle a := by
  refine ⟨hb, (le_div_iff₀ (abs_pos.mpr ha)).mpr ?_⟩
  change |d| * |a| ≤ 6
  rw [mul_comm, ← abs_mul]
  calc
    |a*d| = |(a*d-b*c) + b*c| := by rw [sub_add_cancel]
    _ ≤ |a*d-b*c| + |b*c| := abs_add_le _ _
    _ ≤ 2 + 2*2 := by
      rw [abs_mul]
      exact add_le_add hd (mul_le_mul (hb.trans h₁) h₂ (abs_nonneg _) (by norm_num))
    _ = _ := by norm_num

private def coords (F : Frame) : Raw := ((F.a,F.c),(F.b,F.d),(F.u,F.v))

private theorem axis_reduce (F : Frame) (ha : F.a ≠ 0)
    (hd : 1 ≤ |F.det|) (hd' : |F.det| ≤ 2) (hs : F.a^2 + F.c^2 ≤ 3) :
    ∃ z ∈ core, (frame z).det = F.det ∧ F.lattice = (frame z).lattice := by
  have ha' : |F.a| ≤ 2 := abs_le_of_sq_le_sq (by linarith [sq_nonneg F.c]) (by norm_num)
  have hc' : |F.c| ≤ 2 := abs_le_of_sq_le_sq (by linarith [sq_nonneg F.a]) (by norm_num)
  have hnd : F.det ≠ 0 := abs_ne_zero.mp (by linarith)
  obtain ⟨k, hk⟩ := reduce_real F.b F.a ha
  obtain ⟨q, hq⟩ := reduce_real (F.a * F.v - F.u * F.c) F.det hnd
  obtain ⟨p, hp⟩ := reduce_real (F.u + F.b*q) F.a ha
  let G := rebase F 1 0 k 1 p q
  have he : (1:ℤ)*1 - 0*k = 1 := by simp
  have hdet : G.det = F.det := rebase_det F he p q
  have hsame : F.lattice = G.lattice := rebase_lattice F he p q
  have ha₀ : G.a = F.a := by simp [G, rebase]
  have hc₀ : G.c = F.c := by simp [G, rebase]
  have hb : |G.b| ≤ |F.a| := by
    rw [show G.b = F.b + F.a*k by simp [G, rebase, add_comm]]
    linarith [abs_nonneg F.a]
  have hu : |G.u| ≤ |F.a| := by
    rw [show G.u = F.u + F.b*q + F.a*p by dsimp [G, rebase]; ring]
    linarith [abs_nonneg F.a]
  have hdet₁ : |F.a * G.d - G.b * F.c| ≤ 2 := by
    rw [← ha₀, ← hc₀]
    change |G.det| ≤ 2; rw [hdet]; exact hd'
  have hdet₂ : |F.a * G.v - G.u * F.c| ≤ 2 := by
    rw [show F.a * G.v - G.u * F.c = F.a * F.v - F.u * F.c + F.det * q by
      dsimp [G, rebase, Frame.det]; ring]
    linarith
  refine ⟨coords G, ?_, hdet, hsame⟩
  change (G.a,G.c) ∈ baseSquare ∧ (G.b,G.d) ∈ rectangle G.a ∧ (G.u,G.v) ∈ rectangle G.a
  rw [ha₀, hc₀]
  exact ⟨⟨abs_le.mp ha', abs_le.mp hc'⟩, rectangle_mem ha ha' hc' hb hdet₁,
    rectangle_mem ha ha' hc' hu hdet₂⟩

private def swapRows : Raw → Raw := Prod.map Prod.swap (Prod.map Prod.swap Prod.swap)

private theorem swap_preserving : MeasurePreserving swapRows volume volume := by
  have h : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume :=
    Measure.measurePreserving_swap
  exact h.prod (h.prod h)

private theorem swap_det (x : Raw) : (frame (swapRows x)).det = -(frame x).det := by
  dsimp [frame, Frame.det, swapRows]
  ring

private theorem swap_lattice (x : Raw) :
    (frame (swapRows x)).lattice = Prod.swap ⁻¹' (frame x).lattice := by
  ext p
  constructor
  · rintro ⟨i,j,rfl⟩
    exact ⟨i,j,rfl⟩
  · rintro ⟨i,j,h⟩
    exact ⟨i,j,congrArg Prod.swap h⟩

/-- All affine frames of determinant between one and two admit a representative
in a fixed measurable set of finite six-dimensional volume. -/
theorem reduction :
    ∃ T : Set Raw, MeasurableSet T ∧ volume T ≠ ⊤ ∧
      (∀ x, Valid x → ∃ y ∈ T, Valid y ∧ Related x y) := by
  refine ⟨core ∪ swapRows ⁻¹' core, core_meas.union (swap_preserving.measurable core_meas),
    (measure_union_lt_top core_finite ?_).ne, ?_⟩
  · rw [swap_preserving.measure_preimage core_meas.nullMeasurableSet]
    exact core_finite
  rintro x ⟨hx,hx'⟩
  obtain ⟨G, hL, hdet, hmin⟩ := minimal_basis (frame x) hx
  have hd : 1 ≤ G.det := by rw [hdet]; exact hx
  have hd' : G.det ≤ 2 := by rw [hdet]; exact hx'
  have hg := minimal_size G hd hd' hmin
  have ha : 1 ≤ |G.det| := hd.trans (le_abs_self _)
  have hb : |G.det| ≤ 2 := by rw [abs_of_pos (by linarith : 0 < G.det)]; exact hd'
  by_cases h : G.a ≠ 0
  · obtain ⟨y, hy, he, he'⟩ := axis_reduce G h ha hb hg
    refine ⟨y, Or.inl hy, ?_, hL.trans he'⟩
    unfold Valid
    rw [he]
    exact ⟨hd, hd'⟩
  · have hc : G.c ≠ 0 := by
      intro hc
      have hh := col_pos ha
      rw [not_ne_iff.mp h, hc] at hh
      norm_num at hh
    let H := frame (swapRows (coords G))
    have hdH : H.det = -G.det := swap_det (coords G)
    have hH : |H.det| = |G.det| := by rw [hdH, abs_neg]
    have hsH : H.a^2 + H.c^2 ≤ 3 := by
      change G.c^2 + G.a^2 ≤ 3
      rw [add_comm]; exact hg
    obtain ⟨z, hz, he, he'⟩ := axis_reduce H hc (ha.trans_eq hH.symm) (hH.le.trans hb) hsH
    refine ⟨swapRows z, Or.inr hz, ?_, ?_⟩
    · unfold Valid
      rw [swap_det, he, hdH, neg_neg]
      exact ⟨hd, hd'⟩
    · unfold Related
      rw [swap_lattice, ← he']
      unfold H
      rw [swap_lattice]
      exact hL

end HyperbolicCorners.Shear
