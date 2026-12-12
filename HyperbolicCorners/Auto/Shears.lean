module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The two shears in §2

The determinant and size estimates below are stated in coordinates.  For Q ≥ 4
we allow the bound on the representatives to grow all the way to Q.  Thus any
fixed bounded region in the paper eventually satisfies the hypotheses.
-/

@[expose] public section

noncomputable section

namespace HyperbolicCorners.Shear

def A (i : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 - i * p.2, p.2)

def B (D i : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.2 - i * p.1 / D)

def W (Q η : ℝ) : Set (ℝ × ℝ) :=
  {p | 1 / Q ^ 3 < p.2 ∧ p.2 < 1 / Q ^ 2 ∧ |p.1 * p.2| < η}

def E (Q η : ℝ) : Set (ℝ × ℝ) :=
  {p | Q ^ 3 < p.1 ∧ p.1 < Q ^ 8 ∧ |p.1 * p.2| < 2 * η}

def Good (Q η : ℝ) (L : Set (ℝ × ℝ)) : Prop :=
  (L ∩ W Q η).Nonempty ∧ Disjoint L (E Q η)

/-- The exact identity behind the choice of shears. -/
theorem cancel {s z D : ℝ} (hD : 0 < D) (hsz : s * z = D) (a b : ℝ) :
    B D z (A (-s) (a, b)) = (a + s * b, -a / s) := by
  have hs : s ≠ 0 := left_ne_zero_of_mul (hsz ▸ hD.ne' : s * z ≠ 0)
  apply Prod.ext
  · dsimp [A, B]
    ring
  · dsimp [A, B]
    field_simp
    rw [← hsz]
    ring

private theorem absMul {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private theorem absAdd {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x + y| ≤ X + Y :=
  (abs_add_le ..).trans (add_le_add hx hy)

private theorem absSub {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x - y| ≤ X + Y := by
  rw [sub_eq_add_neg]
  exact absAdd hx (by rwa [abs_neg])

variable {Q η s z h k a b X Y r : ℝ}

private theorem windowBounds (hQ : 4 ≤ Q) (hη : η ≤ 1) (hw : (a, b) ∈ W Q η) :
    |a| ≤ Q ^ 3 ∧ |b| ≤ 1 / Q ∧ |b| ≤ 1 := by
  have hq : 1 ≤ Q := by linarith
  have hq0 : 0 < Q := by linarith
  obtain ⟨hb₁, hb₂, hab⟩ := hw
  change 1 / Q ^ 3 < b at hb₁
  change b < 1 / Q ^ 2 at hb₂
  change |a * b| < η at hab
  have hb : 0 < b := lt_trans (by positivity) hb₁
  have hq2 : Q ≤ Q ^ 2 := by
    simpa only [pow_one] using pow_le_pow_right₀ hq (show 1 ≤ (2 : ℕ) by decide)
  have hbb : |b| ≤ 1 / Q := by
    rw [abs_of_pos hb]
    exact hb₂.le.trans (div_le_div_of_nonneg_left zero_le_one hq0 hq2)
  refine ⟨?_, hbb, hbb.trans ((div_le_iff₀ hq0).mpr (by simpa using hq))⟩
  apply le_of_mul_le_mul_right _ hb
  rw [abs_mul, abs_of_pos hb] at hab
  exact (hab.le.trans hη).trans (by simpa [mul_comm] using ((div_lt_iff₀ (by positivity : 0 < Q ^ 3)).mp hb₁).le)

/-- Bound the first coordinate in the target region, allowing a residual
of magnitude at most 2Q³ in the relation X = sb + r. -/
private theorem position (hQ : 4 ≤ Q) (hw : (a, b) ∈ W Q η)
    (hs : Q ^ 7 ≤ s) (hs' : s ≤ Q ^ 9) (hr : |X - s * b| ≤ 2 * Q ^ 3) :
    Q ^ 3 < X ∧ X < Q ^ 8 ∧ |X| ≤ 2 * Q ^ 7 := by
  have hq : 1 ≤ Q := by linarith
  have hq0 : 0 < Q := by linarith
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hb₁ : 1 / Q ^ 3 < b := hw.1
  have hb₂ : b < 1 / Q ^ 2 := hw.2.1
  have hl : Q ^ 4 ≤ s * b := by
    calc
      Q ^ 4 = Q ^ 7 * (1 / Q ^ 3) := by field_simp
      _ ≤ s * b := mul_le_mul hs hb₁.le (by positivity) hs0.le
  have hu : s * b ≤ Q ^ 7 := by
    calc
      s * b ≤ Q ^ 9 * (1 / Q ^ 2) := mul_le_mul hs' hb₂.le (by linarith [show 0 < 1 / Q ^ 3 by positivity]) (by positivity)
      _ = Q ^ 7 := by field_simp
  have hp3 : 0 < Q ^ 3 := by positivity
  have hp7 : 0 < Q ^ 7 := by positivity
  have hx : Q ^ 3 < X := by
    linarith only [hl, (abs_le.mp hr).1, mul_le_mul_of_nonneg_right hQ hp3.le, hp3]
  have h47 : Q ^ 4 ≤ Q ^ 7 := pow_le_pow_right₀ hq (by decide)
  have hx' : X ≤ 2 * Q ^ 7 := by
    linarith only [hu, (abs_le.mp hr).2, h47, mul_le_mul_of_nonneg_right hQ hp3.le, hp3]
  refine ⟨hx, ?_, by rwa [abs_of_pos (hp3.trans hx)]⟩
  linarith only [hx', mul_le_mul_of_nonneg_right hQ hp7.le, hp7]

/-- With r = X - sb, this separates both rounding errors and the error in
the second coordinate. -/
theorem productIdentity (hq : 0 < Q) (hs : 0 < s) (hsz : s * z = Q ^ 16)
    (hr : r = X - s * b) (a k Y : ℝ) :
    X * (Y - k * X / Q ^ 16) + a * b =
      (a - r) * b - r * r / s + X * (Y - b) + (z - k) * (X * X) / Q ^ 16 := by
  have hz : z / Q ^ 16 = 1 / s := by
    rw [div_eq_div_iff (by positivity) hs.ne']
    linarith
  rw [hr]
  calc
    _ = (a - (X - s * b)) * b - (X - s * b) * (X - s * b) / s +
          X * (Y - b) + ((1 / s) - k / Q ^ 16) * (X * X) := by field_simp; ring
    _ = _ := by rw [← hz]; ring

/-- Transfer a point of W through a rounded shear and a perturbation
of both coordinates. The loss is at most 12/Q. -/
theorem transfer (hQ : 4 ≤ Q) (hη : η ≤ 1) (hsmall : 12 / Q ≤ η)
    (hw : (a, b) ∈ W Q η) (hs : Q ^ 7 ≤ s) (hs' : s ≤ Q ^ 9)
    (hsz : s * z = Q ^ 16) (hh : |s - h| < 1) (hk : |z - k| < 1)
    (hX : |X - (a + h * b)| ≤ 1 / Q ^ 8) (hY : |Y - b| ≤ 1 / Q ^ 8) :
    B (Q ^ 16) k (X, Y) ∈ E Q η := by
  have hq : 1 ≤ Q := by linarith
  have hq0 : 0 < Q := by linarith
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hq8 : Q ≤ Q ^ 8 := by
    simpa only [pow_one] using pow_le_pow_right₀ hq (show 1 ≤ (8 : ℕ) by decide)
  obtain ⟨ha, hb, hb'⟩ := windowBounds hQ hη hw
  let r := X - s * b
  have har : |a - r| ≤ 2 / Q := by
    rw [show a - r = (s - h) * b - (X - (a + h * b)) by dsimp [r]; ring]
    have hX' := hX.trans (div_le_div_of_nonneg_left zero_le_one hq0 hq8)
    exact (absSub (absMul hh.le hb) hX').trans (by apply le_of_eq; ring)
  have hr : |r| ≤ 2 * Q ^ 3 := by
    have h2 : 2 / Q ≤ 1 := (div_le_iff₀ hq0).mpr (by linarith)
    have h3 : 1 ≤ Q ^ 3 := one_le_pow₀ hq
    have hsum := absSub ha har
    rw [sub_sub_cancel] at hsum
    linarith only [hsum, h2, h3]
  obtain ⟨hlo, hhi, hx⟩ := position hQ hw hs hs' hr
  refine ⟨hlo, hhi, ?_⟩
  change |X * (Y - k * X / Q ^ 16)| < 2 * η
  have h₁ : |(a - r) * b| ≤ 2 / Q := (absMul har hb').trans (by rw [mul_one])
  have h₂ : |r * r / s| ≤ 4 / Q := by
    rw [abs_div, abs_of_pos hs0]
    calc
      _ ≤ (2 * Q ^ 3 * (2 * Q ^ 3)) / Q ^ 7 :=
        div_le_div₀ (by positivity) (absMul hr hr) (by positivity) hs
      _ = 4 / Q := by field_simp; ring
  have h₃ : |X * (Y - b)| ≤ 2 / Q :=
    (absMul hx hY).trans (by apply le_of_eq; field_simp)
  have h₄ : |(z - k) * (X * X) / Q ^ 16| ≤ 4 / Q := by
    rw [abs_div, abs_of_pos (by positivity : 0 < Q ^ 16)]
    calc
      _ ≤ (1 * (2 * Q ^ 7 * (2 * Q ^ 7))) / Q ^ 16 :=
        div_le_div_of_nonneg_right (absMul hk.le (absMul hx hx)) (by positivity)
      _ = 4 / Q ^ 2 := by field_simp; ring
      _ ≤ 4 / Q := div_le_div_of_nonneg_left (by norm_num) hq0 (by
        simpa only [pow_one] using pow_le_pow_right₀ hq (show 1 ≤ (2 : ℕ) by decide))
  have herr := absAdd (absAdd (absSub h₁ h₂) h₃) h₄
  rw [← productIdentity hq0 hs0 hsz (show r = X - s * b by rfl) a k Y] at herr
  have hab : |a * b| < η := hw.2.2
  -- Subtract the actual size of ab, keeping the strict inequality.
  have ht := absSub herr (le_refl |a * b|)
  rw [add_sub_cancel_right] at ht
  linarith only [ht, hab, hsmall, show 2 / Q + 4 / Q + 2 / Q + 4 / Q = 12 / Q by ring]

/-- Six coordinates of an affine lattice representative. -/
structure Frame where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  u : ℝ
  v : ℝ

def Frame.det (G : Frame) : ℝ := G.a * G.d - G.b * G.c

def Frame.point (G : Frame) (m n : ℤ) : ℝ × ℝ :=
  (G.a * m + G.b * n + G.u, G.c * m + G.d * n + G.v)

def Frame.lattice (G : Frame) : Set (ℝ × ℝ) :=
  {p | ∃ m n : ℤ, G.point m n = p}

def Frame.bounded (G : Frame) (Q : ℝ) : Prop :=
  |G.a| ≤ Q ∧ |G.b| ≤ Q ∧ |G.c| ≤ Q ∧ |G.d| ≤ Q ∧ |G.u| ≤ Q ∧ |G.v| ≤ Q

def Frame.close (G H : Frame) (ε : ℝ) : Prop :=
  |H.a - G.a| ≤ ε ∧ |H.b - G.b| ≤ ε ∧ |H.c - G.c| ≤ ε ∧
  |H.d - G.d| ≤ ε ∧ |H.u - G.u| ≤ ε ∧ |H.v - G.v| ≤ ε

/-- A bound for either coordinate obtained from Cramer's rule. -/
private theorem indexBound {w d f g x y : ℝ}
    (hQ : 4 ≤ Q) (hd : 1 ≤ d) (hf : |f| ≤ Q) (hg : |g| ≤ Q)
    (hx : |x| ≤ Q ^ 8 + Q) (hy : |y| ≤ Q ^ 8 + Q) (he : d * w = f * x - g * y) :
    |w| ≤ Q ^ 10 := by
  have hq : 1 ≤ Q := by linarith
  have hq0 : 0 < Q := by linarith
  have hq8 : Q ≤ Q ^ 8 := by
    simpa only [pow_one] using pow_le_pow_right₀ hq (show 1 ≤ (8 : ℕ) by decide)
  calc
    |w| ≤ |d * w| := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ d)]
      exact le_mul_of_one_le_left (abs_nonneg _) hd
    _ ≤ Q * (Q ^ 8 + Q) + Q * (Q ^ 8 + Q) := by
      rw [he]
      exact absSub (absMul hf hx) (absMul hg hy)
    _ ≤ Q ^ 10 := by
      linarith only [mul_le_mul_of_nonneg_left hq8 hq0.le,
        mul_le_mul_of_nonneg_right hQ (show 0 ≤ Q ^ 9 by positivity)]

private theorem rowError {f g u f' g' u' m n : ℝ}
    (hQ : 4 ≤ Q) (hm : |m| ≤ Q ^ 10) (hn : |n| ≤ Q ^ 10)
    (hf : |f' - f| ≤ 1 / (Q ^ 16) ^ 2)
    (hg : |g' - g| ≤ 1 / (Q ^ 16) ^ 2)
    (hu : |u' - u| ≤ 1 / (Q ^ 16) ^ 2) :
    |f' * m + g' * n + u' - (f * m + g * n + u)| ≤ 1 / Q ^ 8 := by
  have hq : 1 ≤ Q := by linarith
  have hq0 : 0 < Q := by linarith
  rw [show f' * m + g' * n + u' - (f * m + g * n + u) =
            (f' - f) * m + (g' - g) * n + (u' - u) by ring]
  apply (absAdd (absAdd (absMul hf hm) (absMul hg hn)) hu).trans
  have h₁ : 1 ≤ Q ^ 10 := one_le_pow₀ hq
  have h₂ : Q ^ 11 ≤ Q ^ 24 := pow_le_pow_right₀ hq (by decide)
  have h₃ := mul_le_mul_of_nonneg_right hQ (show 0 ≤ Q ^ 10 by positivity)
  field_simp
  linarith only [h₁, h₂, h₃]

/-- Points with coordinates at most Q⁸ in absolute value have matching
points in the other lattice to accuracy Q⁻⁸. -/
theorem matchPoint {G H : Frame}
    (hQ : 4 ≤ Q) (hd : 1 ≤ G.det) (hG : G.bounded Q)
    (hclose : G.close H (1 / (Q ^ 16) ^ 2))
    (hmem : (X, Y) ∈ G.lattice) (hX : |X| ≤ Q ^ 8) (hY : |Y| ≤ Q ^ 8) :
    ∃ p ∈ H.lattice, |p.1 - X| ≤ 1 / Q ^ 8 ∧ |p.2 - Y| ≤ 1 / Q ^ 8 := by
  obtain ⟨m, n, hp⟩ := hmem
  obtain ⟨ha, hb, hc, hgd, hu, hv⟩ := hG
  obtain ⟨ha', hb', hc', hd', hu', hv'⟩ := hclose
  have hx : G.a * m + G.b * n + G.u = X := congrArg Prod.fst hp
  have hy : G.c * m + G.d * n + G.v = Y := congrArg Prod.snd hp
  have dx := absSub hX hu
  have dy := absSub hY hv
  have hm : |(m : ℝ)| ≤ Q ^ 10 := by
    apply indexBound hQ hd hgd hb dx dy
    rw [← hx, ← hy]
    unfold Frame.det
    ring
  have hn : |(n : ℝ)| ≤ Q ^ 10 := by
    apply indexBound hQ hd ha hc dy dx
    rw [← hx, ← hy]
    unfold Frame.det
    ring
  refine ⟨H.point m n, ⟨m, n, rfl⟩, ?_, ?_⟩
  · rw [← hx]
    exact rowError hQ hm hn ha' hb' hu'
  · rw [← hy]
    exact rowError hQ hm hn hc' hd' hv'

/-- The matching condition on an edge.  It only requires the determinant
lower bound and a bound on the first representative. -/
def Matched (Q i : ℝ) (L R : Set (ℝ × ℝ)) : Prop :=
  ∃ G H : Frame, G.lattice = A i '' L ∧ H.lattice = B (Q ^ 16) i '' R ∧
    1 ≤ G.det ∧ G.bounded Q ∧ G.close H (1 / (Q ^ 16) ^ 2)

/-- The geometric exclusion in Lemma 2.  For a reversed traversal
interchange the two increments and the two label differences. -/
theorem twoShearExclusion {i : ℝ} {L R : Set (ℝ × ℝ)}
    (hQ : 4 ≤ Q) (hη : η ≤ 1) (hsmall : 12 / Q ≤ η)
    (hedge : Matched Q i L R) (hleft : Good Q η (A (i + h) '' L))
    (hright : Good Q η (B (Q ^ 16) (i + k) '' R))
    (hs : Q ^ 7 ≤ s) (hs' : s ≤ Q ^ 9)
    (hsz : s * z = Q ^ 16) (hh : |s - h| < 1) (hk : |z - k| < 1) : False := by
  obtain ⟨G, H, eG, eH, hd, hG, hclose⟩ := hedge
  obtain ⟨⟨a, b⟩, ⟨p, hp, ep⟩, hw⟩ := hleft.1
  have hmem : (a + h * b, b) ∈ G.lattice := by
    rw [eG]
    refine ⟨p, hp, ?_⟩
    have e1 : p.1 - (i + h) * p.2 = a := congrArg Prod.fst ep
    have e2 : p.2 = b := congrArg Prod.snd ep
    apply Prod.ext
    · dsimp [A]
      rw [← e1, ← e2]
      ring
    · exact e2
  obtain ⟨ha, _, hb⟩ := windowBounds hQ hη hw
  have hq : 1 ≤ Q := by linarith
  have hq0 : 0 < Q := by linarith
  have h3 : 1 ≤ Q ^ 3 := one_le_pow₀ hq
  have h8 : 1 ≤ Q ^ 8 := one_le_pow₀ hq
  have hr : |a + h * b - s * b| ≤ 2 * Q ^ 3 := by
    rw [show a + h * b - s * b = a - (s - h) * b by ring]
    exact (absSub ha (absMul hh.le hb)).trans (by linarith only [h3])
  obtain ⟨hlo, hhi, _⟩ := position hQ hw hs hs' hr
  have hx : |a + h * b| ≤ Q ^ 8 := by
    rw [abs_of_pos (lt_trans (by positivity : 0 < Q ^ 3) hlo)]
    exact hhi.le
  obtain ⟨⟨x, y⟩, hxy, dx, dy⟩ := matchPoint hQ hd hG hclose hmem hx (hb.trans h8)
  rw [eH] at hxy
  obtain ⟨q, hqR, eq⟩ := hxy
  apply Set.disjoint_left.mp hright.2 _ (transfer hQ hη hsmall hw hs hs' hsz hh hk dx dy)
  refine ⟨q, hqR, ?_⟩
  rw [← eq]
  apply Prod.ext
  · rfl
  · dsimp [B]
    ring

/-- For every positive fixed α the required error margin holds for all
sufficiently large Q, with an explicit sufficient threshold. -/
theorem etaBounds {α : ℝ} (hα : 0 < α) (hQ : 4 ≤ Q)
    (hbig : Real.exp α ≤ Q) (hlarge : (24 / α) ^ 2 ≤ Q) :
    α / Real.log Q ≤ 1 ∧ 12 / Q ≤ α / Real.log Q := by
  have hq : 0 < Q := by linarith
  have hlog : 0 < Real.log Q := Real.log_pos (by linarith)
  have hlam := Real.log_le_log (Real.exp_pos α) hbig
  rw [Real.log_exp] at hlam
  refine ⟨(div_le_iff₀ hlog).mpr (by simpa using hlam), ?_⟩
  have hc : 0 < 24 / α := by positivity
  have h₁ := Real.log_le_sub_one_of_pos hc
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hq hc)
  rw [Real.log_div hq.ne' hc.ne'] at h₂
  have h₃ : 24 / α ≤ Q / (24 / α) := (le_div_iff₀ hc).mpr (by rwa [← sq])
  have h₄ : Q / (24 / α) = α * Q / 24 := by field_simp
  apply (div_le_div_iff₀ hq hlog).mpr
  linarith only [h₁, h₂, h₃, h₄]

end HyperbolicCorners.Shear
