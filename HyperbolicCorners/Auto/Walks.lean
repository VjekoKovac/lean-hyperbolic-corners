module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Five interleaved walks and exclusion of corners

This file formalizes the deterministic part of §2.1 of Bulj and Kovač.
A single integer-indexed state function represents the five walks. An edge at
time `j` leads to the state at time `j + 5`. Labels are stored in units of four.
-/

@[expose] public section

namespace HyperbolicCorners

/-- The properties of the graph in Lemma 2 used for exclusion. The label
on an edge `u i v` is `4 * i`. The two last edges are incident at the two
ends of the first edge, respectively. -/
structure WalkGraph (V : Type) (Q : ℝ) where
  edge : V → ℤ → V → Prop
  symm : ∀ {u v i}, edge u i v → edge v i u
  unique : ∀ {u v w i}, edge u i v → edge u i w → v = w
  bounds : ∀ {u v i}, edge u i v → 0 ≤ 4 * (i : ℝ) ∧ 4 * (i : ℝ) ≤ Q ^ 16
  excludes : ∀ {u v w r i l m}, edge u i v → edge u l w → edge v m r →
    ∀ {s z : ℝ}, s * z = Q ^ 16 → Q ^ 7 ≤ s → s ≤ Q ^ 9 → Q ^ 7 ≤ z → z ≤ Q ^ 9 →
    |s - (4 * (l : ℝ) - 4 * (i : ℝ))| < 1 → |z - (4 * (m : ℝ) - 4 * (i : ℝ))| < 1 →
    False

/-- The finite graph input of Lemma 2. A positive integer degree can be
specified by selecting that many distinct incident labels at every vertex.
The vertex exponent here is measured relative to Q, with D = Q^16. -/
def HasGraph (Q a : ℝ) (m : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : WalkGraph V Q) (_ : V) (d : ℕ),
    (Fintype.card V : ℝ) ≤ Q ^ m ∧ a * Q ^ 16 ≤ d ∧
      (∀ u : V, ∃ f : Fin d → ℤ, Function.Injective f ∧ ∀ k, ∃ w, G.edge u (f k) w)

/-- The unwrapped linear form at scale `j`. -/
noncomputable def walkForm (Q : ℝ) (θ : ℤ → ℝ) (j : ℤ) (p : ℝ × ℝ) : ℝ :=
  Q ^ (8 + 2 * j : ℤ) * p.1 + Q ^ (8 + 2 * (-j) : ℤ) * p.2 + θ j

/-- Membership in the open unit strip modulo the period `4 D`. -/
def WalkStrip (Q : ℝ) (i : ℤ) (w : ℝ) : Prop :=
  ∃ m : ℤ, 4 * (i : ℝ) + 4 * Q ^ 16 * (m : ℝ) < w ∧
    w < 4 * (i : ℝ) + 4 * Q ^ 16 * (m : ℝ) + 1

variable {V : Type} {Q R : ℝ} {J : ℕ}

/-- Only the first and last indices of each nonempty residue class
constrain the endpoint functions `start` and `finish`. -/
def WalkWord (G : WalkGraph V Q) (J : ℕ) (start finish : ℤ → V) (i : ℤ → ℤ) : Prop :=
  ∃ u : ℤ → V, ∀ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
    G.edge (u j) (i j) (u (j + 5)) ∧ (j - 5 < -(J : ℤ) → u j = start j) ∧
      ((J : ℤ) < j + 5 → u (j + 5) = finish j)

/-- Acceptance by the five walks. The square restriction is imposed separately. -/
def Retained (G : WalkGraph V Q) (J : ℕ) (start finish : ℤ → V)
    (θ : ℤ → ℝ) (p : ℝ × ℝ) : Prop :=
  ∃ i : ℤ → ℤ, WalkWord G J start finish i ∧
    ∀ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), WalkStrip Q (i j) (walkForm Q θ j p)

/-- The retained region is open, including for nonintegral `Q`. -/
theorem isOpen_retained (G : WalkGraph V Q) (J : ℕ) (start finish : ℤ → V) (θ : ℤ → ℝ) :
    IsOpen {p | Retained G J start finish θ p} := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro p ⟨i, hi, hp⟩
  let S (j : ℤ) := {q | WalkStrip Q (i j) (walkForm Q θ j q)}
  refine ⟨⋂ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), S j, ?_, ?_, ?_⟩
  · intro q hq
    exact ⟨i, hi, fun j hj => Set.mem_iInter₂.mp hq j hj⟩
  · refine isOpen_biInter_finset fun j _ => ?_
    have hcont : Continuous (walkForm Q θ j) :=
      ((continuous_const.mul continuous_fst).add
        (continuous_const.mul continuous_snd)).add continuous_const
    refine isOpen_iff_forall_mem_open.mpr ?_
    rintro q ⟨m, hm⟩
    let a := 4 * (i j : ℝ) + 4 * Q ^ 16 * (m : ℝ)
    exact ⟨walkForm Q θ j ⁻¹' Set.Ioo a (a + 1), fun _ hw => ⟨m, hw⟩,
      isOpen_Ioo.preimage hcont, hm⟩
  · exact Set.mem_iInter₂.mpr hp

/-- The two period lifts agree whenever the displacement lies in `[0,D]`. -/
theorem walkStrip_rounding {i l : ℤ} {w w' s : ℝ} (hD : 1 ≤ Q ^ 16)
    (hi : 0 ≤ 4 * (i : ℝ) ∧ 4 * (i : ℝ) ≤ Q ^ 16)
    (hl : 0 ≤ 4 * (l : ℝ) ∧ 4 * (l : ℝ) ≤ Q ^ 16)
    (hw : WalkStrip Q i w) (hw' : WalkStrip Q l w') (heq : w' = w + s)
    (hs : 0 ≤ s) (hs' : s ≤ Q ^ 16) :
    |s - (4 * (l : ℝ) - 4 * (i : ℝ))| < 1 := by
  obtain ⟨a, ha, ha'⟩ := hw
  obtain ⟨b, hb, hb'⟩ := hw'
  have hD' : 0 ≤ Q ^ 16 := by linarith
  rcases lt_trichotomy a b with h | h | h
  · have hh : (a : ℝ) + 1 ≤ b := by exact_mod_cast (show a + 1 ≤ b by omega)
    linarith [mul_le_mul_of_nonneg_left hh hD']
  · subst b
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · have hh : (b : ℝ) + 1 ≤ a := by exact_mod_cast (show b + 1 ≤ a by omega)
    linarith [mul_le_mul_of_nonneg_left hh hD']

private theorem same_label {i l : ℤ} {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (h : |s - (4 * (l : ℝ) - 4 * (i : ℝ))| < 1) : i = l := by
  obtain ⟨h₁, h₂⟩ := abs_lt.mp h
  rcases lt_trichotomy i l with h | h | h
  · have hh : (i : ℝ) + 1 ≤ l := by exact_mod_cast (show i + 1 ≤ l by omega)
    linarith
  · exact h
  · have hh : (l : ℝ) + 1 ≤ i := by exact_mod_cast (show l + 1 ≤ i by omega)
    linarith

/-- Locate a balanced scale by stepping through the interval. This avoids
the tie choice implicit in rounding a logarithm to the nearest integer. -/
private theorem balanced_scale_aux (hQ : 1 ≤ Q) (t : ℝ) (a b : ℤ) (n : ℕ)
    (hab : a ≤ b) (hlen : b - a ≤ (n : ℤ))
    (ha : Q ^ (8 + 2 * a : ℤ) * t ≤ Q ^ 9)
    (hb : Q ^ 7 ≤ Q ^ (8 + 2 * b : ℤ) * t) :
    ∃ j : ℤ, a ≤ j ∧ j ≤ b ∧ Q ^ 7 ≤ Q ^ (8 + 2 * j : ℤ) * t ∧
      Q ^ (8 + 2 * j : ℤ) * t ≤ Q ^ 9 := by
  induction n generalizing a with
  | zero =>
    have : a = b := by omega
    subst a
    exact ⟨b, le_rfl, le_rfl, hb, ha⟩
  | succ n ih =>
    by_cases h : Q ^ 7 ≤ Q ^ (8 + 2 * a : ℤ) * t
    · exact ⟨a, le_rfl, hab, h, ha⟩
    have hab' : a < b := lt_of_le_of_ne hab (by rintro rfl; exact h hb)
    have hstep : Q ^ (8 + 2 * (a + 1) : ℤ) * t ≤ Q ^ 9 := by
      calc
        _ = Q ^ 2 * (Q ^ (8 + 2 * a : ℤ) * t) := by
          rw [show (8 + 2 * (a + 1) : ℤ) = ((2 : ℕ) : ℤ) + (8 + 2 * a) by omega,
            zpow_add₀ (by linarith : Q ≠ 0), zpow_natCast, mul_assoc]
        _ ≤ Q ^ 2 * Q ^ 7 := mul_le_mul_of_nonneg_left (le_of_not_ge h) (sq_nonneg Q)
        _ = _ := by ring
    obtain ⟨j, h₁, h₂, h₃⟩ := ih (a + 1) (by omega) (by omega) hstep
    exact ⟨j, by omega, h₂, h₃⟩

/-- In the range of leg lengths permitted by the square there is a step
where the two changes are in `[Q^7, Q^9]` and have product `D`. -/
theorem walk_balanced_scale (hQ : 2 ≤ Q) (hR : R ≤ Q ^ (2 * J))
    {t : ℝ} (ht : 0 < t) (hx : t ≤ R) (hy : 1 / t ≤ R) :
    ∃ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
      let s := Q ^ (8 + 2 * j : ℤ) * t
      let z := Q ^ (8 + 2 * (-j) : ℤ) * (1 / t)
      s * z = Q ^ 16 ∧ Q ^ 7 ≤ s ∧ s ≤ Q ^ 9 ∧ Q ^ 7 ≤ z ∧ z ≤ Q ^ 9 := by
  have hQ' : 1 ≤ Q := by linarith
  have hpos : 0 < Q := by linarith
  have ha : Q ^ (8 + 2 * -(J : ℤ) : ℤ) * t ≤ Q ^ 9 := by
    calc
      _ ≤ Q ^ (8 + 2 * -(J : ℤ) : ℤ) * Q ^ (2 * J) :=
        mul_le_mul_of_nonneg_left (hx.trans hR) (zpow_pos hpos _).le
      _ = Q ^ 8 := by
        rw [← zpow_natCast Q (2 * J), ← zpow_add₀ hpos.ne',
          show (8 + 2 * -(J : ℤ) + ((2 * J : ℕ) : ℤ)) = ((8 : ℕ) : ℤ) by omega,
          zpow_natCast]
      _ ≤ Q ^ 9 := pow_le_pow_right₀ hQ' (by decide)
  have hb : Q ^ 7 ≤ Q ^ (8 + 2 * (J : ℤ) : ℤ) * t := by
    have ht' : 1 ≤ Q ^ (2 * J) * t := (div_le_iff₀ ht).mp (hy.trans hR)
    calc
      _ ≤ Q ^ 8 := pow_le_pow_right₀ hQ' (by decide)
      _ ≤ Q ^ 8 * (Q ^ (2 * J) * t) := le_mul_of_one_le_right (pow_nonneg hpos.le _) ht'
      _ = _ := by
        rw [← mul_assoc, ← zpow_natCast Q 8, ← zpow_natCast Q (2 * J), ← zpow_add₀ hpos.ne']
        push_cast
        rfl
  obtain ⟨j, hj, hj', hs, hs'⟩ :=
    balanced_scale_aux hQ' t (-(J : ℤ)) J (2 * J) (by omega) (by omega) ha hb
  refine ⟨j, Finset.mem_Icc.mpr ⟨hj, hj'⟩, ?_⟩
  let s := Q ^ (8 + 2 * j : ℤ) * t
  let z := Q ^ (8 + 2 * (-j) : ℤ) * (1 / t)
  have hz : 0 < z := mul_pos (zpow_pos hpos _) (one_div_pos.mpr ht)
  have hprod : s * z = Q ^ 16 := by
    unfold s z
    rw [mul_mul_mul_comm, ← zpow_add₀ hpos.ne',
      show (8 + 2 * j + (8 + 2 * -j) : ℤ) = ((16 : ℕ) : ℤ) by omega, zpow_natCast,
      one_div, mul_inv_cancel₀ ht.ne', mul_one]
  refine ⟨hprod, hs, hs', ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ (pow_pos hpos 9)
    calc
      Q ^ 9 * Q ^ 7 = s * z := by rw [hprod]; ring
      _ ≤ Q ^ 9 * z := mul_le_mul_of_nonneg_right hs' hz.le
  · apply le_of_mul_le_mul_left _ (pow_pos hpos 7)
    calc
      Q ^ 7 * z ≤ s * z := mul_le_mul_of_nonneg_right hs hz.le
      _ = Q ^ 7 * Q ^ 9 := by rw [hprod]; ring

/-- Five steps suppress the smaller change to at most one. -/
private theorem five_steps (hQ : 1 ≤ Q) {i j : ℤ} (hij : i + 5 ≤ j)
    {t : ℝ} (ht : 0 ≤ t) (hs : Q ^ (8 + 2 * j : ℤ) * t ≤ Q ^ 9) :
    Q ^ (8 + 2 * i : ℤ) * t ≤ 1 := by
  have hpos : 0 < Q := by linarith
  apply le_of_mul_le_mul_left _ (pow_pos hpos 10)
  calc
    _ = Q ^ (((10 : ℕ) : ℤ) + (8 + 2 * i)) * t := by
      rw [zpow_add₀ hpos.ne' ((10 : ℕ) : ℤ), zpow_natCast, mul_assoc]
    _ ≤ Q ^ (8 + 2 * j : ℤ) * t :=
      mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ hQ (by omega)) ht
    _ ≤ Q ^ 9 := hs
    _ ≤ Q ^ 10 * 1 := by rw [mul_one]; exact pow_le_pow_right₀ hQ (by decide)

/-- The strips are disjoint even though they are defined modulo `4 D`. -/
theorem walk_strip_unique {i l : ℤ} {w : ℝ} (hQ : 2 ≤ Q)
    (hi : 0 ≤ 4 * (i : ℝ) ∧ 4 * (i : ℝ) ≤ Q ^ 16)
    (hl : 0 ≤ 4 * (l : ℝ) ∧ 4 * (l : ℝ) ≤ Q ^ 16)
    (hw : WalkStrip Q i w) (hw' : WalkStrip Q l w) : i = l := by
  have hD : 1 ≤ Q ^ 16 := one_le_pow₀ (by linarith)
  exact same_label le_rfl zero_le_one
    (walkStrip_rounding hD hi hl hw hw' (add_zero w).symm le_rfl (by linarith))

private theorem agree_before (G : WalkGraph V Q) {i l : ℤ → ℤ} {u u' : ℤ → V}
    (hu : ∀ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), G.edge (u j) (i j) (u (j + 5)))
    (hu' : ∀ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), G.edge (u' j) (l j) (u' (j + 5)))
    (hi : ∀ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), j - 5 < -(J : ℤ) → u j = u' j)
    (j : ℤ) (hj : j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ))
    (hl : ∀ k ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), k + 5 ≤ j → i k = l k) : u j = u' j := by
  suffices ∀ n : ℕ, j + J ≤ (n : ℤ) → u j = u' j from this (j + J).toNat (by omega)
  intro n
  induction n generalizing j with
  | zero =>
    intro h
    exact hi j hj (by have := Finset.mem_Icc.mp hj; omega)
  | succ n ih =>
    intro h
    by_cases h₀ : j - 5 < -(J : ℤ)
    · exact hi j hj h₀
    have hk : j - 5 ∈ Finset.Icc (-(J : ℤ)) (J : ℤ) :=
      Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega)
    have he := ih (j - 5) hk (fun k h' h'' => hl k h' (by omega)) (by omega)
    have he₁ := hu (j - 5) hk
    have he₂ := hu' (j - 5) hk
    rw [he, hl (j - 5) hk (by omega), sub_add_cancel] at he₁
    rw [sub_add_cancel] at he₂
    exact G.unique he₁ he₂

private theorem agree_after (G : WalkGraph V Q) {i l : ℤ → ℤ} {u u' : ℤ → V}
    (hu : ∀ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), G.edge (u j) (i j) (u (j + 5)))
    (hu' : ∀ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), G.edge (u' j) (l j) (u' (j + 5)))
    (hi : ∀ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), (J : ℤ) < j + 5 → u (j+5) = u' (j+5))
    (j : ℤ) (hj : j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ))
    (hl : ∀ k ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), j + 5 ≤ k → i k = l k) :
    u (j + 5) = u' (j + 5) := by
  suffices ∀ n : ℕ, (J : ℤ) - j ≤ (n : ℤ) → u (j + 5) = u' (j + 5) from
    this ((J : ℤ) - j).toNat (by omega)
  intro n
  induction n generalizing j with
  | zero =>
    intro h
    exact hi j hj (by omega)
  | succ n ih =>
    intro h
    by_cases h₀ : (J : ℤ) < j + 5
    · exact hi j hj h₀
    have hk : j + 5 ∈ Finset.Icc (-(J : ℤ)) (J : ℤ) :=
      Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega)
    have he := ih (j + 5) hk (fun k h' h'' => hl k h' (by omega)) (by omega)
    have he₁ := hu (j + 5) hk
    rw [he, hl (j + 5) hk le_rfl] at he₁
    exact G.unique (G.symm he₁) (G.symm (hu' (j + 5) hk))

/-- If all three vertices survive, follow the horizontal pair forward and
the vertical pair backward to the same balanced step, contradicting Lemma 2. -/
theorem walk_corner_free (hQ : 2 ≤ Q) (hR : R ≤ Q ^ (2 * J))
    (G : WalkGraph V Q) (start finish : ℤ → V) (θ : ℤ → ℝ)
    {x y t : ℝ} (ht : 0 < t) (hx : t ≤ R) (hy : 1 / t ≤ R)
    (ha : Retained G J start finish θ (x,y))
    (hb : Retained G J start finish θ (x+t,y))
    (hc : Retained G J start finish θ (x,y+1/t)) : False := by
  obtain ⟨i, ⟨u, hu⟩, hi⟩ := ha
  obtain ⟨l, ⟨v, hv⟩, hl⟩ := hb
  obtain ⟨m, ⟨w, hw⟩, hm⟩ := hc
  obtain ⟨j, hj, hprod, hs, hs', hz, hz'⟩ := walk_balanced_scale hQ hR ht hx hy
  have hQ' : 1 ≤ Q := by linarith
  have hpos : 0 < Q := by linarith
  have hD : 1 ≤ Q ^ 16 := one_le_pow₀ hQ'
  have hD' : Q ^ 9 ≤ Q ^ 16 := pow_le_pow_right₀ hQ' (by decide)
  have hor (k) (hk : k ∈ Finset.Icc (-(J : ℤ)) (J : ℤ))
      (hs₀ : Q ^ (8 + 2 * k : ℤ) * t ≤ Q ^ 16) :=
    walkStrip_rounding hD (G.bounds (hu k hk).1) (G.bounds (hv k hk).1) (hi k hk) (hl k hk)
      (by unfold walkForm; dsimp; ring) (mul_pos (zpow_pos hpos _) ht).le hs₀
  have ver (k) (hk : k ∈ Finset.Icc (-(J : ℤ)) (J : ℤ))
      (hz₀ : Q ^ (8 + 2 * (-k) : ℤ) * (1/t) ≤ Q ^ 16) :=
    walkStrip_rounding hD (G.bounds (hu k hk).1) (G.bounds (hw k hk).1) (hi k hk) (hm k hk)
      (by unfold walkForm; dsimp; ring) (mul_pos (zpow_pos hpos _) (one_div_pos.mpr ht)).le hz₀
  have he : u j = v j := by
    refine agree_before G (fun k hk => (hu k hk).1) (fun k hk => (hv k hk).1)
      (fun k hk h => ((hu k hk).2.1 h).trans ((hv k hk).2.1 h).symm) j hj ?_
    intro k hk h
    have h₁ := five_steps hQ' h ht.le hs'
    exact same_label (mul_pos (zpow_pos hpos _) ht).le h₁ (hor k hk (h₁.trans hD))
  have he' : u (j + 5) = w (j + 5) := by
    refine agree_after G (fun k hk => (hu k hk).1) (fun k hk => (hw k hk).1)
      (fun k hk h => ((hu k hk).2.2 h).trans ((hw k hk).2.2 h).symm) j hj ?_
    intro k hk h
    have h₁ := five_steps hQ' (show -k + 5 ≤ -j by omega) (one_div_pos.mpr ht).le hz'
    exact same_label (mul_pos (zpow_pos hpos _) (one_div_pos.mpr ht)).le h₁
      (ver k hk (h₁.trans hD))
  have hhor := (hv j hj).1
  have hver := G.symm (hw j hj).1
  rw [← he] at hhor
  rw [← he'] at hver
  exact G.excludes (hu j hj).1 hhor hver hprod hs hs' hz hz'
    (hor j hj (hs'.trans hD')) (ver j hj (hz'.trans hD'))

/-- The state just before step `n-J`, including the five initial states.
Using natural indices makes this recursion structural. -/
private def walkRun (v : V) (step : ℤ → V → V) (J : ℕ) : ℕ → V
  | n + 5 => step ((n : ℤ) - J) (walkRun v step J n)
  | _ => v

private theorem walkRun_exists (J : ℕ) (v : V) (step : ℤ → V → V) :
    ∃ u : ℤ → V, ∀ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
      u (j + 5) = step j (u j) ∧ (j - 5 < -(J : ℤ) → u j = v) := by
  refine ⟨fun j => walkRun v step J (j + J).toNat, ?_⟩
  intro j hj
  have hh := Finset.mem_Icc.mp hj
  dsimp only
  constructor
  · rw [show (j + 5 + J).toNat = (j + J).toNat + 5 by omega, walkRun,
      show ((j + J).toNat : ℤ) - J = j by omega]
  · intro h
    have h₀ : (j + J).toNat = 0 ∨ (j + J).toNat = 1 ∨ (j + J).toNat = 2 ∨
        (j + J).toNat = 3 ∨ (j + J).toNat = 4 := by omega
    rcases h₀ with h | h | h | h | h <;> rw [h] <;> rfl

/-- A common terminal vector receives at least the average number of codes.
This form crosses the denominator, avoiding any rounding of the average. -/
private theorem walk_pigeonhole {A B : Type} [Fintype A] [Fintype B] [Nonempty B]
    (f : A → B) :
    ∃ b : B, ∃ S : Finset A, (∀ a ∈ S, f a = b) ∧
      Fintype.card A ≤ Fintype.card B * S.card := by
  classical
  let fiber (b : B) := Finset.univ.filter (fun a => f a = b)
  obtain ⟨b, _, hb⟩ := Finset.univ.exists_max_image (fun b => (fiber b).card)
    Finset.univ_nonempty
  refine ⟨b, fiber b, fun a ha => (Finset.mem_filter.mp ha).2, ?_⟩
  calc
    _ = (Finset.univ : Finset A).card := Finset.card_univ.symm
    _ = ∑ b : B, (fiber b).card := Finset.card_eq_sum_card_fiberwise
      (f := f) (fun _ _ => Finset.mem_univ _)
    _ ≤ (Finset.univ : Finset B).card • (fiber b).card :=
      Finset.sum_le_card_nsmul _ _ _ hb
    _ = _ := by rw [Finset.card_univ, smul_eq_mul]

/-- Every vertex offers `d` distinct labels. Among the `d^(2J+1)` codes
starting at `v`, keep a largest class with common terminal vector. The
five endpoint slots also cover windows with fewer than five indices. -/
theorem walks_many [Fintype V] (G : WalkGraph V Q) (J : ℕ) (v : V) (d : ℕ)
    (hdeg : ∀ u : V, ∃ f : Fin d → ℤ, Function.Injective f ∧ ∀ k, ∃ w, G.edge u (f k) w) :
    ∃ start finish : ℤ → V, ∃ W : Finset (ℤ → ℤ),
      (∀ i ∈ W, WalkWord G J start finish i) ∧
      (∀ i ∈ W, ∀ i' ∈ W, (∀ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), i j = i' j) → i = i') ∧
      d ^ (2*J+1) ≤ Fintype.card V ^ 5 * W.card := by
  classical
  let : Nonempty V := ⟨v⟩
  let I := Finset.Icc (-(J : ℤ)) (J : ℤ)
  let A := ↥I → Fin d
  choose f hf hex using hdeg
  choose nextV hnext using hex
  have hrun (a : A) : ∃ u : ℤ → V, ∀ j ∈ I,
      (∀ hj : j ∈ I, G.edge (u j) (f (u j) (a ⟨j,hj⟩)) (u (j + 5))) ∧
        (j - 5 < -(J : ℤ) → u j = v) := by
    let step (j : ℤ) (w : V) := if hj : j ∈ I then nextV w (a ⟨j,hj⟩) else v
    obtain ⟨u, hu⟩ := walkRun_exists J v step
    refine ⟨u, fun j hj => ⟨fun _ => ?_, (hu j hj).2⟩⟩
    rw [(hu j hj).1]
    simp only [step, dite_eq_left hj]
    exact hnext _ _
  choose u hu using hrun
  let word (a : A) (j : ℤ) := if hj : j ∈ I then f (u a j) (a ⟨j,hj⟩) else 0
  have edge (a : A) (j : ℤ) (hj : j ∈ I) :
      G.edge (u a j) (word a j) (u a (j + 5)) := by
    simp only [word, dite_eq_left hj]
    exact (hu a j hj).1 hj
  have inj (a b : A) (h : ∀ j ∈ I, word a j = word b j) : a = b := by
    funext j
    have hej := agree_before G (edge a) (edge b)
      (fun k hk h₀ => ((hu a k hk).2 h₀).trans ((hu b k hk).2 h₀).symm)
      j.val j.property (fun k hk _ => h k hk)
    have hw := h j.val j.property
    simp only [word, dite_eq_left j.property, hej] at hw
    exact hf _ hw
  let terminal (a : A) (r : Fin 5) := u a ((J : ℤ) + (r.val : ℤ) + 1)
  obtain ⟨b, S, hb, hS⟩ := walk_pigeonhole terminal
  let finish (j : ℤ) := if h : (J : ℤ) < j + 5 ∧ j ≤ J then
      b ⟨(j + 4 - J).toNat, by omega⟩ else v
  refine ⟨fun _ => v, finish, S.image word, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
    refine ⟨u a, fun j hj => ⟨edge a j hj, (hu a j hj).2, fun hl => ?_⟩⟩
    have h₁ := (Finset.mem_Icc.mp hj).2
    unfold finish
    rw [dite_eq_left ⟨hl, h₁⟩, ← hb a ha]
    unfold terminal
    congr 1
    dsimp only
    omega
  · intro i hi i' hi' h
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨a', _, rfl⟩ := Finset.mem_image.mp hi'
    exact congrArg word (inj a a' h)
  · have hinj : Function.Injective word := fun a b h => inj a b (fun j _ => congrFun h j)
    have hI : I.card = 2 * J + 1 := by unfold I; rw [Int.card_Icc]; omega
    have hA : Fintype.card A = d ^ (2 * J + 1) := by
      unfold A
      rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hI]
    rw [Finset.card_image_of_injective S hinj, ← hA]
    rw [Fintype.card_fun (α := Fin 5), Fintype.card_fin 5] at hS
    exact hS

end HyperbolicCorners
