module

public import HyperbolicCorners.Auto.Shears
public import HyperbolicCorners.Auto.Walks

/-!
# Cell matching and minimum degree in Lemma 2

We keep parallel edges by indexing the edges individually.  For each cell
and label we pair as many left and right sample indices as possible.
To prune the graph we maximize the number of remaining edges minus the
target degree times the number of remaining vertices.
-/

@[expose] public section

noncomputable section

namespace HyperbolicCorners.Shear

variable {N : ℕ} {T : Type} {Q η a : ℝ} {m : ℕ}

/-- An indexed family of edges between two samples, each of size N. -/
structure Pairing (T : Type) (N : ℕ) (Q η : ℝ) where
  L : Fin N → Set (ℝ × ℝ)
  R : Fin N → Set (ℝ × ℝ)
  left : T → Fin N
  right : T → Fin N
  label : T → ℤ
  injL : ∀ {e f}, label e = label f → left e = left f → e = f
  injR : ∀ {e f}, label e = label f → right e = right f → e = f
  range : ∀ e, 0 ≤ 4 * (label e : ℝ) ∧ 4 * (label e : ℝ) ≤ Q ^ 16
  goodL : ∀ e, Good Q η (A (4 * (label e : ℝ)) '' L (left e))
  goodR : ∀ e, Good Q η (B (Q ^ 16) (4 * (label e : ℝ)) '' R (right e))
  matchRep : ∀ e, Matched Q (4 * (label e : ℝ)) (L (left e)) (R (right e))

namespace Pairing

variable (P : Pairing T N Q η)

private abbrev Vertex (N : ℕ) := Fin N ⊕ Fin N

private def Rel (u : Vertex N) (i : ℤ) (v : Vertex N) : Prop :=
  ∃ e : T, P.label e = i ∧
  ((Sum.inl (P.left e) = u ∧ Sum.inr (P.right e) = v) ∨
    (Sum.inr (P.right e) = u ∧ Sum.inl (P.left e) = v))

private theorem relSymm {u v : Vertex N} {i : ℤ} (he : P.Rel u i v) : P.Rel v i u := by
  obtain ⟨e, rfl, h⟩ := he
  refine ⟨e, rfl, ?_⟩
  exact h.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)

private theorem relUnique {u v w : Vertex N} {i : ℤ}
    (he : P.Rel u i v) (hf : P.Rel u i w) : v = w := by
  obtain ⟨e, rfl, h⟩ := he
  obtain ⟨f, hf, h'⟩ := hf
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨h₁, rfl⟩ | ⟨h₁, rfl⟩
  · rw [P.injL hf (Sum.inl.inj h₁)]
  · contradiction
  · contradiction
  · rw [P.injR hf (Sum.inr.inj h₁)]

private theorem leftGood {u : Fin N} {v : Vertex N} {i : ℤ} (h : P.Rel (.inl u) i v) :
    Good Q η (A (4 * (i : ℝ)) '' P.L u) := by
  obtain ⟨e, rfl, h⟩ := h
  rcases h with ⟨h, _⟩ | ⟨h, _⟩
  · rw [← Sum.inl.inj h]
    exact P.goodL e
  · contradiction

private theorem rightGood {u : Fin N} {v : Vertex N} {i : ℤ} (h : P.Rel (.inr u) i v) :
    Good Q η (B (Q ^ 16) (4 * (i : ℝ)) '' P.R u) := by
  obtain ⟨e, rfl, h⟩ := h
  rcases h with ⟨h, _⟩ | ⟨h, _⟩
  · contradiction
  · rw [← Sum.inr.inj h]
    exact P.goodR e

private theorem excludeForward (hQ : 4 ≤ Q) (hη : η ≤ 1) (hsmall : 12 / Q ≤ η)
    (e : T) {w r : Vertex N} {l m : ℤ} {s z : ℝ}
    (hl : P.Rel (.inl (P.left e)) l w) (hm : P.Rel (.inr (P.right e)) m r)
    (hp : s * z = Q ^ 16) (hs : Q ^ 7 ≤ s) (hs' : s ≤ Q ^ 9)
    (hh : |s - (4 * (l : ℝ) - 4 * (P.label e : ℝ))| < 1)
    (hk : |z - (4 * (m : ℝ) - 4 * (P.label e : ℝ))| < 1) : False := by
  apply twoShearExclusion hQ hη hsmall (P.matchRep e) _ _ hs hs' hp hh hk
  · rw [add_sub_cancel]
    exact P.leftGood hl
  · rw [add_sub_cancel]
    exact P.rightGood hm

/-- Symmetrize the matches and restrict the graph to an arbitrary set of vertices. -/
private def graph (hQ : 4 ≤ Q) (hη : η ≤ 1) (hsmall : 12 / Q ≤ η)
    (S : Finset (Fin N ⊕ Fin N)) : WalkGraph S Q where
  edge u i v := P.Rel u.val i v.val
  symm he := P.relSymm he
  unique he hf := Subtype.ext (P.relUnique he hf)
  bounds := by
    rintro u v i ⟨e, rfl, _⟩
    exact P.range e
  excludes := by
    rintro u v w r i l m ⟨e, rfl, h⟩ hl hm s z hp hs hs' hz hz' hh hk
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [← hu] at hl
      rw [← hv] at hm
      exact P.excludeForward hQ hη hsmall e hl hm hp hs hs' hh hk
    · rw [← hu] at hl
      rw [← hv] at hm
      exact P.excludeForward hQ hη hsmall e hm hl ((mul_comm z s).trans hp) hz hz' hk hh

variable [Fintype T]

private def inside (S : Finset (Vertex N)) : Finset T :=
  Finset.univ.filter fun e => Sum.inl (P.left e) ∈ S ∧ Sum.inr (P.right e) ∈ S

private theorem mem_inside {S : Finset (Vertex N)} {e : T} :
    e ∈ P.inside S ↔ Sum.inl (P.left e) ∈ S ∧ Sum.inr (P.right e) ∈ S := by
  simp [inside]

private def score (δ : ℝ) (S : Finset (Vertex N)) : ℝ := (P.inside S).card - δ * S.card

private theorem incident {S : Finset (Vertex N)} {u : Vertex N} {e : T}
    (he : e ∈ P.inside S) (he' : e ∉ P.inside (S.erase u)) :
    Sum.inl (P.left e) = u ∨ Sum.inr (P.right e) = u := by
  obtain ⟨hl, hr⟩ := P.mem_inside.mp he
  by_contra! h
  exact he' (P.mem_inside.mpr
    ⟨Finset.mem_erase.mpr ⟨h.1, hl⟩, Finset.mem_erase.mpr ⟨h.2, hr⟩⟩)

private theorem degree (δ : ℝ) (S : Finset (Vertex N)) (u : S)
    (hmax : P.score δ (S.erase u.val) ≤ P.score δ S) :
    ∃ f : Fin ⌈δ⌉₊ → ℤ, Function.Injective f ∧ ∀ k, ∃ w : S, P.Rel u.val (f k) w.val := by
  classical
  let D := P.inside S \ P.inside (S.erase u.val)
  have hsub : P.inside (S.erase u.val) ⊆ P.inside S := by
    intro e he
    obtain ⟨hl, hr⟩ := P.mem_inside.mp he
    exact P.mem_inside.mpr ⟨Finset.erase_subset _ _ hl, Finset.erase_subset _ _ hr⟩
  have hcard : D.card + (P.inside (S.erase u.val)).card = (P.inside S).card :=
    (congrArg (· + (P.inside (S.erase u.val)).card) (Finset.card_sdiff_of_subset hsub)).trans
      (Nat.sub_add_cancel (Finset.card_le_card hsub))
  have hs : (S.erase u.val).card + 1 = S.card := by
    rw [Finset.card_erase_of_mem u.property]
    exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨u.val, u.property⟩)
  have hbound : ⌈δ⌉₊ ≤ D.card := by
    apply Nat.ceil_le.mpr
    unfold score at hmax
    rw [← hs, ← hcard] at hmax
    push_cast at hmax
    linarith
  let F : Fin ⌈δ⌉₊ ↪ D :=
    (Fin.castLEEmb hbound).trans D.equivFin.symm.toEmbedding
  have hinc (e : D) : Sum.inl (P.left e.val) = u.val ∨ Sum.inr (P.right e.val) = u.val :=
    P.incident (Finset.mem_sdiff.mp e.property).1 (Finset.mem_sdiff.mp e.property).2
  refine ⟨fun k => P.label (F k).val, ?_, ?_⟩
  · intro j k he
    apply F.injective
    apply Subtype.ext
    rcases hinc (F j) with hj | hj <;> rcases hinc (F k) with hk | hk
    · exact P.injL he (Sum.inl.inj (hj.trans hk.symm))
    · exact False.elim (Sum.inl_ne_inr (hj.trans hk.symm))
    · exact False.elim (Sum.inl_ne_inr (hk.trans hj.symm))
    · exact P.injR he (Sum.inr.inj (hj.trans hk.symm))
  · intro k
    obtain ⟨hl, hr⟩ := P.mem_inside.mp (Finset.mem_sdiff.mp (F k).property).1
    rcases hinc (F k) with h | h
    · exact ⟨⟨_, hr⟩, (F k).val, rfl, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨⟨_, hl⟩, (F k).val, rfl, Or.inr ⟨h, rfl⟩⟩

include P in
/-- Minimum degree from total matched edge count. A maximizer of the
surplus is nonempty and cannot profit from deleting any vertex. -/
theorem prune (hQ : 4 ≤ Q) (hη : η ≤ 1) (hsmall : 12 / Q ≤ η)
    (hsize : 2 * (N : ℝ) ≤ Q ^ m)
    (hmass : a * Q ^ 16 * (2 * N) < (Fintype.card T : ℝ)) :
    HasGraph Q a m := by
  classical
  let δ := a * Q ^ 16
  obtain ⟨S, _, hmax⟩ := Finset.exists_max_image Finset.univ (P.score δ) Finset.univ_nonempty
  have hfull : 0 < P.score δ Finset.univ := by
    simpa [score, inside, δ, Vertex, Fintype.card_sum, two_mul] using sub_pos.mpr hmass
  have hs : S.Nonempty := by
    have hpos := hfull.trans_le (hmax Finset.univ (Finset.mem_univ _))
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hpos
    simp [score, inside] at hpos
  obtain ⟨v, hv⟩ := hs
  refine ⟨S, inferInstance, P.graph hQ hη hsmall S, ⟨v, hv⟩, ⌈δ⌉₊, ?_,
    Nat.le_ceil _, fun u => P.degree δ S u (hmax _ (Finset.mem_univ _))⟩
  rw [Fintype.card_coe]
  apply le_trans (Nat.cast_le.mpr (Finset.card_le_univ S))
  simpa [Vertex, Fintype.card_sum, two_mul] using hsize

end Pairing

variable {I C : Type}

/-- Index the matches by label, cell and ordinal in the smaller sample. -/
private abbrev Slot (X Y : I → C → Finset (Fin N)) :=
  Σ i : I, Σ j : C, Fin (min (X i j).card (Y i j).card)

private def select {d : ℕ} (S : Finset (Fin N)) (hd : d ≤ S.card) : Fin d ↪ S :=
  (Fin.castLEEmb hd).trans S.equivFin.symm.toEmbedding

private def pick (X Y : I → C → Finset (Fin N)) (Z : I → C → Finset (Fin N))
    (hZ : ∀ i j, min (X i j).card (Y i j).card ≤ (Z i j).card)
    (e : Slot X Y) : Fin N :=
  (select (Z e.1 e.2.1) (hZ e.1 e.2.1) e.2.2).val

private theorem pickMem (X Y Z : I → C → Finset (Fin N))
    (hZ : ∀ i j, min (X i j).card (Y i j).card ≤ (Z i j).card)
    (e : Slot X Y) : pick X Y Z hZ e ∈ Z e.1 e.2.1 :=
  (select _ (hZ e.1 e.2.1) e.2.2).property

private theorem pickUnique (X Y Z : I → C → Finset (Fin N))
    (hZ : ∀ i j, min (X i j).card (Y i j).card ≤ (Z i j).card)
    (hdisj : ∀ i j k n, n ∈ Z i j → n ∈ Z i k → j = k)
    {e f : Slot X Y} (hi : e.1 = f.1) (he : pick X Y Z hZ e = pick X Y Z hZ f) :
    e = f := by
  obtain ⟨i, j, p⟩ := e
  obtain ⟨i', j', p'⟩ := f
  change i = i' at hi
  subst i'
  have hu := pickMem X Y Z hZ ⟨i, j, p⟩
  rw [he] at hu
  have hj : j = j' := hdisj i j j' _ hu (pickMem X Y Z hZ ⟨i, j', p'⟩)
  subst j'
  have hp : p = p' := (select _ (hZ i j)).injective (Subtype.ext he)
  rw [hp]

variable [Fintype I] [Fintype C]

/-- For each label, match the smaller side of each cell into the larger,
then prune. The only required count is a lower bound for the sum of the
minima, so no cell has to be individually balanced. -/
theorem matched_graph (hQ : 4 ≤ Q) (hη : η ≤ 1) (hsmall : 12 / Q ≤ η)
    (L R : Fin N → Set (ℝ × ℝ)) (label : I → ℤ)
    (hinj : Function.Injective label)
    (hrange : ∀ i, 0 ≤ 4 * (label i : ℝ) ∧ 4 * (label i : ℝ) ≤ Q ^ 16)
    (X Y : I → C → Finset (Fin N))
    (hX : ∀ i j k n, n ∈ X i j → n ∈ X i k → j = k)
    (hY : ∀ i j k n, n ∈ Y i j → n ∈ Y i k → j = k)
    (hL : ∀ i j n, n ∈ X i j → Good Q η (A (4 * (label i : ℝ)) '' L n))
    (hR : ∀ i j n, n ∈ Y i j → Good Q η (B (Q ^ 16) (4 * (label i : ℝ)) '' R n))
    (hmatch : ∀ i j l r, l ∈ X i j → r ∈ Y i j →
      Matched Q (4 * (label i : ℝ)) (L l) (R r))
    (hsize : 2 * (N : ℝ) ≤ Q ^ m)
    (hmass : a * Q ^ 16 * (2 * N) <
      ((∑ i, ∑ j, min (X i j).card (Y i j).card : ℕ) : ℝ)) :
    HasGraph Q a m := by
  let xl := fun i j => min_le_left (X i j).card (Y i j).card
  let yr := fun i j => min_le_right (X i j).card (Y i j).card
  let P : Pairing (Slot X Y) N Q η := {
    L := L
    R := R
    left := pick X Y X xl
    right := pick X Y Y yr
    label := fun e => label e.1
    injL := fun hi he => pickUnique X Y X xl hX (hinj hi) he
    injR := fun hi he => pickUnique X Y Y yr hY (hinj hi) he
    range := fun e => hrange e.1
    goodL := fun e => hL _ _ _ (pickMem X Y X xl e)
    goodR := fun e => hR _ _ _ (pickMem X Y Y yr e)
    matchRep := fun e => hmatch _ _ _ _ (pickMem X Y X xl e) (pickMem X Y Y yr e)
  }
  apply P.prune hQ hη hsmall hsize
  simpa only [Slot, Fintype.card_sigma, Fintype.card_fin] using hmass

end HyperbolicCorners.Shear
