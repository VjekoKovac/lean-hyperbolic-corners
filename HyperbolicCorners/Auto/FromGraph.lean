module

public import HyperbolicCorners.Extrema
public import HyperbolicCorners.Auto.Retention

/-! # The finite graph implies the pointwise lower bound

Section 2.1 of Bulj and Kovač. Each vertex of the graph has at least
`a * Q ^ 16` distinct incident labels. The number of vertices is at most
`Q ^ m`, so fixing five endpoints costs at most a factor `(Q ^ m) ^ 5`.
-/

@[expose] public section

namespace HyperbolicCorners

/-- The price estimate for a single choice of graph and window size.
The shift grid from `exists_retained_walks` costs at most `10 D` per step. -/
theorem lower_of_graph {Q R a : ℝ} {m J : ℕ} (hQ : 2 ≤ Q) (hR : 0 ≤ R)
    (hRJ : R ≤ Q ^ (2*J)) (ha : 0 < a) (hg : HasGraph Q a m) :
    R ^ 2 * ((a / 10) ^ (2*J+1) / (Q ^ m) ^ 5) ≤ M R := by
  obtain ⟨V, F, G, v, d, hV, hd, hdeg⟩ := hg
  obtain ⟨start, finish, W, hW, hdiff, hcard⟩ := walks_many G J v d hdeg
  obtain ⟨θ, A, hm, hs, hkeep, hvol⟩ :=
    exists_retained_walks hQ hR G start finish W hW hdiff
  have hfree : CornerFree A := by
    intro x y t ht h₀ h₁ h₂
    have hx : t ≤ R := by linarith [(hs h₀).1.1, (hs h₁).1.2]
    have hy : 1 / t ≤ R := by linarith [(hs h₀).2.1, (hs h₂).2.2]
    exact walk_corner_free hQ hRJ G start finish θ ht hx hy
      (hkeep _ h₀) (hkeep _ h₁) (hkeep _ h₂)
  have hQ' : 0 < Q := by linarith
  have hprice : (a / 10) ^ (2*J+1) / (Q ^ m) ^ 5 ≤
      (W.card : ℝ) / (10 * Q ^ 16) ^ (2*J+1) := by
    refine (div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_
    calc
      _ = (a * Q ^ 16) ^ (2*J+1) := by rw [← mul_pow]; congr 1; ring
      _ ≤ (d : ℝ) ^ (2*J+1) := pow_le_pow_left₀ (by positivity) hd _
      _ ≤ (Fintype.card V : ℝ) ^ 5 * (W.card : ℝ) := by exact_mod_cast hcard
      _ ≤ (Q ^ m) ^ 5 * (W.card : ℝ) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hV _) (Nat.cast_nonneg _)
      _ = _ := mul_comm _ _
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right hprice (sq_nonneg R)).trans
    (hvol.trans (area_le_M ⟨hm.nullMeasurableSet, hs, hfree⟩))

end HyperbolicCorners
