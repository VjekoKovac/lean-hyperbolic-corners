module

public import HyperbolicCorners.Auto.Lower
public import HyperbolicCorners.Auto.Upper

/-! # The maximum density of a planar set without hyperbolic corners
The lower and upper proofs supply independent absolute constants. Taking
the larger of the two thresholds yields their simultaneous conclusion.
-/
public section
namespace HyperbolicCorners

/-- Theorem 1 of Bulj and Kovač, 12 December 2026. -/
theorem theorem1 :
    ∃ c C R₀ : ℝ, 0 < c ∧ 0 < C ∧ ∀ R : ℝ, R₀ ≤ R →
      R ^ 2 * Real.exp (-C * Real.sqrt (Real.log R)) ≤ M R ∧
      M R ≤ R ^ 2 * Real.exp (-c * Real.sqrt (Real.log R)) := by
  obtain ⟨C,L,hC,hl⟩ := lower_bound
  obtain ⟨c,U,hc,hu⟩ := upper_bound
  exact ⟨c,C,max L U,hc,hC,fun R hR =>
    ⟨hl R ((le_max_left ..).trans hR),hu R ((le_max_right ..).trans hR)⟩⟩

end HyperbolicCorners
