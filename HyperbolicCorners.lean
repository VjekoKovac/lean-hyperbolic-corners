module

public import HyperbolicCorners.Auto.Lower
public import HyperbolicCorners.Auto.Upper
public import HyperbolicCorners.Auto.Band
public import HyperbolicCorners.Auto.Elementary

/-! # Hyperbolic corners
The full asymptotics are assembled in Solution.lean. The following
independent bounds provide finite-scale checks on the same definitions.
-/
public section
namespace HyperbolicCorners

theorem elementary_bounds {R : ℝ} (hR : 1 ≤ R) :
    2 * R - 1 ≤ M R ∧ M R ≤ R ^ 2 - (R - 1) ^ 2 / 3 :=
  ⟨band_lower hR, elementary_upper hR⟩

end HyperbolicCorners
