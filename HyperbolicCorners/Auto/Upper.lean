module

public import HyperbolicCorners.Auto.Invert
public import HyperbolicCorners.Auto.UpperGrid
public import HyperbolicCorners.Auto.Stationary
public import HyperbolicCorners.Auto.Expansion
public import HyperbolicCorners.Auto.OnSign
public import HyperbolicCorners.Auto.Rescale
public import HyperbolicCorners.Auto.Shells
public import HyperbolicCorners.Auto.Inversion
public import HyperbolicCorners.Auto.Telescope

/-! # The local smoothing theorem and the entropy argument
The phase and operator estimates are uniform over all frequency rectangles.
Summing the shells gives the signed error between any two tent meshes. The
vanishing at a sufficiently fine mesh then gives the local upper bound.
-/
@[expose] public section
namespace HyperbolicCorners
open Set MeasureTheory Real

namespace Fourier
open Smoothing

theorem local_smoothing :
    ∃ B : ℝ, 0 < B ∧ LocalIndicatorEstimate ζLaw B (1/64 : ℝ) := by
  have hs : StationaryBound := stationaryPhase
  obtain ⟨K,hK,hshell⟩ := shell_bound (onSign_of_shift hs.small hs.shift expansion)
  obtain ⟨B,hB,ht⟩ := telescope hK
    (fun hA hb hU hu hc hd => low_bound measureReal_nonneg (local_area hb) hc hd
      hU.measurableSet hU.measure_lt_top.ne (measureReal_mono hu hA.measure_lt_top.ne))
    (fun hn hA hb hU hu hc hd => hshell hn measureReal_nonneg (local_area hb) hc hd
      hU.measurableSet hU.measure_lt_top.ne (measureReal_mono hu hA.measure_lt_top.ne))
  refine ⟨B,hB,local_of_frequency_estimate ?_⟩
  intro A U hA hb hU hu ε η hη hh hε j
  have he := hη.trans_le hh
  exact ht hA hb hU hu he hε (tentWeight_measurable ε) (tentWeight_measurable η)
    (tentWeight_norm he) (tentWeight_norm hη) (tentWeight_error he)
    (fun ξ => (tentWeight_error hη ξ).trans (by gcongr)) j

end Fourier

/-- The upper bound for the full Lebesgue-measurable supremum. -/
theorem upper_bound :
    ∃ c R₀ : ℝ, 0 < c ∧ ∀ R : ℝ, R₀ ≤ R →
      M R ≤ R ^ 2 * exp (-c * √(log R)) := by
  obtain ⟨B,hB,hl⟩ := Fourier.local_smoothing
  obtain ⟨K,hK,h⟩ := upper_scales hB (by norm_num : (0:ℝ) < 1 / 64) hl
  exact upper_of_scales hK h

end HyperbolicCorners
