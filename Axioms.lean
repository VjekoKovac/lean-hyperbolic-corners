module

import Solution
import HyperbolicCorners

/-! # Kernel dependency audit
This file is outside the proof and imports the solution, never the challenge.
-/

#print HyperbolicCorners.CornerFree
#print HyperbolicCorners.Admissible
#print HyperbolicCorners.M
#check HyperbolicCorners.theorem1
#print axioms HyperbolicCorners.theorem1
#print axioms HyperbolicCorners.lower_bound
#print axioms HyperbolicCorners.upper_bound
#print axioms HyperbolicCorners.Shear.twoShearExclusion
#print axioms HyperbolicCorners.Shear.reduction
#print axioms HyperbolicCorners.Shear.changes
#print axioms HyperbolicCorners.Shear.marked_volume
#print axioms HyperbolicCorners.Shear.law_supply
#print axioms HyperbolicCorners.balanced_samples
#print axioms HyperbolicCorners.Shear.graph_lemma
#print axioms HyperbolicCorners.walk_corner_free
#print axioms HyperbolicCorners.walks_many
#print axioms HyperbolicCorners.exists_retained_walks
#print axioms HyperbolicCorners.lower_of_graph
#print axioms HyperbolicCorners.M_le_of_compact
#print axioms HyperbolicCorners.upper_scales
#print axioms HyperbolicCorners.entropy_bound
#print axioms HyperbolicCorners.grid_bound
#print axioms HyperbolicCorners.Smoothing.smoothing
#print axioms HyperbolicCorners.Fourier.local_smoothing
#print axioms HyperbolicCorners.Fourier.expansion
#print axioms HyperbolicCorners.Fourier.stationaryPhase
#print axioms HyperbolicCorners.Fourier.nonstationary
#print axioms HyperbolicCorners.Fourier.StationaryBound.shift
#print axioms HyperbolicCorners.Fourier.onSign_of_shift
#print axioms HyperbolicCorners.Fourier.shell_bound
#print axioms HyperbolicCorners.Fourier.local_of_frequency_estimate
#print axioms Auto.integral_norm_sq_fourier
#print axioms HyperbolicCorners.elementary_bounds
