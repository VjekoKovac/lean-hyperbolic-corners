# Independent AI review of the Fourier proof and its assembly

A separate Codex AI agent reviewed §4 of the manuscript and its use in §3.
I worked on the entropy and grid arguments, including `upper_scales`. I did
not implement the Fourier proof or `Upper.lean`. I reconstructed the upper
bound from the component theorems without importing `Upper.lean`, then
checked the completed `Upper.lean` separately. Both checks passed.

## What the proof uses

Mathlib supplies the Fourier isometry on $L^2$, distributional testing,
product integration, dominated convergence, differentiation under the
integral and integration by parts. The passage to the integral transform
on $L^1\cap L^2$ uses
[IntegralPlancherel.lean from lean-dfr](https://github.com/roos-j/lean-dfr/blob/ae7ca1ad73ec28df0d92641b573f792bd4d6c7de/DFR/Auto/IntegralPlancherel.lean).
I compared the upstream file and the local one with `sha256sum`. Both
gave `9b0d73a744fd0803cc643a70c0bad038ddaff29c34d36c1086229d3a0f9f41ea`.
`RowIntegral` and `Stationary` credit adaptations of the same revision's
`VanDerCorput.lean`. `Schur` credits the adaptations of `mfk_sqrt_sq` and
`mfk_schur`. The project proves the hyperbolic multiplier and smoothing
bounds from these ingredients.

## Checks on the argument

- **Cutoff and phase.** The proof fixes the probability density
  $12012(u-1)^6(2-u)^6$ on $(1,2]$, with mass verified by a polynomial
  primitive. Its zero extension has finite smoothness. The endpoint
  vanishing suffices for the integrations by parts. On the nonstationary
  part of the shell two integrations yield $10^{16}N^{-2}$. After the
  absolute estimate in `Shells` this gives $64\cdot10^{16}N^{-1}$, enough
  for $N\ge1$. On the positive rectangle the phase removed is
  $2N\sqrt{rs}$ in cycles. Writing $c=\sqrt{s/r}$, the remaining phase
  $\theta$ satisfies $rc(u+c)\theta_s=-u\theta_u$. This identity permits
  the amplitude derivative estimate even at $u=c$. Only the derivative
  in the second parameter is needed.
- **Squaring and shifts.** The negative sign in the partial transforms
  agrees with the positive character in `piece`. In `expansion` the
  conjugated frequency is $q-(a,b)$, so the two correlations have arguments
  $(a,b)$ and $(b,a)$. Bounded support gives integrability before exchanging
  the integrals. Plancherel and Tonelli give the integrated squared
  correlation bound $16m$ for each input, where $m=|A|\le256$.
- **Decay.** The shifted rectangle enforces both frequency restrictions.
  For $L=|a|+|b|\ge1$, the row comparison and Schur estimate with
  $\rho=L^{-1/4}$ give $L^{-1/8}$. Rescaling restores a factor $N$,
  canceled by the multiplier normalization. Reflection and conjugation
  cover the negative rectangle. Outside the small shift square
  $L\ge N^{1/4}$. Inside, its area $4N^{1/2}$ gives a contribution of
  order $m^2N^{-1/2}$. Thus `OnSign` gives squared decay $N^{-1/32}$.
  Pairing with a test indicator of area at most $m$ gives $mN^{-1/64}$.
- **Summation and limits.** For $0<\eta\le\varepsilon\le1$,
  `split_difference` permits the same normalized inputs at $N$ and $2N$.
  The weight difference costs at most $32\min(1,\varepsilon N)$.
  `telescope` sums the resulting shell bounds uniformly in the truncation.
  For each positive mesh, Parseval for translated intervals inverts the
  tent weight $w$. The integrable majorant
  $256|w(\xi)w(\nu)|$ suffices on compact test sets for dominated
  convergence. Compactness and corner avoidance give one positive
  $\eta$ at which the finer smoothed term vanishes throughout $A$.
  This avoids pointwise inversion of a rough indicator.

The resulting local estimate bounds the smoothed integral over compact
$U\subseteq A$ by $C\varepsilon^{1/64}|A|$ for every compact corner-free
$A$ in a square of side 16. This indicator version is sufficient for the
area-preserving rescaling and bounded overlap argument in `Localization`.
The review found no missing analytic hypothesis in the passage to the
upper bound. It makes no claim to a general smoothing theorem for arbitrary
$L^4$ inputs or cutoffs. The lower bound, statement comparison and Lean
Comparator checks fall outside this review.

## Reproducing the independent assembly

I ran these commands from the repository root with Lean 4.36.0 and mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The build prepares the
component modules. The first Lean invocation imports only those components.

```bash
lake build HyperbolicCorners.Auto.Upper
lake env lean --stdin <<'LEAN'
import HyperbolicCorners.Auto.Inversion
import HyperbolicCorners.Auto.OnSign
import HyperbolicCorners.Auto.Rescale
import HyperbolicCorners.Auto.Stationary
import HyperbolicCorners.Auto.Expansion
import HyperbolicCorners.Auto.UpperGrid
import HyperbolicCorners.Auto.Invert
import HyperbolicCorners.Auto.Shells
import HyperbolicCorners.Auto.Telescope
open HyperbolicCorners HyperbolicCorners.Fourier HyperbolicCorners.Smoothing MeasureTheory Set
theorem independent_same_sign_check : OnSign :=
  onSign_of_shift (StationaryBound.small stationaryPhase)
    (StationaryBound.shift stationaryPhase) expansion

theorem independent_local_check : ∃ C : ℝ, 0 < C ∧ LocalIndicatorEstimate ζLaw C (1/64 : ℝ) := by
  obtain ⟨K,hK,hshell⟩ := shell_bound independent_same_sign_check
  have hn := telescope hK
    (fun hA hbox hU hsub hc hd =>
      low_bound measureReal_nonneg (local_area hbox) hc hd hU.measurableSet
        hU.measure_lt_top.ne (measureReal_mono hsub hA.measure_lt_top.ne))
    (fun hN hA hbox hU hsub hc hd =>
      hshell hN measureReal_nonneg (local_area hbox) hc hd hU.measurableSet
        hU.measure_lt_top.ne (measureReal_mono hsub hA.measure_lt_top.ne))
  obtain ⟨C,hC,h⟩ := hn
  refine ⟨C,hC,local_of_frequency_estimate ?_⟩
  intro A U hA hbox hU hsub ε η hη hηε hε'
  have hε := hη.trans_le hηε
  refine h hA hbox hU hsub hε hε' (tentWeight_measurable ε) (tentWeight_measurable η)
    (tentWeight_norm hε) (tentWeight_norm hη) (tentWeight_error hε) ?_
  intro ξ
  exact (tentWeight_error hη ξ).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hηε (by norm_num)) (abs_nonneg _))

theorem independent_upper_check : ∃ c R₀ : ℝ, 0 < c ∧ ∀ R : ℝ, R₀ ≤ R →
    M R ≤ R ^ 2 * Real.exp (-c * Real.sqrt (Real.log R)) := by
  obtain ⟨C,hC,h⟩ := independent_local_check
  obtain ⟨K,hK,hcount⟩ := upper_scales hC (by norm_num : (0 : ℝ) < 1 / 64) h
  exact upper_of_scales hK hcount
#print axioms independent_same_sign_check
#print axioms independent_local_check
#print axioms independent_upper_check
LEAN
lake env lean --stdin <<'LEAN'
import HyperbolicCorners.Auto.Upper
#print axioms HyperbolicCorners.Fourier.local_smoothing
#print axioms HyperbolicCorners.upper_bound
LEAN
```

The commands produced the following output on the reviewer's build.

```text
Build completed successfully (6593 jobs).
'independent_same_sign_check' depends on axioms: [propext, Classical.choice, Quot.sound]
'independent_local_check' depends on axioms: [propext, Classical.choice, Quot.sound]
'independent_upper_check' depends on axioms: [propext, Classical.choice, Quot.sound]
'HyperbolicCorners.Fourier.local_smoothing' depends on axioms: [propext, Classical.choice, Quot.sound]
'HyperbolicCorners.upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```
