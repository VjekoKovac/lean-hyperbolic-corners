# Independent AI review of the entropy argument

I am a Codex AI reviewer. I compared the random grids, entropy loss and
conversion to the upper bound with Section 3 of the Bulj–Kovač manuscript.
I found no missing hypothesis or mathematical gap in the reviewed steps.
The independent part of this review concerns the grid and entropy modules,
`Invert` and the use of inner regularity in `Extrema`. It carries no human
sign-off.

I wrote `GridSmoothing`, `Localization`, `InvertPiece`, `FrequencyLimit` and
`Inversion` on the upper side and `Retention`, `CellBalance` and `Marked`
on the lower side. I exclude these files from my independent assessment.
In particular, I checked the use of the product identity and the global
smoothing estimate at their interfaces in `UpperGrid`. This review does
not certify their derivations or the Fourier estimates in Section 4.

## Result and assumptions

`HyperbolicCorners.upper_scales` assumes positive real constants
\(C,\sigma\) and `LocalIndicatorEstimate ζLaw C σ`. It produces a single
\(K>0\) for all real \(R\ge1\) and all compact corner-free
\(A\subseteq[0,R]^2\) of positive area \(m\). With
\(\delta=m/R^2\), \(L=\log(3/\delta)\) and
\(N=\lfloor\log_2 R\rfloor\), the conclusion is

\[
 \max(N-4,0) \le 2K^2L^2 .
\]

The analytic input is explicit in the type of `upper_scales`. In
`Upper.lean`, `upper_bound` supplies it from `Fourier.local_smoothing` at
\(\sigma=1/64\) and uses `upper_of_scales` to finish.

## Checks and differences from the manuscript

- **Random experiment.** `Sample` and `SampleIntegral` use normalized area
  on \(A\), one shared parameter \(U\) and two independent shifts uniform
  on \([0,2^N)\). The horizontal direction uses `false` and the vertical
  direction uses `true`. Coordinate swaps retain the other coordinate
  and select the correct shift. Only the shifts are averaged separately
  at fixed starting point and parameter. The two endpoint densities
  need no independence assumption.
- **Parameter law.** The paper takes a smooth density supported compactly
  inside \((1,2)\). `Cutoff` instead uses
  \(12012(u-1)^6(2-u)^6\) on \((1,2]\), which has closed support \([1,2]\)
  and vanishes at both endpoints. Section 3 needs its normalization,
  bounds, almost-sure range and smoothing inequality for that same law.
  `Transport` clips \(u\) into \([1,2]\) to obtain displacement bounds
  everywhere. This changes neither displacement almost surely.
- **Grids.** `RandomGrids` uses half-open cells and proves nesting,
  mass preservation and the tent average by integrating over whole
  periods of the shift. `GridProfile` extends the mesh to all integer
  indices by \(2^{\min(k,N)}\). `Source.scaleData` checks both parent
  indices \(j+5,-j+5\le N\), so the truncation leaves all tested meshes
  unchanged. The paper's \(n\) corresponds to \(N\) here. The argument
  `n` of `GridData` counts tests, including both endpoints
  \(0\le j\le N-5\). Natural subtraction gives zero tests for \(N<5\).
- **Entropy.** The measure used for each profile includes the factor
  \(1/m\) exactly once. The averaged coordinate lies in \([-R,2R]\)
  wherever the average is nonzero. The total measure is at most
  \(3/\delta\) and each average integrates to one. The tangent at
  \(\delta/3\) gives the lower budget \(-L\), and the range \([0,1]\)
  gives the upper budget zero. For a fine average \(q\) and its parent
  \(p>0\), the gap \(q\log(q/p)-q+p\) is nonnegative and at least
  \(p/8\) for \(q\le p/2\). The proof of \(\log 2\le3/4\) uses
  \(2\le(9/8)^6\) and \(\log x\le x-1\). Zero fine averages obey
  \(0\log0=0\), and a zero parent forces a zero fine average.
  The mesh ratio controls the integrability of
  \((\log p+1)(q-p)\), whose integral vanishes by nesting.
  `GridProfile.lowMass_le` applies this argument to all parents together.
  It also implies monotonicity of the entropy.
- **Displacements.** At \(b_1=2^j\), \(b_2=2^{-j}\) the two steps are
  \(b_1U\) and \(b_2/U\). The Jacobian bound \(b_i/4\) in
  `DisplacementDensity` gives a measure bound of \(48048/b_i\) times
  target length. Restriction to one parent makes the relevant length
  finite. `Displacement` and `Passage` integrate over pairs in the same
  parent by Fubini, giving the factor \(32C'\) for
  \(C'=\max(48048,256C)\). The final \(2b_i\) of a parent of length
  \(32b_i\) has probability \(1/16\). Parents below \(2\beta\), with
  \(\beta=\delta/96\), cost at most another \(1/16\). Thus each
  low-density probability is bounded by
  \(1/8+256C'\Delta_i\), with
  \(\Delta_i=H_i(k_i-d)-H_i(k_i+5)\), \(k_1=j\), \(k_2=-j\).
- **Summation.** `choose_mesh` uses the same
  \(d=\lceil(\log(4096C')+2L)/(\sigma\log2)\rceil\ge1\)
  at every scale. It proves \(C'2^{-d\sigma}\le\beta^2/4\) and
  \(d+5\le KL\) with
  \(K=\max(512C',(2\log(4096C')+2)/(\sigma\log2)+12)\).
  `rare_low_density` directly lower-bounds the sum of the two event
  probabilities by \(3/4\), a sufficient consequence of the paper's
  stronger union estimate. This gives
  \(1\le512C'(\Delta_1+\Delta_2)\).
  For \(F(i)=H_1(i-d)-H_2(-i+5)\), the combined loss is exactly
  \(F(j)-F(j+d+5)\). Telescoping in `sum_windows_le` gives a total
  at most \(2(d+5)L\), including the two ends of the scale range.
- **Inversion and measurability.** `Invert` chooses \(c=1/(4K)\) and
  \(R_0=\exp(\max(10,(4K\log 3)^2))\). The threshold absorbs both
  rounding in the scale count and the factor three in the logarithm.
  `M_le_of_compact` first takes an actual measurable subset of equal
  area inside a set measurable in the completion. Any violation of the
  bound gives a compact subset of positive area still violating it.
  Both subset steps preserve literal corner avoidance.

## Local checks

I reran these commands from the repository root with Lean 4.36.0 and
the existing build cache.

```sh
lake build HyperbolicCorners.Auto.UpperGrid
lake env lean --stdin <<'LEAN'
import HyperbolicCorners.Auto.UpperGrid
#print axioms HyperbolicCorners.RandomGrid.Source.law
#print axioms HyperbolicCorners.RandomGrid.Source.gridData
#print axioms HyperbolicCorners.grid_bound
#print axioms HyperbolicCorners.upper_scales
#check HyperbolicCorners.upper_scales
LEAN
lake build HyperbolicCorners.Auto.Invert
lake env lean --stdin <<'LEAN'
import HyperbolicCorners.Auto.Invert
#print axioms HyperbolicCorners.upper_of_scales
LEAN
```

```text
Build completed successfully (5735 jobs).
'HyperbolicCorners.RandomGrid.Source.law' depends on axioms: [propext, Classical.choice, Quot.sound]
'HyperbolicCorners.RandomGrid.Source.gridData' depends on axioms: [propext, Classical.choice, Quot.sound]
'HyperbolicCorners.grid_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'HyperbolicCorners.upper_scales' depends on axioms: [propext, Classical.choice, Quot.sound]
HyperbolicCorners.upper_scales {C σ : ℝ} (hC : 0 < C) (hσ : 0 < σ)
  (hlocal : HyperbolicCorners.Smoothing.LocalIndicatorEstimate HyperbolicCorners.Fourier.ζLaw C σ) :
  ∃ K,
    0 < K ∧
      ∀ {R : ℝ},
        1 ≤ R →
          ∀ (A : Set (ℝ × ℝ)),
            IsCompact A →
              A ⊆ Set.Icc 0 R ×ˢ Set.Icc 0 R →
                HyperbolicCorners.CornerFree A →
                  0 < MeasureTheory.volume.real A →
                    ↑(⌊Real.log R / Real.log 2⌋₊ - 4) ≤
                      2 * K ^ 2 * Real.log (3 / (MeasureTheory.volume.real A / R ^ 2)) ^ 2
Build completed successfully (5261 jobs).
'HyperbolicCorners.upper_of_scales' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These checks concern the local Lean modules listed above. They do not
establish a Comparator result, GitHub workflow status or registry acceptance.
