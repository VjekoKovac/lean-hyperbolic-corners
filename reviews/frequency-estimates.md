# AI review of the frequency estimates

A separate Codex agent reviewed the argument in §4 against the formal
interfaces and calculations in `HyperbolicCorners/Auto`. The independent
part of this review concerns the row estimates, the Gram argument, the
nonstationary region and the split into small and large shifts. The reviewer
also contributed the cutoff, stationary phase, Schur, tent and dyadic
summation modules. Remarks about those modules record implementation
choices and are self-review.

## Checks on the reduction

1. **Phase and shifts.** Squaring the multiplier pairs frequencies
   `(ξ,ν)` and `(ξ-a,ν-b)`. The first partial coefficient has transverse
   frequency `b` and the second has transverse frequency `a`. In
   `Coefficient.lean`, the order of the arguments of the second `corr`
   is therefore reversed. The `mem_block` lemma
   in `ShiftBlock.lean` intersects the original and shifted intervals.
   This ensures positivity of every square root used to differentiate.
2. **Rows.** The denominator upon rationalization is
   $P\sqrt y\,P'\sqrt{y-B}(P\sqrt y+P'\sqrt{y-B})$.
   Its numerator in absolute value is
   $ |((P')^2-P^2)y-B(P')^2|$. The proof of
   `affine_sublevel` includes the zero-slope case. The lower derivative
   estimate is only inverted where the rows are separated and the shift
   size is positive. In `row_integral_le` the two outer intervals and the
   clipped exceptional interval cover the full range even for a critical
   point outside it.
3. **Norm of the operator.** The form in `Operator.lean` puts the conjugate
   on the second input copy. `image_sq_le` applies the Gram form to the
   conjugated input, accounting for the opposite convention in the Schur
   lemma. The parameter $\rho=L^{-1/4}$ gives $\rho^4L=1$, and the
   square root gives $L^{-1/8}$. The adjoint estimate is used in
   bilinear form, so exchanging input and output causes no loss.
4. **Shift integration.** In `OnSign.lean` the small-shift square has
   area $4N^{1/2}$, and contains the diamond of the manuscript. The
   factor $m^2$ in the small-shift estimate becomes at most $256m$
   on the localized square. On the complement, $L\ge N^{1/4}$ gives
   $L^{-1/8}\le N^{-1/32}$. Cancellation of the factor $N$ uses
   the definition of the normalized kernel. The coefficient energies in
   `Correlation.lean` have bound $16m$ each. Taking square roots at
   the end of the shell estimate gives the exponent $1/64$.
5. **Complementary frequencies.** The derivative gap in
   `Nonstationary.lean` applies for opposite signs and for either small
   component. Its endpoint convention is compatible with the closed
   supporting rectangles. Two integrations by parts give $O(N^{-2})$
   for the multiplier. An area of order $N^2$ costs one power of
   $N$ after Cauchy–Schwarz. This leaves enough decay for the same
   target exponent.

## Implementation choices

The weight $12012(u-1)^6(2-u)^6$ on the integration interval has exact
mass one and vanishes to sixth order at both endpoints. Extended by zero
it has finite smoothness. The proof uses only the derivatives required
for the displayed integrations by parts. With $w=\sqrt{s/r}$, the ratio
of the second-frequency derivative to the spatial derivative of the
centered phase extends to $-u/(rw(u+w))$. The identity is proved after
multiplication by the spatial derivative, so the critical point itself
causes no division by zero. The only amplitude derivative needed by the
row argument is in the second variable.

The centered interval has half-length $ε/2$, and its autocorrelation
after normalization has value $1/ε$ at zero. The Parseval argument in
`Tent.lean` gives the inverse integral at every point. The dyadic bound
uses $r=2^{-σ}$ and $a=(2r-1)^{-1}$, valid for $0<σ<1$. The
induction on truncated sums keeps the extra positive term $aε$ to
cancel the error from the first shell.

## Scope

I found no mismatch in the signs, normalization, domains or exponent
calculations above. These checks cover ingredients of the analytic
estimate. They do not establish that all the ingredients have been
assembled into the extremal theorem. The build, axiom and comparison
reports determine the status of the assembled proof.
