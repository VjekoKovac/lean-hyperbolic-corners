# Independent AI review of the lower bound

A separate Codex agent reviewed the lower bound against Section 2 of the
uploaded Bulj–Kovač manuscript. The reviewer worked on Fourier estimates
for the upper bound and did not write the lower-bound modules. This is
an AI review. It does not record human sign-off.

**Finding.** `HyperbolicCorners.lower_bound` proves the lower half of
Theorem 1 unconditionally. I found no mathematical gap or weakening of
its conclusion. The changes from the paper concern the implementation of
the construction and the values of absolute constants.

## Scope of the conclusion

I traced the 19 project modules imported by or including
`HyperbolicCorners.Auto.Lower`. The real constants \(C>0\) and \(R_0\) are
chosen once, before quantifying over real \(R\ge R_0\). The target is

\[
 R^2\exp(-C\sqrt{\log R})\le M(R).
\]

The definition in `Defs.lean` uses the real supremum of areas of sets
measurable in the Lebesgue completion and contained in the closed square.
The three membership tests use actual points and every real \(t>0\).
The construction gives a Borel measurable witness inside the square.
`area_le_M` bounds all candidate areas by the finite area of the square
before using the order property of the supremum. The proof does not
assume that a maximizing set exists.

## Checks along the construction

### Invariant probability and the supply of good lattices

- `Frames`, `Symmetry`, `Domain`, `Reduction` and `Invariance` use the
  same six real parameters and determinant range \([1,2]\) as the paper.
  Two valid frames represent the same affine lattice exactly when they
  differ by one of the enumerated determinant-one integer basis changes
  and integral lattice translations. The proof checks volume preservation
  of these changes and of both shears.
- The choice of representative differs from the paper. It minimizes
  the sup norm of all six entries, breaking ties by a Borel injection.
  Finiteness of the orbit inside a bounded ball gives existence.
  A separate finite-volume covering argument minimizes the length of the
  first column among oriented bases and reduces the other column and the
  translation by rounding. When the first coordinate of the selected
  column is zero, the argument exchanges the two axes and exchanges them
  back. The proof of invariance partitions representatives into countably
  many disjoint pieces. It establishes measurability and finiteness
  before normalizing the measure.
- `Windows`, `Marked` and `Supply` keep the paper's regions \(W,E\) and
  prove their areas \(2\alpha,20\alpha\) for \(\eta=\alpha/\log Q\).
  The proof singles out the point in \(W\) as the translation vector
  and bounds the volume of matrices for which a second point lies in
  \(F=W\cup E\). This implements the difference-count argument directly.
  The matrix box has volume \(1/10000\). At sup distance \(r\ge 1\)
  at most \(9r^2\) indices contribute, each with density at most
  \(4/r^2\). For \(\alpha=1/20000000\) the extra-point cost is at most
  \(36|F|\le 1/20000\), leaving volume at least \(|W|/20000\).
  The mark is unique. Separation inside the small matrix box also
  forces the two columns to agree if two marked frames describe the
  same lattice. This injectivity is essential for transferring the
  volume lower bound to the chosen domain.
- `law_supply` supplies the positive mass \(\delta\) uniformly in large
  \(Q\). The hypotheses in `HasLaw` are all discharged. The proof only
  needs invariance under the specific shears used by the construction.

### Geometric exclusion, matching and pruning

- `Shears` uses \(D=Q^{16}\), coefficient tolerance \(D^{-2}\) and
  representatives bounded by \(Q\). The permitted box grows with \(Q\).
  Cramer's rule bounds both integer coordinates by \(Q^{10}\), giving
  coordinate errors at most \(Q^{-8}\). The four errors in the product
  identity sum to at most \(12/Q\). The strict bound \(|ab|<\eta\)
  from the witness and \(12/Q\le\eta\le1\) give a strict product
  bound \(<2\eta\), as needed for membership in the open region \(E\).
  The reversed edge swaps the roles of the two increments.
- `FromLaw` uses at most \(Q^{204}\) cells and
  \(N=\lceil Q^{224}\rceil=\lceil D^{14}\rceil\) indices per side.
  `CellBalance` uses copies of one sample on the two sides. With counts
  \(x,y\) the score is \(4(x+y)-(x-y)^2\). It satisfies
  \(\mathrm{score}\le 8\min(x,y)+4\), so a large score gives a
  **lower** bound on the number of matches. Equal cell probabilities
  \(p\) imply expected score gain at least \(6p\) per step. The argument
  chooses a sample with at least the mean total gain, avoiding an
  independence assumption between the two sides.
- `Matching` distinguishes sample indices even for repeated lattices.
  Each label occurs at most once at each vertex, and different labels
  may join the same pair. Maximization of the edge surplus over vertex
  subsets gives a nonempty induced graph with the required minimum
  degree. The resulting `graph_lemma` gives at most \(Q^{225}\) vertices
  and degree at least \(aQ^{16}\), with \(a=\delta/32>0\).

### Walks, shifts and optimization

- `Walks` stores a label as an integer \(i\) representing \(4i\).
  The state at index \(j\) goes to the state at \(j+5\). Choosing a
  common terminal vector incurs at most \(|V|^5\) in the count.
  A finite search through the scales gives a balanced index in
  \([-J,J]\) when \(t,1/t\le R\le Q^{2J}\). Both increments lie in
  \([Q^7,Q^9]\), with product \(Q^{16}\). Bounds on the period lifts
  rule out wraparound even for real, nonintegral \(Q\). The earlier
  horizontal and later vertical labels agree in the needed direction.
- `Retention` replaces continuous uniform shifts by a finite grid of
  half-integers of cardinality at most \(10D\) per index. Strict
  upward rounding covers the open unit strips even at their endpoints.
  A successful vector of shifts for one label word cannot realize
  another distinct word at the same point. Tonelli and averaging on
  the open square then give a single choice of shifts.
- `lower_of_graph` yields area at least
  \(R^2(a/10)^{2J+1}/(Q^{225})^5\). In `Lower`, put
  \(L=\sqrt{\log R}\), \(Q=\exp L\) and \(J=\lceil L/2\rceil\).
  The threshold ensures \(L\ge1\), \(R\le Q^{2J}\) and \(2J+1\le4L\).
  Thus the coefficient \(1125+4|\log(a/10)|\) is sufficient.
  The changed absolute costs preserve the required exponent.

## Independent local checks

I reran the following commands in the project using Lean 4.36.0, with
the existing Mathlib cache and project build directory.

```sh
lake build HyperbolicCorners.Auto.Lower
lake env lean --stdin <<'LEAN'
import HyperbolicCorners.Auto.Lower
#print axioms HyperbolicCorners.Shear.law_supply
#print axioms HyperbolicCorners.Shear.graph_lemma
#print axioms HyperbolicCorners.lower_of_graph
#print axioms HyperbolicCorners.lower_bound
#check HyperbolicCorners.lower_bound
LEAN
```

```text
Build completed successfully (5793 jobs).
'HyperbolicCorners.Shear.law_supply' depends on axioms: [propext, Classical.choice, Quot.sound]
'HyperbolicCorners.Shear.graph_lemma' depends on axioms: [propext, Classical.choice, Quot.sound]
'HyperbolicCorners.lower_of_graph' depends on axioms: [propext, Classical.choice, Quot.sound]
'HyperbolicCorners.lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
HyperbolicCorners.lower_bound :
  ∃ C R₀, 0 < C ∧ ∀ (R : ℝ), R₀ ≤ R → R ^ 2 * Real.exp (-C * √(Real.log R)) ≤ HyperbolicCorners.M R
```

This review covers the lower bound. It makes no claim about the upper
bound, the combined comparison, a remote workflow or Palomar acceptance.
