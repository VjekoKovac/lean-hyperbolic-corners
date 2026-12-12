# AI review of the statement and proof structure

I compared the 12 December 2026 manuscript with `Challenge.lean` and
`HyperbolicCorners/Defs.lean`. I did not write the specification. I contributed
proofs about walks, frame reduction, displacement, and Fourier correlations,
so this is an independent reading of the statement and a contributor's
review of the proof structure.

**Statement.** I found no change in mathematical scope. The three points use
the same base coordinates and one strictly positive real parameter. All
memberships and square containment are pointwise. Completed Lebesgue
measurability allows sets differing from Borel sets on null sets without
identifying their corner conditions. The supremum ranges over areas, and
the comparison is simultaneous for every real radius above one threshold.
The signs, exponents, quantifier order, and roles of the two constants agree
with Theorem 1.

**Reading the proof.** In `HyperbolicCorners/Auto`, start with `Lower.lean`
for the choice of parameters and `Supply.lean` for the graph. The labels in
`Walks.lean` are integer indices, so the displacement between labels is four
times the index difference. The five-step recurrence explains the fifth
power in `FromGraph.lean`. The finite shift grid changes the cost per step
to at most $10D$. The theorem only requires absolute constants.

For the converse, `Invert.lean` turns the scale count into the exponential
estimate. Read `UpperGrid.lean` and `Entropy.lean` for that count. The local
input in `Localization.lean` concerns compact indicators paired with a compact
subset. This specialization suffices because `Extrema.lean` passes to actual
compact subsets and `Inversion.lean` uses compactness to eliminate a finer
smoothing. The formalization makes no claim to the paper's separate local inequality
for general $L^4$ inputs. `OnSign.lean` estimates a **squared** norm, explaining
why the exponent there is $1/32$ while the smoothing exponent is $1/64$.

**Final assembly, 12 December 2026.** The text of the theorem type in
`Solution.lean` matches `Challenge.lean`. I traced the use of
`Shear.graph_lemma` in `lower_bound` and `Fourier.local_smoothing` in
`upper_bound`. Both sides discharge their auxiliary hypotheses.
`theorem1` takes the larger threshold. The description in
`formalization.yaml` preserves this result. I matched the manuscript
digest and located all seven alignment entries in the solution imports.

**Verification scope.** I inspected the local import closure, the axiom
reports and the recorded verification outputs. The zero placeholder count
covers the solution. The separate challenge contains one placeholder and
is absent from the solution imports. The negative control rejected it as
a candidate. The archived Comparator input hashes match the files I
reviewed. Both Lean and NanoDa accepted the solution according to that log.
The axiom report for `theorem1` lists only `propext`, `Classical.choice`
and `Quot.sound`. I read the con-ron replay log without rerunning the
checkers. Workflow lint and local metadata validation do not establish a
GitHub run or Palomar registration.
