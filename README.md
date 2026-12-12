# The maximum density of a planar set without hyperbolic corners

Lean 4 formalization of Theorem 1 of Aleksandar Bulj and Vjekoslav Kovač,
12 December 2026. Both bounds are proved in this repository.

For real $R>0$, let $M(R)$ be the supremum of the Lebesgue measures of
all Lebesgue-measurable subsets of $[0,R]^2$ containing no triple

$$
(x,y),\quad (x+t,y),\quad (x,y+1/t),\qquad x,y\in\mathbb R,\quad t>0.
$$

There are absolute real constants $c,C>0$ and a threshold $R_0$ such that
for every real $R\ge R_0$,

$$
R^2 \exp(-C\sqrt{\log R})\le M(R)\le R^2 \exp(-c\sqrt{\log R}).
$$

The logarithm is natural. The sets are measurable in the Lebesgue
completion. Containment and avoidance are pointwise.

## Reading the result

~~~lean
import Solution

#check HyperbolicCorners.theorem1
#print axioms HyperbolicCorners.theorem1
~~~

| File | Purpose |
| --- | --- |
| [Challenge.lean](Challenge.lean) | Independently reviewed statement and the three mathematical definitions, importing only Mathlib |
| [Solution.lean](Solution.lean) | Combines the [lower](HyperbolicCorners/Auto/Lower.lean) and [upper](HyperbolicCorners/Auto/Upper.lean) bounds at a common threshold |
| [Definitions](HyperbolicCorners/Defs.lean) and [extrema](HyperbolicCorners/Extrema.lean) | The completed measure, the supremum and reduction by inner regularity |
| [Proof guide](docs/proof.md) and [declaration index](docs/index.md) | Correspondence with the manuscript, domains, constants, proof changes and formal types |
| [Axioms.lean](Axioms.lean) and [verification guide](docs/verification.md) | Commands, raw checker output, trust assumptions and limitations |
| [AI reviews](reviews/) | Separate checks of the statement, exposition and mathematical arguments |
| [formalization.yaml](formalization.yaml) and [comparator.json](comparator.json) | Project metadata and the comparison target for Palomar |

## Reproducing the checks

Use a Linux checkout with Git, Elan, Python 3 and bubblewrap. The toolchain
and dependency revisions are pinned. Run from the repository root.

~~~bash
bash scripts/cache.sh
bash scripts/build.sh
bash scripts/compare.sh
bash scripts/negative-control.sh
bash scripts/replay.sh
~~~

The [Lean build workflow](.github/workflows/lean.yml) starts on push,
pull request or manual dispatch. The [archived checks](verification/)
are local. Lean Comparator accepted the theorem using Lean's kernel
and nanoDa. An independent con-ron replay with the verified checker
accepted 56,522 declarations.

The theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.
The standalone challenge has one intentional `sorry` for its target.
The solution never imports the challenge. The proof and all definitions
used by it have zero admissions.

## Authorship and reuse

The formalization authors are Aleksandar Bulj and Vjekoslav Kovač.
Codex AI agents developed the Lean proofs and documentation and performed
the labelled AI reviews. No human sign-off is recorded here.
The [notice](NOTICE) identifies reused Lean results, adaptations and
upstream revisions. The project is distributed under [Apache 2.0](LICENSE).
