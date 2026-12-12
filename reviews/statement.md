# Statement fidelity review

**AI review by a separate Codex agent.** The reviewer did not draft
`Challenge.lean` or `Defs.lean`. The same reviewer contributed some proof
modules and verification scripts. This review covers the mathematical
statement independently of those proof modules.

| Source in the uploaded manuscript | Comparator specification |
| --- | --- |
| Equation (1.1) | `CornerFree` negates the simultaneous membership of three actual points. The quantifiers range over all real coordinates and positive real leg lengths. The horizontal displacement is `t`, and the positive vertical displacement is `1/t`. This fixes the lower-left orientation and area one half. |
| Definition immediately before Theorem 1 | `Admissible` requires pointwise containment in the **closed** square, together with `NullMeasurableSet A volume`. This is measurability for the completion of the product of the two one-dimensional Lebesgue measures. The corner condition is pointwise even on a null subset. |
| Extremum | `M` uses the real supremum and area `volume.real A`. The empty set is admissible and all these areas are finite, bounded by the area of the square. No attainment assumption or restriction to compact sets enters the definition. |
| Theorem 1 | The constants are strictly positive reals chosen before the universal quantifier over real `R`. One threshold suffices for both inequalities. The threshold may be enlarged to at least one. Both factors are `R ^ 2`, the logarithm is natural, and the negative coefficient is `C` on the lower side and `c` on the upper side. Neither inequality is strict. |

The three definitions have the same bodies in the independent specification
and in the implementation's definitions module. The conclusion agrees with
the proposition `HyperbolicCorners.Theorem1` in the latter. The standalone
challenge imports only Mathlib. Its single admitted proof is an input to
the comparison and must stay outside the solution's import closure.
The challenge has no hypotheses about lattices, smoothing, random grids,
Fourier shells or numerical certificates.

**Finding.** The reviewed specification matches the full statement of
Theorem 1. This is a statement review. Acceptance of an actual candidate
requires a separate successful comparison for this exact target. A
conditional reduction alone would fail this criterion.

## SHA-256 at review

| Input | SHA-256 |
| --- | --- |
| Uploaded `hyperbolic_corners_bounds.tex` | `2cce26d2260eac96e33c5a42103bc33697374ca7907cd3c92e64261a3cfda360` |
| `Challenge.lean` | `5df621768e46f8036e792f04536de15da7afc2b8ad0056211af6a1fdc3a4a652` |
| `HyperbolicCorners/Defs.lean` | `ee53c54715bf2de2a93fd37eb177c8c9606f7b8ba7281a7faca41b3fcc2a073e` |
| `comparator.json` | `64fc8619ee5047c3c45fb4a27ae973c80edee5dc2df3bc10f7e89bd6490e0f06` |
