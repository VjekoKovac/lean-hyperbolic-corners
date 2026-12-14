# From the manuscript to Lean

The source is *The maximum density of a planar set without hyperbolic
corners*, Aleksandar Bulj and Vjekoslav Kovač, 12 December 2026.
The [metadata](../formalization.yaml) identifies the exact TeX source by
SHA-256. Section numbers below refer to that version.

The [declaration index](index.md) gives Lean's types, including hypotheses
and section variables, for every named lemma and theorem in the proof
modules. It links each definition and structure to its body or fields.
This guide records how the assumptions are discharged and how the
constants propagate. All modules named below are under
[HyperbolicCorners/Auto](../HyperbolicCorners/Auto) unless linked separately.

## §1. The target

Write $|A|$ for the completed planar Lebesgue measure. For each real $R\gt 0$,

```math
M(R)=\sup\left\{ |A| \;:\;
\begin{array}{l}
A\subseteq [0,R]\times[0,R], \\[3pt]
A\text{ is Lebesgue measurable and corner-free}
\end{array}
\right\}.
```

Corner-free means that for every $x,y,t\in\mathbb R$ with $t\gt 0$, at least
one of $(x,y)$, $(x+t,y)$, $(x,y+1/t)$ is absent. Even a single exceptional
point can affect this predicate. [Defs](../HyperbolicCorners/Defs.lean)
uses the product volume, its completion via `NullMeasurableSet`, and the
real supremum of the real areas. The definitions extend to arbitrary real
$R$. The proof uses positive radii.

[Extrema](../HyperbolicCorners/Extrema.lean) supplies a nonempty family
(the empty set qualifies), finiteness of the square and the bound $|A|\le R^2$.
The lower bound needs just one admissible witness. For the upper bound,
a violation of a nonnegative estimate passes to an actual measurable
subset of equal area and then to a compact subset of positive area by
inner regularity. Subsets preserve avoidance. There is no assumption of
attainment, Borel measurability of the original set or an almost-everywhere
version of the forbidden configuration.

[Solution](../Solution.lean) proves `HyperbolicCorners.theorem1`. Its
quantifiers are $\exists c,C,R_0\in\mathbb R$, $c,C\gt 0$, followed by
$\forall R\in\mathbb R$ with $R\ge R_0$. With natural logarithms,

```math
R^2 e^{-C\sqrt{\log R}} \le M(R) \le R^2 e^{-c\sqrt{\log R}}.
```

The threshold is the maximum of the two thresholds below. The constant
on each side and the threshold are independent of $R$ and of the set.
`Theorem1` with an initial capital is a proposition in the definitions
module. The lowercase `theorem1` is the proved declaration.

## §2. Construction and lower bound

### The graph in Lemma 2

Fix a sufficiently large real $Q$, let $D=Q^{16}$ and label edges by
$4\mathbb Z\cap[0,D]$. [Walks](../HyperbolicCorners/Auto/Walks.lean)
stores label $4i$ by $i\in\mathbb Z$. `HasGraph Q a 225` asserts a nonempty
finite undirected graph on at most $Q^{225}$ vertices with at least
$aQ^{16}$ distinct incident labels at every vertex, for one absolute
$a\gt 0$. At an endpoint, a label determines the opposite vertex. Different
labels may connect the same pair. If the base label is $i$ in physical
units, and $i+h,i+k$ occur at its two ends, the following system has
no solution in real $s,z$.

```math
sz=D,\qquad Q^7\le s,z\le Q^9,\qquad |s-h|<1,\qquad |z-k|<1.
```

The formal proof constructs this graph as follows.

**1. Shears and exclusion.** [Shears](../HyperbolicCorners/Auto/Shears.lean)
uses $A_i(x,y)=(x-iy,y)$ and $B_i(x,y)=(x,y-ix/D)$.
For $sz=D$, $B_z A_{-s}(u,v)=(u+sv,-u/s)$.
Put $\alpha=1/20000000$ and $\eta=\alpha/\log Q$. A good affine
lattice meets $W$ and avoids $E$, where

```math
\begin{array}{l}
W = \{(u,v) \ : \ Q^{-3} < v < Q^{-2},\ |uv|<\eta\},\\[3pt]
E = \{(u,v) \ : \ Q^3 < u < Q^8,\ |uv|<2\eta\}.
\end{array}
```

With $Q\ge4$, $12/Q\le\eta\le1$, determinant in $[1,2]$, all six
coordinates bounded by $Q$, and frame errors at most $D^{-2}$,
Cramer's rule bounds the relevant integer indices by $Q^{10}$.
The transferred coordinates have errors at most $Q^{-8}$. The
error in the product is at most $12/Q$. The strict inequality
in $W$ thus gives the strict inequality in $E$. Reversing an edge
exchanges the increments. This proves `twoShearExclusion`.

**2. Invariant measure.** Frames, Symmetry, Domain, Reduction and
Invariance use two real columns and a real translation in the plane.
Equality of valid affine lattices is the orbit relation of integer
determinant-one basis changes and integer shifts of the origin.
The chosen representative minimizes the sup norm of all six entries,
with ties resolved by a Borel injection. Each bounded part of an
orbit is finite. A shortest-column reduction and rounding give a
finite-volume cover. The domain $\mathcal D$ of representatives is
measurable, and a countable partition transfers volume under each
required shear. Positivity follows in the next step.

**3. Mass estimate.** Windows gives $|W|=2\alpha$, $|E|=20\alpha$.
[Marked](../HyperbolicCorners/Auto/Marked.lean) takes the point of
$W$ as translation and restricts the diagonal matrix entries to
$[11/10,12/10]$ and the other entries to $[0,1/10]$. The matrix box
has volume $1/10000$. At fixed translation, the cost of any extra
point in $W\cup E$ is at most $36|W\cup E|\le1/20000$.
Uniqueness of the marked point and the separation of basis vectors
in the box give injectivity on passing to $\mathcal D$.
[Supply](../HyperbolicCorners/Auto/Supply.lean) obtains useful
probability at least $\delta_0=2\alpha/(20000|\mathcal D|)\gt 0$
for $Q\ge\max(4,e^\alpha)$. Here $|\mathcal D|$ is six-dimensional
volume. This is the marked-point version of the second moment argument.

**4. Matching and degree.** Law and FromLaw partition the bounded
representatives into at most $Q^{204}$ cells of side $D^{-2}$.
Use $\lceil Q^{224}\rceil$ sample indices on each side.
CellBalance uses the same sample on both sides. Equal marginal cell
probabilities $p$ suffice, because the expected gain of
$4(x+y)-(x-y)^2$ is at least $6p$ per sample and this score is at
most $8\min(x,y)+4$. Averaging selects a sample with enough matches
over all labels. Matching pairs indices within each cell and label,
then maximizes the edge count minus the target degree times the
vertex count over induced subgraphs. This proves `Shear.graph_lemma`
with

```math
a=\frac{\delta_0}{32},\qquad
T=\max\{4,e^\alpha,(24/\alpha)^2,2/\delta_0\},\qquad Q\ge T.
```

### Walks and choice of parameters

For $Q\ge2$ and $0\le R\le Q^{2J}$, $J\in\mathbb N$, the form at
integer $-J\le j\le J$ is
$Q^{8+2j}x+Q^{8-2j}y+\theta_j$ modulo $4D$. Accept an open unit strip
starting at a permitted label. The state at $j$ leads to the state at
$j+5$. Fixing the five terminal vertices costs at most $|V|^5$.
For a corner in the square, $t,1/t\le R$ give an index at which
$s=Q^{8+2j}t$ and $z=Q^{8-2j}/t$ satisfy the product and range conditions.
In that residue class, the earlier horizontal and later vertical labels
agree with the base labels. Reading from the fixed endpoints gives the
forbidden pair of incident labels. Period lifts are controlled for real $Q$.

[Retention](../HyperbolicCorners/Auto/Retention.lean) uses a finite
half-integer grid with at most $10D$ choices per shift. Strict upward
rounding reaches each required open strip. Distinct label words for a
point use disjoint sets of shift vectors. Integrating over the open square
and averaging over the finite grid gives a measurable corner-free set.
The paper uses continuous shifts at cost $4D$. With the finite grid,
[FromGraph](../HyperbolicCorners/Auto/FromGraph.lean) yields

```math
M(R) \ge R^2 (a/10)^{2J+1} Q^{-1125}.
```

[Lower](../HyperbolicCorners/Auto/Lower.lean) takes
$L=\sqrt{\log R}$, $Q=e^L$, $J=\lceil L/2\rceil$.
For $R\ge R_{\mathrm{low}}=\exp((\max\lbrace 1,2,T\rbrace)^2)$ we have
$R\le Q^{2J}$ and $2J+1\le4L$. Thus $C=1125+4|\log(a/10)|$ works.

## §3. Entropy and the upper bound

Take a compact corner-free $A\subseteq[0,R]^2$ with $R\ge1$ and
$m=|A|\gt 0$. Set $f=\mathbf{1}_A$, $\delta=m/R^2\in(0,1]$,
$L=\log(3/\delta)$ and $\beta=\delta/96$. Write
$\tau_h(v)=h^{-1}\max(1-|v|/h,0)$ for $h\gt 0$.

### Smoothing input, Lemma 3

Choose $(X,Y)$ uniformly in $A$, independently of $U$ whose law is
$12012(u-1)^6(2-u)^6\thinspace du$ on $(1,2]$ and zero elsewhere.
[Cutoff](../HyperbolicCorners/Auto/Cutoff.lean) verifies its mass by
an exact polynomial primitive. For every $b\gt 0$, $0\lt \varepsilon\le1$,
use $Z_1=(X+bU,Y)$ and $Z_2=(X,Y+b^{-1}/U)$.
With the absolute $B\gt 0$ obtained in §4 and $\sigma=1/64$,

```math
\mathbb{E}\left[
(f \ast_1 \tau_{\varepsilon b})(Z_1)
(f \ast_2 \tau_{\varepsilon/b})(Z_2)
\right] \le 256B\varepsilon^\sigma.
```

`Smoothing.smoothing` states this after multiplication by $m$. Its local
hypothesis is discharged by `Fourier.local_smoothing` in
[Upper](../HyperbolicCorners/Auto/Upper.lean). The selected polynomial
has order-six zeros at both endpoints. Its zero extension has finite
smoothness. The proof uses this one density throughout.

### Loss at each tested scale

**1. Probability space.** Sample, SampleIntegral and GridSmoothing add
two independent shifts uniform on $[0,2^n)$, $n=\lfloor\log R/\log 2\rfloor$.
The same $U$ determines both endpoints. For $0\le j\le n-5$ set
$k_1=j$, $k_2=-j$, $b_i=2^{k_i}$. Average in coordinate $i$ on the
shifted half-open grid of mesh $2^k$, $k\le n$. RandomGrids proves
that averaging the shifts yields the tents. GridProfile caps $k$ at
$n$ outside this range. All tested meshes are unchanged.

**2. Budget.** For $F^i_k$ the grid averages,
$H_i(k)=m^{-1}\mathbb E\int F^i_k\log F^i_k$ lies in $[-L,0]$ and
is nonincreasing. The support has area at most $3R^2$, the averages
have integral $m$ and range $[0,1]$. For a fine average $q$ and
parent $p\gt 0$, the gap $q\log(q/p)-q+p$ is nonnegative and at least
$p/8$ when $q\le p/2$. Zero parents have zero fine average and
$0\log 0=0$. Nesting cancels the tangent term.

**3. Constants.** Define $P=\max(48048,256B)$ and choose

```math
\begin{array}{l}
d = \left\lceil\frac{\log(4096P)+2L}{\sigma\log 2}\right\rceil, \\[3pt]
K = \max\left(512P,\frac{2\log(4096P)+2}{\sigma\log 2}+12\right).
\end{array}
```

Then $d\ge1$, $P2^{-d\sigma}\le\beta^2/4$ and $d+5\le KL$.
A parent has mesh $32 b_i$ and a fine cell has mesh $2^{-d}b_i$.
Put $\Delta_i=H_i(k_i-d)-H_i(k_i+5)$.

**4. Low density.** DisplacementDensity, Displacement, Passage and
Transport prove the displacement density bound $48048/b_i$ and
compare fine and coarse averages within a parent. The last $2b_i$
of a parent and parents below $2\beta$ each cost at most $1/16$.
The probability of a fine density below $\beta$ at endpoint $i$ is at most
$1/8+256P\Delta_i$. The smoothing input bounds the expected product
by $\beta^2/4$, so the sum of the two low-density probabilities is
at least $3/4$. Thus $1\le512P(\Delta_1+\Delta_2)$.

**5. Sum and invert.** [Entropy](../HyperbolicCorners/Auto/Entropy.lean)
writes $\Delta_1+\Delta_2=F(j)-F(j+d+5)$ for
$F(j)=H_1(j-d)-H_2(-j+5)$. Summation costs at most $2(d+5)L$.
[UpperGrid](../HyperbolicCorners/Auto/UpperGrid.lean) concludes
$\max(n-4,0)\le2K^2L^2$. The positive part is natural-number
subtraction. [Invert](../HyperbolicCorners/Auto/Invert.lean) uses

```math
c=\frac{1}{4K},\qquad R_{\mathrm{up}}=\exp\left(\max\{10,(4K\log 3)^2\}\right).
```

Inner regularity now gives the upper bound for $M(R)$.
The common threshold in §1 is $R_0=\max(R_{\mathrm{low}},R_{\mathrm{up}})$.

## §4. Fourier proof of the smoothing input

The auxiliary statement is specialized to the pairing needed for
Theorem 1. For a compact corner-free $A$ in a closed square of side
$16$ and a compact $V\subseteq A$, integrate the smoothed product over
base points in $V$ at $b=1$. The upper bound is
$B\varepsilon^{1/64}|A|$. The general local inequality for two arbitrary
$L^4$ inputs in the manuscript is outside the formalized claim.

1. **Localization.** [Localization](../HyperbolicCorners/Auto/Localization.lean)
   uses the area-preserving map $(x,y)\mapsto(bx,y/b)$. For scale one,
   average over translates of the unit square. Both legs sample values
   inside the concentric square of side $16$. The integrated overlap factor
   is $256$. Compactness and pointwise avoidance give a single finer
   width $0\lt \eta\le\varepsilon$ for which the finer product vanishes.

2. **Fourier variables.** Use $e(t)=\exp(2\pi\mathrm{i} t)$, the partial
   transforms in $x$ and $y$ with negative sign, and
   $\mu(\xi,\nu)=\int_1^2 e(\xi u+\nu/u)\zeta(u)\thinspace du$.
   Slices, Coefficient, Weighted and IntegralPlancherel control the
   coefficient norms for $m=|A|\le256$. Tent obtains the tent transform
   $w_h$ by Parseval on intervals. Its modulus is at most one and
   $|1-w_h(\xi)|\le8h|\xi|$. Trunc, InvertPiece, FrequencyLimit and
   Inversion justify the limiting integral for each positive width.
   This permits comparing the widths $\varepsilon,\eta$ directly.

3. **Multiplier.** On $N\le\max(|\xi|,|\nu|)\lt 2N$, $N\ge1$, the two
   same-sign rectangles have $\pm\xi,\pm\nu\in[N/8,2N]$ with a common
   sign. Off them, Nonstationary integrates by parts twice to obtain
   $10^{16}N^{-2}$. On the positive rectangle put $r=\xi/N$, $s=\nu/N$.
   StationaryWeight and Stationary remove $e(2N\sqrt{rs})$. For
   $w=\sqrt{s/r}$, the centered phase obeys
   $rw(u+w)\theta_s=-u\theta_u$. This controls the derivative through
   the critical point. The amplitude after extracting $N^{-1/2}$ and
   its $s$ derivative have a uniform bound
   $A_0=322\max(10^6,C_w)$, with $C_w\gt 0$ furnished by compactness in
   `weight_bounds`. Only this one parameter derivative is used.
   Reflection and complex conjugation treat the negative rectangle.

4. **Differences and rows.** Expansion and Correlation use shifts
   $(a,b)=(\xi-\xi',\nu-\nu')$. The squared correlation integrals are
   each at most $16m$. For $L=|a|+|b|\ge1$, normalize $A'=a/N$,
   $B'=b/N$. On the intersection of the original and shifted rectangles,
   write $P=\sqrt x+\sqrt{x'}$, $P'=\sqrt{x-A'}+\sqrt{x'-A'}$.
   Rationalizing the row derivative reduces the exceptional set to a
   sublevel set of $((P')^2-P^2)y-B'(P')^2$.
   RowIntegral, ShiftBlock, Gram, Schur, Operator and Rescale use
   $\rho=L^{-1/4}$, obtaining the shifted bilinear bound
   $B_0 N L^{-1/8}\lVert f\rVert_2\lVert g\rVert_2$ for the kernel
   $N\mu(\xi,\nu)\overline{\mu(\xi-a,\nu-b)}$ with the support
   requirements in [ShiftBound](../HyperbolicCorners/Auto/ShiftBound.lean).
   Here $B_0=\sqrt{G(2A_0^2)}$, where
   $O=4\cdot14336+2\cdot786432\cdot14336^2$ and
   $G(t)=4t^2+4(2O+2)t^2$.

5. **Decay and summation.** OnSign splits off the small-shift square
   of side $2N^{1/4}$. On its complement $L^{-1/8}\le N^{-1/32}$.
   The squared norm bound uses $K_s=1024A_0^2+32B_0$. Shells pairs
   with the test indicator, giving a low-frequency bound $32m$ and
   a shell bound $K_h mN^{-1/64}$, $K_h=64\cdot10^{16}+2(K_s+1)$.
   Difference and Telescope split the weight difference into two
   terms with cost $32\min(1,\varepsilon N)$ each. Dyadic sums over
   $N=2^j$ for $j\ge0$. With $r=2^{-1/64}$ the summation constant is
   $D_s=((1-r)^{-1}+(2r-1)^{-1})/r$. Thus
   $B=2048+64K_h D_s$ suffices. Passing to the limit and using the
   vanishing finer product gives `Fourier.local_smoothing`.

The proof supplies existential absolute constants. It makes no claim to
optimal numerical constants. The separate [finite-scale bounds](../HyperbolicCorners.lean)
for $R\ge1$ use Band and Elementary and play no role in Theorem 1.
