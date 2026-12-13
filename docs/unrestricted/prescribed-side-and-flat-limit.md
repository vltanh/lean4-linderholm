# A prescribed side direction and the thin-body limit

## Prescribed-side triangle theorem

**Theorem.** Let `K` be a compact convex planar body with nonempty interior,
and fix any unoriented line direction. There is a triangle containing `K`
with one side parallel to that direction and area at most `2 A(K)`.
The constant `2` is sharp already for a rectangle with the prescribed
direction parallel to one of its sides.

More precisely, let `T₋` and `T₊` denote the least areas of enclosing
triangles whose distinguished side lies on the two supporting lines of `K`
parallel to the prescribed direction. Then

\[
 T_-T_+\le 4A(K)^2.
\]

This theorem concerns arbitrary enclosing triangles. Their right angles
are not prescribed. Its relevance to right-triangle enclosure is through
the thin-body limit, not by replacing the unrestricted factor-two conjecture.
Any enclosing triangle with a side in the prescribed direction can have that
side translated inward until it supports `K`, while the other two side lines
remain fixed; its area decreases. Thus considering the two supporting lines
loses no possible optimum.

### Step 1: section widths

Rotate and translate coordinates so the prescribed direction is horizontal
and the supporting lines are `y=0` and `y=H`, with `H>0`. Write the horizontal
sections of `K` as

\[
 K\cap\{y=t\}=[\ell(t),r(t)]\times\{t\},\qquad
 w(t)=r(t)-\ell(t),\qquad 0\le t\le H.
\]

Convexity makes `ℓ` convex and `r` concave, so `w` is nonnegative and concave.
Compactness and convexity make these section functions continuous, including
at the two endpoints. For example, every endpoint of the bottom section is
approached by segments joining it to an interior point; compactness excludes
additional limiting section points. Also

\[
 A(K)=\int_0^H w(t)\,dt.
\]

Put

\[
 M_- =\max_{0\le t\le H}t\,w(t),\qquad
 M_+ =\max_{0\le t\le H}(H-t)\,w(t).
\]

### Step 2: the exact one-sided formula

We claim

\[
 T_-=2M_-,\qquad T_+=2M_+.
\tag{1}
\]

First take any enclosing triangle with its base on `y=0`, base length `B`,
and altitude `h`. Its section width at height `t` is `B(1−t/h)`. Therefore

\[
 t\,w(t)\le B t(1-t/h)\le Bh/4=A(T)/2,
\]

which proves `T₋≥2M₋`.

For the reverse inequality, choose `a` maximizing `t w(t)`. Its value is
positive, so `a>0` and `w(a)>0`. We select a supporting line below `ℓ` at `a`
with slope `α`, and a supporting line above `r` there with slope `β`, such that

\[
 \beta-\alpha=-w(a)/a.
\tag{2}
\]

Here is the nonsmooth justification of this selection. If `0<a<H`, the
allowable slopes are

\[
 \alpha\in[\ell'_-(a),\ell'_+(a)],\qquad
 \beta\in[r'_+(a),r'_-(a)].
\]

Consequently their differences fill exactly

\[
 [w'_+(a),w'_-(a)].
\]

The left and right derivative conditions at a maximum of `t w(t)` say

\[
 w(a)+a w'_+(a)\le0\le w(a)+a w'_-(a),
\]

so (2) is an available difference. If `a=H`, the allowable differences form
`(−∞,w′₋(H)]`, and the left derivative condition gives
`−w(H)/H≤w′₋(H)`. This handles a maximum on a nondegenerate upper face as
well. In this endpoint case the derivative condition prevents either of the
relevant one-sided boundary slopes from being infinite in the obstructing
direction, so finite `α,β` can be chosen.

The two selected supporting lines have equations

\[
 x=\ell(a)+\alpha(y-a),\qquad
 x=r(a)+\beta(y-a).
\]

Their horizontal separation is

\[
 w(a)+(\beta-\alpha)(y-a)
   =w(a)(2-y/a).
\]

They meet at height `2a`, and their intersections with `y=0` are separated by
`2w(a)`. Their supporting half-planes contain `K`; together with `y≥0` they
bound a triangle containing `K`. Its area is

\[
 \frac12\,(2w(a))(2a)=2M_-.
\]

This proves the first identity in (1). Reflecting across `y=H/2` proves the
second.

### Step 3: a concave-function inequality

Choose maximizing arguments `a` for `M₋` and `b` for `M₊`. They can be chosen
so that

\[
 a\ge H/2\ge b.
\]

Indeed, for `0<t<H/2`, concavity and `w(H)≥0` imply

\[
 w(H/2)\ge\frac{H}{2(H-t)}w(t),
\]

and hence

\[
 (H/2)w(H/2)\ge
 \frac{H^2}{4(H-t)}w(t)\ge t w(t).
\]

The last inequality is strict when `w(t)>0` and `t≠H/2`. Reflection gives
the statement for `b`.

The broken line through

\[
 (0,0),\quad(b,w(b)),\quad(a,w(a)),\quad(H,0)
\]

lies below the graph of `w`. Integrating it gives

\[
 \begin{aligned}
 A(K)
 &\ge\frac{a w(b)+(H-b)w(a)}2\\
 &\ge\sqrt{a(H-b)w(a)w(b)}
  =\sqrt{M_-M_+}.
 \end{aligned}
\]

Repeated points at `a=b=H/2`, or endpoints at `b=0` or `a=H`, cause no
difficulty: the corresponding segments have zero length and the same area
formula holds. Combining this inequality with (1) proves

\[
 T_-T_+\le4A(K)^2,\qquad
 \min(T_-,T_+)\le2A(K).
\]

### Sharpness for the prescribed-side theorem

For a rectangle whose horizontal sections have constant width `B`, one has
`M₋=M₊=BH=A(K)`. Formula (1) gives `T₋=T₊=2A(K)`. Thus even when the
prescribed direction is a rectangle side, the factor `2` cannot be reduced.

The proof is a direct convex-geometric argument and requires no numerical
search, smoothness assumption, uniqueness of a contact point, or formal
verification claim.


## Quantitative enclosure for thin bodies

Write `τ(K)` for the minimum area of a containing right triangle and
`R(K)=τ(K)/A(K)`. Normalize a diameter of `K` by a similarity to the segment
from `(0,0)` to `(1,0)`. Let `ε` be the vertical thickness of the normalized
body. Every point has `0≤x≤1`, and the body meets both vertical supporting
lines at the diameter endpoints. The estimate proved here is

\[
\boxed{\quad 0<\varepsilon\le\tfrac12
\quad\Longrightarrow\quad
R(K)\le 2(1+4\varepsilon^2).\quad}
\tag{3}
\]

This estimate is useful near a segment. It is not a sharp upper bound for
bodies of moderate thickness.

Apply the linear map `(x,y)↦(x,y/ε)` and denote the image by `L`. Its horizontal
and vertical widths are both one. Apply the prescribed-side construction
with a vertical distinguished side, choosing the better of the left and
right supporting lines. It gives a containing triangle `S` with
`A(S)≤2A(L)`. After a horizontal reflection if necessary, write its vertices
as

\[
U=(0,a),\qquad V=(0,b),\qquad W=(d,c),\qquad a<b.
\]

The construction above supplies the following additional facts:

- the two free-side contacts have horizontal coordinate `d/2`, so they
  are exactly the midpoints of `UW` and `VW`, and belong to `L`;
- the base `UV` contains a point of `L`;
- `d≥1`, since `S` contains the full horizontal width of `L`;
- `B=b−a≤2`, since the two midpoint contacts are vertically separated by
  `B/2`, and the vertical width of `L` is one.

Choose the endpoint of `UV` whose height is closer to `c`, and let `q` be the
signed vertical difference from that endpoint to `W`. Then `|q|≤2`.
Indeed, if `a≤c≤b`, the closer difference is at most `B/2≤1`. If `c>b`, let
`p∈[a,b]` be the height of a base contact. The upper midpoint contact and
this base contact both belong to `L`, so

\[
1\ge (b+c)/2-p \ge (c-b)/2.
\]

This gives `c−b≤2`. The case `c<a` uses the lower midpoint and gives the
same bound.

Now flatten `S` by `(x,y)↦(x,εy)`. Use the edge from the chosen base endpoint
to `W` as a coordinate axis. In an orthonormal coordinate system the three
vertices become

\[
(0,0),\qquad (\delta\ell,H),\qquad(\ell,0),
\qquad H>0,
\]

where

\[
\ell^2=d^2+\varepsilon^2q^2,
\qquad
|\delta|
=\frac{\varepsilon^2 B|q|}{d^2+\varepsilon^2q^2}
\le\frac{2\varepsilon^2|q|}{1+\varepsilon^2|q|^2}
\le\frac{4\varepsilon^2}{1+4\varepsilon^2}<1.
\]

For the last inequality, set `z=|q|≤2` and clear positive denominators;
the difference has the sign of `(2−z)(1−2ε²z)`, which is nonnegative for
`ε≤1/2`.

There is an explicit containing right triangle. If `0≤δ<1`, take vertices
`(0,0)`, `(ℓ,0)`, `(0,H/(1−δ))`; its area is the original triangle's area
divided by `1−δ`. If `δ<0`, take vertices `(δℓ,0)`, `(ℓ,0)`, `(δℓ,H)`;
its area is `(1−δ)` times the original area. Both multipliers are at most
`1/(1−|δ|)`. Consequently

\[
\tau(K)
\le (1+4\varepsilon^2)\varepsilon A(S)
\le 2(1+4\varepsilon^2)\varepsilon A(L)
=2(1+4\varepsilon^2)A(K),
\]

which proves (3). This is a geometric construction, not an assumption that
an affine map preserves right angles.

### Exact exclusion threshold

If the normalized thickness satisfies `ε≤1/18`, (3) gives

\[
R(K)\le2(1+4/18^2)=\frac{164}{81}<\frac{81}{40}=2.025.
\tag{4}
\]

The exact witness already recorded in this PR satisfies
`R(P64)>633277/312500>81/40`. Thus a body competitive with that witness must
have normalized thickness greater than `1/18`.

## The unrestricted supremum is attained

**Theorem.** There exists a planar convex body `K_*` with nonempty interior
such that

\[
R(K_*)=C_*:=\sup_K R(K).
\]

**Proof.** First, `C_*` is finite by an elementary estimate. With a normalized
diameter as above, the convex hulls of that diameter with a highest point and
a lowest point have disjoint interiors and total area `ε/2`. Thus
`A(K)≥ε/2`. The bounding rectangle has area `ε`, and a containing right
triangle of twice the rectangle's area proves `R(K)≤4`.

Choose a maximizing sequence and normalize a diameter of each member to
`[(0,0),(1,0)]`. Discard an initial finite segment so that each ratio exceeds
`633277/312500`. Equation (4) gives thickness greater than `1/18`. All these
bodies lie in the fixed rectangle `[0,1]×[−1,1]`, have diameter one, and contain
the same two endpoints. Blaschke selection gives a Hausdorff-convergent
subsequence. Its limit `K_*` is compact and convex, has diameter one, contains
the same endpoints, and has thickness at least `1/18`. In particular its area
is at least `1/36`, so the limit has nonempty interior.

The ratio is Hausdorff-continuous at every full-dimensional convex body, by
the homothetic sandwich proved in `smooth-counterexamples.md`. Therefore the
ratios converge to `R(K_*)`, which equals `C_*`. This proves attainment. ∎

The result excludes degeneration as the explanation for the sharp constant.
It does not identify the extremizer, prove reflection symmetry, or establish
that the rounded-roof construction is extremal.

## A completely finite approximation of the global constant

The preceding quantitative estimate also gives a finite, if very expensive,
route to certified upper and lower bounds for `C_*`.

For a positive integer `N`, let `G_N` be the maximum of `R(P)` over all
nondegenerate convex hulls of subsets of the rational grid

\[
\left(\tfrac1N\mathbb Z\right)^2
\cap([-1,2]\times[-2,2]).
\]

There are finitely many such polygons. For each one, the rational and quartic
candidate reduction in `geometry-reduction.md` determines `R(P)` by exact
real-algebraic comparisons. In particular `G_N` is an effectively specified
real algebraic number. The following error bound is uniform over all convex
bodies:

\[
\boxed{\quad
G_N\le C_*\le (1+162/N)^2G_N.
\quad}
\tag{5}
\]

To prove it, use a normalized global extremizer. Its thickness is greater
than `1/18`. At least one of its extreme heights has absolute value at least
half this thickness. The triangle formed by that point and the diameter
endpoints has area at least `1/72` and perimeter at most three. Its inradius,
which is twice its area divided by its perimeter, is at least `1/108`.
Consequently `K_*` contains a disk of radius `1/108`, centered at some `o`.

Take the convex hull `P` of the grid vertices of every grid square meeting
`K_*`. It is a polygon from the finite family above, and

\[
K_*\subset P\subset K_*+\tfrac{\sqrt2}{N}B
\subset o+(1+162/N)(K_*-o).
\]

For the last inclusion, use the inscribed disk and `108√2<162`. Monotonicity
of `τ` and the area bound from the last inclusion give

\[
R(K_*)\le(1+162/N)^2R(P)\le(1+162/N)^2G_N.
\]

The lower bound in (5) holds because every grid polygon is a convex body.
As `N→∞`, this gives the exact convergent characterization `C_*=lim G_N`.
For `N≥162`, the elementary bound `G_N≤4` gives the explicit additive error

\[
0\le C_*-G_N\le\frac{1944}{N}.
\]

No grid enumeration has been performed here. The family has exponentially
many subsets of a grid with quadratically many points. This is a proved
finite-accuracy reduction, not a claimed numerical evaluation of `C_*` or
an efficient algorithm. It permits arbitrarily many sides as the required
accuracy increases; it asserts no exact vertex-count cutoff.

## Verification boundary

All geometric arguments above are written hand proofs. The companion Lean
source, if present, supplies selected algebraic inequalities only. The
Hausdorff compactness theorem, section-function construction, and full
body-level statements have not been compiled or kernel checked in this
research task.
