# A pen-and-paper bound of 9/4, sharp for a diameter frame

## The theorem and its limitation

**Theorem.** Every compact convex planar body `K` with nonempty interior
is contained in a right triangle `T` satisfying

\[
\boxed{A(T)<\frac94 A(K).}
\tag{1}
\]

If the triangle's legs are required to be parallel and perpendicular to
any chosen diameter of `K`, the non-strict bound `A(T)≤(9/4)A(K)` holds.
With that additional requirement, `9/4` is the best possible constant.
The unrestricted strict improvement follows by classifying every equality
case and giving it a better triangle in another orientation.

The proof below is elementary: its inequalities follow from polygon
areas, factorizations, and nonnegative squares. It uses no numerical
optimization, angle sampling, finite contact assumption, or symmetry of
the body.

The corner-product construction in Section 1 is the previously credited
method from Seamons's counterexample paper; see the
[source audit](literature-audit.md). It is reproduced here so the upper-bound
argument is self-contained. No exhaustive literature-priority claim is made.

**This does not determine the sharp unrestricted constant.** The example
showing that `9/4` is sharp for the diameter frame has a smaller enclosing
right triangle in another orientation. The unrestricted supremum is
[attained by a nondegenerate body](prescribed-side-and-flat-limit.md#the-unrestricted-supremum-is-attained).
Together with the previously proved continuum construction, this gives

\[
2.02648738<C_*<\frac94=2.25.
\]

Attainment is needed for the last strict inequality: a pointwise strict
bound alone would not imply a strict bound on the supremum. No explicit
numerical gap below `9/4` is claimed here.

## 1. A diameter, a square, and four actual triangles

Choose a diameter with endpoints `(0,0)` and `(D,0)`. Every point of `K`
has horizontal coordinate between `0` and `D`; otherwise its distance
from one endpoint would exceed `D`. The intersections with the two
vertical endpoint lines consist of those endpoints alone, for the same
reason.

Scale the horizontal and vertical coordinates of the bounding rectangle
separately to obtain a convex body `L` in the unit square, meeting all
four sides and containing a full horizontal chord

\[
[(0,c),(1,c)],\qquad 0\le c\le1.
\]

The two endpoint sections are singletons. The diagonal normalization and
its inverse preserve the right angles of triangles whose legs are
parallel to these two axes, and multiply both areas by the same factor.

Put

\[
M=\min\left\{
\max_L xy,\ \max_L(1-x)y,\
\max_Lx(1-y),\ \max_L(1-x)(1-y)
\right\}.
\tag{2}
\]

Here `0<M≤1`. There is a containing right triangle with axis-parallel
legs and area `2M`. For example, if `(a,b)` maximizes `xy` on `L`, then
the derivative at zero of the product along every segment from `(a,b)`
to `(x,y)∈L` is nonpositive. Hence

\[
bx+ay\le2ab.
\]

The triangle `x≥0`, `y≥0`, `x/a+y/b≤2` therefore contains `L` and
has area `2ab`. Reflecting either coordinate gives the other three
triangles in (2).

It remains to prove `A(L)≥8M/9`.

## 2. The cap lemma

Let `f:[0,1]→[c,1]` be a continuous concave function with
`f(0)=f(1)=c` and `max f=1`. Write

\[
H=1-c,\qquad I=\int_0^1(f(x)-c)\,dx.
\]

Assume that both `max xf(x)` and `max (1−x)f(x)` are at least `m`,
where `0≤m≤1`. The triangle joining a peak to the two baseline endpoints
always gives

\[
I\ge H/2.
\tag{3}
\]

When `m>1/2` and `c<m`, choose product witnesses at abscissae `1−s`
and `t`. Since `f≤1`, we have `m≤s,t≤1`. Lower their heights, if
needed, to `m/s` and `m/t`. These lowered points remain in the cap.
A horizontal reflection permits us to assume `s≤t`. Define

\[
a=1-s,\quad b=t,\quad u=m/s-c,\quad v=m/t-c,
\quad p_0=\frac{aH}{u},
\]

\[
k=1-p_0=\frac{m-s+Hs^2}{m-cs}.
\tag{4}
\]

Then `a<b`, `0<v≤u≤H`, and `a≤p₀≤1`. For the last inequality,
the denominator in (4) is positive and its numerator is nonnegative:

\[
m-s+Hs^2
=(1-s)\bigl(m-(1-m)s\bigr)+(m-c)s^2\ge0.
\]

**Three-point cap bound.**

\[
\boxed{2I\ge\max\{H,\ Ht+k(m/t-c)\}.}
\tag{5}
\]

Here is a complete proof. Put `F=Hb+v(1−p₀)`. If `p₀≥b`, then
`F≤Hb+H(1−p₀)≤H`, so (3) suffices. Otherwise take any peak at
abscissa `p`. The piecewise linear chains below lie under the concave
cap, and their doubled areas give:

- If `p≤p₀`, the endpoints, peak, and right witness give
  `2I≥Hb+v(1−p)≥F`.
- If `p₀≤p≤b`, the endpoints and the ordered points
  `(a,u),(p,H),(b,v)` give
  `2I≥(b−a)H+v+p(u−v)`. This is nondecreasing in `p` and equals
  `F` at `p=p₀`, since `p₀u=aH`.
- If `p≥b`, omit the right witness. The endpoints, left witness, and
  peak give `2I≥up+H(1−a)≥ub+H(1−a)`. Its excess over the preceding
  expression at `p=b` is `(1−b)(H−v)≥0`.

This proves (5) in every case. Coincident abscissae contribute zero-length
intervals and cause no difficulty.

## 3. A single cap inequality

Define

\[
\Phi(c)=\frac{4(1-c)^2}{(2-c)^2}.
\]

**Lemma.** Every cap satisfying the hypotheses of Section 2 obeys

\[
\boxed{I\ge m\Phi(c).}
\tag{6}
\]

If `c=1`, both sides are zero. Otherwise `H>0`; put

\[
\alpha=\frac{4H}{(1+H)^2},\qquad
g=\frac{(1+H)^2}{8H}.
\tag{7}
\]

Thus `0<α≤1`, `Φ(c)=Hα`, and `gΦ(c)=H/2`. If `m≤g`, (3)
already proves (6). We may assume `m>g`. Notice that

\[
g-\frac12=\frac{c^2}{8H}\ge0,
\qquad
g-c=\frac{(3H-1)^2}{8H}\ge0.
\tag{8}
\]

Consequently `m>1/2` and `m>c`, so the cap bound (5) applies.

### The coefficient estimate

For every `m≤s≤1` occurring in (4), we claim

\[
k\ge\alpha m.
\tag{9}
\]

If `m(1+H)≥1`, the exact factorization

\[
(m-cs)(k-m)=(s-m)(Hs+m-1)
\]

proves `k≥m≥αm`, since `Hs+m−1≥Hm+m−1≥0`.

It remains to consider `m(1+H)<1`. With `c,H,α,s` fixed, write

\[
P(z)=z-s+Hs^2-\alpha z(z-cs).
\]

At the value `g` from (7), the polynomial is a square:

\[
P(g)=H\left(s-\frac{1+H}{4H}\right)^2\ge0.
\tag{10}
\]

Moreover,

\[
P(m)-P(g)=(m-g)\bigl[1-\alpha(m+g-cs)\bigr].
\tag{11}
\]

Because `g<m≤s`, `c≥0`, and `m(1+H)<1`,

\[
m+g-cs\le m+m-cm=m(1+H)<1.
\]

The bracket in (11) is therefore at least `1−α≥0`. Hence `P(m)≥0`.
Dividing by the positive denominator `m−cs` proves (9).

### The area estimate is another square

Since `m/t−c>0`, (5) and (9) imply

\[
2I\ge Ht+\alpha m(m/t-c).
\]

The difference from the desired `2mΦ(c)` is exactly

\[
Ht+\alpha m(m/t-c)-2m\Phi(c)
=\frac Ht\left(t-\frac{2m}{1+H}\right)^2\ge0.
\tag{12}
\]

This proves the single cap inequality (6). The proof remains valid when
`g>1`: in that event every possible `m≤1` was already covered by the
baseline case `m≤g`.

## 4. Joining the two caps

For the normalized body `L`, let `f` and `q` be its upper and lower
boundary functions. The upper cap is `f−c`; after vertical reflection,
the lower cap has top graph `1−q`, baseline `1−c`, and maximum one.
Each cap's two product maxima are at least `M` from (2). Their areas sum
to `A(L)`, so (6) gives

\[
A(L)\ge M\bigl(\Phi(c)+\Phi(1-c)\bigr).
\]

The final comparison is the identity

\[
\boxed{
\Phi(c)+\Phi(1-c)-\frac89
=\frac{4(2c-1)^4}{9(2-c)^2(1+c)^2}\ge0.
}
\tag{13}
\]

Thus `A(L)≥8M/9`. The actual containing triangle from Section 1 has
area `2M`, and therefore

\[
\frac{A(T)}{A(L)}=\frac{2M}{A(L)}\le\frac94.
\]

Applying the inverse diagonal normalization proves the non-strict bound
in any chosen diameter frame. The next section makes the unrestricted
inequality strict.

## 5. Equality and the strict unrestricted bound

Suppose that the diameter-frame estimate is an equality:
`2M/A(L)=9/4`. Since `M>0`, equality in (13) forces `c=1/2`.
Both caps must also attain equality in (6). At this baseline height,

\[
H=\frac12,\qquad \alpha=\frac89,\qquad
g=\frac9{16},\qquad \Phi(c)=\frac49.
\tag{14}
\]

### Equality forces the threshold product

If `M<g`, the baseline estimate is strict:
`I≥1/4>(4/9)M`. If `M>g`, the coefficient bound used in Section 3
is strict. Indeed:

- When `M(1+H)≥1`, we have `k≥M>αM`, since `α=8/9<1`.
- Otherwise (10)--(11) give
  `P(M)≥(M−g)(1−α)>0`, and again `k>αM`.

The factor `M/t−c` in (5) is positive, so this strict coefficient
inequality and the nonnegative square (12) imply `I>MΦ(c)`.
Neither case permits equality. Therefore

\[
M=\frac9{16},\qquad I_+=I_-=\frac14.
\tag{15}
\]

### Equality forces two centered triangular caps

Choose any peak of either cap. The triangle joining that peak to the
baseline endpoints lies below the concave graph and already has area
`1/4`. Since the cap has that same area, continuity forces the cap to
coincide with the triangle: a positive difference at any point would
give a positive difference of integrals.

Let the peak abscissa be `p∈(0,1)`. Reflect horizontally if necessary
so `p≤1/2`. The top function of this triangular cap is

\[
f_p(x)=
\begin{cases}
\dfrac12+\dfrac{x}{2p},&0\le x\le p,\\[4pt]
\dfrac12+\dfrac{1-x}{2(1-p)},&p\le x\le1.
\end{cases}
\]

On the left interval `xf_p(x)≤p≤1/2`. On the right interval the
product is a concave quadratic, whose maximum occurs at `x=1−p/2`
and is at least `1/2`. Thus

\[
\max_x xf_p(x)=\frac{(2-p)^2}{8(1-p)},\qquad
\frac9{16}-\max_x xf_p(x)
=\frac{(1-2p)(1+p)}{16(1-p)}.
\tag{16}
\]

Both product maxima must be at least `M=9/16`, so (16) forces
`p=1/2`. This holds for both caps. Consequently

\[
L=\operatorname{conv}\{(0,1/2),(1/2,0),(1,1/2),(1/2,1)\}.
\tag{17}
\]

The inverse diagonal normalization turns this diamond into a rhombus.
It need not turn it into a square, because the horizontal and vertical
scale factors may differ.

### Every such rhombus has a containing right triangle of area twice its area

Rotate and translate a rhombus, and choose a reflection if needed, to
write it as

\[
P=\operatorname{conv}\{(0,0),(a,0),(a+s,h),(s,h)\},
\qquad a,h>0,\quad0\le s\le a.
\]

The last restriction follows from equal side lengths:
`s²+h²=a²`. The explicit right triangle

\[
T=\operatorname{conv}\{(0,h),(2a,h),(0,-h)\}
\]

contains `P`. Its three inequalities are

\[
x\ge0,\qquad y\le h,\qquad hx-ay\le ah.
\]

All four vertices of `P` satisfy them. For example, at `(a+s,h)`
the final left side is `sh≤ah`. Convexity then gives the containment.
Its area is `2ah=2A(P)`, strictly less than `(9/4)A(P)`.

For any original body `K`, either the diameter-frame triangle already
has ratio less than `9/4`, or the equality classification makes `K` a
rhombus and the preceding construction supplies a better triangle.
This proves the strict unrestricted statement (1).

Finally, the previously proved
[attainment theorem](prescribed-side-and-flat-limit.md#the-unrestricted-supremum-is-attained)
provides a body `K_*` with `R(K_*)=C_*`. Applying (1) to that body
gives `C_*<9/4`. This argument does not specify the size of the gap or
determine the sharp unrestricted value.

## 6. Why the diameter-frame constant is nevertheless sharp

Consider the diamond

\[
D_0=\operatorname{conv}\{(0,1/2),(1/2,0),(1,1/2),(1/2,1)\}.
\]

Its area is `1/2`, and both of its diameter directions are coordinate
directions. Each of its four corner-product maxima is `9/16`: for example,
on the upper-right edge `x+y=3/2`, the maximum of `xy` is attained at
`x=y=3/4`.

Every axis-parallel-leg containing triangle can have its legs tightened to
the corresponding sides of the unit bounding square. If its intercepts
are `a,b`, a contained point `(x,y)` obeys `x/a+y/b≤1`, which gives
`xy≤ab/4` and hence triangle area `ab/2≥2xy`. Applying this to the
corner-product maximizer proves that its area is at least `9/8`.
Section 1 constructs a triangle attaining that value. Thus the best area
ratio in either diameter frame is exactly `(9/8)/(1/2)=9/4`.

The diamond is a square. A containing right triangle with legs parallel to
its sides has area twice the square's area, namely `1`. Therefore the
diameter-frame equality case does **not** make `9/4` sharp for unrestricted
orientations. A sharp unrestricted proof must use additional directions
or a different global comparison.

No Lean source, build, compilation, kernel replay, or CI is involved in this
proof. Its rational identities may be independently checked, but no external
computation is a proof premise.
