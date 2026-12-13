# A universal upper bound from two concave caps

## The theorem and its scope

**Theorem.** Every compact convex planar body `K` with nonempty interior is
contained in a right triangle of area at most

\[
\boxed{\frac{12}{5}A(K)=2.4\,A(K).}
\tag{1}
\]

This is an unrestricted upper bound. It uses neither reflection symmetry,
constant width, a polygonal boundary, nor a bound on the number of contacts.
It does **not** identify the sharp unrestricted constant. The numerical
roof-family candidate near `2.02648739024` remains a lower-bound construction,
not an identified global extremizer.

The proof has two parts. A diameter supplies a full-width chord. The upper
and lower portions of the body are concave caps over that chord. Three
points in each cap give a useful area inequality, and explicit scalar
estimates combine the two inequalities. All constants and signs below have
hand proofs here and in the accompanying
[two-cap inequality audit](cap-inequality-audit.md). Exact rational arithmetic
was used to check the printed fractions, not as a premise of the geometric
theorem.

## 1. A diameter and four corner products

Choose a diameter of `K`, rotate it to be horizontal, and translate one
endpoint to the origin. Write the endpoints as `(0,0)` and `(D,0)`.
Every point of `K` has `0≤x≤D`: a point with `x<0` would be more than `D`
from `(D,0)`, and a point with `x>D` would be more than `D` from `(0,0)`.
Moreover, the intersections with `x=0` and `x=D` consist of the two diameter
endpoints. Any nonzero vertical displacement on either line would again
give a distance greater than `D` from the other endpoint.

Let `y₋` and `y₊` be the extreme heights, and put `w=y₊−y₋>0`. Apply

\[
(x,y)\longmapsto\left(\frac{x}{D},\frac{y-y_-}{w}\right).
\]

The image `L` lies in `[0,1]²`, meets all four sides of that square, and
contains the horizontal segment from `(0,c)` to `(1,c)`, where
`c=−y₋/w∈[0,1]`. Its vertical sections at `x=0,1` are singletons.
Write `A=A(L)`.

This diagonal map is used only for right triangles whose legs are parallel
to the coordinate axes. It and its inverse preserve those right angles and
multiply the body's and triangle's areas by the same factor. No invariance
of the unrestricted problem under arbitrary affine maps is asserted.

Define

\[
\begin{aligned}
M_{00}&=\max_{(x,y)\in L}xy,&
M_{10}&=\max_{(x,y)\in L}(1-x)y,\\
M_{01}&=\max_{(x,y)\in L}x(1-y),&
M_{11}&=\max_{(x,y)\in L}(1-x)(1-y),
\end{aligned}
\qquad
m=\min(M_{00},M_{10},M_{01},M_{11}).
\tag{2}
\]

Thus `0<m≤1`. There is an axis-parallel-leg right triangle containing `L`
with area `2m`. Here is the short construction for `M₀₀`. Choose
`(α,β)∈L` maximizing `xy`; its product is positive. For every `(x,y)∈L`,
the derivative at zero of the product on the segment from `(α,β)` to
`(x,y)` is nonpositive. Consequently

\[
\beta x+\alpha y\le2\alpha\beta.
\]

The triangle `x≥0`, `y≥0`, `x/α+y/β≤2` contains `L` and has area
`2αβ=2M₀₀`. Reflecting coordinates supplies the other three triangles.
This is the fixed-frame point-product construction recorded in
[the geometry reduction](geometry-reduction.md).

It is therefore enough to prove

\[
A\ge\frac56m.
\tag{3}
\]

The area estimate will only be needed when `m≥3/5`; smaller `m` is handled
by the elementary bound `A≥1/2` proved next.

## 2. The two caps

Let `f(x)` and `g(x)` be the top and bottom heights of `L` above `x`.
Convexity makes `f` concave and `g` convex, and compactness makes both
continuous on `[0,1]`, including its endpoints. They satisfy

\[
f(0)=f(1)=g(0)=g(1)=c,\qquad
\max f=1,\qquad \min g=0.
\]

Define the cap areas

\[
I_+=\int_0^1(f(x)-c)\,dx,\qquad
I_-=\int_0^1(c-g(x))\,dx.
\tag{4}
\]

Then `A=I₊+I₋`. The lower cap, reflected vertically, has concave top graph
`1−g`, baseline height `1−c`, and maximum height one. Each of the two
products `xf(x)` and `(1−x)f(x)` has maximum at least `m`. The same is true
for `x(1−g(x))` and `(1−x)(1−g(x))`.

A concave cap with zero endpoint heights and maximum `H` contains the
triangle joining a peak to the two endpoints, of area `H/2`. Applying this
to the two caps gives

\[
I_+\ge\frac{1-c}{2},\qquad
I_-\ge\frac c2,\qquad
A\ge\frac12.
\tag{5}
\]

All remaining work concerns the following one-dimensional cap problem.

## 3. The three-point cap inequality

Let `f:[0,1]→[c,1]` be concave, with `f(0)=f(1)=c` and `max f=1`.
Put

\[
H=1-c,\qquad I=\int_0^1(f(x)-c)\,dx.
\]

Assume

\[
\frac12<m\le1,\qquad c<m,\qquad
\max_x x f(x)\ge m,\qquad
\max_x(1-x)f(x)\ge m.
\tag{6}
\]

Choose witnesses for the two product inequalities. Their coordinates can
be written as `1−s` and `t`, where `s,t∈[m,1]`, because `f≤1`. Lower the
witness heights, if needed, to `m/s` and `m/t`. These lowered points still
lie between the baseline and the graph since `c<m`. By a horizontal
reflection we may assume `s≤t`. After subtracting the baseline, write

\[
a=1-s,\quad b=t,\quad
u=\frac ms-c,\quad v=\frac mt-c.
\tag{7}
\]

Then

\[
0\le a<b\le1,\qquad 0<v\le u\le H.
\]

Define

\[
p_0=\frac{aH}{u},\qquad
k=k(c,m,s)=1-p_0
=\frac{m-s+(1-c)s^2}{m-cs}.
\tag{8}
\]

The denominator is positive. Also `a≤p₀≤1`. The first inequality follows
from `u≤H`. For the second, observe that

\[
\begin{aligned}
m-s+(1-c)s^2
&=(1-s)\bigl(m-(1-m)s\bigr)+(m-c)s^2\\
&\ge0,
\end{aligned}
\tag{9}
\]

because `m>1/2`, `s≤1`, and `c<m`.

**Cap lemma.** With these choices,

\[
\boxed{\quad
2I\ge\max\left\{H,\;Ht+k\left(\frac mt-c\right)\right\}.
\quad}
\tag{10}
\]

**Proof.** The bound `2I≥H` was already established. Set

\[
F=Hb+v(1-p_0).
\]

If `p₀≥b`, then `F≤Hb+H(1−p₀)≤H`, so there is nothing more to prove.
Suppose `p₀<b`, and let `p` be any point where `f(p)−c=H`.

Every segment joining two points on or below a concave graph lies below
that graph. Thus the piecewise linear functions used in the following
three cases all have integral at most `I`.

- If `p≤p₀`, use the baseline endpoints, the peak `(p,H)`, and the right
  witness `(b,v)`. Their doubled integral is

  \[
  Hb+v(1-p)\ge Hb+v(1-p_0)=F.
  \]

- If `p₀≤p≤b`, use the baseline endpoints and, in order, `(a,u)`, `(p,H)`,
  `(b,v)`. Their doubled integral is

  \[
  (b-a)H+v+p(u-v).
  \]

  It is nondecreasing in `p`, since `u≥v`. At `p=p₀`, the identity
  `p₀u=aH` makes it exactly `F`.

- If `p≥b`, omit the right witness and use the baseline endpoints,
  `(a,u)`, and `(p,H)`. Their doubled integral is

  \[
  up+H(1-a)\ge ub+H(1-a).
  \]

  The final expression exceeds
  `(b−a)H+v+b(u−v)`, the preceding case's value at `p=b`, by
  `(1−b)(H−v)≥0`. That preceding value is at least `F`.

These cases exhaust every possible peak position and prove (10). Repeated
abscissae simply give zero-length integration intervals; no uniqueness of
the peak or product witnesses is required. ∎

The reduction uses an inscribed piecewise linear function to bound the
area of an arbitrary cap. It does not assume that the original cap has
finitely many vertices or that its actual contact set has a prescribed
size.

## 4. A cap estimate valid at every baseline height

For all `0≤c≤1` and `1/2<m≤1` satisfying the two product conditions, one has

\[
\boxed{\quad
I\ge\max\left\{\frac{1-c}{2},\;
m-\frac{c(1+m)}2\right\}.
\quad}
\tag{11}
\]

To prove it, put `L₀=2m−c(1+m)`. If `c≥m`, then

\[
H-L_0=1-2m+cm\ge(1-m)^2\ge0,
\]

so the elementary triangle bound suffices. The same is true whenever
`L₀≤H`. We may therefore assume `c<m` and `L₀>H`. The latter inequality is
equivalent to `m(2−c)>1`. In particular, with `r=(1−m)/H`, we have `r<m`.

An exact factorization gives

\[
k-m=\frac{H(s-m)(s-r)}{m-cs}\ge0.
\tag{12}
\]

The cap lemma and `m/t−c>0` now give

\[
2I\ge Ht+\frac{m^2}{t}-cm\ge2m-c-cm=L_0.
\]

The last inequality follows on multiplying by `t>0` from

\[
Ht^2-(2m-c)t+m^2
=(m-t)^2+ct(1-t)\ge0.
\tag{13}
\]

This proves (11), including `c=1`, where the cap has zero height.

## 5. The two-cap inequality

For `m≥3/5`, the two cap constraints imply

\[
\boxed{\quad I_++I_-\ge\frac56m.\quad}
\tag{14}
\]

The complete elementary proof is given in
[the two-cap inequality audit](cap-inequality-audit.md). Its only geometric
input is (10), already proved above. To make the dependence explicit, its
scalar steps are as follows.

First, a lower bound `k≥κ`, with `0<κ≤m`, gives

\[
\begin{aligned}
2I
&\ge (1-c)t+\kappa(m/t-c)\\
&\ge2\sqrt{(1-c)m\kappa}-c\kappa\\
&\ge\kappa\bigl(2\sqrt{1-c}-c\bigr).
\end{aligned}
\tag{15}
\]

The following three uniform bounds for `k` suffice:

| Range of `m` | Range of `c` | Lower bound for every `s∈[m,1]` |
|---|---|---|
| `m≥3/5` | `c≤1/2` | `k≥m−1/48` |
| `m≥5/8` | `c≤1/2` | `k≥m−1/128` |
| `m≥16/25` | `c≤3/5` | `k≥m−1/25` |

Each bound is proved by clearing the positive denominator in (8),
completing a square in `s`, and checking two rational endpoint values of a
concave quadratic in `m`. The audit displays the general quadratic
calculation and every endpoint; these are symbolic inequalities over the
entire stated intervals, not sampled checks.

Reflect vertically so `0≤c≤1/2`. The proof of (14) then divides into four
regions:

| Region | Cap estimates used |
|---|---|
| `3/5≤m≤5/8` | First `k` bound for the taller cap; triangle bound for the other cap. |
| `5/8≤m≤16/25` | Second `k` bound for the taller cap; triangle bound for the other cap. |
| `m≥16/25`, `2/5≤c≤1/2` | Third `k` bound for both caps; `√c+√(1−c)>7/5`. |
| `m≥16/25`, `0≤c≤2/5` | Exact `k≥m` from (12) for the taller cap; (11) for the other cap. |

In the first two regions, (15) and
`√(1−c)≥1−3c/5` produce an affine function of `c`, minimized at `c=1/2`.
The final comparison with `5m/6` has respective positive endpoint margins
`1/960` and `221/192000`. In the third region the margin is at least
`1/150`.

In the fourth region, use the same rational square-root estimate and
bound the maximum of the two lower-cap expressions by their convex
combination with weights `1−c,c`. The combination is exactly
`mc(1+c)/2`. Thus the total cap area is at least

\[
 m\left(1-\frac{3c}{5}+\frac{c^2}{2}\right)
 \ge\frac{21m}{25}>\frac{5m}{6},
\]

because

\[
 1-\frac{3c}{5}+\frac{c^2}{2}-\frac{21}{25}
 =\left(\frac25-c\right)\left(\frac25-\frac c2\right)\ge0.
\]

Thus every cap configuration is covered. This establishes (14), with no
restriction on the number or locations of the original body's boundary
points.

## 6. Conclusion of the geometric proof

If `m≤3/5`, (5) gives

\[
\frac{2m}{A}\le4m\le\frac{12}{5}.
\]

If `m≥3/5`, (14) gives `A≥5m/6`, hence again

\[
\frac{2m}{A}\le\frac{12}{5}.
\]

The construction in Section 1 supplies a containing axis-parallel-leg
right triangle of area `2m`. Applying the inverse diagonal map preserves
that right angle and the area ratio, giving a containing right triangle
for the original body `K` of area at most `(12/5)A(K)`. This proves (1). ∎

## 7. Endpoint cases and verification boundary

The proof includes a diameter lying on the boundary of the body (`c=0` or
`c=1`), repeated witness abscissae, flat boundary segments, and nonunique
product maxima or peaks. A zero-height cap is handled by (11), without
division by its height. Every division in the nontrivial cap argument has
positive denominator: `m>1/2`, `c<m`, `s,t≥m`, and `m−cs≥m−c>0`.

No finite contact classification, numerical minimization, or interval mesh
enters the proof. The result improves the previously recorded unrestricted
upper bound, but it is not asserted to be the best bound in the literature
or the sharp constant. The argument leaves a substantial gap above the
proved continuum lower construction.

This note is a written geometric proof. Any companion Lean source supplies
only the specifically identified scalar inequalities unless its statement
explicitly constructs the body and enclosing triangle. No Lean/Lake
execution, compilation, kernel replay, comparator, or CI was performed.
