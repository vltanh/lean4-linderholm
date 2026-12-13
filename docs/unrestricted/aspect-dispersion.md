# A necessary aspect condition for strictly convex unrestricted maximizers

## Statement

Let `m(K)` be the least area of a containing right triangle, let `A(K)`
be area, and write `R(K)=m(K)/A(K)`. A triangle's aspect means the ratio
of its longer leg to its shorter leg, so the aspect is at least one.

**Theorem.** Suppose `K` is a strictly convex local maximizer of `R`
among all planar convex bodies in the Hausdorff topology. If every
minimum-area containing right triangle has aspect at most `r≥1`, then

\[
\boxed{\qquad
R(K)\le\frac{p(r)^2}{\pi},\qquad
p(s)=\frac{1+s+\sqrt{1+s^2}}{\sqrt{2s}}.
\qquad}
\tag{1}
\]

In particular, if all its minimum triangles have aspect at most `33/20`,
then

\[
R(K)\le\frac{2149+53\sqrt{1489}}{660\pi}
<\frac{10487}{5181}<\frac{81}{40}=2.025.
\tag{2}
\]

Consequently, every strictly convex global maximizer has a minimum
containing right triangle whose aspect exceeds `33/20`. The already
proved lower construction has ratio greater than `2.02648738`, hence
greater than `81/40`.

This is an unrestricted necessary condition, with no cage or symmetry
hypothesis. It does not prove that an extremizer has a flat face. It gives
the precise alternative: an unrestricted global maximizer either has a
nontrivial boundary segment or has an active triangle with aspect greater
than `33/20`.

## 1. Normalize the triangle measures

For perpendicular unit vectors `u,v`, with `v=Ju`, and a number `s>0`,
put

\[
w=\frac{u+sv}{\sqrt{1+s^2}},\qquad
\mu_{u,s}=\frac{\delta_{-u}+s\delta_{-v}
+\sqrt{1+s^2}\,\delta_w}{\sqrt{2s}}.
\tag{3}
\]

This measure is exactly the surface-area measure of the right triangle

\[
D_{u,s}=\operatorname{conv}\left\{
0,\ \sqrt{\frac{s}{2}}\,u,\ \frac1{\sqrt{2s}}\,v\right\}.
\]

Indeed, the side with outward normal `−u` has length `1/sqrt(2s)`,
the side with outward normal `−v` has length `s/sqrt(2s)`, and the
hypotenuse has length `sqrt(1+s²)/sqrt(2s)`. Its area is `1/4`, and
its perimeter is

\[
\mu_{u,s}(\mathbb S^1)=p(s).
\tag{4}
\]

Its unordered leg aspect is `max(s,1/s)`.

The support-linear formula for minimum enclosure is

\[
\sqrt{m(K)}=
\min_{u,s}\frac{h_K(-u)+s h_K(-v)+h_K(u+sv)}{\sqrt{2s}}.
\tag{5}
\]

The numerator defines the tightened containing triangle in coordinates
whose two leg support lines are coordinate axes. Its intercepts have
ratio `s`, so its unordered leg aspect is again `max(s,1/s)`. Thus the
same parameter measures the aspect of the actual active enclosing
triangle and of the normalized triangle in (3).

## 2. Curvature balance controls perimeter

Let `𝓜(K)` be the compact set of parameters attaining (5), and let
`ρ_K` be the surface-area measure of `K`. The strict-convexity conclusion
of the [curvature-obstacle theorem](extremal-stationarity.md#strict-convexity-removes-the-obstacle)
provides a probability measure `λ` on `𝓜(K)` such that

\[
\rho_K=
\frac{2A(K)}{\sqrt{m(K)}}
\int_{\mathcal M(K)}\mu_{u,s}\,d\lambda(u,s).
\tag{6}
\]

This theorem applies to strictly convex local maximizers even when their
boundaries are nonsmooth or their curvature measures are singular. No
positive-curvature or differentiability assumption is added here.

The total mass of the surface-area measure is the perimeter `P(K)`.
Taking total masses in (6), and using (4), gives

\[
P(K)=\frac{2A(K)}{\sqrt{m(K)}}
\int p(s)\,d\lambda(u,s).
\tag{7}
\]

The ordinary planar isoperimetric inequality says `P(K)²≥4πA(K)`.
Substituting (7) and dividing positive quantities yields the stronger
average form of (1):

\[
\boxed{\qquad
R(K)\le\frac1\pi
\left(\int p(s)\,d\lambda(u,s)\right)^2.
\qquad}
\tag{8}
\]

Notice the direction of the inequality. Isoperimetry is a lower bound
on perimeter at fixed area; equation (7) converts it into an upper bound
on the ratio in terms of the active-triangle average.

## 3. Monotonicity in the unordered aspect

Set `a=s+1/s`. Expanding the square gives

\[
p(s)^2=a+1+\sqrt{a(a+2)}.
\tag{9}
\]

This expression is invariant under `s↦1/s` and increases with `a≥2`.
For `1≤s≤r`,

\[
r+\frac1r-s-\frac1s
=(r-s)\left(1-\frac1{rs}\right)\ge0.
\]

Consequently, if `1/r≤s≤r`, then `p(s)≤p(r)`. If every active triangle
has unordered aspect at most `r`, the probability average in (8) is at
most `p(r)`. This proves (1).

The argument also shows that if `R(K)>p(r)²/π`, then **every** probability
measure realizing the balance (6) assigns positive mass to active
triangles with unordered aspect greater than `r`. Otherwise its average
would be bounded by `p(r)`, contradicting (8).

## 4. Exact comparison at 33/20

At `r=33/20`, direct simplification gives

\[
p(r)^2=\frac{(53+\sqrt{1489})^2}{1320}
=\frac{2149+53\sqrt{1489}}{660}.
\]

Use the elementary rational bounds

\[
\sqrt{1489}<\frac{193}{5},\qquad \pi>\frac{157}{50}.
\]

The first follows by squaring, since `193²/25=1489.96>1489`.
Then

\[
\frac{2149+53\sqrt{1489}}{660\pi}
<\frac{2149+53(193/5)}{660(157/50)}
=\frac{10487}{5181}
<\frac{81}{40},
\]

where the final difference has positive numerator

\[
81\cdot5181-40\cdot10487=181>0.
\]

The earlier [continuum construction](continuum-sharp-candidate.md) proves
`C_*>2.02648738>81/40`, and the
[attainment theorem](prescribed-side-and-flat-limit.md#the-unrestricted-supremum-is-attained)
provides a global maximizer. If that maximizer is strictly convex, it is
also a local maximizer and therefore satisfies (6). Equations (1)–(2)
exclude the possibility that all its active aspects are at most `33/20`.
This proves the stated global alternative.

No claim that arbitrary Minkowski sums of right triangles satisfy
`R≤2` is made. The argument uses the special curvature balance of an
unrestricted local maximizer. No Lean source, compilation, build, or
computer certificate is involved.
