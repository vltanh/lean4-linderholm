# An explicit analytic strictly convex counterexample

## Status and attribution

The original factor-two assertion is already false. John W. G. Seamons's
*A Pentagonal Counterexample to the Linderholm Conjecture*, dated 10 November
2026, gives the polygon and exact ratio used below. The primary source is
[Zenodo, DOI 10.5281/zenodo.24095174](https://doi.org/10.5281/zenodo.24095174).
The source has a complete hand-checkable twelve-row rational certificate; its
finite inequalities and its explicit attaining triangle establish the quoted
minimum. The present note does not claim priority for that counterexample.

This note derives a further explicit consequence: the obstruction persists for
a reflection-symmetric convex body with a real-analytic boundary and strictly
positive curvature everywhere. It gives an equation for that body and proves a
ratio strictly greater than 2.02. Thus neither corners, straight boundary
segments, nor a lack of smoothness account for the failure of factor two.

No assertion of priority is made for the general smoothing principle. The
argument is elementary stability under a homothetic sandwich, applied with
fully explicit constants to the published witness.

## 1. A quantitative sandwich principle

For a planar convex body K, let m(K) be the minimum area of a containing right
triangle and let R(K)=m(K)/area(K). This minimum exists. Indeed, a disk of
positive radius contained in K provides a positive lower bound on both leg
lengths of every containing right triangle. An upper area bound then provides
an upper bound on each leg. Every such triangle contains a fixed point of K,
so its right-angle vertex also stays in a bounded set. Compactness of the
parameters and closedness of containment give attainment.

**Proposition 1.** Suppose K and L are convex bodies, o is a point, and t>0.
If

\[
  o+t(K-o)\subseteq L\subseteq K,
\]

then

\[
  R(L)\ge t^2R(K).
\]

**Proof.** A triangle containing L contains the smaller copy of K. Applying
the inverse homothety to that triangle shows that its area is at least
t²m(K). Also area(L)≤area(K). Both areas are positive, hence

\[
\frac{m(L)}{\operatorname{area}(L)}
\ge\frac{t^2m(K)}{\operatorname{area}(L)}
\ge\frac{t^2m(K)}{\operatorname{area}(K)}.
\]

This principle needs no constant-width assumption and no regularity of either
boundary. It also shows that strict counterexamples form a robust family,
provided their perturbations retain a sufficiently large homothetic copy.

## 2. The published pentagon

Let

\[
P=\operatorname{conv}\{(-38,0),(38,0),(41,55),(0,57),(-41,55)\}.
\]

The vertices are in counterclockwise order. Its supporting halfplanes are

\[
\begin{aligned}
-y&\le0,\\
55x-3y&\le2090,\\
2x+41y&\le2337,\\
-2x+41y&\le2337,\\
-55x-3y&\le2090.
\end{aligned}
\]

The intersections of consecutive boundary lines are precisely the five
displayed vertices, and all five inequalities hold at every vertex, so these
halfplanes describe P exactly. The shoelace formula gives area(P)=4427.

Seamons proves

\[
m(P)=\frac{15100554}{1685},\qquad
R(P)=\frac{794766}{392605}>2.
\]

The equality triangle is part of the cited result. For the smoothing argument
only its proved lower bound for every containing right triangle is needed.

## 3. A single explicit equation

Define the entire real-analytic function

\[
\begin{aligned}
F(x,y)={}&e^{-100y}
+e^{100(55x-3y-2090)}\\
&+e^{100(2x+41y-2337)}
+e^{100(-2x+41y-2337)}\\
&+e^{100(-55x-3y-2090)}.
\end{aligned}
\]

Let

\[
\boxed{\quad L=\{(x,y):F(x,y)\le1\}.\quad}
\]

The equation is exact. The large exponential parameters are a convenient
choice for the proof; no numerical evaluation of exponentials is required.

### Outer inclusion

Every summand is positive. If F(x,y)≤1, each summand is at most 1. Monotonicity
of the exponential therefore gives all five inequalities defining P. Hence

\[
L\subseteq P.
\]

In fact every inequality is strict, since the other four summands are
positive. The weaker closed inclusion is all that the area comparison needs.

### Inner inclusion

Put

\[
o=(0,28),\qquad t=\frac{999}{1000}.
\]

Write the five facet deficits as g_i(x)=a_i·x-b_i, so P is given by g_i≤0.
At o their values are

\[
(-28,-2174,-1189,-1189,-2174).
\]

For p∈P, affineness gives

\[
g_i(o+t(p-o))=t g_i(p)+(1-t)g_i(o)
\le-\frac{28}{1000}=-\frac7{250}.
\]

Multiplying by 100 and adding the five exponentials gives

\[
F(o+t(p-o))\le5e^{-14/5}<1.
\]

For completeness, the final strict inequality is purely elementary:
e^(7/5)≥1+7/5=12/5, so

\[
e^{14/5}=\bigl(e^{7/5}\bigr)^2
\ge\frac{144}{25}>5.
\]

Thus

\[
o+\frac{999}{1000}(P-o)\subseteq\{F<1\}\subseteq L\subseteq P.
\tag{1}
\]

In particular L has nonempty interior. Its being a closed subset of the
compact polygon P shows that it is compact.

## 4. Analytic boundary and positive curvature

Let a_0,...,a_4 be the normals

\[
(0,-1),\ (55,-3),\ (2,41),\ (-2,41),\ (-55,-3).
\]

For every point x and nonzero vector v,

\[
v^{\mathsf T}D^2F(x)v
=10000\sum_{i=0}^4e^{100g_i(x)}(a_i\cdot v)^2>0.
\tag{2}
\]

All summands are nonnegative. If v has nonzero vertical coordinate, the term
for a_0 is positive. Otherwise v has nonzero horizontal coordinate and the
term for a_1 is positive. This proves the strict inequality directly.

Consequently F is strictly convex, and L is convex. If two distinct points
of L are joined, strict convexity of F puts every point of the open segment
in {F<1}; continuity makes that set open. Therefore L is a strictly convex
body.

There is no critical point of F on F=1. To see this without any compactness
argument for critical points, a differentiable convex function satisfies

\[
F(o)\ge F(x)+\nabla F(x)\cdot(o-x).
\]

We know F(o)<1 from (1). At a point with F(x)=1, the displayed inequality
precludes ∇F(x)=0. The real-analytic implicit function theorem therefore
makes F=1 a real-analytic regular curve locally at each of its points.

The boundary of L is exactly F=1. The inclusion of the boundary in that level
set follows from continuity. Conversely, if F(x)=1, the nonzero gradient
gives nearby points with F>1, while the segment towards o gives nearby points
with F<1; hence x is a boundary point.

For a unit tangent v to this level curve, its positive curvature with respect
to the inward normal has magnitude

\[
\kappa(x)=\frac{v^{\mathsf T}D^2F(x)v}{|\nabla F(x)|}>0,
\]

by (2). This proves positive curvature everywhere, with no flat arcs or
exceptional points. Finally F(-x,y)=F(x,y), so the body is symmetric about the
vertical axis.

## 5. Certified ratio

Applying Proposition 1 to (1),

\[
R(L)\ge
\left(\frac{999}{1000}\right)^2\frac{794766}{392605}
=\frac{396588631383}{196302500000}
>\frac{101}{50}=2.02.
\]

The final difference is exactly

\[
\frac{396588631383}{196302500000}-\frac{101}{50}
=\frac{57581383}{196302500000}>0.
\]

**Theorem 2.** The explicitly defined body L is compact, convex, and has
nonempty interior. Its boundary is real analytic and has strictly positive
curvature everywhere. It is reflection symmetric. Every right triangle
containing L has area greater than 2.02 times area(L).

The ratio asserted here is a certified lower bound, not an exact optimum for
L. The construction neither improves the best published numerical lower bound
for arbitrary bodies nor identifies the extremal body for the unrestricted
problem. Its contribution is an explicit stronger regularity class for the
known obstruction.

## 6. General form of the construction

Let Q be any full-dimensional polygon, let o be interior, and write

\[
Q=\{x:a_i\cdot x\le b_i,\ 1\le i\le N\}.
\]

Set δ=min_i(b_i-a_i·o)>0 and

\[
F_\lambda(x)=\sum_i e^{\lambda(a_i\cdot x-b_i)},\quad
L_\lambda=\{F_\lambda\le1\}.
\]

Whenever λ(1-t)δ>log N,

\[
o+t(Q-o)\subseteq\{F_\lambda<1\}\subseteq L_\lambda\subseteq Q.
\]

A bounded full-dimensional polygon has normals spanning the plane, so the
same Hessian proof gives a real-analytic positively curved boundary. Hence

\[
R(L_\lambda)\ge t^2R(Q).
\]

For every fixed polygon Q, letting t approach 1 and choosing λ accordingly
preserves its enclosure ratio arbitrarily closely from below. This also
applies to Seamons's stronger 32-vertex witness. An exact coordinate list and
its published lower certificate, rather than a rounded decimal claim, should
be used when recording a numerical bound from that witness.

## 7. Lean coverage

`Linderholm/UnrestrictedGeometrySmoothing.lean` contains uncompiled proof
bodies for:

- the explicit potential and the actual set inclusions in (1);
- vertical reflection symmetry;
- exact exponential and rational comparisons;
- positivity of the explicit Hessian quadratic form;
- the similarity-sandwich transfer for actual `ConvexBody` values and actual
  Lebesgue triangle areas.

It does not yet connect the potential to a second derivative in Lean or
formalize the real-analytic implicit function theorem and curvature formula.
Nor does the module independently prove Seamons's pentagonal lower-bound
certificate. Those are explicit formalization boundaries; no custom axiom or
hidden hypothesis is used to present Theorem 2 as already machine verified.

## 8. Continuity and the global supremum

The same sandwich argument gives a useful global reduction. Translate a
convex body K so that rB⊂K for some r>0, where B is the Euclidean unit disk.
Let L be another convex body with Hausdorff distance δ<r from K, and put
d=δ/r. Their support functions satisfy

\[
|h_L(u)-h_K(u)|\le\delta\qquad(|u|=1).
\]

Since h_K(u)≥r, this implies

\[
(1-d)h_K(u)\le h_L(u)\le(1+d)h_K(u).
\]

The support-halfplane description of a closed convex body then gives

\[
(1-d)K\subseteq L\subseteq(1+d)K.
\]

Monotonicity and homogeneity of both area and minimum triangle area yield

\[
\boxed{\quad
\left(\frac{1-d}{1+d}\right)^2R(K)
\le R(L)\le
\left(\frac{1+d}{1-d}\right)^2R(K).
\quad}
\]

Thus R is continuous on full-dimensional convex bodies in the Hausdorff
metric. The positive inner radius is essential in this estimate; it does
not assert uniform continuity near degenerate segments.

Finally, every convex body is approximated in Hausdorff distance by
full-dimensional polygons: choose a finite δ-net in the body and take its
convex hull, adding a fixed interior triangle if necessary. For each such
polygon, the exponential construction of Section 6 gives analytic,
positively curved convex bodies whose ratios approach the polygon's ratio
from below as t approaches 1. Consequently

\[
\sup_{K\text{ convex body}}R(K)
=\sup_{K\text{ real-analytic, strictly positive curvature}}R(K).
\]

This statement remains valid if the suprema are interpreted in the extended
reals; it does not require an extremizer to exist. It is a density and
continuity consequence, not a determination of either supremum. In
particular, adding arbitrarily strong smoothness assumptions cannot restore
the factor-two assertion.
