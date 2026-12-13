# Global extremality: contact coverage and finite accuracy reduction

## Scope

For a planar convex body K, let m(K) be the minimum area of a containing
right triangle, and let R(K)=m(K)/A(K). Write

\[
C_*:=\sup_K R(K),\qquad
C_N:=\sup\{R(P):P\text{ is a convex polygon with at most }N\text{ vertices}\}
\quad(N\ge3).
\]

This note proves necessary conditions for a true maximizer and a uniform
reduction to polygons at any prescribed accuracy. It does **not** determine
C_*, identify a globally optimal roof, or assert a uniform exact bound on
the number of vertices of an extremizer.

The conclusions are:

1. A local maximizer of R is the convex hull of all contact faces of all its
   minimum enclosing right triangles. If there are only q such triangles,
   the body is a polygon with at most 6q vertices.
2. A smooth positively curved maximizer satisfies an explicit measure
   balance involving its active enclosing triangles.
3. For every integer m at least 7,

   \[
   \boxed{\quad
   C_{2m}\le C_*\le
   \left(1-\frac{4\pi^2}{m^2}\right)^{-2}C_{2m}.
   \quad}
   \tag{1}
   \]

   This is a finite accuracy reduction with a relative error of order
   m^{-2}; it holds for all bodies, including arbitrarily thin ones.
4. Each fixed C_N is a real algebraic number in principle, by real
   quantifier elimination. No such elimination is performed here.

All arguments below are written mathematical proofs. No Lean compilation
or kernel verification is claimed for them.

## 1. A support-linear formulation

Translate K so that its interior contains the origin. Let h be its support
function, extended to arbitrary vectors by positive homogeneity. For
u=(cos theta,sin theta), v=Ju, and s>0, define

\[
L_{\theta,s}(h):=
\frac{h(-u)+s h(-v)+h(u+sv)}{\sqrt{2s}}.
\tag{2}
\]

Tightening the three sides of a containing right triangle gives

\[
\sqrt{m(K)}=\min_{\theta\in\mathbb R/(2\pi\mathbb Z),\ s>0}
L_{\theta,s}(h).
\tag{3}
\]

Indeed, the two legs are the supporting lines with outward normals -u,-v.
In the resulting nonnegative coordinates, the third supporting line is
X+sY=C, where C is the numerator in (2). The triangle has area C^2/(2s).
Conversely, every right triangle can be tightened in this way. This is the
same support reduction used in [geometry-reduction.md](geometry-reduction.md).

If rB is contained in K, then

\[
L_{\theta,s}(h)\ge
\frac{r(1+s+\sqrt{1+s^2})}{\sqrt{2s}}.
\tag{4}
\]

The right side tends to infinity at both ends of (0,infinity).
Consequently the active parameter set

\[
\mathcal M(K):=\{(\theta,s):L_{\theta,s}(h)=\sqrt{m(K)}\}
\]

is nonempty and compact. The same compact restriction on s works for all
bodies sufficiently close to K in the Hausdorff metric. It also follows
directly from (2) that the relevant support functionals converge uniformly
on this compact parameter set when the bodies converge.

Equation (3) has another useful consequence: the square root of m is
concave under Minkowski addition. For positive a,b,

\[
\sqrt{m(aK+bL)}\ge a\sqrt{m(K)}+b\sqrt{m(L)}.
\tag{5}
\]

This follows because an infimum of the linear functionals in (2) is
concave. It does not compare R(K) with the ratio of a symmetrization:
area also changes under that operation, so (5) alone gives no reduction to
centrally symmetric bodies.

## 2. Every extreme point must be used by an active triangle

For a unit vector n, let

\[
F_K(n):=\{x\in K:x\cdot n=h_K(n)\}
\]

be the complete support face. For each active triangle use all three of
its outward normals. Let S be the union of the resulting support faces.

### Contact-hull theorem

If K is a local maximum of R in the Hausdorff topology on convex bodies,
then

\[
\boxed{\qquad K=\operatorname{conv}S.\qquad}
\tag{6}
\]

In particular every extreme point of K belongs to at least one of these
contact faces.

### Proof

The active parameters form a compact set. Their three unit normals
therefore form a compact subset D of the unit circle. The support-face
correspondence is upper semicontinuous: if n_j tends to n and
x_j belongs to F_K(n_j), every limit point of x_j belongs to F_K(n).
Hence S is compact, and its convex hull is compact.

Suppose that (6) fails. A separating support direction w then satisfies

\[
\max_{x\in S}w\cdot x<h_K(w).
\]

Choose c_0 strictly between these numbers. By upper semicontinuity and
compactness, there is an open neighborhood V of D on the unit circle such
that

\[
F_K(n)\subset\{x:w\cdot x<c_0\}\quad(n\in V).
\tag{7}
\]

For c_0<c<h_K(w), shave the cap by setting

\[
K_c=K\cap\{x:w\cdot x\le c\}.
\]

For c sufficiently close to h_K(w), these bodies retain a fixed interior
disk and converge to K in Hausdorff distance. Equation (7) shows that

\[
h_{K_c}(n)=h_K(n)\quad(n\in V).
\tag{8}
\]

Let U be the open set of triangle parameters whose three unit normals
belong to V. It contains every active parameter. On U, (8) leaves the
functional (2) unchanged, not merely unchanged at the active parameters.

Choose a compact parameter domain large enough to contain all parameters
whose functional value can be at most sqrt(m(K))+1 for these nearby
bodies; (4) permits this. On the complement of U in that compact domain,
the old functional has a positive gap above sqrt(m(K)). Uniform
convergence of the support functionals preserves that gap for c close
enough to h_K(w). Outside the compact domain, (4) already gives the
required larger value. Thus every triangle parameter has value at least
sqrt(m(K)) for K_c. The active parameters still give equality, so

\[
m(K_c)=m(K).
\]

The shaved cap has positive area. For example, the convex hull of an
interior disk and a point attaining h_K(w) contains a triangle of positive
area beyond every level c<h_K(w) sufficiently close to that support
value. Therefore A(K_c)<A(K), and R(K_c)>R(K), contradicting local
maximality. This proves (6).

Finally, an extreme point of the convex hull of a compact planar set
belongs to the set itself: otherwise its representation as a convex
combination of at most three set points is nontrivial. This proves the
last assertion. QED.

### Consequences

If there are q distinct minimum enclosing right triangles, each contributes
at most three support segments, each with at most two endpoints. Equation
(6) therefore makes K a polygon with at most 6q vertices. Repeated support
faces can only reduce this count.

If K is strictly convex, every support face is a point and every boundary
point is extreme. Thus every boundary point must touch a minimum enclosing
right triangle. In particular a strictly convex maximizer cannot have only
finitely many minimizing triangles.

This explains why a continuum of active orientations is a plausible feature
of a curved extremal roof. It is a necessary condition, not a proof that
the specific quartic and parabolic roof family exhausts the extremizers.

## 3. A first-variation balance for smooth candidates

Assume in this section that h is C^2 and

\[
\rho(\phi):=h(\phi)+h''(\phi)>0
\quad\text{for all }\phi.
\]

Then rho dphi is the surface-area measure of K. For the parameter
tau=(theta,s), write w=(u+sv)/sqrt(1+s^2), and introduce the atomic measure

\[
\mu_\tau:=
\frac{\delta_{-u}+s\delta_{-v}+\sqrt{1+s^2}\delta_w}{\sqrt{2s}}.
\tag{9}
\]

Thus L_tau(h)=integral h dmu_tau. Every such measure has zero vector first
moment, as required by translation invariance.

### Balance theorem

If K is a local maximizer of R among nearby convex bodies, there is a
probability measure lambda on the compact active set M(K) such that

\[
\boxed{\quad
\rho(\phi)\,d\phi=
\frac{2A(K)}{\sqrt{m(K)}}
\int_{\mathcal M(K)}\mu_\tau\,d\lambda(\tau).
\quad}
\tag{10}
\]

### Proof

For any C^2 function f, h+tf remains a support function with positive
curvature for all sufficiently small positive and negative t. The usual
support-function area formula gives

\[
\left.\frac{d}{dt}A(h+tf)\right|_{t=0}
=\int_0^{2\pi}f(\phi)\rho(\phi)\,d\phi.
\tag{11}
\]

Taking the right derivative of the compact minimum in (3) yields

\[
\left.\frac{d}{dt^+}\sqrt{m(h+tf)}\right|_{t=0}
=\min_{\tau\in\mathcal M(K)}\int f\,d\mu_\tau.
\tag{12}
\]

For completeness, the upper bound follows by testing any active parameter.
For the lower bound choose minimizing parameters for a sequence t tending
to zero; a compact subsequence tends to an active parameter, and linearity
in h gives the desired inequality.

Local maximality of m/A, together with (11)-(12), implies

\[
\min_{\tau\in\mathcal M(K)}\int f\,d\mu_\tau
\le \frac{\sqrt{m(K)}}{2A(K)}\int f\rho\,d\phi
\tag{13}
\]

for every C^2 function f. Density extends this inequality to continuous
functions. Applying it to -f supplies the corresponding upper bound.
The separating-hyperplane characterization of a closed convex hull now
puts the measure

\[
\frac{\sqrt{m(K)}}{2A(K)}\rho\,d\phi
\]

in the closed convex hull of the compact family {mu_tau:tau in M(K)}.
Barycenters of probability measures on this compact family give exactly
that closed convex hull. This proves (10). QED.

Equation (10) is only asserted under the stated positive-curvature
hypothesis. At a polygon or a body with straight flanks, arbitrary signed
support perturbations need not preserve convexity; the same unrestricted
variation argument would be invalid there.

## 4. Uniform polygon approximation without a thinness hypothesis

The following construction is affine only while producing inclusions.
The ratio R is never asserted to be affine invariant.

### 4.1 An elementary bounded affine position

Choose a maximum-area inscribed triangle T. It exists by compactness and
has positive area. Apply an affine map carrying T to an equilateral
triangle with centroid zero and inradius 1. Call the transformed body L
and retain the notation T for its transformed triangle.

If x in L has barycentric coordinates lambda_i with respect to T, replacing
vertex i of T by x changes its unsigned area by the factor |lambda_i|.
Maximality therefore gives |lambda_i|<=1. Since their sum is 1, the numbers
mu_i=(1-lambda_i)/2 are nonnegative and sum to 1. As the three vertices of T
sum to zero, x is a convex combination of the three vertices of -2T.
Consequently

\[
\boxed{\qquad B\subseteq T\subseteq L\subseteq-2T\subseteq4B.\qquad}
\tag{14}
\]

In particular the perimeter p of L is at most 8pi. One may obtain this
from the projection formula for perimeter, or from monotonicity of
perimeter under inclusion of planar convex bodies.

### 4.2 A chord deviation bound

Consider an arc of a convex boundary of length ell and total turning at
most beta<pi/2. Let its endpoints be joined by a chord. Rotate the chord
to be horizontal. The tangent directions, at almost every point of the
arc, lie between angles -a and b with a,b nonnegative and a+b<=beta.
The horizontal projection stays on the chord segment.

If the arc is above the chord and y(t) denotes its height in arclength
parameter t, then

\[
y'(t)\le b,\qquad y'(t)\ge-a,\qquad y(0)=y(\ell)=0.
\]

Hence

\[
0\le y(t)\le\min\{bt,a(\ell-t)\}
\le\frac{\ell ab}{a+b}\le\frac{\ell\beta}{4}.
\tag{15}
\]

The case a+b=0 is a straight segment; for an arc below the chord reverse
the signs. Thus every point on the arc is within ell beta/4 of its chord.

### 4.3 Simultaneous partitions

Fix an integer m>=7. Choose the cyclic origin at a boundary point with no
atom of turning measure; such points exist because a finite measure has
at most countably many atoms. Mark m equally spaced points in boundary
arclength. Also mark points at m equally spaced values of the cumulative turning
angle, using its generalized inverse. When a corner crosses several
turning levels, all the corresponding marks coincide at that corner.
Turning concentrated at a marked endpoint is not counted in an adjacent
open arc. The union therefore consists of at most 2m points, and every
open boundary arc between consecutive marked points has

\[
\ell\le p/m,\qquad\beta\le2\pi/m<\pi/2.
\]

Let P be their convex hull. The chord estimate gives

\[
d_H(L,P)\le\frac{p\pi}{2m^2}\le\frac{4\pi^2}{m^2}=:\delta_m<1.
\tag{16}
\]

Indeed every boundary arc lies within this distance of its chord, and
convexity then gives L subset P+delta_m B. Since B subset L, the support
functions satisfy

\[
h_P\ge h_L-\delta_m\ge(1-\delta_m)h_L.
\]

Together with P subset L, this proves

\[
(1-\delta_m)L\subseteq P\subseteq L.
\tag{17}
\]

Pulling (17) back by the affine map gives an at-most-2m-vertex polygon in
the original body K with

\[
o+(1-\delta_m)(K-o)\subseteq P_K\subseteq K,
\tag{18}
\]

where o is the original centroid of T. Only these homothetic inclusions
are used in the enclosure problem.

### 4.4 Consequence for the sharp constant

Monotonicity and quadratic scaling of m give

\[
m(P_K)\ge(1-\delta_m)^2m(K),\qquad A(P_K)\le A(K).
\]

It follows that

\[
R(P_K)\ge(1-\delta_m)^2R(K).
\]

Taking suprema proves (1). Thus for a prescribed relative error eta>0, it
suffices to take an integer m>=7 satisfying

\[
m\ge
\frac{2\pi}{\sqrt{1-(1+\eta)^{-1/2}}}.
\tag{19}
\]

This does not make evaluation of C_{2m} practical. It makes explicit that
finite polygons approximate the global supremum uniformly, with a proved
rate and without excluding thin bodies or imposing symmetry.

## 5. Why every fixed polygon-class constant is algebraic

Fix N>=3. For each n between 3 and N, describe a convex n-gon by distinct
vertices p_0,...,p_{n-1} in counterclockwise order. Convexity, positive area,
and the requirement that all vertices lie on the left of each oriented
edge are polynomial inequalities with rational coefficients. The signed
doubled area is the polynomial

\[
D(P)=\sum_i\det(p_i,p_{i+1})>0.
\]

A right triangle has vertices r,r+a,r+b, with

\[
a\cdot b=0,\qquad\det(a,b)>0.
\]

Containment of P is expressed by the three closed left-half-plane tests
for each vertex p_i. These too are polynomial inequalities. Its doubled
area is det(a,b). Therefore

\[
R(P)\ge c
\]

is the real first-order statement that every such containing right
triangle satisfies det(a,b)>=c D(P). Quantifying the polygon coordinates
and taking the finite union over n<=N shows, by real quantifier elimination,
that

\[
\{c\ge0:\text{some at-most-}N\text{-vertex polygon has }R(P)\ge c\}
\]

is a semialgebraic subset of the line defined over the rationals. It is
nonempty and bounded. Boundedness already follows from the elementary
bound R(K)<=4: align a rectangle with a diameter chord of length d, let its
height be H, note A(K)>=dH/2 by the two triangles above and below that chord,
and enclose the rectangle in a right triangle of area 2dH.

The finite supremum of a rationally defined semialgebraic subset of the
line is a real algebraic number. Thus C_N is algebraic. This proof is an
in-principle exact procedure, with no useful claimed complexity bound.
The more efficient quartic reduction in
[geometry-reduction.md](geometry-reduction.md) concerns a fixed input
polygon, whereas the quantifiers here also optimize its vertices.

## 6. Remaining sharp step

The contact theorem says which boundary points an actual maximizer must
use. The balance equation constrains a smooth candidate's active triangle
families. The polygon approximation controls the error of a global finite
search. None of these statements proves that the currently studied roof
family is globally extremal or supplies a matching upper bound near its
ratio.

To identify C_* one still needs either a universal inequality matching an
explicit construction, or a complete global classification/optimization of
the bodies satisfying the necessary active-contact conditions. A finite
certificate for one polygon, and even an exact optimum within one roof
family, cannot replace that step.
