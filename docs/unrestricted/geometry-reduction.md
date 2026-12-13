# Exact polygon reduction and active roof envelopes

## Scope and attribution

This note gives two useful pieces of geometry for the unrestricted problem:

1. a complete finite algebraic reduction for the minimum enclosing right
   triangle of any rational polygon;
2. explicit quartic and parabolic envelopes explaining the nearly flat
   orientation profile of the stronger roof-shaped witnesses.

The prescribed-angle enclosing-triangle problem already has algorithmic
literature: P. Bose and J. De Carufel, *Minimum-Area Enclosing Triangle with a
Fixed Angle* (2014). Seamons's 2026 preprint, DOI
[10.5281/zenodo.24095174](https://doi.org/10.5281/zenodo.24095174), explicitly
proves the fixed-frame product identity below and uses it for its published
counterexamples. Neither that identity nor a general optimization algorithm
is claimed as new here. The present derivations make a compact exact
certificate route and the active envelope equations explicit.

The envelopes in the second half are exact identities, not a proof that a
body formed from those arcs is globally optimal. Transitions, convex joining,
all remaining orientations, and optimization of the shape parameters are
separate obligations. A finite rational polygon certificate is used for any
numerical lower-bound claim elsewhere in this PR.

## 1. Tightening the two legs

Let K be a compact convex set with nonempty interior. Choose a positively
oriented orthonormal frame u,v and put

\[
a=\min_{p\in K}p\cdot u,\qquad b=\min_{p\in K}p\cdot v.
\]

Write X(z)=z·u-a and Y(z)=z·v-b. These coordinates are nonnegative on K.
Every enclosing right triangle having these inward leg directions is
dominated in area by one with its right-angle vertex at au+bv: translating
each leg inward to the corresponding support line and then translating the
hypotenuse inward preserves containment and cannot enlarge area.

For aspect s>0, the smallest resulting triangle has equation

\[
X\ge0,\quad Y\ge0,\quad X+sY\le C(s),
\qquad C(s)=\max_{z\in K}(X(z)+sY(z)),
\]

and area C(s)²/(2s).

### Fixed-frame identity

The exact minimum for this frame is

\[
\boxed{\quad 2\max_{z\in K}X(z)Y(z).\quad}
\tag{1}
\]

Indeed, if a right triangle has leg lengths L,H and contains a point with
nonnegative leg coordinates x,y, then x/L+y/H≤1 and

\[
\frac{4xy}{LH}\le\left(\frac{x}{L}+\frac{y}{H}\right)^2\le1.
\]

Its area LH/2 is therefore at least 2xy. For the reverse inequality choose
(α,β) maximizing XY on K. Both α and β are positive, because K has interior.
The one-sided directional derivative at this maximum towards any (x,y)∈K
gives βx+αy≤2αβ. Thus

\[
x/\alpha+y/\beta\le2
\]

is a containing right triangle of area 2αβ.

For a polygon, the maximum of XY is attained on its boundary: its gradient
(Y,X) is nonzero in the strictly positive quadrant. On each edge the product
is a quadratic, so (1) eliminates the aspect parameter by finitely many
explicit comparisons at any fixed orientation.

## 2. Existence and exclusion of limiting aspects

There is a minimum-area enclosing right triangle. To see this, choose a disk
of radius r>0 inside K and an arbitrary containing right triangle of area A₀.
Among triangles of area at most A₀, each leg is at least 2r, since the
projection of the disk onto either leg direction has that length. Their
product is at most 2A₀, so each leg is at most A₀/r. Because the triangles
contain a fixed point of K, their vertices also lie in a bounded set.
Taking a convergent minimizing sequence preserves perpendicularity,
nondegeneracy, and containment.

Equivalently, in the support parametrization, the numerator is at least the
positive minimum width of K. Dividing its square by 2sin αcos α makes area
tend to infinity when α tends to either 0 or π/2. Thus no minimum is lost at
a zero or infinite aspect.

## 3. A minimum has a side flush with an edge

Assume P is a full-dimensional polygon. A support line with two distinct
contact points contains an edge of P; call this a *flush* side. We prove that
at least one side of every minimum-area enclosing right triangle is flush.

Suppose instead that all three sides have unique contacts p,q,r, with p and
q on the legs and r on the hypotenuse. Unique polygonal support contacts
remain the same on an open neighborhood of the two angular parameters.
Write u=(cos θ,sin θ), v=(-sin θ,cos θ), and

\[
X=(r-p)\cdot u,\qquad Y=(r-q)\cdot v.
\]

In this open contact cell the triangle's area is

\[
F(\theta,s)=\frac{(X+sY)^2}{2s}.
\]

At an interior minimum, differentiation in s gives s=X/Y. Since the
numerator is positive, this equation also forces X,Y>0. Substitution gives

\[
G(\theta)=2XY.
\]

Put A=r-p and B=r-q. A direct expansion gives

\[
G(\theta)=D+E\cos 2\theta+F\sin 2\theta,
\]

where

\[
\begin{aligned}
D&=A_xB_y-A_yB_x,\\
E&=A_xB_y+A_yB_x,\\
F&=A_yB_y-A_xB_x.
\end{aligned}
\]

Also

\[
E^2+F^2=|A|^2|B|^2\ge D^2.
\]

Because X,Y>0, both A and B are nonzero, so the sinusoidal amplitude is
positive. The local minimum of this sinusoid is D−|A||B|≤0. Hence any
positive stationary value is its strict local maximum. This contradicts
minimality of the enclosing triangle. The hypothetical contact cell cannot
contain a minimum, proving the flush-side assertion.

This proof also covers coincident contacts p=q. If r coincides with either
leg contact, then X=0 or Y=0 and the aspect derivative cannot vanish at a
positive finite aspect, so such a case cannot create an exception.

## 4. Flush-leg candidates

Fix an edge outward normal n and put m=Jn, D=|n|², where J is rotation by
π/2. There are two ordered frames in which a leg is flush with that edge:

\[
(u,v)=(-n,-m)/\sqrt D\quad\hbox{or}\quad(m,-n)/\sqrt D.
\]

In either frame choose the actual supporting minima a,b and define X_i,Y_i
for the vertices as in Section 1. For rational input, the scaled coordinates
\(\widehat X_i=\sqrt D X_i\) and
\(\widehat Y_i=\sqrt D Y_i\) are rational.

The aspect function is

\[
F(s)=\frac{\max_i(\widehat X_i+s\widehat Y_i)^2}{2Ds}.
\]

The upper envelope of finitely many affine functions changes its active
vertex only at intersections

\[
s=\frac{\widehat X_j-\widehat X_i}
        {\widehat Y_i-\widehat Y_j}>0.
\]

Inside an active interval, the only stationary candidate is

\[
s=\widehat X_i/\widehat Y_i>0.
\]

Candidates with zero denominators or nonpositive values are omitted.
Coincident affine functions are treated as one function. Evaluate every
positive pairwise intersection and every positive stationary candidate in
the true upper-envelope formula; including a candidate outside the cell in
which it was derived does no harm. The minimum among these finitely many
values is the exact minimum with that flush leg. All these values are
rational for rational input. Aspect limits contribute no further candidates
by Section 2.

## 5. Flush-hypotenuse candidates

Fix a polygon edge with outward normal n and supporting equation n·z=d.
Let m=Jn and D=|n|². Every positively oriented right-triangle frame with this
hypotenuse direction has the form

\[
u=\frac{n-tm}{\sqrt{D(1+t^2)}},\qquad
v=\frac{tn+m}{\sqrt{D(1+t^2)}},\qquad t>0.
\]

Suppose vertices p,q minimize the u- and v-projections. The necessary and
sufficient conditions are the following linear inequalities, one pair for
each vertex z:

\[
\begin{aligned}
(p-z)\cdot n-t(p-z)\cdot m&\le0,\\
t(q-z)\cdot n+(q-z)\cdot m&\le0.
\end{aligned}
\tag{2}
\]

They define an interval, possibly empty, in t>0. With rational input its
finite endpoints are rational. Ties are retained at cell boundaries.

Set

\[
A=d-p\cdot n,\qquad
B=(p-q)\cdot m,\qquad
C=d-q\cdot n.
\]

Then A,C≥0, and direct substitution into the support-height formula gives

\[
\boxed{\quad
F(t)=\frac{(A+Bt+Ct^2)^2}{2Dt(1+t^2)}.
\quad}
\tag{3}
\]

The numerator factor P(t)=A+Bt+Ct² is strictly positive throughout a
nonempty feasible interval, since the body has positive width. Its
stationary equation is therefore

\[
\boxed{\quad
Ct^4-Bt^3+3(C-A)t^2+Bt-A=0.
\quad}
\tag{4}
\]

Indeed, after discarding positive denominators and P(t), differentiation of
(3) leaves

\[
2P'(t)t(1+t^2)-P(t)(1+3t^2),
\]

whose expansion is exactly (4). The quartic is not identically zero on any
feasible full-dimensional cell: that would force A=B=C=0, contradicting
P(t)>0.

The complete candidates for each ordered p,q are therefore:

- its feasible interval's positive finite endpoints;
- the positive roots of (4) lying in that interval.

Unbounded endpoints at 0 or infinity have infinite area and are omitted.
Singleton intervals are represented by their endpoint. Empty cells are
discarded.

### Finite exact conclusion

Run Sections 4 and 5 for every polygon edge and all ordered contact pairs.
Every candidate is an actual containing triangle when evaluated with its
feasibility conditions. Conversely, a global minimum has a flush side by
Section 3, so appears in this enumeration. The smallest candidate value is
therefore the exact global minimum.

For rational vertices it is an algebraic number of degree at most four:
flush-leg values are rational, and flush-hypotenuse values are rational
functions of roots of rational quartics. This is a finite reduction for
each input polygon, not a reduction of the supremum over all convex bodies
to a fixed vertex count. No universal vertex bound follows from it.

## 6. The central quartic roof

Normalize the two base points to (-1,0) and (1,0). For a point z=(x,y) and
the frame u=(cos θ,sin θ), v=(-sin θ,cos θ), the coordinate lower bounds
obtained from these two base points are

\[
X=(x+1)\cos\theta+y\sin\theta,
\qquad
Y=(1-x)\sin\theta+y\cos\theta.
\]

Their product is

\[
XY=y+xy\cos2\theta+
  \frac{1-x^2+y^2}{2}\sin2\theta.
\tag{5}
\]

Let M>y and set A=xy, B=(1−x²+y²)/2. A point has maximum product M as θ
varies exactly when A²+B²=(M−y)². Expanding gives the quartic equation

\[
\boxed{\quad (x^2+y^2-1)^2=4M(M-2y).\quad}
\tag{6}
\]

If B>0 and M>y, a point on (6) selects a unique θ∈(0,π/2) through

\[
\cos2\theta=\frac{xy}{M-y},\qquad
\sin2\theta=\frac{1-x^2+y^2}{2(M-y)}.
\tag{7}
\]

Substitution in (5) gives XY=M. Whenever the two coordinate bounds X,Y are
nonnegative, the elementary point-product inequality proves an enclosing
triangle lower bound 2M at that orientation. In particular these signs hold
for |x|≤1 and y>0.

### Regularity, concavity, and angular coverage

Consider an upper branch y=y(x)>1. Write q=x²+y²−1>0 and
D=yq+2M>0. Implicit differentiation of (6) gives

\[
y'=-\frac{xq}{D},\qquad
y''=-\frac{q(1+(y')^2)+2(x+yy')^2}{D}<0.
\tag{8}
\]

Thus this branch is strictly concave. The angle in (7) varies strictly
monotonically. To check this directly, put φ=2θ=arg(A+iB). Then

\[
\phi'=\frac{AB'-BA'}{A^2+B^2}
=\frac{-y(x^2+y^2+1)+xq y'}{2(M-y)^2}<0,
\tag{9}
\]

because xy'=−x²q/D≤0. Therefore an entire retained arc certifies every
angle between the angles of its endpoints, without an angular mesh.

Equations (6)–(9) are local construction statements. A full body also needs
supporting geometry outside this arc and compatible joins to its flanks.

## 7. The outer parabolic roof

Let a right shoulder be p=(b,h), put B=b+1, and use the opposite base point
z=(-1,0) as the product witness. For unnormalized frame

\[
U=(-1,t),\qquad V=(-t,-1),\qquad t>0,
\]

use p for the first coordinate anchor and a roof point q=(x,y) for the
second. Their product lower bound is

\[
\frac{(B-ht)(y+(x+1)t)}{1+t^2}.
\tag{10}
\]

Assume B−ht>0. To obtain product M it suffices to have a point attaining
the supporting value

\[
y+tx=H(t),\qquad
H(t)=\frac{M(1+t^2)}{B-ht}-t.
\tag{11}
\]

The envelope of these lines is

\[
x(t)=H'(t),\qquad y(t)=H(t)-tH'(t).
\tag{12}
\]

At that point the second factor in (10) is
H(t)+t=M(1+t²)/(B−ht)>0, so both coordinate lower bounds are positive.
The product is exactly M. Thus every parameter t in a retained arc gives
an exact triangle lower bound 2M.

Eliminating t yields the conic

\[
\boxed{\quad
\bigl(B(x+1)+hy\bigr)^2
 =4M\bigl(M+h(x+1)-By\bigr).
\quad}
\tag{13}
\]

It is a parabola: the quadratic part is the square of one nonzero linear
form. One can obtain (13) directly by requiring a double zero in t of

\[
(B-ht)(y+(x+1)t)-M(1+t^2).
\]

Its discriminant is

\[
\bigl(B(x+1)-hy\bigr)^2+
4\bigl(h(x+1)+M\bigr)(By-M),
\]

which expands to the left side of (13) minus its right side.

The parametrization selects the correct branch and avoids extraneous roots
introduced by a squared implicit equation. In particular, merely writing
(13) without B−ht>0 and the sign conditions would not prove a geometric
certificate.

For h>0,

\[
H''(t)=\frac{2M(B^2+h^2)}{(B-ht)^3}>0.
\]

Hence x(t) is strictly increasing, y'(t)=−tH''(t), and the graph satisfies
dy/dx=−t and d²y/dx²=−1/H''(t)<0. The parabolic arc is strictly concave
and its supporting parameter sweeps an interval without reversals.

## 8. What the envelope analysis does and does not settle

The two active families naturally produce one quartic arc, two reflected
parabolic arcs, and straight flanks. This gives a small analytic family to
study in place of an arbitrary long roof polygon.

Taking the pointwise maximum of the quartic and parabolic graphs is not
automatically concave. A common tangent segment can be needed at a join.
Likewise, retaining only the two exact active families does not exclude an
unexamined orientation from having a smaller enclosing triangle. These are
genuine global obligations.

Accordingly, this note claims the complete exact polygon reduction and the
proved envelope identities and coverage within their stated parameter
ranges. It does not claim the sharp universal constant, a global extremal
body, or a completed hand classification of all joins. The finite exact
certificate accompanying any new rational witness provides its independent
all-orientation lower bound.
