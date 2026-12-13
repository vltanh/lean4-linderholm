# An exact continuum roof and a stronger unrestricted lower bound

## Result and scope

There is an explicitly defined convex body K for which

\[
\boxed{\quad m(K)=2M,\qquad
M=\frac{6903991800306783}{2168041202500000},\qquad
\frac{m(K)}{A(K)}>\frac{101324369}{50000000}=2.02648738.\quad}
\tag{1}
\]

Here m(K) is the minimum area of an enclosing right triangle. The proof
covers every orientation by a continuous envelope argument and a short list
of concave quadratic inequalities. The boundary and area are specified
exactly. Numerical quadrature is unnecessary for the strict lower bound.

The body is a continuum refinement of the roof geometry suggested by
Seamons's published 32-gon, [Zenodo 24095174](https://doi.org/10.5281/zenodo.24095174).
Its central quartic and outer parabolic envelopes were derived in
[geometry-reduction.md](geometry-reduction.md). This note completes their
convex joining, all-orientation proof, and a rational area estimate.

**This is an unrestricted lower bound, not the sharp unrestricted
constant.** It does not show that every extremizer has this boundary or
these support contacts. Even the numerical optimum within the two-parameter
roof family is distinguished below from the particular rational body proved
here.

## 1. Exact parameters and the body

Set

\[
\begin{gathered}
b=\frac{273}{250}=1.092,\qquad
h=\frac{29391}{20000}=1.46955,\\
d=b-1,\quad B=b+1,\quad C=B^2+h^2,\quad r=\frac dh=\frac{1840}{29391},\\
M=\frac{2bh(h^2-d^2)}{h^2+d^2},\qquad y_0=\sqrt{2M}-1.
\end{gathered}
\tag{2}
\]

Define

\[
F(x,y)=(x^2+y^2-1)^2+8My-4M^2.
\tag{3}
\]

For 0≤x≤1, let f(x)>1 be the unique solution F(x,f(x))=0, and
extend f evenly to [−1,1]. Indeed F(x,1)<0 throughout this interval,
F(x,y) tends to infinity with y, and

\[
F_y(x,y)=4y(x^2+y^2-1)+8M>0\qquad(y\ge1).
\]

In particular f(0)=y₀. For the outer curve, put

\[
H(t)=\frac{M(1+t^2)}{B-ht}-t,
\qquad
x_p(t)=H'(t)=\frac{M(2Bt-ht^2+h)}{(B-ht)^2}-1,
\qquad y_p(t)=H(t)-tH'(t).
\tag{4}
\]

Let tₛ be the smaller positive root of

\[
(M+hB)t^2+(h^2-B^2)t+M-hB=0.
\tag{5}
\]

Equivalently,

\[
t_s=\frac{B^2-h^2-\sqrt{(B^2+h^2)^2-4M^2}}{2(M+hB)}.
\]

Define the base and shoulder points

\[
a_-=(-1,0),\quad a_+=(1,0),\quad
s_-=(-b,h),\quad s_+=(b,h).
\]

The exact body is

\[
K=\operatorname{conv}\left(
\{a_-,a_+,s_-,s_+\}
\cup\{(x,f(x)):-1\le x\le1\}
\cup\{(\pm x_p(t),y_p(t)):0\le t\le t_s\}
\right).
\tag{6}
\]

The central arc in this definition stops at |x|=1. Extending it to |x|=b
would put its endpoints below the intended straight flanks and would change
the body and its area.

Every defining point satisfies

\[
0\le y\le y_0,\qquad |x|\le y+1.
\tag{7}
\]

For the central arc this follows from 1<f(x)≤y₀ and |x|≤1. For the
shoulders it follows directly from the parameters. For the parabola,
xₚ increases, yₚ decreases, 0<xₚ(t)≤xₚ(tₛ)<0.36,
yₚ(t)≥yₚ(tₛ)>h, and yₚ(0)=M/B<y₀. The last inequality also follows
from Bk>M and k<f(1/10)≤y₀ in Section 3.

Consequently the triangle

\[
T=\operatorname{conv}\{(0,-1),(-(y_0+1),y_0),(y_0+1,y_0)\}
\tag{8}
\]

contains K. It is a right isosceles triangle of area
(y₀+1)²=2M. Thus m(K)≤2M.

## 2. A point-product lower bound

Let u,v be perpendicular unit vectors. If a right triangle has its legs
parallel to v,u, respectively, and contains K, then for any p,q,z∈K with

\[
X=(z-p)\cdot u\ge0,\qquad Y=(z-q)\cdot v\ge0,
\]

its area is at least 2XY. To see this, move its two legs inward to the
corresponding support lines of K. The actual nonnegative coordinates of z
are at least X,Y. If the resulting leg lengths are L,N, then

\[
\frac{4XY}{LN}\le
\left(\frac XL+\frac YN\right)^2\le1.
\]

This also follows from the fixed-frame identity in
[geometry-reduction.md](geometry-reduction.md), attributed there to the
published source. The present lower proof needs only the displayed
inequality. In particular, chosen p and q need not be the actual support
contacts.

For an unnormalized perpendicular frame with squared norm 1+t², it is
enough to exhibit nonnegative coordinate differences whose product is at
least M(1+t²).

Because K is symmetric under (x,y)↦(−x,y), it suffices to use these two charts:

\[
U=(1,t),\ V=(-t,1),\quad -1\le t\le1;
\qquad
U=(-1,w),\ V=(-w,-1),\quad -1\le w\le1.
\tag{9}
\]

Their angle intervals are [−π/4,π/4] and [3π/4,5π/4]. Reflection followed
by interchanging the two legs sends the frame angle θ to π/2−θ, supplying
the remaining intervals.

## 3. All orientations: a hand certificate

Throughout this section a product is divided by 1+t² or 1+w² to normalize
the frame. Concave quadratic inequalities are proved by their endpoint
values.

### 3.1 The first chart, −1≤t≤0

Use p=s₋, q=a₋, z=s₊. The coordinate differences are

\[
X=2b,\qquad Y=h-Bt.
\]

The polynomial 2b(h−Bt)−M(1+t²) is concave. At t=0 it is
2bh−M>0; at t=−1 it is 2[b(h+B)−M]>0. Hence the normalized product is
at least M on this interval.

### 3.2 The first chart, 0≤t≤r

Use p=s₋, q=a₊, z=s₊. Now X=2b, Y=h−dt. The polynomial

\[
2b(h-dt)-M(1+t^2)
\]

is concave, positive at t=0, and zero at t=r by (2). This covers the interval.

### 3.3 The first chart, r≤t≤1

First take the two base points as p=a₋ and q=a₊. At a point (x,y), the
normalized product, with θ=arctan t, equals

\[
y+xy\cos2\theta+\frac{1-x^2+y^2}{2}\sin2\theta.
\tag{10}
\]

For y=f(x), 0≤x≤1, equation (3) gives

\[
(xy)^2+\left(\frac{1-x^2+y^2}{2}\right)^2=(M-y)^2.
\]

Both y>1 and M>y. There is therefore a matching angle θ(x)∈(0,π/4]
for which

\[
\cos2\theta(x)=\frac{xf(x)}{M-f(x)},\qquad
\sin2\theta(x)=\frac{1-x^2+f(x)^2}{2(M-f(x))},
\tag{11}
\]

and (10) equals M. These angles vary continuously and strictly decrease
with x. For completeness, if q=x²+y²−1 and D=yq+2M, then

\[
y'=-\frac{xq}{D},
\qquad
\frac{d}{dx}\arg\left(xy+i\frac{1-x^2+y^2}{2}\right)
=\frac{-y(x^2+y^2+1)+xq y'}{2(M-y)^2}<0.
\]

Thus the central arc covers every t in [t₁,1], where

\[
t_1=\tan\theta(1)
=\frac{f(1)}{\sqrt{4+f(1)^2}+2}.
\]

Direct rational substitution in (3) gives

\[
1<f(1)<1.43<h-d/3,
\qquad r<t_1<1/3.
\tag{12}
\]

For t∈[r,t₁], use z=s₊ instead. Its coordinate differences are
B+ht and h−dt. At t=r their product is M(1+r²).
At t=t₁ they are each at least the corresponding coordinates
2+f(1)t₁ and f(1) of (1,f(1)): use h>f(1), b>1, and
h−dt₁≥h−d/3>f(1). The latter point has normalized product M.

Finally,

\[
(B+ht)(h-dt)-M(1+t^2)
\]

is a concave quadratic. Its endpoint values are nonnegative, so it covers
[r,t₁]. This finishes the first chart.

### 3.4 The second chart, 0≤w≤tₛ

Use p=s₊, q=(xₚ(w),yₚ(w)), z=a₋. Equations (4) give

\[
X=B-hw>0,\qquad
Y=H(w)+w=\frac{M(1+w^2)}{B-hw}>0.
\]

Their normalized product is exactly M, continuously for every w in this
interval. A portion of the defining parabola lies inside the convex hull;
that does not affect the validity of this point-product witness.

### 3.5 The second chart, tₛ≤w≤r

Use p=q=s₊, z=a₋. Then X=B−hw and Y=h+Bw. The polynomial

\[
(B-hw)(h+Bw)-M(1+w^2)
\]

is concave. It vanishes at w=tₛ by (5). At w=r, its normalized
product minus M is

\[
\frac{2hd(b^2+1-h^2)}{h^2+d^2}>0.
\tag{13}
\]

Here h²<b²+1. This covers [tₛ,r].

### 3.6 The second chart, r≤w≤1

Use p=a₊, q=s₊, z=a₋. The differences are X=2 and Y=h+Bw.
The quadratic 2(h+Bw)−M(1+w²) is concave. Its value at r is
positive by (13), and its value at 1 is 2(h+B−M)>0.

### 3.7 The second chart, w=−s, 0≤s≤1

Put

\[
k=\frac{15227}{10000}=1.5227,\qquad
q_0=(-1/10,k),\qquad a=3/50,\qquad c=71/100.
\]

Since F(1/10,k)<0, we have 0<k<f(1/10), and q₀ lies on the vertical
segment between the base and the defining central arc, so q₀∈K.
Use the following witnesses:

| Interval | p | q | z | Product of unnormalized differences |
|---|---|---|---|---|
| 0≤s≤a | s₊ | q₀ | a₋ | (B+hs)(k−9s/10) |
| a≤s≤c | s₊ | s₋ | a₋ | (B+hs)(h+ds) |
| c≤s≤1 | s₊ | s₋ | (0,0) | (b+hs)(h+bs) |

Each difference is positive on its indicated interval. Subtracting
M(1+s²) produces a concave quadratic: its quadratic coefficient is,
respectively, −9h/10−M, hd−M, or bh−M, all negative. The endpoint
values are strictly positive.

Here is a compact rational arithmetic record. The entries are lower bounds
for the displayed quantities, not decimal estimates:

| Quantity | Strict rational lower bound |
|---|---:|
| b(h+B)−M | 7/10 |
| 2h(h²+b²−1)/(h²+d²)−M | 4/1000 |
| h+B−M | 37/100 |
| Bk−M | 1/1000 |
| (B+ha)(k−9a/10)−M(1+a²) | 6/1000 |
| (B+ha)(h+da)−M(1+a²) | 2/100 |
| (B+hc)(h+dc)−M(1+c²) | 22/1000 |
| (b+hc)(h+bc)−M(1+c²) | 39/10000 |
| (b+h)²−2M | 19/100 |
| −F(1/10,k) | 58/10000 |

Every row is an inequality between explicit rational numbers from (2).
Clearing denominators verifies the signs. For example,

\[
Bk-M=\frac{1139150489509}{1084020601250000}>\frac1{1000}.
\]

This finishes the second chart and therefore every orientation. Together
with (8), it proves

\[
\boxed{m(K)=2M.}
\tag{14}
\]

## 4. The convex boundary and the two tangent segments

The implicit central curve is strictly concave. With q=x²+y²−1>0,
D=yq+2M, and t=−f′(x), differentiation gives

\[
f'=-\frac{xq}{D},\qquad
-f''=\frac{q(1+t^2)}{D}+\frac{8M^2x^2}{D^3}>0.
\tag{15}
\]

The outer curve is also strictly concave, because

\[
H''(t)=\frac{2MC}{(B-ht)^3}>0,\qquad
\frac{dy_p}{dx_p}=-t,\qquad
-\frac{d^2y_p}{dx_p^2}=\frac1{H''(t)}.
\tag{16}
\]

For reference, as a graph y=p(x) the same parabola is

\[
p(x)=\frac{2\sqrt{MC\,[M+h(x+1)]}-B[h(x+1)+2M]}{h^2}.
\tag{17}
\]

Let x꜀ be the root specified below of

\[
f(x)+t(x)x=H(t(x)),\qquad
 t(x)=\frac{x(x^2+f(x)^2-1)}{f(x)(x^2+f(x)^2-1)+2M}.
\tag{18}
\]

Set

\[
y_c=f(x_c),\quad t_c=t(x_c),\quad
(x_j,y_j)=(x_p(t_c),y_p(t_c)),\quad
(x_s,y_s)=(x_p(t_s),y_p(t_s)).
\]

The exact isolating intervals are

\[
\begin{aligned}
0.2282587966538&<x_c<0.2282587966539,\\
0.0597663637779305&<t_s<0.0597663637779307.
\end{aligned}
\tag{19}
\]

All finite decimals in (19) denote rational numbers. At the endpoints of
the second interval, the polynomial in (5) has signs +,−. At the endpoints
of the first interval, the left side of (18) minus its right side has signs
+,−. These signs can be checked by bracketing the unique root of (3) using
rational substitutions; no trigonometric evaluation is needed.

For an explicit sign certificate at the two x endpoints, the corresponding
root brackets are

| Rational x endpoint | Strict lower bound for f(x) | Strict upper bound for f(x) |
|---|---:|---:|
| 0.2282587966538 | 1.51950812478446720362 | 1.51950812478446720364 |
| 0.2282587966539 | 1.51950812478446352146 | 1.51950812478446352147 |

Substitution in F gives signs −,+ at each row's y endpoints. Substituting
these rational intervals into (18) gives, respectively, a strictly positive
and a strictly negative interval for its left side minus its right side.

Some corresponding coordinates, supplied only for orientation, are:

| Quantity | Approximate value |
|---|---:|
| y₀ | 1.5236630294617503 |
| x꜀ | 0.2282587966538237 |
| y꜀ | 1.5195081247844663 |
| t꜀ | 0.03682163916962655 |
| xⱼ | 0.2434281208051737 |
| yⱼ | 1.5189495654041182 |
| xₛ | 0.3591466262803881 |
| yₛ | 1.5133499813296100 |

The boundary is not obtained by simply switching between the two graphs.
The common tangent touches the central quartic at x꜀ and the parabola at
xⱼ>x꜀. Its intervening segment is part of the boundary. A second tangent
segment connects the parabola at xₛ to the shoulder (b,h).

Here are sufficient quantitative checks that prove this entire description:

\[
\begin{gathered}
0<t_c<t_s<r,\qquad
0<x_p(0)<x_c<x_j<x_s<0.36<b,\\
-f'(x_s)>0.05983>t_s,\\
-f''(x)<191/1000\quad(0\le x\le0.36),\qquad
-p''(x)>193/1000\quad(x_p(0)\le x\le x_s).
\end{gathered}
\tag{20}
\]

For clarity, the derivative bounds do not depend on a numerical plot.
Throughout 0≤x≤0.36, rational substitutions in F give
1.51<f(x)<1.53 and 3.18<M<3.19. Put

\[
\begin{gathered}
q_-=1.51^2-1,\quad q_+=0.36^2+1.53^2-1,\\
D_-=1.51q_-+2(3.18),\quad t_+=0.36q_+/D_-.
\end{gathered}
\]

Equation (15) yields the rational upper bound

\[
-f''\le
\frac{q_+(1+t_+^2)}{1.51q_++2(3.18)}
+\frac{8(3.19)^2(0.36)^2}{D_-^3}
<0.191.
\]

Equation (16), t≤0.06, h<1.47, and M<3.185 give

\[
-p''\ge
\frac{(2.092-1.47\cdot0.06)^3}
 {2(3.185)(2.092^2+1.47^2)}>0.193.
\]

The isolated endpoint in (19) also gives

\[
0.35914<x_s<0.35915,\quad
1.513204<f(x_s)<1.513206,\quad
-f'(x_s)>0.05983.
\]

Consequently D(x)=p(x)−f(x) has D″<0 on the common domain and
D′(xₛ)>0. Thus D′>0 throughout that domain. Since the line in (18)
is tangent to both strictly concave graphs, D(x꜀)<0 and D(xⱼ)>0.
It follows that:

- the unused initial part of the parabola lies below the central graph;
- both curves lie below their common tangent between x꜀ and xⱼ;
- the parabola lies above the central graph from xⱼ to xₛ;
- the line through (xₛ,yₛ) of slope −tₛ lies above the remaining central
  graph, because it already lies above it at xₛ and has larger slope there.

Equation (5) says precisely that this last line passes through (b,h).
The slope matches at both ends of each tangent segment. Therefore the
following is a concave upper boundary for the convex hull (6):

\[
g(x)=
\begin{cases}
f(x),&0\le x\le x_c,\\
H(t_c)-t_cx,&x_c\le x\le x_j,\\
p(x),&x_j\le x\le x_s,\\
H(t_s)-t_sx,&x_s\le x\le b.
\end{cases}
\tag{21}
\]

Reflect it about the vertical axis. The lower boundary is the base segment
and the two straight flanks joining its endpoints to the shoulders. Every
piece in (21) belongs to the convex hull by its definition; the preceding
comparisons put all the other defining points inside this boundary. Hence
(21) gives the actual body, not just an outer approximation.

For uniqueness of the selected join, let C₀(t)=max₀≤ₓ≤₁[f(x)+tx] on
0≤t≤tₛ. Its contact x(t) is unique. By (20),
C₀″(t)=1/(−f″(x(t)))>H″(t). Moreover
C₀′(tₛ)−H′(tₛ)=x(tₛ)−xₛ<0. Thus C₀−H is strictly decreasing on
[0,tₛ]. The sign change in (19) therefore identifies its unique zero.

## 5. Exact area and a rational upper estimate

Set u(t)=B−ht and define the rational expression

\[
J(t)=\frac{4M^2C^2}{3h^3u(t)^3}
-\frac{M^2BC^2}{2h^3u(t)^4}
-\frac{M^2BC}{h^3u(t)^2}.
\tag{22}
\]

Direct differentiation gives J′(t)=yₚ(t)H″(t). Integrating (21) and
subtracting the two triangular regions below the flanks gives the exact area

\[
\boxed{
A(K)=2\left[
\int_0^{x_c}f(x)\,dx
+\frac{(x_j-x_c)(y_j+y_c)}2
+J(t_s)-J(t_c)
+\frac{(b-x_s)(h+y_s)}2
\right]-dh.
}
\tag{23}
\]

The central integral is the only term left as an integral in this
expression. To bound it without numerical quadrature, use the rational polynomial

\[
P(x)=1.52366303-0.078828135x^2-0.017706507x^4+0.001943683x^6.
\tag{24}
\]

It satisfies P(x)>f(x) for 0≤x≤0.23. One direct verification is to expand
F(x,P(x)) as a polynomial in z=x². Its constant term exceeds 18·10⁻⁹.
The only negative coefficients have indices 1,2,5,6,8,11; their absolute
values are respectively smaller than

\[
2\cdot10^{-9},\quad9\cdot10^{-9},\quad
0.001004,\quad0.000020,\quad0.000001561,\quad0.000000000521.
\]

All other nonconstant coefficients are positive. For 0≤z≤0.23², the
sum of these six upper bounds times z to their respective powers is less
than 10⁻⁹. Thus F(x,P(x))>17·10⁻⁹>0. Also P(x)>1. Since F increases
strictly in y≥1, (24) is the asserted majorant.

Let cᵤ=0.2282587966539, the rational upper endpoint in (19). Then

\[
\int_0^{x_c} f(x)\,dx
<1.52366303c_u
-\frac{0.078828135c_u^3}{3}
-\frac{0.017706507c_u^5}{5}
+\frac{0.001943683c_u^7}{7}.
\tag{25}
\]

Substitute (19) into the remaining algebraic expressions (4), (18), and
(22), using the monotone root definition (3) to enclose y꜀. For explicit
bookkeeping, these wider rational enclosures suffice:

| Quantity | Strict lower bound | Strict upper bound |
|---|---:|---:|
| y꜀ | 1.519508124784 | 1.519508124785 |
| t꜀ | 0.036821639169 | 0.036821639170 |
| xⱼ | 0.243428120805 | 0.243428120806 |
| yⱼ | 1.518949565404 | 1.518949565405 |
| xₛ | 0.359146626280 | 0.359146626281 |
| yₛ | 1.513349981329 | 1.513349981330 |

Use (25) for the first area term, the positive factors' upper endpoints for
the two segment terms, and the rational expression (22) with its indicated
positive denominators for the parabolic term. The resulting simple upper
bounds are:

| Summand inside the square brackets in (23) | Strict rational upper bound |
|---|---:|
| Central integral | 0.347474810 |
| (xⱼ−x꜀)(yⱼ+y꜀)/2 | 0.023045675 |
| J(tₛ)−J(t꜀) | 0.175472189 |
| (b−xₛ)(h+yₛ)/2 | 1.093014158 |

For example, when bounding J over a rational t interval, u=B−ht has the
reversed endpoint order; use the lower positive u endpoint in the positive
u⁻³ term and the upper u endpoint in the magnitudes of the two negative
terms for an upper bound. Reverse these choices for a lower bound, and
subtract the lower bound for J(t꜀) from the upper bound for J(tₛ).

The four displayed rational bounds sum to 1.639006832, while dh=0.1351986.
Thus (23) gives A(K)<3.142815064<3.14281507, proving

\[
\boxed{\quad A(K)<\frac{314281507}{100000000}=3.14281507.\quad}
\tag{26}
\]

Finally, exact multiplication verifies

\[
2M>\frac{101324369}{50000000}\cdot\frac{314281507}{100000000}.
\]

Together with (14) and (26), this proves (1).

The accompanying script records the rational root brackets, every endpoint
inequality, the curvature bounds, the polynomial residual calculation, and
the interval substitution proving (26). It is a convenient arithmetic
replay of the displayed proof; it does not sample orientations or use a
floating-point solver for the certified bound:

```text
python research/unrestricted/continuum_sharp.py --certify
```

The exact area expression (23), evaluated numerically for this particular
rational body, gives

\[
A(K)\approx3.14281505953916774265,
\qquad
R(K)\approx2.02648738968621645253.
\tag{27}
\]

The certified claim is the strict rational lower bound in (1); the extra
decimal digits in (27) are numerical evaluations of the exact expression.

## 6. Family optimization and the remaining obstruction

The same joined roof construction varies with b,h when the strict
inequalities above persist and M is set by (2). Minimizing its area divided
by 2M numerically gives a stationary candidate near

\[
b\approx1.0920021672677134,\qquad
h\approx1.46954842346277,
\qquad R\approx2.0264873902409755.
\tag{28}
\]

This numerical search is reproduced with `--optimize`. It is not a proof
of uniqueness, global optimality within the family, or unrestricted
optimality. It is also not the fixed rational body of Sections 1–5.

A limited symmetry-breaking check allowed independent left and right
shoulders, kept their two cross-coupled side-flush products at a common M,
and perturbed their horizontal coordinates in opposite directions. Small
perturbations tested numerically increased area. This is only local search
evidence, not a general second-variation theorem.

To identify the sharp unrestricted constant, one still needs a universal
argument placing every area-minimizing body with m(K) fixed in a controlled
contact class, or another inequality matching a lower construction. Neither
the point-product identities nor the convex joining proof supplies that
classification. In particular, a body with a different collection of
active contacts, without reflection symmetry, or outside this roof family
has not been excluded as a better extremizer.

No Lean command, Lake command, compilation, build, CI run, or kernel check
was used for this note. The exact inequalities are mathematical research
results and are not presented as compiled Lean theorems.
