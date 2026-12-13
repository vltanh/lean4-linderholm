# Two exact obstructions to a direct sharp-bound argument

These are limitations of proposed proof methods. They are **not** lower
bounds for the unrestricted constant beyond the continuum witness already
recorded. In particular, the pentagon below has an explicit right-triangle
cover of area less than twice its own area.

## 1. A minimum-area rectangle does not select a sufficiently good frame

Let

\[
d=\sqrt2,\qquad b=1+d,\qquad h=\frac15,\qquad f=dh,
\]

and define the pentagon

\[
P=\operatorname{conv}\{(-1,0),(1,0),(b,h),(0,f),(-b,h)\}.
\tag{1}
\]

Its axis-aligned bounding rectangle is a globally minimum-area containing
rectangle. Nevertheless, the least containing right triangle whose legs
are parallel to those rectangle sides has area ratio

\[
\boxed{\quad\frac{4+8\sqrt2}{7}=2.1876726427\ldots\quad}.
\tag{2}
\]

Thus restricting the right triangle to the frame of a minimum-area
rectangle cannot establish a universal constant below (2). The obstruction
persists even when the rectangle is chosen globally, rather than merely
at a stationary orientation.

### 1.1 Area and the four corner products

The trapezoid below the shoulder line has area `(b+1)h`, and the top
triangle has area `b(f−h)`. Therefore

\[
A(P)=h+bf=\frac{3+d}{5}.
\tag{3}
\]

In the frame of the bounding rectangle, the four relevant product maxima
are those of

\[
(x+b)y,\quad(b-x)y,\quad(x+b)(f-y),\quad(b-x)(f-y).
\]

All four maxima equal

\[
M=2bh=(b+1)f=\frac{2+2d}{5}.
\tag{4}
\]

Here is a direct check, including edge interiors. A positive maximum of
either product over the convex polygon lies on its boundary, since the
gradient is nonzero in its positive quadrant. Reflection reduces the
check to the two products containing `x+b`.

On the right flank, parametrized by
`(x,y)=(1+dt,ht)`, `0≤t≤1`, the lower product increases to `2bh`.
The upper product is

\[
h(2+d+dt)(d-t),
\]

whose derivative is `−dh(1+2t)<0`; its maximum is `(b+1)f=2bh` at
the base vertex. On the right roof edge, parametrized by
`(x,y)=(b(1-t),h+(d-1)ht)`, the lower product is

\[
bh(2-t)(1+(d-1)t).
\]

Its derivative is
`bh(2d−3−2(d−1)t)<0`, because `2d<3`. Its maximum is again `2bh`.
The upper product is `bh(d−1)(2-t)(1-t)`, also decreasing; its
maximum is `2h<2bh`.

On the left flank the lower product is `dh t(1-t)≤dh/4`, and the
upper product decreases from `2h`. On the left roof edge the lower
product increases to `bf<2bh`, while the upper product is
`bh(d−1)t(1-t)≤h/4`. The base contributes zero to the lower product
and at most `(b+1)f` to the upper product. This proves (4).

For completeness, the point-product construction gives exactly twice
each corner maximum as the minimum containing right-triangle area with
that corner's two leg directions. If a containing triangle has intercepts
`a,c>0`, then `X/a+Y/c≤1` implies `XY≤ac/4`, so its area `ac/2` is
at least twice the product maximum. Conversely, at a product maximizer
`(α,β)`, differentiating along every segment into the convex body gives
`βX+αY≤2αβ`, which constructs an attaining triangle.

Consequently the best of the four rectangle-frame triangles has ratio

\[
\frac{2M}{A(P)}
=\frac{4(1+d)}{3+d}
=\frac{4+8d}{7}.
\]

### 1.2 The rectangle is globally minimum

An elementary fact suffices: a minimum-area rectangle containing a
polygon has a side parallel to a polygon edge. To prove it, consider an
open orientation interval with four fixed support vertices. Its width
`W(θ)` and height `H(θ)` satisfy `W''=−W` and `H''=−H`. At a
stationary orientation of their product,

\[
W'H+WH'=0,
\]

and hence

\[
(WH)''=-2WH+2W'H'
=-2WH-2\frac{H}{W}(W')^2<0.
\]

Such an orientation is a strict local maximum. Therefore a minimum
occurs at a support-vertex transition, where a side is parallel to an
edge. The rectangle area is continuous and periodic, so a minimum exists.

Up to reflection and a quarter-turn, the pentagon (1) has just three
edge directions: the horizontal base, a flank, and a roof edge. The
horizontal rectangle has area

\[
B_0=2bf=2bdh.
\]

For the flank direction use the perpendicular vectors `(d,h)` and
`(−h,d)`. The first projection has width `2bd`, between the two
shoulders. The second has width `2bh`, between the right base vertex
and the left shoulder. Division by the squared vector length gives

\[
B_{\rm flank}=\frac{4b^2dh}{d^2+h^2},\qquad
\frac{B_{\rm flank}}{B_0}
=\frac{50(1+d)}{51}>1.
\tag{5}
\]

For a roof edge set `k=f−h=(d−1)h`, and use `(b,−k)` and `(k,b)`.
Their projection widths are respectively `2b²` and `h(1+2d)`.
The first extremizers are the shoulders; the second are the left base
vertex and either the apex or the right shoulder. Thus

\[
B_{\rm roof}=\frac{2b^2h(1+2d)}{b^2+k^2},\qquad
\frac{B_{\rm roof}}{B_0}
=\frac{b(1+2d)}{d(b^2+k^2)}>1.
\tag{6}
\]

The last strict comparison is exact: numerator minus denominator is

\[
1-\frac{3d-4}{25}=\frac{29-3d}{25}>0.
\]

The stated projection extrema follow by substituting the five vertices;
all comparisons use only `1<d<3/2` and `h=1/5`. Equations (5)–(6)
cover every possible minimizing orientation. The axis-aligned rectangle
is therefore globally minimum, uniquely up to its own side directions.

### 1.3 A small tilt gives an actual ratio below two

The distinction from the unrestricted problem can also be proved exactly.
Set

\[
k=(d-1)h,\quad N=b^2+k^2,\quad D=b^2-k^2>0,
\]

and introduce perpendicular coordinates

\[
X=bx+ky+b^2-kh,\qquad Y=-kx+by+k.
\]

This map multiplies areas by `N`. The five vertices of `P` have
nonnegative `X,Y`. Its right roof edge is the supporting line

\[
2hX+DY=C,\qquad C=h\bigl(4b^2+D(2d-1)\bigr).
\]

It follows that the right triangle

\[
X\ge0,\qquad Y\ge0,\qquad 2hX+DY\le C
\tag{7}
\]

contains `P`. Its Euclidean area is `C²/(4hDN)`. Substitution gives

\[
\frac{A(T)}{A(P)}=
\frac{(109+73d)^2}
{6(18+13d)(13+8d)(3+d)}<2,
\tag{8}
\]

because

\[
12(18+13d)(13+8d)(3+d)-(109+73d)^2
=885+658d>0.
\]

Numerically (8) is about `1.922512204`. Only its exact expression and
the displayed positive difference are needed. This pentagon is thus a
counterexample to a proposed **frame-selection shortcut**, not an
improved unrestricted lower-bound construction.

## 2. Fixed positive averaging loses the thin-body directions

For an orthonormal pair `u,v` and `s>0`, write

\[
L_{u,s}(h_K)=
\frac{h_K(-u)+s h_K(-v)+h_K(u+sv)}{\sqrt{2s}}.
\]

The exact support formulation is

\[
\sqrt{m(K)}=\inf_{u,s}L_{u,s}(h_K).
\]

Let `λ` be any fixed, nonzero finite positive measure on a compact
family of nondegenerate parameters `(u,s)`. There is no positive constant
`c` for which either of the inequalities

\[
A(K)\ge c\left(\int L_{u,s}(h_K)\,d\lambda\right)^2,
\qquad
A(K)\ge c\int L_{u,s}(h_K)^2\,d\lambda
\tag{9}
\]

holds for all planar convex bodies.

Indeed, take a nonzero segment `S=[−e,e]`. Then

\[
L_{u,s}(h_S)=
\frac{|u\cdot e|+s|v\cdot e|+|(u+sv)\cdot e|}{\sqrt{2s}}>0.
\]

The first two terms cannot both vanish. Consequently both averages in
(9) are strictly positive for `S`. Replace `S` by the full-dimensional
body `S+εB`, where `B` is the unit disk. Its area tends to zero, while
its support function converges uniformly to that of `S`. Compactness
of the parameter family makes both averages converge to their strictly
positive segment values, contradicting (9).

This obstruction concerns a fixed average. It does not exclude weights,
frames, or aspect parameters selected from the particular body. A sharp
unrestricted argument must retain that geometric dependence or some
equally strong control of thin bodies.

## Verification boundary

Every assertion above has the displayed pen-and-paper proof. Exploratory
floating-point calculations suggested the pentagon, but are not premises
of (2), (5), (6), or (8). No Lean/Lake execution, build, compilation, or CI
was performed. These observations do not determine the sharp unrestricted
constant.
