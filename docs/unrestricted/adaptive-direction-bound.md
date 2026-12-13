# An adaptive quadrilateral bound below 2.224

## The statement and the classical input

For a compact convex planar body `K` with nonempty interior, let `m(K)`
be its least containing right-triangle area and set `R(K)=m(K)/A(K)`.
The argument below proves

\[
\boxed{\quad R(K)\le\frac{10000}{4497}<\frac{278}{125}=2.224.\quad}
\tag{1}
\]

Consequently the unrestricted supremum satisfies the same non-strict
rational bound. This improves the preceding `9/4` bound, but it does not
determine the sharp unrestricted constant.

The geometric input beyond the earlier cap proof is Mögling's theorem:
every convex quadrilateral has a containing right triangle of area at most
twice its own area. The theorem is credited to:

> W. Mögling, *Über ein Problem von Linderholm: Konvexen Vierecken
> umbeschriebene rechtwinklige Dreiecke*, Wissenschaftliche Zeitschrift der
> Pädagogischen Hochschule Erfurt/Mühlhausen, Mathematisch-Naturwissenschaftliche
> Reihe **27**, 7–19 (1991).

Its scope and bibliographic details are explicitly reported in the
introduction and reference 9 of C. Thäle,
[A note on a problem posed by Linderholm](https://doi.org/10.1007/s00022-025-00783-4),
*Journal of Geometry* **117**, article 1 (2026). The original Mögling proof
has not been reproduced in this note. This is an identified classical
theorem used in a hand proof, not an extra unproved hypothesis about the
body being optimized.

We also use monotonicity and the planar Minkowski inequality for mixed
area, `V(E,F)^2 >= A(E)A(F)`. All new cap inequalities and their exact
rational comparisons are proved below. No numerical optimization or
computer certificate is a premise.

## 1. An adaptive enclosure from an inscribed quadrilateral

Let `Q` be any nondegenerate convex quadrilateral contained in `K`. Translate
each side line of `Q` outward until it supports `K`, and let `P` be the
intersection of the four resulting half-planes. Then `P` is a bounded convex
polygon with at most four sides, and `K` is contained in `P`.

At every outward normal of an edge of `Q`, `P` and `K` have the same support
value. The polygon mixed-area formula therefore gives

\[
V(Q,P)=V(Q,K)\le V(K,K)=A(K).
\]

The inequality follows from monotonicity in the first mixed-area argument,
since `Q` is contained in `K`. Minkowski's inequality now gives

\[
A(Q)A(P)\le V(Q,P)^2\le A(K)^2.
\]

Applying Mögling's theorem to `P`, in the original Euclidean coordinates,
proves the useful general estimate

\[
\boxed{\quad R(K)\le\frac{2A(K)}{A(Q)}.\quad}
\tag{2}
\]

The triangle case is included if one of the four sides is redundant. One
can also obtain it by approximating a triangle from outside by quadrilaterals
and taking a limit of the containing right triangles. Their bounded areas
and a fixed interior disk bound both leg lengths, so a convergent subsequence
exists and retains containment and the right angle.

Choose a diameter of `K` and its bounding rectangle of area `B`. The diameter
endpoints and a highest and lowest point form an inscribed quadrilateral
with area exactly `B/2`. If one cap vanishes, use the resulting triangle;
the same mixed-area argument applies. Thus (2) gives

\[
R(K)\le4\frac{A(K)}B.
\tag{3}
\]

Normalize the rectangle diagonally to the unit square, as in
[the diameter-frame proof](sharp-two-cap-bound.md). Write `A=A(K)/B` for
the normalized area and `M` for the minimum of its four corner-product
maxima. That proof constructs an axis-leg containing triangle with ratio
`2M/A`. Combining it with (3),

\[
\boxed{\qquad R(K)\le\min\{4A,\ 2M/A\}\le\sqrt{8M}.\qquad}
\tag{4}
\]

The invocation of Mögling's theorem occurs before the diagonal normalization.
An arbitrary affine image of a right triangle is not asserted to be right.
Only area ratios and mixed-area comparisons are transported; the specific
axis-leg triangles in the second bound do retain their right angles.

## 2. Cap notation and two coefficient principles

A cap of height `h` has a concave top graph with endpoint value `c=1-h`,
maximum one, and area `I` above its endpoint chord. Both products `x f(x)`
and `(1-x)f(x)` have maxima at least `M`. The cap lemma from
[the preceding hand proof](sharp-two-cap-bound.md#2-the-cap-lemma) gives

\[
2I\ge h,
\qquad
2I\ge ht+k\left(\frac Mt-c\right),
\tag{5}
\]

where, when `M>max(c,1/2)`, the witnesses satisfy

\[
M\le s\le t\le1,
\qquad
k=\frac{M-s+hs^2}{M-cs}.
\tag{6}
\]

All denominators in (6) are positive. If `k >= beta M`, (5) and AM–GM give

\[
\boxed{\quad \frac{2I}{M}\ge
F_\beta(h):=2\sqrt{\beta h}-\beta(1-h).\quad}
\tag{7}
\]

This follows by expanding
`ht + beta M(M/t-c)` and using
`ht+beta M^2/t >= 2M sqrt(beta h)`.

### 2.1 Uniform coefficient bounds once M is moderately large

Put `M_0=309/500`. Each of the following rows implies

\[
M\ge M_0,\quad h\ge h_0
\quad\Longrightarrow\quad k\ge\beta M
\tag{8}
\]

whenever (6) applies:

| `h_0` | `beta` | Discriminant in the proof below |
| --- | --- | --- |
| `9/20` | `19/20` | `-34092839/40000000000` |
| `11/20` | `99/100` | `-2606976239/1000000000000` |
| `2/5` | `17/20` | `-1012319/2500000000` |
| `3/5` | `999/1000` | `-654581519/1562500000000` |

Here is a proof over the entire parameter range, rather than at finitely
many sampled points. For fixed `M,s` with `s>=M`, differentiating (6) in `h`
gives

\[
\frac{\partial k}{\partial h}
=\frac{s(s-1)(M-s)}{(M-s+hs)^2}\ge0.
\]

It therefore suffices to take `h=h_0`, `c=1-h_0`. All rows have `c<M_0`.
If `M(1+h_0)>=1`, use the exact factorization

\[
(M-cs)(k-M)=(s-M)(h_0s+M-1)\ge0.
\tag{9}
\]

Otherwise define

\[
P(z)=h_0s^2+(\beta zc-1)s+z(1-\beta z).
\]

As a polynomial in `s`, `P(M_0)` has positive leading coefficient and
the strictly negative discriminant displayed in the table. Completing
the square proves `P(M_0)>0` for every real `s`. Also

\[
P(M)-P(M_0)
=(M-M_0)[1-\beta(M+M_0-cs)]\ge0,
\]

because `M+M_0-cs <= M(1+h_0)<1` and `0<beta<=1`.
Since `P(M)=(M-cs)(k-beta M)`, this proves (8).

### 2.2 Coefficients available without a lower bound on M

Define

\[
\alpha(h)=\frac{4h}{(1+h)^2},\qquad
g(h)=\frac{(1+h)^2}{8h}.
\]

For `h>=1/3` and `0<beta<=alpha(h)`, the undivided inequality
`2I>=M F_beta(h)` holds for every `0<=M<=1`, including cases where the
second inequality in (5) is not used. For `M>0`, this is equivalent to (7).

Indeed, if `M>g(h)`, the coefficient argument in the preceding hand proof
gives `k>=alpha(h)M>=beta M`, and (7) follows. If `M<=g(h)`, use
`2I>=h` and the identities

\[
F_{\alpha(h)}(h)=\frac{h}{g(h)},
\]

\[
F_{\alpha(h)}(h)-F_\beta(h)
=(\sqrt\alpha-\sqrt\beta)
\bigl[2\sqrt h-(1-h)(\sqrt\alpha+\sqrt\beta)\bigr]\ge0.
\]

The final sign follows from `h>=1/3`, which implies
`sqrt(h)>=(1-h)sqrt(alpha)`. Thus `M F_beta(h)<=h`, proving (7) from the
baseline triangle alone.

In particular the following coefficients are available:

\[
\begin{array}{c|c}
h\ge37/100&\beta=197/250\\
h\ge9/25&\beta=389/500\\
h\ge1/3&\beta=3/4.
\end{array}
\tag{10}
\]

For the first two rows, use monotonicity of `alpha` on `[0,1]` and

\[
\alpha(37/100)=\frac{14800}{18769}>\frac{197}{250},\qquad
\alpha(9/25)=\frac{225}{289}>\frac{389}{500}.
\]

## 3. A one-variable bound for asymmetric caps

Let

\[
q(x)=x^2+2x+x^{-2},\qquad0<x\le1.
\]

Since `q''(x)=2+6/x^4>=8`, integration of this derivative bound around
`a=41/50` gives

\[
q(x)\ge q(a)+q'(a)(x-a)+4(x-a)^2
\ge q(a)-\frac{q'(a)^2}{16}.
\]

The values are rational:

\[
q(a)=\frac{15967861}{4202500},\qquad
q'(a)=\frac{21811}{1723025},
\]

and consequently

\[
\boxed{\quad q(x)\ge
\frac{180484959749163}{47501042410000}
>2+\frac{4497}{2500}.\quad}
\tag{11}
\]

The difference in the last comparison is exactly
`7599968411/9500208482000`, which is positive. This bound is a short
quadratic estimate; determining the exact minimizer of `q` is unnecessary.

## 4. Pair the caps for M at least 6181/10000

Set

\[
\mu=\frac{6181}{10000},\qquad C_0=\frac{4497}{2500}.
\]

We will prove the stronger area estimate

\[
\boxed{\qquad M\ge\mu\quad\Longrightarrow\quad
\frac{2A}{M}>C_0.\qquad}
\tag{12}
\]

The two cap heights sum to one. Reflect vertically so their heights are
`H` and `1-H`, with `1/2<=H<=1`. Notice the exact comparisons

\[
\mu-\frac{309}{500}=\frac1{10000}>0,\qquad
\mu(1+\mu)-1=\frac{14761}{100000000}>0.
\tag{13}
\]

### 4.1 M does not exceed the larger cap height

Assume `M<=H`. The taller cap has baseline `1-H<M`, and (13) implies
`M(1+H)>1`. Thus (9) gives `k>=M` for that cap and

\[
\frac{2I_H}{M}\ge2\sqrt H-(1-H).
\]

The other cap has area at least `(1-H)/2`. Therefore

\[
\frac{2A}{M}\ge
2\sqrt H+H-1+\frac{1-H}{M}.
\tag{14}
\]

For fixed `M`, the right side is concave in `H` on `[M,1]`, so its
minimum is at an endpoint. At `H=1` it equals `2`; at `H=M` it equals
`q(sqrt(M))-2`. Both exceed `C_0` by (11). This proves (12) in this case.

### 4.2 M exceeds H and H is at least 2/3

Again the taller cap satisfies `k>=M`. For the lower cap, whose height
is `c=1-H`, formula (6) gives

\[
k=1-\frac{c s(1-s)}{M-Hs}
\ge1-\frac cH
=\frac{2H-1}{H}\ge\frac cH.
\]

Here `M>H` and `s<=1` justify the denominator comparison, and the final
inequality uses `H>=2/3`. Applying (5) to the lower cap,

\[
2I_c\ge ct+\frac cH\left(\frac Mt-H\right)
\ge\frac{cM}{H},
\tag{15}
\]

because the difference from the last expression is
`c(1-t)(M/(Ht)-1)>=0`.
Combining the two caps gives

\[
\frac{2A}{M}\ge2\sqrt H+H-1+\frac{1-H}{H}
=q(\sqrt H)-2>C_0.
\]

### 4.3 The remaining heights

It remains to consider `M>H`, `1/2<=H<=2/3`. Use (7) with the
coefficient pair in the following table for the cap heights `H,1-H`:

| Interval for `H` | Taller-cap coefficient `beta` | Shorter-cap coefficient `gamma` |
| --- | --- | --- |
| `[1/2,11/20]` | `19/20` | `19/20` |
| `[11/20,3/5]` | `99/100` | `17/20` |
| `[3/5,63/100]` | `999/1000` | `197/250` |
| `[63/100,16/25]` | `1` | `389/500` |
| `[16/25,2/3]` | `1` | `3/4` |

The first three taller-cap rows and first two shorter-cap rows follow from
(8); the final three shorter-cap rows follow from (10). In the last two
taller-cap rows, `M>H>=63/100` implies `M(1+H)>1`, so (9) gives
the coefficient one directly.

It follows that

\[
\frac{2A}{M}\ge
J_{\beta,\gamma}(H):=
2\sqrt{\beta H}+2\sqrt{\gamma(1-H)}
-\beta(1-H)-\gamma H.
\tag{16}
\]

For fixed positive `beta,gamma`, this is a concave function of `H`.
It suffices to check the two endpoints of each of the five intervals.
The next table supplies rational lower bounds `a/10^6`, `b/10^6` for
the two square roots. The last column is the exact positive excess

\[
\frac{2(a+b)}{10^6}-\beta(1-H)-\gamma H-C_0.
\]

| `H` | `beta` | `gamma` | `a` | `b` | Positive excess |
| --- | --- | --- | --- | --- | --- |
| `1/2` | `19/20` | `19/20` | `689202` | `689202` | `1001/125000` |
| `11/20` | `19/20` | `19/20` | `722841` | `653834` | `91/20000` |
| `11/20` | `99/100` | `17/20` | `737902` | `618465` | `467/500000` |
| `3/5` | `99/100` | `17/20` | `770713` | `583095` | `44/15625` |
| `3/5` | `999/1000` | `197/250` | `774209` | `561426` | `7/100000` |
| `63/100` | `999/1000` | `197/250` | `793328` | `539962` | `171/100000` |
| `63/100` | `1` | `389/500` | `793725` | `536525` | `39/25000` |
| `16/25` | `1` | `389/500` | `800000` | `529225` | `173/100000` |
| `16/25` | `1` | `3/4` | `800000` | `519615` | `43/100000` |
| `2/3` | `1` | `3/4` | `816496` | `500000` | `161/187500` |

Every square-root bound is checked by the two elementary inequalities
`a^2 <= 10^12 beta H` and `b^2 <= 10^12 gamma(1-H)`; all quantities are
nonnegative. Thus the table is ten printed rational comparisons, not an
unprinted computational search or a covering mesh. Concavity establishes
the entire intervals between their endpoints.

Equations (14)–(16) exhaust all possible heights and prove (12).

## 5. Finish the universal bound

For `M>=mu`, (12) and the diameter-frame construction give

\[
R(K)\le\frac{2M}{A}<\frac4{C_0}=\frac{10000}{4497}.
\]

For `M<=mu`, use the adaptive comparison (4):

\[
R(K)\le\sqrt{8M}\le\sqrt{8\mu}<\frac{10000}{4497}.
\]

The last comparison is exact, since

\[
\left(\frac{10000}{4497}\right)^2-8\mu
=\frac{1581371}{25278761250}>0.
\]

In particular (1) holds uniformly, and

\[
\frac{10000}{4497}<\frac{278}{125},\qquad
\frac{278}{125}-\frac{10000}{4497}
=\frac{166}{562125}>0.
\]

Passing to the supremum gives `C_*<=10000/4497<2.224` without requiring
the attainment theorem. The separate pointwise strict inequality does not
by itself justify strictness of the supremum at `10000/4497`; no such
inference is made here. One could retain the positive margins in the
proof to obtain a slightly smaller explicit rational number, but that
would not address the remaining sharp-constant problem.

## Scope of the advance

The additional triangle directions enter through a containing quadrilateral
adapted to an inscribed one. The original `9/4` diameter-frame theorem is
unchanged and remains sharp under its directional restriction. The present
argument combines that frame's corner products with a distinct enclosure
selected by quadrilateral geometry.

The full unrestricted sharp constant and its extremizers remain undetermined.
The numerical cap relaxations used to choose convenient rational constants
are not proof premises. No Lean file, build, compilation, kernel replay,
external proof checker, or CI is used in this continuation.
