# Exact optimization over a family of moving contact cages

## Result and boundary of the result

Write `m(K)` for the least area of a containing right triangle and
`R(K)=m(K)/A(K)`. The [fixed-cage theorem](extremal-stationarity.md)
held four anchor points fixed. The result here allows the two shoulders,
the flank directions, and the outer cage to move together. It optimizes
**every convex competitor in the union of those cages**, including
asymmetric competitors and competitors with smaller minimum triangle area.

Set

\[
b_0=\frac{273}{250},\qquad h_0=\frac{29391}{20000},\qquad
M_0=\frac{6903991800306783}{2168041202500000},\qquad
J=\left[\frac{109}{100},\frac{10921}{10000}\right].
\tag{1}
\]

For each `b∈J`, let `h=h(b)` be the root in `(1.46,1.48)` of

\[
2bh\bigl(h^2-(b-1)^2\bigr)
=M_0\bigl(h^2+(b-1)^2\bigr).
\tag{2}
\]

Construct the continuum roof `K_b`, its four-anchor trapezoid `P_b`, and
its five-support pentagon `Q_b` using these parameters, as specified
below. Define the moving-cage class

\[
\mathcal C=\bigcup_{b\in J}\{L:P_b\subseteq L\subseteq Q_b,
\ L\text{ is a planar convex body}\}.
\]

**Theorem.** There is a unique `b_*∈int J` such that

\[
\boxed{\quad R(L)\le R(K_{b_*})\quad(L\in\mathcal C),\qquad
R(L)=R(K_{b_*})\Longleftrightarrow L=K_{b_*}.\quad}
\tag{3}
\]

The parameter `b_*` is a real algebraic number specified uniquely by the
rational equations and isolating interval below. The optimum is strictly
better than the original rational-parameter body `K_{b_0}`. In particular
`R(K_{b_*})>2.02648738`.

This is **not** an unrestricted sharp theorem. The union `𝒞` still fixes
the two base anchors, couples the two shoulder positions by reflection,
and fixes the common flank-triangle area. An arbitrary unrestricted
maximizer has not been reduced to `𝒞`.

The main new inequality is the elementary second-variation bound

\[
\boxed{\qquad \frac{d^2}{db^2}A(K_b)>\frac72\qquad(b\in J).\qquad}
\tag{4}
\]

The proof uses derivatives, exact polygonal areas, and rational bounds.
No numerical quadrature, optimization, or external computation is a
premise. All finite decimal endpoints below are rational numbers.

## 1. The moving family

Put `d=b−1`, `B=b+1`, and `r=d/h`. Equation (2) has exactly one root in
`(1.46,1.48)`: its left side minus its right side has opposite signs at
those endpoints and has positive `h` derivative throughout that interval.
Implicit differentiation therefore makes `h(b)` smooth.

Let

\[
\mathcal M(b,h)=\frac{2bh(h^2-d^2)}{h^2+d^2},\qquad
\eta=h'=-\frac{\mathcal M_b}{\mathcal M_h},\qquad
\zeta=h''=-\frac{\mathcal M_{bb}+2\mathcal M_{bh}\eta+
\mathcal M_{hh}\eta^2}{\mathcal M_h}.
\tag{5}
\]

Section 4 gives `−1.2<η<−0.9`, so `h` is strictly decreasing. The endpoint
root brackets in Section 6 therefore imply, uniformly on `J`,

\[
1.4693<h(b)<1.4718.
\tag{6}
\]

The central curve is independent of `b`. Let `f(x)>1` be the positive
branch of

\[
(x^2+f(x)^2-1)^2+8M_0f(x)-4M_0^2=0\qquad(0\le x\le1).
\tag{7}
\]

It is strictly concave. Put

\[
H(t)=\frac{M_0(1+t^2)}{B-ht}-t,
\qquad x_p(t)=H_t(t),\qquad y_p(t)=H(t)-tH_t(t).
\tag{8}
\]

Let `t_s` be the smaller positive root of

\[
P(t)=(M_0+hB)t^2+(h^2-B^2)t+M_0-hB=0.
\tag{9}
\]

Define

\[
P_b=\operatorname{conv}\{(-1,0),(1,0),(-b,h),(b,h)\},
\]

\[
Q_b=\{y\ge0,\ |x|\le1+ry,\ y+t_s|x|\le H(t_s)\},
\tag{10}
\]

and

\[
K_b=\operatorname{conv}\left(P_b\cup
\{(\pm x,f(x)):0\le x\le1\}\cup
\{(\pm x_p(t),y_p(t)):0\le t\le t_s\}\right).
\tag{11}
\]

The same construction as in the
[continuum hand proof](continuum-sharp-candidate.md) gives a central arc,
a common-tangent segment, a parabolic arc, and a tangent segment joining
the parabola to the shoulder. Use the contact notation

\[
x_c,\quad y_c=f(x_c),\quad t_c=-f'(x_c),\quad
x_j=H_t(t_c),\quad x_s=H_t(t_s),\quad y_s=H(t_s)-t_sx_s.
\]

The common tangent is specified by

\[
f(x_c)+t_cx_c=H(t_c).
\tag{12}
\]

Uniformly on `J`,

\[
0<x_c<0.3<x_s<0.362,\qquad
0<t_c<t_s<r<0.1,\qquad x_c<x_j<x_s.
\tag{13}
\]

Section 6 verifies the contact geometry and gives a uniform version of
the all-orientation and fixed-cage proofs. In particular,

\[
m(K_b)=m(Q_b)=2M_0,
\quad
R(L)\le R(K_b)\quad(P_b\subseteq L\subseteq Q_b),
\tag{14}
\]

with equality in the ratio comparison exactly when `L=K_b`.

Thus (3) reduces to minimizing `A(b):=A(K_b)` on `J`. The remaining
sections carry out this minimization exactly.

## 2. First derivatives without differentiating the join locations

For the moment regard `b,h,M` as independent parameters and write
`𝒜(b,h,M)` for the roof area in the contact regime (13). The subscripts
in this section denote partial derivatives at fixed `M`. Put

\[
L_c=x_j-x_c,\qquad L_s=b-x_s,\qquad
W(t)=\frac{M(1+t^2)}{(B-ht)^2},\qquad C=B^2+h^2.
\]

The envelope identities are

\[
H_b=-W,\qquad H_h=tW,\qquad
H_{tt}=\frac{2MC}{(B-ht)^3}.
\tag{15}
\]

Define the following rational primitives, with `u=B−ht`:

\[
\begin{aligned}
J_0(t)&=\frac{2M^2C}{h^3}
\left(\frac{C}{4u^4}-\frac{2B}{3u^3}+\frac1{2u^2}\right),\\
J_1(t)&=\frac{2M^2C}{h^4}
\left(\frac{BC}{4u^4}-\frac{C+2B^2}{3u^3}
+\frac{3B}{2u^2}-\frac1u\right).
\end{aligned}
\tag{16}
\]

Direct differentiation gives `J₀′=WH_tt` and `J₁′=tWH_tt`. The exact
area derivatives are

\[
\boxed{\begin{aligned}
\mathcal A_b
&=h-L_cW(t_c)-2[J_0(t_s)-J_0(t_c)]
+L_s[t_s-W(t_s)],\\
\mathcal A_h
&=-d+L_ct_cW(t_c)+2[J_1(t_s)-J_1(t_c)]
+L_s[1+t_sW(t_s)].
\end{aligned}}
\tag{17}
\]

Here is why no unknown join derivatives remain. On the parabolic arc,
the derivative of its upper graph at fixed horizontal position is the
partial derivative of `H` at its supporting slope. On a common-tangent
segment, that derivative interpolates linearly between its two endpoint
support derivatives. Its integral is therefore its horizontal length
times their mean. The same statement applies to the shoulder segment.
At every moving internal endpoint the neighboring graph values agree,
so the moving-endpoint terms cancel.

Finally, the upper half-area has endpoint value `h`, while the two
triangles below the flanks have total area `dh`. Differentiating
`2∫₀ᵇg(x)dx−dh` supplies the remaining terms `h` and `−d` in (17).
This proves the formulas directly from the graph areas.

Along the actual curve (2),

\[
\boxed{\qquad A'(b)=\mathcal A_b+\eta\mathcal A_h
=\mathcal A_b-\frac{\mathcal M_b}{\mathcal M_h}\mathcal A_h.\qquad}
\tag{18}
\]

Everything in (18) is algebraic: the central area integral has disappeared.

## 3. A second-variation identity for a tangent bridge

The following identity is useful independently of the present family.
Suppose two concave graph pieces have upper support functions `C(t,b)`
and `D(t,b)`. At their common tangent,

\[
C(t,b)=D(t,b),\qquad x_C=C_t<x_D=D_t,\qquad L=x_D-x_C>0.
\]

The intervening segment is `g(x,b)=C(t,b)−tx`. Subscripts below denote
partial derivatives at fixed `t`, and put `Δ=D_b−C_b`. Then

\[
\boxed{
2\int_{x_C}^{x_D}g_{bb}\,dx
=L(C_{bb}+D_{bb})-2(C_{bt}+D_{bt})\Delta
+\frac{C_{tt}+D_{tt}}{L}\Delta^2.
}
\tag{19}
\]

To prove it, differentiating `C=D` gives `t_b=−Δ/L`. If
`λ=(x−x_C)/L`, differentiation at fixed `x` gives

\[
g_b=(1-\lambda)C_b+\lambda D_b.
\]

Differentiate again, use
`(x_C)_b=C_{bt}+C_{tt}t_b` and
`L_b=D_{bt}−C_{bt}+(D_{tt}−C_{tt})t_b`, and integrate over
`0≤λ≤1`. The integrals of `1−λ` and `λ` are both `1/2`; substitution
gives (19). No assertion about convexity of the area functional is used.

For a single curved envelope `g(x,b)=H(t,b)−tx`, with `H_t=x`, one also
has

\[
g_{bb}=H_{bb}-\frac{H_{bt}^2}{H_{tt}},\qquad dx=H_{tt}\,dt.
\tag{20}
\]

## 4. A hand proof of strict convexity

We prove a slightly broader statement. Assume

\[
1.09\le b\le1.10,\quad1.46\le h\le1.48,\quad
3.18\le M\le3.19,
\]

\[
\mathcal M(b,h)=M,\qquad0<t_c<t_s<0.07,
\qquad0<x_c<x_j<x_s<0.4,
\tag{21}
\]

with the same contact topology. These conditions hold throughout `J`.

### Elementary derivative bounds

Write `S=h²+d²` and `q=(h²−d²)/S`. The derivatives needed in (5) are

\[
\begin{aligned}
\mathcal M_b&=2hq-\frac{8bh^3d}{S^2},\\
\mathcal M_h&=2bq+\frac{8bh^2d^2}{S^2},\\
\mathcal M_{bb}&=-\frac{16dh^3}{S^2}
-\frac{8bh^3(h^2-3d^2)}{S^3},\\
\mathcal M_{bh}&=2q+\frac{8h^2d^2}{S^2}
-\frac{8bdh^2}{S^2}+\frac{16bdh^2(h^2-d^2)}{S^3},\\
\mathcal M_{hh}&=\frac{8bhd^2(3d^2-h^2)}{S^3}.
\end{aligned}
\tag{22}
\]

Substitution of the rational intervals in (21) yields

| Quantity | Strict lower bound | Strict upper bound |
|---|---:|---:|
| `𝓜_b` | 2.19 | 2.52 |
| `𝓜_h` | 2.13 | 2.29 |
| `𝓜_bb` | −7.45 | −6.27 |
| `𝓜_bh` | 2.20 | 2.60 |
| `𝓜_hh` | −0.029 | −0.020 |

Using (5), these bounds give

\[
-1.2<\eta<-0.9,\qquad4<\zeta<8.
\tag{23}
\]

In this section `H_b` means differentiation along the curve `h=h(b)`
with `M` fixed. In particular

\[
H_b=-\frac{M(1+t^2)(1-\eta t)}{(B-ht)^2},
\]

\[
H_{bb}=\frac{2M(1+t^2)(1-\eta t)^2}{(B-ht)^3}
+\frac{M(1+t^2)\zeta t}{(B-ht)^2}>0.
\tag{24}
\]

For `0≤t≤0.07`, elementary substitution gives

\[
\frac{18}{25}<|H_b|<\frac9{10},\qquad
-\frac52<H_{bt}<0,\qquad H_{tt}>\frac{22}{5}.
\tag{25}
\]

For example `B−ht≥2.09−1.48(0.07)>0`, and

\[
|H_{bt}|\le M\left[
\frac{2t(1+1.2t)+1.2(1+t^2)}{(B-ht)^2}
+\frac{2h(1+t^2)(1+1.2t)}{(B-ht)^3}\right]<\frac52.
\]

The central support function `C(t)=max_x[f(x)+tx]` is independent of
`b`, and has `C_tt=1/(−f″)>5` at the common tangent. To verify the
last inequality directly on `0≤x≤0.4`, use

\[
1.5<f(x)<1.53,\quad q_c=x^2+f(x)^2-1,\quad
D=fq_c+2M,
\]

\[
-f''=\frac{q_c(1+(f')^2)}D+\frac{8M^2x^2}{D^3}.
\]

Here `q_c≤1.5009`, `D≥8.235`, and `|f′|<0.073`. Hence

\[
-f''<
\frac{1.5009(1+0.073^2)}{1.5(1.5009)+6.36}
+\frac{8(3.19)^2(0.4)^2}{8.235^3}<\frac15.
\tag{26}
\]

### Add the four contributions

On the central arc the graph is fixed, so `g_bb=0`.
For the first bridge apply (19) to `C(t)` and `H(t,b)`. Since
`L_c<0.4`, (24)–(26) give

\[
2\int_{x_c}^{x_j}g_{bb}\,dx
>\frac{(5+22/5)(18/25)^2}{2/5}
-2\left(\frac52\right)\left(\frac9{10}\right)
=\frac{9603}{1250}.
\tag{27}
\]

On the parabolic arc, (20) and `H_bb>0` give

\[
2\int_{x_j}^{x_s}g_{bb}\,dx
\ge-2\left(\frac52\right)^2(t_s-t_c)>-\frac78.
\tag{28}
\]

For the shoulder bridge use `C=H`, `D=h+bt`, so
`D_bb=ζ`, `D_bt=1`, and `D_tt=0`. Completing a square in (19) gives

\[
2\int_{x_s}^{b}g_{bb}\,dx
\ge L_s\left[H_{bb}+\zeta-
\frac{(H_{bt}+1)^2}{H_{tt}}\right]
>L_s\left(4-\frac{(3/2)^2}{22/5}\right)>0.
\tag{29}
\]

Finally,

\[
A(b)=2\int_0^b g(x,b)\,dx-(b-1)h(b)
\]

and `g_b(b,b)=η+t_s`, since the graph slope at the shoulder is `−t_s`.
Differentiating twice, the internal endpoint terms cancel, giving

\[
A''(b)=2\int_0^b g_{bb}(x,b)\,dx
+2(\eta+t_s)-d\zeta.
\tag{30}
\]

The last two terms exceed `−2.4−0.1(8)=−16/5`. Combining (27)–(30),

\[
A''(b)>
\frac{9603}{1250}-\frac78-\frac{16}{5}
=\frac{18037}{5000}>\frac72.
\]

This proves (4), using only the displayed rational inequalities.

## 5. Existence, uniqueness, and an exact specification of the optimum

At two interior points of `J` that isolate the optimizer, and at `b₀`,
the following intervals suffice to evaluate the algebraic derivative (18). Each pair of numbers
in a cell is a strict lower and upper bound, except the exact value `h₀`.

| `b` | `h` | `x_c` | `t_s` |
|---|---|---|---|
| 1.09199 | (1.46956078441566336820, 1.46956078441566336821) | (0.225191533182, 0.225191533183) | (0.05976402001938, 0.05976402001939) |
| 1.092 | 1.46955 | (0.228258796653, 0.228258796654) | (0.05976636377793, 0.05976636377794) |
| 1.09201 | (1.46953921612763876705, 1.46953921612763876706) | (0.231438876726, 0.231438876727) | (0.05976870678718, 0.05976870678719) |

The `h` brackets follow from opposite signs in (2). The `t_s` brackets
follow from signs `+,−` in (9). For the `x_c` brackets, substitute the
unique positive root `y=f(x)` of (7) into

\[
E(x)=y+t(x)x-H(t(x)),\qquad
t(x)=\frac{x(x^2+y^2-1)}{y(x^2+y^2-1)+2M_0}.
\tag{31}
\]

Its signs are `+,−` at the tabulated endpoints. The monotonicity proved
in Section 6 identifies the required root. Positive denominators and
(7) allow all these signs to be checked by rational root bracketing;
no trigonometric calculation is needed.

Here are explicit brackets for every central root needed for those
endpoint substitutions, and for the join and truncation checks in Section 6.
Substitution into (7) gives signs `−,+` at each pair of height endpoints.

| `x` | Strict lower bound for `f(x)` | Strict upper bound |
|---|---:|---:|
| 0.3 | 1.5164264616640493831692 | 1.5164264616640493831693 |
| 0.4 | 1.5106049078182078928036 | 1.5106049078182078928037 |
| 0.225191533182 | 1.5196202739332380813667 | 1.5196202739332380813668 |
| 0.225191533183 | 1.5196202739332017763409 | 1.5196202739332017763410 |
| 0.228258796653 | 1.5195081247844966609396 | 1.5195081247844966609397 |
| 0.228258796654 | 1.5195081247844598393005 | 1.5195081247844598393006 |
| 0.231438876726 | 1.5193901761389116831039 | 1.5193901761389116831040 |
| 0.231438876727 | 1.5193901761388743249128 | 1.5193901761388743249129 |

Substitution of these brackets into the rational expressions (16)–(18)
gives

| `b` | Strict lower bound for `A′(b)` | Strict upper bound |
|---|---:|---:|
| 1.09199 | −0.005347620 | −0.005347619 |
| 1.092 | −0.000885592 | −0.000885591 |
| 1.09201 | 0.003753085 | 0.003753087 |

The intermediate value theorem and strict increase of `A′` now give a
unique zero `b_*∈int J`. Strict convexity makes it the unique minimum of
`A` on all of `J`. Since `A′(b₀)<0`, the minimum is strictly smaller than
`A(b₀)`.

An exact specification of the optimizer is therefore: take the unique
solution on the branches (2), (7), (9), (12), with `b∈J`, of

\[
\boxed{\qquad
\mathcal M_h\mathcal A_b-\mathcal M_b\mathcal A_h=0,
\qquad}
\tag{32}
\]

using (17) and (22). These are rational equations with rational
coefficients and branch inequalities. All involved functions are
algebraic. The derivative is not identically zero, by (4), so its
isolated zero `b_*` is algebraic. The same holds for `h_*` and the
contact coordinates.

For orientation only, numerical evaluation gives

\[
b_*\approx1.09200194006085,\qquad
h_*\approx1.46954790782066,\qquad
R(K_{b_*})\approx2.0264873902408.
\]

These decimal estimates are not used in the existence, uniqueness, or
optimality proof, and are not a certified decimal evaluation of the
sharp unrestricted constant. The area still contains the central
quartic integral; no algebraicity claim is made for the ratio itself.

Finally, combine the unique minimum of `A(b)` with (14). For any
`L∈𝒞`, select a cage parameter `b`. Then

\[
R(L)\le R(K_b)=\frac{2M_0}{A(b)}
\le\frac{2M_0}{A(b_*)}.
\]

Equality forces `b=b_*` and then `L=K_{b_*}`. This proves (3).

## 6. Uniform geometric and fixed-cage details

This section records the parameter checks needed for (13)–(14), so that
moving the anchors is not hidden in an appeal to the old single-parameter
example.

### 6.1 The joins persist throughout the larger interval

The endpoint root brackets are:

| `b` | Strict bracket for `h` | Strict bracket for `t_s` |
|---|---|---|
| 1.09 | (1.47171770090245224436, 1.47171770090245224437) | (0.05928260685001, 0.05928260685002) |
| 1.0921 | (1.46944218572422965384, 1.46944218572422965385) | (0.05978976016363, 0.05978976016364) |

They follow by opposite signs in (2) and (9), respectively. The positive
`h` derivative in (2), and `η<0`, give (6).

First use only the broad brackets `0.05<t_s<0.07`. They follow from
`P(0.05)>0.0100` and `P(0.07)<−0.0098`, uniformly on (6).
Differentiating (9) along (2) gives

\[
\frac{dt_s}{db}=-\frac{
(t_s^2-1)(\eta B+h)+2t_s(h\eta-B)}
{2(M_0+hB)t_s+h^2-B^2}.
\tag{33}
\]

Substituting `b∈J`, (6), and `0.05<t_s<0.07` into (22), (24),
(25), and (33) gives the following rational bounds:

\[
\begin{gathered}
-1.10<\eta<-1.06,\qquad 0.14<t_s'<0.35,\\
-2.31<H_{bt}(t_s)<-2.12,\qquad
5.05<H_{tt}(t_s)<5.32.
\end{gathered}
\]

Consequently

\[
x_s'=H_{bt}(t_s)+H_{tt}(t_s)t_s'
<-2.12+5.32(0.35)<0.
\tag{34}
\]

Thus `t_s` increases and `x_s` decreases. Evaluation at the two endpoints
now gives the uniform bounds

\[
0.05928<t_s<0.05980<0.06,\qquad
0.35904<x_s<0.36106<0.362.
\tag{35}
\]

The quantity `−f′(x_s)−t_s` decreases with `b`: the first term decreases
because `−f″>0` and `x_s′<0`, while `t_s′>0`. At the right endpoint,

\[
0.3590475<x_s<0.3590476,\qquad
1.513210659016<f(x_s)<1.513210664999,
\]

\[
-f'(x_s)>0.059817566674>0.0597898>t_s.
\tag{36}
\]

These inequalities follow from (8), (9), and substitution in the monotone
quartic (7). Therefore `−f′(x_s)>t_s` throughout `J`.

The curvature estimates are uniformly

\[
-f''<0.191,\qquad -p''>0.192
\quad\text{on }[0,x_s],\text{ including the backward parabolic extension}.
\tag{37}
\]

For the central bound use `q_c≤0.362²+1.53²−1=1.471944`,
`D≥1.51(1.51²−1)+6.36=8.292951`, and `|f′|<0.0643`. Substitution
in the displayed formula for `−f″` gives the rational upper bound

\[
\frac{1.471944(1+0.0643^2)}{1.51(1.471944)+6.36}
+\frac{8(3.19)^2(0.362)^2}{8.292951^3}<0.191.
\]

For the outer bound use

\[
-p''\ge
\frac{(2.09-1.472\cdot0.06)^3}
{2(3.185)(2.0921^2+1.472^2)}>0.192.
\]

This latter estimate also applies to the extended parabolic graph before
`x_p(0)`: there its supporting parameter is negative and `B−ht` is larger.

Let `C(t)=max_x[f(x)+tx]`. Equations (36)–(37) imply
`C″>H″` and `C′(t_s)<H′(t_s)`. Hence `C−H` is strictly decreasing
on `[0,t_s]`. At `t=0` its smallest value over `J` occurs at `b=1.09`,
because `H(0)=M₀/(b+1)` decreases with `b`. At that endpoint,

\[
C(0)-H(0)>0.0000087.
\tag{38}
\]

For `x=0.3`, let `t=-f′(0.3)<0.05<t_s`. The expression
`E(0.3)` from (31) increases with `b`, because `H_b(t)<0`. At the right
endpoint it satisfies

\[
E(0.3)<-0.0000374.
\tag{39}
\]

The quartic root bracket at `x=0.3` is printed in Section 5; (38) can
also be checked by squaring the positive sides of
`sqrt(2M₀)−1>M₀/2.09+0.0000087`. Thus the common tangent exists uniquely
with `0<x_c<0.3`, and there `x_c=C′(t_c)<H′(t_c)=x_j<x_s`.

The same curvature comparison puts every unused graph portion below
its indicated tangent segment. In particular `D(x)=p(x)−f(x)` has
`D″<0` and `D′(x_s)>0`, so `D′>0` before `x_s`. Since `D(x_c)<0`,
the entire initial parabolic graph before `x_c` lies below the central
curve; between the contact points it lies below their common tangent.
This also proves that extending the parabolic generating graph backward
to `x=0` adds no new points to the convex hull.

### 6.2 A simpler proof covering the negative orientation chart

The two charts and central-envelope argument from Sections 2–3 of the
[continuum proof](continuum-sharp-candidate.md) still apply. Here the
negative part of its second chart has a cleaner uniform proof.

Write that chart as `U=(-1,-s)`, `V=(s,-1)`, `0≤s≤1`. For
`0≤s≤t_s`, take the right shoulder as `p`, the reflected parabolic point
`q=(-x_p(s),y_p(s))`, and the left base anchor `z=(-1,0)`. The two
nonnegative unnormalized coordinates are

\[
X=B+hs,\qquad Y=H(s)-s.
\]

The exact identity

\[
H(s)-H(-s)=2s\left[
\frac{M_0h(1+s^2)}{B^2-h^2s^2}-1\right]\ge0
\tag{40}
\]

holds because `M₀h−B²>0.302` throughout the parameter rectangle and
`B>hs`. Since `H(-s)=M₀(1+s²)/(B+hs)+s`, it follows that

\[
XY\ge M_0(1+s^2).
\]

At `s=t_s`, the shoulder tangent satisfies `H(t_s)=h+bt_s`. Thus the
same bound holds with `q` replaced by the left shoulder. For
`t_s≤s≤c=0.71`, use the two shoulders and the left base anchor; the
product is `(B+hs)(h+ds)`. After subtracting `M₀(1+s²)`, this is a
concave quadratic. Its left endpoint was just covered, and its value at
`c` is uniformly greater than `0.0141`.

For `c≤s≤1`, use the two shoulders and the base midpoint. The product
is `(b+hs)(h+bs)`, again giving a concave quadratic after subtraction.
At `s=1` the excess exceeds `0.1811`. At `s=c`, its derivative along
the fixed-`M₀` curve is

\[
(1+c\eta)(h+bc)+(b+hc)(\eta+c)<-0.21.
\]

Therefore its minimum over `J` occurs at the right endpoint, where its
value exceeds `0.00391314`. This proves the lower bound in the entire
negative chart without an angle mesh or a fixed interior witness.

For the remaining chart pieces the original concave quadratics have
endpoint signs following from

\[
\begin{gathered}
b(h+B)-M_0>0.6951,\qquad h+B-M_0>0.3748,\\
h^2<b^2+1,\qquad 1.43<h-d/3,\qquad t_s<r.
\end{gathered}
\]

For example the possibly small endpoint at `r` factors as

\[
\frac{2h(h^2+b^2-1)}{h^2+d^2}-M_0
=\frac{2hd(b^2+1-h^2)}{h^2+d^2}>0.0026.
\tag{41}
\]

The central quartic identity and the outer envelope identity are unchanged.
The same point-product argument therefore covers every containing right
triangle and gives the lower bound `2M₀`. The isosceles right triangle
with vertices `(0,−1)` and `(±sqrt(2M₀),sqrt(2M₀)−1)` contains `K_b`,
as in the continuum proof. Hence `m(K_b)=2M₀` throughout the larger `J`.

### 6.3 The fixed-cage comparison is uniform

The proof in Sections 1–5 of
[extremal-stationarity.md](extremal-stationarity.md) works with variable
`b,h` once its scalar inequalities are retained. Here are bounds for
every parameter-dependent sign in that proof. Increase the truncation
point to `X=0.4`, use
`P_μ` for (9) with `M₀` replaced by `μ`, and use `x_μ`, `p_μ`,
`G_μ`, and `f_μ` as defined there.

| Quantity | Uniform bound sufficient for the proof |
|---|---|
| `r` | `0.0611<r<0.0627<0.1` |
| `G_{M₀}(1,h)` | `>1.239` |
| `P_{3.1}(0)` | `>0.0208` |
| `P_{M₀}(r)` | `=−2d(b²+1−h²)/h<−0.0026` |
| `x_{M₀}(t_s)` | `<0.362<X` by (35) |
| `x_{3.1}(0), x_{M₀}(0)` | `0<x_{3.1}(0)<x_{M₀}(0)<0.073` |
| `h−B/5−h/100` | `>1.0361` |
| `x_{M₀}(−0.1)` | `<−0.3387` |
| `x_{3.1}(0.1)` | `>0.5342>X` |
| `h−f_{M₀}(X)+(b−X)(−f_{M₀}'(X))` | `>0.00525` |
| `1.01/(B−0.1h)` | `<0.520<0.6` |
| `κM₀`, where `κ=0.6(b+X)` | `<2.851` |
| `Bh` | `>3.0708` |
| `6.2/(Bh)` | `<2.019<2.02` |
| `s=2bh/(h²−d²)` | `<1.495<2` |
| `h−sd` | `>1.331>0.8` |
| `(d+sh)/10` | `<0.230<0.8` |

For the central root and speed estimates at the larger `X=0.4`, use
`1.4<f_μ<1.53`, `0.96<q<1.5009`, and
`7.544<D<8.666377`. Then the same derivative formulas give
`0.36<∂_μf_μ<0.6` and `∂_μ(−f_μ′)<0.1`. Consequently the displayed
positive tangent surplus has negative `μ` derivative and truncates the
central generators to `|x|≤X`. The parabolic truncation follows from
`x_μ(t_s(μ))≤x_{M₀}(t_s)<0.362<X`; its speed remains below `0.6`.

The old comparison `M₀/B<1.5227` is not used and need not hold in this
larger interval. The last paragraph of Section 6.1 instead shows directly
that the extended parabolic generators before `x_p(0)` are already in
`K_b`. After `x_s` they are below the shoulder tangent. Thus the endpoint
auxiliary hull `K_{b,M₀}` is still exactly `K_b`, as required.

For clarity, the resulting comparison is as follows. If
`P_b⊆L⊆Q_b` and `m(L)=2μ`, then `μ≤M₀`, since the same flank triangle
contains `Q_b`. For `3.1≤μ≤M₀`, the support-functional argument forces
the auxiliary roof `K_{b,μ}` inside `L`, and the truncated-generator
estimate gives

\[
A(K_b)-A(K_{b,\mu})\le\kappa(M_0-\mu),
\qquad \kappa M_0<Bh\le A(K_b).
\]

Therefore `μ<M₀` implies strictly

\[
R(L)\le\frac{2\mu}{A(K_b)-\kappa(M_0-\mu)}
<\frac{2M_0}{A(K_b)}.
\]

If `μ≤3.1`, the fixed trapezoid gives `R(L)<2.02`, whereas
`A(K_b)≤A(Q_b)=Bh+b²t_s<3.151` and `2M₀>6.368` imply
`R(K_b)>2.02`. Finally `μ=M₀` forces `K_b⊆L`; equality of ratios
forces equality of areas and then of convex bodies. This proves the
uniform fixed-cage statement (14).

## 7. What remains for the unrestricted problem

The theorem optimizes a union of moving cages exactly; the dependence on
`b` is not a numerical search. Its chief mechanism is the positive
second variation of a short common-tangent bridge, which dominates the
possible negative contributions from the curved arc and moving flanks.

Three restrictions remain: the common value `M₀`, the symmetric coupling
of the two shoulders, and the placement between the corresponding four
anchors and five support lines. None follows from the known necessary
conditions for unrestricted maximizers. In particular the theorem does
not justify imposing reflection symmetry on an arbitrary body.

For future work, (17) also eliminates the central integral from one
stationarity equation for the full two-parameter family: every interior
critical point of `2𝓜(b,h)/𝒜(b,h,𝓜(b,h))` must satisfy (32). The second
stationarity equation still involves the central area integral, and a
global reduction to this roof topology is still missing.

This continuation changes no Lean source and makes no build, compilation,
kernel-verification, Palomar-acceptance, or independent peer-review claim.
