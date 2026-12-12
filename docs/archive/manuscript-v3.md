---
title: "Right-triangle enclosures of planar bodies of constant width"
subtitle: "Both sharp enclosure constants and their unique extremal constant-width body"
date: "12 December 2026"
author: "Working mathematical manuscript"
geometry: "margin=24mm"
fontsize: 11pt
colorlinks: true
toc: false
---

# Results and scope

For a planar convex body $K$, write $A(K)$ for its area. Define

$$
\begin{aligned}
C_{\mathrm{rt}}&=\sup_K\inf_{T\supseteq K,\ T\text{ right}}\frac{A(T)}{A(K)},\\
C_{\mathrm{iso}}&=\sup_K\inf_{T\supseteq K,\ T\text{ right isosceles}}\frac{A(T)}{A(K)}.
\end{aligned}
$$

where both suprema range over all planar convex bodies of constant width.

**Theorem 1 (sharp unrestricted right-triangle theorem).** Every planar convex body $K$ of positive constant width is contained in a right triangle $T$ satisfying

$$
\boxed{A(T)\le C_{\mathrm{rt}}A(K),\qquad
C_{\mathrm{rt}}=1.87596216939762040335\ldots.}
$$

This constant is best possible. Equality in the minimum enclosure ratio holds exactly for regular Reuleaux heptagons, up to similarity. No symmetry, smoothness, finite-arc, or finite-contact assumption is made. The proof combines analytic local rigidity with a finite computer-checked rational certificate for the remaining global parameter range.

**Theorem 2 (sharp unrestricted isosceles theorem).** Every planar convex body of positive constant width is contained in an isosceles right triangle satisfying

$$
\boxed{A(T)\le C_{\mathrm{iso}}A(K),\qquad
C_{\mathrm{iso}}=1.8841974735258338\ldots.}
$$

This constant is best possible. The bodies whose minimum enclosure ratio attains it are exactly the regular Reuleaux heptagons, up to similarity. There is no smoothness, symmetry, finite-arc, or finite-contact assumption.

**Theorem 3.** The regular Reuleaux heptagon has exact minimum isosceles-right enclosure ratio

$$
C_{7,\mathrm{iso}}=1.8841974735258338\ldots.
$$

Its exact minimum among all containing right triangles, allowing arbitrary leg lengths, is

$$
C_{7,\mathrm{rt}}=1.87596216939762040335\ldots.
$$

Consequently,

$$
\boxed{C_{\mathrm{rt}}=C_{7,\mathrm{rt}}=1.87596216939762040335\ldots.}
$$

and

$$
\boxed{C_{\mathrm{iso}}=C_{7,\mathrm{iso}}=1.8841974735258338\ldots.}
$$

In particular, $C_{\mathrm{rt}}<C_{\mathrm{iso}}$. Allowing unequal legs strictly improves the best possible universal constant. Both sharp constants and all their equality cases are determined.

**Theorem 4 (sharp symmetric extremizers).** Restrict the two suprema to bodies invariant under rotation through $2\pi/7$ and reflection in a line through their rotation center. Then

$$
C_{\mathrm{rt}}^{D_7}=C_{7,\mathrm{rt}},\qquad
C_{\mathrm{iso}}^{D_7}=C_{7,\mathrm{iso}}.
$$

For each problem, equality holds exactly for regular Reuleaux heptagons, up to similarity. This is a global theorem over the entire symmetry class: no assumption of polygonality, finite arc count, or small perturbation is made.

**Theorem 5 (quantitative full-body right-triangle rigidity).** For a width-one body, let $r_7$ be its seventh centered-curvature Fourier coefficient. If $2/\pi-|r_7|\le1/160$, then its minimum arbitrary-right-triangle enclosure ratio is at most $C_{7,\mathrm{rt}}$, with equality only for a congruent regular Reuleaux heptagon. This local theorem applies to arbitrary measurable curvature densities and is proved analytically.


The earlier draft proved $48(3+2\sqrt2)/(47\pi)=1.8947192933\ldots$ for isosceles right triangles. The Fourier argument first gives the intermediate isosceles estimate $C_{\mathrm{I}}=1.8853762433\ldots$ and uses variation of the acute angles to obtain the intermediate arbitrary-right bound $C_*=1.8832290166451943\ldots$. The later global proximity, rigidity, and exact certificate arguments prove the sharp Theorems 1 and 2. The verified published comparison is Christoph Thäle's $2.07016\ldots$ constant-width estimate [1]. No claim is made here for every planar convex body without the constant-width assumption.

## Constants for the intermediate bounds

The following definitions specify the upper bounds without numerical optimization:

$$
\begin{gathered}
s=\sqrt2,\quad b=\frac{1+s}{2},\quad L=b+1,\quad
\beta=1+\frac1s=sb,\quad E_* =\frac{2+s}{8},\\
B=\left(\frac{4552417071303563}{7083376759800000}\right)^2,
\qquad
a=\frac{\pi E_*}{448}+\frac{9\pi B}{2240},
\qquad \eta=\frac{\pi(s-1)}8,\\
m=\frac{38\sqrt{95}-185}{105},\qquad
\alpha_0=\frac{\pi}{12m},\qquad
\kappa=\frac{110}{7m}\left(1-\frac1s\right),
\qquad \gamma=\frac{\kappa s}{2L}.
\end{gathered}
$$

Let $j_*>0$ be the unique positive solution of

$$
\gamma j_*^2+j_* =\frac1{6m},
\qquad
j_* =\frac{1/(3m)}{1+\sqrt{1+2\gamma/(3m)}}.
$$

Set

$$
z_* =\frac{j_*^2}{2L},\qquad
\boxed{C_* =\frac{(b-z_*)^2}
{\displaystyle\pi/4-a-1/(60\pi)-\eta s z_*}.}
$$

For the intermediate isosceles estimate, put

$$
G_* =\frac{2+s}{2640},\qquad
\boxed{C_{\mathrm{I}}=
\frac{(\beta-G_*)^2}
{\displaystyle2\bigl(\pi/4-a-1/(60\pi)-\eta G_*\bigr)}.}
$$



## Exact sharp isosceles constant

For the sharp isosceles constant, let

$$
\ell=\frac\pi{14},\qquad
d_7=\frac{\sqrt{2+4\sin^2(\ell/2)-4\sqrt2\sin\ell\sin(\ell/2)}}{2\cos\ell}.
$$

Then

$$
\boxed{C_{\mathrm{iso}}=
\frac{(1+\sqrt2-d_7)^2}{\pi-7\tan\ell}.}
$$

All decimals in this manuscript are evaluations of exact expressions. They are not premises of the proofs.

# Support functions and the two enclosure parameters

Normalize the width to one; this does not change any area ratio. Let

$$
u(t)=(\cos t,\sin t),\qquad
h(t)=\max_{x\in K}\langle x,u(t)\rangle.
$$

The constant-width identity is $h(t)+h(t+\pi)=1$. The curvature measure of a planar convex body is $\mu=h+h''\ge0$. Applying $1+\partial_t^2$ to the width identity gives

$$
\mu+\mu(\cdot+\pi)=dt.
$$

Both measures are nonnegative, so $\mu=\rho(t)dt$ with

$$
0\le\rho\le1\quad\text{a.e.},\qquad
\rho(t)+\rho(t+\pi)=1.
$$

In particular $h\in C^{1,1}$. Translate the Steiner point to the origin and put

$$
f=h-\tfrac12,\qquad r=\rho-\tfrac12=f+f''.
$$

Both functions have only odd Fourier modes, and their first harmonics vanish. Write the sine and cosine coefficients of $r$ at frequency $n$ as $r_{n,c},r_{n,s}$, and put

$$
q_n=r_{n,c}^2+r_{n,s}^2.
$$

Parseval and $|r|\le1/2$ imply

$$
\sum_{n\ge3,\ n\text{ odd}}q_n\le\frac12.
\tag{1}
$$

The support coefficients are the curvature coefficients divided by $1-n^2$. The area deficit is therefore

$$
\delta:=\frac\pi4-A(K)
=\frac\pi2\sum_{n\ge3,\ n\text{ odd}}\frac{q_n}{n^2-1},
\qquad 0\le\delta\le\frac\pi{32}.
\tag{2}
$$

For an orientation $t$ and an acute angle $0<\alpha<\pi/2$, use the three supporting half-planes with outward normals

$$
-u(t),\quad -u(t+\pi/2),\quad u(t+\alpha).
$$

Their intersection is a containing right triangle. Put

$$
H(t,\alpha)=h(t+\alpha)+\cos\alpha\,h(t+\pi)
+\sin\alpha\,h(t+3\pi/2).
$$

Its area and square root of area are

$$
A(T_{t,\alpha})=\frac{H(t,\alpha)^2}{\sin2\alpha},\qquad
Q(t,\alpha)=\frac{H(t,\alpha)}{\sqrt{\sin2\alpha}}.
\tag{3}
$$

For any fixed angles, moving the three sides of an enclosing triangle inward to supporting lines preserves its angles and decreases its area. Thus (3) also gives the exact infimum over all containing right triangles when both parameters vary.

For $\alpha=\pi/4$, the leg length is

$$
F(t)=\sqrt2h(t+\pi/4)+h(t+\pi)+h(t+3\pi/2)=\beta+g(t).
$$

The shift $\pi/4$ in the hypotenuse support value is essential. Constant width gives $g(t+\pi)=-g(t)$. If $G=\|g\|_\infty$, then

$$
\min_t A(T_{t,\pi/4})=\frac{(\beta-G)^2}{2},\qquad
\min_t Q(t,\pi/4)=b-\frac Gs.
\tag{4}
$$

The altitude to the hypotenuse of any such triangle is $F/s\ge1$, because it contains a body of width one. Hence

$$
0\le G\le1-\frac1s.
\tag{5}
$$

# The octagonal Fourier constraints

Separate the odd frequencies into

$$
\mathcal I=\{n\ge3:n\equiv1,7\pmod8\}
=\{7,9,15,17,\ldots\},
$$

$$
\mathcal V=\{n\ge3:n\equiv3,5\pmod8\}.
$$

Write $f=f_{\mathcal I}+f_{\mathcal V}$ and similarly for $r$. The multiplier defining $g$ is

$$
e^{in\pi/4}\bigl(\sqrt2-2\cos(n\pi/4)\bigr).
$$

Thus

$$
g(t)=2\sqrt2\,f_{\mathcal V}(t+\pi/4).
\tag{6}
$$

The isosceles enclosure sees exactly the frequencies in $\mathcal V$.

## Projected curvature energy

**Lemma 4.** If $E=\sum_{n\in\mathcal I}q_n$, then $E\le E_*=(2+\sqrt2)/8$.

**Proof.** Group the values of $r$ along the orbit $t+k\pi/4$, $0\le k<8$. The second four values are the negatives of the first four. Write the first four as $x_0/2,\ldots,x_3/2$, with $|x_i|\le1$. Their projection onto the discrete frequencies $1$ and $7$ has the form

$$
A\cos(k\pi/4)+B_1\sin(k\pi/4),
$$

where

$$
A=\frac14\left(x_0+\frac{x_1-x_3}{\sqrt2}\right),\qquad
B_1=\frac14\left(x_2+\frac{x_1+x_3}{\sqrt2}\right).
$$

The convex quadratic $A^2+B_1^2$ takes its maximum on the cube at a vertex. At a vertex, direct expansion gives

$$
A^2+B_1^2\le\frac{2+\sqrt2}{8}.
$$

The orbit average of the squared projection is $(A^2+B_1^2)/2$. Integrating over $t$ and applying Parseval proves the claim. The discrete projection includes the first harmonic, but that harmonic of $r$ is zero. $\square$

## Bounds for a function supported in one residue pair

**Lemma 5.** Suppose a real function $v$ has only frequencies $\pm1\pmod8$, or only frequencies $\pm3\pmod8$, and $\|v\|_\infty\le G$. Then

$$
\operatorname{mean}v^2\le(2-\sqrt2)G^2.
\tag{7}
$$

Every individual real Fourier coefficient amplitude of $v$ is at most

$$
\frac{8(\sqrt2-1)}\pi G.
\tag{8}
$$

**Proof.** On each eight-point orbit the values are $A\cos(pk\pi/4)+B_1\sin(pk\pi/4)$, with $p=1$ or $3$. The bound on the eight values says that $(A,B_1)$ lies in the regular octagon

$$
|A|\le G,\quad |B_1|\le G,\quad |A+B_1|\le\sqrt2G,
\quad |A-B_1|\le\sqrt2G.
$$

Its squared circumradius is $2(2-\sqrt2)G^2$. Dividing by two gives (7).

For (8), align the phase of the requested Fourier coefficient and group its integral into the same eight-point orbits. The sum on an orbit is four times a linear functional of $(A,B_1)$. Bound that functional by the support function of the octagon. As the base angle runs over $[0,\pi/4]$, the coefficient direction makes an integer number of periods of this support function. The resulting coefficient bound is the octagon's perimeter divided by $2\pi$. Its perimeter is $16(\sqrt2-1)G$, proving (8). $\square$

Apply (7) to $g$ and use (6). If $p_n=q_n/(n^2-1)^2$ denotes the support coefficient energy, then

$$
\sum_{n\in\mathcal V}p_n
\le\frac{2-\sqrt2}{4}G^2.
\tag{9}
$$

# A joint seventh-and-ninth harmonic inequality

**Lemma 6.** For every real $2\pi$-periodic measurable function $r$ with $|r|\le1/2$,

$$
q_7+q_9\le B
=\left(\frac{4552417071303563}{7083376759800000}\right)^2.
\tag{10}
$$

**Proof.** Euclidean duality reduces this to a bound on $\operatorname{mean}|v|$ for every trigonometric polynomial

$$
v(t)=u\cos7t+w\cos(9t+\phi),\qquad u^2+w^2=1.
$$

Indeed, the scalar product with the corresponding coefficient vector of $r$ is $2\operatorname{mean}(rv)\le\operatorname{mean}|v|$.

Put $p=u^2w^2\in[0,1/4]$. The moments of $v$ through degree fourteen agree with those of $u\cos U+w\cos V$, with independent uniform angles $U,V$. A nonconstant term surviving integration would require $7j+9\ell=0$ with $|j|+|\ell|\le14$. The least nonzero such relation has total degree sixteen.

Let $P(x)$ be the unique polynomial of degree at most seven agreeing with $\sqrt{x}$ and its first derivative at

$$
x=\frac1{16},\quad \frac49,\quad1,\quad\frac{25}{16}.
$$

Because the eighth derivative of $\sqrt{x}$ is negative, the Hermite remainder formula gives $P(x)\ge\sqrt{x}$ for $x>0$, and continuity includes zero. The even moments are explicitly

$$
\operatorname{mean}v^{2k}
=\sum_{j=0}^{k}{2k\choose2j}
\frac{{2j\choose j}{2k-2j\choose k-j}}{4^k}
u^{2j}w^{2k-2j},\qquad 0\le k\le7.
$$

Substituting these moments in $P$ gives the finite polynomial identity

$$
\operatorname{mean}|v|\le\operatorname{mean}P(v^2)=Q(p),
$$

$$
Q(p)=\frac{N(p)}{7083376759800000},
\qquad
\begin{aligned}
N(p)={}&9685468955796480p^3\\
&-3410159274487280p^2\\
&-948359510732254p+4552417071303563.
\end{aligned}
\tag{11}
$$

The derivative $Q'$ is a convex quadratic and is negative at both endpoints of $[0,1/4]$:

$$
Q'(0)=-\frac{474179755366127}{3541688379900000},\qquad
Q'(1/4)=-\frac{418706859382027}{3541688379900000}.
$$

Therefore $Q(p)\le Q(0)$. Squaring the dual norm bound proves (10). All identities in this argument are finite polynomial algebra; no numerical integration or computational certificate is needed. $\square$

# The area-deficit bound

Put $x=\sqrt{q_7}$, so the elementary Fourier coefficient estimate gives

$$
0\le x\le\frac2\pi.
\tag{12}
$$

For the frequencies in $\mathcal I$, the first three denominators $n^2-1$ are $48,80,224$. Lemma 6 gives

$$
\begin{aligned}
\delta_{\mathcal I}
&\le\frac\pi2\left[
\frac{E}{224}+x^2\left(\frac1{48}-\frac1{80}\right)
+B\left(\frac1{80}-\frac1{224}\right)\right]\\
&=\frac{\pi E}{448}+\frac{\pi x^2}{240}
+\frac{9\pi B}{2240}.
\end{aligned}
\tag{13}
$$

By (1), the curvature energy on $\mathcal V$ is at most $1/2-E$. Cauchy--Schwarz and (9) give

$$
\delta_{\mathcal V}
\le\frac{\pi G}{4}
\sqrt{(2-\sqrt2)(1/2-E)}.
\tag{14}
$$

As a function of $E\in[0,E_*]$, the sum of the $E$-dependent terms in (13)--(14) is increasing whenever

$$
G\le G_c:=\frac1{112\sqrt2}.
$$

Indeed, its derivative is at least $\pi/448-\pi G/(2\sqrt2)\ge0$. Substituting $E=E_*$ and simplifying gives the main estimate

$$
\boxed{\delta\le a+\frac{\pi x^2}{240}+\eta G
\qquad(0\le G\le G_c).}
\tag{15}
$$

We will also need a coarse estimate outside this small interval. With $p_n$ as in (9), eliminate the modes $n\ge7$ from (1) to obtain

$$
\frac{2\delta}\pi
\le\frac1{96}+\frac{20}{3}p_3+12p_5
\le\frac1{96}+12(p_3+p_5).
$$

Parseval in (6) gives $G^2\ge4(p_3+p_5)$. Thus

$$
\delta\le\frac\pi{192}+\frac{3\pi}{2}G^2,
\qquad \delta\le\frac\pi{32}.
\tag{16}
$$

# Varying the acute angles

## A lower bound on the aspect derivative

Let

$$
J(t)=\left.\frac{\partial Q(t,\alpha)}{\partial\alpha}\right|_{\alpha=\pi/4}.
$$

The multiplier taking a support harmonic to $J$ is

$$
i e^{in\pi/4}\bigl(n-\sqrt2\sin(n\pi/4)\bigr).
$$

Consequently, the seventh coefficient amplitude of $J$ is $x/6$. Its twenty-first amplitude is $11/\sqrt2$ times that of $g$. Lemma 5 implies

$$
|J_{21}|\le\frac{88(\sqrt2-1)}{\pi\sqrt2}G.
\tag{17}
$$

Take $\lambda=5/14$. An elementary integral gives

$$
\frac1\pi\int_0^{2\pi}|\cos t+\lambda\cos3t|\,dt
=\frac{2m}\pi,
\qquad m=\frac{38\sqrt{95}-185}{105}.
\tag{18}
$$

For verification, on $[0,\pi/2]$ the sign changes where
$\sin t=\sqrt{19/20}$. Integrating the two pieces gives (18).

Align a cosine with the seventh coefficient of $J$ and use its triple phase for the twenty-first coefficient. Equations (17)--(18) yield

$$
\frac{x}{6}
\le\frac{2m}\pi\|J\|_\infty
+\lambda\frac{88(\sqrt2-1)}{\pi\sqrt2}G.
$$

Therefore

$$
\boxed{\|J\|_\infty\ge[\alpha_0x-\kappa G]_+,}
\tag{19}
$$

with $[y]_+=\max(y,0)$ and the constants defined at the start.

## Exact descent, without Taylor remainders

**Lemma 7.** If $\|J\|_\infty\ge j\ge0$, then some containing right triangle satisfies

$$
Q\le b-\frac{j^2}{2L}.
\tag{20}
$$

**Proof.** The pair of orientations $t,t+\pi$ satisfies

$$
Q(t,\pi/4)+Q(t+\pi,\pi/4)=2b,
\qquad J(t+\pi)=-J(t).
$$

Choose a pair with $|J(t)|\ge j$ and select the member with $Q(t,\pi/4)\le b$. Translate its right-angle corner to the origin. As a function of the third normal direction, $H$ is now the support function of that translated body and obeys $H''+H=\rho\le1$ almost everywhere.

Move the acute angle a distance $u\in[0,\pi/4)$ opposite the sign of $J(t)$. Duhamel's formula, whose sine kernel is nonnegative on this interval, gives

$$
H\le1+(b-1)\cos u-j\sin u.
$$

Set $v=\sin u/\sqrt{\cos2u}$. This parameter ranges over $[0,\infty)$. Dividing by $\sqrt{\cos2u}$ gives

$$
Q\le\sqrt{1+2v^2}+(b-1)\sqrt{1+v^2}-jv
\le b+\frac L2v^2-jv.
$$

The second inequality uses $\sqrt{1+y}\le1+y/2$ and $b>1$. Choose $v=j/L$ to obtain (20). $\square$

Combining (4), (19), and (20),

$$
\min Q\le b-
\max\left\{\frac Gs,\frac{[\alpha_0x-\kappa G]_+^2}{2L}\right\}.
\tag{21}
$$

The construction uses $j=[\alpha_0x-\kappa G]_+\le1/(6m)$, so $v\le1/(6mL)$. Since

$$
u=\arctan\frac{v}{\sqrt{1+v^2}},
$$

we have $u<2.5$ degrees. An exact certificate is $m>7/4$, $L>11/5$, and

$$
u<v\le\frac1{6mL}<\frac{10}{231}
<\frac{157}{3600}<\frac\pi{72}.
$$

The last comparison uses $\pi>157/50$. This proves the angle restriction for the intermediate bound $C_*$.

# Optimizing the universal estimate

First assume $G\le G_c$. Write $\xi=\pi/240$ and $D_0=\pi/4-a$. By (15) and (21), the enclosure ratio is at most

$$
\frac{\left[b-\max\{G/s,[\alpha_0x-\kappa G]_+^2/(2L)\}\right]^2}
{D_0-\xi x^2-\eta G},
\qquad 0\le x\le2/\pi.
\tag{22}
$$

All denominators are positive: for example $a<1/100$, $\xi x^2\le1/(60\pi)$ and $\eta G_c<1/800$ give a uniform positive lower bound.

For fixed $x$, the expression increases until the two terms inside the maximum agree, and decreases afterwards. Before agreement, the aspect improvement decreases as $G$ increases, so the numerator increases while the denominator decreases. Afterwards, differentiating the isosceles expression gives a negative derivative; its sign is that of

$$
\eta(b+G/s)-\frac2s(D_0-\xi x^2)<0.
$$

The agreement occurs within $[0,G_c]$. Put $G=sz$ there. Its defining equation is

$$
\alpha_0x=\sqrt{2Lz}+\kappa sz.
\tag{23}
$$

Substituting (23), the denominator of (22) is

$$
D(z)=D_0-K_1z-K_3z^{3/2}-K_2z^2,
$$

where

$$
K_1=\frac{2\xi L}{\alpha_0^2}+\eta s,
\quad K_3=\frac{4\xi\kappa\sqrt L}{\alpha_0^2},
\quad K_2=\frac{2\xi\kappa^2}{\alpha_0^2}.
$$

The derivative of $(b-z)^2/D(z)$ has the sign of

$$
K_1(b+z)-2D_0
+\frac{K_3}{2}\sqrt z(3b+z)+2bK_2z.
$$

This is positive, because already $K_1b>2D_0$. Thus the maximum occurs at the largest $x$, namely $x=2/\pi$. Equation (23) then gives precisely $z=z_*$ defined at the start. Formula (22) becomes $C_*$.

For clarity, the elementary comparisons in this paragraph have wide margins: $\alpha_0<3/20$, $L>2$, $\xi>1/80$ imply $K_1>20/9$, while $2D_0<\pi/2<11/7$. Also (23) at $x=2/\pi$ gives $G<1/300<G_c$.

Now suppose $G\ge G_c$. Set $G_1=\sqrt{5/288}$. On $[G_c,G_1]$, (4) and (16) bound the ratio by

$$
R(G)=\frac{(\beta-G)^2}
{2(47\pi/192-(3\pi/2)G^2)}.
$$

Its derivative has the sign of $(3\pi\beta/2)G-47\pi/192$. Thus it has at most one interior critical point, which is a minimum. Its maximum is at an endpoint:

$$
R(G_c)=1.8811900682\ldots<1.882,
\qquad R(G_1)=1.8056083091\ldots<1.882.
$$

For $G\ge G_1$, use $\delta\le\pi/32$ in (4); the resulting bound decreases with $G$. These elementary comparisons are strictly below $C_*>1.883$. They can be checked using rational bounds for $\pi$ and $\sqrt2$; no extremum search is involved. The intermediate arbitrary-right bound $C_*$ follows.

# The isosceles-only improvement

The same deficit estimate gives the intermediate bound $C_{\mathrm{I}}$ without variation of the angles. Align the phase of the seventh curvature coefficient. Because

$$
\cos t+\frac13\cos3t=\frac43\cos^3t,
$$

the bound $|r|\le1/2$ gives

$$
x\le\frac{16}{9\pi}+\frac13|r_{21}|.
$$

The relation between $r_{21}$ and $g_{21}$, followed by (8), yields

$$
|r_{21}|\le C_gG,
\qquad C_g=\frac{1760(\sqrt2-1)}{\pi\sqrt2}.
$$

Together with (12),

$$
x\le\min\left\{\frac2\pi,\frac{16}{9\pi}+\frac{C_g}{3}G\right\}.
\tag{24}
$$

The two expressions meet at $G=G_*=(2+\sqrt2)/2640$.

For $0\le G\le G_*$, insert the second bound in (24) into (15) and (4). The resulting ratio is convex: it is the square of an affine positive numerator divided by a positive concave quadratic denominator. Hence its maximum is at an endpoint. At zero the value is

$$
\frac{\beta^2}{2(\pi/4-a-16/(1215\pi))}
=1.8850024434\ldots<C_{\mathrm{I}}.
$$

At $G_*$ the value is exactly $C_{\mathrm{I}}$. For $G_*\le G\le G_c$, use $x\le2/\pi$; the resulting ratio decreases with $G$. For $G\ge G_c$, the preceding large-$G$ argument applies unchanged and gives a bound below $1.882$. This proves the intermediate isosceles estimate.

# Exact obstruction: the regular Reuleaux heptagon

Put

$$
\theta=\frac\pi{14},\qquad R=\frac1{2\cos\theta}.
$$

Define a support function of period $4\theta=2\pi/7$ by

$$
h(t)=R\cos t\quad(-\theta\le t\le\theta),
$$

$$
h(t)=1-R\cos(t-2\theta)\quad(\theta\le t\le3\theta).
$$

Values and first derivatives match. The curvature is respectively zero and one. Also $h(t+2\theta)=1-h(t)$, so the body has constant width one. It is the regular Reuleaux heptagon $K_7$. The area formula gives

$$
A_7=\frac\pi2-\frac72\tan\theta
=0.7719441664293718\ldots.
\tag{25}
$$

## Exact minimum for isosceles right triangles

Write $f=h-1/2$ and use the shifted angular variable in which

$$
g(t)=\sqrt2f(t)-f(t-\theta/2)-f(t+\theta/2).
$$

This follows because $\pi/4\equiv-\theta/2\pmod{4\theta}$. The function is even, has period $4\theta$, and changes sign under a shift of $2\theta$, so its norm is determined by $0\le t\le\theta$.

For $0\le t\le\theta/2$,

$$
g(t)=R(\sqrt2-2\cos(\theta/2))\cos t+1-1/\sqrt2.
$$

This is increasing and its minimum is

$$
d_0=1-1/\sqrt2+R(\sqrt2-2\cos(\theta/2))<0.
$$

For $\theta/2\le t\le\theta$,

$$
g(t)=R(U\cos t+V\sin t)-1/\sqrt2,
$$

$$
U=\sqrt2-2\sin\theta\sin(\theta/2),\qquad
V=2\cos\theta\sin(\theta/2).
$$

The derivative is positive at $\theta/2$ and negative at $\theta$. Thus the maximum is

$$
d_1=R\sqrt{U^2+V^2}-1/\sqrt2,
$$

attained at $t=\arctan(V/U)$ in that interval. Moreover $d_1>-d_0$. Here is an exact check: write $c=\cos(\theta/2)\in(1/\sqrt2,1)$ and

$$
S=8\sqrt2c^3-4c^2-8\sqrt2c+6,
\quad W=4(\sqrt2-1)c^2+2c+2-3\sqrt2.
$$

Then $W>0$ and

$$
S-W^2=(-48+32\sqrt2)(c-1)(c-1/\sqrt2)^2(c+1/\sqrt2)>0.
$$

The inequality $\sqrt S>W$ is exactly $d_1+d_0>0$. Therefore

$$
G_7=d_1
=\frac{\sqrt{2+4\sin^2(\theta/2)-4\sqrt2\sin\theta\sin(\theta/2)}}
{2\cos\theta}-\frac1{\sqrt2}.
$$

Using (4) and (25), the exact minimum ratio is

$$
\boxed{C_{7,\mathrm{iso}}=\frac{(\beta-G_7)^2}{\pi-7\tan\theta}
=1.8841974735258338\ldots.}
\tag{26}
$$

This is a minimum over all containing isosceles right triangles, because every triangle can be tightened to the support family. Equation (26) and the intermediate arbitrary-right bound prove the strict separation $C_{\mathrm{rt}}<C_{\mathrm{iso}}$.

## A proved lower bound for every right triangle

After rotating, the curvature of $K_7$ alternates between zero and one according to the sign of $\cos7t$. Its nonconstant support harmonics have frequencies $7k$, $k$ positive and odd, and amplitudes

$$
b_{7k}=\frac2{\pi k(49k^2-1)}.
$$

Put $\varepsilon=b_7=1/(24\pi)$ and

$$
E_7=2\sum_{k\ge3,\ k\text{ odd}}b_{7k}
=\frac4\pi\sum_{k\ge3,\ k\text{ odd}}\frac1{k(49k^2-1)}.
$$

For odd $n$, the multiplier in $H(t,\alpha)$ has modulus

$$
\left|e^{in\alpha}-\cos\alpha-\sin\alpha e^{in\pi/2}\right|
=2\left|\sin\frac{(n-\sigma)\alpha}{2}\right|,
\quad \sigma=(-1)^{(n-1)/2}.
$$

With $y=\sin2\alpha$, the seventh harmonic and the tail therefore give, at every orientation and aspect,

$$
Q\ge\frac{1+\sqrt{1+y}}{2\sqrt y}
-4\varepsilon\sqrt{y(1-y^2)}-\frac{E_7}{\sqrt y}.
$$

The function

$$
B_E(y)=\frac{1+\sqrt{1+y}}{2\sqrt y}-\frac E{\sqrt y}
$$

is convex for $E<1/2$. Its tangent at one has value $b-E$ and slope $-\beta/4+E/2$. Using $\sqrt{y(1-y^2)}\le\sqrt{2(1-y)}$ and completing a square gives

$$
Q\ge b-E_7-\frac{32\varepsilon^2}{\beta-2E_7}.
\tag{27}
$$

For an elementary tail bound, let $v(x)=1/[x(49x^2-1)]$. It is decreasing and convex for $x\ge3$, as is also clear from its positive expansion in inverse odd powers. Midpoint convexity gives

$$
\sum_{k\ge11,\ k\text{ odd}}v(k)
\le\frac12\int_{10}^{\infty}v(x)\,dx
=-\frac14\log(1-1/4900)\le\frac1{19596}.
$$

Consequently, using $\pi>157/50$,

$$
E_7<\frac{200}{157}\left(
\frac1{1320}+\frac1{6120}+\frac1{16800}
+\frac1{35712}+\frac1{19596}\right)<\frac{27}{20000}.
$$

The right side of (27) decreases as $E_7$ increases. Squaring its positive lower bound and dividing by $A_7$ yields

$$
\boxed{C_{7,\mathrm{tail}}=
\frac{\left[b-\dfrac{27}{20000}
-\dfrac{1}{18\pi^2(\beta-27/10000)}\right]^2}
{(\pi-7\tan(\pi/14))/2}
=1.873057855487427329097\ldots.}
$$

This gives a convenient preliminary lower bound for all right triangles. The next section determines the heptagon's exact optimum.

# Exact minimum for all right triangles of the heptagon

In this section put

$$
p=\frac\pi7,\qquad
a_7=4\sin^2(p/2),\quad
d=2\sin(p/2)\sin2p,\quad e=2\sin(p/2)\cos2p.
$$

Thus $a_7=d^2+e^2$. Let $z_7$ be the unique root in $(111/100,113/100)$ of

$$
\Phi(z)=z+\frac{z^2-1}{\sqrt{1+z^2}}
-\frac{z^2-a_7}{\sqrt{z^2-2dz+a_7}}=0.
\tag{28}
$$

We prove that the exact minimum enclosing right-triangle area is

$$
\boxed{T_7=
\frac{\left[\sqrt{1+z_7^2}+z_7-
\sqrt{z_7^2-2dz_7+a_7}\right]^2}{2z_7}.}
\tag{29}
$$

Together with (25), this gives

$$
\boxed{C_{7,\mathrm{rt}}=\frac{T_7}{A_7}
=1.87596216939762040335\ldots.}
$$

The defining data evaluate to

$$
\begin{aligned}
z_7&=1.11839772805040713405\ldots,\\
\alpha_7=\arctan z_7&=0.84123030326380020182\ldots,\\
t_7=\arctan\frac{e}{z_7-d}&=0.34569009263637268944\ldots,\\
T_7&=1.44813805310868212551\ldots.
\end{aligned}
$$

These decimals describe the exact root and formulas. Global minimality is established below by a short contact classification.

## Restricting the acute angle

For the heptagon, translate the right-angle corner of the perpendicular supporting lines to the origin. The body lies in the positive unit square. Its support $H$ in an interior quadrant direction is strictly greater than one. Indeed, constant width gives $H=1+\min_{x\in K_7}\langle x,u(\alpha)\rangle$. The square corner is not a point of the heptagon: no point has two perpendicular supporting normals, since a vertex's normal cone has angle $p<\pi/2$ and an arc point has a unique normal. Compactness therefore makes the displayed minimum positive.

In particular $Q^2>1/\sin2\alpha$, which tends uniformly to infinity at the extreme aspect angles. A global minimum exists in the interior.

Use $E_0=27/20000$ and $\varepsilon=1/(24\pi)$ from the preceding tail estimate. For $x=|\alpha-\pi/4|$ it gives

$$
Q(t,\alpha)\ge q_E(x):=
\frac{(1+\sqrt2\cos x)/2-2\varepsilon\sin4x-E_0}
{\sqrt{\cos2x}}.
$$

The derivative has the sign of

$$
D_E(x)=\sin x[(1-2E_0)\cos x+1/\sqrt2]
-4\varepsilon\cos2x(3\cos^22x-1).
$$

The first term is strictly increasing for $0\le x<\pi/4$. Until $\cos2x=1/\sqrt3$, the positive expression being subtracted strictly decreases; afterwards it is nonpositive. The elementary bounds at the end of this section give

$$
D_E(\pi/28)>0,\qquad q_E(\pi/28)>\frac{301}{250}.
$$

Hence $q_E$ is increasing for $x\ge\pi/28$. On the other hand, the explicit supporting configuration constructed below with $z=28/25$ has $Q<301/250$. Every global minimum must therefore satisfy

$$
\boxed{\frac{3p}{2}<\alpha<2p.}
\tag{30}
$$

## Exhausting the contact patterns

Use the $2p$ period to take $0\le t<2p$. Throughout (30), the following table exhausts the open pieces of the support function. The last column lists $\rho(t),\rho(t+\pi/2),\rho(t+\alpha)$.

| Orientation interval | Third normal | Curvatures |
|:---|:---|:---:|
| A: $0<t<p/2$ | $3p/2<t+\alpha<5p/2$ | $(0,0,0)$ |
| B: $p/2<t<p$ | $t+\alpha<5p/2$ | $(1,0,0)$ |
| B: $p/2<t<p$ | $t+\alpha>5p/2$ | $(1,0,1)$ |
| C: $p<t<3p/2$ | $5p/2<t+\alpha<7p/2$ | $(1,1,1)$ |
| D: $3p/2<t<2p$ | $t+\alpha<7p/2$ | $(0,1,1)$ |
| D: $3p/2<t<2p$ | $t+\alpha>7p/2$ | $(0,1,0)$ |

Write $c=\cos\alpha$ and $s_\alpha=\sin\alpha$. On every open piece,

$$
H_{tt}=C-H,\qquad
C=\rho(t+\alpha)+c[1-\rho(t)]
+s_\alpha[1-\rho(t+\pi/2)].
$$

Because $H>1$, an orientation minimum is impossible if $C\le1$. This excludes the second, fourth, and sixth rows. Every boundary in the table adjoins an excluded interval. Since $H$ is $C^1$, a stationary point with strictly negative second derivative on one side cannot be a minimum. Thus boundary minima are excluded too.

The fifth row is the reflection of the third, via

$$
(t,\alpha)\longmapsto(p/2-t\pmod{2p},\pi/2-\alpha).
$$

Only A and the third row of B remain.

## Eliminating pattern A

Let $P_j=R(\cos2jp,\sin2jp)$, $0\le j\le6$, be the seven vertices. In A the three support points in the positive-normal expression for $H$ are $P_0,P_2,P_1$. For a fixed $\alpha$, the dependence on $t$ is a constant plus a sine wave. Its smaller stationary value is

$$
H_{\min}=c+s_\alpha-\sqrt{a_7+2Dcs_\alpha},
\qquad D=-a_7\sin2p.
$$

Put $z=1/\sin2\alpha$. The corresponding normalized value is

$$
Q_A(z)=\sqrt{1+z}-\sqrt{D+a_7z},
\qquad 1\le z\le\sec(p/2).
$$

This strictly decreases with $z$. The derivative is negative exactly when

$$
a_7+\sin2p>(1-a_7)z.
$$

The left side exceeds $19/100+3/4=94/100$, while the right side is below $(81/100)(21/20)<94/100$.

At a possible interior local minimum, the orientation must be at this smaller stationary value. That orientation varies smoothly with $\alpha$, since the sine-wave amplitude is nonzero. Its aspect branch has nonzero derivative except at $\alpha=\pi/4$. At that point $z$ has a strict minimum and $Q_A$ has a strict maximum. Thus A contains no local minimum.

## The remaining pattern and its unique optimum

In the third row, the support formulas are

$$
h(t)=1+P_4\cdot u(t),\qquad
h(t+\pi/2)=P_2\cdot u(t+\pi/2),
$$

$$
h(t+\alpha)=1+P_5\cdot u(t+\alpha).
$$

The differences satisfy $P_5-P_4=(d,-e)$ and $P_5-P_2=(0,-1)$. Hence

$$
H(t,\alpha)=1+s_\alpha+(cd-s_\alpha)\cos t-ce\sin t.
$$

The smaller orientation stationary value gives, with $z=\tan\alpha$,

$$
Q_B(z)=\frac{\sqrt{1+z^2}+z-\sqrt{z^2-2dz+a_7}}{\sqrt{2z}}.
\tag{31}
$$

Its derivative has the sign of $\Phi$ in (28). Put $u=\sqrt{1+z^2}$ and $v=\sqrt{(z-d)^2+e^2}$. Differentiation gives

$$
\Phi'(z)=1+\frac zu+\frac{2z}{u^3}
-\frac{z-d}{v}-\frac{2e^2z}{v^3}.
$$

The relevant aspect interval has $z>79/100$. Since $a_7>19/100$, $d<7/20$ and $e^2<2/25$,

$$
v^2-\frac4{25}u^2
>\frac{21}{25}z^2-\frac7{10}z+\frac3{100}>0
\quad(z\ge79/100).
$$

The last quadratic is positive at $79/100$ and increasing thereafter. Thus $v/u>2/5$. Also $1-(z-d)/v>0$, so

$$
\Phi'(z)>z\left[\frac{z^2+3}{u^3}-\frac{2e^2}{v^3}\right]>0,
$$

because

$$
\frac{2e^2}{z^2+3}<\frac4{75}<\frac8{125}<\frac{v^3}{u^3}.
$$

The elementary comparisons $\Phi(111/100)<0<\Phi(113/100)$ therefore locate its unique zero $z_7$ and prove that (31) is minimized there.

The orientation attaining the smaller stationary value is

$$
t=\arctan\frac e{z-d}.
$$

For $111/100\le z\le113/100$, the bounds $277/1000<e<278/1000$ and $3479/10000<d<348/1000$ give

$$
\frac13<\frac e{z-d}<\frac25.
$$

Consequently $p/2<t<p$. Moreover

$$
\tan(\alpha+t)>\frac{433}{189}>\frac{25}{11}
>\cot p=\tan(5p/2),
$$

where $\tan p>p>11/25$. The bound $z(2/5)<1$ gives $\alpha+t<\pi/2=7p/2$. Thus the minimizing orientation lies strictly inside the required third row. It is an actual supporting triangle, not merely an unconstrained algebraic minimum. The same verification applies to the comparison configuration $z=28/25$ used in the aspect restriction.

This proves (29), and hence the exact lower bound in Theorem 3. The two reflected patterns account for the minima up to the heptagon's rotations and reflections.

## Elementary arithmetic certificates

The loose comparisons above follow from $3.14159<\pi<3.14160$ and the alternating Taylor bounds on $0\le x\le1$:

$$
x-\frac{x^3}{6}+\frac{x^5}{120}-\frac{x^7}{5040}
\le\sin x\le
x-\frac{x^3}{6}+\frac{x^5}{120}-\frac{x^7}{5040}+\frac{x^9}{362880},
$$

$$
1-\frac{x^2}{2}+\frac{x^4}{24}-\frac{x^6}{720}
\le\cos x\le
1-\frac{x^2}{2}+\frac{x^4}{24}-\frac{x^6}{720}+\frac{x^8}{40320}.
$$

They give $0.198<a_7<0.1981$, $0.3479<d<0.3480$, $0.277<e<0.278$, and

$$
\begin{gathered}
D_E(\pi/28)>0.094,
\qquad q_E(\pi/28)>1.204,\qquad Q_B(28/25)<1.204,\\
\Phi(111/100)<-0.0094,
\qquad\Phi(113/100)>0.0131.
\end{gathered}
$$

These are finite rational comparisons with positive square roots. The two aspect-exclusion comparisons also have these direct rational certificates:

$$
q_E(\pi/28)>\frac{2497720067}{2073750000}>\frac{301}{250},
\qquad
D_E(\pi/28)>\frac{37045981}{471000000}>\frac3{40}.
$$

For the first, use $\cos(\pi/28)>9937/10000$, $\sqrt2>7071/5000$, $\sqrt{\cos(\pi/14)}<79/80$ and $2\varepsilon\sin(\pi/7)\le1/84$. For the second, use $\sin(\pi/28)>11/100$, $\cos(\pi/28)>99/100$, $1-2E_0>99/100$, $1/\sqrt2>7/10$, and bound the subtracted term by $8\varepsilon<50/471$.

For the aspect endpoint, $3p/2>67/100$ and

$$
\tan(67/100)\ge
\left.\frac{x-x^3/6}{1-x^2/2+x^4/24}\right|_{x=67/100}
>79/100.
$$

The other coarse estimates follow from $p/2<9/40$, $\sin2p>\sin(6/7)>3/4$ and $\sec(p/2)<\sec(\pi/12)<21/20$. Thus the exact heptagon minimization requires no exhaustive numerical verification.

# Sharp right-triangle extremality in the full dihedral symmetry class

## Theorem

Let \(K\) be a planar convex body of constant width, invariant under a rotation through \(2\pi/7\) and a reflection through a line through its rotation center. Let \(K_7\) denote the regular Reuleaux heptagon. Then

\[
\frac{\min\{|T|: T\text{ is a right triangle containing }K\}}{|K|}
\le C_7,
\]

where \(C_7\) is the exact optimal ratio of \(K_7\), characterized in the exact heptagon theorem above:

\[
C_7=1.87596216939762040335\ldots.
\]

Equality holds if and only if \(K\) is a regular Reuleaux heptagon, up to similarity. The proof covers nonsmooth bodies and imposes no restriction on the number of circular arcs or Fourier modes.

The proof actually constructs a sufficient pair of containing right triangles with fixed aspect angle: they are the two opposite orientations of the optimal triangle of \(K_7\), aligned with the chosen reflection axis.

## 1. A complete parametrization of the symmetry class

Scale the width to one, put the rotation center at the origin, and choose the reflection axis to have angle zero. Set

\[
p=\pi/7,\quad L=p/2=\pi/14,\quad
f(\theta)=h(\theta)-1/2.
\]

The support function \(h\) is even and \(2p\)-periodic. Constant width implies \(f(\theta+p)=-f(\theta)\), because \(\pi=7p\). Consequently

\[
f'(0)=0,\qquad f(L)=0.
\]

Its curvature density satisfies \(0\le \rho=h+h''\le 1\). On \([0,L]\), write \(v=\rho\); this is an arbitrary measurable function with values in \([0,1]\). Conversely, every such \(v\) gives a member of the symmetry class by solving

\[
f''+f=v-1/2,\quad f'(0)=0,\quad f(L)=0,
\]

and extending by evenness and antiperiodicity. The extension is \(C^{1,1}\), has nonnegative curvature, and has width one.

Define the positive Green kernel

\[
G(s,t)=\frac{\cos(\min\{s,t\})\sin(L-\max\{s,t\})}{\cos L},
\qquad0\le s,t\le L.
\]

Here \(G\) is the inverse of \(-\frac{d^2}{ds^2}-1\) with the indicated Neumann and Dirichlet conditions. Write \(Gv(s)=\int_0^L G(s,t)v(t)\,dt\). The regular Reuleaux heptagon corresponds to \(v=0\) and

\[
f_7(s)=\frac{\cos s}{2\cos L}-\frac12=\frac12G1(s).
\]

Thus every body in the class has

\[
\boxed{f=f_7-Gv,\quad0\le v\le1.}
\]

The choice \(v=1\) gives \(f=-f_7\), which is the same heptagon rotated through \(p\).

## 2. Exact area gain

The support-function area formula and the symmetries give

\[
|K|=\frac\pi4-14\left\langle\frac12-v,G\left(\frac12-v\right)\right\rangle.
\]

Here the inner product is integration on \([0,L]\). Since

\[
A_7:=|K_7|=\frac{\pi-7\tan L}{2},
\]

we obtain the exact identity

\[
\boxed{|K|-A_7=14\langle v,G(1-v)\rangle.}\tag{D1}
\]

This is nonnegative, because the Green kernel is positive. It also gives an elementary proof that \(K_7\) minimizes area in this entire symmetry class, with equality only for \(v=0\) or \(v=1\) almost everywhere.

## 3. The two comparison triangles

Let \(\alpha\) and \(t\) be the aspect and orientation of the optimal heptagon triangle from the exact theorem. Put

\[
c=\cos\alpha,\quad s=\sin\alpha,\quad H=H_7,
\]

where \(T_7=H^2/\sin(2\alpha)\). Define three evaluation angles in \((0,L)\):

\[
x_1=p-t,\qquad x_2=t-p/2,\qquad x_3=3p-t-\alpha.
\]

They satisfy \(0<x_1<x_2<x_3<L\). Define

\[
W(r)=-cG(x_1,r)+sG(x_2,r)+G(x_3,r).
\]

The support height of the same triangle for \(K\) is

\[
H_K=H+u,\qquad u:=\langle W,v\rangle.
\]

The opposite orientation has support height \(H+w-u\), where

\[
w:=\langle W,1\rangle=1+c+s-2H.
\]

We shall verify below that \(W>0\) on \([0,L)\). Hence \(0\le u\le w\). Put

\[
y=\min\{u,w-u\}.
\]

At least one of the two comparison triangles has area

\[
\boxed{\min |T|\le\frac{(H+y)^2}{\sin2\alpha}.}\tag{D2}
\]

## 4. A two-block Green-kernel estimate

Set

\[
I=[0,x_1],\quad J=[x_1,L],\quad
\omega=W(0),\quad D=\frac{-c\cos x_1+s\cos x_2+\cos x_3}{\cos L}.
\]

On \(I\), the Green formula gives \(W(r)=\omega\cos r\).

On \([x_1,x_2]\), the function \(W(r)/\sin(L-r)\) is a constant plus a positive multiple of \(\cos r/\sin(L-r)\). The positive coefficient is

\[
\frac{s\sin(L-x_2)+\sin(L-x_3)}{\cos L}.
\]

On \([x_2,x_3]\) the same assertion holds, with positive coefficient \(\sin(L-x_3)/\cos L\). On \([x_3,L)\) the ratio is the constant \(D\). Since \(\cos r/\sin(L-r)\) increases, we have

\[
0<W(r)\le D\sin(L-r)\quad(r\in J).
\]

The explicit parameter bounds collected below give

\[
\frac{\tan L-\tan x_1}{\omega^2}>29,
\qquad \frac1{\omega\cos L D}>\frac{29}{2}.
\]

Consequently,

\[
G(r,q)\ge29 W(r)W(q)\quad(r,q\in I),\tag{D3}
\]

\[
G(r,q)\ge\frac{29}{2}W(r)W(q)
\quad(r\in I,\ q\in J).\tag{D4}
\]

Indeed, the exact ratio on \(I^2\) is

\[
\frac{G(r,q)}{W(r)W(q)}
=\frac{\tan L-\tan\max\{r,q\}}{\omega^2},
\]

while the cross ratio is at least \(1/(\omega\cos L\,D)\).

Let

\[
P=\int_I W,\quad Q=\int_J W,\quad
X=\int_I Wv,\quad Y=\int_J Wv.
\]

Suppose first that \(u=X+Y\le w/2\), where \(w=P+Q\). Discarding the nonnegative integral over \(J^2\) in (D1), and applying (D3)-(D4), gives

\[
\begin{aligned}
\langle v,G(1-v)\rangle
&\ge29X(P-X)+\frac{29}{2}\bigl[X(Q-Y)+Y(P-X)\bigr]\\
&=\frac{29}{2}Pu+\frac{29}{2}X(w-2u)\\
&\ge\frac{29}{2}Pu.
\end{aligned}
\]

Applying the same calculation to \(1-v\) handles \(u\ge w/2\). Therefore

\[
\boxed{|K|-A_7\ge203P\,y.}\tag{D5}
\]

This estimate is valid for every measurable \(0\le v\le 1\); no reduction to bang-bang controls, finite partitions of \(v\), or numerical optimization is used.

## 5. The sharp ratio

The constants satisfy

\[
P>\frac4{625},\qquad
A_7\left(\frac2H+\frac{w}{2H^2}\right)
<\frac{1856274}{1437601}
<\frac{812}{625}<203P.\tag{D6}
\]

Because \(0\le y\le w/2\), (D6) implies

\[
A_7(H+y)^2\le H^2(A_7+203Py),
\]

with strict inequality whenever \(y>0\). Combining (D1), (D2), and (D5),

\[
\frac{\min |T|}{|K|}
\le\frac{(H+y)^2}{\sin2\alpha(A_7+203Py)}
\le\frac{H^2}{A_7\sin2\alpha}=C_7.
\]

If equality holds, \(y=0\). Since \(W>0\) almost everywhere, either \(v=0\) almost everywhere or \(v=1\) almost everywhere. These are precisely the two heptagon orientations in the chosen coordinate normalization. The exact heptagon theorem shows that they attain \(C_7\).

## 6. Elementary scalar certificates

The following loose bounds suffice:

\[
\begin{gathered}
0.0624<\omega<0.063,\qquad 1.09<D<1.1,\\
0.103<x_1<0.104,\qquad\cos L<0.98,\quad\tan L>0.228,\\
H>1.199,\qquad A_7<0.772,\qquad0<w<0.013.
\end{gathered}\tag{D7}
\]

They immediately give

\[
\frac1{\omega\cos LD}>
\frac1{(63/1000)(49/50)(11/10)}
=\frac{500000}{33957}>\frac{29}{2},
\]

\[
\frac{\tan L-\tan x_1}{\omega^2}
>\frac{0.228-0.105}{0.063^2}
=\frac{41000}{1323}>29.
\]

Here \(\tan x_1<0.105\) follows from \(x_1<0.104\) and \(\tan x\le x/(1-x^2/2)\) in this range. Also

\[
P=\omega\sin x_1>0.0624\cdot0.1028
=\frac{10023}{1562500}>\frac4{625}.
\]

Finally,

\[
A_7\left(\frac2H+\frac{w}{2H^2}\right)
<\frac{193}{250}\left[\frac{2000}{1199}
+\frac{13/1000}{2(1199/1000)^2}\right]
=\frac{1856274}{1437601}<\frac{812}{625}.
\]

The next section supplies a rational endpoint certificate for these scalar bounds.

## 7. Rational endpoint certificate

Every terminating decimal in this section denotes an exact rational number. Start with \(3.1415926<\pi<3.1415927\), obtainable from Machin's identity using seven and eight terms for \(\arctan(1/5)\), and two and three for \(\arctan(1/239)\). For \(0\le x\le1\), define

\[
S_-(x)=\sum_{j=0}^{5}\frac{(-1)^j x^{2j+1}}{(2j+1)!},\quad
S_+(x)=S_-(x)+x^{13}/13!,
\]

\[
C_-(x)=\sum_{j=0}^{5}\frac{(-1)^j x^{2j}}{(2j)!},\quad
C_+(x)=C_-(x)+x^{12}/12!.
\]

Then \(S_-\le\sin\le S_+\) and \(C_-\le\cos\le C_+\). All arguments below are less than one. For the exact parameters \(a=4\sin^2L\), \(d=2\sin L\sin2p\), \(e=2\sin L\cos2p\), substitution gives

\[
0.1980622<a<0.1980623,\quad0.3479477<d<0.3479478,
\quad0.2774790<e<0.2774791.\tag{D8}
\]

Recall the strictly increasing defining function

\[
F(z)=z+\frac{z^2-1}{\sqrt{1+z^2}}-\frac{z^2-a}{\sqrt{z^2-2dz+a}}.
\]

At \(z=1.11839\), let \(U=\sqrt{1+z^2}\), \(V=\sqrt{z^2-2dz+a}\). Squaring rational endpoints and using (D8) gives

\[
1.500265<U<1.500266,\qquad0.818886<V<0.818888,
\]

and consequently

\[
F(1.11839)<1.11839+\frac{1.11839^2-1}{1.500265}
-\frac{1.11839^2-0.1980623}{0.818888}<-\frac1{200000}.
\]

At \(z=1.11841\), the corresponding bounds are

\[
1.500280<U<1.500281,\qquad0.818905<V<0.818906,
\]

and hence

\[
F(1.11841)>1.11841+\frac{1.11841^2-1}{1.500281}
-\frac{1.11841^2-0.1980622}{0.818905}>\frac1{100000}.
\]

Thus \(1.11839<z_7<1.11841\).

The identities \(\alpha=\arctan z_7\), \(t=\arctan(e/(z_7-d))\) and the same polynomial bounds give

\[
0.84122<\alpha<0.84124,\qquad0.34568<t<0.34570.
\]

The four endpoint checks are exactly

\[
\tan(0.84122)<1.11839,\qquad\tan(0.84124)>1.11841,
\]

\[
\tan(0.34568)<\frac{0.2774790}{1.11841-0.3479477},\qquad
\tan(0.34570)>\frac{0.2774791}{1.11839-0.3479478}.
\]

They follow from \(S_-/C_+\le\tan\le S_+/C_-\). Consequently

\[
0.10309<x_1<0.10312,\quad0.12128<x_2<0.12131,
\quad0.15945<x_3<0.15950.
\]

Further substitutions yield the following rational outward bounds:

| Quantity | Lower bound | Upper bound |
|---|---:|---:|
| \(c\) | 0.66653 | 0.66656 |
| \(s\) | 0.74545 | 0.74548 |
| \(\cos x_1\) | 0.99468 | 0.99470 |
| \(\cos x_2\) | 0.99265 | 0.99266 |
| \(\cos x_3\) | 0.98730 | 0.98732 |
| \(\sin x_2\) | 0.12098 | 0.12102 |
| \(\cos L\) | 0.97492 | 0.97494 |
| \(\tan L\) | 0.22824 | 0.22825 |

Put \(B=-c\cos x_1+s\cos x_2+\cos x_3\). Multiplication of these rational endpoints gives

\[
1.0642437105<B<1.0643441164.
\]

Orientation stationarity gives \(\sin x_3=c\sin x_1+s\sin x_2\). Therefore

\[
\omega=\tan L\,B-2s\sin x_2,\qquad
D=B/\cos L,\qquad H=1+s-B/(2\cos L).
\]

Applying the table to these expressions gives

\[
0.06246700528452<\omega<0.06256746256830,\qquad
1.0915<D<1.0918,
\]

\[
H>1.1995877,\qquad
w=1+c+s-2H<0.0129.
\]

Finally,

\[
A_7<\frac{3.1415927-7(0.22824)}2=0.77195635.
\]

These establish every bound in (D7) by explicit polynomial and positive-radical comparisons. No assertion about the value of the root relies on an unchecked decimal approximation.

## Scope

This proves the exact universal constant over the entire infinite-dimensional \(D_7\) symmetry class, and classifies every equality case. The unrestricted completion is proved in the later local-rigidity and finite-certificate sections. Neither Minkowski averaging nor ordinary symmetry averaging can simply be assumed to preserve the triangle-to-body area ratio.

# Sharp isosceles extremality in the full dihedral symmetry class

## The theorem

Among **all** planar constant-width bodies invariant under a rotation through
\(2\pi/7\) and a reflection, the regular Reuleaux heptagon uniquely maximizes
the minimum isosceles-right enclosure area divided by the body's area, up to
similarity. After fixing the width to one, uniqueness is up to rigid motions.
The exact sharp ratio is

\[
C_{7,\mathrm{iso}}=1.8841974735258338\ldots,
\]

with the exact expression proved in the exact heptagon theorem above. Arbitrary
measurable curvature densities in \([0,1]\) are included. This theorem is not
restricted to polygons or to small perturbations.

## 1. The one-dimensional representation

Normalize the width to one. Put

\[
L=\pi/14,\qquad s=\sqrt2,\qquad b_0=(1+s)/2.
\]

After placing the symmetry center at the origin and choosing a reflection
axis, the centered support function \(f=h-1/2\) satisfies

\[
f'(0)=0,\qquad f(L)=0.
\]

Let \(v=\rho\in[0,1]\) on \([0,L]\). The symmetry and constant-width
conditions determine the curvature on the entire circle. Define the positive
Green kernel

\[
K(u,t)=\frac{\cos(\min(u,t))\sin(L-\max(u,t))}{\cos L}.
\]

Writing

\[
f_7(u)=\frac{\cos u}{2\cos L}-\frac12,
\]

the support equation \(f''+f=v-1/2\) gives

\[
f=f_7-Kv,\qquad K1=2f_7.
\]

The area identity is exact:

\[
A(K_v)=A_7+14B(v),\qquad
B(v)=\int_0^L\int_0^L v(u)K(u,t)(1-v(t))\,dt\,du\ge0.
\tag{I1}
\]

Here \(A_7=(\pi-7\tan L)/2\). Since the kernel is positive in the interior,
\(B(v)=0\) holds only when \(v=0\) almost everywhere or \(v=1\) almost
everywhere. These are congruent regular Reuleaux heptagons.

## 2. Two explicit supporting triangles

Let \(t\in(L/2,L)\) be the positive maximum location for the regular
heptagon's isosceles-leg variation:

\[
t=\arctan\frac{2\cos L\sin(L/2)}{s-2\sin L\sin(L/2)}.
\]

Put

\[
x_1=t-L/2,\qquad x_2=3L/2-t,
\qquad 0<x_1<t<x_2<L.
\]

For an even sevenfold support function, the active leg functional is

\[
\ell(f)=s f(t)-f(x_1)+f(x_2).
\]

Let \(G_7=\ell(f_7)\), and put

\[
H_7=b_0-G_7/s,\qquad
W(u)=\frac{sK(t,u)-K(x_1,u)+K(x_2,u)}s,
\qquad w=\int_0^L W(u)\,du=\frac{2G_7}s>0.
\]

One supporting isosceles triangle has square root of area
\(H_7+\int Wv\). The orientation shifted by \(2L\), which exchanges
\(v\) and \(1-v\), has square root of area \(H_7+\int W(1-v)\).
Consequently, defining

\[
y=\min\left\{\int Wv,\int W(1-v)\right\},
\]

we have

\[
\min_T\sqrt{A(T)}\le H_7+y,\qquad y\le w/2.
\tag{I2}
\]

If \(y\le0\), equations (I1)--(I2) already give the claimed ratio. It remains
to consider \(y>0\).

## 3. A positive weight that controls the signed triangle functional

The function \(W\) is negative near zero and positive near \(t\). Set

\[
Z=W_++\frac32W_-,\qquad z=\int_0^L Z,
\]

where \(W_+=\max(W,0)\) and \(W_-=\max(-W,0)\). We will prove

\[
\boxed{K(u,t)\ge18Z(u)Z(t),\qquad z-w/2>21/4000.}
\tag{I3}
\]

Here are the elementary estimates needed for (I3). Define

\[
A=\frac{(2\cos(L/2)-s)\sin(L-t)}{s\cos L}.
\]

Then \(W(u)=-A\cos u\) on \([0,x_1]\), and on \([x_1,t]\),

\[
W(u)=-A\cos u+\frac1s\sin(u-x_1).
\tag{I4}
\]

On \([x_2,L]\),

\[
W(u)=(1+w)\sin(L-u).
\tag{I5}
\]

The explicit formulas give the following loose rational bounds:

\[
\begin{gathered}
\frac{224}{1000}<L<\frac{225}{1000},\qquad
\frac{158}{1000}<t<\frac{160}{1000},\\
\frac{46}{1000}<x_1<\frac{47}{1000},\qquad
\frac{177}{1000}<x_2<\frac{179}{1000},\\
\frac{27}{1000}<A<\frac{28}{1000},\qquad
\frac2{1000}<w<\frac3{1000},\qquad
\sin(L/2)<\frac{14}{125}.
\end{gathered}
\tag{I6}
\]

These are direct inequalities in the displayed trigonometric formulas. For
example, they follow from \(3.14159<\pi<3.14160\),
\(1.41421<\sqrt2<1.41422\), and the alternating Taylor bounds for sine and
cosine through degrees seven and eight. One can bound the angle \(t\) by
comparing its displayed tangent with the tangents of rational endpoints;
no numerical extremum computation enters (I6).

On each interval with endpoints \(0,x_1,t,x_2,L\), the ratios
\(W(u)/\cos u\) and \(W(u)/\sin(L-u)\) are affine functions of, respectively,
\(\tan u\) and \(\cos u/\sin(L-u)\). Thus the maximum of the corresponding
weighted absolute value \(Z\) is attained at an interval endpoint.

The estimates (I4)--(I6) imply

\[
\boxed{Z(u)\le\frac{27}{500}\cos u,\qquad
Z(u)\le\frac{101}{100}\sin(L-u).}
\tag{I7}
\]

For transparency, at \(0,x_1\) the first ratio is \(3A/2<.042\).
Equation (I4) gives \(W(t)>0\): indeed its ratio to \(\cos t\) is greater
than \(-.028+.11/1.5>0\). At \(t\), the first ratio therefore equals

\[
-A+\frac{\sin(L/2)}{s\cos t}
< -\frac{27}{1000}
+\frac{14/125}{(141/100)(617/625)}<\frac{27}{500}.
\]

At \(x_2\), it is \((1+w)\sin x_1/\cos x_2<.049\), and at \(L\) it
vanishes. For the second ratio, the endpoint bounds at \(0,x_1,t\) are,
respectively, less than \(.2,.25,6/7\); at \(x_2,L\) it is exactly
\(1+w<1.003\). This proves (I7). For \(u\le t\), (I7) gives

\[
Z(u)Z(t)\le\frac{2727}{50000}\cos u\sin(L-t)
<\frac1{18}K(u,t),
\]

because \(18\cdot2727<50000\) and \(\cos L<1\). The first part of (I3)
follows by symmetry.

For the mass estimate, put \(N=\int W_-\). Since
\(z-w/2=w/2+(5/2)N\), it suffices to prove \(N>17/10000\).
On \([0,x_1]\), (I6) and \(\sin x_1>91/2000\) give a contribution exceeding
\((27/1000)(91/2000)\). On \([x_1,x_1+3/100]\), which lies inside
\([x_1,t]\), equation (I4) gives

\[
W(u)\le-\frac{27}{1000}\frac{623}{625}
+\frac57(u-x_1)<0.
\]

Consequently,

\[
\begin{aligned}
N&>\frac{27}{1000}\frac{91}{2000}
+\frac{27}{1000}\frac{623}{625}\frac3{100}
-\frac5{14}\left(\frac3{100}\right)^2\\
&=\frac{3000339}{1750000000}>\frac{17}{10000}.
\end{aligned}
\]

Because \(w/2>1/1000\), this proves
\(z-w/2>1/1000+(5/2)(17/10000)=21/4000\), completing (I3).

## 4. A weighted cut inequality

Set \(q=\int Zv\). Since \(Z\ge W\),

\[
0<y\le\min(q,z-q,w/2).
\]

The kernel inequality gives \(B\ge18q(z-q)\). If
\(m=\min(q,z-q)\), then \(q(z-q)=m(z-m)\). Splitting at \(m=w/2\),
using the monotonicity of \(m(z-m)\) on \([0,z/2]\), yields

\[
B\ge18(z-w/2)y>\frac{189}{2000}y.
\tag{I8}
\]

Thus \(14B>(1323/1000)y\).

Finally, \(\tan L>L+L^3/3\) implies
\(A_7<\pi/4-\pi^3/2352<11/14-27/2352<39/50\).
Also \(H_7=b_0-w/2>241/200-3/2000>6/5\), using
\(\sqrt2>141/100\). These bounds and \(w<3/1000\) give

\[
\begin{aligned}
A_7\left(\frac{2y}{H_7}+\frac{y^2}{H_7^2}\right)
&\le A_7\left(\frac2{H_7}+\frac{w}{2H_7^2}\right)y\\
&<\frac{39}{50}\left(\frac53+\frac1{960}\right)y
=\frac{20813}{16000}y
<\frac{1323}{1000}y.
\end{aligned}
\]

Together with (I1), (I2), and (I8), this proves

\[
\frac{\min_T A(T)}{A(K_v)}
\le\frac{(H_7+y)^2}{A_7+14B}
\le\frac{H_7^2}{A_7}=C_{7,\mathrm{iso}}.
\]

The inequality is strict when \(y>0\). If \(y\le0\), equality requires
\(B=0\), hence \(v=0\) or \(v=1\) almost everywhere. Those bodies are
congruent regular Reuleaux heptagons. This proves both sharpness and uniqueness
throughout the full dihedrally sevenfold symmetric constant-width class.

# Strict local extremality among irregular Reuleaux heptagons

## Statement and scope

Let \(R_7\) be the regular Reuleaux heptagon of width one. Among sufficiently
nearby width-one Reuleaux heptagons with the same arc-incidence pattern,
\(R_7\) is a **strict local maximizer**, modulo rigid motions, of

\[
\mathcal R(K)=
\frac{\min\{A(T):K\subseteq T,\ T\text{ isosceles right}\}}{A(K)}.
\]

The proof is analytic. It rules out every sufficiently small nonrigid
seven-vertex deformation, rather than only a selected symmetric family. It
does not prove global extremality, nor does it cover all nearby constant-width
bodies with arbitrarily many arcs.

## 1. Vertex velocities and their four nonrigid modes

Put \(p=\pi/7\), \(R=1/(2\cos(p/2))\), and identify the plane with the
complex numbers. The regular vertices are

\[
P_j=R e^{2ijp},\qquad j\in\mathbb Z/7\mathbb Z.
\]

For a nearby Reuleaux heptagon, the seven diameter edges have the same
incidence pattern \(|P_{j+3}-P_j|=1\). Write a tangent velocity in rotating
coordinates as

\[
V_j=e^{2ijp}(a_j+i b_j),\qquad a_j,b_j\in\mathbb R.
\]

Differentiating the seven diameter constraints gives

\[
\boxed{b_{j+3}-b_j=-\cot(p/2)(a_{j+3}+a_j).}
\tag{L1}
\]

For a Fourier mode \(a_j=Ae^{2ikjp}\), equation (L1) gives

\[
b_j=i\lambda_k A e^{2ikjp},\qquad
\lambda_k=\cot(p/2)\cot(3kp),\qquad k\ne0.
\tag{L2}
\]

At \(k=0\), the radial coefficient vanishes and the tangential coefficient
is free; this is rotation. Since \(\lambda_1=1\), the conjugate modes
\(k=1,6\) are translations. The remaining conjugate pairs \(k=2,5\) and
\(k=3,4\) give exactly four real nonrigid tangent dimensions. The diameter
constraint Jacobian has rank seven, so the implicit function theorem provides
a smooth local four-dimensional shape chart after removing rigid motions.

## 2. Seven active isosceles orientations

Write the shifted isosceles-leg variation as

\[
\widetilde g(\phi)=\sqrt2 f(\phi)-f(\phi-\pi/4)-f(\phi+\pi/4),
\qquad f=h-\tfrac12.
\]

For \(R_7\), let \(b\in(p/4,p/2)\) be the positive maximum location computed
in the exact isosceles enclosure theorem. Explicitly,

\[
b=\arctan\frac{2\cos(p/2)\sin(p/4)}
{\sqrt2-2\sin(p/2)\sin(p/4)}.
\]

The seven angles \(\phi_j=b+2jp\) all satisfy
\(\widetilde g(\phi_j)=G_7=\|\widetilde g\|_\infty\). At \(\phi_0\), the
three contacts are respectively the vertex \(P_0\), the circular arc centered
at \(P_3\), and the vertex \(P_1\). All are strictly inside their support
pieces. The same contacts, with cyclic index shifts, remain valid under a
sufficiently small perturbation.

Let \(\ell_j\) be the first variation of \(\widetilde g(\phi_j)\), keeping
the orientation fixed. Direct differentiation of these three support values
gives

\[
\begin{aligned}
\ell_j={}&\sqrt2(a_j\cos b+b_j\sin b)\\
&+a_{j+3}\cos(b-3p/4)+b_{j+3}\sin(b-3p/4)\\
&-a_{j+1}\cos(b-p/4)-b_{j+1}\sin(b-p/4).
\end{aligned}
\tag{L3}
\]

The sign in the middle line comes from the identity
\(b-\pi/4-6p=b-\pi-3p/4\).

## 3. An exact full-rank certificate

On the Fourier mode (L2), the multiplier in (L3) is

\[
\begin{aligned}
M_k={}&\sqrt2(\cos b+i\lambda_k\sin b)\\
&+e^{6ikp}\bigl(\cos(b-3p/4)+i\lambda_k\sin(b-3p/4)\bigr)\\
&-e^{2ikp}\bigl(\cos(b-p/4)+i\lambda_k\sin(b-p/4)\bigr).
\end{aligned}
\tag{L4}
\]

Translations and rotation give zero, as they must. We show that both
nonrigid multipliers are nonzero by proving their real parts positive.

Set \(X=b-3p/4\in(-p/2,-p/4)\) and
\(Y=b-p/4\in(0,p/4)\).

For \(k=2\),
\(\lambda_2=-\cot(p/2)\cot p<0\), and

\[
\Re M_2=\sqrt2\cos b+\cos2p\cos X
+\lambda_2\sin2p\sin X
-\cos4p\cos Y+\lambda_2\sin4p\sin Y.
\]

Every term except the last is positive. Also
\(|\lambda_2|<2/p^2<10\): use \(\cot x<1/x\) and
\(p^2>1/5\), the latter following from \(\pi>157/50\). Since
\(b<p/2<9/40\) and \(Y<p/4<9/80\),

\[
\Re M_2>
\frac75\left(1-\frac12\left(\frac9{40}\right)^2\right)
-10\frac9{80}
=\frac{3833}{16000}>0.
\tag{L5}
\]

For \(k=3\), \(\lambda_3=\cot(p/2)\cot2p>0\), and

\[
\Re M_3=\sqrt2\cos b+\cos4p\cos X
-\lambda_3\sin4p\sin X
-\cos6p\cos Y+\lambda_3\sin6p\sin Y.
\]

All terms except \(\cos4p\cos X\) are positive. Consequently

\[
\Re M_3>\sqrt2\cos b-1>0,
\tag{L6}
\]

because \(b<p/2<\pi/4\).

Equations (L5)--(L6) prove that the map from the four nonrigid tangent
coordinates to \((\ell_0,\ldots,\ell_6)\) is injective. No numerical
determinant or rank test is needed.

Moreover,

\[
\sum_{j=0}^{6}\ell_j=0.
\tag{L7}
\]

All nonconstant Fourier modes sum to zero. The remaining rotational mode
also gives zero because \(b\) is a stationary orientation for
\(\widetilde g\). It follows that every nonzero nonrigid tangent direction
satisfies

\[
\max_j\ell_j>0.
\tag{L8}
\]

By compactness of the unit sphere in the four-dimensional tangent space,
there is a constant \(c_0>0\) such that the left side of (L8) is at least
\(c_0\) times the norm of that direction.

## 4. Why the ratio strictly decreases

The area has zero first variation at the regular heptagon. One direct proof
uses curvature: a Reuleaux-polygon deformation moves the finitely many
switches of its zero-one curvature. Its first curvature variation is a sum
of point masses at the switches. At every switch of the regular heptagon,
\(h=1/2\), so \(f=0\). The area derivative, proportional to
\(\int f\,\delta r\), is therefore zero.

Let \(y\in\mathbb R^4\) be smooth local coordinates for shape, with
\(y=0\) the regular heptagon. Then

\[
A(K_y)=A_7+O(\|y\|^2).
\]

Evaluating \(\widetilde g_y\) at the seven fixed active orientations gives

\[
G(K_y)\ge G_7+c_0\|y\|-O(\|y\|^2).
\]

Since the optimal isosceles enclosure area is
\((\beta-G(K_y))^2/2\), its numerator decreases to first order while the
denominator changes only to second order. Thus, for all sufficiently small
nonzero \(y\),

\[
\mathcal R(K_y)<\mathcal R(R_7)
=1.8841974735258338\ldots.
\]

This proves the strict local theorem. The global proximity and full-body
rigidity arguments in the following sections extend the conclusion to all
constant-width bodies, including different curvature-switch patterns.

# An unconditional spectral proximity theorem for isosceles-right enclosures

## Statement and scope

For a planar body of constant width one, let \(R_{\mathrm{iso}}(K)\) be the minimum
area of a containing isosceles right triangle divided by \(A(K)\). Write
\(r=h+h''-1/2\), and normalize its complex Fourier coefficients by

\[
r_n=\frac1\pi\int_0^{2\pi}r(\theta)e^{-in\theta}\,d\theta.
\]

Thus \(|r|\le1/2\), \(r_1=0\), only odd harmonics occur, and a cosine of
amplitude \(a\) has coefficient \(a\). Let

\[
M=\frac2\pi,\qquad \varepsilon=M-|r_7|.
\]

**Theorem.** If

\[
R_{\mathrm{iso}}(K)\ge C_{7,\mathrm{iso}}
=1.8841974735258338\ldots,
\]

the exact isosceles enclosure ratio of the regular Reuleaux heptagon, then

\[
\boxed{G<\frac1{500},\qquad
0\le\varepsilon<\frac1{500}.}
\tag{P1}
\]

Here \(G\) is the oscillation norm defined below. No symmetry, finite-arc,
or finite-contact assumption is imposed on \(K\). The conclusion is a
proximity statement about the seventh curvature coefficient; it does not by
itself assert local or global optimality of the heptagon.

The proof uses the octagonal coefficient inequalities and the joint seventh-
and ninth-harmonic inequality already proved in
the preceding sections, and the explicit heptagon kernel
in the dihedral isosceles section above. All additional steps are proved below. The
accompanying `global_isosceles_proximity_audit.py` certifies every numerical
comparison with rational interval endpoints, using the elementary operations
in `d7_rational_audit.py`.

## 1. Normalization and exact heptagon constants

Put

\[
s=\sqrt2,\qquad \beta=1+1/s,\qquad L=\pi/14.
\]

The leg length of the supporting isosceles right triangle at orientation
\(t\) is

\[
F(t)=s h(t+\pi/4)+h(t+\pi)+h(t+3\pi/2)=\beta+g(t).
\]

Since \(g(t+\pi)=-g(t)\), setting \(G=\|g\|_\infty\) gives

\[
R_{\mathrm{iso}}(K)=\frac{(\beta-G)^2}{2A(K)}.
\tag{P2}
\]

Set \(\delta=\pi/4-A(K)\). The exact Fourier area formula is

\[
\delta=\frac\pi2\sum_{n\ge3,\ n\ \mathrm{odd}}
\frac{|r_n|^2}{n^2-1},\qquad
\sum_{n\ge3,\ n\ \mathrm{odd}}|r_n|^2\le\frac12.
\tag{P3}
\]

The heptagon constants needed here are

\[
\begin{aligned}
A_7&=\frac{\pi-7\tan L}{2},\\
G_7&=\frac{\sqrt{2+4\sin^2(L/2)-4s\sin L\sin(L/2)}}{2\cos L}
-\frac1s,\\
C_{7,\mathrm{iso}}&=\frac{(\beta-G_7)^2}{2A_7}.
\end{aligned}
\tag{P4}
\]

In particular \(G_7=0.001530486739870787\ldots\), and the exact certificate
below verifies \(C_{7,\mathrm{iso}}>1.884197\).

## 2. Preliminary localization

Define

\[
\begin{gathered}
E_*=(2+s)/8,\quad
B=\left(\frac{4552417071303563}{7083376759800000}\right)^2,\\
a=\frac{\pi E_*}{448}+\frac{9\pi B}{2240},\quad
\xi=\pi/240,\quad \eta=\pi(s-1)/8,\quad D_0=\pi/4-a,\\
G_c=\frac1{112s}.
\end{gathered}
\]

The established projected-energy and joint-harmonic inequalities give

\[
A(K)\ge D_0-\xi x^2-\eta G,
\qquad x=|r_7|,\quad 0\le G\le G_c.
\tag{P5}
\]

For completeness, the established large-\(G\) estimate is

\[
\delta\le\frac\pi{192}+\frac{3\pi}{2}G^2,
\qquad \delta\le\frac\pi{32}.
\]

On \([G_c,\sqrt{5/288}]\), the ratio obtained from the first inequality has
at most one stationary point, a minimum. Its endpoint values are less than
\(1.882\). Beyond \(\sqrt{5/288}\), the second bound gives a decreasing
ratio. Thus a competitor with ratio at least \(C_{7,\mathrm{iso}}\) has \(G<G_c\).

The rational function

\[
R_{\mathrm{old}}(x,G)=\frac{(\beta-G)^2}
{2(D_0-\xi x^2-\eta G)}
\]

increases with \(x\in[0,M]\) and decreases with \(G\in[0,G_c]\). For the
second assertion, the sign condition is

\[
2(D_0-\xi x^2)-\eta\beta-\eta G>0;
\]

its value is greater than one even at \((x,G)=(M,G_c)\). Exact comparisons
give

\[
\begin{aligned}
R_{\mathrm{old}}(M,0.002)&<1.884095<C_{7,\mathrm{iso}},\\
R_{\mathrm{old}}(M-0.1,0)&<1.883974<C_{7,\mathrm{iso}}.
\end{aligned}
\]

Consequently every possible competitor satisfies

\[
G<0.002,\qquad \varepsilon<0.1.
\tag{P6}
\]

## 3. Aliasing around the reference heptagon

Rotate \(K\) so that \(r_7=-x\) is real. Let

\[
r^{(7)}(\theta)=-\tfrac12\operatorname{sign}\cos7\theta,
\qquad d=r-r^{(7)}.
\]

The box constraint \(|r|\le1/2\) implies

\[
d(\theta)=\operatorname{sign}(\cos7\theta)v(\theta),
\quad 0\le v\le1,\quad
\frac1\pi\int_0^{2\pi}v|\cos7\theta|\,d\theta=\varepsilon.
\tag{P7}
\]

In particular \(d_7=\varepsilon\). For every integer \(n\),

\[
d_{n+14}+d_n
=\frac2\pi\int_0^{2\pi}
d(\theta)\cos7\theta\,e^{-i(n+7)\theta}\,d\theta,
\qquad |d_{n+14}+d_n|\le2\varepsilon.
\tag{P8}
\]

The reference coefficients vanish away from odd multiples of seven.
Taking \(n=-5,1,3\), and using \(r_1=0\), yields

\[
|r_9+\overline{r_5}|\le2\varepsilon,\qquad
|r_{15}|\le2\varepsilon,\qquad
|r_{17}+r_3|\le2\varepsilon.
\tag{P9}
\]

The visible support-function coefficients are at most \(kG\), where the
octagonal coefficient lemma gives

\[
k=\frac{4(s-1)}{\pi s}.
\]

Consequently

\[
|r_3|\le8kG,\quad |r_5|\le24kG,
\quad |r_9|\le24kG+2\varepsilon,
\quad |r_{17}|\le8kG+2\varepsilon.
\tag{P10}
\]

## 4. A lower bound on the enclosure oscillation

Average \(K\) over the dihedral group generated by rotation through
\(2\pi/7\) and reflection about the chosen seventh-harmonic axis. This is
a Minkowski average; call it \(\overline K\). The norm \(G\) is convex and
invariant under those isometries, so \(G(K)\ge G(\overline K)\).
The reference \(r^{(7)}\) is invariant under this group. The averaged
version \(\overline v\) of \(v\) satisfies

\[
\varepsilon=\frac{28}{\pi}\int_0^L
\overline v(u)\cos7u\,du.
\tag{P11}
\]

Let

\[
\begin{aligned}
K_0(u,t)&=\frac{\cos(\min(u,t))\sin(L-\max(u,t))}{\cos L},\\
t&=\arctan\frac{2\cos L\sin(L/2)}{s-2\sin L\sin(L/2)},\\
x_1&=t-L/2,\qquad x_2=3L/2-t,\\
W(u)&=\frac{sK_0(t,u)-K_0(x_1,u)+K_0(x_2,u)}s.
\end{aligned}
\]

Evaluation at the heptagon's active triangle gives the lower bound

\[
G\ge G_7-s\int_0^L W(u)\overline v(u)\,du.
\tag{P12}
\]

We claim

\[
W(u)\le\frac3{20}\cos7u\quad(0\le u\le L).
\tag{P13}
\]

Here is a short analytic certificate. On each interval cut out by
\(0,x_1,t,x_2,L\), \(W''+W=0\). Therefore
\(U=W/\cos7u\) has \(U''=48U>0\) at every positive interior stationary
point. Its positive maximum must occur at an interval endpoint or in the
limit at \(L\). The values at \(0,x_1\) are negative. The heptagon kernel
estimates already proved in the dihedral isosceles section above give

\[
t<0.160,\quad x_1<0.047,\quad
W(t)\le(27/500)\cos t,\quad
W(u)=(1+w)\sin(L-u)\ (u\ge x_2),\quad w<0.003.
\]

Thus

\[
\begin{aligned}
\frac{W(t)}{\cos7t}
&<\frac{27/500}{1-1.12^2/2}<\frac3{20},\\
\frac{W(x_2)}{\cos7x_2}
&=\frac{(1+w)\sin x_1}{\sin7x_1}
<\frac{1.003}{7-(343/6)(.047)^2}<\frac3{20},\\
\lim_{u\uparrow L}\frac{W(u)}{\cos7u}
&=\frac{1+w}{7}<\frac{1.003}{7}<\frac3{20}.
\end{aligned}
\]

This proves (P13). Combining (P11)--(P13) yields

\[
\boxed{G\ge\max(0,G_7-\kappa\varepsilon),
\qquad \kappa=\frac{3\pi s}{560}.}
\tag{P14}
\]

Only evaluation at one triangle of the averaged body was used; the argument
does not assume that averaging improves the enclosure-to-area ratio.

## 5. First proximity stage: \(\varepsilon<0.007\)

The invisible frequencies are \(7,9,15,17,23,\ldots\); their total curvature
energy \(E\) is at most \(E_*\). After retaining the first four, use
\(23^2-1=528\) for the tail. The visible energy contribution is at most

\[
\frac{\pi G}{4}\sqrt{(2-s)(1/2-E)}.
\]

The sum of this term and \(\pi E/(2\cdot528)\) increases on
\([0,E_*]\) whenever \(G\le s/528\), a condition guaranteed by (P6).
Putting \(E=E_*\), using (P9)--(P10), and writing

\[
c_j=\frac1{j^2-1}-\frac1{528}
\quad(j=7,9,15,17),
\]

gives

\[
\begin{aligned}
\delta\le D(\varepsilon,G):=\frac\pi2\big[&E_*/528
+c_7(M-\varepsilon)^2
+c_9(24kG+2\varepsilon)^2\\
&+4c_{15}\varepsilon^2
+c_{17}(8kG+2\varepsilon)^2\big]+\eta G.
\end{aligned}
\tag{P15}
\]

Let

\[
\mathcal R(\varepsilon,G)=
\frac{(\beta-G)^2}{2(\pi/4-D(\varepsilon,G))}.
\]

This function decreases strictly with \(G\) on
\([0,.1]\times[0,.002]\). Indeed the exact certificate establishes
\(D<.02\) and \(D_G<1/4\) there. The first follows by convexity from the
four vertices of the rectangle; the second follows by monotonicity from
\((.1,.002)\). Since \(\beta<12/7\) and \(\pi>3\),

\[
D_G(\beta-G)-2(\pi/4-D)<3/7-1.46<0,
\]

which is the required derivative sign.

Substitute the lower bound
\(g_*(\varepsilon)=\max(0,G_7-\kappa\varepsilon)\). On each of the two
affine branches, the numerator is one half the square of an affine function
\(n\), and the denominator before that factor is a positive concave
quadratic \(d\). The identity

\[
\left(\frac{n^2}{2d}\right)''
=\frac{(n'd-nd')^2}{d^3}-\frac{n^2d''}{2d^2}\ge0
\tag{P16}
\]

proves convexity. The breakpoint lies at
\(e_*=G_7/\kappa\in(.064,.065)\). Therefore the maximum on
\([.007,.1]\) occurs at one of three endpoints. Their exact rational upper
bounds are

| \(\varepsilon\) | \(G\) used | Upper bound for \(\mathcal R\) |
|---|---:|---:|
| \(.007\) | \(G_7-.007\kappa\) | \(1.884186\) |
| \(e_*\) | \(0\) | \(1.882566\) |
| \(.1\) | \(0\) | \(1.881025\) |

All are smaller than \(C_{7,\mathrm{iso}}>1.884197\). Hence every competitor
satisfies \(\varepsilon<.007\).

## 6. Second proximity stage: \(\varepsilon<0.002\)

Repeated use of the same alias identity supplies sharper simultaneous
amplitude bounds without any numerical optimization. Set
\(N=71^2-1=5040\). For each odd \(3\le n\le69\), define
\(b_n=b_n(\varepsilon,G)\) as follows:

\[
\begin{array}{ll}
b_7=M-\varepsilon, & n=7,\\[2pt]
b_n=M/j+(j-2)\varepsilon, & n=7j,\quad j\ge3\text{ odd},\\[2pt]
b_n=c_{|m|}G+2j\varepsilon,
& n=m+14j,\quad m\in\{-5,-3,-1,1,3,5\},
\end{array}
\tag{P17}
\]

where in the last line the representation is unique and
\(c_1=0,c_3=8k,c_5=24k\). This use of \(c_m\) is local to (P17) and is
independent of the four tail weights in (P15).

For the last line, all reference coefficients vanish, so repeated (P8)
immediately gives \(|r_n|\le b_n\). For a multiple \(n=7j\), put
\(q=(j-1)/2\). The reference coefficient is
\(r^{(7)}_{7j}=(-1)^{q+1}M/j\), and repeated (P8), starting from
\(d_7=\varepsilon\), gives

\[
|d_{7j}-(-1)^q\varepsilon|\le(j-1)\varepsilon.
\]

Because \(\varepsilon<.007<2/(11\pi)\le M/j\) for all the multiples
retained here, this implies

\[
|r_{7j}|\le M/j-\varepsilon+(j-1)\varepsilon=b_{7j}.
\]

Parseval (P3), now applied to all frequencies rather than to a projection,
yields

\[
\boxed{\delta\le D_{69}(\varepsilon,G):=
\frac\pi2\left[\frac1{2N}
+\sum_{\substack{3\le n\le69\\n\ \mathrm{odd}}}
b_n(\varepsilon,G)^2
\left(\frac1{n^2-1}-\frac1N\right)\right].}
\tag{P18}
\]

The exact certificate gives \(D_{69}<.02\) and
\((D_{69})_G<1/4\) on \([0,.007]\times[0,.002]\); as before these follow
from corner evaluations and the affine derivative. Thus the corresponding
ratio decreases with \(G\). On \([.002,.007]\), the lower bound (P14) is
the positive affine function \(G_7-\kappa\varepsilon\). Substitution
leaves a convex ratio by (P16), since (P18) is a positive weighted sum of
squares of affine functions. It suffices to check two endpoints:

\[
\begin{aligned}
\frac{(\beta-G_7+.002\kappa)^2}
{2(\pi/4-D_{69}(.002,G_7-.002\kappa))}
&<1.884195,\\
\frac{(\beta-G_7+.007\kappa)^2}
{2(\pi/4-D_{69}(.007,G_7-.007\kappa))}
&<1.884077.
\end{aligned}
\]

Both are strictly below \(C_{7,\mathrm{iso}}>1.884197\). This excludes the
remaining interval \([.002,.007]\) and proves (P1).

## 7. Reproducibility of the strict comparisons

Run

```text
python global_isosceles_proximity_audit.py
```

The script uses exact `Fraction` endpoints. Its imported elementary
interval implementation bounds \(\pi\) by Machin's formula with alternating
arctangent remainders, square roots by integer square-root brackets, and
sine and cosine by alternating Taylor bounds. Floats appear only when
displaying the final intervals; every assertion is a rational comparison.

For orientation, the two final endpoint values are
\(1.884193218393833\ldots\) and \(1.884076174747856\ldots\).
No search, mesh, unchecked remainder, or fitted coefficient enters (P18).


# Full-body quantitative rigidity near the regular Reuleaux heptagon

## Statement

Let \(K\) have constant width one, let \(x\) be the amplitude of its seventh
curvature harmonic, and let \(G\) be the supremum norm of its centered
isosceles-leg function. Put \(\varepsilon=2/\pi-x\). If

\[
0\le\varepsilon<1/500,\qquad G<1/500,
\tag{Q1}
\]

then its minimum isosceles-right enclosure ratio is at most that of the
regular Reuleaux heptagon. Equality holds only for a congruent regular
Reuleaux heptagon. The theorem covers arbitrary measurable curvature
densities, without a finite-arc or symmetry hypothesis.

Combined with the independent global proximity theorem, which places every
potential competitor in (Q1), this proves the unrestricted sharp isosceles
theorem. This note keeps that global proximity input separate.

## 1. Reference body, distance moment, and energy

Write \(p=\pi/7\), \(L=p/2\), and rotate coordinates so that the seventh
coefficient of the centered curvature \(r=\rho-1/2\) is \(-x\cos7\theta\),
with zero sine coefficient. The reference regular heptagon has

\[
r_7(\theta)=-\tfrac12\operatorname{sign}(\cos7\theta).
\]

Thus

\[
w=r-r_7=\sigma v,\qquad
\sigma=\operatorname{sign}(\cos7\theta),\quad 0\le v\le1.
\]

Both \(w\) and \(r_7\) are antipodal, while \(v\) has period \(\pi\).
Let \(d(\theta)\) be the distance to the nearest curvature switch of the
reference heptagon, and define

\[
T=\int_0^{2\pi}d(\theta)v(\theta)\,d\theta.
\]

Phase alignment gives

\[
\pi\varepsilon=\int v|\cos7\theta|.
\]

Since \(|\cos7\theta|=\sin(7d(\theta))\ge14d(\theta)/\pi\),

\[
T\le\frac{\pi^2}{14}\varepsilon<\frac1{700}.
\tag{Q2}
\]

Let \(\mathcal K=-(D^2+1)^{-1}\) on the odd Fourier subspace with the first
harmonic removed. Define

\[
E=\frac12\int w\mathcal K w\ge0.
\]

With \(f_7=h_7-1/2\), the exact area expansion is

\[
A(K)=A_7+\int |f_7|v-E.
\tag{Q3}
\]

The translation moments of \(w\) vanish, and phase alignment also gives
\(\int w\sin7\theta=0\).

## 2. The active-triangle calibration

Let \(t\in(L/2,L)\) be the positive maximum location of the regular
heptagon's leg variation, and use its fourteen active positive maxima

\[
\phi_j^{\pm}=\pm t+2jp,\qquad j=0,\ldots,6.
\]

The shifted leg function is

\[
g(\phi)=\sqrt2 f(\phi)-f(\phi-\pi/4)-f(\phi+\pi/4).
\]

Let \(\bar g\) be the average of its values at these fourteen fixed angles,
and put

\[
\gamma=G-\bar g\ge0.
\tag{Q4}
\]

Let \(G_7\) be the reference leg oscillation,
\(S=\beta-G_7\), \(H_7=S/\sqrt2\), and
\(\kappa=2A_7/S\). The D7 Green kernel and signed triangle weight are

\[
K_D(u,z)=\frac{\cos(\min(u,z))\sin(L-\max(u,z))}{\cos L},
\]

\[
x_1=t-L/2,\quad x_2=3L/2-t,\qquad
W(u)=\frac{\sqrt2K_D(t,u)-K_D(x_1,u)+K_D(x_2,u)}{\sqrt2}.
\]

Let \(\bar v\) be the D7 average of \(v\), restricted to \([0,L]\).
Linearity of the fourteen-point average gives

\[
\bar g-G_7=-\sqrt2\int_0^L W\bar v.
\]

Consequently

\[
\int|f_7|v+\kappa(G-G_7)
=28\int_0^L q(u)\bar v(u)\,du+\kappa\gamma,
\tag{Q5}
\]

where

\[
q(u)=f_7(u)-\frac{A_7}{14H_7}W(u).
\]

The scalar bounds from the D7 isosceles proof imply

\[
\boxed{q(u)\ge\frac1{20}(L-u),\qquad 0\le u\le L.}
\tag{Q6}
\]

Here is an independent endpoint verification. Put \(c=A_7/(14H_7)<13/280\).
On each interval with endpoints \(0,x_1,t,x_2,L\),
\(q''=-q-1/2<0\), because \(f_7\ge0\), \(W\le.054\), and \(c<.047\).
Thus \(q-(L-u)/20\) is concave on each interval, and only its endpoints
need checking. At \(0,x_1\), \(W<0\) and
\(f_7(u)/(L-u)>.055\). At \(t\),
\(f_7(t)/(L-t)>.095\) and \(W(t)/(L-t)<27/32\), whence
\(.095-(13/280)(27/32)>.05\). At \(x_2\), write \(d=x_1<.047\) and use

\[
\frac{q(x_2)}d=
\frac{\sin d}d\left[\frac{\tan L-\tan(d/2)}2-c(1+w_D)\right],
\quad w_D=2G_7/\sqrt2<.003.
\]

The bounds \(\tan L>.227\), \(\tan(d/2)<.024\), and
\(\sin d/d>.99\) make this greater than \(.05\). The final endpoint is
zero. All scalar bounds used here follow from the rational intervals already
proved in the D7 isosceles note. For example,
\(f_7(u)=\tfrac12\sin d[\tan L-\tan(d/2)]\), with \(d=L-u\), verifies
the stated estimates directly.

The same D7 envelope gives \(|W(u)|\le1.01(L-u)\). Hence

\[
|\bar g-G_7|\le\frac{\sqrt2\,1.01}{28}T<.055T.
\]

Since \(G_7>.0015\), equations (Q1)--(Q2) give

\[
0\le\gamma<.002-.0015+.055/700<3/5000.
\tag{Q7}
\]

## 3. A ratio-expansion simplification

The visible frequencies \(n\equiv3,5\pmod8\) satisfy the exact identity

\[
\sum_{n\ge3,\ n\equiv3,5\ (8)}\frac1{n^2-1}=\frac\pi{16}.
\]

Fourier Cauchy--Schwarz therefore gives

\[
\|g-g_7\|_\infty^2\le E,
\qquad |G-G_7|^2\le E.
\tag{Q8}
\]

Let \(C_7=S^2/(2A_7)\) be the exact reference ratio. By (Q3), proving
\(\mathcal R(K)\le C_7\) is equivalent to

\[
\int|f_7|v+\kappa(G-G_7)
\ge E+\frac{(G-G_7)^2}{2C_7}.
\]

Equations (Q5)--(Q8) reduce the problem to

\[
\left(1+\frac1{2C_7}\right)E
\le\frac T{20}+\kappa\gamma.
\tag{Q9}
\]

We use the safe rational bounds
\(1+1/(2C_7)<633/500\) and \(\kappa>9/10\).
They follow from the exact heptagon formulas and the loose evaluations
\(C_7>1.884\), \(A_7>.7719\), and \(\beta<1.708\); for the second bound,
use \(\kappa=2A_7/(\beta-G_7)>2A_7/\beta\). These evaluations, as well as
\(G_7>.0015\) used above, are covered by the same rational sine, cosine,
and square-root bounds used in the exact heptagon and proximity proofs.

## 4. Switch masses and localized primitives

Partition the circle into fourteen switch-centered cells

\[
C_j=[jp,(j+1)p],\qquad \tau_j=(j+1/2)p.
\]

Let \(m_j=\int_{C_j}w\); antipodality gives \(m_{j+7}=-m_j\). Put

\[
\mu=\sum_{j=0}^6m_j(\delta_{\tau_j}-\delta_{\tau_j+\pi}),
\qquad \eta=w-\mu.
\]

The signed measure \(\eta\) has zero mass in every cell. Its antipodal
primitive \(P\), chosen to vanish at all cell endpoints, is localized to
those cells. In each cell it has one sign: the two halves are one-sign
primitive tents, possibly with a jump at the central switch. Direct
integration gives

\[
\int|P|=T.
\]

If the left and right curvature masses in a cell are \(a_j,b_j\ge0\), then
\(m_j=\pm(a_j-b_j)\), while its distance moment obeys
\(T_j\ge(a_j^2+b_j^2)/2\), because \(v\le1\). Thus

\[
\|P\|_{\infty,C_j}\le\max(a_j,b_j)
\le\sqrt{T_j}+|m_j|/2.
\]

Writing \(m_{\max}=\max|m_j|\), we obtain the crucial unbalanced-tent bound

\[
\int P^2\le T^{3/2}+\frac{m_{\max}}2T.
\]

Fourier comparison \((n^2-1)^{-1}\le(9/8)n^{-2}\), for odd \(n\ge3\),
then gives

\[
E_\eta:=\tfrac12\langle\eta,\mathcal K\eta\rangle
\le\frac9{16}T^{3/2}+\frac9{32}m_{\max}T.
\tag{Q10}
\]

This step includes the mass-dependent term; it does not assume balanced
left and right curvature masses.

## 5. Recovering the four point-mass amplitudes

For an antipodal measure \(\nu\), use the complex coefficient
\(z_n(\nu)=\pi^{-1}\int e^{-in\theta}\,d\nu\). For \(\mu\),

\[
z_n(\mu)=\frac2\pi\sum_{j=0}^6m_j e^{-in\tau_j},
\qquad z_{n+14}(\mu)=-z_n(\mu).
\]

Let \(c_n=|z_n(\mu)|\), \(n=1,3,5,7\). The seventh coefficient is purely
imaginary. Closure and phase alignment, followed by integration by parts
against \(\eta=P'\), give

\[
c_1\le T/\pi<T/3,\qquad c_7\le7T/\pi<7T/3.
\tag{Q11}
\]

For the other two amplitudes, use the seven active angles \(t+2jp\).
Their mean need not equal the fourteen-point mean, but its gap below \(G\)
is at most \(2\gamma\). A zero-mean seven-vector whose entries are at most
\(2\gamma\) has every normalized real Fourier coefficient amplitude at
most \(4\gamma\): subtract \(2\gamma\) from all entries and use their
zero sum.

The curvature-to-leg convolution kernel is even and antipodal, and on
\([0,\pi/2]\) is

\[
k(u)=
\begin{cases}
(\sin u-\tfrac12\cos u)/(2\sqrt2),&0\le u\le\pi/4,\\
\cos u/(4\sqrt2),&\pi/4\le u\le\pi/2.
\end{cases}
\]

It has Lipschitz constant \(\sqrt{5/32}<2/5\). The leg function produced
by \(\eta=P'\) therefore has norm at most \((2/5)T\), and each of its
seven-point Fourier amplitudes is at most \((4/5)T\).

The point-mass response multipliers for the two nonrigid alias classes are

\[
\mathcal A_n=-2\sqrt2
\sum_{\substack{k\in\mathbb Z\\n+14k\equiv3,5\ (8)}}
\frac{(-1)^k e^{i(n+14k)t}}{(n+14k)^2-1},\qquad n=3,5.
\]

The elementary scalar certificate in the appendix below proves

\[
|\mathcal A_3|>1/3,\qquad |\mathcal A_5|>1/9.
\tag{Q12}
\]

Only the corresponding alias class contributes to each sampled Fourier
coefficient. Consequently,

\[
\boxed{c_3\le\frac{12}{5}T+12\gamma,\qquad
c_5\le\frac{36}{5}T+36\gamma.}
\tag{Q13}
\]

Discrete Fourier inversion on the seven switches also gives

\[
m_{\max}\le\frac\pi7(c_1+c_3+c_5+c_7/2)
\le\frac{1221}{245}T+\frac{1056}{49}\gamma.
\tag{Q14}
\]

## 6. Point-mass energy and cross term

The four alias classes are orthogonal for the energy. Their exact denominator
sums are

\[
\begin{aligned}
S_1&=(1-p\cot p)/4,\\
S_3&=p(\cot p-\cot2p)/4,\\
S_5&=p(\cot2p-\cot3p)/4,\\
S_7&=p\cot3p/4.
\end{aligned}
\]

The first sum omits the deleted first harmonic; the seventh sum counts each
positive frequency once. The scalar certificate in the appendix gives

\[
\boxed{E_\mu\le .027c_1^2+.226c_3^2+.101c_5^2+.041c_7^2.}
\tag{Q15}
\]

Here and below terminating decimals denote exact rationals.

The full-circle energy kernel is, for \(0\le u\le\pi\),

\[
\mathcal K(u)=\frac{\cos u+(2u-\pi)\sin u}{4\pi},
\]

extended evenly and antipodally. Its derivative has absolute value at most
\(1/4\). For the first alias class this gives the potential derivative bound
\((\pi/2)c_1\). For classes three and five, solving between adjacent switch
atoms gives the complex derivative

\[
-A_n\sin u+B_n\cos u,\quad
A_n=\frac{p\sin p}{2(\cos p-\cos np)},\quad
B_n=-\frac p2+i\frac{p\sin np}{2(\cos p-\cos np)}.
\]

Thus its norm is at most \(\sqrt{A_n^2+|B_n|^2}\), which is less than
\(.42\) for \(n=3\) and \(.27\) for \(n=5\). The seventh class has half
the source amplitude and derivative norm at most
\(p/(4\cos(p/2))<.12\). Therefore

\[
\| (\mathcal K\mu)'\|_\infty
\le\frac\pi2c_1+.42c_3+.27c_5+.12c_7.
\]

Integration by parts against \(\eta=P'\) yields

\[
|\langle\mu,\mathcal K\eta\rangle|
\le T\left(\frac\pi2c_1+.42c_3+.27c_5+.12c_7\right).
\tag{Q16}
\]

This is the single cross term in
\(E=E_\mu+E_\eta+\langle\mu,\mathcal K\eta\rangle\).

Substitution of (Q11), (Q13), and (Q14) into (Q10), (Q15), and (Q16) gives

\[
\begin{aligned}
E\le\frac9{16}T^{3/2}
&+\frac{105145777}{8820000}T^2
+\frac{527958}{6125}\gamma T
+\frac{4086}{25}\gamma^2\\
&\le\boxed{\frac9{16}T^{3/2}+12T^2+100\gamma T+200\gamma^2.}
\end{aligned}
\tag{Q17}
\]

For auditing the critical coefficient, its three parts are
\(76093/11250\) from point-mass energy,
\(10989/7840\) from the unbalanced-tent correction, and
\(9859/2625\) from the smooth cross term. Their sum is the displayed
\(105145777/8820000<12\).

## 7. Final absorption and equality

Since \(T<1/700\), we have \(\sqrt T<1/26\). Together with
\(\gamma<3/5000\), equation (Q17) gives

\[
\begin{aligned}
\frac{633}{500}E
&\le \frac{633}{500}\left(\frac9{16\cdot26}+\frac{12}{700}\right)T
+\frac{633}{500}\left(\frac{100}{700}+\frac{600}{5000}\right)\gamma\\
&=\frac{1786959}{36400000}T+\frac{29118}{87500}\gamma\\
&<\frac T{20}+\frac9{10}\gamma.
\end{aligned}
\]

This proves (Q9). If the curvature differs from the reference on a set of
positive measure, then \(T>0\), and the final inequality is strict. If
\(T=0\), then \(v=0\) almost everywhere, so the body is the reference
heptagon up to translation and the initial phase rotation. This proves the
quantitative full-body rigidity theorem, including its equality statement.

All arguments apply to measurable curvature densities. Point-mass and
primitive calculations may be read directly in the sense of distributions;
the energy sums converge, the Green potentials are Lipschitz, and the
primitive integration-by-parts identities are valid for bounded-variation
functions.


---

# Analytic scalar certificates for the local theorem

## Analytic certificates for switch-mass recovery near the regular Reuleaux heptagon

This note supplies the exact multiplier, alias-energy, and potential-derivative bounds used in the full-body local argument. No numerical matrix inversion is used.

Put \(p=\pi/7\), \(L=p/2\), and let \(b\in(0.158,0.160)\) be the heptagon's positive isosceles active phase. Let

\[
\tau_j=(j+1/2)p,\quad
\mu=\sum_{j=0}^6 m_j(\delta_{\tau_j}-\delta_{\tau_j+\pi}).
\]

For odd \(n\), use the complex real-harmonic amplitude

\[
c_n=\frac2\pi\sum_{j=0}^6 m_j e^{-in\tau_j}.
\]

Thus \(c_{m+14k}=(-1)^k c_m\), \(c_{-m}=\overline{c_m}\), and \(c_7\) is purely imaginary.

### A1. Active seven-point multipliers

For centered support variation \(f=-K*\mu\), put

\[
g(\phi)=\sqrt2 f(\phi)-f(\phi-\pi/4)-f(\phi+\pi/4).
\]

For \(m=3,5\), the discrete Fourier coefficient

\[
d_m=\frac27\sum_{j=0}^6g(b+2jp)e^{-2\pi imj/7}
\]

satisfies \(d_m=\mathcal A_m c_m\), where

\[
\mathcal A_m=2\mathcal B_m,
\qquad
\mathcal B_m=-\sqrt2\sum_{\substack{k\in\mathbb Z\\m+14k\equiv3,5\ (\mathrm{mod}\ 8)}}
\frac{(-1)^k e^{i(m+14k)b}}{(m+14k)^2-1}.
\tag{A1}
\]

The factor follows directly from the support multiplier: it is \(2\sqrt2\) on odd degrees congruent to \(3,5\pmod8\), and zero on the other odd degrees.

#### The third mode

Retain the two terms \(n=3,-11\). Their combined magnitude is

\[
\sqrt2\left|\frac{e^{3ib}}8-\frac{e^{-11ib}}{120}\right|.
\]

Since \(\pi/2<14b<\pi\), its square exceeds \(1/32\), so its magnitude exceeds \(7/40\).

Every other visible absolute degree belongs to one of the four progressions

\[
45+56j,\quad53+56j,\quad59+56j,\quad67+56j,\qquad j\ge0.
\]

For \(a>1\), monotonicity and integration give

\[
\sum_{j\ge0}\frac1{(a+56j)^2-1}
\le\frac1{a^2-1}+\frac1{56(a-1)}.
\]

The sum of these four bounds is exactly

\[
\frac{1136251}{422702280}<\frac1{300}.
\]

Using \(\sqrt2<3/2\), the discarded tail has magnitude less than \(1/200\). Consequently

\[
|\mathcal B_3|>\frac7{40}-\frac1{200}=\frac{17}{100}>\frac16,
\qquad\boxed{|\mathcal A_3|>1/3.}
\tag{A2}
\]

#### The fifth mode

Retain \(n=5,19\). Because \(2\pi/3<14b<\pi\), their combined magnitude has square at least

\[
2\left(\frac1{576}+\frac1{129600}+\frac1{8640}\right)
=\frac{241}{64800}>\left(\frac3{50}\right)^2.
\]

The remaining visible absolute degrees are the four progressions starting at \(37,51,61,75\), with common difference \(56\). The function \(x\mapsto1/(x^2-1)\) is convex on \((1,\infty)\). Midpoint integration therefore yields

\[
\sum_{j\ge0}\frac1{(a+56j)^2-1}
\le\frac1{a^2-1}+\frac1{56(a+27)}.
\]

The sum of the four right sides is

\[
\frac{104591531047}{42722090611200}<\frac1{375}.
\]

Thus the discarded tail is less than \(1/250\), and

\[
|\mathcal B_5|>\frac3{50}-\frac1{250}=\frac7{125}>\frac1{18},
\qquad\boxed{|\mathcal A_5|>1/9.}
\tag{A3}
\]

All phase comparisons here follow already from \(0.158<b<0.160\) and \(3<\pi<22/7\).

### A2. Exact energy of the four mass modes

Let \(E(\mu)=\frac12\int\mu(K*\mu)\), with the odd inverse of \(-\partial_\theta^2-1\), omitting the first harmonic. Parseval and the alias identity give

\[
E(\mu)=\frac\pi2\left(S_1|c_1|^2+S_3|c_3|^2+S_5|c_5|^2+S_7|c_7|^2\right),
\]

where

\[
S_1=\frac{1-p\cot p}{4},\quad
S_3=\frac p4(\cot p-\cot2p),\quad
S_5=\frac p4(\cot2p-\cot3p),\quad
S_7=\frac p4\cot3p.
\tag{A4}
\]

For the first class the degree-one term is omitted. The seventh class is self-conjugate and contributes half of the two-sided alias sum. Formula (A4) follows by partial fractions from

\[
\sum_{k\in\mathbb Z}\frac1{(m+14k)^2-1}
=\frac p4\left[\cot\frac{(m-1)p}{2}-\cot\frac{(m+1)p}{2}\right].
\]

The loose rational bounds

\[
0.4487<p<0.449,\quad
2.076<\cot p<2.077,\quad
0.797<\cot2p<0.798,\quad
0.228<\cot3p<0.229
\]

give

\[
\boxed{\frac\pi2(S_1,S_3,S_5,S_7)<(0.027,0.226,0.101,0.041).}
\tag{A5}
\]

Each coordinate comparison follows by substituting the appropriate endpoints and \(\pi<22/7\). The trigonometric intervals follow from \(3.14159<\pi<3.14160\) and alternating sine/cosine bounds; \(\cot3p=\tan L\) keeps every needed argument below one.

### A3. Potential-derivative bounds

For residue \(m=3,5\), the complex alias potential, between consecutive switch points, has the form

\[
F_m(x)=A_m\cos x+B_m\sin x,
\]

up to a unit complex factor, with

\[
A_m=\frac{p\sin p}{2(\cos p-\cos mp)},\qquad
B_m=-\frac p2+i\frac{p\sin mp}{2(\cos p-\cos mp)}.
\tag{A6}
\]

This follows by solving \(F_m''+F_m=0\) on one cell, imposing the phase change \(e^{imp}\) across a cell and the derivative jump of magnitude \(p\). Hence

\[
\|F_m'\|_\infty\le\sqrt{A_m^2+|B_m|^2}.
\]

Use the elementary bounds

\[
\cos p>0.9009,\quad\sin p<0.434,\quad
\sin L<0.2226,\quad0.9749<\cos L<0.975,
\]

\[
\cos2p>0.6234,\quad\sin2p<0.782,\quad p<0.449.
\]

Since \(\cos3p=\sin L\), \(\sin3p=\cos L\), these imply

\[
A_3<0.144,\quad|\operatorname{Re}B_3|<0.2245,\quad
|\operatorname{Im}B_3|<0.323.
\]

Their squared sum is less than \(0.42^2\). Similarly, using \(\cos5p=-\cos2p\), \(\sin5p=\sin2p\),

\[
A_5<0.065,\quad|\operatorname{Re}B_5|<0.2245,\quad
|\operatorname{Im}B_5|<0.116,
\]

whose squared sum is less than \(0.27^2\).

The self-conjugate seventh class has half the source amplitude; its derivative bound is

\[
\frac p{4\cos L}<0.12.
\]

For the first class one may use the whole-circle kernel

\[
K(x)=\frac{\cos|x|+(2|x|-\pi)\sin|x|}{4\pi},\qquad |x|\le\pi,
\]

extended periodically. Its derivative has absolute value at most \(1/4\): for \(0\le x\le\pi/2\), the numerator \(\sin x-(\pi-2x)\cos x\) lies between \(-\pi\) and \(1\), and the other half follows by symmetry. A pure first mass mode has total variation at most \(2\pi|c_1|\). Consequently

\[
\boxed{\|(K*\mu)'\|_\infty
\le\frac\pi2|c_1|+0.42|c_3|+0.27|c_5|+0.12|c_7|.}
\tag{A7}
\]

Equations (A2), (A3), (A5), and (A7) are the requested analytic recovery and correction certificates.




# Completion of the unrestricted isosceles theorem

Let $K$ be an arbitrary planar convex body of positive constant width, scaled to width one. If its minimum isosceles-right enclosure ratio is below $C_{7,\mathrm{iso}}$, the desired inequality already holds. Otherwise the global proximity theorem gives $G<1/500$ and $2/\pi-|r_7|<1/500$. The full-body local theorem applies and gives a ratio at most $C_{7,\mathrm{iso}}$, with equality only for a regular Reuleaux heptagon up to rigid motions. Restoring the width replaces rigid motions by similarities.

The exact heptagon calculation proves that this value is attained. Therefore

$$
\boxed{C_{\mathrm{iso}}=C_{7,\mathrm{iso}}=1.8841974735258338\ldots,}
$$

and the regular Reuleaux heptagon is the unique extremal shape. This proves Theorem 2 for arbitrary measurable curvature densities. Neither symmetry nor finiteness of the active triangle set is needed.


# Sharper primitive-energy inequalities for arbitrary curvature perturbations

## Purpose

This note improves the localized-primitive estimate used in the full-body
rigidity argument. It applies to the arbitrary-right problem as well as the
isosceles problem. It uses only the sign of a curvature perturbation relative
to a reference Reuleaux polygon, the density bound, and antipodal symmetry.
No symmetry of the perturbed body and no finite-arc hypothesis are imposed.

The principal mass-free conclusion is

\[
\boxed{E_\eta\le\frac13T^{3/2}+\frac{T^2}{8\pi}.}
\tag{RP1}
\]

There is no unbalanced-mass correction in (RP1). A stronger mass-sensitive
version is

\[
\boxed{E_\eta\le
\frac{(T+\tfrac12\sum_j m_j^2)^{3/2}}{3\sqrt2}
-\frac16\sum_j|m_j|^3+\frac{T^2}{8\pi}.}
\tag{RP2}
\]

All sums in (RP2) run over the full circle, including both members of each
antipodal pair. Both estimates improve the earlier
\(E_\eta\le(9/16)T^{3/2}+(9/32)m_{\max}T\).

## 1. Setup

Partition the circle into switch-centered cells of a reference Reuleaux
polygon. The opposite cell is the translate through \(\pi\). Let the
centered curvature difference be \(w=\sigma v\), where \(0\le v\le1\)
and the reference sign \(\sigma\) changes once at the center of each cell.
The perturbation \(w\) is antipodal, and \(v\) is \(\pi\)-periodic.

In cell \(C_j\), let \(m_j=\int_{C_j}w\). Subtract an atom of mass
\(m_j\) at its central switch. The resulting signed measure \(\eta\) has
zero mass in every cell. Its primitive \(P\), chosen to vanish at every cell
endpoint, is antipodal and has one sign in each cell. Write

\[
T_j=\int_{C_j}|P|,
\qquad T=\sum_j T_j=\int|P|.
\]

By Fubini, \(T_j\) is the first distance moment of \(v\) about the
switch. This identity remains valid for arbitrary measurable \(v\).

Let \(\mathcal K=-(D^2+1)^{-1}\) on the odd Fourier modes with the first
harmonic removed, and set
\(E_\eta=\tfrac12\langle\eta,\mathcal K\eta\rangle\).

## 2. A sharp inequality for one unbalanced tent

Suppress the cell index and replace \(P\) by its absolute value. On the left
half it increases from zero to height \(a\), and on the right half it
decreases from height \(b\) to zero. It may jump from \(a\) to \(b\) at
the switch. The slopes on each half have absolute value at most one.
Interchanging the two halves if necessary, assume \(a\ge b\), and put
\(m=a-b=|m_j|\).

For the nonnegative function \(\Phi(y)=ay-y^2\), the slope bound gives

\[
\int_{C_j}\Phi(P)
\ge\int_0^a\Phi(y)\,dy+\int_0^b\Phi(y)\,dy.
\]

One elementary justification is the one-dimensional area formula on each
monotone half: traversing a height interval \(dy\) requires length at least
\(dy\); plateaus add a nonnegative amount. Approximation gives the same
statement when the derivative vanishes on sets of positive measure.

Writing \(U=\int_{C_j}P^2\) and \(T_j=\int_{C_j}P\), this yields

\[
\begin{aligned}
U&\le aT_j-\frac{a^3}{6}-\frac{ab^2}{2}+\frac{b^3}{3}\\
&=a(T_j+m^2/2)-\frac{a^3}{3}-\frac{m^3}{3}.
\end{aligned}
\]

The cubic \(aX-a^3/3\) has maximum \((2/3)X^{3/2}\) at
\(a=\sqrt X\). Consequently

\[
\boxed{\int_{C_j}P^2\le
\frac23(T_j+m_j^2/2)^{3/2}-\frac13|m_j|^3.}
\tag{RP3}
\]

The inequality is sharp for this class of monotone tents when the available
half-cell lengths allow the extremizing ramps and plateau. A prescribed
shorter cell can only improve the bound.

The density constraint also gives
\(T_j\ge(a^2+b^2)/2\ge m_j^2/2\). For fixed \(T_j\), the right side of
(RP3) is increasing for \(0\le |m_j|\le\sqrt{2T_j}\), since its derivative
is

\[
|m_j|\bigl(\sqrt{T_j+m_j^2/2}-|m_j|\bigr)\ge0.
\]

At the last endpoint it equals \((2\sqrt2/3)T_j^{3/2}\). Hence

\[
\int_{C_j}P^2\le\frac{2\sqrt2}{3}T_j^{3/2}.
\tag{RP4}
\]

For comparison with an existing mass-linear estimate, one also has

\[
\int_{C_j}P^2\le\frac23T_j^{3/2}+\frac{|m_j|}{2}T_j.
\tag{RP5}
\]

Indeed, write \(a=c+m/2\), \(b=c-m/2\), so \(c\le\sqrt{T_j}\).
The cubic bound preceding (RP3) becomes

\[
cT_j-c^3/3+(m/2)T_j
-\frac m8(4c^2-2cm+m^2).
\]

The last term is nonpositive, and the first two terms are at most
\((2/3)T_j^{3/2}\).

## 3. Antipodal aggregation

Opposite cells have the same \(T_j\) and opposite masses. For any
nonnegative antipodally paired numbers \(X_j\),

\[
\sum_jX_j^{3/2}
=2\sum_{j\text{ in a half-circle}}X_j^{3/2}
\le\frac1{\sqrt2}\left(\sum_jX_j\right)^{3/2}.
\tag{RP6}
\]

Apply (RP6) to (RP3), with \(X_j=T_j+m_j^2/2\), and to (RP4). We obtain

\[
\int P^2\le
\frac{2}{3\sqrt2}(T+\tfrac12\sum_jm_j^2)^{3/2}
-\frac13\sum_j|m_j|^3,
\tag{RP7}
\]

and the simpler universal bound

\[
\boxed{\int P^2\le\frac23T^{3/2}.}
\tag{RP8}
\]

Likewise, (RP5) gives

\[
\int P^2\le\frac{2}{3\sqrt2}T^{3/2}
+\frac{m_{\max}}2T.
\tag{RP9}
\]

The antipodal factor in (RP6) is essential when comparing constants with a
half-circle convention for \(T\).

## 4. Exact energy splitting

Use real-harmonic complex coefficients
\(P_n=\pi^{-1}\int P(\theta)e^{-in\theta}\,d\theta\). Since
\(\eta=P'\),

\[
\begin{aligned}
E_\eta
&=\frac\pi2\sum_{n\ge3,\ n\text{ odd}}
\frac{n^2}{n^2-1}|P_n|^2\\
&=\frac12\int P^2-\frac\pi2|P_1|^2
+\frac12\langle P,\mathcal KP\rangle.
\end{aligned}
\tag{RP10}
\]

The full-circle kernel is

\[
\mathcal K(\theta)=\frac1\pi
\sum_{n\ge3,\ n\text{ odd}}\frac{\cos n\theta}{n^2-1}.
\]

Absolute convergence and the telescoping sum
\(\sum_{n\ge3,\ n\text{ odd}}1/(n^2-1)=1/4\) give
\(\|\mathcal K\|_\infty\le1/(4\pi)\). Therefore

\[
\boxed{E_\eta\le\frac12\int P^2+\frac{T^2}{8\pi}.}
\tag{RP11}
\]

Equations (RP7)--(RP8) and (RP11) prove (RP1)--(RP2). Combining (RP9) and (RP11) also
gives the useful mass-linear variant

\[
\boxed{E_\eta\le\frac{T^{3/2}}{3\sqrt2}
+\frac{m_{\max}}4T+\frac{T^2}{8\pi}.}
\tag{RP12}
\]

If one prefers to keep the former simple Fourier comparison
\(E_\eta\le(9/16)\int P^2\), (RP8)--(RP9) instead give
\(E_\eta\le(3/8)T^{3/2}\) or
\(E_\eta\le3T^{3/2}/(8\sqrt2)+(9/32)m_{\max}T\).

## 5. Seven-switch Fourier form of the mass correction

For the regular heptagon's seven switches in a half-circle, let
\(c_1,c_3,c_5,c_7\) be the four real-harmonic amplitudes of the collapsed
point-mass measure, as in the local proof. Discrete Parseval gives exactly

\[
\boxed{\sum_{j=0}^{13}m_j^2
=\frac{\pi^2}{7}(c_1^2+c_3^2+c_5^2+c_7^2/2).}
\tag{RP13}
\]

The factor \(1/2\) in the last term is again the self-conjugate seventh
mode. Thus (RP2) has a directly usable expression in the recovered mass
amplitudes, with no \(m_{\max}\) estimate required.

For example, using the previously established isosceles recovery and cross-
term bounds unchanged, (RP1) replaces their total estimate by

\[
\begin{aligned}
E\le\frac13T^{3/2}
&+\left(\frac{76093}{11250}+\frac{9859}{2625}
+\frac1{8\pi}\right)T^2\\
&+\frac{10017}{125}\gamma T+\frac{4086}{25}\gamma^2.
\end{aligned}
\tag{RP14}
\]

The quadratic coefficient in (RP14) is less than \(10.56\), compared with
the previous rounded value \(12\). An arbitrary-right local proof may
insert its own response multipliers in the same identities.


# A sharp global bound for invisible curvature energy

## 1. The sharp inequality

Let \(K\) have constant width one, let \(r=h+h''-1/2\), and write
\(r_n=\pi^{-1}\int r(\theta)e^{-in\theta}\,d\theta\). Define the
isosceles-invisible deficit

\[
\delta_{\mathcal I}(K)=\frac\pi2
\sum_{\substack{n\ge3\\n\equiv1,7\ ({\mathrm{mod}}\ 8)}}
\frac{|r_n|^2}{n^2-1}.
\]

Then

\[
\boxed{\delta_{\mathcal I}(K)\le D_7^{\mathcal I}:=
\frac78\left(\cot\frac{3\pi}{28}-\cot\frac\pi7\right)
-\frac{\pi(2+\sqrt2)}{16}
=0.013270845778916\ldots.}
\tag{RE1}
\]

Equality holds precisely for the regular Reuleaux heptagon, up to rigid
motions. The bound applies to all constant-width bodies, with no symmetry
assumption. This is sharper than the independent-mode energy relaxations and
precludes equality for artificial mixtures of the seventh, ninth, and higher
invisible coefficients.

### Proof

Put \(s=\sqrt2\) and form the Minkowski average

\[
\mathcal S K=(s-1)K+\left(1-\frac1s\right)
\left(R_{\pi/4}K+R_{-\pi/4}K\right).
\tag{RE2}
\]

Its three coefficients are nonnegative and sum to one, so it has constant
width one. Choose translations so the centered support functions have no
first harmonic. On an odd harmonic \(n\), its multiplier is

\[
s-1+2\left(1-\frac1s\right)\cos(n\pi/4)
=\begin{cases}
2(s-1),&n\equiv1,7\pmod8,\\
0,&n\equiv3,5\pmod8.
\end{cases}
\]

Consequently \(\mathcal SK\) has zero isosceles oscillation, and

\[
\delta(\mathcal SK)=4(3-2s)\delta_{\mathcal I}(K).
\tag{RE3}
\]

The zero-oscillation condition is exactly the support-function equation for
a rotor in a regular octagon of inradius \(1/2\). Bayen's minimum-area rotor
theorem, with the geometric identification already proved in
`octagon_rotor_kernel_identification.md`, gives

\[
\delta(\mathcal SK)\le\delta_*=
\frac72(3-2s)\left(\cot\frac{3\pi}{28}-\cot\frac\pi7\right)
-\frac{\pi(2-s)}4.
\tag{RE4}
\]

The equality rotor is
\(K_*=(s-1)R_7+(1-1/s)(R_{\pi/4}R_7+R_{-\pi/4}R_7)
=\mathcal SR_7\), uniquely up to rigid motions. Divide (RE4) by
\(4(3-2s)\) and use
\((2-s)/(3-2s)=2+s\) to obtain (RE1).

If equality holds in (RE1), the rotor equality theorem makes
\(\mathcal SK\) congruent to \(\mathcal SR_7\). Its seventh harmonic
therefore has amplitude \(2(s-1)(2/\pi)\). Equation (RE2) implies
\(|r_7(K)|=2/\pi\). Equality in

\[
|r_7|\le\frac1{2\pi}\int_0^{2\pi}|\cos7\theta|\,d\theta=\frac2\pi
\]

forces \(r(\theta)=\pm\tfrac12\operatorname{sign}\cos(7\theta-\phi)\)
almost everywhere, after choosing the coefficient phase. This is exactly a
regular Reuleaux heptagon. The converse follows from (RE3)--(RE4).

**Primary input.** T. Bayen, *Analytical Parameterization of Rotors and Proof
of a Goldberg Conjecture by Optimal Control Theory*, SIAM
Journal on Control and Optimization 47 (2008–2009), 3007–3036,
[DOI 10.1137/070705325](https://epubs.siam.org/doi/10.1137/070705325).
The cited companion note identifies the octagon, scale, and equality rotor;
those identifications are necessary to apply the theorem here.

## 2. An exact exclusion of the zero-oscillation class for right triangles

Let \(b=(1+\sqrt2)/2\), and suppose \(G=0\). Let
\(J(t)=\partial_\alpha Q(t,\alpha)|_{\alpha=\pi/4}\), where \(Q\) is the
square root of supporting right-triangle area. Only invisible frequencies
occur. Their derivative amplitudes are

\[
|J_n|=\begin{cases}
|r_n|/(n-1),&n\equiv7\pmod8,\\
|r_n|/(n+1),&n\equiv1\pmod8.
\end{cases}
\]

The largest ratio between the area weight and this derivative weight is
\(5/4\), attained at \(n=9\). Hence

\[
\delta\le\frac{5\pi}{4}\operatorname{mean}J^2
\le\frac{5\pi}{4}(2-\sqrt2)\|J\|_\infty^2.
\tag{RE5}
\]

The second inequality is the established eight-point orbit inequality for
functions supported on the residue pair \(\pm1\pmod8\).

Every isosceles orientation has value \(Q=b\). The exact aspect-descent
estimate therefore gives

\[
q(K)\le b-\frac{\|J\|_\infty^2}{2(b+1)}
\le b-c\delta,
\qquad c=\frac2{5\pi(2-\sqrt2)(b+1)}.
\tag{RE6}
\]

The function \((b-c\delta)^2/(\pi/4-\delta)\) increases on
\([0,\delta_*]\). Combining (RE4) and (RE6) yields

\[
\boxed{G=0\quad\Longrightarrow\quad
\frac{q(K)^2}{A(K)}
\le\frac{(b-c\delta_*)^2}{\pi/4-\delta_*}
=1.87422393323549\ldots
<1.87596216939762\ldots.}
\tag{RE7}
\]

Thus no zero-oscillation body can maximize the arbitrary-right ratio, since
the regular Reuleaux heptagon already attains the larger value on the right.

## 3. What the sharp energy bound does and does not quantify

Uniqueness in (RE1) yields qualitative stability. For every fixed
\(\varepsilon_0>0\), there is \(\omega(\varepsilon_0)>0\) such that

\[
|r_7|\le\frac2\pi-\varepsilon_0
\quad\Longrightarrow\quad
\delta_{\mathcal I}\le D_7^{\mathcal I}-\omega(\varepsilon_0).
\tag{RE8}
\]

To see this, use weak-star compactness of the bounded curvature class with
its closure moments. Fourier coefficients are continuous in this topology,
and the uniformly summable area weights make \(\delta_{\mathcal I}\)
continuous. The restricted class in (RE8) is compact and omits every equality
case of (RE1), so its maximum is strictly smaller.

This argument does **not** supply an explicit stability modulus or a formula
for the constrained maximum at a prescribed seventh coefficient. The latter
is a genuinely stronger rotor problem; it cannot be inferred merely by
interpolating the equality case of (RE1).

The existing elementary bound can be combined with (RE1): with
\(E_*=(2+\sqrt2)/8\) and the verified joint coefficient bound \(B\),

\[
\delta_{\mathcal I}\le
\min\left\{D_7^{\mathcal I},
\frac{\pi E_*}{448}+\frac{9\pi B}{2240}
+\frac\pi{240}|r_7|^2\right\}.
\tag{RE9}
\]

The two branches meet at approximately
\(|r_7|=0.62200373007996\), or
\(2/\pi-|r_7|=0.01461604228762\). A quantitative version of Bayen's rotor
theorem could improve the constant branch near equality; such a version is
not proved in this note.


# Quantitative unrestricted local rigidity for arbitrary right triangles

## Theorem

Let \(K\) be a planar convex body of constant width one. Write \(x\) for the
amplitude of its seventh centered-curvature harmonic and put

\[
\varepsilon=2/\pi-x.
\]

If \(0\le\varepsilon\le1/160\), then

\[
\boxed{\frac{\min\{|T|:T\supset K,\ T\text{ a right triangle}\}}{|K|}
\le C_7=1.87596216939762040335\ldots.}
\]

Equality holds only for the regular Reuleaux heptagon, up to rigid motions.
The result holds for arbitrary measurable curvature densities, with no
symmetry or finite-arc assumption. Before width normalization, the equality
statement is up to similarity.

In fact the proof uses only fourteen fixed comparison triangles: rotations
and reflections of the exact optimal heptagon triangle. It proves the
stronger conclusion whenever the switch-distance moment defined below
satisfies \(T\le1/225\).

The constant and optimal triangle parameters are the exact quantities in
`reuleaux7_exact_right.md`. The primitive inequalities are independently
proved in `rt_structural_primitive_energy.md`; the shared mass-energy and
Bloch estimates are proved in `switch_mass_analytic_certificates.md`.
`rt_local_scalar_certificate.py` verifies every new scalar comparison by
exact rational interval arithmetic.

## 1. The reference heptagon and perturbation energy

Put \(p=\pi/7\), \(L=p/2\), and rotate coordinates so that the seventh
coefficient of \(r=\rho-1/2\) is \(-x\), real. The reference curvature is

\[
r^{(7)}(\theta)=-\tfrac12\operatorname{sign}\cos7\theta.
\]

Consequently

\[
w=r-r^{(7)}=\sigma v,\qquad
\sigma=\operatorname{sign}\cos7\theta,\quad0\le v\le1.
\]

The perturbation \(w\) is antipodal and \(v\) has period \(\pi\). The first
harmonic of \(w\) vanishes, and phase alignment gives
\(\int w\sin7\theta=0\). Let \(d(\theta)\) be the distance to the nearest
reference curvature switch, and define

\[
T=\int_0^{2\pi}d(\theta)v(\theta)\,d\theta.
\]

Since \(|\cos7\theta|=\sin(7d(\theta))\ge14d(\theta)/\pi\),

\[
T\le\frac{\pi^2}{14}\varepsilon
\le\frac{\pi^2}{2240}<\frac1{225}.
\tag{RT1}
\]

Let \(\mathcal K=-(D^2+1)^{-1}\) on the odd modes with the first harmonic
removed and let \(E=\tfrac12\langle w,\mathcal Kw\rangle\). The exact
area expansion is

\[
A(K)=A_7+\int|f_7|v-E,\qquad
A_7=\frac{\pi-7\tan L}{2},\quad f_7=h_7-\tfrac12.
\tag{RT2}
\]

## 2. Fourteen active triangles and their calibration

Let \(\alpha,t\) be the exact optimal heptagon aspect and orientation, and
put \(c=\cos\alpha\), \(s=\sin\alpha\), \(H=H_7\). Thus

\[
0.84122<\alpha<0.84124,\qquad
0.34568<t<0.34570,\qquad
C_7=\frac{H^2}{A_7\sin2\alpha}.
\]

For \(j=0,\ldots,6\), define the two reflected families of triangle
numerators

\[
\begin{aligned}
H_j^+&=h(t+2jp+\alpha)-c\,h(t+2jp)
       -s\,h(t+2jp+\pi/2)+c+s,\\
H_j^-&=h(-t+2jp-\alpha)-c\,h(-t+2jp)
       -s\,h(-t+2jp-\pi/2)+c+s.
\end{aligned}
\]

Each is the numerator of a supporting right triangle whose area is its
square divided by \(\sin2\alpha\). All fourteen equal \(H\) for the
reference heptagon. Write

\[
\bar H=\frac1{14}\sum_j(H_j^++H_j^-),\qquad
B=\min_{j,\pm}H_j^\pm,\qquad
\gamma=\bar H-B\ge0.
\tag{RT3}
\]

The \(D_7\) averaged perturbation \(\bar v\), restricted to \([0,L]\),
determines the average through the positive Green kernel

\[
K_D(u,z)=\frac{\cos(\min(u,z))\sin(L-\max(u,z))}{\cos L}.
\]

Put

\[
x_1=p-t,\quad x_2=t-L,\quad x_3=3p-t-\alpha,
\]

\[
W(u)=-cK_D(x_1,u)+sK_D(x_2,u)+K_D(x_3,u).
\]

Then \(0<x_1<x_2<x_3<L\), and the exact identity from the \(D_7\) proof is

\[
\bar H-H=u_0:=\int_0^L W\bar v.
\]

Consequently, with \(\lambda=2A_7/H\),

\[
\int|f_7|v-\lambda(B-H)
=28\int_0^L q(u)\bar v(u)\,du+\lambda\gamma,
\qquad q=f_7-\frac{A_7}{14H}W.
\tag{RT4}
\]

The following uniform calibration is central:

\[
\boxed{q(u)\ge\frac{11}{250}(L-u),\qquad0\le u\le L.}
\tag{RT5}
\]

Here are elementary bounds sufficient to verify it. Set
\(\omega=W(0)\) and
\(D=(-c\cos x_1+s\cos x_2+\cos x_3)/\cos L\). The exact heptagon
certificate gives

\[
\begin{gathered}
0.0624<\omega<0.063,\quad D<1.1,\quad A_7/(14H)<.046,\\
.224<L<.225,\quad \tan L>.22824,\quad \tan(L/2)<.1127,\\
.10309<x_1<.10312,\quad .12128<x_2<.12131,
\quad .15945<x_3<.15950.
\end{gathered}
\]

On the intervals with endpoints \(0,x_1,x_2,x_3,L\),
\(q''=-q-1/2<0\). Indeed \(W<1/4\) and \(f_7\ge0\), so \(q>-.012\).
Thus only the endpoints need be checked. At these endpoints the respective
ratios \(q(u)/(L-u)\), excluding \(L\), lie in

\[
(.0444905,.0444982),\quad(.0599772,.0599989),\quad
(.0550804,.0551115),\quad(.0476483,.0477027).
\]

These displayed intervals are rational certificates, not floating-point
premises: the accompanying script obtains them from alternating sine and
cosine polynomials and the rational root bracket for \(z_*=\tan\alpha\).
For a short manual check at the closest endpoint \(u=0\), use

\[
f_7(u)=\tfrac12\sin(L-u)
       [\tan L-\tan((L-u)/2)]
\]

and \(\sin L/L>.99\). This gives

\[
\frac{q(0)}L>
\tfrac12(.99)(.22824-.1127)-(.046)(.063)/.224
=.0442548>.044.
\]

The other three endpoints have substantially larger margins. Concavity
then proves (RT5). Also \(\lambda>32/25\).

## 3. The exact quadratic response bound

For odd \(n\ge3\), a fixed-aspect triangle has support multiplier

\[
m_n=e^{in\alpha}-c-s\,i^n.
\]

The standard cosine sum

\[
J(u)=\sum_{n\ge3,\ n\text{ odd}}\frac{\cos nu}{n^2-1}
=\frac{\cos u+(2u-\pi)\sin u}{4},\quad0\le u\le\pi,
\]

gives

\[
\sum_{n\ge3,\ n\text{ odd}}\frac{|m_n|^2}{n^2-1}
=2J(0)-2cJ(\alpha)-2sJ(\pi/2-\alpha)
=\frac\pi4\sin2\alpha.
\]

Fourier Cauchy--Schwarz therefore proves

\[
\boxed{|B-H|^2\le\tfrac12\sin2\alpha\,E.}
\tag{RT6}
\]

The same bound applies to either reflected family. If the ratio of the best
of the fourteen triangles is at least \(C_7\), comparison with (RT2) and
expansion of \(B^2\) imply

\[
\frac{11}{250}T+\lambda\gamma
\le E+\frac{A_7}{H^2}(B-H)^2
\le\left(1+\frac1{2C_7}\right)E<\frac{127}{100}E.
\tag{RT7}
\]

We shall show that (RT7) is impossible unless \(T=0\).

## 4. Switch masses and two primitive estimates

Let \(C_j=[jp,(j+1)p]\), \(\tau_j=(j+1/2)p\), and
\(m_j=\int_{C_j}w\). Then \(m_{j+7}=-m_j\). Set

\[
\mu=\sum_{j=0}^6m_j(\delta_{\tau_j}-\delta_{\tau_j+\pi}),
\qquad\eta=w-\mu=P'.
\]

The primitive \(P\) vanishes at every cell endpoint and satisfies
\(\int|P|=T\). If \(m_{\max}=\max|m_j|\), the sharpened monotone-tent
lemmas give both

\[
E_\eta\le\frac{T^{3/2}}3+\frac{T^2}{8\pi},
\qquad
E_\eta\le\frac{T^{3/2}}{3\sqrt2}
             +\frac{m_{\max}}4T+\frac{T^2}{8\pi}.
\tag{RT8}
\]

For clarity, these follow by applying the sharp one-cell bound
\(\int P^2\le\frac23(T_j+m_j^2/2)^{3/2}-|m_j|^3/3\), using antipodal
pairing, and then the exact energy splitting
\(E_\eta\le\frac12\int P^2+T^2/(8\pi)\). The full proof includes
arbitrary measurable densities in `rt_structural_primitive_energy.md`.

Let

\[
z_n=\frac2\pi\sum_{j=0}^6m_je^{-in\tau_j},\qquad c_n=|z_n|,
\quad n=1,3,5,7.
\]

Then \(z_{n+14}=-z_n\), and \(z_7\) is purely imaginary. Closure and phase
alignment imply

\[
c_1\le T/\pi<T/3,\qquad c_7\le7T/\pi<7T/3.
\tag{RT9}
\]

Discrete Parseval and the one-cell mass bound yield

\[
\frac{\pi^2}{7}(c_1^2+c_3^2+c_5^2+c_7^2/2)
=\sum_{j=0}^{13}m_j^2\le2T.
\tag{RT10}
\]

The previously proved alias-energy and derivative estimates are

\[
E_\mu\le .027c_1^2+.226c_3^2+.101c_5^2+.041c_7^2,
\tag{RT11}
\]

\[
\| (\mathcal K\mu)'\|_\infty
\le\tfrac\pi2c_1+.42c_3+.27c_5+.12c_7.
\tag{RT12}
\]

## 5. A competitor has small triangle spread automatically

Equations (RT10)--(RT11) imply \(E_\mu<(13/40)T\). If \(T\le1/225\), the
first estimate in (RT8) gives \(E_\eta<(9/400)T\). Cauchy--Schwarz for the
positive semidefinite energy form gives

\[
E\le(\sqrt{E_\mu}+\sqrt{E_\eta})^2
<\left(\frac{571}{1000}+\frac3{20}\right)^2T
<\frac{13}{25}T.
\]

Thus a body satisfying (RT7) necessarily has

\[
\boxed{\gamma<\frac{T}{2}.}
\tag{RT13}
\]

Indeed, substituting \(E<(13/25)T\), \(\lambda>32/25\), and the
calibration term in (RT7) gives
\(\gamma/T<[(127/100)(13/25)-11/250]/(32/25)<1/2\).
No independent upper bound on a triangle oscillation or on \(\gamma\)
is assumed.

## 6. Recovering the two nonrigid mass modes

For \(n=3,5\), let \(d_n^\pm\) be the normalized real Fourier
coefficients of the two seven-vectors \((H_j^\pm)_j\); the normalization
is \(2/7\). Since all fourteen values are at least \(B\),

\[
|d_n^+|+|d_n^-|
\le\frac27\sum_j[(H_j^+-B)+(H_j^--B)]=4\gamma.
\tag{RT14}
\]

For point masses, the two responses have multipliers of equal modulus,
\(\mathcal A_n\) and \(\overline{\mathcal A_n}\), up to irrelevant unit
phases, where

\[
\mathcal A_n=-\sum_{k\in\mathbb Z}
\frac{(-1)^k m_{n+14k}e^{i(n+14k)t}}{(n+14k)^2-1}.
\]

The new exact scalar bounds are

\[
\boxed{|\mathcal A_3|>1/4,\qquad|\mathcal A_5|>3/40.}
\tag{RT15}
\]

Here is a finite formula that verifies them without estimating an infinite
tail. Put

\[
A_n=\frac{p\sin p}{2(\cos p-\cos np)},\qquad
B_n=-p/2+i\frac{p\sin np}{2(\cos p-\cos np)},
\quad F_n(u)=A_n\cos u+B_n\sin u.
\]

Then

\[
e^{-inL}\mathcal A_n
=-e^{2inp}F_n(t+\alpha-5L)+cF_n(t-L)+s e^{3inp}F_n(t).
\tag{RT16}
\]

The scalar certificate proves that the real and imaginary parts for \(n=3\)
are respectively larger than \(.237\) and smaller than \(-.095\). Their
squared modulus is therefore larger than \(1/16\). For \(n=5\), the
imaginary part exceeds \(.079>3/40\).

We bound the residual Fourier coefficients more accurately than by the
unprojected triangle kernel. The \(n\)th seven-point projection of the
energy kernel is

\[
P_n(u)=\frac27\sum_{j=0}^6\mathcal K(u+2jp)e^{-2ijnp}
=\frac1\pi\sum_{k\in\mathbb Z}
\frac{e^{i(n+14k)u}}{(n+14k)^2-1}.
\]

Up to translation and a unit phase this is \(F_n/\pi\) on each Bloch
cell. The derivative bounds already certified for \(F_n\) are \(.42\)
and \(.27\). Thus the projected triangle response to \(\eta=P'\) has
coefficient norm at most

\[
L_3T,\quad L_5T,\qquad
L_3<\frac{(1+c+s)(.42)}\pi<.324,quad
L_5<\frac{(1+c+s)(.27)}\pi<.209.
\]

Both reflected families obey these same bounds. Combining them with (RT14)
and (RT15) gives

\[
2|\mathcal A_n|c_n\le4\gamma+2L_nT,
\]

and hence the convenient uniform estimates

\[
\boxed{c_3\le1.3T+8\gamma,\qquad c_5\le2.8T+27\gamma.}
\tag{RT17}
\]

These recovery inequalities do not require \(T\) or \(\varepsilon\) to
be small. They apply to every curvature perturbation relative to the phase
aligned reference heptagon.

Fourier inversion also gives

\[
m_{\max}\le\frac\pi7(c_1+c_3+c_5+c_7/2)
\le\frac{88}{35}T+\frac{110}{7}\gamma.
\tag{RT18}
\]

## 7. Final energy absorption

There is one cross term in the energy expansion:

\[
E=E_\mu+E_\eta+\langle\mu,\mathcal K\eta\rangle,
\qquad
|\langle\mu,\mathcal K\eta\rangle|
\le T\| (\mathcal K\mu)'\|_\infty.
\]

Substitute (RT9), (RT17), and (RT18) into the second estimate of (RT8), (RT11), and
(RT12). Since \(1/(8\pi)<1/25\), exact rational accounting gives

\[
\begin{aligned}
E\le\frac{T^{3/2}}{3\sqrt2}
&+\frac{13149307}{3150000}T^2
+\frac{120927}{3500}\gamma T
+\frac{88093}{1000}\gamma^2\\
&\le\frac{59}{250}T^{3/2}+\frac{21}{5}T^2
+35\gamma T+89\gamma^2.
\end{aligned}
\tag{RT19}
\]

If \(T\le1/225\), then \(\sqrt T\le1/15\). For a putative competitor,
(RT13) also gives \(\gamma<T/2\). Therefore

\[
\begin{aligned}
\frac{127}{100}E
&\le\frac{127}{100}\left(\frac{59}{3750}+\frac{21}{1125}\right)T
 +\frac{127}{100}\left(35+\frac{89}{2}\right)\frac\gamma{225}\\
&=\frac{5461}{125000}T+\frac{6731}{15000}\gamma\\
&<\frac{11}{250}T+\frac{32}{25}\gamma
\le\frac{11}{250}T+\lambda\gamma
\end{aligned}
\]

whenever \(T>0\). This contradicts (RT7). Thus every nonreference body in
the stated neighborhood has strictly smaller ratio. If \(T=0\), the
density \(v\) vanishes almost everywhere, and \(K\) is the reference regular
heptagon up to translation and the initial phase rotation.

## 8. A global coupling consequence

The recovery argument also provides a useful inequality outside the local
neighborhood. Let \(G\) be the isosceles leg norm and \(G_7\) its heptagon
value. The visible alias-kernel coefficients in classes \(1,3,5,7\) are
bounded respectively by

\[
.030,\quad .384,\quad .133,\quad .011.
\]

Indeed, each coefficient is \(2\sqrt2\) times the sum of
\((n^2-1)^{-1}\) over its visible degrees. Their progressions modulo (RT56)
start at

\[
\{13,27,29,43\},\quad\{3,11,45,53\},\quad
\{5,19,37,51\},\quad\{21,35\},
\]

respectively. For every starting value \(a\), the convex midpoint bound is

\[
\sum_{j\ge0}\frac1{(a+56j)^2-1}
\le\frac1{a^2-1}+\frac1{56(a+27)}.
\]

Together with \(2\sqrt2<99/35\), these are exact rational comparisons.
The isosceles response of the primitive residual has norm at most \(.4T\).
Thus (RT9) and (RT17) imply the unconditional bound

\[
\boxed{G\le G_7+1.31T+6.67\gamma.}
\tag{RT20}
\]

If \(M\) denotes the supremum norm of the centered numerator for the fixed
aspect \(\alpha\), and \(M_7=(1+c+s)/2-H\), then

\[
\gamma\le M-M_7+u_0,\qquad u_0=\int_0^L W\bar v.
\]

This connects the isosceles and fixed-aspect Fourier relaxations. All of
(RT17), (RT18), and (RT20) are valid globally; only the final absorption uses
the quantitative neighborhood.

## Scope

This is a complete unrestricted local theorem, not yet a global sharp
arbitrary-right theorem. To finish that theorem one must independently
exclude every putative competitor with \(\varepsilon>1/160\), or replace
that condition with the directly sufficient moment bound \(T\le1/225\).


# Global recovery of the actual third and fifth curvature harmonics

Use the notation and phase alignment of rt_local_full_body.md. In
particular \(\varepsilon=2/\pi-|r_7|\), and \(\gamma\) is the mean of the
fourteen fixed optimal heptagon triangle numerators minus their minimum.

The following bounds are unconditional: they do not assume small
\(\varepsilon\), small \(T\), or a near-optimal enclosure ratio.

\[
\boxed{|r_3|\le .18\varepsilon+8\gamma,\qquad
       |r_5|\le .46\varepsilon+27\gamma.}
\tag{RD1}
\]

All terminating decimals are exact rational numbers. A finite rational
polynomial certificate is supplied in
rt_local_direct_residual_certificate.py.

## 1. Exact interpolation at the switches

For \(n=3,5\), let

\[
F_n(u)=\sum_{k\in\mathbb Z}
 \frac{e^{i(n+14k)u}}{(n+14k)^2-1}.
\]

This function has the Bloch rule \(F_n(u+p)=e^{inp}F_n(u)\). On
\([0,p]\) it equals

\[
F_n(u)=A_n\cos u+B_n\sin u,\quad
A_n=\frac{p\sin p}{2(\cos p-\cos np)},\quad
B_n=-p/2+i\frac{p\sin np}{2(\cos p-\cos np)}.
\]

Define

\[
S_n(\theta)=-F_n(t+\alpha-\theta)
             +cF_n(t-\theta)+sF_n(t+\pi/2-\theta),
\]

\[
\mathcal A_n=S_n(L)e^{inL},\qquad
R_n(\theta)=S_n(\theta)-\mathcal A_n e^{-in\theta}.
\]

The residual vanishes at every switch
\(\theta=(j+1/2)p\), because both terms have the same Bloch rule.
The normalized seven-point triangle coefficient satisfies

\[
d_n^+=\frac1\pi\int S_n(\theta)w(\theta)\,d\theta
      =\mathcal A_n r_n+\frac1\pi\int R_n(\theta)w(\theta)\,d\theta.
\tag{RD2}
\]

There is no seventh-reference contribution to \(r_3,r_5\).
Reflection gives the same formula for the second seven-point family,
with equal residual and multiplier norms.

## 2. Certified residual inequalities

The scalar estimates are

\[
|R_3(\theta)|\le .18|\mathcal A_3|\,|\cos7\theta|,
\qquad
|R_5(\theta)|\le .46|\mathcal A_5|\,|\cos7\theta|.
\tag{RD3}
\]

For a reproducible finite verification, Bloch periodicity reduces the
domain to \(\theta=L+u\), \(-L\le u\le L\). Set
\(S_0=S_n(L)\), \(B=S'_n(L)/S_0\), and

\[
u_3=t+\alpha-5L,\quad x_1=p-t,\quad x_2=t-L.
\]

The normalized residual has the exact piecewise formula

\[
\begin{aligned}
\frac{R_n(L+u)}{S_0}
={}&\cos u+B\sin u-e^{-inu}\\
&+J_\ell\sin_+(-u-x_1)
 +J_3\sin_+(u-u_3)+J_t\sin_+(u-x_2),
\end{aligned}
\tag{RD4}
\]

where \(\sin_+(v)=\sin(\max\{0,v\})\) on the argument range in use, and

\[
J_\ell=-\frac{sp\,e^{4inp}}{S_0},\qquad
J_3=\frac{p\,e^{2inp}}{S_0},\qquad
J_t=-\frac{cp}{S_0}.
\]

These are precisely the three derivative jumps of \(S_n\).

On the central interval \(|u|\le1/25\), there are no jumps. The exact
parameter bounds give

\[
|B+3i|<.95,\quad |B|<3\quad(n=3),
\qquad
|B+5i|<2.27,\quad |B|<7\quad(n=5).
\]

Taylor's theorem applied to (RD4), together with
\(\sin(7|u|)\ge7|u|[1-(7u)^2/6]\), bounds the quotient in (RD3)
by less than \(.16681\) and \(.40466\), respectively.

For the remaining domain the script subdivides each of
\([1/25,9/40]\) and \([-9/40,-1/25]\) into closed rational intervals
of length \(1/2000\). These intervals cover \([-L,L]\). On every interval,
alternating sine and cosine polynomial bounds applied directly to (RD4)
enclose the whole interval, including intervals crossing derivative jumps.
The denominator is bounded through
\[
|\cos7(L+u)|=\sin(7|u|)
=\cos(\pi/2-7|u|).
\]
The certified squared quotient is less than \(.029<.18^2\) for \(n=3\)
and less than \(.2<.46^2\) for \(n=5\).

The script uses exact rational arithmetic, including an alternating-series
enclosure of \(\pi\), the bracket \(1.11839<z_*<1.11841\), and all
trigonometric parameter bounds. There is no floating-point or sampled
maximization premise.

## 3. Curvature recovery

Because \(w=\sigma v\), \(|w|=v\), and
\(\int v|\cos7\theta|=\pi\varepsilon\), equations (RD2)--(RD3) imply

\[
|d_n^\pm-\mathcal A_n^\pm r_n|
\le C_n|\mathcal A_n|\varepsilon,
\quad C_3=.18,\quad C_5=.46.
\]

The common minimum of the fourteen triangles gives
\[
|d_n^+|+|d_n^-|\le4\gamma.
\]
Therefore
\[
|r_n|\le C_n\varepsilon+\frac{2\gamma}{|\mathcal A_n|}.
\]
Finally, the exact local scalar certificate proves
\(|\mathcal A_3|>1/4\) and \(|\mathcal A_5|>3/40\), giving (RD1).


# Two-family interpolation of curvature harmonics

This note proves global curvature inequalities using the two reflected
families of optimal heptagon triangles. The scalar estimates are certified
by exact rational interval evaluation of the displayed elementary functions
in `rt_local_two_family_residual_certificate.py`.

**Theorem.** Every width-one constant-width body, after alignment by its
seventh curvature phase, satisfies

\[
\begin{aligned}
|r_3|&\le \varepsilon/20+13\gamma,\\
|r_5|&\le 3\varepsilon/25+31\gamma,\\
|r_9|&\le 6\varepsilon/5+300\gamma,\\
|r_{11}|&\le 11\varepsilon/10+230\gamma.
\end{aligned}
\tag{T}
\]

Here \(\varepsilon=2/\pi-|r_7|\), and \(\gamma\) is the gap between
the maximum reflected fixed-aspect triangle variation and the mean of its
fourteen reference active values. No symmetry or proximity assumption is
made.

## 1. Two reflected active groups

Let \(p=\pi/7\), \(L=p/2\), and let \(t,\alpha\) be the exact heptagon
minimizer used in the arbitrary-right enclosure theorem. The two reflected
triangle families have parameters

\[
(t_+,\alpha_+)=(t,\alpha),\qquad
(t_-,\alpha_-)=(L-t,\pi/2-\alpha).
\]

Their seven active orientations are \(t_\pm+2jp\), \(j=0,\ldots,6\).
Write the triangle functional as \(H_0-g\), so the reference values of
\(g\) at all fourteen orientations equal \(M_7\). For a general body let
\(M\) be the maximum over the two full reflected orientation families,
and let \(\bar g\) be the mean of the fourteen reference-angle values.
Put \(\gamma=M-\bar g\ge0\).

If the two seven-point means lie \(\delta_+,\delta_-\) below \(M\), then

\[
\delta_++\delta_-=2\gamma.
\tag{RW1}
\]

Each normalized real Fourier amplitude of either seven-point array is at
most twice that array's gap \(\delta_\pm\).

## 2. Exact alias interpolants

For an odd integer \(n\) outside the first alias class, write
\(u=jp+v\), \(0\le v<p\), and define

\[
F_n(u)=e^{injp}(A_n\cos v+B_n\sin v),
\]

\[
A_n=\frac{p\sin p}{2(\cos p-\cos np)},\qquad
B_n=-\frac p2+i\frac{p\sin np}{2(\cos p-\cos np)}.
\]

This is the Bloch Green function whose Fourier degrees are \(n+14k\),
\(k\in\mathbb Z\). Define

\[
S_n^\pm(u)=
-F_n(t_\pm+\alpha_\pm-u)
+\cos\alpha_\pm F_n(t_\pm-u)
+\sin\alpha_\pm F_n(t_\pm+\pi/2-u),
\]

\[
\mathcal A_n^\pm=S_n^\pm(L)e^{inL},\qquad
P_n^\pm(u)=S_n^\pm(u)/\mathcal A_n^\pm.
\]

At every switch \(u=L+jp\),

\[
P_n^\pm(u)=e^{-inu}.
\tag{RW2}
\]

The two multipliers have equal absolute value by reflection.

## 3. A general mixed residual bound

Let \(z=1/2+ib\), with real \(b\), and put

\[
R_{n,z}(u)=zP_n^+(u)+(1-z)P_n^-(u)-e^{-inu}.
\]

Suppose

\[
|R_{n,z}(u)|\le C|\cos7u|\qquad(0\le u\le p).
\tag{RW3}
\]

Then every width-one body, aligned by its seventh curvature phase, satisfies

\[
\boxed{|r_n|\le C\varepsilon+
\frac{4|z|}{|\mathcal A_n^+|}\gamma,}
\qquad n\notin7\mathbb Z.
\tag{RW4}
\]

Here \(\varepsilon=2/\pi-|r_7|\). To prove this, write
\(w=r-r^{(7)}=\operatorname{sign}(\cos7u)v\), \(0\le v\le1\).
The normalized sampled Fourier coefficients are

\[
d_n^\pm=\frac1\pi\int w(u)S_n^\pm(u)\,du.
\]

Consequently the difference between \(r_n\) and
\(zd_n^+/\mathcal A_n^++(1-z)d_n^-/\mathcal A_n^-\) has modulus at
most

\[
\frac C\pi\int v|\cos7u|=C\varepsilon.
\]

The sampled-array bound, (RW1), and
\(|z|=|1-z|\) bound the remaining term by
\(4|z|\gamma/|\mathcal A_n^+|\), proving (RW4). This argument has no
smallness or symmetry hypothesis.

## 4. Certified rational mixes

The following mixes satisfy (RW3) with the stated rational coefficients:

| Degree | \(b\) in \(z=1/2+ib\) | Coefficient of \(\varepsilon\) | Coefficient of \(\gamma\) |
|---:|---:|---:|---:|
| 3 | \(-13/20\) | \(1/20\) | 13 |
| 5 | \(7/20\) | \(3/25\) | 31 |
| 9 | \(-23/4\) | \(6/5\) | 300 |
| 11 | \(-14\) | \(11/10\) | 230 |

The large imaginary weights for degrees 9 and 11 cancel the leading
residuals of the two reflected families. This preserves interpolation at all
switches while substantially strengthening the bounds on these previously
uncontrolled curvature degrees.

## 5. Explicit piecewise formula and rational verification

Center the coordinate by writing \(u=\theta-L\). Set

\[
u_3=t+\alpha-5L,\quad x_1=p-t,\quad x_2=t-L,
\]

\[
S_0=S_n^+(L),\quad B=(S_n^+)'(L)/S_0,
\quad J_\ell=-sp\,e^{4inp}/S_0,
\quad J_3=p\,e^{2inp}/S_0,
\quad J_t=-cp/S_0,
\]

where \(c=\cos\alpha\), \(s=\sin\alpha\). Multiplication by the
unit complex constant \(e^{inL}\) does not change the residual norm.
For \(u\ge0\), the mixed residual becomes

\[
\begin{aligned}
\mathscr R(u)={}&\cos u-\cos(nu)
+i[\beta\sin u+\sin(nu)]\\
&+zJ_3\sin_+(u-u_3)
+zJ_t\sin_+(u-x_2)
+\overline{zJ_\ell}\sin_+(u-x_1),
\end{aligned}
\tag{RW5}
\]

where \(\beta=\operatorname{Im}B+2b\operatorname{Re}B\), and
\(\sin_+(x)=0\) for \(x\le0\), \(\sin x\) for \(x>0\).
The modulus is even in \(u\): the reflected interpolant is the complex
conjugate of the first interpolant at \(-u\), and \(1-z=\bar z\).
The denominator in (RW3) is \(\sin(7|u|)\).

All breakpoints exceed \(h=1/25\). On \(|u|\le h\), (RW5) has no jump
terms. Consequently

\[
\frac{|\mathscr R(u)|^2}{\sin^2(7u)}
\le
\frac{
[((n^2-1)h)/2]^2+
[|\beta+n|+(|\beta|+n^3)h^2/6]^2}
{[7(1-(7h)^2/6)]^2}.
\tag{RW6}
\]

This follows from the elementary Taylor remainder inequalities for sine and
the identity
\(\cos u-\cos(nu)=2\sin((n+1)u/2)\sin((n-1)u/2)\).

For the remaining interval \([1/25,L]\), the certificate evaluates (RW5)
on 1,850 closed intervals of width \(1/10000\), covering
\([1/25,9/40]\). Every operation uses outward rational interval
arithmetic. Sine and cosine are bounded by alternating Taylor polynomials;
all arguments have absolute value at most three. The exact root bracket

\[
1.11839772805<z_*<1.11839772806
\]

is verified by rational signs before computing \(t\) and \(\alpha\).
The central bounds (RW6) and every outer interval bound are strictly smaller
than the squares of the rational coefficients in the table. The multiplier
test

\[
\frac{16(1/4+b^2)}{|S_0|^2}<\Gamma^2
\]

likewise verifies the corresponding \(\gamma\)-coefficient \(\Gamma\).
Thus (RW3)--(RW4) prove all four inequalities in (T). The calculation checks
whole intervals and has no unchecked mesh remainder or numerical optimizer.


# Positive-moment constraints from the full curvature box

These are exact necessary inequalities for every constant-width body. They
are intended for the remaining unrestricted right-triangle problem; no sharp
global enclosure theorem is asserted in this note.

## 1. The positive measure

Normalize the width to one and rotate so that the seventh real-harmonic
curvature coefficient is \(r_7=-x\), with \(x\ge0\). Put

\[
M=2/\pi,\qquad \varepsilon=M-x,
\qquad r^{(7)}=-\tfrac12\operatorname{sign}(\cos7\theta).
\]

The curvature box gives

\[
d=r-r^{(7)}=\operatorname{sign}(\cos7\theta)v,
\qquad0\le v\le1.
\]

Thus \(a(\theta)=v(\theta)|\cos7\theta|\) is nonnegative and has
period \(\pi\). With the normalization

\[
a_m=\frac1\pi\int_0^{2\pi}a(\theta)e^{-im\theta}\,d\theta,
\]

one has

\[
a_0=\varepsilon,\qquad
2a_m=d_{m+7}+d_{m-7}.
\tag{RM1}
\]

In particular,

\[
\begin{array}{lll}
2a_2=r_9+\overline{r_5},&
2a_4=r_{11}+\overline{r_3},&
2a_6=r_{13},\\
2a_8=r_{15},&
2a_{10}=r_{17}+r_3,&
2a_{12}=r_{19}+r_5,\\
2a_{14}=r_{21}-M/3+\varepsilon.
\end{array}
\tag{RM2}
\]

The vanishing first curvature coefficient was used in the third and fourth
identities. Every finite Toeplitz matrix \((a_{2(j-k)})\) is positive
semidefinite, since it is a Gram matrix in the positive measure
\(a(\theta)\,d\theta/\pi\).

## 2. A general three-vector inequality

For arbitrary integers \(j,k\), positivity gives

\[
|a_{2j}|^2+|a_{2k}|^2
\le\varepsilon\bigl(\varepsilon+|a_{2(j-k)}|\bigr).
\tag{RM3}
\]

Indeed the Gram matrix of \(1,e^{2ij\theta},e^{2ik\theta}\) is positive.
The two nonconstant vectors have Gram matrix whose largest eigenvalue is
\(\varepsilon+|a_{2(j-k)}|\). Their correlations with the constant
vector therefore have squared Euclidean norm at most that eigenvalue times
the constant vector's squared norm \(\varepsilon\).

Taking \(j=1,k=-1\) yields

\[
|a_2|^2\le\frac\varepsilon2(\varepsilon+|a_4|).
\tag{RM4}
\]

Write \(q_n=|r_n|^2\). From (RM2)--(RM4),

\[
\boxed{
(\sqrt{q_9}-\sqrt{q_5})^2
\le2\varepsilon^2+\varepsilon(\sqrt{q_3}+\sqrt{q_{11}}).
}
\tag{RM5}
\]

The square needs no positive-part operation: the reverse triangle
inequality bounds the modulus of a sum below by the absolute difference
of the moduli.

Two other useful instances of (RM3) are

\[
\boxed{
(\sqrt{q_9}-\sqrt{q_5})^2+q_{15}
\le4\varepsilon^2+2\varepsilon\sqrt{q_{13}},
}
\tag{RM6}
\]

and, putting \(c=|M/3-\varepsilon|\),

\[
\boxed{
(\sqrt{q_9}-\sqrt{q_5})^2+(\sqrt{q_{21}}-c)^2
\le4\varepsilon^2+2\varepsilon(\sqrt{q_{19}}+\sqrt{q_5}).
}
\tag{RM7}
\]

Equation (RM6) uses the moments \(a_2,a_8\), whose difference is \(a_6\).
Equation (RM7) uses \(a_2,a_{14}\), whose difference is \(a_{12}\).

For fixed \(\varepsilon\), every displayed constraint (RM5)--(RM7) is convex
in the squared amplitudes \(q_n\). The function
\((\sqrt u-\sqrt v)^2=u+v-2\sqrt{uv}\) is convex, as is
\((\sqrt u-c)^2\) for \(c\ge0\), while each square root on the right
side is concave. This makes supporting linear cuts straightforward.

## 3. A four-vector inequality

Put

\[
\lambda=(\sqrt5-1)/2,\quad
b=1-1/\sqrt5,\quad c=(3\sqrt5-5)/10.
\]

Integrating the nonnegative square of the polynomial with coefficient vector
\((\lambda,-1,1,-\lambda)\), after an arbitrary phase rotation, gives

\[
|a_2|\le\lambda\varepsilon+b|a_4|+c|a_6|.
\tag{RM8}
\]

To check the constants directly, divide the square's integral by
\(2(2\lambda+1)\), use \(\lambda^2=1-\lambda\), and choose the phase
so that the first moment is positive real. It follows that

\[
\boxed{
\sqrt{q_9}\le
2\lambda\varepsilon+\sqrt{q_5}
+b(\sqrt{q_3}+\sqrt{q_{11}})+c\sqrt{q_{13}}.
}
\tag{RM9}
\]

The square of the right side is a concave function of the variables \(q_n\):
its expansion has nonnegative multiples of \(\sqrt{q_i}\) and
\(\sqrt{q_iq_j}\), plus affine terms. Hence its hypograph also gives a
convex necessary constraint.

## 4. Scalar consequences for the isosceles oscillation

Let \(G\) be the isosceles leg oscillation, and
\(k=4(\sqrt2-1)/(\pi\sqrt2)\). The octagonal coefficient inequality
gives \(|r_n|\le k(n^2-1)G\) for the visible degrees
\(n\equiv3,5\pmod8\). Therefore (RM5) implies

\[
|r_9|\le24kG+\sqrt{2\varepsilon(\varepsilon+64kG)}.
\tag{RM10}
\]

Equation (RM9) also gives

\[
|r_9|\le2\lambda\varepsilon+
[24+128b+168c]kG.
\tag{RM11}
\]

Keeping the actual visible amplitudes in (RM5)--(RM9) is substantially stronger
than substituting their separate upper bounds in terms of \(G\).

## 5. An explicit linear cut

Equation (RM5) implies

\[
q_9\le F(q_3,q_5,q_{11}),\qquad
F=\left[\sqrt{q_5}+
\sqrt{2\varepsilon^2+\varepsilon(\sqrt{q_3}+\sqrt{q_{11}})}\right]^2.
\]

The function \(F\) is concave. Choose arbitrary positive numbers
\(u_3,u_5,u_{11}\) and set
\(B=[2\varepsilon^2+\varepsilon(u_3+u_{11})]^{1/2}\). Its tangent
at \(q_i=u_i^2\) gives the valid linear inequality

\[
\begin{aligned}
q_9\le{}&(1+B/u_5)q_5\\
&+(1+u_5/B)\left[
\frac{\varepsilon q_3}{2u_3}+
\frac{\varepsilon q_{11}}{2u_{11}}+
2\varepsilon^2+\frac\varepsilon2(u_3+u_{11})\right].
\end{aligned}
\tag{RM12}
\]

Any positive tangent point is valid; it need not be an optimizer. The same
construction applies to (RM6), (RM7), and (RM9). The numerical exploration script
`rt_global_toeplitz_explore.py` uses a small subset of these constraints;
its floating-point results are exploratory and are not a global certificate.


# Certified active-average slope for arbitrary-right heptagon triangles

Use the exact heptagon optimum and notation from
`reuleaux7_global_d7.md`: \(p=\pi/7\), \(L=p/2\),
\(c=\cos\alpha_*\), \(s=\sin\alpha_*\), and

\[
0<x_1<x_2<x_3<L,\qquad
W(u)=-cG(x_1,u)+sG(x_2,u)+G(x_3,u),
\]

where

\[
G(x,u)=\frac{\cos(\min(x,u))\sin(L-\max(x,u))}{\cos L}.
\]

Then

\[
\boxed{0<W(u)\le\frac{81}{500}\cos7u\quad(0\le u<L).}
\tag{RA1}
\]

The constant \(0.16\) would be incorrect: the ratio at \(x_3\) is
\(0.161338747867\ldots\). The proof below uses only rational bounds
already certified in the heptagon note.

## Proof of (RA1)

On each interval separated by \(x_1,x_2,x_3\), the function \(W\)
satisfies \(W''+W=0\). Put \(U=W/\cos7u\). At any positive interior
stationary point,

\[
U''=48U>0.
\]

Thus the positive maximum occurs at one of
\(0,x_1,x_2,x_3\), or in the endpoint limit at \(L\).

Write \(\omega=W(0)\) and
\(D=(-c\cos x_1+s\cos x_2+\cos x_3)/\cos L\).
The previously proved rational bounds give

\[
\omega<.063,\quad D<1.092,\quad c<.667,
\quad x_1<.104,\quad x_2<.122,
\quad x_2-x_1<.019,\quad L-x_3<.065.
\]

At zero, \(U(0)<.063\). At \(x_1\),
\(W(x_1)=\omega\cos x_1<.063\), and hence

\[
U(x_1)<\frac{.063}{1-(7\cdot.104)^2/2}
=\frac{7875}{91876}<\frac{81}{500}.
\]

On \([x_1,x_2]\),
\(W(u)=\omega\cos u+c\sin(u-x_1)\). Therefore

\[
U(x_2)<
\frac{.063+.667\cdot.019}{1-(7\cdot.122)^2/2}
=\frac{75673}{635342}<\frac{81}{500}.
\]

On \([x_3,L]\), \(W(u)=D\sin(L-u)\). Put \(d=L-x_3\).
The inequalities \(\sin d\le d\) and
\(\sin7d\ge7d-(7d)^3/6\) give

\[
U(x_3)
<\frac{1.092}{7-(343/6)(.065)^2}
=\frac{37440}{231719}<\frac{81}{500}.
\]

Finally, as \(u\) tends to \(L\) from below, \(U(u)\) tends to \(D/7<1.092/7<81/500\).
These endpoint checks prove (RA1).

## Consequence without a symmetry assumption

For an arbitrary body, align the seventh curvature coefficient with the
reference heptagon and write \(r-r^{(7)}=\operatorname{sign}(\cos7\theta)v\),
\(0\le v\le1\), with deficit \(\varepsilon=2/\pi-|r_7|\).
Let \(\bar v\) be its dihedral average. The average of the fourteen
reference active triangle variations is

\[
\overline M=M_7-\int_0^L W(u)\bar v(u)\,du,
\qquad
\varepsilon=\frac{28}{\pi}\int_0^L\bar v(u)\cos7u\,du.
\]

Thus the maximum oscillation over the relevant reflected fixed-aspect
families satisfies

\[
\boxed{M\ge M_7-\kappa_*\varepsilon,
\qquad \kappa_* =\frac{81\pi}{14000}.}
\tag{RA2}
\]

If \(\gamma=M-\overline M\) is the active-triangle spread, then

\[
\boxed{0\le\gamma\le M-M_7+\kappa_*\varepsilon.}
\tag{RA3}
\]

All displayed decimal endpoints in this proof are exact rationals.


# Two elementary outer-range exclusions for arbitrary right triangles

Let \(R_{\mathrm{rt}}(K)\) be the minimum containing-right-triangle area divided
by the area of a width-one body. Write

\[
\beta=1+1/\sqrt2,\qquad G=\|g_{\pi/4}\|_\infty,
\qquad A=\pi/4-\delta.
\]

For the optimal regular-heptagon aspect \(\alpha_*\), let

\[
B_*=(1+\cos\alpha_*+\sin\alpha_*)/2,
\quad S_*=\sin2\alpha_*,
\]

and let \(M\) be the larger of the oscillation norms for the two full
orientation families with aspects \(\alpha_*\) and
\(\pi/2-\alpha_*\). Antipodal oddness makes each oscillation norm equal
to the maximum of the corresponding signed oscillation. Therefore

\[
R_{\mathrm{rt}}(K)\le
\min\left\{\frac{(\beta-G)^2}{2A},
\frac{(B_*-M)^2}{S_*A}\right\}.
\tag{RO1}
\]

The exact heptagon calculation gives
\(C_7>1.8759\), where \(C_7=1.8759621693976204\ldots\).

## Proposition

Every competitor with \(R_{\mathrm{rt}}(K)\ge C_7\) satisfies

\[
\boxed{G<9/1000,\qquad M<9/1000.}
\tag{RO2}
\]

In particular, the weaker outer restriction \(M<13/1000\) is valid.

## Proof

The already proved curvature-energy estimates give

\[
\delta\le\frac\pi{192}+\frac{3\pi}{2}G^2,
\qquad \delta\le\frac\pi{32}.
\tag{RO3}
\]

Put \(G_1=\sqrt{5/288}\). On \([9/1000,G_1]\), the first
bound gives

\[
R_{\mathrm{rt}}(K)\le
F(G):=\frac{(\beta-G)^2}
 {2\pi(47/192-(3/2)G^2)}.
\]

The derivative of \(F\) has the sign of
\((3\beta/2)G-47/192\); hence its maximum on this interval occurs at
an endpoint. The rational estimates

\[
\beta<\frac{1707107}{10^6},\qquad
\pi>\frac{314159}{10^5},\qquad G_1>\frac{13}{100}
\]

give, by direct rational arithmetic,

\[
F(9/1000)<\frac{9379}{5000}=1.8758,
\qquad
F(G_1)<\frac{181}{100}=1.81.
\tag{RO4}
\]

For \(G\ge G_1\), the second inequality in (RO3) gives the decreasing
bound \((\beta-G)^2/(2\cdot7\pi/32)\), whose value at \(G_1\)
is already covered by (RO4). Thus \(R_{\mathrm{rt}}\ge C_7\) requires
\(G<9/1000\).

Consequently

\[
A>A_0:=\pi\left(\frac{47}{192}
                 -\frac32\left(\frac9{1000}\right)^2\right).
\tag{RO5}
\]

The exact bracket \(1.11839<\tan\alpha_*<1.11841\) implies

\[
B_*<\frac{120601}{100000}=1.20601,
\qquad S_*>\frac{99377}{100000}=.99377.
\tag{RO6}
\]

Both follow by squaring positive rational quantities: the functions
\((1+z)/\sqrt{1+z^2}\) and \(2z/(1+z^2)\) decrease for \(z>1\).
If \(M\ge9/1000\), (RO1), (RO5), and (RO6) give

\[
R_{\mathrm{rt}}(K)
<\frac{(120601/100000-9/1000)^2}
 {(99377/100000)(314159/100000)
 [47/192-(3/2)(9/1000)^2]}
<\frac{9379}{5000}<C_7.
\]

This proves (RO2). The needed monotonicity in \(M\) holds because all
triangle numerators are positive; indeed width one gives their lower
bound one. No symmetry or small-perturbation hypothesis has been used.

All numerical comparisons in this note are exact rational comparisons;
the accompanying short script verifies them without floating-point input.


# An analytic exclusion of seventh-harmonic deficit at least 2/5

Retain the width-one normalization and write
\(x=|r_7|\), \(\varepsilon=2/\pi-x\). Let
\(C_7=1.8759621693976204\ldots\) be the exact regular-heptagon
arbitrary-right enclosure ratio.

## Proposition

If \(R_{\mathrm{rt}}(K)\ge C_7\), then

\[
\boxed{\varepsilon<2/5.}
\]

Together with the local theorem and the outer-range proposition, only
\(1/160<\varepsilon<2/5\), \(0\le G,M<9/1000\) remains for the
global finite parameter certificate.

## Constants and established estimates

Put

\[
s=\sqrt2,\quad b=(1+s)/2,\quad L=b+1,\quad \beta=sb,
\quad E_*=(2+s)/8,
\]

\[
B=\left(\frac{4552417071303563}{7083376759800000}\right)^2,
\quad c_0=\frac{9\pi B}{2240},\quad
a=\frac{\pi E_*}{448}+c_0,
\quad\xi=\frac\pi{240},\quad\eta=\frac{\pi(s-1)}8,
\]

\[
m=\frac{38\sqrt{95}-185}{105},\quad
\alpha_0=\frac\pi{12m},\quad
\kappa=\frac{110}{7m}(1-1/s),\quad G_c=\frac1{112s}.
\]

For \(G\le G_c\), the established area and exact aspect-descent bounds are

\[
\delta\le a+\xi x^2+\eta G,
\quad
\min Q\le b-
\max\left\{\frac Gs,
\frac{[\alpha_0x-\kappa G]_+^2}{2L}\right\}.
\tag{RF1}
\]

## Small isosceles oscillation

For each fixed \(x\), the ratio bound obtained from (RF1) increases until
the two terms in the maximum agree and decreases afterwards. At agreement
write \(G=sz\); then

\[
\alpha_0x=\sqrt{2Lz}+\kappa sz.
\tag{RF2}
\]

The peak ratio is

\[
P(x)=\frac{(b-z(x))^2}{\pi/4-a-\xi x^2-\eta sz(x)}.
\tag{RF3}
\]

For completeness, substituting (RF2) writes its denominator as
\(D_0-K_1z-K_3z^{3/2}-K_2z^2\), where

\[
D_0=\pi/4-a,\quad
K_1=2\xi L/\alpha_0^2+\eta s,\quad
K_3=4\xi\kappa\sqrt L/\alpha_0^2,\quad
K_2=2\xi\kappa^2/\alpha_0^2.
\]

The derivative of (RF3) has the sign of

\[
K_1(b+z)-2D_0+\tfrac12K_3\sqrt z(3b+z)+2bK_2z>0,
\]

since already \(K_1b>2D_0\). Thus \(P\) increases in \(x\).
The agreement lies below \(G_c\) even at \(x=2/\pi\). The decreasing
branch after agreement follows directly from
\(\eta(b+G/s)-(2/s)(D_0-\xi x^2)<0\). All these comparisons are
included in the exact scalar certificate.

If \(\varepsilon\ge2/5\), then
\(x\le x_0:=2/\pi-2/5\). Define

\[
\Gamma=\frac{\kappa s}{2L},\qquad
j_0=\frac{2\alpha_0x_0}
 {1+\sqrt{1+4\Gamma\alpha_0x_0}},\qquad z_0=j_0^2/(2L).
\]

Equation (RF2) holds with \(x=x_0,z=z_0\). Exact interval arithmetic gives

\[
P(x_0)<1.875933<1.875962<C_7.
\tag{RF4}
\]

## Remaining oscillations

The outer-range proposition already excludes \(G\ge9/1000\).
For \(G_c\le G<9/1000\), keep the invisible energy \(E\) in the
area bound. Completing a square in \(\sqrt{1/2-E}\) gives the globally
valid estimate

\[
\begin{aligned}
\delta
&\le c_0+\xi x^2+\frac{\pi E}{448}
 +\frac{\pi G}{4}\sqrt{(2-s)(1/2-E)}\\
&\le c_0+\xi x^2+\frac\pi{896}+7\pi(2-s)G^2.
\end{aligned}
\tag{RF5}
\]

This step discards the upper restriction \(E\le E_*\), so no endpoint
condition on the maximizing \(E\) is needed. Hence, for \(x\le x_0\),

\[
R_{\mathrm{rt}}(K)
\le\frac{(\beta-G_c)^2}
 {2[\pi/4-c_0-\xi x_0^2-\pi/896-7\pi(2-s)(9/1000)^2]}
<1.867<C_7.
\tag{RF6}
\]

Equations (RF4) and (RF6) prove the proposition. Its proof requires only
the previously proved Fourier and aspect-descent estimates plus a fixed
number of exact scalar comparisons; no parameter grid is used.


# Completion of the sharp constant-width right-triangle theory

## The sharp theorem

For every planar convex body \(K\) of positive constant width,

\[
\boxed{\min_{T\supset K,\ T\text{ right}}
\frac{A(T)}{A(K)}\le C_{7,\mathrm{rt}}
=1.87596216939762040335\ldots.}
\]

The constant is best possible. Equality holds exactly for regular Reuleaux
heptagons, up to similarity. There are no symmetry, smoothness, finite-arc,
or finite-contact assumptions.

Together with the completed isosceles theorem, this determines both sharp
universal constants over all constant-width bodies:

| Allowed containing triangles | Sharp area ratio | All extremal bodies |
|---|---:|---|
| Arbitrary right triangles | \(1.87596216939762040335\ldots\) | Regular Reuleaux heptagons, up to similarity |
| Isosceles right triangles | \(1.8841974735258338\ldots\) | Regular Reuleaux heptagons, up to similarity |

The arbitrary-right proof combines analytic inequalities and local rigidity
with a finite computer-checked rational certificate for the remaining global
parameter range. The certificate uses exact integers and fractions; no
floating-point optimizer is trusted in verification. This is a mathematical
research proof with computational certification, not a Lean formalization or
an externally peer-reviewed publication.

## Exact value

Set

\[
p=\pi/7,\qquad
 a=4\sin^2(p/2),\qquad d=2\sin(p/2)\sin(2p).
\]

Let \(z_*\) be the unique root in \((111/100,113/100)\) of

\[
z+\frac{z^2-1}{\sqrt{1+z^2}}
-\frac{z^2-a}{\sqrt{z^2-2dz+a}}=0.
\]

Then

\[
\boxed{C_{7,\mathrm{rt}}=
\frac{[\sqrt{1+z_*^2}+z_*-\sqrt{z_*^2-2dz_*+a}]^2}
 {z_*[\pi-7\tan(\pi/14)]}.}
\]

The exact heptagon calculation proves that this is the minimum enclosure
ratio of the regular heptagon, not merely the area of a selected triangle.
It also proves uniqueness of its optimal triangle up to the body's
symmetries. The optimal aspect is
\(\alpha_* = \arctan z_*=0.8412303032638002\ldots\).

## Global proof

Scale the width to one. Write \(h=1/2+f\) for the support function and
\(r=f+f''\) for the centered curvature. Constant width gives
\(|r|\le1/2\), antipodality, and a zero first Fourier harmonic. Use
\(r_n=\pi^{-1}\int_0^{2\pi}r(\theta)e^{-in\theta}\,d\theta\).
Rotate so that \(r_7=-x\) is real and set

\[
\varepsilon=2/\pi-x.
\]

Suppose the body's minimum right-triangle ratio is at least
\(C_{7,\mathrm{rt}}\). The argument divides into three exhaustive ranges.

1. If \(\varepsilon\le1/160\), the full-body local rigidity theorem
   proves the desired bound, with equality only for the heptagon. This
   theorem treats arbitrary measurable curvature perturbations.
2. If \(\varepsilon\ge2/5\), the analytic far-harmonic exclusion gives
   a ratio below \(1.875933<C_{7,\mathrm{rt}}\), a contradiction.
3. The remaining range \(1/160\le\varepsilon\le2/5\) is excluded by
   the finite rational certificate described below. The outer-range lemma
   first forces the two relevant oscillation norms into \([0,9/1000]\).

Thus every possible equality case lies in the local range, where rigidity
identifies it. The regular heptagon attains the constant by the exact
calculation. Restoring the width proves the theorem up to similarity.

## What the certificate proves

Let \(G\) be the centered isosceles-leg supremum norm, and let \(M\) be
the larger centered numerator norm for right triangles with aspect
\(\alpha_*\) and its reflected aspect. Put
\(\beta=1+1/\sqrt2\), \(b=(1+\cos\alpha_*+\sin\alpha_*)/2\).
The minimum areas within these comparison families are respectively

\[
(\beta-G)^2/2,\qquad (b-M)^2/\sin(2\alpha_*).
\]

For \(\delta=\pi/4-A(K)\), a potential counterexample must satisfy both

\[
\delta\ge\frac\pi4-\frac{(\beta-G)^2}{2C_0},\qquad
\delta\ge\frac\pi4-\frac{(b-M)^2}{C_0\sin(2\alpha_*)},
\quad C_0=1.875962<C_{7,\mathrm{rt}}.
\tag{RS1}
\]

The certificate proves that these two inequalities are incompatible with
necessary curvature inequalities throughout the closed box

\[
\mathcal B=[1/160,2/5]\times[0,9/1000]^2
\quad\text{in }(\varepsilon,G,M).
\tag{RS2}
\]

Only the 99 odd coefficients of degrees \(3,5,\ldots,199\) are retained,
with variables \(q_n=|r_n|^2\). Every discarded harmonic is accounted for
by the analytic tail bound

\[
\delta\le\frac\pi2\sum_{3\le n\le199,\ n\text{ odd}}
\frac{q_n}{n^2-1}+\frac\pi{4(201^2-1)}.
\tag{RS3}
\]

This follows from Parseval's bound \(\sum q_n\le1/2\). It imposes no
finite Fourier-support assumption on the body.

### The necessary inequalities

The finite system includes Parseval, the octagonal projected-energy bound,
the joint seventh/ninth bound, both comparison-family mean-square bounds,
and the sharp invisible-energy cap derived from Bayen's octagon-rotor
minimum theorem. These are proved in the preceding sections and accompanying
proof notes.

The positive curvature discrepancy
\(v|\cos7\theta|\) yields the exact Toeplitz inequalities. For example,

\[
(\sqrt{q_9}-\sqrt{q_5})^2
\le2\varepsilon^2+\varepsilon(\sqrt{q_3}+\sqrt{q_{11}}),
\]

\[
(\sqrt{q_9}-\sqrt{q_5})^2+q_{15}
\le4\varepsilon^2+2\varepsilon\sqrt{q_{13}}.
\]

The two reflected seven-point comparison families also give unconditional
coefficient bounds. Let \(\overline g\) be the average of the fourteen
reference values of the centered numerator, and put
\(\gamma=M-\overline g\). Equivalently, this is their mean triangle
numerator minus the minimum over both full orientation families. Then

\[
\begin{aligned}
|r_3|&\le\min\{.18\varepsilon+8\gamma,
                         .05\varepsilon+13\gamma\},\\
|r_5|&\le\min\{.46\varepsilon+27\gamma,
                         .12\varepsilon+31\gamma\},\\
|r_9|&\le1.2\varepsilon+300\gamma,\\
|r_{11}|&\le1.1\varepsilon+230\gamma.
\end{aligned}
\tag{RS4}
\]

Here every terminating decimal is rational, and

\[
0\le\gamma\le M-M_{7,\mathrm{rt}}
                    +\frac{81\pi}{14000}\varepsilon.
\tag{RS5}
\]

The residual-kernel bounds underlying (RS4) have exact polynomial interval
certificates, including all derivative jumps. The bounds hold globally;
smallness of \(\varepsilon\) is not assumed.

Aliasing supplies the other coefficient bounds. For odd \(j\ge3\), the
correct bound over the entire parameter range is

\[
|r_{7j}|\le\left|\frac{2}{\pi j}-\varepsilon\right|
                         +(j-1)\varepsilon.
\tag{RS6}
\]

The shorter expression \(2/(\pi j)+(j-2)\varepsilon\) is used only on
its valid branch. This distinction is included in the certified system.

### From nonlinear inequalities to rational linear systems

The box (RS2) is partitioned into 190 closed rational subboxes. Within each
subbox, every convex quadratic upper bound is replaced by its secant:

\[
y^2\le(\ell+u)y-\ell u\qquad(\ell\le y\le u).
\tag{RS7}
\]

This also applies when \(y\) is an affine expression in
\(\varepsilon,G,M\), as in (RS4)--(RS5). The known seventh coefficient gets
both a quadratic upper secant and a lower tangent. For the absolute-value
branch (RS6), the square is convex and its endpoint secant remains valid.

The positive-moment conditions are convex in the squared amplitudes.
Their supporting linear inequalities are explicit applications of

\[
2\sqrt{ab}\le t a+b/t,\qquad
\sqrt a\le a/(2s)+s/2\qquad(t,s>0).
\tag{RS8}
\]

The auxiliary \(t,s\) are recorded positive rational numbers. They need
not be optimal. Where an inequality contains
\(|2/(3\pi)-\varepsilon|\), both outward endpoints of its range are
used; it is not frozen at an unjustified endpoint.

All constants and matrix entries are rational outward enclosures. A separate
exact verifier derives them from Machin's identity, alternating
trigonometric series, integer square-root bounds, and the exact bracket for
\(z_*\). The table records 49 scalar constants and 594 spectral entries.

### Exact dual certificate and coverage

For a leaf box, write its rational necessary inequalities as
\(Ay\le d\), with nonnegative variables \(q_n,\varepsilon,G,M\), and
one unrestricted slack variable \(z\). A genuine counterexample makes
\(z=0\) feasible. Each leaf comes with a nonnegative rational vector
\(\lambda\). Normalize it so that the coefficient of \(z\) in
\(\lambda A\) is exactly one.

Let \(t_j\) be the other coefficients of \(\lambda A\), and let
\(U_j\) be a valid upper bound on the corresponding nonnegative variable.
Then every feasible point satisfies

\[
z\le \lambda d+\sum_j\max\{-t_j,0\}U_j.
\tag{RS9}
\]

The right side is strictly negative in all 190 leaves. Thus none admits a
counterexample with \(z=0\). This test absorbs any residual coefficient
from rounding the discovery solver's dual vector; exact solver optimality
is never assumed.

The weakest normalized leaf bound is still less than \(-6\times10^{-7}\). The data contain 2,354 nonzero rational dual weights.

The verifier also checks that the closed leaves cover (RS2) exactly, with no
missing region. Shared boundary faces cause no difficulty because each
leaf's inequalities are closed and its contradiction is strict.

The discovery program used floating-point linear optimization to find the
subdivision and dual vectors. The final certificate checker uses only
Python's standard library and exact fractions. The finite rational data,
all necessary scalar certificates, and the independent audit are included
in the research package. Lean verification and external peer review remain.

The canonical data are `rt_global_certificate.json`. The independent exact matrix builder is `rt_global_certificate_core.py`, and `rt_global_certificate_verify.py` checks every dual inequality and the complete cover. These files, the rational constant table, and all scalar-verification scripts are supplied together.

## Scope of completion

Both sharp enclosure constants and every extremal constant-width body are
now determined by the proof package. The unrestricted problem over arbitrary
planar convex bodies is outside this theorem: the curvature box, antipodal
Fourier structure, and rotor reduction used here depend essentially on
constant width.


# A broader elementary enclosure statement

For an arbitrary planar convex body, without constant width, let $P(K)$ be its perimeter. The mean of the correctly shifted isosceles leg function is

$$
\operatorname{mean}F=\frac{2+\sqrt2}{2\pi}P(K).
$$

Thus some containing isosceles right triangle satisfies

$$
A(T)\le\frac{3+2\sqrt2}{4\pi^2}P(K)^2.
$$

In particular, the factor-two conclusion holds for every convex body with isoperimetric quotient

$$
\frac{4\pi A(K)}{P(K)^2}\ge\frac{3+2\sqrt2}{2\pi}
=0.9276229873\ldots.
$$

This is an elementary averaging corollary, not a novelty claim. The substantially stronger constants above use the full constant-width curvature constraint.

# Literature, verification, and scope

Thäle [1] records Linderholm's 1985 question and proves the published constant-width estimate $2.07016\ldots$. It cites affirmative results for trapezoids and quadrilaterals and earlier investigations of particular shapes. The present literature audit did not locate an earlier universal constant-width bound below two. This search finding does not certify priority; specialist review and further historical checking remain appropriate before a novelty claim.

The displayed hypotenuse construction in [1] uses the direction $u(t)+u(t+\pi/2)$ with the support value $\sqrt2h(t)$. The matching support value is $\sqrt2h(t+\pi/4)$. The present proof uses the latter throughout. This observation concerns the displayed construction; it is not a claim that the conclusion of [1] is false.

The isosceles theorem and the arbitrary-right local rigidity theorem have analytic proofs. The unrestricted arbitrary-right completion additionally uses a finite exact rational certificate: 190 closed parameter boxes, with nonnegative rational dual weights independently checked without an optimization solver. Floating-point computation was used to discover these weights; only the supplied rational inequalities and their exact verification enter the global certificate. All omitted Fourier modes are controlled by an analytic tail bound. No Lean formalization or external peer review is claimed.

Both sharp enclosure problems over all constant-width bodies are closed by Theorems 1 and 2, including uniqueness of every extremal shape. The proof does not infer ratio extremality from Minkowski symmetrization. Averaging is used for linear comparison functionals and the separately proved invisible-energy inequality; unrestricted curvature perturbations are then handled by rigidity and the exact global certificate. The problem for arbitrary planar convex bodies without constant width remains outside this result.

The minimum-area statement for bodies with prescribed cyclic or dihedral symmetry is already known [4]. The new comparisons above control the enclosure numerator and the body area jointly; they do not follow merely from area minimization.

The accompanying research notes contain two further structural results: a conditional reduction showing that a global maximizer with $m$ minimizing triangle parameters is a Reuleaux polygon with at most $9m$ arcs, and an exact solution of the orientation-independent isosceles-enclosure subproblem by identification with Bayen's minimum-area octagon rotor [5]. The finiteness assumption in the first statement remains unproved, but neither completed sharp theorem depends on it. The rotor minimization theorem in the second is existing literature and is explicitly used in the sharp invisible-energy bound.

## References

1. Christoph Thäle, *A note on a problem posed by Linderholm*, Journal of Geometry **117**, article 1 (2026), published online 22 November 2025. [doi:10.1007/s00022-025-00783-4](https://doi.org/10.1007/s00022-025-00783-4). The open publisher text supplies the contemporary comparison and historical references.

2. H. Groemer, *Stability theorems for convex domains of constant width*, Canadian Mathematical Bulletin **31** (1988), 328--337. [doi:10.4153/CMB-1988-048-3](https://doi.org/10.4153/CMB-1988-048-3). Background on constant-width area and stability; not needed for the new estimates.

3. Greg Kuperberg, *Circumscribing constant-width bodies with polytopes*, New York Journal of Mathematics **5** (1999), 91--100. [Primary article](https://nyjm.albany.edu/j/1999/5-6.pdf). Related support-function and circumscription framework; not used as a novelty claim for the present constants.


4. Javier Falco and Sergii Myroshnychenko, *Area Minimization Among Group-Invariant Planar Convex Bodies of Constant Width*, preprint (2026). [arXiv:2608.05125](https://arxiv.org/abs/2608.05125). Establishes the minimum-area classification under prescribed finite symmetry; this is distinct from maximizing a triangle-enclosure ratio.

5. Térence Bayen, *Analytical Parameterization of Rotors and Proof of a Goldberg Conjecture by Optimal Control Theory*, SIAM Journal on Control and Optimization **47** (2008--2009), 3007--3036. [doi:10.1137/070705325](https://doi.org/10.1137/070705325). Theorem 1.1 and Proposition 2.11 identify the minimum-area regular-octagon rotor used in the boundary-case note and the global invisible-energy inequality.
