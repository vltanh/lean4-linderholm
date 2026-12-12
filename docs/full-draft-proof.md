# Full draft proof: sharp right-triangle enclosures of constant-width bodies

**Working mathematical draft — 12 December 2026.**

This document assembles the complete proposed written proof: the arbitrary-body
analytic reduction, exact heptagon calculation, isosceles proximity and rigidity,
arbitrary-right rigidity, and the global hand-proof replacement. Explicit
arithmetic appendices replace references to separate computational scripts.

**Formalization status:** the accompanying Lean development is partial and
uncompiled. This written proof does not claim that the full geometric theorem
has been proved in Lean or accepted by Palomar. No build, compilation,
Comparator run or CI was performed. Independent expert review remains outstanding.

## The statements

For a compact convex planar set $K$ with nonempty interior, define
$$
R_{\rm rt}(K)=\min_{\substack{T\supseteq K\\T\ {\rm right}}}\frac{A(T)}{A(K)},
\qquad
R_{\rm iso}(K)=\min_{\substack{T\supseteq K\\T\ {\rm right\ isosceles}}}
\frac{A(T)}{A(K)}.
$$
All areas are ordinary two-dimensional Lebesgue areas. The support construction
below proves attainment of both minima.

**Theorem.** For every planar convex body of positive constant width,
$$
R_{\rm rt}(K)\le C_{\rm rt}=1.87596216939762040335\ldots,\qquad
R_{\rm iso}(K)\le C_{\rm iso}=1.8841974735258338\ldots.
$$
Both constants are best possible. For each inequality, equality holds exactly
for regular Reuleaux heptagons up to positive scaling, translation, rotation
or reflection.

Here are the exact constants. Put
$$
L=\pi/14,\quad p=\pi/7,\quad A_7=(\pi-7\tan L)/2,\quad
a_7=4\sin^2L,\quad d=2\sin L\sin2p,\quad e=2\sin L\cos2p.
$$
Let $z$ be the unique root in $(111/100,113/100)$ of
$$
\Phi(z)=z+\frac{z^2-1}{\sqrt{1+z^2}}-
\frac{z^2-a_7}{\sqrt{z^2-2dz+a_7}}=0.
$$
Then
$$
C_{\rm rt}=
\frac{\bigl(\sqrt{1+z^2}+z-\sqrt{z^2-2dz+a_7}\bigr)^2}{2zA_7},
$$
and
$$
C_{\rm iso}=
\frac{\left(1+\sqrt2-
\dfrac{\sqrt{2+4\sin^2(L/2)-4\sqrt2\sin L\sin(L/2)}}{2\cos L}\right)^2}
{\pi-7\tan L}.
$$
Root existence, uniqueness, denominator signs and geometric optimality are
proved below. The decimals are descriptive; the proof uses the exact expressions.

The reference body is the intersection of the seven unit closed disks centered
at the vertices of a regular heptagon of circumradius $1/(2\cos L)$.
Its support, constant width, actual area and optimal triangles are identified
explicitly.

## Reading the proof

The foundation applies to all constant-width bodies, including those with
nonsmooth boundaries. The exact heptagon calculation supplies the sharp
constants and active comparison triangles. Proximity and local rigidity then
settle the isosceles theorem. For arbitrary right triangles, local rigidity
and the subsequent near, middle, farther and outer exclusions cover every
seventh-curvature deficit $\varepsilon=2/\pi-|r_7|$.

The final assembly, after the two arithmetic appendices, states the argument
with all quantifiers, attainment, sharpness and both directions of equality.

Equation tags and symbols are local to their named sections. In particular,
$C_7$ denotes the isosceles constant in the isosceles sections and the
arbitrary-right constant in the arbitrary-right sections.

The theorem addresses the entire constant-width class. The general Linderholm
problem for arbitrary convex bodies without constant width is outside its scope.


---

# Auxiliary spectral constants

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




---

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



## Why the reduction includes nonsmooth bodies

The support function of a compact body is periodic and Lipschitz. If $x_t$
supports it in direction $u(t)$, then
$h(t+s)+h(t-s)\ge2h(t)\cos s$. Multiply by a nonnegative smooth periodic
test function, integrate, shift variables, divide by $s^2$, and let $s\to0$.
This gives $\int h(\varphi''+\varphi)\ge0$. Hence the distribution
$\mu=h+h''$ is a nonnegative Radon measure.

The width identity implies $\mu+\mu(\,\cdot+\pi)=dt$. Therefore $0\le\mu\le dt$,
and the Radon–Nikodym theorem gives $\mu=\rho\,dt$ with $0\le\rho\le1$
almost everywhere and $\rho(t)+\rho(t+\pi)=1$ almost everywhere.
Since $h''=\rho-h$ is essentially bounded, $h$ has a $W^{2,\infty}$,
hence $C^{1,1}$, representative. It agrees everywhere with the original
continuous support function.

Distributional integration by parts shows that the first coefficient of
$\rho=h+h''$ vanishes. Translating removes the first coefficient of $h$.
The antipodal identity removes all even nonconstant modes and fixes its
constant term at $1/2$.

The area formula above is the actual Euclidean area. At a differentiability
direction the unique support point is
$X(t)=h(t)u(t)+h'(t)u^\perp(t)$; differentiation of the support maximum from
both sides gives uniqueness. Almost everywhere,
$X'(t)=\rho(t)u^\perp(t)$ and $\det(X,X')=h\rho$.
Green's area formula gives
$A(K)=\frac12\int h\rho=\frac12\int(h^2-h'^2)$.
To handle constant portions of $X$, replace $h$ by $h*\psi_j+\epsilon_j$,
where $\psi_j$ is a smooth nonnegative periodic approximate identity and
$\epsilon_j>0$ tends to zero. The resulting curvature is strictly positive;
the supports and first derivatives converge, and the convex bodies converge
in Hausdorff distance. Both their areas and the displayed integrals converge.
This proves the formula for the original body.

Parseval applies to $r,h'\in L^2$. In the coefficient normalization used here,
$\int r^2=\pi\sum q_n\le\pi/2$, giving
$A(K)=\pi/4-(\pi/2)\sum q_n/(n^2-1)$.
Positive denominator weights make each finite tail relaxation valid for the
whole infinite series. No finite Fourier support assumption is introduced.

## Construction and attainment of the comparison triangles

Let $e=u(t)$, $f=u(t+\pi/2)$, $c=\cos\alpha>0$ and $s=\sin\alpha>0$.
Write $a=h(t+\pi)$, $b=h(t+3\pi/2)$ and $v=-ae-bf$.
Every $x\in K$ has nonnegative coordinates
$X=\langle x,e\rangle+a$ and $Y=\langle x,f\rangle+b$.
The third support inequality is $cX+sY\le H$, where
$H=h(t+\alpha)+ca+sb$.

The intersection of the three halfplanes is the triangle with vertices
$v$, $v+(H/c)e$ and $v+(H/s)f$. The barycentric coefficients of $x$ are
$cX/H$ and $sY/H$. Its legs are perpendicular and have lengths $H/c,H/s$,
so its actual area is $H^2/(2cs)=H^2/\sin(2\alpha)$.

It is nondegenerate: constant width gives $h(n)+h(-n)=1$, for $n=ce+sf$,
and nonnegative corner coordinates give $h(-n)\le ca+sb$. Hence $H\ge1$.
Conversely, choosing the legs of any containing right triangle as coordinate
axes and tightening all three sides gives exactly this support triangle,
without increasing area. The support family therefore covers every possible
optimal enclosure.

The numerator is continuous in both parameters, while
$H^2/\sin(2\alpha)\ge1/\sin(2\alpha)$ tends uniformly to infinity at
the two endpoint aspects. A single isosceles triangle gives a finite
comparison value. Restricting to a compact aspect interval away from those
endpoints and one full orientation period therefore attains the arbitrary-right
minimum. The isosceles minimum is attained on the compact orientation circle.
Every later minimum is thus realized by an actual triangle.

## Distributional identities and equality

The later point-mass decompositions are identities of finite signed measures.
Their coefficients are bounded and the inverse-curvature weights
$(n^2-1)^{-1}$ are summable. The continuous Green potentials and their
piecewise bounded derivatives justify integration by parts against the
bounded-variation primitives. Equivalently, truncate Fourier series and
pass to the limit using the summable bounds.

If the switch-distance moment $T$ vanishes, its nonnegative integrand has
a positive distance factor except at fourteen points. The bounded density
$v$ is therefore zero almost everywhere. Thus
$(D^2+1)(h-h_7)=0$, and $h-h_7=a\cos t+b\sin t$, exactly a translation.
Undoing phase rotation and width normalization gives similarity to the
reference heptagon.


---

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



---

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



---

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



---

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



---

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
\qquad R(G_1)=1.8056083090\ldots<1.882.
$$

For $G\ge G_1$, use $\delta\le\pi/32$ in (4); the resulting bound decreases with $G$. These elementary comparisons are strictly below $C_*>1.883$. They can be checked using rational bounds for $\pi$ and $\sqrt2$; no extremum search is involved. The intermediate arbitrary-right bound $C_*$ follows.



---

# Exact enclosure constants for the regular Reuleaux heptagon

This section supplies the complete geometric and scalar proof for the explicit
seven-disk body used in the sharp constant-width theorem. It identifies that
body's support and area, exhausts every possible minimizing right triangle,
and proves existence and uniqueness of the relevant aspect root. It does not
by itself prove that the heptagon is extremal among all constant-width bodies.

All terminating decimals below denote exact rationals. Numerical evaluations
of the final constants are descriptive; the proof uses the displayed exact
expressions and rational comparisons.

## 1. The seven-disk body and its exact support

Put
$$
 p=\frac{\pi}{7},\qquad L=\frac p2,\qquad
 R=\frac1{2\cos L},\qquad
 P_j=R(\cos 2jp,\sin 2jp)\quad (j\in\mathbb Z/7\mathbb Z),
$$
and define
$$
 K_7=\bigcap_{j=0}^6\overline B(P_j,1).
$$
All pairwise distances between the vertices are at most one: the largest
chords span three or four steps and have length
$2R\sin3p=2R\cos L=1$. Thus every $P_j$ belongs to $K_7$.
The intersection is compact and convex. Since $R<1$, it contains the open
disk $B(0,1-R)$, so it is a genuine convex body.

Let $u(t)=(\cos t,\sin t)$. For $-L\le t\le L$, the support point is $P_0$.
Indeed,
$$
 P_0-P_3=u(-L),\qquad P_0-P_4=u(L).
$$
The tangent halfplanes of the third and fourth disks at $P_0$ bound every
point of $K_7$, and every direction between $u(-L)$ and $u(L)$ is a
nonnegative combination of these two normals. Since $P_0\in K_7$, this gives
$h(t)=P_0\cdot u(t)=R\cos t$.

For $L\le t\le3L$, put $X(t)=P_4+u(t)$. Its endpoints are $P_0$ and $P_1$.
We now check membership in every disk, including the inactive ones. For fixed
$j$, write $q=P_j-P_4$. Since both endpoints belong to $\overline B(P_j,1)$,
$$
 q\cdot u(L)\ge |q|^2/2,\qquad q\cdot u(3L)\ge |q|^2/2.
$$
Writing
$$
 u(t)=a\,u(L)+b\,u(3L),\quad
 a=\frac{\sin(3L-t)}{\sin2L},\quad
 b=\frac{\sin(t-L)}{\sin2L},
$$
we have $a,b\ge0$ and $a+b\ge1$. The last inequality follows from
$$
 a+b=\frac{\cos(t-2L)}{\cos L}\ge1.
$$
Hence $q\cdot u(t)\ge|q|^2/2$, which is exactly
$|X(t)-P_j|^2\le1$. Consequently $X(t)\in K_7$.
The fourth disk gives the reverse support bound, so
$$
 h(t)=1+P_4\cdot u(t)=1-R\cos(t-p).
$$

Rotating these two pieces through multiples of $2p$ proves the exact
support formula
$$
 h(t)=
 \begin{cases}
 R\cos t,&-L\le t\le L,\\
 1-R\cos(t-p),&L\le t\le3L,
 \end{cases}
 \qquad h(t+2p)=h(t).
 \tag{H1}
$$
The values and first derivatives agree at every junction. Moreover
$h(t+p)=1-h(t)$. Since $\pi=7p$, this is the constant-width identity
$h(t)+h(t+\pi)=1$.

This also identifies the complete boundary. It consists of seven unit-circle
arcs, each of angular extent $p$, joined at the seven vertices. A vertex's
normal cone has angle $p<\pi/2$; every nonvertex arc point has a unique normal.

## 2. Exact area

The boundary description decomposes $K_7$ into its regular seven-gon and
the seven circular segments outside its sides. A segment has area
$(p-\sin p)/2$, and the polygon has area $7R^2\sin(2p)/2$. Therefore
$$
 \begin{aligned}
 A_7
 &=\frac72\bigl(R^2\sin2p+p-\sin p\bigr)\\
 &=\frac{\pi-7\tan L}{2}.
 \end{aligned}
 \tag{H2}
$$
For the simplification, use
$R^2\sin2p=\tan L\cos p$ and
$\sin p=\tan L(1+\cos p)$.
This computes the actual Lebesgue area of the seven-disk intersection.

## 3. All right triangles reduce to the support family

Choose perpendicular unit vectors $u(t)$, $u(t+\pi/2)$, and an acute
aspect angle $0<\alpha<\pi/2$. Tightening the three sides of a containing
right triangle until they support the body gives
$$
 H(t,\alpha)=h(t+\alpha)
   +\cos\alpha\,h(t+\pi)
   +\sin\alpha\,h(t+3\pi/2).
 \tag{H3}
$$
In coordinates based at the intersection of the first two supporting lines,
the third side is
$\cos\alpha\,x+\sin\alpha\,y=H$.
The leg lengths are $H/\cos\alpha$ and $H/\sin\alpha$. Thus its area is
$$
 T(t,\alpha)=\frac{H(t,\alpha)^2}{\sin2\alpha},
 \qquad Q(t,\alpha)=\sqrt{T(t,\alpha)}.
 \tag{H4}
$$
Every containing right triangle can be tightened in this way; tightening
can only decrease area. Hence minimizing (H4) covers all right triangles.

For this body, $H>1$. The perpendicular support lines place $K_7$ in the
positive unit square. Constant width gives
$$
 H=1+\min_{x\in K_7}x\cdot u(\alpha).
$$
A minimum of zero would force the square corner to lie in $K_7$, giving one
boundary point two perpendicular supporting normals. The boundary
description in Section 1 excludes that possibility. Compactness therefore
makes the displayed minimum strictly positive.

In particular $Q^2>1/\sin2\alpha$, uniformly in orientation. A global
minimum exists and stays away from the endpoint aspects $0,\pi/2$.

## 4. Restricting the aspect without a numerical search

Direct integration of (H1), or the square-wave Fourier series of
$h+h''-1/2$, gives nonconstant support frequencies $7k$, with $k$ positive
and odd, of amplitude
$$
 b_{7k}=\frac2{\pi k(49k^2-1)}.
$$
This series converges absolutely. Put
$$
 \varepsilon=b_7=\frac1{24\pi},\qquad E_0=\frac{27}{20000}.
$$
The higher-frequency contribution to (H3) has absolute value at most $E_0$.
For completeness, with $v(x)=1/[x(49x^2-1)]$, convexity and decrease give
$$
 \sum_{\substack{k\ge11\\k\ {\rm odd}}}v(k)
 \le\frac12\int_{10}^\infty v(x)\,dx
 =-\frac14\log(1-1/4900)\le\frac1{19596}.
$$
Consequently
$$
 2\sum_{\substack{k\ge3\\k\ {\rm odd}}}b_{7k}
 <\frac{200}{157}
 \left(\frac1{1320}+\frac1{6120}+\frac1{16800}
              +\frac1{35712}+\frac1{19596}\right)
 <E_0.
$$
The last inequality is a rational cross-multiplication.

The seventh-frequency multiplier has modulus $2|\sin4\alpha|$. Therefore,
for $x=|\alpha-\pi/4|$,
$$
 Q(t,\alpha)\ge q_E(x):=
 \frac{(1+\sqrt2\cos x)/2-2\varepsilon\sin4x-E_0}
      {\sqrt{\cos2x}}.
 \tag{H5}
$$
On $0\le x<\pi/4$, differentiation shows that the derivative has the sign of
$$
 D_E(x)=
 \sin x\bigl((1-2E_0)\cos x+1/\sqrt2\bigr)
 -4\varepsilon\cos2x(3\cos^22x-1).
$$
The first term is strictly increasing. Until $\cos2x=1/\sqrt3$, the
positive expression being subtracted strictly decreases; thereafter it is
nonpositive. The rational checks in Section 9 give
$$
 D_E(\pi/28)>3/40,\qquad
 q_E(\pi/28)>301/250.
$$
Thus $q_E(x)>301/250$ for $x\ge\pi/28$.
Section 8 constructs an actual supporting triangle at $z=28/25$ with
$Q<301/250$. Every global minimizer must consequently satisfy
$$
             \frac{3p}{2}<\alpha<2p.
 \tag{H6}
$$

## 5. Complete contact-pattern exhaustion, including boundaries

Use the rotational period to take $0\le t<2p$, and write
$c=\cos\alpha,\ s=\sin\alpha$.
The support curvature $\rho=h+h''$ is zero on the vertex pieces and one on
the arc pieces. Under (H6), every open piece appears in this table:

| Piece | Orientation | Third-normal condition | $(\rho(t),\rho(t+\pi/2),\rho(t+\alpha))$ |
|---|---|---|---|
| A | $0<t<p/2$ | $3p/2<t+\alpha<5p/2$ | $(0,0,0)$ |
| B0 | $p/2<t<p$ | $t+\alpha<5p/2$ | $(1,0,0)$ |
| B1 | $p/2<t<p$ | $t+\alpha>5p/2$ | $(1,0,1)$ |
| C | $p<t<3p/2$ | $5p/2<t+\alpha<7p/2$ | $(1,1,1)$ |
| D1 | $3p/2<t<2p$ | $t+\alpha<7p/2$ | $(0,1,1)$ |
| D0 | $3p/2<t<2p$ | $t+\alpha>7p/2$ | $(0,1,0)$ |

The table follows by reducing each normal modulo $2p$ and comparing it with
the switch normals $p/2,3p/2$. On each piece,
$$
 H_{tt}=C-H,\quad
 C=\rho(t+\alpha)+c(1-\rho(t))+s(1-\rho(t+\pi/2)).
$$
For B0, C, and D0, respectively, $C=s,1,c$. Since $H>1$, these pieces
have $H_{tt}<0$ and cannot contain orientation minima.

Every boundary of the table adjoins one of these excluded pieces: this is
true at $t=0,p/2,p,3p/2,2p$ and at either third-normal switch.
At a boundary minimum, $H_t=0$ because $H$ is continuously differentiable.
On the adjacent excluded side, $H_{tt}<0$; integrating the derivative
then gives values strictly below the boundary value. Hence boundary minima
are excluded as well.

The exact symmetry
$$
 (t,\alpha)\longmapsto
       (p/2-t\pmod{2p},\,\pi/2-\alpha)
$$
preserves (H3), and interchanges D1 with B1. Thus only A and B1 remain.

## 6. Pattern A has no joint local minimum

The support points in A are $P_0,P_2,P_1$. The smaller stationary value
in orientation is
$$
 H_{\min}=c+s-\sqrt{a+2Dcs},\qquad
 a=4\sin^2L,\qquad D=-a\sin2p.
$$
This follows by writing (H3) as a constant plus a sine wave and squaring its
two coefficients. The sine-wave amplitude is nonzero.

Put $w=1/\sin2\alpha$. Its normalized smaller stationary value is
$$
 Q_A(w)=\sqrt{1+w}-\sqrt{D+aw},
 \qquad 1\le w<\sec(p/2).
$$
Its derivative is strictly negative exactly when
$$
                 a+\sin2p>(1-a)w.
$$
The bounds $a>19/100,\ \sin2p>3/4,\ \sec(p/2)<21/20$ make the left side
larger than $94/100$, while the right side is smaller than
$(81/100)(21/20)=1701/2000<94/100$.

At any joint minimum in the open A piece, orientation must be at its smaller
stationary value; the larger one is an orientation maximum. The smaller
stationary orientation varies smoothly with the aspect locally because its
amplitude is nonzero. Since $Q_A'(w)<0$, the resulting aspect branch has
nonzero derivative except at $\alpha=\pi/4$. At that aspect $w$ has a
strict local minimum, so $Q_A$ has a strict local maximum. Pattern A
therefore supplies no joint local minimum.

## 7. The remaining profile and its unique minimizing root

In B1, (H1) gives
$$
 h(t)=1+P_4\cdot u(t),\quad
 h(t+\pi/2)=P_2\cdot u(t+\pi/2),\quad
 h(t+\alpha)=1+P_5\cdot u(t+\alpha).
$$
Set
$$
 d=2\sin L\sin2p,\qquad e=2\sin L\cos2p,\qquad a=d^2+e^2.
$$
The exact vertex differences are
$P_5-P_4=(d,-e)$ and $P_5-P_2=(0,-1)$. Thus
$$
 H(t,\alpha)=1+s+(cd-s)\cos t-ce\sin t.
$$
For $z=\tan\alpha$, its smaller stationary normalized value is
$$
 Q_B(z)=\frac{N(z)}{\sqrt{2z}},\quad
 N(z)=\sqrt{1+z^2}+z-\sqrt{z^2-2dz+a}.
 \tag{H7}
$$
All radicals and $N(z)$ are positive for $z>0$. The derivative has the
sign of
$$
 \Phi(z)=z+\frac{z^2-1}{\sqrt{1+z^2}}
                -\frac{z^2-a}{\sqrt{z^2-2dz+a}}.
 \tag{H8}
$$
Indeed $2zN'(z)-N(z)=\Phi(z)$.

Here is a global monotonicity proof on the entire relevant aspect range.
Write $u=\sqrt{1+z^2}$, $v=\sqrt{(z-d)^2+e^2}$. Direct differentiation gives
$$
 \Phi'(z)=1+\frac zu+\frac{2z}{u^3}
               -\frac{z-d}{v}-\frac{2e^2z}{v^3}.
$$
By Section 9, the relevant range has $z>79/100$, and
$a>19/100,\ d<7/20,\ e^2<2/25$. Therefore
$$
 v^2-\frac4{25}u^2
 >\frac{21}{25}z^2-\frac7{10}z+\frac3{100}>0
 \quad(z\ge79/100).
$$
The final quadratic equals $311/250000>0$ at $79/100$, and has positive
derivative thereafter. Hence $v/u>2/5$.
Since $e>0$, also $1-(z-d)/v>0$. Consequently
$$
 \Phi'(z)>
 z\left(\frac{z^2+3}{u^3}-\frac{2e^2}{v^3}\right)>0,
$$
where the last sign follows from
$$
 \frac{2e^2}{z^2+3}<\frac4{75}<\frac8{125}<\frac{v^3}{u^3}.
$$
The explicit endpoint comparisons in Section 9 prove
$\Phi(111/100)<0<\Phi(113/100)$.
Continuity and strict increase therefore yield one and only one zero
$z_7$ in the relevant range; it lies in $(111/100,113/100)$.
The profile $Q_B$ strictly decreases before that root and strictly increases
after it.

## 8. Feasibility of the minimizing contact configuration

The smaller stationary orientation is
$$
                 t=\arctan\frac e{z-d}.
$$
For the entire bracket $1.11\le z\le1.13$, the aspect itself lies in (H6):
$\tan(3p/2)<.9<1.11$, since $3p/2<.675$,
$\sin(3p/2)<.675$, and $\cos(3p/2)>3/4$; while
$\tan2p>.78182/.62350>1.13$ by Section 9.
For $111/100\le z\le113/100$, the rational bounds in Section 9 imply
$$
                \frac13<\frac e{z-d}<\frac25.
$$
Thus $p/2<t<p$. For the lower inequality, use
$\tan(p/2)<\tan(\pi/12)=2-\sqrt3<1/3$; for the upper one, use
$\tan p>p>11/25>2/5$.

Put $r=e/(z-d)$. We have $zr<(113/100)(2/5)<1$, so
$0<\alpha+t<\pi/2$, and
$$
 \tan(\alpha+t)=\frac{z+r}{1-zr}
 >\frac{111/100+1/3}{1-(111/100)(1/3)}
 =\frac{433}{189}>\frac{25}{11}>\cot p
 =\tan(5p/2).
$$
Hence $5p/2<\alpha+t<7p/2$, exactly the B1 third-normal condition.
The root configuration therefore gives an actual supporting triangle.
The same verification applies to $z=28/25$.

All global minima exist in the aspect strip, all contact pieces and all their
boundaries have now been exhausted, and the only remaining profile has its
unique minimum at this feasible configuration. Therefore
$$
 \boxed{
 T_7=\frac{\left[\sqrt{1+z_7^2}+z_7-
                    \sqrt{z_7^2-2dz_7+a}\right]^2}{2z_7}},
 \qquad
 \boxed{C_{7,\mathrm{rt}}=T_7/A_7}.
 \tag{H9}
$$
The minimizing triangles are the two reflected configurations, modulo the
rotations and reflections of the heptagon. Numerically,
$C_{7,\mathrm{rt}}\approx1.87596216939762040335$.

## 9. Explicit rational arithmetic for every scalar cutoff

One may obtain $3.14159<\pi<3.14160$ from Machin's identity
$$
 \pi=16\arctan(1/5)-4\arctan(1/239)
$$
and the alternating arctangent series. Four terms for the lower bound of
$\arctan(1/5)$, five for its upper bound, and one or two for
$\arctan(1/239)$ already give these inequalities by rational arithmetic.

For $0\le x\le1$, use
$$
 S_-(x)=x-x^3/6+x^5/120-x^7/5040,\quad
 S_+(x)=S_-(x)+x^9/362880,
$$
$$
 C_-(x)=1-x^2/2+x^4/24-x^6/720,\quad
 C_+(x)=C_-(x)+x^8/40320.
$$
Then $S_-\le\sin\le S_+$ and $C_-\le\cos\le C_+$.
The sine polynomials increase and the cosine polynomials decrease on
$[0,1]$, as their derivatives show directly. Substituting the rational
endpoints for $L=\pi/14$ and $2p=2\pi/7$ gives
$$
\begin{array}{c|cc}
 &\text{lower bound}&\text{upper bound}\\ \hline
 \sin L&.22252&.22253\\
 \sin2p&.78182&.78184\\
 \cos2p&.62347&.62350
\end{array}
$$
All bounds are strict. Multiplying the corresponding endpoints yields
$$
 .198<a<.1981,\qquad .3479<d<.3480,\qquad .277<e<.278.
 \tag{H10}
$$
These also imply $a>19/100,\ d<7/20,\ e^2<2/25$ and
$\sin2p>3/4$.

The endpoint signs in (H8) require only the following rational square bounds:
$$
\begin{array}{c|cc}
 z&u=\sqrt{1+z^2}&v=\sqrt{z^2-2dz+a}\\ \hline
 1.11&u>1.494&v<.8111\\
 1.13&u<1.509&v>.8297
\end{array}
$$
For example, at $1.11$ we have $v^2<.657862<.8111^2$;
at $1.13$, $v^2>.68842>.8297^2$. It follows that
$$
 \begin{aligned}
 \Phi(1.11)
 &<\frac{111}{100}+\frac{2321}{14940}-\frac{10340}{8111}
   =-\frac{2865029}{302945850}<-\frac{47}{5000},\\
 \Phi(1.13)
 &>\frac{113}{100}+\frac{2769}{15090}-\frac{10789}{8297}
   =\frac{5487793}{417339100}>\frac{131}{10000}.
 \end{aligned}
 \tag{H11}
$$
This proves the endpoint signs without evaluating an irrational number.

At $z=28/25$, we similarly have
$$
 u<1.5015,\qquad v>.8202,\qquad \sqrt{2z}>1.4966,
$$
by squaring and using (H10). Thus
$$
                  Q_B(28/25)<\frac{18013}{14966}<\frac{301}{250}.
 \tag{H12}
$$

For the aspect-exclusion boundary, use
$$
 \cos(\pi/28)>.9937,\quad \sqrt2>7071/5000,\quad
 \sqrt{\cos(\pi/14)}<79/80,\quad
 2\varepsilon\sin(\pi/7)\le1/84.
$$
These follow from the same polynomial bounds and $\sin x\le x$.
They give
$$
 q_E(\pi/28)>
 \frac{2497720067}{2073750000}>\frac{301}{250}.
$$
Using instead
$\sin(\pi/28)>11/100,\ \cos(\pi/28)>99/100,$
$1-2E_0>99/100,\ 1/\sqrt2>7/10$, and
$8\varepsilon<50/471$, gives
$$
 D_E(\pi/28)>
 \frac{37045981}{471000000}>\frac3{40}.
$$

Finally, $3p/2>.67$, and
$$
 \tan(.67)\ge
 \frac{x-x^3/6}{1-x^2/2+x^4/24}\bigg|_{x=.67}>\frac{79}{100}.
$$
The denominator is positive, and the final comparison is rational.
Also $\sec(p/2)<\sec(\pi/12)<21/20$, since
$\cos(\pi/12)=(\sqrt6+\sqrt2)/4>20/21$.
These establish every coarse cutoff used above.

## 10. The exact isosceles optimum

For completeness, the same support function also gives the isosceles
constant directly. Write $s=\sqrt2$, $\beta=1+1/s$, $f=h-1/2$, and,
after shifting the orientation variable, set
$$
 g(t)=s f(t)-f(t-L/2)-f(t+L/2).
$$
The function is even, has period $4L$, and changes sign on a shift by $2L$,
so its absolute maximum is found on $0\le t\le L$.

Put $c=\cos(L/2)$. On $0\le t\le L/2$,
$$
 g(t)=R(s-2c)\cos t+1-1/s.
$$
It increases from
$d_0=1-1/s+R(s-2c)<0$. The sign follows from
$$
 2\cos L\,d_0=4(1-1/s)(c-1)(c-1/s)<0.
$$
On $L/2\le t\le L$,
$$
 g(t)=R(U\cos t+V\sin t)-1/s,\quad
 U=s-2\sin L\sin(L/2),\quad V=2\cos L\sin(L/2).
$$
Both $U,V$ are positive. Its derivative has sign
$V\cos t-U\sin t$, which changes once. At the two endpoints this expression
equals, respectively,
$$
 \sin(L/2)(2c-s)>0,\qquad
 2\sin(L/2)(1-sc)<0.
$$
Thus the maximum is $d_1=R\sqrt{U^2+V^2}-1/s>0$.

To compare $d_1$ with $-d_0$, put
$$
 S=8s c^3-4c^2-8s c+6,\qquad
 W=4(s-1)c^2+2c+2-3s.
$$
We have $1/s<c<1$, $W(1/s)=0$, and $W'(c)>0$, so $W>0$.
Direct expansion gives
$$
 S-W^2=(-48+32s)(c-1)(c-1/s)^2(c+1/s)>0.
$$
The inequality $\sqrt S>W$ is exactly $d_1+d_0>0$.
Therefore the oscillation norm is
$$
 G_7=d_1=
 \frac{\sqrt{2+4\sin^2(L/2)-4\sqrt2\sin L\sin(L/2)}}{2\cos L}
 -\frac1{\sqrt2}.
$$
The antipodal identity gives the minimum isosceles leg as $\beta-G_7$,
with attainment. Its triangle area is $(\beta-G_7)^2/2$, and
$$
 \boxed{C_{7,\mathrm{iso}}=
       \frac{(\beta-G_7)^2}{\pi-7\tan L}}
 \approx1.8841974735258338.
$$



---

# Sharp right-triangle extremality in the full dihedral symmetry class

## Theorem

Let $K$ be a planar convex body of constant width, invariant under a rotation through $2\pi/7$ and a reflection through a line through its rotation center. Let $K_7$ denote the regular Reuleaux heptagon. Then

$$
\frac{\min\{|T|: T\text{ is a right triangle containing }K\}}{|K|}
\le C_7,
$$

where $C_7$ is the exact optimal ratio of $K_7$, characterized in the exact heptagon theorem above:

$$
C_7=1.87596216939762040335\ldots.
$$

Equality holds if and only if $K$ is a regular Reuleaux heptagon, up to similarity. The proof covers nonsmooth bodies and imposes no restriction on the number of circular arcs or Fourier modes.

The proof actually constructs a sufficient pair of containing right triangles with fixed aspect angle: they are the two opposite orientations of the optimal triangle of $K_7$, aligned with the chosen reflection axis.

## 1. A complete parametrization of the symmetry class

Scale the width to one, put the rotation center at the origin, and choose the reflection axis to have angle zero. Set

$$
p=\pi/7,\quad L=p/2=\pi/14,\quad
f(\theta)=h(\theta)-1/2.
$$

The support function $h$ is even and $2p$-periodic. Constant width implies $f(\theta+p)=-f(\theta)$, because $\pi=7p$. Consequently

$$
f'(0)=0,\qquad f(L)=0.
$$

Its curvature density satisfies $0\le \rho=h+h''\le 1$. On $[0,L]$, write $v=\rho$; this is an arbitrary measurable function with values in $[0,1]$. Conversely, every such $v$ gives a member of the symmetry class by solving

$$
f''+f=v-1/2,\quad f'(0)=0,\quad f(L)=0,
$$

and extending by evenness and antiperiodicity. The extension is $C^{1,1}$, has nonnegative curvature, and has width one.

Define the positive Green kernel

$$
G(s,t)=\frac{\cos(\min\{s,t\})\sin(L-\max\{s,t\})}{\cos L},
\qquad0\le s,t\le L.
$$

Here $G$ is the inverse of $-\frac{d^2}{ds^2}-1$ with the indicated Neumann and Dirichlet conditions. Write $Gv(s)=\int_0^L G(s,t)v(t)\,dt$. The regular Reuleaux heptagon corresponds to $v=0$ and

$$
f_7(s)=\frac{\cos s}{2\cos L}-\frac12=\frac12G1(s).
$$

Thus every body in the class has

$$
\boxed{f=f_7-Gv,\quad0\le v\le1.}
$$

The choice $v=1$ gives $f=-f_7$, which is the same heptagon rotated through $p$.

## 2. Exact area gain

The support-function area formula and the symmetries give

$$
|K|=\frac\pi4-14\left\langle\frac12-v,G\left(\frac12-v\right)\right\rangle.
$$

Here the inner product is integration on $[0,L]$. Since

$$
A_7:=|K_7|=\frac{\pi-7\tan L}{2},
$$

we obtain the exact identity

$$
\boxed{|K|-A_7=14\langle v,G(1-v)\rangle.}\tag{D1}
$$

This is nonnegative, because the Green kernel is positive. It also gives an elementary proof that $K_7$ minimizes area in this entire symmetry class, with equality only for $v=0$ or $v=1$ almost everywhere.

## 3. The two comparison triangles

Let $\alpha$ and $t$ be the aspect and orientation of the optimal heptagon triangle from the exact theorem. Put

$$
c=\cos\alpha,\quad s=\sin\alpha,\quad H=H_7,
$$

where $T_7=H^2/\sin(2\alpha)$. Define three evaluation angles in $(0,L)$:

$$
x_1=p-t,\qquad x_2=t-p/2,\qquad x_3=3p-t-\alpha.
$$

They satisfy $0<x_1<x_2<x_3<L$. Define

$$
W(r)=-cG(x_1,r)+sG(x_2,r)+G(x_3,r).
$$

The support height of the same triangle for $K$ is

$$
H_K=H+u,\qquad u:=\langle W,v\rangle.
$$

The opposite orientation has support height $H+w-u$, where

$$
w:=\langle W,1\rangle=1+c+s-2H.
$$

We shall verify below that $W>0$ on $[0,L)$. Hence $0\le u\le w$. Put

$$
y=\min\{u,w-u\}.
$$

At least one of the two comparison triangles has area

$$
\boxed{\min |T|\le\frac{(H+y)^2}{\sin2\alpha}.}\tag{D2}
$$

## 4. A two-block Green-kernel estimate

Set

$$
I=[0,x_1],\quad J=[x_1,L],\quad
\omega=W(0),\quad D=\frac{-c\cos x_1+s\cos x_2+\cos x_3}{\cos L}.
$$

On $I$, the Green formula gives $W(r)=\omega\cos r$.

On $[x_1,x_2]$, the function $W(r)/\sin(L-r)$ is a constant plus a positive multiple of $\cos r/\sin(L-r)$. The positive coefficient is

$$
\frac{s\sin(L-x_2)+\sin(L-x_3)}{\cos L}.
$$

On $[x_2,x_3]$ the same assertion holds, with positive coefficient $\sin(L-x_3)/\cos L$. On $[x_3,L)$ the ratio is the constant $D$. Since $\cos r/\sin(L-r)$ increases, we have

$$
0<W(r)\le D\sin(L-r)\quad(r\in J).
$$

The explicit parameter bounds collected below give

$$
\frac{\tan L-\tan x_1}{\omega^2}>29,
\qquad \frac1{\omega\cos L D}>\frac{29}{2}.
$$

Consequently,

$$
G(r,q)\ge29 W(r)W(q)\quad(r,q\in I),\tag{D3}
$$

$$
G(r,q)\ge\frac{29}{2}W(r)W(q)
\quad(r\in I,\ q\in J).\tag{D4}
$$

Indeed, the exact ratio on $I^2$ is

$$
\frac{G(r,q)}{W(r)W(q)}
=\frac{\tan L-\tan\max\{r,q\}}{\omega^2},
$$

while the cross ratio is at least $1/(\omega\cos L\,D)$.

Let

$$
P=\int_I W,\quad Q=\int_J W,\quad
X=\int_I Wv,\quad Y=\int_J Wv.
$$

Suppose first that $u=X+Y\le w/2$, where $w=P+Q$. Discarding the nonnegative integral over $J^2$ in (D1), and applying (D3)-(D4), gives

$$
\begin{aligned}
\langle v,G(1-v)\rangle
&\ge29X(P-X)+\frac{29}{2}\bigl[X(Q-Y)+Y(P-X)\bigr]\\
&=\frac{29}{2}Pu+\frac{29}{2}X(w-2u)\\
&\ge\frac{29}{2}Pu.
\end{aligned}
$$

Applying the same calculation to $1-v$ handles $u\ge w/2$. Therefore

$$
\boxed{|K|-A_7\ge203P\,y.}\tag{D5}
$$

This estimate is valid for every measurable $0\le v\le 1$; no reduction to bang-bang controls, finite partitions of $v$, or numerical optimization is used.

## 5. The sharp ratio

The constants satisfy

$$
P>\frac4{625},\qquad
A_7\left(\frac2H+\frac{w}{2H^2}\right)
<\frac{1856274}{1437601}
<\frac{812}{625}<203P.\tag{D6}
$$

Because $0\le y\le w/2$, (D6) implies

$$
A_7(H+y)^2\le H^2(A_7+203Py),
$$

with strict inequality whenever $y>0$. Combining (D1), (D2), and (D5),

$$
\frac{\min |T|}{|K|}
\le\frac{(H+y)^2}{\sin2\alpha(A_7+203Py)}
\le\frac{H^2}{A_7\sin2\alpha}=C_7.
$$

If equality holds, $y=0$. Since $W>0$ almost everywhere, either $v=0$ almost everywhere or $v=1$ almost everywhere. These are precisely the two heptagon orientations in the chosen coordinate normalization. The exact heptagon theorem shows that they attain $C_7$.

## 6. Elementary scalar certificates

The following loose bounds suffice:

$$
\begin{gathered}
0.0624<\omega<0.063,\qquad 1.09<D<1.1,\\
0.103<x_1<0.104,\qquad\cos L<0.98,\quad\tan L>0.228,\\
H>1.199,\qquad A_7<0.772,\qquad0<w<0.013.
\end{gathered}\tag{D7}
$$

They immediately give

$$
\frac1{\omega\cos LD}>
\frac1{(63/1000)(49/50)(11/10)}
=\frac{500000}{33957}>\frac{29}{2},
$$

$$
\frac{\tan L-\tan x_1}{\omega^2}
>\frac{0.228-0.105}{0.063^2}
=\frac{41000}{1323}>29.
$$

Here $\tan x_1<0.105$ follows from $x_1<0.104$ and $\tan x\le x/(1-x^2/2)$ in this range. Also

$$
P=\omega\sin x_1>0.0624\cdot0.1028
=\frac{10023}{1562500}>\frac4{625}.
$$

Finally,

$$
A_7\left(\frac2H+\frac{w}{2H^2}\right)
<\frac{193}{250}\left[\frac{2000}{1199}
+\frac{13/1000}{2(1199/1000)^2}\right]
=\frac{1856274}{1437601}<\frac{812}{625}.
$$

The next section supplies a rational endpoint certificate for these scalar bounds.

## 7. Rational endpoint certificate

Every terminating decimal in this section denotes an exact rational number. Start with $3.1415926<\pi<3.1415927$, obtainable from Machin's identity using seven and eight terms for $\arctan(1/5)$, and two and three for $\arctan(1/239)$. For $0\le x\le1$, define

$$
S_-(x)=\sum_{j=0}^{5}\frac{(-1)^j x^{2j+1}}{(2j+1)!},\quad
S_+(x)=S_-(x)+x^{13}/13!,
$$

$$
C_-(x)=\sum_{j=0}^{5}\frac{(-1)^j x^{2j}}{(2j)!},\quad
C_+(x)=C_-(x)+x^{12}/12!.
$$

Then $S_-\le\sin\le S_+$ and $C_-\le\cos\le C_+$. All arguments below are less than one. For the exact parameters $a=4\sin^2L$, $d=2\sin L\sin2p$, $e=2\sin L\cos2p$, substitution gives

$$
0.1980622<a<0.1980623,\quad0.3479477<d<0.3479478,
\quad0.2774790<e<0.2774791.\tag{D8}
$$

Recall the strictly increasing defining function

$$
F(z)=z+\frac{z^2-1}{\sqrt{1+z^2}}-\frac{z^2-a}{\sqrt{z^2-2dz+a}}.
$$

At $z=1.11839$, let $U=\sqrt{1+z^2}$, $V=\sqrt{z^2-2dz+a}$. Squaring rational endpoints and using (D8) gives

$$
1.500265<U<1.500266,\qquad0.818886<V<0.818888,
$$

and consequently

$$
F(1.11839)<1.11839+\frac{1.11839^2-1}{1.500265}
-\frac{1.11839^2-0.1980623}{0.818888}<-\frac1{200000}.
$$

At $z=1.11841$, the corresponding bounds are

$$
1.500280<U<1.500281,\qquad0.818905<V<0.818906,
$$

and hence

$$
F(1.11841)>1.11841+\frac{1.11841^2-1}{1.500281}
-\frac{1.11841^2-0.1980622}{0.818905}>\frac1{100000}.
$$

Thus $1.11839<z_7<1.11841$.

The identities $\alpha=\arctan z_7$, $t=\arctan(e/(z_7-d))$ and the same polynomial bounds give

$$
0.84122<\alpha<0.84124,\qquad0.34568<t<0.34570.
$$

The four endpoint checks are exactly

$$
\tan(0.84122)<1.11839,\qquad\tan(0.84124)>1.11841,
$$

$$
\tan(0.34568)<\frac{0.2774790}{1.11841-0.3479477},\qquad
\tan(0.34570)>\frac{0.2774791}{1.11839-0.3479478}.
$$

They follow from $S_-/C_+\le\tan\le S_+/C_-$. Consequently

$$
0.10309<x_1<0.10312,\quad0.12128<x_2<0.12131,
\quad0.15945<x_3<0.15950.
$$

Further substitutions yield the following rational outward bounds:

| Quantity | Lower bound | Upper bound |
|---|---:|---:|
| $c$ | 0.66653 | 0.66656 |
| $s$ | 0.74545 | 0.74548 |
| $\cos x_1$ | 0.99468 | 0.99470 |
| $\cos x_2$ | 0.99265 | 0.99266 |
| $\cos x_3$ | 0.98730 | 0.98732 |
| $\sin x_2$ | 0.12098 | 0.12102 |
| $\cos L$ | 0.97492 | 0.97494 |
| $\tan L$ | 0.22824 | 0.22825 |

Put $B=-c\cos x_1+s\cos x_2+\cos x_3$. Multiplication of these rational endpoints gives

$$
1.0642437105<B<1.0643441164.
$$

Orientation stationarity gives $\sin x_3=c\sin x_1+s\sin x_2$. Therefore

$$
\omega=\tan L\,B-2s\sin x_2,\qquad
D=B/\cos L,\qquad H=1+s-B/(2\cos L).
$$

Applying the table to these expressions gives

$$
0.06246700528452<\omega<0.06256746256830,\qquad
1.0915<D<1.0918,
$$

$$
H>1.1995877,\qquad
w=1+c+s-2H<0.0129.
$$

Finally,

$$
A_7<\frac{3.1415927-7(0.22824)}2=0.77195635.
$$

These establish every bound in (D7) by explicit polynomial and positive-radical comparisons. No assertion about the value of the root relies on an unchecked decimal approximation.

## Scope

This proves the exact universal constant over the entire infinite-dimensional $D_7$ symmetry class, and classifies every equality case. The unrestricted completion is proved in the later local-rigidity sections and global convexity exclusions. Neither Minkowski averaging nor ordinary symmetry averaging can simply be assumed to preserve the triangle-to-body area ratio.



---

# Sharp isosceles extremality in the full dihedral symmetry class

## The theorem

Among **all** planar constant-width bodies invariant under a rotation through
$2\pi/7$ and a reflection, the regular Reuleaux heptagon uniquely maximizes
the minimum isosceles-right enclosure area divided by the body's area, up to
similarity. After fixing the width to one, uniqueness is up to rigid motions.
The exact sharp ratio is

$$
C_{7,\mathrm{iso}}=1.8841974735258338\ldots,
$$

with the exact expression proved in the exact heptagon theorem above. Arbitrary
measurable curvature densities in $[0,1]$ are included. This theorem is not
restricted to polygons or to small perturbations.

## 1. The one-dimensional representation

Normalize the width to one. Put

$$
L=\pi/14,\qquad s=\sqrt2,\qquad b_0=(1+s)/2.
$$

After placing the symmetry center at the origin and choosing a reflection
axis, the centered support function $f=h-1/2$ satisfies

$$
f'(0)=0,\qquad f(L)=0.
$$

Let $v=\rho\in[0,1]$ on $[0,L]$. The symmetry and constant-width
conditions determine the curvature on the entire circle. Define the positive
Green kernel

$$
K(u,t)=\frac{\cos(\min(u,t))\sin(L-\max(u,t))}{\cos L}.
$$

Writing

$$
f_7(u)=\frac{\cos u}{2\cos L}-\frac12,
$$

the support equation $f''+f=v-1/2$ gives

$$
f=f_7-Kv,\qquad K1=2f_7.
$$

The area identity is exact:

$$
A(K_v)=A_7+14B(v),\qquad
B(v)=\int_0^L\int_0^L v(u)K(u,t)(1-v(t))\,dt\,du\ge0.
\tag{I1}
$$

Here $A_7=(\pi-7\tan L)/2$. Since the kernel is positive in the interior,
$B(v)=0$ holds only when $v=0$ almost everywhere or $v=1$ almost
everywhere. These are congruent regular Reuleaux heptagons.

## 2. Two explicit supporting triangles

Let $t\in(L/2,L)$ be the positive maximum location for the regular
heptagon's isosceles-leg variation:

$$
t=\arctan\frac{2\cos L\sin(L/2)}{s-2\sin L\sin(L/2)}.
$$

Put

$$
x_1=t-L/2,\qquad x_2=3L/2-t,
\qquad 0<x_1<t<x_2<L.
$$

For an even sevenfold support function, the active leg functional is

$$
\ell(f)=s f(t)-f(x_1)+f(x_2).
$$

Let $G_7=\ell(f_7)$, and put

$$
H_7=b_0-G_7/s,\qquad
W(u)=\frac{sK(t,u)-K(x_1,u)+K(x_2,u)}s,
\qquad w=\int_0^L W(u)\,du=\frac{2G_7}s>0.
$$

One supporting isosceles triangle has square root of area
$H_7+\int Wv$. The orientation shifted by $2L$, which exchanges
$v$ and $1-v$, has square root of area $H_7+\int W(1-v)$.
Consequently, defining

$$
y=\min\left\{\int Wv,\int W(1-v)\right\},
$$

we have

$$
\min_T\sqrt{A(T)}\le H_7+y,\qquad y\le w/2.
\tag{I2}
$$

If $y\le0$, equations (I1)--(I2) already give the claimed ratio. It remains
to consider $y>0$.

## 3. A positive weight that controls the signed triangle functional

The function $W$ is negative near zero and positive near $t$. Set

$$
Z=W_++\frac32W_-,\qquad z=\int_0^L Z,
$$

where $W_+=\max(W,0)$ and $W_-=\max(-W,0)$. We will prove

$$
\boxed{K(u,t)\ge18Z(u)Z(t),\qquad z-w/2>21/4000.}
\tag{I3}
$$

Here are the elementary estimates needed for (I3). Define

$$
A=\frac{(2\cos(L/2)-s)\sin(L-t)}{s\cos L}.
$$

Then $W(u)=-A\cos u$ on $[0,x_1]$, and on $[x_1,t]$,

$$
W(u)=-A\cos u+\frac1s\sin(u-x_1).
\tag{I4}
$$

On $[x_2,L]$,

$$
W(u)=(1+w)\sin(L-u).
\tag{I5}
$$

The explicit formulas give the following loose rational bounds:

$$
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
$$

These are direct inequalities in the displayed trigonometric formulas. For
example, they follow from $3.14159<\pi<3.14160$,
$1.41421<\sqrt2<1.41422$, and the alternating Taylor bounds for sine and
cosine through degrees seven and eight. One can bound the angle $t$ by
comparing its displayed tangent with the tangents of rational endpoints;
no numerical extremum computation enters (I6).

On each interval with endpoints $0,x_1,t,x_2,L$, the ratios
$W(u)/\cos u$ and $W(u)/\sin(L-u)$ are affine functions of, respectively,
$\tan u$ and $\cos u/\sin(L-u)$. Thus the maximum of the corresponding
weighted absolute value $Z$ is attained at an interval endpoint.

The estimates (I4)--(I6) imply

$$
\boxed{Z(u)\le\frac{27}{500}\cos u,\qquad
Z(u)\le\frac{101}{100}\sin(L-u).}
\tag{I7}
$$

For transparency, at $0,x_1$ the first ratio is $3A/2<.042$.
Equation (I4) gives $W(t)>0$: indeed its ratio to $\cos t$ is greater
than $-.028+.11/1.5>0$. At $t$, the first ratio therefore equals

$$
-A+\frac{\sin(L/2)}{s\cos t}
< -\frac{27}{1000}
+\frac{14/125}{(141/100)(617/625)}<\frac{27}{500}.
$$

At $x_2$, it is $(1+w)\sin x_1/\cos x_2<.049$, and at $L$ it
vanishes. For the second ratio, the endpoint bounds at $0,x_1,t$ are,
respectively, less than $.2,.25,6/7$; at $x_2,L$ it is exactly
$1+w<1.003$. This proves (I7). For $u\le t$, (I7) gives

$$
Z(u)Z(t)\le\frac{2727}{50000}\cos u\sin(L-t)
<\frac1{18}K(u,t),
$$

because $18\cdot2727<50000$ and $\cos L<1$. The first part of (I3)
follows by symmetry.

For the mass estimate, put $N=\int W_-$. Since
$z-w/2=w/2+(5/2)N$, it suffices to prove $N>17/10000$.
On $[0,x_1]$, (I6) and $\sin x_1>91/2000$ give a contribution exceeding
$(27/1000)(91/2000)$. On $[x_1,x_1+3/100]$, which lies inside
$[x_1,t]$, equation (I4) gives

$$
W(u)\le-\frac{27}{1000}\frac{623}{625}
+\frac57(u-x_1)<0.
$$

Consequently,

$$
\begin{aligned}
N&>\frac{27}{1000}\frac{91}{2000}
+\frac{27}{1000}\frac{623}{625}\frac3{100}
-\frac5{14}\left(\frac3{100}\right)^2\\
&=\frac{3000339}{1750000000}>\frac{17}{10000}.
\end{aligned}
$$

Because $w/2>1/1000$, this proves
$z-w/2>1/1000+(5/2)(17/10000)=21/4000$, completing (I3).

## 4. A weighted cut inequality

Set $q=\int Zv$. Since $Z\ge W$,

$$
0<y\le\min(q,z-q,w/2).
$$

The kernel inequality gives $B\ge18q(z-q)$. If
$m=\min(q,z-q)$, then $q(z-q)=m(z-m)$. Splitting at $m=w/2$,
using the monotonicity of $m(z-m)$ on $[0,z/2]$, yields

$$
B\ge18(z-w/2)y>\frac{189}{2000}y.
\tag{I8}
$$

Thus $14B>(1323/1000)y$.

Finally, $\tan L>L+L^3/3$ implies
$A_7<\pi/4-\pi^3/2352<11/14-27/2352<39/50$.
Also $H_7=b_0-w/2>241/200-3/2000>6/5$, using
$\sqrt2>141/100$. These bounds and $w<3/1000$ give

$$
\begin{aligned}
A_7\left(\frac{2y}{H_7}+\frac{y^2}{H_7^2}\right)
&\le A_7\left(\frac2{H_7}+\frac{w}{2H_7^2}\right)y\\
&<\frac{39}{50}\left(\frac53+\frac1{960}\right)y
=\frac{20813}{16000}y
<\frac{1323}{1000}y.
\end{aligned}
$$

Together with (I1), (I2), and (I8), this proves

$$
\frac{\min_T A(T)}{A(K_v)}
\le\frac{(H_7+y)^2}{A_7+14B}
\le\frac{H_7^2}{A_7}=C_{7,\mathrm{iso}}.
$$

The inequality is strict when $y>0$. If $y\le0$, equality requires
$B=0$, hence $v=0$ or $v=1$ almost everywhere. Those bodies are
congruent regular Reuleaux heptagons. This proves both sharpness and uniqueness
throughout the full dihedrally sevenfold symmetric constant-width class.



---

# An unconditional spectral proximity theorem for isosceles-right enclosures

## Statement and scope

For a planar body of constant width one, let $R_{\mathrm{iso}}(K)$ be the minimum
area of a containing isosceles right triangle divided by $A(K)$. Write
$r=h+h''-1/2$, and normalize its complex Fourier coefficients by

$$
r_n=\frac1\pi\int_0^{2\pi}r(\theta)e^{-in\theta}\,d\theta.
$$

Thus $|r|\le1/2$, $r_1=0$, only odd harmonics occur, and a cosine of
amplitude $a$ has coefficient $a$. Let

$$
M=\frac2\pi,\qquad \varepsilon=M-|r_7|.
$$

**Theorem.** If

$$
R_{\mathrm{iso}}(K)\ge C_{7,\mathrm{iso}}
=1.8841974735258338\ldots,
$$

the exact isosceles enclosure ratio of the regular Reuleaux heptagon, then

$$
\boxed{G<\frac1{500},\qquad
0\le\varepsilon<\frac1{500}.}
\tag{P1}
$$

Here $G$ is the oscillation norm defined below. No symmetry, finite-arc,
or finite-contact assumption is imposed on $K$. The conclusion is a
proximity statement about the seventh curvature coefficient; it does not by
itself assert local or global optimality of the heptagon.

The proof uses the octagonal coefficient inequalities and the joint seventh-
and ninth-harmonic inequality already proved in
the preceding sections, and the explicit heptagon kernel
in the dihedral isosceles section above. All additional analytic steps are proved
below. Appendix A supplies explicit rational recurrences and outward intervals
for every scalar comparison; no separate arithmetic program is a premise.

## 1. Normalization and exact heptagon constants

Put

$$
s=\sqrt2,\qquad \beta=1+1/s,\qquad L=\pi/14.
$$

The leg length of the supporting isosceles right triangle at orientation
$t$ is

$$
F(t)=s h(t+\pi/4)+h(t+\pi)+h(t+3\pi/2)=\beta+g(t).
$$

Since $g(t+\pi)=-g(t)$, setting $G=\|g\|_\infty$ gives

$$
R_{\mathrm{iso}}(K)=\frac{(\beta-G)^2}{2A(K)}.
\tag{P2}
$$

Set $\delta=\pi/4-A(K)$. The exact Fourier area formula is

$$
\delta=\frac\pi2\sum_{n\ge3,\ n\ \mathrm{odd}}
\frac{|r_n|^2}{n^2-1},\qquad
\sum_{n\ge3,\ n\ \mathrm{odd}}|r_n|^2\le\frac12.
\tag{P3}
$$

The heptagon constants needed here are

$$
\begin{aligned}
A_7&=\frac{\pi-7\tan L}{2},\\
G_7&=\frac{\sqrt{2+4\sin^2(L/2)-4s\sin L\sin(L/2)}}{2\cos L}
-\frac1s,\\
C_{7,\mathrm{iso}}&=\frac{(\beta-G_7)^2}{2A_7}.
\end{aligned}
\tag{P4}
$$

In particular $G_7=0.001530486739870787\ldots$, and the exact certificate
below verifies $C_{7,\mathrm{iso}}>1.884197$.

## 2. Preliminary localization

Define

$$
\begin{gathered}
E_*=(2+s)/8,\quad
B=\left(\frac{4552417071303563}{7083376759800000}\right)^2,\\
a=\frac{\pi E_*}{448}+\frac{9\pi B}{2240},\quad
\xi=\pi/240,\quad \eta=\pi(s-1)/8,\quad D_0=\pi/4-a,\\
G_c=\frac1{112s}.
\end{gathered}
$$

The established projected-energy and joint-harmonic inequalities give

$$
A(K)\ge D_0-\xi x^2-\eta G,
\qquad x=|r_7|,\quad 0\le G\le G_c.
\tag{P5}
$$

For completeness, the established large-$G$ estimate is

$$
\delta\le\frac\pi{192}+\frac{3\pi}{2}G^2,
\qquad \delta\le\frac\pi{32}.
$$

On $[G_c,\sqrt{5/288}]$, the ratio obtained from the first inequality has
at most one stationary point, a minimum. Its endpoint values are less than
$1.882$. Beyond $\sqrt{5/288}$, the second bound gives a decreasing
ratio. Thus a competitor with ratio at least $C_{7,\mathrm{iso}}$ has $G<G_c$.

The rational function

$$
R_{\mathrm{old}}(x,G)=\frac{(\beta-G)^2}
{2(D_0-\xi x^2-\eta G)}
$$

increases with $x\in[0,M]$ and decreases with $G\in[0,G_c]$. For the
second assertion, the sign condition is

$$
2(D_0-\xi x^2)-\eta\beta-\eta G>0;
$$

its value is greater than one even at $(x,G)=(M,G_c)$. Exact comparisons
give

$$
\begin{aligned}
R_{\mathrm{old}}(M,0.002)&<1.884095<C_{7,\mathrm{iso}},\\
R_{\mathrm{old}}(M-0.1,0)&<1.883974<C_{7,\mathrm{iso}}.
\end{aligned}
$$

Consequently every possible competitor satisfies

$$
G<0.002,\qquad \varepsilon<0.1.
\tag{P6}
$$

## 3. Aliasing around the reference heptagon

Rotate $K$ so that $r_7=-x$ is real. Let

$$
r^{(7)}(\theta)=-\tfrac12\operatorname{sign}\cos7\theta,
\qquad d=r-r^{(7)}.
$$

The box constraint $|r|\le1/2$ implies

$$
d(\theta)=\operatorname{sign}(\cos7\theta)v(\theta),
\quad 0\le v\le1,\quad
\frac1\pi\int_0^{2\pi}v|\cos7\theta|\,d\theta=\varepsilon.
\tag{P7}
$$

In particular $d_7=\varepsilon$. For every integer $n$,

$$
d_{n+14}+d_n
=\frac2\pi\int_0^{2\pi}
d(\theta)\cos7\theta\,e^{-i(n+7)\theta}\,d\theta,
\qquad |d_{n+14}+d_n|\le2\varepsilon.
\tag{P8}
$$

The reference coefficients vanish away from odd multiples of seven.
Taking $n=-5,1,3$, and using $r_1=0$, yields

$$
|r_9+\overline{r_5}|\le2\varepsilon,\qquad
|r_{15}|\le2\varepsilon,\qquad
|r_{17}+r_3|\le2\varepsilon.
\tag{P9}
$$

The visible support-function coefficients are at most $kG$, where the
octagonal coefficient lemma gives

$$
k=\frac{4(s-1)}{\pi s}.
$$

Consequently

$$
|r_3|\le8kG,\quad |r_5|\le24kG,
\quad |r_9|\le24kG+2\varepsilon,
\quad |r_{17}|\le8kG+2\varepsilon.
\tag{P10}
$$

## 4. A lower bound on the enclosure oscillation

Average $K$ over the dihedral group generated by rotation through
$2\pi/7$ and reflection about the chosen seventh-harmonic axis. This is
a Minkowski average; call it $\overline K$. The norm $G$ is convex and
invariant under those isometries, so $G(K)\ge G(\overline K)$.
The reference $r^{(7)}$ is invariant under this group. The averaged
version $\overline v$ of $v$ satisfies

$$
\varepsilon=\frac{28}{\pi}\int_0^L
\overline v(u)\cos7u\,du.
\tag{P11}
$$

Let

$$
\begin{aligned}
K_0(u,t)&=\frac{\cos(\min(u,t))\sin(L-\max(u,t))}{\cos L},\\
t&=\arctan\frac{2\cos L\sin(L/2)}{s-2\sin L\sin(L/2)},\\
x_1&=t-L/2,\qquad x_2=3L/2-t,\\
W(u)&=\frac{sK_0(t,u)-K_0(x_1,u)+K_0(x_2,u)}s.
\end{aligned}
$$

Evaluation at the heptagon's active triangle gives the lower bound

$$
G\ge G_7-s\int_0^L W(u)\overline v(u)\,du.
\tag{P12}
$$

We claim

$$
W(u)\le\frac3{20}\cos7u\quad(0\le u\le L).
\tag{P13}
$$

Here is a short analytic certificate. On each interval cut out by
$0,x_1,t,x_2,L$, $W''+W=0$. Therefore
$U=W/\cos7u$ has $U''=48U>0$ at every positive interior stationary
point. Its positive maximum must occur at an interval endpoint or in the
limit at $L$. The values at $0,x_1$ are negative. The heptagon kernel
estimates already proved in the dihedral isosceles section above give

$$
t<0.160,\quad x_1<0.047,\quad
W(t)\le(27/500)\cos t,\quad
W(u)=(1+w)\sin(L-u)\ (u\ge x_2),\quad w<0.003.
$$

Thus

$$
\begin{aligned}
\frac{W(t)}{\cos7t}
&<\frac{27/500}{1-1.12^2/2}<\frac3{20},\\
\frac{W(x_2)}{\cos7x_2}
&=\frac{(1+w)\sin x_1}{\sin7x_1}
<\frac{1.003}{7-(343/6)(.047)^2}<\frac3{20},\\
\lim_{u\uparrow L}\frac{W(u)}{\cos7u}
&=\frac{1+w}{7}<\frac{1.003}{7}<\frac3{20}.
\end{aligned}
$$

This proves (P13). Combining (P11)--(P13) yields

$$
\boxed{G\ge\max(0,G_7-\kappa\varepsilon),
\qquad \kappa=\frac{3\pi s}{560}.}
\tag{P14}
$$

Only evaluation at one triangle of the averaged body was used; the argument
does not assume that averaging improves the enclosure-to-area ratio.

## 5. First proximity stage: $\varepsilon<0.007$

The invisible frequencies are $7,9,15,17,23,\ldots$; their total curvature
energy $E$ is at most $E_*$. After retaining the first four, use
$23^2-1=528$ for the tail. The visible energy contribution is at most

$$
\frac{\pi G}{4}\sqrt{(2-s)(1/2-E)}.
$$

The sum of this term and $\pi E/(2\cdot528)$ increases on
$[0,E_*]$ whenever $G\le s/528$, a condition guaranteed by (P6).
Putting $E=E_*$, using (P9)--(P10), and writing

$$
c_j=\frac1{j^2-1}-\frac1{528}
\quad(j=7,9,15,17),
$$

gives

$$
\begin{aligned}
\delta\le D(\varepsilon,G):=\frac\pi2\big[&E_*/528
+c_7(M-\varepsilon)^2
+c_9(24kG+2\varepsilon)^2\\
&+4c_{15}\varepsilon^2
+c_{17}(8kG+2\varepsilon)^2\big]+\eta G.
\end{aligned}
\tag{P15}
$$

Let

$$
\mathcal R(\varepsilon,G)=
\frac{(\beta-G)^2}{2(\pi/4-D(\varepsilon,G))}.
$$

This function decreases strictly with $G$ on
$[0,.1]\times[0,.002]$. Indeed the exact certificate establishes
$D<.02$ and $D_G<1/4$ there. The first follows by convexity from the
four vertices of the rectangle; the second follows by monotonicity from
$(.1,.002)$. Since $\beta<12/7$ and $\pi>3$,

$$
D_G(\beta-G)-2(\pi/4-D)<3/7-1.46<0,
$$

which is the required derivative sign.

Substitute the lower bound
$g_*(\varepsilon)=\max(0,G_7-\kappa\varepsilon)$. On each of the two
affine branches, the numerator is one half the square of an affine function
$n$, and the denominator before that factor is a positive concave
quadratic $d$. The identity

$$
\left(\frac{n^2}{2d}\right)''
=\frac{(n'd-nd')^2}{d^3}-\frac{n^2d''}{2d^2}\ge0
\tag{P16}
$$

proves convexity. The breakpoint lies at
$e_*=G_7/\kappa\in(.064,.065)$. Therefore the maximum on
$[.007,.1]$ occurs at one of three endpoints. Their exact rational upper
bounds are

| $\varepsilon$ | $G$ used | Upper bound for $\mathcal R$ |
|---|---:|---:|
| $.007$ | $G_7-.007\kappa$ | $1.884186$ |
| $e_*$ | $0$ | $1.882566$ |
| $.1$ | $0$ | $1.881025$ |

All are smaller than $C_{7,\mathrm{iso}}>1.884197$. Hence every competitor
satisfies $\varepsilon<.007$.

## 6. Second proximity stage: $\varepsilon<0.002$

Repeated use of the same alias identity supplies sharper simultaneous
amplitude bounds without any numerical optimization. Set
$N=71^2-1=5040$. For each odd $3\le n\le69$, define
$b_n=b_n(\varepsilon,G)$ as follows:

$$
\begin{array}{ll}
b_7=M-\varepsilon, & n=7,\$2pt]
b_n=M/j+(j-2)\varepsilon, & n=7j,\quad j\ge3\text{ odd},\$2pt]
b_n=c_{|m|}G+2j\varepsilon,
& n=m+14j,\quad m\in\{-5,-3,-1,1,3,5\},
\end{array}
\tag{P17}
$$

where in the last line the representation is unique and
$c_1=0,c_3=8k,c_5=24k$. This use of $c_m$ is local to (P17) and is
independent of the four tail weights in (P15).

For the last line, all reference coefficients vanish, so repeated (P8)
immediately gives $|r_n|\le b_n$. For a multiple $n=7j$, put
$q=(j-1)/2$. The reference coefficient is
$r^{(7)}_{7j}=(-1)^{q+1}M/j$, and repeated (P8), starting from
$d_7=\varepsilon$, gives

$$
|d_{7j}-(-1)^q\varepsilon|\le(j-1)\varepsilon.
$$

Because $\varepsilon<.007<2/(11\pi)\le M/j$ for all the multiples
retained here, this implies

$$
|r_{7j}|\le M/j-\varepsilon+(j-1)\varepsilon=b_{7j}.
$$

Parseval (P3), now applied to all frequencies rather than to a projection,
yields

$$
\boxed{\delta\le D_{69}(\varepsilon,G):=
\frac\pi2\left[\frac1{2N}
+\sum_{\substack{3\le n\le69\\n\ \mathrm{odd}}}
b_n(\varepsilon,G)^2
\left(\frac1{n^2-1}-\frac1N\right)\right].}
\tag{P18}
$$

The exact certificate gives $D_{69}<.02$ and
$(D_{69})_G<1/4$ on $[0,.007]\times[0,.002]$; as before these follow
from corner evaluations and the affine derivative. Thus the corresponding
ratio decreases with $G$. On $[.002,.007]$, the lower bound (P14) is
the positive affine function $G_7-\kappa\varepsilon$. Substitution
leaves a convex ratio by (P16), since (P18) is a positive weighted sum of
squares of affine functions. It suffices to check two endpoints:

$$
\begin{aligned}
\frac{(\beta-G_7+.002\kappa)^2}
{2(\pi/4-D_{69}(.002,G_7-.002\kappa))}
&<1.884195,\\
\frac{(\beta-G_7+.007\kappa)^2}
{2(\pi/4-D_{69}(.007,G_7-.007\kappa))}
&<1.884077.
\end{aligned}
$$

Both are strictly below $C_{7,\mathrm{iso}}>1.884197$. This excludes the
remaining interval $[.002,.007]$ and proves (P1).

## 7. Explicit arithmetic justification

Appendix A prints the rational sine, cosine, square-root and interval recipes
and all endpoint enclosures. The final two ratios lie in
$[1.884193218393,1.884193218394]$ and $[1.884076174747,1.884076174748]$.
The comparisons are strict, and the entire Parseval tail remains controlled.



---

# Full-body quantitative rigidity near the regular Reuleaux heptagon

## Statement

Let $K$ have constant width one, let $x$ be the amplitude of its seventh
curvature harmonic, and let $G$ be the supremum norm of its centered
isosceles-leg function. Put $\varepsilon=2/\pi-x$. If

$$
0\le\varepsilon<1/500,\qquad G<1/500,
\tag{Q1}
$$

then its minimum isosceles-right enclosure ratio is at most that of the
regular Reuleaux heptagon. Equality holds only for a congruent regular
Reuleaux heptagon. The theorem covers arbitrary measurable curvature
densities, without a finite-arc or symmetry hypothesis.

Combined with the independent global proximity theorem, which places every
potential competitor in (Q1), this proves the unrestricted sharp isosceles
theorem. This note keeps that global proximity input separate.

## 1. Reference body, distance moment, and energy

Write $p=\pi/7$, $L=p/2$, and rotate coordinates so that the seventh
coefficient of the centered curvature $r=\rho-1/2$ is $-x\cos7\theta$,
with zero sine coefficient. The reference regular heptagon has

$$
r_7(\theta)=-\tfrac12\operatorname{sign}(\cos7\theta).
$$

Thus

$$
w=r-r_7=\sigma v,\qquad
\sigma=\operatorname{sign}(\cos7\theta),\quad 0\le v\le1.
$$

Both $w$ and $r_7$ are antipodal, while $v$ has period $\pi$.
Let $d(\theta)$ be the distance to the nearest curvature switch of the
reference heptagon, and define

$$
T=\int_0^{2\pi}d(\theta)v(\theta)\,d\theta.
$$

Phase alignment gives

$$
\pi\varepsilon=\int v|\cos7\theta|.
$$

Since $|\cos7\theta|=\sin(7d(\theta))\ge14d(\theta)/\pi$,

$$
T\le\frac{\pi^2}{14}\varepsilon<\frac1{700}.
\tag{Q2}
$$

Let $\mathcal K=-(D^2+1)^{-1}$ on the odd Fourier subspace with the first
harmonic removed. Define

$$
E=\frac12\int w\mathcal K w\ge0.
$$

With $f_7=h_7-1/2$, the exact area expansion is

$$
A(K)=A_7+\int |f_7|v-E.
\tag{Q3}
$$

The translation moments of $w$ vanish, and phase alignment also gives
$\int w\sin7\theta=0$.

## 2. The active-triangle calibration

Let $t\in(L/2,L)$ be the positive maximum location of the regular
heptagon's leg variation, and use its fourteen active positive maxima

$$
\phi_j^{\pm}=\pm t+2jp,\qquad j=0,\ldots,6.
$$

The shifted leg function is

$$
g(\phi)=\sqrt2 f(\phi)-f(\phi-\pi/4)-f(\phi+\pi/4).
$$

Let $\bar g$ be the average of its values at these fourteen fixed angles,
and put

$$
\gamma=G-\bar g\ge0.
\tag{Q4}
$$

Let $G_7$ be the reference leg oscillation,
$S=\beta-G_7$, $H_7=S/\sqrt2$, and
$\kappa=2A_7/S$. The D7 Green kernel and signed triangle weight are

$$
K_D(u,z)=\frac{\cos(\min(u,z))\sin(L-\max(u,z))}{\cos L},
$$

$$
x_1=t-L/2,\quad x_2=3L/2-t,\qquad
W(u)=\frac{\sqrt2K_D(t,u)-K_D(x_1,u)+K_D(x_2,u)}{\sqrt2}.
$$

Let $\bar v$ be the D7 average of $v$, restricted to $[0,L]$.
Linearity of the fourteen-point average gives

$$
\bar g-G_7=-\sqrt2\int_0^L W\bar v.
$$

Consequently

$$
\int|f_7|v+\kappa(G-G_7)
=28\int_0^L q(u)\bar v(u)\,du+\kappa\gamma,
\tag{Q5}
$$

where

$$
q(u)=f_7(u)-\frac{A_7}{14H_7}W(u).
$$

The scalar bounds from the D7 isosceles proof imply

$$
\boxed{q(u)\ge\frac1{20}(L-u),\qquad 0\le u\le L.}
\tag{Q6}
$$

Here is an independent endpoint verification. Put $c=A_7/(14H_7)<13/280$.
On each interval with endpoints $0,x_1,t,x_2,L$,
$q''=-q-1/2<0$, because $f_7\ge0$, $W\le.054$, and $c<.047$.
Thus $q-(L-u)/20$ is concave on each interval, and only its endpoints
need checking. At $0,x_1$, $W<0$ and
$f_7(u)/(L-u)>.055$. At $t$,
$f_7(t)/(L-t)>.095$ and $W(t)/(L-t)<27/32$, whence
$.095-(13/280)(27/32)>.05$. At $x_2$, write $d=x_1<.047$ and use

$$
\frac{q(x_2)}d=
\frac{\sin d}d\left[\frac{\tan L-\tan(d/2)}2-c(1+w_D)\right],
\quad w_D=2G_7/\sqrt2<.003.
$$

The bounds $\tan L>.227$, $\tan(d/2)<.024$, and
$\sin d/d>.99$ make this greater than $.05$. The final endpoint is
zero. All scalar bounds used here follow from the rational intervals already
proved in the D7 isosceles note. For example,
$f_7(u)=\tfrac12\sin d[\tan L-\tan(d/2)]$, with $d=L-u$, verifies
the stated estimates directly.

The same D7 envelope gives $|W(u)|\le1.01(L-u)$. Hence

$$
|\bar g-G_7|\le\frac{\sqrt2\,1.01}{28}T<.055T.
$$

Since $G_7>.0015$, equations (Q1)--(Q2) give

$$
0\le\gamma<.002-.0015+.055/700<3/5000.
\tag{Q7}
$$

## 3. A ratio-expansion simplification

The visible frequencies $n\equiv3,5\pmod8$ satisfy the exact identity

$$
\sum_{n\ge3,\ n\equiv3,5\ (8)}\frac1{n^2-1}=\frac\pi{16}.
$$

Fourier Cauchy--Schwarz therefore gives

$$
\|g-g_7\|_\infty^2\le E,
\qquad |G-G_7|^2\le E.
\tag{Q8}
$$

Let $C_7=S^2/(2A_7)$ be the exact reference ratio. By (Q3), proving
$\mathcal R(K)\le C_7$ is equivalent to

$$
\int|f_7|v+\kappa(G-G_7)
\ge E+\frac{(G-G_7)^2}{2C_7}.
$$

Equations (Q5)--(Q8) reduce the problem to

$$
\left(1+\frac1{2C_7}\right)E
\le\frac T{20}+\kappa\gamma.
\tag{Q9}
$$

We use the safe rational bounds
$1+1/(2C_7)<633/500$ and $\kappa>9/10$.
They follow from the exact heptagon formulas and the loose evaluations
$C_7>1.884$, $A_7>.7719$, and $\beta<1.708$; for the second bound,
use $\kappa=2A_7/(\beta-G_7)>2A_7/\beta$. These evaluations, as well as
$G_7>.0015$ used above, are covered by the same rational sine, cosine,
and square-root bounds used in the exact heptagon and proximity proofs.

## 4. Switch masses and localized primitives

Partition the circle into fourteen switch-centered cells

$$
C_j=[jp,(j+1)p],\qquad \tau_j=(j+1/2)p.
$$

Let $m_j=\int_{C_j}w$; antipodality gives $m_{j+7}=-m_j$. Put

$$
\mu=\sum_{j=0}^6m_j(\delta_{\tau_j}-\delta_{\tau_j+\pi}),
\qquad \eta=w-\mu.
$$

The signed measure $\eta$ has zero mass in every cell. Its antipodal
primitive $P$, chosen to vanish at all cell endpoints, is localized to
those cells. In each cell it has one sign: the two halves are one-sign
primitive tents, possibly with a jump at the central switch. Direct
integration gives

$$
\int|P|=T.
$$

If the left and right curvature masses in a cell are $a_j,b_j\ge0$, then
$m_j=\pm(a_j-b_j)$, while its distance moment obeys
$T_j\ge(a_j^2+b_j^2)/2$, because $v\le1$. Thus

$$
\|P\|_{\infty,C_j}\le\max(a_j,b_j)
\le\sqrt{T_j}+|m_j|/2.
$$

Writing $m_{\max}=\max|m_j|$, we obtain the crucial unbalanced-tent bound

$$
\int P^2\le T^{3/2}+\frac{m_{\max}}2T.
$$

Fourier comparison $(n^2-1)^{-1}\le(9/8)n^{-2}$, for odd $n\ge3$,
then gives

$$
E_\eta:=\tfrac12\langle\eta,\mathcal K\eta\rangle
\le\frac9{16}T^{3/2}+\frac9{32}m_{\max}T.
\tag{Q10}
$$

This step includes the mass-dependent term; it does not assume balanced
left and right curvature masses.

## 5. Recovering the four point-mass amplitudes

For an antipodal measure $\nu$, use the complex coefficient
$z_n(\nu)=\pi^{-1}\int e^{-in\theta}\,d\nu$. For $\mu$,

$$
z_n(\mu)=\frac2\pi\sum_{j=0}^6m_j e^{-in\tau_j},
\qquad z_{n+14}(\mu)=-z_n(\mu).
$$

Let $c_n=|z_n(\mu)|$, $n=1,3,5,7$. The seventh coefficient is purely
imaginary. Closure and phase alignment, followed by integration by parts
against $\eta=P'$, give

$$
c_1\le T/\pi<T/3,\qquad c_7\le7T/\pi<7T/3.
\tag{Q11}
$$

For the other two amplitudes, use the seven active angles $t+2jp$.
Their mean need not equal the fourteen-point mean, but its gap below $G$
is at most $2\gamma$. A zero-mean seven-vector whose entries are at most
$2\gamma$ has every normalized real Fourier coefficient amplitude at
most $4\gamma$: subtract $2\gamma$ from all entries and use their
zero sum.

The curvature-to-leg convolution kernel is even and antipodal, and on
$[0,\pi/2]$ is

$$
k(u)=
\begin{cases}
(\sin u-\tfrac12\cos u)/(2\sqrt2),&0\le u\le\pi/4,\\
\cos u/(4\sqrt2),&\pi/4\le u\le\pi/2.
\end{cases}
$$

It has Lipschitz constant $\sqrt{5/32}<2/5$. The leg function produced
by $\eta=P'$ therefore has norm at most $(2/5)T$, and each of its
seven-point Fourier amplitudes is at most $(4/5)T$.

The point-mass response multipliers for the two nonrigid alias classes are

$$
\mathcal A_n=-2\sqrt2
\sum_{\substack{k\in\mathbb Z\\n+14k\equiv3,5\ (8)}}
\frac{(-1)^k e^{i(n+14k)t}}{(n+14k)^2-1},\qquad n=3,5.
$$

The elementary scalar certificate in the appendix below proves

$$
|\mathcal A_3|>1/3,\qquad |\mathcal A_5|>1/9.
\tag{Q12}
$$

Only the corresponding alias class contributes to each sampled Fourier
coefficient. Consequently,

$$
\boxed{c_3\le\frac{12}{5}T+12\gamma,\qquad
c_5\le\frac{36}{5}T+36\gamma.}
\tag{Q13}
$$

Discrete Fourier inversion on the seven switches also gives

$$
m_{\max}\le\frac\pi7(c_1+c_3+c_5+c_7/2)
\le\frac{1221}{245}T+\frac{1056}{49}\gamma.
\tag{Q14}
$$

## 6. Point-mass energy and cross term

The four alias classes are orthogonal for the energy. Their exact denominator
sums are

$$
\begin{aligned}
S_1&=(1-p\cot p)/4,\\
S_3&=p(\cot p-\cot2p)/4,\\
S_5&=p(\cot2p-\cot3p)/4,\\
S_7&=p\cot3p/4.
\end{aligned}
$$

The first sum omits the deleted first harmonic; the seventh sum counts each
positive frequency once. The scalar certificate in the appendix gives

$$
\boxed{E_\mu\le .027c_1^2+.226c_3^2+.101c_5^2+.041c_7^2.}
\tag{Q15}
$$

Here and below terminating decimals denote exact rationals.

The full-circle energy kernel is, for $0\le u\le\pi$,

$$
\mathcal K(u)=\frac{\cos u+(2u-\pi)\sin u}{4\pi},
$$

extended evenly and antipodally. Its derivative has absolute value at most
$1/4$. For the first alias class this gives the potential derivative bound
$(\pi/2)c_1$. For classes three and five, solving between adjacent switch
atoms gives the complex derivative

$$
-A_n\sin u+B_n\cos u,\quad
A_n=\frac{p\sin p}{2(\cos p-\cos np)},\quad
B_n=-\frac p2+i\frac{p\sin np}{2(\cos p-\cos np)}.
$$

Thus its norm is at most $\sqrt{A_n^2+|B_n|^2}$, which is less than
$.42$ for $n=3$ and $.27$ for $n=5$. The seventh class has half
the source amplitude and derivative norm at most
$p/(4\cos(p/2))<.12$. Therefore

$$
\| (\mathcal K\mu)'\|_\infty
\le\frac\pi2c_1+.42c_3+.27c_5+.12c_7.
$$

Integration by parts against $\eta=P'$ yields

$$
|\langle\mu,\mathcal K\eta\rangle|
\le T\left(\frac\pi2c_1+.42c_3+.27c_5+.12c_7\right).
\tag{Q16}
$$

This is the single cross term in
$E=E_\mu+E_\eta+\langle\mu,\mathcal K\eta\rangle$.

Substitution of (Q11), (Q13), and (Q14) into (Q10), (Q15), and (Q16) gives

$$
\begin{aligned}
E\le\frac9{16}T^{3/2}
&+\frac{105145777}{8820000}T^2
+\frac{527958}{6125}\gamma T
+\frac{4086}{25}\gamma^2\\
&\le\boxed{\frac9{16}T^{3/2}+12T^2+100\gamma T+200\gamma^2.}
\end{aligned}
\tag{Q17}
$$

For auditing the critical coefficient, its three parts are
$76093/11250$ from point-mass energy,
$10989/7840$ from the unbalanced-tent correction, and
$9859/2625$ from the smooth cross term. Their sum is the displayed
$105145777/8820000<12$.

## 7. Final absorption and equality

The case $T=0$ is the reference body, as explained below. Assume $T>0$.
Since $T<1/700$, we have $\sqrt T<1/26$. Together with
$\gamma<3/5000$, equation (Q17) gives

$$
\begin{aligned}
\frac{633}{500}E
&\le \frac{633}{500}\left(\frac9{16\cdot26}+\frac{12}{700}\right)T
+\frac{633}{500}\left(\frac{100}{700}+\frac{600}{5000}\right)\gamma\\
&=\frac{1786959}{36400000}T+\frac{29118}{87500}\gamma\\
&<\frac T{20}+\frac9{10}\gamma.
\end{aligned}
$$

This proves (Q9). If the curvature differs from the reference on a set of
positive measure, then $T>0$, and the final inequality is strict. If
$T=0$, then $v=0$ almost everywhere, so the body is the reference
heptagon up to translation and the initial phase rotation. This proves the
quantitative full-body rigidity theorem, including its equality statement.

All arguments apply to measurable curvature densities. Point-mass and
primitive calculations may be read directly in the sense of distributions;
the energy sums converge, the Green potentials are Lipschitz, and the
primitive integration-by-parts identities are valid for bounded-variation
functions.


---



---

# Analytic scalar certificates for the local theorem

## Analytic certificates for switch-mass recovery near the regular Reuleaux heptagon

This note supplies the exact multiplier, alias-energy, and potential-derivative bounds used in the full-body local argument. No numerical matrix inversion is used.

Put $p=\pi/7$, $L=p/2$, and let $b\in(0.158,0.160)$ be the heptagon's positive isosceles active phase. Let

$$
\tau_j=(j+1/2)p,\quad
\mu=\sum_{j=0}^6 m_j(\delta_{\tau_j}-\delta_{\tau_j+\pi}).
$$

For odd $n$, use the complex real-harmonic amplitude

$$
c_n=\frac2\pi\sum_{j=0}^6 m_j e^{-in\tau_j}.
$$

Thus $c_{m+14k}=(-1)^k c_m$, $c_{-m}=\overline{c_m}$, and $c_7$ is purely imaginary.

### A1. Active seven-point multipliers

For centered support variation $f=-K*\mu$, put

$$
g(\phi)=\sqrt2 f(\phi)-f(\phi-\pi/4)-f(\phi+\pi/4).
$$

For $m=3,5$, the discrete Fourier coefficient

$$
d_m=\frac27\sum_{j=0}^6g(b+2jp)e^{-2\pi imj/7}
$$

satisfies $d_m=\mathcal A_m c_m$, where

$$
\mathcal A_m=2\mathcal B_m,
\qquad
\mathcal B_m=-\sqrt2\sum_{\substack{k\in\mathbb Z\\m+14k\equiv3,5\ (\mathrm{mod}\ 8)}}
\frac{(-1)^k e^{i(m+14k)b}}{(m+14k)^2-1}.
\tag{A1}
$$

The factor follows directly from the support multiplier: it is $2\sqrt2$ on odd degrees congruent to $3,5\pmod8$, and zero on the other odd degrees.

#### The third mode

Retain the two terms $n=3,-11$. Their combined magnitude is

$$
\sqrt2\left|\frac{e^{3ib}}8-\frac{e^{-11ib}}{120}\right|.
$$

Since $\pi/2<14b<\pi$, its square exceeds $1/32$, so its magnitude exceeds $7/40$.

Every other visible absolute degree belongs to one of the four progressions

$$
45+56j,\quad53+56j,\quad59+56j,\quad67+56j,\qquad j\ge0.
$$

For $a>1$, monotonicity and integration give

$$
\sum_{j\ge0}\frac1{(a+56j)^2-1}
\le\frac1{a^2-1}+\frac1{56(a-1)}.
$$

The sum of these four bounds is exactly

$$
\frac{1136251}{422702280}<\frac1{300}.
$$

Using $\sqrt2<3/2$, the discarded tail has magnitude less than $1/200$. Consequently

$$
|\mathcal B_3|>\frac7{40}-\frac1{200}=\frac{17}{100}>\frac16,
\qquad\boxed{|\mathcal A_3|>1/3.}
\tag{A2}
$$

#### The fifth mode

Retain $n=5,19$. Because $2\pi/3<14b<\pi$, their combined magnitude has square at least

$$
2\left(\frac1{576}+\frac1{129600}+\frac1{8640}\right)
=\frac{241}{64800}>\left(\frac3{50}\right)^2.
$$

The remaining visible absolute degrees are the four progressions starting at $37,51,61,75$, with common difference $56$. The function $x\mapsto1/(x^2-1)$ is convex on $(1,\infty)$. Midpoint integration therefore yields

$$
\sum_{j\ge0}\frac1{(a+56j)^2-1}
\le\frac1{a^2-1}+\frac1{56(a+27)}.
$$

The sum of the four right sides is

$$
\frac{104591531047}{42722090611200}<\frac1{375}.
$$

Thus the discarded tail is less than $1/250$, and

$$
|\mathcal B_5|>\frac3{50}-\frac1{250}=\frac7{125}>\frac1{18},
\qquad\boxed{|\mathcal A_5|>1/9.}
\tag{A3}
$$

All phase comparisons here follow already from $0.158<b<0.160$ and $3<\pi<22/7$.

### A2. Exact energy of the four mass modes

Let $E(\mu)=\frac12\int\mu(K*\mu)$, with the odd inverse of $-\partial_\theta^2-1$, omitting the first harmonic. Parseval and the alias identity give

$$
E(\mu)=\frac\pi2\left(S_1|c_1|^2+S_3|c_3|^2+S_5|c_5|^2+S_7|c_7|^2\right),
$$

where

$$
S_1=\frac{1-p\cot p}{4},\quad
S_3=\frac p4(\cot p-\cot2p),\quad
S_5=\frac p4(\cot2p-\cot3p),\quad
S_7=\frac p4\cot3p.
\tag{A4}
$$

For the first class the degree-one term is omitted. The seventh class is self-conjugate and contributes half of the two-sided alias sum. Formula (A4) follows by partial fractions from

$$
\sum_{k\in\mathbb Z}\frac1{(m+14k)^2-1}
=\frac p4\left[\cot\frac{(m-1)p}{2}-\cot\frac{(m+1)p}{2}\right].
$$

The loose rational bounds

$$
0.4487<p<0.449,\quad
2.076<\cot p<2.077,\quad
0.797<\cot2p<0.798,\quad
0.228<\cot3p<0.229
$$

give

$$
\boxed{\frac\pi2(S_1,S_3,S_5,S_7)<(0.027,0.226,0.101,0.041).}
\tag{A5}
$$

Each coordinate comparison follows by substituting the appropriate endpoints and $\pi<22/7$. The trigonometric intervals follow from $3.14159<\pi<3.14160$ and alternating sine/cosine bounds; $\cot3p=\tan L$ keeps every needed argument below one.

### A3. Potential-derivative bounds

For residue $m=3,5$, the complex alias potential, between consecutive switch points, has the form

$$
F_m(x)=A_m\cos x+B_m\sin x,
$$

up to a unit complex factor, with

$$
A_m=\frac{p\sin p}{2(\cos p-\cos mp)},\qquad
B_m=-\frac p2+i\frac{p\sin mp}{2(\cos p-\cos mp)}.
\tag{A6}
$$

This follows by solving $F_m''+F_m=0$ on one cell, imposing the phase change $e^{imp}$ across a cell and the derivative jump of magnitude $p$. Hence

$$
\|F_m'\|_\infty\le\sqrt{A_m^2+|B_m|^2}.
$$

Use the elementary bounds

$$
\cos p>0.9009,\quad\sin p<0.434,\quad
\sin L<0.2226,\quad0.9749<\cos L<0.975,
$$

$$
\cos2p>0.6234,\quad\sin2p<0.782,\quad p<0.449.
$$

Since $\cos3p=\sin L$, $\sin3p=\cos L$, these imply

$$
A_3<0.144,\quad|\operatorname{Re}B_3|<0.2245,\quad
|\operatorname{Im}B_3|<0.323.
$$

Their squared sum is less than $0.42^2$. Similarly, using $\cos5p=-\cos2p$, $\sin5p=\sin2p$,

$$
A_5<0.065,\quad|\operatorname{Re}B_5|<0.2245,\quad
|\operatorname{Im}B_5|<0.116,
$$

whose squared sum is less than $0.27^2$.

The self-conjugate seventh class has half the source amplitude; its derivative bound is

$$
\frac p{4\cos L}<0.12.
$$

For the first class one may use the whole-circle kernel

$$
K(x)=\frac{\cos|x|+(2|x|-\pi)\sin|x|}{4\pi},\qquad |x|\le\pi,
$$

extended periodically. Its derivative has absolute value at most $1/4$: for $0\le x\le\pi/2$, the numerator $\sin x-(\pi-2x)\cos x$ lies between $-\pi$ and $1$, and the other half follows by symmetry. A pure first mass mode has total variation at most $2\pi|c_1|$. Consequently

$$
\boxed{\|(K*\mu)'\|_\infty
\le\frac\pi2|c_1|+0.42|c_3|+0.27|c_5|+0.12|c_7|.}
\tag{A7}
$$

Equations (A2), (A3), (A5), and (A7) are the requested analytic recovery and correction certificates.






---

# Sharper primitive-energy inequalities for arbitrary curvature perturbations

## Purpose

This note improves the localized-primitive estimate used in the full-body
rigidity argument. It applies to the arbitrary-right problem as well as the
isosceles problem. It uses only the sign of a curvature perturbation relative
to a reference Reuleaux polygon, the density bound, and antipodal symmetry.
No symmetry of the perturbed body and no finite-arc hypothesis are imposed.

The principal mass-free conclusion is

$$
\boxed{E_\eta\le\frac13T^{3/2}+\frac{T^2}{8\pi}.}
\tag{RP1}
$$

There is no unbalanced-mass correction in (RP1). A stronger mass-sensitive
version is

$$
\boxed{E_\eta\le
\frac{(T+\tfrac12\sum_j m_j^2)^{3/2}}{3\sqrt2}
-\frac16\sum_j|m_j|^3+\frac{T^2}{8\pi}.}
\tag{RP2}
$$

All sums in (RP2) run over the full circle, including both members of each
antipodal pair. Both estimates improve the earlier
$E_\eta\le(9/16)T^{3/2}+(9/32)m_{\max}T$.

## 1. Setup

Partition the circle into switch-centered cells of a reference Reuleaux
polygon. The opposite cell is the translate through $\pi$. Let the
centered curvature difference be $w=\sigma v$, where $0\le v\le1$
and the reference sign $\sigma$ changes once at the center of each cell.
The perturbation $w$ is antipodal, and $v$ is $\pi$-periodic.

In cell $C_j$, let $m_j=\int_{C_j}w$. Subtract an atom of mass
$m_j$ at its central switch. The resulting signed measure $\eta$ has
zero mass in every cell. Its primitive $P$, chosen to vanish at every cell
endpoint, is antipodal and has one sign in each cell. Write

$$
T_j=\int_{C_j}|P|,
\qquad T=\sum_j T_j=\int|P|.
$$

By Fubini, $T_j$ is the first distance moment of $v$ about the
switch. This identity remains valid for arbitrary measurable $v$.

Let $\mathcal K=-(D^2+1)^{-1}$ on the odd Fourier modes with the first
harmonic removed, and set
$E_\eta=\tfrac12\langle\eta,\mathcal K\eta\rangle$.

## 2. A sharp inequality for one unbalanced tent

Suppress the cell index and replace $P$ by its absolute value. On the left
half it increases from zero to height $a$, and on the right half it
decreases from height $b$ to zero. It may jump from $a$ to $b$ at
the switch. The slopes on each half have absolute value at most one.
Interchanging the two halves if necessary, assume $a\ge b$, and put
$m=a-b=|m_j|$.

For the nonnegative function $\Phi(y)=ay-y^2$, the slope bound gives

$$
\int_{C_j}\Phi(P)
\ge\int_0^a\Phi(y)\,dy+\int_0^b\Phi(y)\,dy.
$$

One elementary justification is the one-dimensional area formula on each
monotone half: traversing a height interval $dy$ requires length at least
$dy$; plateaus add a nonnegative amount. Approximation gives the same
statement when the derivative vanishes on sets of positive measure.

Writing $U=\int_{C_j}P^2$ and $T_j=\int_{C_j}P$, this yields

$$
\begin{aligned}
U&\le aT_j-\frac{a^3}{6}-\frac{ab^2}{2}+\frac{b^3}{3}\\
&=a(T_j+m^2/2)-\frac{a^3}{3}-\frac{m^3}{3}.
\end{aligned}
$$

The cubic $aX-a^3/3$ has maximum $(2/3)X^{3/2}$ at
$a=\sqrt X$. Consequently

$$
\boxed{\int_{C_j}P^2\le
\frac23(T_j+m_j^2/2)^{3/2}-\frac13|m_j|^3.}
\tag{RP3}
$$

The inequality is sharp for this class of monotone tents when the available
half-cell lengths allow the extremizing ramps and plateau. A prescribed
shorter cell can only improve the bound.

The density constraint also gives
$T_j\ge(a^2+b^2)/2\ge m_j^2/2$. For fixed $T_j$, the right side of
(RP3) is increasing for $0\le |m_j|\le\sqrt{2T_j}$, since its derivative
is

$$
|m_j|\bigl(\sqrt{T_j+m_j^2/2}-|m_j|\bigr)\ge0.
$$

At the last endpoint it equals $(2\sqrt2/3)T_j^{3/2}$. Hence

$$
\int_{C_j}P^2\le\frac{2\sqrt2}{3}T_j^{3/2}.
\tag{RP4}
$$

For comparison with an existing mass-linear estimate, one also has

$$
\int_{C_j}P^2\le\frac23T_j^{3/2}+\frac{|m_j|}{2}T_j.
\tag{RP5}
$$

Indeed, write $a=c+m/2$, $b=c-m/2$, so $c\le\sqrt{T_j}$.
The cubic bound preceding (RP3) becomes

$$
cT_j-c^3/3+(m/2)T_j
-\frac m8(4c^2-2cm+m^2).
$$

The last term is nonpositive, and the first two terms are at most
$(2/3)T_j^{3/2}$.

## 3. Antipodal aggregation

Opposite cells have the same $T_j$ and opposite masses. For any
nonnegative antipodally paired numbers $X_j$,

$$
\sum_jX_j^{3/2}
=2\sum_{j\text{ in a half-circle}}X_j^{3/2}
\le\frac1{\sqrt2}\left(\sum_jX_j\right)^{3/2}.
\tag{RP6}
$$

Apply (RP6) to (RP3), with $X_j=T_j+m_j^2/2$, and to (RP4). We obtain

$$
\int P^2\le
\frac{2}{3\sqrt2}(T+\tfrac12\sum_jm_j^2)^{3/2}
-\frac13\sum_j|m_j|^3,
\tag{RP7}
$$

and the simpler universal bound

$$
\boxed{\int P^2\le\frac23T^{3/2}.}
\tag{RP8}
$$

Likewise, (RP5) gives

$$
\int P^2\le\frac{2}{3\sqrt2}T^{3/2}
+\frac{m_{\max}}2T.
\tag{RP9}
$$

The antipodal factor in (RP6) is essential when comparing constants with a
half-circle convention for $T$.

## 4. Exact energy splitting

Use real-harmonic complex coefficients
$P_n=\pi^{-1}\int P(\theta)e^{-in\theta}\,d\theta$. Since
$\eta=P'$,

$$
\begin{aligned}
E_\eta
&=\frac\pi2\sum_{n\ge3,\ n\text{ odd}}
\frac{n^2}{n^2-1}|P_n|^2\\
&=\frac12\int P^2-\frac\pi2|P_1|^2
+\frac12\langle P,\mathcal KP\rangle.
\end{aligned}
\tag{RP10}
$$

The full-circle kernel is

$$
\mathcal K(\theta)=\frac1\pi
\sum_{n\ge3,\ n\text{ odd}}\frac{\cos n\theta}{n^2-1}.
$$

Absolute convergence and the telescoping sum
$\sum_{n\ge3,\ n\text{ odd}}1/(n^2-1)=1/4$ give
$\|\mathcal K\|_\infty\le1/(4\pi)$. Therefore

$$
\boxed{E_\eta\le\frac12\int P^2+\frac{T^2}{8\pi}.}
\tag{RP11}
$$

Equations (RP7)--(RP8) and (RP11) prove (RP1)--(RP2). Combining (RP9) and (RP11) also
gives the useful mass-linear variant

$$
\boxed{E_\eta\le\frac{T^{3/2}}{3\sqrt2}
+\frac{m_{\max}}4T+\frac{T^2}{8\pi}.}
\tag{RP12}
$$

If one prefers to keep the former simple Fourier comparison
$E_\eta\le(9/16)\int P^2$, (RP8)--(RP9) instead give
$E_\eta\le(3/8)T^{3/2}$ or
$E_\eta\le3T^{3/2}/(8\sqrt2)+(9/32)m_{\max}T$.

## 5. Seven-switch Fourier form of the mass correction

For the regular heptagon's seven switches in a half-circle, let
$c_1,c_3,c_5,c_7$ be the four real-harmonic amplitudes of the collapsed
point-mass measure, as in the local proof. Discrete Parseval gives exactly

$$
\boxed{\sum_{j=0}^{13}m_j^2
=\frac{\pi^2}{7}(c_1^2+c_3^2+c_5^2+c_7^2/2).}
\tag{RP13}
$$

The factor $1/2$ in the last term is again the self-conjugate seventh
mode. Thus (RP2) has a directly usable expression in the recovered mass
amplitudes, with no $m_{\max}$ estimate required.

For example, using the previously established isosceles recovery and cross-
term bounds unchanged, (RP1) replaces their total estimate by

$$
\begin{aligned}
E\le\frac13T^{3/2}
&+\left(\frac{76093}{11250}+\frac{9859}{2625}
+\frac1{8\pi}\right)T^2\\
&+\frac{10017}{125}\gamma T+\frac{4086}{25}\gamma^2.
\end{aligned}
\tag{RP14}
$$

The quadratic coefficient in (RP14) is less than $10.56$, compared with
the previous rounded value $12$. An arbitrary-right local proof may
insert its own response multipliers in the same identities.




---

# Quantitative unrestricted local rigidity for arbitrary right triangles

## Theorem

Let $K$ be a planar convex body of constant width one. Write $x$ for the
amplitude of its seventh centered-curvature harmonic and put

$$
\varepsilon=2/\pi-x.
$$

If $0\le\varepsilon\le1/160$, then

$$
\boxed{\frac{\min\{|T|:T\supset K,\ T\text{ a right triangle}\}}{|K|}
\le C_7=1.87596216939762040335\ldots.}
$$

Equality holds only for the regular Reuleaux heptagon, up to rigid motions.
The result holds for arbitrary measurable curvature densities, with no
symmetry or finite-arc assumption. Before width normalization, the equality
statement is up to similarity.

In fact the proof uses only fourteen fixed comparison triangles: rotations
and reflections of the exact optimal heptagon triangle. It proves the
stronger conclusion whenever the switch-distance moment defined below
satisfies $T\le1/225$.

The exact heptagon theorem, primitive-energy section and analytic switch-mass
certificates in this document supply the parameters and analytic estimates.
Appendix A supplies explicit rational bounds for the calibration and multipliers.

## 1. The reference heptagon and perturbation energy

Put $p=\pi/7$, $L=p/2$, and rotate coordinates so that the seventh
coefficient of $r=\rho-1/2$ is $-x$, real. The reference curvature is

$$
r^{(7)}(\theta)=-\tfrac12\operatorname{sign}\cos7\theta.
$$

Consequently

$$
w=r-r^{(7)}=\sigma v,\qquad
\sigma=\operatorname{sign}\cos7\theta,\quad0\le v\le1.
$$

The perturbation $w$ is antipodal and $v$ has period $\pi$. The first
harmonic of $w$ vanishes, and phase alignment gives
$\int w\sin7\theta=0$. Let $d(\theta)$ be the distance to the nearest
reference curvature switch, and define

$$
T=\int_0^{2\pi}d(\theta)v(\theta)\,d\theta.
$$

Since $|\cos7\theta|=\sin(7d(\theta))\ge14d(\theta)/\pi$,

$$
T\le\frac{\pi^2}{14}\varepsilon
\le\frac{\pi^2}{2240}<\frac1{225}.
\tag{RT1}
$$

Let $\mathcal K=-(D^2+1)^{-1}$ on the odd modes with the first harmonic
removed and let $E=\tfrac12\langle w,\mathcal Kw\rangle$. The exact
area expansion is

$$
A(K)=A_7+\int|f_7|v-E,\qquad
A_7=\frac{\pi-7\tan L}{2},\quad f_7=h_7-\tfrac12.
\tag{RT2}
$$

## 2. Fourteen active triangles and their calibration

Let $\alpha,t$ be the exact optimal heptagon aspect and orientation, and
put $c=\cos\alpha$, $s=\sin\alpha$, $H=H_7$. Thus

$$
0.84122<\alpha<0.84124,\qquad
0.34568<t<0.34570,\qquad
C_7=\frac{H^2}{A_7\sin2\alpha}.
$$

For $j=0,\ldots,6$, define the two reflected families of triangle
numerators

$$
\begin{aligned}
H_j^+&=h(t+2jp+\alpha)-c\,h(t+2jp)
       -s\,h(t+2jp+\pi/2)+c+s,\\
H_j^-&=h(-t+2jp-\alpha)-c\,h(-t+2jp)
       -s\,h(-t+2jp-\pi/2)+c+s.
\end{aligned}
$$

Each is the numerator of a supporting right triangle whose area is its
square divided by $\sin2\alpha$. All fourteen equal $H$ for the
reference heptagon. Write

$$
\bar H=\frac1{14}\sum_j(H_j^++H_j^-),\qquad
B=\min_{j,\pm}H_j^\pm,\qquad
\gamma=\bar H-B\ge0.
\tag{RT3}
$$

The $D_7$ averaged perturbation $\bar v$, restricted to $[0,L]$,
determines the average through the positive Green kernel

$$
K_D(u,z)=\frac{\cos(\min(u,z))\sin(L-\max(u,z))}{\cos L}.
$$

Put

$$
x_1=p-t,\quad x_2=t-L,\quad x_3=3p-t-\alpha,
$$

$$
W(u)=-cK_D(x_1,u)+sK_D(x_2,u)+K_D(x_3,u).
$$

Then $0<x_1<x_2<x_3<L$, and the exact identity from the $D_7$ proof is

$$
\bar H-H=u_0:=\int_0^L W\bar v.
$$

Consequently, with $\lambda=2A_7/H$,

$$
\int|f_7|v-\lambda(B-H)
=28\int_0^L q(u)\bar v(u)\,du+\lambda\gamma,
\qquad q=f_7-\frac{A_7}{14H}W.
\tag{RT4}
$$

The following uniform calibration is central:

$$
\boxed{q(u)\ge\frac{11}{250}(L-u),\qquad0\le u\le L.}
\tag{RT5}
$$

Here are elementary bounds sufficient to verify it. Set
$\omega=W(0)$ and
$D=(-c\cos x_1+s\cos x_2+\cos x_3)/\cos L$. The exact heptagon
certificate gives

$$
\begin{gathered}
0.0624<\omega<0.063,\quad D<1.1,\quad A_7/(14H)<.046,\\
.224<L<.225,\quad \tan L>.22824,\quad \tan(L/2)<.1127,\\
.10309<x_1<.10312,\quad .12128<x_2<.12131,
\quad .15945<x_3<.15950.
\end{gathered}
$$

On the intervals with endpoints $0,x_1,x_2,x_3,L$,
$q''=-q-1/2<0$. Indeed $W<1/4$ and $f_7\ge0$, so $q>-.012$.
Thus only the endpoints need be checked. At $0,x_1,x_2,x_3$, Appendix A proves respectively the strict lower
bounds $.0442548$, $.058$, $.053$ and $.0460548$ for $q(u)/(L-u)$.
Each exceeds $.044$. These follow from four printed rational inequalities.
For a short manual check at the closest endpoint $u=0$, use

$$
f_7(u)=\tfrac12\sin(L-u)
       [\tan L-\tan((L-u)/2)]
$$

and $\sin L/L>.99$. This gives

$$
\frac{q(0)}L>
\tfrac12(.99)(.22824-.1127)-(.046)(.063)/.224
=.0442548>.044.
$$

The other three endpoints have substantially larger margins. Concavity
then proves (RT5). Also $\lambda>32/25$.

## 3. The exact quadratic response bound

For odd $n\ge3$, a fixed-aspect triangle has support multiplier

$$
m_n=e^{in\alpha}-c-s\,i^n.
$$

The standard cosine sum

$$
J(u)=\sum_{n\ge3,\ n\text{ odd}}\frac{\cos nu}{n^2-1}
=\frac{\cos u+(2u-\pi)\sin u}{4},\quad0\le u\le\pi,
$$

gives

$$
\sum_{n\ge3,\ n\text{ odd}}\frac{|m_n|^2}{n^2-1}
=2J(0)-2cJ(\alpha)-2sJ(\pi/2-\alpha)
=\frac\pi4\sin2\alpha.
$$

Fourier Cauchy--Schwarz therefore proves

$$
\boxed{|B-H|^2\le\tfrac12\sin2\alpha\,E.}
\tag{RT6}
$$

The same bound applies to either reflected family. If the ratio of the best
of the fourteen triangles is at least $C_7$, comparison with (RT2) and
expansion of $B^2$ imply

$$
\frac{11}{250}T+\lambda\gamma
\le E+\frac{A_7}{H^2}(B-H)^2
\le\left(1+\frac1{2C_7}\right)E\le\frac{127}{100}E.
\tag{RT7}
$$

We shall show that (RT7) is impossible unless $T=0$.

## 4. Switch masses and two primitive estimates

Let $C_j=[jp,(j+1)p]$, $\tau_j=(j+1/2)p$, and
$m_j=\int_{C_j}w$. Then $m_{j+7}=-m_j$. Set

$$
\mu=\sum_{j=0}^6m_j(\delta_{\tau_j}-\delta_{\tau_j+\pi}),
\qquad\eta=w-\mu=P'.
$$

The primitive $P$ vanishes at every cell endpoint and satisfies
$\int|P|=T$. If $m_{\max}=\max|m_j|$, the sharpened monotone-tent
lemmas give both

$$
E_\eta\le\frac{T^{3/2}}3+\frac{T^2}{8\pi},
\qquad
E_\eta\le\frac{T^{3/2}}{3\sqrt2}
             +\frac{m_{\max}}4T+\frac{T^2}{8\pi}.
\tag{RT8}
$$

For clarity, these follow by applying the sharp one-cell bound
$\int P^2\le\frac23(T_j+m_j^2/2)^{3/2}-|m_j|^3/3$, using antipodal
pairing, and then the exact energy splitting
$E_\eta\le\frac12\int P^2+T^2/(8\pi)$. The full proof includes
arbitrary measurable densities in the sharper primitive-energy section above.

Let

$$
z_n=\frac2\pi\sum_{j=0}^6m_je^{-in\tau_j},\qquad c_n=|z_n|,
\quad n=1,3,5,7.
$$

Then $z_{n+14}=-z_n$, and $z_7$ is purely imaginary. Closure and phase
alignment imply

$$
c_1\le T/\pi<T/3,\qquad c_7\le7T/\pi<7T/3.
\tag{RT9}
$$

Discrete Parseval and the one-cell mass bound yield

$$
\frac{\pi^2}{7}(c_1^2+c_3^2+c_5^2+c_7^2/2)
=\sum_{j=0}^{13}m_j^2\le2T.
\tag{RT10}
$$

The previously proved alias-energy and derivative estimates are

$$
E_\mu\le .027c_1^2+.226c_3^2+.101c_5^2+.041c_7^2,
\tag{RT11}
$$

$$
\| (\mathcal K\mu)'\|_\infty
\le\tfrac\pi2c_1+.42c_3+.27c_5+.12c_7.
\tag{RT12}
$$

## 5. A competitor has small triangle spread automatically

The case $T=0$ is already the reference body by the density argument.
For the strict-exclusion argument in this and the next two subsections,
assume $T>0$.

Equations (RT10)--(RT11) imply $E_\mu<(13/40)T$. If $T\le1/225$, the
first estimate in (RT8) gives $E_\eta<(9/400)T$. Cauchy--Schwarz for the
positive semidefinite energy form gives

$$
E\le(\sqrt{E_\mu}+\sqrt{E_\eta})^2
<\left(\frac{571}{1000}+\frac3{20}\right)^2T
<\frac{13}{25}T.
$$

Thus a body satisfying (RT7) necessarily has

$$
\boxed{\gamma<\frac{T}{2}.}
\tag{RT13}
$$

Indeed, substituting $E<(13/25)T$, $\lambda>32/25$, and the
calibration term in (RT7) gives
$\gamma/T<[(127/100)(13/25)-11/250]/(32/25)<1/2$.
No independent upper bound on a triangle oscillation or on $\gamma$
is assumed.

## 6. Recovering the two nonrigid mass modes

For $n=3,5$, let $d_n^\pm$ be the normalized real Fourier
coefficients of the two seven-vectors $(H_j^\pm)_j$; the normalization
is $2/7$. Since all fourteen values are at least $B$,

$$
|d_n^+|+|d_n^-|
\le\frac27\sum_j[(H_j^+-B)+(H_j^--B)]=4\gamma.
\tag{RT14}
$$

For point masses, the two responses have multipliers of equal modulus,
$\mathcal A_n$ and $\overline{\mathcal A_n}$, up to irrelevant unit
phases, where

$$
\mathcal A_n=-\sum_{k\in\mathbb Z}
\frac{(-1)^k m_{n+14k}e^{i(n+14k)t}}{(n+14k)^2-1}.
$$

The new exact scalar bounds are

$$
\boxed{|\mathcal A_3|>1/4,\qquad|\mathcal A_5|>3/40.}
\tag{RT15}
$$

Here is a finite formula that verifies them without estimating an infinite
tail. Put

$$
A_n=\frac{p\sin p}{2(\cos p-\cos np)},\qquad
B_n=-p/2+i\frac{p\sin np}{2(\cos p-\cos np)},
\quad F_n(u)=A_n\cos u+B_n\sin u.
$$

Then

$$
e^{-inL}\mathcal A_n
=-e^{2inp}F_n(t+\alpha-5L)+cF_n(t-L)+s e^{3inp}F_n(t).
\tag{RT16}
$$

The scalar certificate proves that the real and imaginary parts for $n=3$
are respectively larger than $.237$ and smaller than $-.095$. Their
squared modulus is therefore larger than $1/16$. For $n=5$, the
imaginary part exceeds $.079>3/40$.

We bound the residual Fourier coefficients more accurately than by the
unprojected triangle kernel. The $n$th seven-point projection of the
energy kernel is

$$
P_n(u)=\frac27\sum_{j=0}^6\mathcal K(u+2jp)e^{-2ijnp}
=\frac1\pi\sum_{k\in\mathbb Z}
\frac{e^{i(n+14k)u}}{(n+14k)^2-1}.
$$

Up to translation and a unit phase this is $F_n/\pi$ on each Bloch
cell. The derivative bounds already certified for $F_n$ are $.42$
and $.27$. Thus the projected triangle response to $\eta=P'$ has
coefficient norm at most

$$
L_3T,\quad L_5T,\qquad
L_3<\frac{(1+c+s)(.42)}\pi<.324,quad
L_5<\frac{(1+c+s)(.27)}\pi<.209.
$$

Both reflected families obey these same bounds. Combining them with (RT14)
and (RT15) gives

$$
2|\mathcal A_n|c_n\le4\gamma+2L_nT,
$$

and hence the convenient uniform estimates

$$
\boxed{c_3\le1.3T+8\gamma,\qquad c_5\le2.8T+27\gamma.}
\tag{RT17}
$$

These recovery inequalities do not require $T$ or $\varepsilon$ to
be small. They apply to every curvature perturbation relative to the phase
aligned reference heptagon.

Fourier inversion also gives

$$
m_{\max}\le\frac\pi7(c_1+c_3+c_5+c_7/2)
\le\frac{88}{35}T+\frac{110}{7}\gamma.
\tag{RT18}
$$

## 7. Final energy absorption

There is one cross term in the energy expansion:

$$
E=E_\mu+E_\eta+\langle\mu,\mathcal K\eta\rangle,
\qquad
|\langle\mu,\mathcal K\eta\rangle|
\le T\| (\mathcal K\mu)'\|_\infty.
$$

Substitute (RT9), (RT17), and (RT18) into the second estimate of (RT8), (RT11), and
(RT12). Since $1/(8\pi)<1/25$, exact rational accounting gives

$$
\begin{aligned}
E\le\frac{T^{3/2}}{3\sqrt2}
&+\frac{13149307}{3150000}T^2
+\frac{120927}{3500}\gamma T
+\frac{88093}{1000}\gamma^2\\
&\le\frac{59}{250}T^{3/2}+\frac{21}{5}T^2
+35\gamma T+89\gamma^2.
\end{aligned}
\tag{RT19}
$$

If $T\le1/225$, then $\sqrt T\le1/15$. For a putative competitor,
(RT13) also gives $\gamma<T/2$. Therefore

$$
\begin{aligned}
\frac{127}{100}E
&\le\frac{127}{100}\left(\frac{59}{3750}+\frac{21}{1125}\right)T
 +\frac{127}{100}\left(35+\frac{89}{2}\right)\frac\gamma{225}\\
&=\frac{5461}{125000}T+\frac{6731}{15000}\gamma\\
&<\frac{11}{250}T+\frac{32}{25}\gamma
\le\frac{11}{250}T+\lambda\gamma
\end{aligned}
$$

whenever $T>0$. This contradicts (RT7). Thus every nonreference body in
the stated neighborhood has strictly smaller ratio. If $T=0$, the
density $v$ vanishes almost everywhere, and $K$ is the reference regular
heptagon up to translation and the initial phase rotation.

## 8. A global coupling consequence

The recovery argument also provides a useful inequality outside the local
neighborhood. Let $G$ be the isosceles leg norm and $G_7$ its heptagon
value. The visible alias-kernel coefficients in classes $1,3,5,7$ are
bounded respectively by

$$
.030,\quad .384,\quad .133,\quad .011.
$$

Indeed, each coefficient is $2\sqrt2$ times the sum of
$(n^2-1)^{-1}$ over its visible degrees. Their progressions modulo 56
start at

$$
\{13,27,29,43\},\quad\{3,11,45,53\},\quad
\{5,19,37,51\},\quad\{21,35\},
$$

respectively. For every starting value $a$, the convex midpoint bound is

$$
\sum_{j\ge0}\frac1{(a+56j)^2-1}
\le\frac1{a^2-1}+\frac1{56(a+27)}.
$$

Together with $2\sqrt2<99/35$, these are exact rational comparisons.
The isosceles response of the primitive residual has norm at most $.4T$.
Thus (RT9) and (RT17) imply the unconditional bound

$$
\boxed{G\le G_7+1.31T+6.67\gamma.}
\tag{RT20}
$$

If $M$ denotes the supremum norm of the centered numerator for the fixed
aspect $\alpha$, and $M_7=(1+c+s)/2-H$, then

$$
\gamma\le M-M_7+u_0,\qquad u_0=\int_0^L W\bar v.
$$

This connects the isosceles and fixed-aspect Fourier relaxations. All of
(RT17), (RT18), and (RT20) are valid globally; only the final absorption uses
the quantitative neighborhood.

## Scope

This section proves the unrestricted local theorem. The global convexity
exclusions below handle every competitor with $\varepsilon\ge1/160$.
The directly sufficient local condition is $T\le1/225$.




---

# Positive-moment constraints from the full curvature box

These are exact necessary inequalities for every constant-width body. They
are intended for the remaining unrestricted right-triangle problem; no sharp
global enclosure theorem is asserted in this note.

## 1. The positive measure

Normalize the width to one and rotate so that the seventh real-harmonic
curvature coefficient is $r_7=-x$, with $x\ge0$. Put

$$
M=2/\pi,\qquad \varepsilon=M-x,
\qquad r^{(7)}=-\tfrac12\operatorname{sign}(\cos7\theta).
$$

The curvature box gives

$$
d=r-r^{(7)}=\operatorname{sign}(\cos7\theta)v,
\qquad0\le v\le1.
$$

Thus $a(\theta)=v(\theta)|\cos7\theta|$ is nonnegative and has
period $\pi$. With the normalization

$$
a_m=\frac1\pi\int_0^{2\pi}a(\theta)e^{-im\theta}\,d\theta,
$$

one has

$$
a_0=\varepsilon,\qquad
2a_m=d_{m+7}+d_{m-7}.
\tag{RM1}
$$

In particular,

$$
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
$$

The vanishing first curvature coefficient was used in the third and fourth
identities. Every finite Toeplitz matrix $(a_{2(j-k)})$ is positive
semidefinite, since it is a Gram matrix in the positive measure
$a(\theta)\,d\theta/\pi$.

## 2. A general three-vector inequality

For arbitrary integers $j,k$, positivity gives

$$
|a_{2j}|^2+|a_{2k}|^2
\le\varepsilon\bigl(\varepsilon+|a_{2(j-k)}|\bigr).
\tag{RM3}
$$

Indeed the Gram matrix of $1,e^{2ij\theta},e^{2ik\theta}$ is positive.
The two nonconstant vectors have Gram matrix whose largest eigenvalue is
$\varepsilon+|a_{2(j-k)}|$. Their correlations with the constant
vector therefore have squared Euclidean norm at most that eigenvalue times
the constant vector's squared norm $\varepsilon$.

Taking $j=1,k=-1$ yields

$$
|a_2|^2\le\frac\varepsilon2(\varepsilon+|a_4|).
\tag{RM4}
$$

Write $q_n=|r_n|^2$. From (RM2)--(RM4),

$$
\boxed{
(\sqrt{q_9}-\sqrt{q_5})^2
\le2\varepsilon^2+\varepsilon(\sqrt{q_3}+\sqrt{q_{11}}).
}
\tag{RM5}
$$

The square needs no positive-part operation: the reverse triangle
inequality bounds the modulus of a sum below by the absolute difference
of the moduli.

Two other useful instances of (RM3) are

$$
\boxed{
(\sqrt{q_9}-\sqrt{q_5})^2+q_{15}
\le4\varepsilon^2+2\varepsilon\sqrt{q_{13}},
}
\tag{RM6}
$$

and, putting $c=|M/3-\varepsilon|$,

$$
\boxed{
(\sqrt{q_9}-\sqrt{q_5})^2+(\sqrt{q_{21}}-c)^2
\le4\varepsilon^2+2\varepsilon(\sqrt{q_{19}}+\sqrt{q_5}).
}
\tag{RM7}
$$

Equation (RM6) uses the moments $a_2,a_8$, whose difference is $a_6$.
Equation (RM7) uses $a_2,a_{14}$, whose difference is $a_{12}$.

For fixed $\varepsilon$, every displayed constraint (RM5)--(RM7) is convex
in the squared amplitudes $q_n$. The function
$(\sqrt u-\sqrt v)^2=u+v-2\sqrt{uv}$ is convex, as is
$(\sqrt u-c)^2$ for $c\ge0$, while each square root on the right
side is concave. This makes supporting linear cuts straightforward.

## 3. A four-vector inequality

Put

$$
\lambda=(\sqrt5-1)/2,\quad
b=1-1/\sqrt5,\quad c=(3\sqrt5-5)/10.
$$

Integrating the nonnegative square of the polynomial with coefficient vector
$(\lambda,-1,1,-\lambda)$, after an arbitrary phase rotation, gives

$$
|a_2|\le\lambda\varepsilon+b|a_4|+c|a_6|.
\tag{RM8}
$$

To check the constants directly, divide the square's integral by
$2(2\lambda+1)$, use $\lambda^2=1-\lambda$, and choose the phase
so that the first moment is positive real. It follows that

$$
\boxed{
\sqrt{q_9}\le
2\lambda\varepsilon+\sqrt{q_5}
+b(\sqrt{q_3}+\sqrt{q_{11}})+c\sqrt{q_{13}}.
}
\tag{RM9}
$$

The square of the right side is a concave function of the variables $q_n$:
its expansion has nonnegative multiples of $\sqrt{q_i}$ and
$\sqrt{q_iq_j}$, plus affine terms. Hence its hypograph also gives a
convex necessary constraint.

## 4. Scalar consequences for the isosceles oscillation

Let $G$ be the isosceles leg oscillation, and
$k=4(\sqrt2-1)/(\pi\sqrt2)$. The octagonal coefficient inequality
gives $|r_n|\le k(n^2-1)G$ for the visible degrees
$n\equiv3,5\pmod8$. Therefore (RM5) implies

$$
|r_9|\le24kG+\sqrt{2\varepsilon(\varepsilon+64kG)}.
\tag{RM10}
$$

Equation (RM9) also gives

$$
|r_9|\le2\lambda\varepsilon+
[24+128b+168c]kG.
\tag{RM11}
$$

Keeping the actual visible amplitudes in (RM5)--(RM9) is substantially stronger
than substituting their separate upper bounds in terms of $G$.

## 5. An explicit linear cut

Equation (RM5) implies

$$
q_9\le F(q_3,q_5,q_{11}),\qquad
F=\left[\sqrt{q_5}+
\sqrt{2\varepsilon^2+\varepsilon(\sqrt{q_3}+\sqrt{q_{11}})}\right]^2.
$$

The function $F$ is concave. Choose arbitrary positive numbers
$u_3,u_5,u_{11}$ and set
$B=[2\varepsilon^2+\varepsilon(u_3+u_{11})]^{1/2}$. Its tangent
at $q_i=u_i^2$ gives the valid linear inequality

$$
\begin{aligned}
q_9\le{}&(1+B/u_5)q_5\\
&+(1+u_5/B)\left[
\frac{\varepsilon q_3}{2u_3}+
\frac{\varepsilon q_{11}}{2u_{11}}+
2\varepsilon^2+\frac\varepsilon2(u_3+u_{11})\right].
\end{aligned}
\tag{RM12}
$$

Any positive tangent point is valid; it need not be an optimizer. The same
construction applies to (RM6), (RM7), and (RM9). 




---

# Certified active-average slope for arbitrary-right heptagon triangles

Use the exact heptagon optimum and the notation from the dihedral right-triangle
section: $p=\pi/7$, $L=p/2$,
$c=\cos\alpha_*$, $s=\sin\alpha_*$, and

$$
0<x_1<x_2<x_3<L,\qquad
W(u)=-cG(x_1,u)+sG(x_2,u)+G(x_3,u),
$$

where

$$
G(x,u)=\frac{\cos(\min(x,u))\sin(L-\max(x,u))}{\cos L}.
$$

Then

$$
\boxed{0<W(u)\le\frac{81}{500}\cos7u\quad(0\le u<L).}
\tag{RA1}
$$

The constant $0.16$ would be incorrect: the ratio at $x_3$ is
$0.161338747867\ldots$. The proof below uses only rational bounds
already certified in the heptagon note.

## Proof of (RA1)

On each interval separated by $x_1,x_2,x_3$, the function $W$
satisfies $W''+W=0$. Put $U=W/\cos7u$. At any positive interior
stationary point,

$$
U''=48U>0.
$$

Thus the positive maximum occurs at one of
$0,x_1,x_2,x_3$, or in the endpoint limit at $L$.

Write $\omega=W(0)$ and
$D=(-c\cos x_1+s\cos x_2+\cos x_3)/\cos L$.
The previously proved rational bounds give

$$
\omega<.063,\quad D<1.092,\quad c<.667,
\quad x_1<.104,\quad x_2<.122,
\quad x_2-x_1<.019,\quad L-x_3<.065.
$$

At zero, $U(0)<.063$. At $x_1$,
$W(x_1)=\omega\cos x_1<.063$, and hence

$$
U(x_1)<\frac{.063}{1-(7\cdot.104)^2/2}
=\frac{7875}{91876}<\frac{81}{500}.
$$

On $[x_1,x_2]$,
$W(u)=\omega\cos u+c\sin(u-x_1)$. Therefore

$$
U(x_2)<
\frac{.063+.667\cdot.019}{1-(7\cdot.122)^2/2}
=\frac{75673}{635342}<\frac{81}{500}.
$$

On $[x_3,L]$, $W(u)=D\sin(L-u)$. Put $d=L-x_3$.
The inequalities $\sin d\le d$ and
$\sin7d\ge7d-(7d)^3/6$ give

$$
U(x_3)
<\frac{1.092}{7-(343/6)(.065)^2}
=\frac{37440}{231719}<\frac{81}{500}.
$$

Finally, as $u$ tends to $L$ from below, $U(u)$ tends to $D/7<1.092/7<81/500$.
These endpoint checks prove (RA1).

## Consequence without a symmetry assumption

For an arbitrary body, align the seventh curvature coefficient with the
reference heptagon and write $r-r^{(7)}=\operatorname{sign}(\cos7\theta)v$,
$0\le v\le1$, with deficit $\varepsilon=2/\pi-|r_7|$.
Let $\bar v$ be its dihedral average. The average of the fourteen
reference active triangle variations is

$$
\overline M=M_7-\int_0^L W(u)\bar v(u)\,du,
\qquad
\varepsilon=\frac{28}{\pi}\int_0^L\bar v(u)\cos7u\,du.
$$

Thus the maximum oscillation over the relevant reflected fixed-aspect
families satisfies

$$
\boxed{M\ge M_7-\kappa_*\varepsilon,
\qquad \kappa_* =\frac{81\pi}{14000}.}
\tag{RA2}
$$

If $\gamma=M-\overline M$ is the active-triangle spread, then

$$
\boxed{0\le\gamma\le M-M_7+\kappa_*\varepsilon.}
\tag{RA3}
$$

All displayed decimal endpoints in this proof are exact rationals.




---

# Two elementary outer-range exclusions for arbitrary right triangles

Let $R_{\mathrm{rt}}(K)$ be the minimum containing-right-triangle area divided
by the area of a width-one body. Write

$$
\beta=1+1/\sqrt2,\qquad G=\|g_{\pi/4}\|_\infty,
\qquad A=\pi/4-\delta.
$$

For the optimal regular-heptagon aspect $\alpha_*$, let

$$
B_*=(1+\cos\alpha_*+\sin\alpha_*)/2,
\quad S_*=\sin2\alpha_*,
$$

and let $M$ be the larger of the oscillation norms for the two full
orientation families with aspects $\alpha_*$ and
$\pi/2-\alpha_*$. Antipodal oddness makes each oscillation norm equal
to the maximum of the corresponding signed oscillation. Therefore

$$
R_{\mathrm{rt}}(K)\le
\min\left\{\frac{(\beta-G)^2}{2A},
\frac{(B_*-M)^2}{S_*A}\right\}.
\tag{RO1}
$$

The exact heptagon calculation gives
$C_7>1.8759$, where $C_7=1.8759621693976204\ldots$.

## Proposition

Every competitor with $R_{\mathrm{rt}}(K)\ge C_7$ satisfies

$$
\boxed{G<9/1000,\qquad M<9/1000.}
\tag{RO2}
$$

In particular, the weaker outer restriction $M<13/1000$ is valid.

## Proof

The already proved curvature-energy estimates give

$$
\delta\le\frac\pi{192}+\frac{3\pi}{2}G^2,
\qquad \delta\le\frac\pi{32}.
\tag{RO3}
$$

Put $G_1=\sqrt{5/288}$. On $[9/1000,G_1]$, the first
bound gives

$$
R_{\mathrm{rt}}(K)\le
F(G):=\frac{(\beta-G)^2}
 {2\pi(47/192-(3/2)G^2)}.
$$

The derivative of $F$ has the sign of
$(3\beta/2)G-47/192$; hence its maximum on this interval occurs at
an endpoint. The rational estimates

$$
\beta<\frac{1707107}{10^6},\qquad
\pi>\frac{314159}{10^5},\qquad G_1>\frac{13}{100}
$$

give, by direct rational arithmetic,

$$
F(9/1000)<\frac{9379}{5000}=1.8758,
\qquad
F(G_1)<\frac{181}{100}=1.81.
\tag{RO4}
$$

For $G\ge G_1$, the second inequality in (RO3) gives the decreasing
bound $(\beta-G)^2/(2\cdot7\pi/32)$, whose value at $G_1$
is already covered by (RO4). Thus $R_{\mathrm{rt}}\ge C_7$ requires
$G<9/1000$.

Consequently

$$
A>A_0:=\pi\left(\frac{47}{192}
                 -\frac32\left(\frac9{1000}\right)^2\right).
\tag{RO5}
$$

The exact bracket $1.11839<\tan\alpha_*<1.11841$ implies

$$
B_*<\frac{120601}{100000}=1.20601,
\qquad S_*>\frac{99377}{100000}=.99377.
\tag{RO6}
$$

Both follow by squaring positive rational quantities: the functions
$(1+z)/\sqrt{1+z^2}$ and $2z/(1+z^2)$ decrease for $z>1$.
If $M\ge9/1000$, (RO1), (RO5), and (RO6) give

$$
R_{\mathrm{rt}}(K)
<\frac{(120601/100000-9/1000)^2}
 {(99377/100000)(314159/100000)
 [47/192-(3/2)(9/1000)^2]}
<\frac{9379}{5000}<C_7.
$$

This proves (RO2). The needed monotonicity in $M$ holds because all
triangle numerators are positive; indeed width one gives their lower
bound one. No symmetry or small-perturbation hypothesis has been used.

All these comparisons are rational. Appendix A gives the corresponding
outward enclosures.




---

# An analytic exclusion of seventh-harmonic deficit at least 2/5

Retain the width-one normalization and write
$x=|r_7|$, $\varepsilon=2/\pi-x$. Let
$C_7=1.8759621693976204\ldots$ be the exact regular-heptagon
arbitrary-right enclosure ratio.

## Proposition

If $R_{\mathrm{rt}}(K)\ge C_7$, then

$$
\boxed{\varepsilon<2/5.}
$$

Together with the local theorem and the outer-range proposition, only
$1/160<\varepsilon<2/5$, $0\le G,M<9/1000$ remains for the
global convexity exclusions.

## Constants and established estimates

Put

$$
s=\sqrt2,\quad b=(1+s)/2,\quad L=b+1,\quad \beta=sb,
\quad E_*=(2+s)/8,
$$

$$
B=\left(\frac{4552417071303563}{7083376759800000}\right)^2,
\quad c_0=\frac{9\pi B}{2240},\quad
a=\frac{\pi E_*}{448}+c_0,
\quad\xi=\frac\pi{240},\quad\eta=\frac{\pi(s-1)}8,
$$

$$
m=\frac{38\sqrt{95}-185}{105},\quad
\alpha_0=\frac\pi{12m},\quad
\kappa=\frac{110}{7m}(1-1/s),\quad G_c=\frac1{112s}.
$$

For $G\le G_c$, the established area and exact aspect-descent bounds are

$$
\delta\le a+\xi x^2+\eta G,
\quad
\min Q\le b-
\max\left\{\frac Gs,
\frac{[\alpha_0x-\kappa G]_+^2}{2L}\right\}.
\tag{RF1}
$$

## Small isosceles oscillation

For each fixed $x$, the ratio bound obtained from (RF1) increases until
the two terms in the maximum agree and decreases afterwards. At agreement
write $G=sz$; then

$$
\alpha_0x=\sqrt{2Lz}+\kappa sz.
\tag{RF2}
$$

The peak ratio is

$$
P(x)=\frac{(b-z(x))^2}{\pi/4-a-\xi x^2-\eta sz(x)}.
\tag{RF3}
$$

For completeness, substituting (RF2) writes its denominator as
$D_0-K_1z-K_3z^{3/2}-K_2z^2$, where

$$
D_0=\pi/4-a,\quad
K_1=2\xi L/\alpha_0^2+\eta s,\quad
K_3=4\xi\kappa\sqrt L/\alpha_0^2,\quad
K_2=2\xi\kappa^2/\alpha_0^2.
$$

The derivative of (RF3) has the sign of

$$
K_1(b+z)-2D_0+\tfrac12K_3\sqrt z(3b+z)+2bK_2z>0,
$$

since already $K_1b>2D_0$. Thus $P$ increases in $x$.
The agreement lies below $G_c$ even at $x=2/\pi$. The decreasing
branch after agreement follows directly from
$\eta(b+G/s)-(2/s)(D_0-\xi x^2)<0$. All these comparisons are
included in Appendix A.

If $\varepsilon\ge2/5$, then
$x\le x_0:=2/\pi-2/5$. Define

$$
\Gamma=\frac{\kappa s}{2L},\qquad
j_0=\frac{2\alpha_0x_0}
 {1+\sqrt{1+4\Gamma\alpha_0x_0}},\qquad z_0=j_0^2/(2L).
$$

Equation (RF2) holds with $x=x_0,z=z_0$. The explicit rational recipe and table in Appendix A give

$$
P(x_0)<1.875933<1.875962<C_7.
\tag{RF4}
$$

## Remaining oscillations

The outer-range proposition already excludes $G\ge9/1000$.
For $G_c\le G<9/1000$, keep the invisible energy $E$ in the
area bound. Completing a square in $\sqrt{1/2-E}$ gives the globally
valid estimate

$$
\begin{aligned}
\delta
&\le c_0+\xi x^2+\frac{\pi E}{448}
 +\frac{\pi G}{4}\sqrt{(2-s)(1/2-E)}\\
&\le c_0+\xi x^2+\frac\pi{896}+7\pi(2-s)G^2.
\end{aligned}
\tag{RF5}
$$

This step discards the upper restriction $E\le E_*$, so no endpoint
condition on the maximizing $E$ is needed. Hence, for $x\le x_0$,

$$
R_{\mathrm{rt}}(K)
\le\frac{(\beta-G_c)^2}
 {2[\pi/4-c_0-\xi x_0^2-\pi/896-7\pi(2-s)(9/1000)^2]}
<1.867<C_7.
\tag{RF6}
$$

Equations (RF4) and (RF6) prove the proposition. Its proof requires only
the previously proved Fourier and aspect-descent estimates plus a fixed
number of exact scalar comparisons; no parameter grid is used.




---

# Global exclusion by convexity and positive polynomials

Sections G1–G9 below give the current global proof. References to Sections
1–9 within this part refer to the corresponding G sections.

## G1. Exact constants and notation

Normalize the width to one. For the support function h, put r=h+h″−1/2 and use the real-harmonic complex normalization

$$
r_n=\frac1\pi\int_0^{2\pi}r(\theta)e^{-in\theta}\,d\theta,\qquad
q_n=|r_n|^2.
$$

The curvature bound is |r|≤1/2; only odd harmonics occur and r₁=0. Write

$$
\delta=\frac\pi4-A(K)=\frac\pi2\sum_{\substack{n\ge3\\n\ {\rm odd}}}\frac{q_n}{n^2-1},
\qquad \sum q_n\le\frac12.
$$

Rotate to make r₇ real and nonpositive, and set

$$
M_0=\frac2\pi,\qquad x=|r_7|,\qquad \varepsilon=M_0-x.
$$

For the reference regular Reuleaux heptagon, put

$$
p=\frac\pi7,\quad L=\frac p2,\quad
a_7=4\sin^2L,\quad d=2\sin L\sin2p,\quad e=2\sin L\cos2p.
$$

Let z be the unique root in (1.11,1.13) of

$$
z+\frac{z^2-1}{\sqrt{1+z^2}}-
\frac{z^2-a_7}{\sqrt{z^2-2dz+a_7}}=0.
$$

Define

$$
\begin{gathered}
\alpha=\arctan z,\quad c_\alpha=\cos\alpha,\quad s_\alpha=\sin\alpha,\quad
S=\sin2\alpha,\\
A=\frac{\pi-7\tan L}{2},\qquad
H=\frac{\sqrt{1+z^2}+z-\sqrt{z^2-2dz+a_7}}{\sqrt{1+z^2}},\\
C_7=\frac{H^2}{AS},\quad
B=\frac{1+c_\alpha+s_\alpha}{2},\quad M_7=B-H,\quad
\delta_7=\frac\pi4-A.
\end{gathered}
$$

The exact heptagon calculation above proves that H²/S is its actual minimum right-triangle area. In particular it supplies attainment, rather than just a selected containing triangle.

The constants used throughout this companion are

$$
\begin{gathered}
s=\sqrt2,\quad \beta=1+\frac1s,\quad
E_*=\frac{2+s}{8},\quad
k=\frac{4(s-1)}{\pi s},\quad
\eta=\frac{\pi(s-1)}8,\quad
\kappa=\frac{81\pi}{14000},\\
\lambda=\frac{2A}{H},\quad \mu=\frac{A}{H^2},\quad
a=\sqrt{\frac2S},\quad g_0=\beta-aH.
\end{gathered}
$$

## G2. Comparison triangles and analytic inputs

Let G be the isosceles-leg oscillation norm. Let M be the larger centered-numerator norm of the two full orientation families with acute angles α and π/2−α. Their best triangle areas are

$$
\frac{(\beta-G)^2}{2},\qquad \frac{(B-M)^2}{S}.
$$

Consequently a potential competitor with right-triangle ratio at least C₇ must satisfy

$$
\delta\ge L_{\rm iso}(G):=\frac\pi4-\frac{(\beta-G)^2}{2C_7},
\qquad
\delta\ge L_{\rm rt}(M):=\frac\pi4-\frac{(B-M)^2}{C_7S}.
\tag{1}
$$

Let m̄ be the mean of the fourteen sampled reference-active oscillations. The active-average estimate gives m̄ ≥ M₇−κε. Define γ=M−m̄ using the full reflected-family norm M, and set

$$
\Gamma=M-M_7+\kappa\varepsilon.
$$

Then 0≤γ≤Γ. In terms of Γ, the second required deficit is exactly

$$
L_{\rm rt}
=\delta_7+\lambda(\Gamma-\kappa\varepsilon)
-\mu(\Gamma-\kappa\varepsilon)^2.
\tag{2}
$$

The upper active-average slope κ follows by checking the four natural pieces of the heptagon Green kernel; it does not use a parameter grid.

The preceding sections establish three analytic inputs:

- If ε≤1/160, full-body local rigidity proves the sharp theorem, with equality only for the reference heptagon.

- Every potential competitor has G<9/1000 and M<9/1000.

- If ε≥2/5, the existing aspect-descent argument gives a ratio below 1.875933<C₇.

The first result treats arbitrary measurable curvature densities. The second follows from δ≤π/192+(3π/2)G² and the two comparison families. The third uses the explicit Fourier deficit and aspect-descent estimates, followed by one-variable monotonicity. These parts were analytic already; this companion replaces the intervening global exclusion and every residual mesh used by the replacement.

For later use the eight-point Fourier projection gives, with I={n≥3:n≡1 or 7 mod 8},

$$
E_I:=\sum_{n\in I}q_n\le E_*,
\quad
|r_n|\le k(n^2-1)G\quad(n\equiv3,5\pmod8),
\tag{3}
$$

$$
\delta_V\le\frac{\pi G}{4}\sqrt{(2-s)(1/2-E_I)}.
\tag{4}
$$

These are the elementary octagonal projection, coefficient, and Cauchy–Schwarz inequalities proved in the earlier analytic sections. No sharp rotor minimum is needed in the new global argument.

## Positive moments

Relative to the phase-aligned heptagon write

$$
r-r^{(7)}=\operatorname{sign}(\cos7\theta)\,v,\qquad0\le v\le1.
$$

The positive measure v|cos7θ|dθ has mass πε. Its Fourier coefficients obey

$$
a_0=\varepsilon,\quad
2a_2=r_9+\overline{r_5},\quad
2a_4=r_{11}+\overline{r_3},\quad
2a_8=r_{15}.
$$

The three-vector Gram inequality for 1 and the two opposite second harmonics gives

$$
\bigl(|r_9|-|r_5|\bigr)^2
\le2\varepsilon^2+\varepsilon(|r_3|+|r_{11}|),
\qquad |r_{15}|\le2\varepsilon.
\tag{5}
$$

The same positive moments give the alias bounds used below.

## Four curvature recovery inequalities

The finite polynomial proof in Section 7 establishes

$$
\begin{aligned}
|r_3|&\le\varepsilon/20+13\Gamma,&
|r_5|&\le3\varepsilon/25+31\Gamma,\\
|r_9|&\le6\varepsilon/5+300\Gamma,&
|r_{11}|&\le11\varepsilon/10+230\Gamma.
\end{aligned}
\tag{6}
$$

These replace the former residual-domain interval checks. They hold globally, without a smallness assumption.

## G3. The near global range

We exclude

$$
\frac1{160}\le\varepsilon\le\frac3{40}
$$

by Parseval and two convexity arguments.

Put b₁=0, b₃=ε/20+13Γ and b₅=3ε/25+31Γ. For an odd n not divisible by 7, write n=m+14j with m in {±1,±3,±5}; take

$$
b_n=b_{|m|}+2j\varepsilon.
$$

Improve the two bounds by

$$
b_9\leftarrow\min(b_9,6\varepsilon/5+300\Gamma),\qquad
b_{11}\leftarrow\min(b_{11},11\varepsilon/10+230\Gamma).
$$

Set b₇=M₀−ε. For odd multiples 7j with j≥3, use

$$
b_{7j}=M_0/j+(j-2)\varepsilon.
$$

This last branch is used only when ε≤M₀/j; that condition holds for every multiple retained in the two cutoffs below. The globally valid source inequality is

$$
|r_{7j}|\le |M_0/j-\varepsilon|+(j-1)\varepsilon.
$$

For an odd cutoff N, Parseval gives the exact tail relaxation

$$
\delta\le D_N:=
\frac{\pi}{4(N^2-1)}
+\frac\pi2\sum_{\substack{3\le n<N\\n\ {\rm odd}}}
\left(\frac1{n^2-1}-\frac1{N^2-1}\right)b_n^2.
\tag{7}
$$

This bounds the entire infinite tail; it makes no finite-Fourier-support assumption.

Set t=Γ/ε. The two changes of active cap occur at

$$
t_9=\frac{23}{6725},\qquad t_{11}=\frac{19}{4340}.
$$

For t≤t₁₁, D_N−L_rt is separately convex in ε and t on each strip [0,t₉] and [t₉,t₁₁]. Indeed every amplitude is affine in ε when t is fixed, and affine in t when ε is fixed; all squared-amplitude weights in (7) are positive. The negative of (2) is also a positive quadratic plus affine terms. It therefore suffices to check ε at the two endpoints and t at 0,t₉,t₁₁.

Use N=37 for [1/160,1/20], and N=21 for [1/20,3/40]. The following integers divided by 10⁹ are strict upper bounds for D_N−L_rt.

| N | ε | t=0 | t=t₉ | t=t₁₁ |
|---:|---:|---:|---:|---:|
| 37 | 1/160 | −58853 | −82401 | −89490 |
| 37 | 1/20 | −102927 | −69462 | −91751 |
| 21 | 1/20 | −255016 | −267599 | −299055 |
| 21 | 3/40 | −242826 | −106081 | −130631 |

Here is a fully rational specification of those twelve checks. Put

$$
P_-=\frac{31415926}{10^7},\quad P_+=\frac{31415927}{10^7},
\quad m_+=\frac{3183099}{5000000},
$$

$$
A_+=\frac{3859721}{5000000},\quad
H_-=\frac{1499541}{1250000},\quad
\kappa_+=\frac{81P_+}{14000}.
$$

In (7), replace π and M₀ by P₊ and m₊. Add the following rational upper bound for −L_rt:

$$
-\frac{P_-}{4}+A_+
+\frac{2A_+}{H_-}\varepsilon(\kappa_+-t)
+\frac{A_+}{H_-^2}\varepsilon^2(\kappa_+-t)^2.
\tag{8}
$$

In the checked strips t<κ, so the stated replacement directions are valid. Direct substitution produces the printed negative upper bounds.

For t≥t₁₁ the direct ninth and eleventh caps are redundant: all non-seventh amplitudes have Γ-slopes 0,13, or 31. Since M<.009 and M₇>.006372,

$$
0\le\Gamma<\frac{657}{250000}+\kappa\varepsilon.
$$

The derivative of (7) is increasing in the relevant nonnegative variables. Its endpoint bounds, obtained from the same rational constants, are

$$
\partial_\Gamma D_{37}
\le\frac{159512057314687345777838867}
{143256960000000000000000000}<\frac{28}{25},
$$

$$
\partial_\Gamma D_{21}
\le\frac{9669278151189722746207}
{8448000000000000000000}<\frac{23}{20}.
$$

On the whole range, A>.7719441 and H<1.1996330 give

$$
\partial_\Gamma L_{\rm rt}
=\lambda-2\mu(\Gamma-\kappa\varepsilon)>\frac{32}{25}.
$$

Thus D_N−L_rt strictly decreases beyond t₁₁. The twelve checks cover that part as well, proving the near global exclusion.

## G4. The middle range

We now exclude

$$
l=\frac3{40}\le\varepsilon\le u=\frac16.
$$

## Three affine bounds for the ninth harmonic

The elementary identity

$$
\left(\frac32\varepsilon+\frac U4\right)^2
-(2\varepsilon^2+\varepsilon U)=\frac{(U-2\varepsilon)^2}{16}
$$

and (3), (5), (6) imply

$$
|r_9|\le y:=\min(Y_1,Y_2,Y_3),
$$

$$
\begin{aligned}
Y_1&=\frac65\varepsilon+300\Gamma,\\
Y_2&=\frac{653}{400}\varepsilon+\frac{137}{4}\Gamma+30kG,\\
Y_3&=\frac32\varepsilon+56kG.
\end{aligned}
\tag{9}
$$

For Y₂ use the mixed bounds for r₃,r₅ and the visible bound for r₁₁. For Y₃ use all three visible bounds. The coefficient 653/400 is exactly 3/2+3/25+(1/20)/4.

## Retaining one extra invisible harmonic

Retain degrees 7,9,15 separately. All other invisible degrees have n²−1≥288. Since |r₁₅|≤2ε, (4) gives

$$
\delta\le D_{\rm lo}
=\frac{\pi E_*}{576}+\frac{5\pi x^2}{576}
+\frac{13\pi y^2}{2880}+\frac{\pi\varepsilon^2}{504}
+\eta G
\quad\left(G\le\frac{s}{288}\right),
\tag{10}
$$

and

$$
\delta\le D_{\rm hi}
=\frac{\pi}{1152}+\frac{5\pi x^2}{576}
+\frac{13\pi y^2}{2880}+\frac{\pi\varepsilon^2}{504}
+9\pi(2-s)G^2
\quad\left(G\ge\frac{s}{288}\right).
\tag{11}
$$

For (10), the expression depending on E_I is increasing up to E_* on the stated range. For (11), maximize it after discarding the upper restriction E_I≤E_* and completing a square in √(1/2−E_I). The two envelopes agree at G=s/288.

## Eliminating G exactly

For fixed ε and Γ, both envelopes are nondecreasing in G. On each affine-cap piece their G-derivatives are below .56, whereas

$$
\partial_G L_{\rm iso}=\frac{\beta-G}{C_7}>.9
\qquad(0\le G\le.009).
$$

For example y≤1/4+56(.373)(.009)=.437992 and y_G≤56k<20.888 give the asserted derivative bounds directly. Kinks cause no problem because the bounds are continuous and the derivative statements hold on every piece.

The two required deficits in (1) agree at

$$
G_{\rm bal}=\beta-a(B-M)
=g_0-a\kappa\varepsilon+a\Gamma.
\tag{12}
$$

This lies strictly between 0 and .009 throughout

$$
l\le\varepsilon\le u,\qquad
0\le\Gamma\le\Gamma_{\max}(\varepsilon)
:=.009-M_7+\kappa\varepsilon.
$$

Below the balance point the larger required deficit is L_rt and D increases. Above it the larger required deficit is L_iso and D−L_iso decreases. The largest possible comparison gap therefore occurs at (12).

## Four convex polygons

Substitute (12) in (9)–(11). On any region where one Yᵢ is minimal and the low/high envelope is fixed, D−L_rt is a convex quadratic in (ε,Γ): every quadratic term is a positive multiple of the square of an affine function. The regions are polygons because all their boundaries are affine.

The cap-intersection lines are

$$
\begin{aligned}
B_{12}(\varepsilon)&=
\frac{(173/400-30ka\kappa)\varepsilon+30kg_0}
{1063/4-30ka},\\
B_{13}(\varepsilon)&=
\frac{(3/10-56ka\kappa)\varepsilon+56kg_0}
{300-56ka},\\
B_{23}(\varepsilon)&=
\frac{(-53/400-26ka\kappa)\varepsilon+26kg_0}
{137/4-26ka}.
\end{aligned}
\tag{13}
$$

Let ε₀ be the intersection B₁₂=B₁₃; all three cap lines meet there. Set

$$
\Gamma_c(\varepsilon)=\frac{s/288-g_0+a\kappa\varepsilon}{a}.
$$

Define ten exact vertices:

| Vertex | ε coordinate | Γ coordinate |
|---|---|---|
| A₀ | l | 0 |
| B₀ | u | 0 |
| C₀ | l | B₁₂(l) |
| D₀ | ε₀ | B₁₂(ε₀) |
| E₀ | u | B₁₃(u) |
| F₀ | l | B₂₃(l) |
| G₀ | l | Γ_c(l) |
| H₀ | u | Γ_c(u) |
| I₀ | l | Γ_max(l) |
| J₀ | u | Γ_max(u) |

The four polygons, with vertices in boundary order, are:

| Active branch | Polygon |
|---|---|
| Y₁, low envelope | A₀ B₀ E₀ D₀ C₀ |
| Y₂, low envelope | F₀ C₀ D₀ |
| Y₃, low envelope | E₀ H₀ G₀ F₀ D₀ |
| Y₃, high envelope | H₀ J₀ I₀ G₀ |

The ordering facts are l<ε₀<u; on the left edge 0<C₀<F₀<G₀<I₀ in the Γ coordinate; on the right edge 0<E₀<H₀<J₀; and D₀ lies below Γ_c. Section 6 prints outward coordinate bounds verifying these facts. Thus these polygons cover the entire parameter trapezoid, including boundaries. This is a subdivision determined by three affine cap intersections and one analytic threshold, not an adaptive parameter grid.

A convex function on a polygon is bounded above by its largest vertex value. The following integers divided by 10¹⁰ are upper bounds for D−L_rt at the exact vertices.

| Vertex | Upper numerator |
|---|---:|
| A₀ | −779535 |
| B₀ | −3025009 |
| C₀ | −600865 |
| D₀ | −1351104 |
| E₀ | −499792 |
| F₀ | −6934506 |
| G₀ | −7162019 |
| H₀ | −20501284 |
| I₀ | −28516263 |
| J₀ | −38533167 |

Every gap is less than −1/25000. Equations (1), (10), and (11) are therefore incompatible throughout the middle range.

## G5. The farther range

We exclude 1/6≤ε≤2/5 with a single convex one-variable polynomial.

From (3) and (5),

$$
|r_9|\le24kG+\sqrt{2\varepsilon(\varepsilon+64kG)}
\le s\varepsilon+KG,\qquad
K=\frac{80s-32}{\pi}.
\tag{14}
$$

The second bound follows by the tangent inequality for the square root. Retaining only degrees 7 and 9 separately, the remaining invisible denominators are at least 224. Hence

$$
D_s=\frac{\pi E_*}{448}+\frac{11\pi x^2}{1344}
+\frac{9\pi(s\varepsilon+KG)^2}{2240}+\eta G
\quad\left(G\le G_c:=\frac1{112s}\right)
\tag{15}
$$

bounds δ. For G≥G_c use

$$
D_g=\frac{\pi}{896}+\frac{11\pi x^2}{1344}
+\frac{9\pi(s\varepsilon+KG)^2}{2240}+7\pi(2-s)G^2.
\tag{16}
$$

The same square-completion argument proves (16), and the envelopes agree at G_c.

For the aspect-descent estimate put

$$
b=\frac{1+s}{2},\quad L_0=b+1,\quad
m=\frac{38\sqrt{95}-185}{105},\quad
\alpha_0=\frac{\pi}{12m},\quad
\kappa_0=\frac{110}{7m}(1-1/s).
$$

The analytic descent lemma says that some containing right triangle has square-root area at most

$$
b-\max\left\{\frac Gs,
\frac{[\alpha_0x-\kappa_0G]_+^2}{2L_0}\right\}.
\tag{17}
$$

Set

$$
G_0=\frac{x^2}{160}.
$$

On this ε range G₀<G_c and

$$
\alpha_0>
\sqrt{\frac{2L_0}{160s}}+\frac{\kappa_0x}{160}.
$$

Indeed α₀>.14828 while the right side is below .147332. Thus when G≤G₀, (17) guarantees square-root area at most b−G₀/s.

For G≥G₀, compare (15)–(16) with the isosceles required deficit using the rational constant

$$
C_0=\frac{937981}{500000}=1.875962<C_7.
$$

The deficit difference decreases with G: D_s′<.684 and D_g′<.753, while the required-deficit derivative exceeds .905. Therefore the worst comparison is at G₀, for both G≤G₀ and G≥G₀.

Put

$$
d_*=\frac K{160},\quad a_7'=\frac{11\pi}{1344},\quad
a_9'=\frac{9\pi}{2240}.
$$

The final comparison gap is

$$
\begin{aligned}
F(\varepsilon)
={}&\frac{\pi E_*}{448}-\frac\pi4+\frac{b^2}{C_0}\\
&+\left(a_7'+\frac{\eta}{160}-\frac{2b}{160sC_0}\right)x^2
+\frac{x^4}{51200C_0}
+a_9'(s\varepsilon+d_*x^2)^2.
\end{aligned}
\tag{18}
$$

The x² coefficient exceeds .021. Every nonconstant term in (18) is convex in ε: x is affine, x⁴ is convex, and the nonnegative convex quadratic sε+d_*x² remains convex after squaring. Hence F is convex and its endpoint values suffice.

Using only

$$
3.141592<\pi<3.141593,\quad
1.414213<s<1.414214,\quad
9.746794<\sqrt{95}<9.746795
$$

gives the rational enclosures

$$
F(1/6)\in[-.000103653,-.000102747],\qquad
F(2/5)\in[-.000333334,-.000332428].
$$

Both are strictly negative. This proves a ratio below C₀, excluding the whole farther range.

## G6. Arithmetic data for the ten middle vertices

All decimal endpoints in this section are exact rationals. The following enclosures follow from the exact heptagon formulas, the root bracket in Section 7, alternating sine/cosine bounds, and square comparisons.

| Constant | Lower endpoint | Upper endpoint |
|---|---:|---:|
| π | 3.14159265358979 | 3.14159265358980 |
| √2 | 1.41421356237309 | 1.41421356237310 |
| A | .771944166429 | .771944166430 |
| H | 1.199632892945 | 1.199632892946 |
| M₇ | .006372068031 | .006372068032 |
| S | .993772019696 | .993772019697 |
| a=√(2/S) | 1.418638087127 | 1.418638087130 |

The last interval is verified by squaring against the interval for 2/S. Compute M₀,k,β,E_*,η,κ and the vertex formulas by outward rational arithmetic. For example π can be bounded using Machin's identity

$$
\pi=16\arctan(1/5)-4\arctan(1/239)
$$

and the alternating arctangent series; square-root bounds reduce to integer squaring.

The following integer intervals, multiplied by 10⁻¹², enclose the Γ coordinates of the actual vertices. Their ε coordinates are exactly l or u as defined above, except

$$
\varepsilon_0\in[117137283545,117137283967]\,10^{-12}.
$$

| Vertex | Lower Γ numerator | Upper Γ numerator |
|---|---:|---:|
| A₀ | 0 | 0 |
| B₀ | 0 | 0 |
| C₀ | 278813351 | 278813352 |
| D₀ | 303099193 | 303099195 |
| E₀ | 259408640 | 259408641 |
| F₀ | 1089552656 | 1089552659 |
| G₀ | 1115520981 | 1115520985 |
| H₀ | 2781687085 | 2781687089 |
| I₀ | 3991158780 | 3991158782 |
| J₀ | 5657324883 | 5657324885 |

For the balanced G coordinate, the corresponding integer intervals scaled by 10⁻¹² are:

| Vertex | Lower G numerator | Upper G numerator |
|---|---:|---:|
| A₀ | 3327943202 | 3327943208 |
| B₀ | 964256507 | 964256513 |
| C₀ | 3723478441 | 3723478447 |
| D₀ | 2671393035 | 2671393053 |
| E₀ | 1332263484 | 1332263491 |
| F₀ | 4873624098 | 4873624107 |
| G₀ and H₀ | 4910463753 | 4910463764 |
| I₀ and J₀ | 8989953059 | 8989953067 |

These are enclosures of symbolically defined intersections, not rounded points substituted for the vertices. In particular F₀ lies strictly below the envelope-change line, and D₀ lies below it as well. Substitution into (10)–(13) and (2) gives the ten gap bounds printed in Section 4.

## G7. Polynomial proof of the four recovery inequalities

This section replaces the former residual meshes completely. There are four natural intervals for each of the four harmonics.

## The finite interpolation formula

Use the root enclosure

$$
1.11839772805040713<z<1.11839772805040714.
$$

It follows from the defining equation and the monotonicity established in the analytic heptagon calculation; its endpoint signs are verified by square comparisons. Let

$$
t=\arctan\frac{e}{z-d},\qquad
a_1=t+\alpha-5L,\quad a_2=p-t,\quad a_3=t-L,
$$

so 0<a₁<a₂<a₃<L. For n in {3,5,9,11}, define

$$
A_n^B=\frac{p\sin p}{2(\cos p-\cos np)},\qquad
B_n^B=-\frac p2+i\frac{p\sin np}{2(\cos p-\cos np)},
$$

$$
F_n(v)=A_n^B\cos v+B_n^B\sin v,\qquad
F_n(v+jp)=e^{injp}F_n(v).
$$

The Bloch function also has the absolutely convergent Fourier representation

$$
F_n(v)=\sum_{j\in\mathbb Z}\frac{e^{i(n+14j)v}}{(n+14j)^2-1}.
$$

Let (t₊,α₊)=(t,α) and (t₋,α₋)=(L−t,π/2−α). The two projected triangle kernels are

$$
S_n^\pm(\theta)=
-F_n(t_\pm+\alpha_\pm-\theta)
+\cos\alpha_\pm F_n(t_\pm-\theta)
+\sin\alpha_\pm F_n(t_\pm+\pi/2-\theta).
$$

Define

$$
\mathcal A_n^\pm=S_n^\pm(L)e^{inL}.
$$

The normalized kernels interpolate e^(−inθ) at every switch. The normalized mixed residual is

$$
\zeta\,\frac{S_n^+(\theta)}{\mathcal A_n^+}
+(1-\zeta)\,\frac{S_n^-(\theta)}{\mathcal A_n^-}
-e^{-in\theta}.
$$

The sampled real Fourier coefficients of the active arrays satisfy

$$
d_n^\pm=\frac1\pi\int_0^{2\pi}
(r-r^{(7)})(\theta)S_n^\pm(\theta)\,d\theta.
$$

This identity follows directly by projecting the seven rotated triangle functionals onto their n-th discrete Fourier class. The Bloch rule verifies the interpolation and the four-piece formula below.

Put

$$
\begin{aligned}
S_0&=-e^{2inp}F_n(a_1)+c_\alpha F_n(a_3)
+s_\alpha e^{3inp}F_n(t),\\
S_1&=e^{2inp}F_n'(a_1)-c_\alpha F_n'(a_3)
-s_\alpha e^{3inp}F_n'(t),\\
B_n^R&=S_1/S_0,\quad
J_\ell=-s_\alpha p e^{4inp}/S_0,\quad
J_3=p e^{2inp}/S_0,\quad J_t=-c_\alpha p/S_0.
\end{aligned}
$$

Choose the following complex mixes and target residual constants.

| n | b in ζ=1/2+ib | Target a_n | Desired Γ coefficient |
|---:|---:|---:|---:|
| 3 | −13/20 | 1/20 | 13 |
| 5 | 7/20 | 3/25 | 31 |
| 9 | −23/4 | 6/5 | 300 |
| 11 | −14 | 11/10 | 230 |

Set

$$
\beta_n=\operatorname{Im}B_n^R+2b\operatorname{Re}B_n^R,\qquad
Q_1=\zeta J_3,\quad Q_2=\overline{\zeta J_\ell},\quad Q_3=\zeta J_t.
$$

Start with C₀=1 and D₀=iβ_n exactly. Recursively define

$$
C_j=C_{j-1}-Q_j\sin a_j,\qquad
D_j=D_{j-1}+Q_j\cos a_j\quad(j=1,2,3).
\tag{19}
$$

On the j-th natural piece, the mixed normalized residual, up to a unit complex factor, is

$$
R_n(u)=C_j\cos u+D_j\sin u-e^{-inu}.
\tag{20}
$$

Its modulus is even in u. Thus the four positive-u pieces suffice.

The pointwise inequality to prove is

$$
|R_n(u)|\le a_n\sin(7|u|).
\tag{21}
$$

The interpolation matches the target harmonic at every reference switch. Integrating (21) against the nonnegative curvature discrepancy gives the error a_n ε. The two seven-point active arrays give the remaining spread term

$$
|r_n|\le a_n\varepsilon+
\frac{4|\zeta|}{|\mathcal A_n|}\gamma,
\qquad \mathcal A_n=S_0e^{inL}.
\tag{22}
$$

Since γ≤Γ, (22) yields (6) after the multiplier checks below.

## Exact reduction to degree fourteen

Set T=tan u and define the integer polynomials

$$
U_n(T)+iV_n(T)=(1+iT)^n.
$$

For fixed C=C_j,D=D_j form

$$
\begin{aligned}
P_n(T)={}&a_n^2V_7(T)^2-(1+T^2)^7\\
&-\bigl(|C|^2+2\operatorname{Re}(C\overline D)T+|D|^2T^2\bigr)(1+T^2)^6\\
&+2\operatorname{Re}\bigl[(C+DT)(U_n+iV_n)\bigr]
(1+T^2)^{(13-n)/2}.
\end{aligned}
\tag{23}
$$

This polynomial has degree at most 14, and direct multiplication gives

$$
P_n(T)=(1+T^2)^7
\bigl(a_n^2\sin^2(7u)-|R_n(u)|^2\bigr).
$$

On the central piece C=1 and Re D=0 exactly, so P_n has the exact factor T². Use P_n/T² there, of degree at most 12.

For a polynomial P(T)=Σp_iT^i on a rational interval [A,B], define

$$
\mathcal B_k=
\sum_{j=0}^k\frac{\binom{k}{j}}{\binom{d}{j}}(B-A)^j
\sum_{i=j}^d p_i\binom{i}{j}A^{i-j},
\quad0\le k\le d.
\tag{24}
$$

Equivalently, substituting T=(A+By)/(1+y) gives

$$
(1+y)^dP\left(\frac{A+By}{1+y}\right)
=\sum_{k=0}^d\binom dk\mathcal B_k y^k.
$$

Thus positive numbers in (24) give an explicit positive-power expansion on the entire interval. No mesh or subdivision is involved.

## G8. Printed positive-polynomial certificates

The following outward rational intervals contain the four natural T intervals:

$$
\begin{aligned}
I_0&=[0,.065014390483],\\
I_1&=[.065014390482,.103475816904],\\
I_2&=[.103475816903,.121888923891],\\
I_3&=[.121888923890,.228243474391].
\end{aligned}
\tag{25}
$$

Their overlap only accommodates the exact irrational knot locations.

In the following table every real and imaginary component of the true C,D differs from its printed rational center by at most 10⁻⁸. In the j=0 rows impose C=1 and Re D=0 exactly; only Im D has an error interval. Formula (19), the root bracket, and alternating sine/cosine polynomials establish the enclosures.

| n | j | Re C | Im C | Re D | Im D |
|---:|---:|---:|---:|---:|---:|
| 3 | 0 | 1 | 0 | 0 | −3.16884452 |
| 3 | 1 | 1.05178119 | −.07723765 | −.79645739 | −1.98083600 |
| 3 | 2 | 1.06732260 | .03163279 | −.94665097 | −3.03297012 |
| 3 | 3 | 1.16697447 | −.02694318 | −1.76421399 | −2.55240172 |
| 5 | 0 | 1 | 0 | 0 | −4.92072228 |
| 5 | 1 | 1.20062361 | .09507992 | −3.08583395 | −6.38316657 |
| 5 | 2 | 1.14379322 | −.16126215 | −2.53661965 | −3.90585270 |
| 5 | 3 | 1.31451639 | −.37810013 | −3.93726514 | −2.12687258 |
| 9 | 0 | 1 | 0 | 0 | −15.52843993 |
| 9 | 1 | 1.52938290 | −2.03168345 | −8.14254954 | 15.72131008 |
| 9 | 2 | −.67384498 | −.88663144 | 13.14965125 | 4.65542008 |
| 9 | 3 | 1.93480926 | −.80705197 | −8.25224611 | 4.00253493 |
| 11 | 0 | 1 | 0 | 0 | −16.00768964 |
| 11 | 1 | 1.15985462 | −1.58044673 | −2.45875755 | 8.30149364 |
| 11 | 2 | 2.14116992 | .02155201 | −11.94228061 | −7.18037248 |
| 11 | 3 | 1.46778679 | −1.83472650 | −6.41771686 | 8.04889076 |

Apply the explicit finite sum (24) to the rational-center polynomial (23), dividing by T² only on I₀. Every normalized positive-power coefficient exceeds the corresponding rational entry:

| n | I₀, degree 12 | I₁, degree 14 | I₂, degree 14 | I₃, degree 14 |
|---:|---:|---:|---:|---:|
| 3 | .0132 | .000055 | .000422 | .000414 |
| 5 | .0640 | .000269 | .001533 | .004584 |
| 9 | 10.449 | .04416 | .30300 | .27060 |
| 11 | 6.668 | .02818 | .28483 | .28232 |

This is a rational algebra table: its entries follow by the binomial formula (24) from the printed centers and intervals. It supplies positive expansions, not sampled function values.

## A uniform perturbation estimate

It remains to transfer positivity from the centers to the exact coefficients. Let δ₀=10⁻⁸ and let b≤.229 be the upper interval endpoint. On a noncentral piece,

$$
e_0=2\delta_0(1+b)<2.5\cdot10^{-8},\qquad
F=|C|_1+b|D|_1<10.
$$

The weighted coefficient norm Σ|Δp_i|b^i bounds the change of every number (24), because each normalized positive-power coefficient of T^i lies between 0 and b^i. From (23), the change is at most

$$
(2Fe_0+e_0^2)(1+b^2)^6
+2e_0(1+b)^n(1+b^2)^{(13-n)/2}
<1.4\cdot10^{-6}.
\tag{26}
$$

The rational comparisons 1.229¹¹<10 and 1.052441⁶<1.4 suffice.

On the central piece, preserve C=1 and D=iβ exactly except for |Δβ|≤δ₀. After dividing by T², the error polynomial is

$$
-(2\beta\Delta\beta+\Delta\beta^2)(1+T^2)^6
-2\Delta\beta\,\frac{V_n(T)}T(1+T^2)^{(13-n)/2}.
$$

Here b<.066, |β|<17 and n≤11. The same coefficient-norm argument, using 1.066¹⁰<2, bounds every coefficient change by 10⁻⁶. All entries in the table remain strictly positive. Equation (21) follows, including its zero endpoint by continuity.

## The four spread coefficients

Finite endpoint estimates give

$$
|\mathcal A_3|>.256,\qquad |\mathcal A_5|>.08.
$$

For example Re S₀,₃>.238 and Im S₀,₃<−.096 give the first bound by squaring. Re S₀,₅>.00449 and Im S₀,₅>.07991 give the second. The Bloch identities give

$$
\mathcal A_9=-\overline{\mathcal A_5},\qquad
\mathcal A_{11}=-\overline{\mathcal A_3}.
$$

Finally the following are direct rational square comparisons:

$$
\begin{aligned}
16(.25+.65^2)&<13^2(.256)^2,\\
16(.25+.35^2)&<31^2(.08)^2,\\
16(.25+5.75^2)&<300^2(.08)^2,\\
16(.25+14^2)&<230^2(.256)^2.
\end{aligned}
$$

Combined with (22), these prove all four recovery inequalities (6).

## G9. Completion and equality

Every width-one constant-width body lies in one of the following ranges.

| Seventh-harmonic deficit ε | Argument |
|---|---|
| 0≤ε≤1/160 | Full-body local rigidity proved above |
| 1/160≤ε≤1/20 | Parseval cutoff N=37 and six endpoint checks |
| 1/20≤ε≤3/40 | Parseval cutoff N=21 and six endpoint checks |
| 3/40≤ε≤1/6 | Four convex polygons and ten vertex comparisons |
| 1/6≤ε≤2/5 | One convex polynomial and two endpoint comparisons |
| ε≥2/5 | Far-harmonic exclusion proved above |

The three new global arguments are strict. Therefore equality can occur only in the local-rigidity range, where the full-body local theorem above forces the regular Reuleaux heptagon. Its exact triangle calculation proves attainment. Rescaling the width gives the result up to similarity.

The global exclusion now uses twelve near-range, ten middle-range, and two farther-range arithmetic comparisons, together with the sixteen positive polynomial expansions on natural intervals. The former 190-box rational dual cover and the thousands of residual interval checks are no longer dependencies. All Fourier tails remain analytically bounded; arbitrary measurable curvatures are included.

The algebra and endpoint bounds were cross-checked with exact arithmetic during discovery. The proof itself is supplied by the displayed identities, monotonicity and convexity arguments, rational tables, and positive expansions. No checker output or unprovided computational certificate is invoked.

Research date: 12 December 2026.


---

# Appendix A. Explicit arithmetic and local analytic certificates

This appendix replaces every remaining local, proximity, and outer-range
reference to an executable scalar certificate. Every decimal below denotes
an exact rational. The finite arithmetic specification is part of the
written proof; no external script or parameter mesh is a premise.

The supporting curvature and measure arguments are summarized at the end.
This appendix makes no claim that those arguments have been formalized in Lean.

## A.1. Rational inputs and permitted operations

Start with

$$
\begin{aligned}
\pi&\in[3.14159265358979323846,\ 3.14159265358979323847],\\
\sqrt2&\in[1.41421356237309504880,\ 1.41421356237309504881],\\
z_*&\in[1.11839772805040713,\ 1.11839772805040714].
\end{aligned}
\tag{A.1}
$$

Here is a finite justification of the first two inputs. Put
$J_m(x)=\sum_{j=0}^m(-1)^jx^{2j+1}/(2j+1)$.
Machin's identity and alternating remainders give

$$
16J_{21}(1/5)-4J_{20}(1/239)<\pi
<16J_{20}(1/5)-4J_{21}(1/239).
$$

These finite rational bounds lie strictly inside the displayed decimal
interval. The two positive rational endpoints for $\sqrt2$ square,
respectively, below and above $2$.

For the defining left-hand side
$$
F(z)=z+\frac{z^2-1}{\sqrt{1+z^2}}
-\frac{z^2-a_7}{\sqrt{z^2-2dz+a_7}},
\quad a_7=4\sin^2 L,\quad d=2\sin L\sin2p,
$$
the operations specified below give
$$
F(1.11839772805040713)\in[-467337,-466494]\,10^{-23},
$$
$$
F(1.11839772805040714)\in[686060,686903]\,10^{-23}.
\tag{A.2}
$$
Together with the strict monotonicity on $(1.11,1.13)$ proved in the
exact heptagon calculation, these signs justify the third input.

Use ordinary interval addition and subtraction. Multiplication takes the
least and greatest of the four endpoint products. Division uses endpoint
reciprocals and multiplication; every denominator occurring below is
positive. For $[a,b]\subset[0,\infty)$, square-root endpoints are
obtained by squaring positive rationals.

For an entirely finite convention, after each operation round the lower
endpoint down and the upper endpoint up to multiples of $10^{-30}$.
With $Q=10^{30}$, this is
$$
[a,b]\longmapsto
[\lfloor Qa\rfloor/Q,\ \lceil Qb\rceil/Q].
$$
A square root uses the greatest integer $m$ with $m^2\le Q^2a$ as
its lower numerator and the least integer $m$ with $m^2\ge Q^2b$ as
its upper numerator. Thus the entire specification uses rational arithmetic
and integer-square comparisons.

For $0\le x\le1.4$, use the alternating bounds
$$
S_9(x)\le\sin x\le S_{10}(x),\qquad
C_9(x)\le\cos x\le C_{10}(x),
\tag{A.3}
$$
where
$$
S_m(x)=\sum_{j=0}^m\frac{(-1)^jx^{2j+1}}{(2j+1)!},\qquad
C_m(x)=\sum_{j=0}^m\frac{(-1)^jx^{2j}}{(2j)!}.
$$
Evaluate these finite polynomials by interval arithmetic. Complex quantities
use rectangular real/imaginary intervals and ordinary complex multiplication.
Long angles are generated by integer powers of $\cos L+i\sin L$, so no
large-angle Taylor bound is required.

Equations (A.1)--(A.3), the displayed formulas below, and the rounding
convention specify all the tables completely. Each asserted table
containment reduces to finite integer comparisons.

## A.2. Radical formulas for the active phases

Put $p=\pi/7$, $L=p/2$, $Z=\cos L+i\sin L$, and
$$
d=2\sin L\sin2p,\qquad e=2\sin L\cos2p.
$$
The unit complex numbers for the optimal right-triangle aspect and phase are
$$
U_\alpha=\frac{1+iz_*}{\sqrt{1+z_*^2}},\qquad
U_t=\frac{z_*-d+ie}{\sqrt{(z_*-d)^2+e^2}}.
\tag{A.4}
$$
Thus every sine and cosine needed for the local multiplier or calibration
is obtained from $Z,U_\alpha,U_t$ by multiplication and conjugation.
Angle brackets can be checked by comparing their positive tangent ratios
with (A.3) at the rational endpoints.

For the isosceles active phase, set
$$
a=2\cos L\sin(L/2),\qquad
b=\sqrt2-2\sin L\sin(L/2),\qquad
U_{\rm iso}=\frac{b+ia}{\sqrt{a^2+b^2}}.
\tag{A.5}
$$
No numerical inverse-trigonometric evaluation is needed.

Use
$$
A_7=\frac{\pi-7\tan L}{2},
\quad
G_7=
\frac{\sqrt{2+4\sin^2(L/2)-4\sqrt2\sin L\sin(L/2)}}{2\cos L}
-\frac1{\sqrt2},
$$
$$
H_{7,\rm iso}=\frac{1+1/\sqrt2-G_7}{\sqrt2},\qquad
H_{7,\rm rt}=
\frac{\sqrt{1+z_*^2}+z_*-\sqrt{z_*^2-2dz_*+4\sin^2L}}
{\sqrt{1+z_*^2}}.
\tag{A.6}
$$
The sharp reference ratios are
$C_{7,\rm iso}=H_{7,\rm iso}^2/A_7$ and
$C_{7,\rm rt}=H_{7,\rm rt}^2/(A_7\sin2\alpha)$.

For the arbitrary-right calibration let
$$
x_1=p-t,\quad x_2=t-L,\quad x_3=3p-t-\alpha,
$$
$$
\omega=
\frac{-\cos\alpha\sin x_2+\sin\alpha\sin x_1+
\sin(t+\alpha-5L)}{\cos L},
$$
$$
D=\frac{-\cos\alpha\cos x_1+\sin\alpha\cos x_2+\cos x_3}{\cos L}.
\tag{A.7}
$$
For the isosceles initial coefficient use
$$
A_{\rm iso}=
\frac{(2\cos(L/2)-\sqrt2)\sin(L-t_{\rm iso})}
{\sqrt2\cos L}=-W_{\rm iso}(0).
$$

The prescribed rational operations give:

| Quantity | Lower endpoint | Upper endpoint |
|---|---:|---:|
| $A_7$ | .7719441664293718 | .7719441664293719 |
| $G_7$ | .0015304867398707 | .0015304867398708 |
| $C_{7,\rm iso}$ | 1.88419747352583 | 1.88419747352584 |
| $H_{7,\rm rt}$ | 1.199632892945931 | 1.199632892945932 |
| $C_{7,\rm rt}$ | 1.875962169397620 | 1.875962169397621 |
| $\cos\alpha$ | .666546184060 | .666546184061 |
| $\sin\alpha$ | .745463737893 | .745463737894 |
| $\omega$ | .062525129776 | .062525129777 |
| $D$ | 1.091661689895 | 1.091661689896 |
| $A_7/(14H_{7,\rm rt})$ | .045963118679 | .045963118680 |
| $2A_7/H_{7,\rm rt}$ | 1.286967323034 | 1.286967323035 |
| $A_{\rm iso}$ | .027309268988 | .027309268989 |
| $H_{7,\rm iso}$ | 1.206024563634 | 1.206024563635 |
| $A_7/(14H_{7,\rm iso})$ | .045719524040 | .045719524041 |

In particular $C_{7,\rm iso}>1.884197$,
$C_{7,\rm rt}>1.875962$, and the scalar lower/upper bounds used in
both local theorems are justified.

## A.3. Four explicit inequalities prove the right-triangle calibration

Let $c=\cos\alpha$, $s=\sin\alpha$,
$c_*=A_7/(14H_{7,\rm rt})$, and
$$
W(u)=-cK_D(x_1,u)+sK_D(x_2,u)+K_D(x_3,u),
\qquad q=f_7-c_*W.
$$
The following loose bounds follow directly from (A.1)--(A.7):
$$
\begin{gathered}
.224<L<.225,\quad \tan L>.22824,\quad \tan(L/2)<.1127,\\
.10309<x_1<.10312,\quad .12128<x_2<.12131,\quad
.15945<x_3<.15950,\\
0<c<.668,\quad 0<\omega<.063,\quad D<1.1,\quad c_*<.046 .
\end{gathered}
\tag{A.8}
$$

The derivative jumps in the Green kernel give
$$
W(u)=\omega\cos u
+c\sin(u-x_1)\mathbf1_{u\ge x_1}
-s\sin(u-x_2)\mathbf1_{u\ge x_2}
-\sin(u-x_3)\mathbf1_{u\ge x_3}.
\tag{A.9}
$$
Hence $W<.063+.668(.225)<1/4$. Since $f_7\ge0$,
$q>-.012$, and on each natural piece
$q''=-q-\tfrac12<0$.
It is therefore enough to check the endpoints for
$q-(11/250)(L-u)$.

Write $d=L-u$. The exact formula
$$
\frac{f_7(u)}d
=\frac12\frac{\sin d}{d}
\left[\tan L-\tan(d/2)\right]
$$
and $d\le L<.225$ give $\sin d/d>.99$.

At $u=0$,
$$
\frac{q(0)}L>
\tfrac12(.99)(.22824-.1127)
-\frac{(.046)(.063)}{.224}
=.0442548>.044.
$$

At $u=x_1$, $d=x_2$, $W(x_1)=\omega\cos x_1$, and
$\tan(d/2)<.062$. Therefore
$$
\frac{q(x_1)}d>
\tfrac12(.99)(.22824-.062)
-\frac{(.046)(.063)}{.12128}>.058>.044.
$$

At $u=x_2$, $d=x_1$,
$W(x_2)=\omega\cos x_2+c\sin(x_2-x_1)$, and
$x_2-x_1<.01822$, $\tan(d/2)<.052$. Thus
$$
\frac{q(x_2)}d>
\tfrac12(.99)(.22824-.052)
-\frac{.046(.063+.668(.01822))}{.10309}>.053>.044.
$$

At $u=x_3$, $d<.066$, $W(x_3)=D\sin d$, and
$\tan(d/2)<.034$. Hence
$$
\frac{q(x_3)}d>
.99\left[\tfrac12(.22824-.034)-(.046)(1.1)\right]
=.0460548>.044.
$$
At $L$, both sides vanish. Piecewise concavity proves RT5 on its
entire domain:
$$
q(u)\ge\frac{11}{250}(L-u).
$$
The four narrow scripted endpoint intervals in the earlier draft are
unnecessary.

### The isosceles calibration

The dihedral formulas give
$$
.158<t_{\rm iso}<.160,\quad .046<x_1<.047,\quad
.177<x_2<.179,\quad W_{\rm iso}(0)<-.027,
$$
$$
W_{\rm iso}(u)=(1+w)\sin(L-u)\quad(u\ge x_2),\qquad
0<w=\sqrt2G_7<.003 .
$$
On each natural piece, the Wronskian identity makes
$W_{\rm iso}/\sin(L-u)$ monotone. Its absolute value is therefore
bounded by endpoint values. At $0,x_1,t_{\rm iso}$ the bounds are
$<.2,<.25,<6/7$, respectively; at $x_2,L$ the ratio is
$1+w<1.003$. Consequently
$$
|W_{\rm iso}(u)|\le1.01\sin(L-u)\le1.01(L-u).
$$
The analogous ratio with $\cos u$ gives
$W_{\rm iso}(t_{\rm iso})<.054$.

Set $c_{\rm iso}=A_7/(14H_{7,\rm iso})<13/280$.
At $0,x_1$, $W_{\rm iso}<0$ and $f_7/(L-u)>.055$.
At $t_{\rm iso}$, the needed lower bound follows from
$$
.095-\frac{13}{280}\frac{27}{32}>.05 .
$$
At $x_2$, put $d=x_1$; the lower bound is
$$
.99\left[\frac{.22824-.024}{2}-\frac{13}{280}(1.003)\right]>.05 .
$$
At $L$ the value is zero. As above, piecewise concavity proves
$q_{\rm iso}\ge(L-u)/20$.
The envelope gives
$|\bar g-G_7|<.055T$, so $G<1/500$, $G_7>.0015$,
and $T<1/700$ imply $\gamma<3/5000$.

The final absorption margins are the exact rational inequalities
$$
\frac{1786959}{36400000}<\frac1{20},\qquad
\frac{29118}{87500}<\frac9{10}
$$
for isosceles triangles, and
$$
\frac{5461}{125000}<\frac{11}{250},\qquad
\frac{6731}{15000}<\frac{32}{25}
$$
for arbitrary right triangles. Thus neither local argument relies on a
numerically undecided sign.

## A.4. The local mass-response multipliers

For $n=3,5$, put
$$
A_n=\frac{p\sin p}{2(\cos p-\cos np)},\qquad
B_n=-\frac p2+i\frac{p\sin np}{2(\cos p-\cos np)},
$$
and, for a unit complex number $U$, define
$$
\mathfrak F_n(U)=A_n\operatorname{Re}U+B_n\operatorname{Im}U.
$$
The phase-adjusted response multiplier is the finite expression
$$
S_{0,n}=
-Z^{4n}\mathfrak F_n(U_tU_\alpha\overline Z^{\,5})
+\cos\alpha\,\mathfrak F_n(U_t\overline Z)
+\sin\alpha\,Z^{6n}\mathfrak F_n(U_t).
\tag{A.10}
$$
The Bloch-cell identity in the local proof is
$S_{0,n}=e^{-inL}\mathcal A_n$.
It follows by matching homogeneous solutions between the atoms and their
derivative jumps, or by the absolutely convergent Fourier series.

The rational protocol gives:

| $n$ | Lower $\operatorname{Re}S_{0,n}$ | Upper $\operatorname{Re}S_{0,n}$ | Lower $\operatorname{Im}S_{0,n}$ | Upper $\operatorname{Im}S_{0,n}$ |
|---:|---:|---:|---:|---:|
| 3 | .238108323 | .238108324 | −.096125357 | −.096125356 |
| 5 | .004499452 | .004499453 | .079917482 | .079917483 |

In particular
$$
|\mathcal A_3|^2>(.237)^2+(.095)^2>\frac1{16},
\qquad
|\mathcal A_5|>.079>\frac3{40}.
$$
These are the local RT15 recovery inputs.

The table also gives the stronger global interpolation bounds
$|\mathcal A_3|>.256$ and $|\mathcal A_5|>.08$, by squaring the
bounds .238, .096, .00449, and .07991.
Thus this one finite calculation supplies both occurrences of the
multiplier estimates.

## A.5. All scalar comparisons for isosceles spectral proximity

Retain
$$
M=2/\pi,\quad k=\frac{4(\sqrt2-1)}{\pi\sqrt2},\quad
E_*=\frac{2+\sqrt2}{8},\quad
\eta=\frac{\pi(\sqrt2-1)}8,
$$
and set
$$
\kappa_{\rm iso}=\frac{3\pi\sqrt2}{560},\qquad
g_*(\varepsilon)=\max(0,G_7-\kappa_{\rm iso}\varepsilon).
$$
For the preliminary bound define
$$
B_0=\left(\frac{4552417071303563}{7083376759800000}\right)^2,\quad
a=\frac{\pi E_*}{448}+\frac{9\pi B_0}{2240},\quad
D_0=\frac\pi4-a,\quad \xi=\frac\pi{240},
$$
$$
R_{\rm old}(x,G)=
\frac{(\beta-G)^2}{2(D_0-\xi x^2-\eta G)},\qquad
R_{\rm large}(G)=
\frac{(\beta-G)^2}{2(\pi/4-\pi/192-(3\pi/2)G^2)}.
$$

Every preliminary comparison is provided in this table:

| Expression | Lower endpoint | Upper endpoint |
|---|---:|---:|
| $R_{\rm large}(G_c)$ | 1.881190068246 | 1.881190068247 |
| $R_{\rm large}(\sqrt{5/288})$ | 1.805608309022 | 1.805608309023 |
| $2(D_0-\xi M^2)-\eta\beta-\eta G_c$ | 1.265065888531 | 1.265065888532 |
| $R_{\rm old}(M,.002)$ | 1.884094981809 | 1.884094981810 |
| $R_{\rm old}(M-.1,0)$ | 1.883973113187 | 1.883973113188 |
| $\kappa_{\rm iso}$ | .0238011585972769 | .0238011585972770 |
| $G_7/\kappa_{\rm iso}$ | .064303035233 | .064303035234 |

All denominators are positive. The large-$G$ ratio has at most one
critical point, a minimum. The third row certifies that $R_{\rm old}$
increases with $x$ and decreases with $G$. The displayed comparisons
therefore give $G<.002$ and $\varepsilon<.1$ for every competitor.

For the first refinement write
$$
D(\varepsilon,G)=\frac\pi2\left[
\frac{E_*}{528}+c_7(M-\varepsilon)^2+
c_9(24kG+2\varepsilon)^2+4c_{15}\varepsilon^2+
c_{17}(8kG+2\varepsilon)^2\right]+\eta G,
$$
where $c_j=1/(j^2-1)-1/528$. Its derivative is the explicit expression
$$
D_G=\pi[24kc_9(24kG+2\varepsilon)+
8kc_{17}(8kG+2\varepsilon)]+\eta .
\tag{A.11}
$$

For the second stage, use the 34 explicit amplitudes $b_n$, for odd
$3\le n\le69$, in the proximity proof:
$b_7=M-\varepsilon$;
$b_{7j}=M/j+(j-2)\varepsilon$ for odd $j\ge3$; and
$b_{m+14j}=c_{|m|}G+2j\varepsilon$, where
$m\in\{-5,-3,-1,1,3,5\}$ and $c_1=0,c_3=8k,c_5=24k$.
Then
$$
D_{69}=\frac\pi2\left[
\frac1{10080}+\sum_{\substack{3\le n\le69\\ n\text{ odd}}}
b_n^2\left(\frac1{n^2-1}-\frac1{5040}\right)\right],
$$
$$
(D_{69})_G=
\pi\sum_{\substack{3\le n\le69\\n\text{ odd}}}
b_n(b_n)_G\left(\frac1{n^2-1}-\frac1{5040}\right).
\tag{A.12}
$$
The derivative $(b_n)_G$ is $0,8k,$ or $24k$, as specified by
the same alias classes. Thus the following comparisons are finite rational
sums in already enclosed constants.

| Expression | Upper endpoint |
|---|---:|
| $D(0,0)$ | .013326850358 |
| $D(0,.002)$ | .013657599400 |
| $D(.1,0)$ | .010763535374 |
| $D(.1,.002)$ | .011219488870 |
| $D_{69}(0,0)$ | .013458168122 |
| $D_{69}(0,.002)$ | .013496090839 |
| $D_{69}(.007,0)$ | .013219876410 |
| $D_{69}(.007,.002)$ | .013281196462 |
| $D_G(.1,.002)$ | .230689982911 |
| $(D_{69})_G(.007,.002)$ | .049621384201 |

The positive-square formulas make the deficits separately convex. Their
corner bounds therefore prove $D,D_{69}<.02$ on the required rectangles.
Their $G$-derivatives are increasing in both variables, because every
$G$-dependent amplitude has nonnegative coefficients; the exceptional
$M-\varepsilon$ has zero $G$-derivative. Hence both derivatives
are $<1/4$ throughout.

The ratios decrease with $G$. On each affine branch of $g_*$, their
numerators are half a squared affine function and their denominators are
positive concave quadratics. The identity
$$
\left(\frac{n^2}{2d}\right)''
=\frac{(n'd-nd')^2}{d^3}-\frac{n^2d''}{2d^2}\ge0
$$
reduces the remaining comparison to:

| Stage | $\varepsilon$ | $G$ | Upper ratio |
|---|---:|---|---:|
| first | .007 | $G_7-.007\kappa_{\rm iso}$ | 1.884184963889 |
| first | $G_7/\kappa_{\rm iso}$ | 0 | 1.882565218631 |
| first | .1 | 0 | 1.881024586912 |
| second | .002 | $G_7-.002\kappa_{\rm iso}$ | 1.884193218394 |
| second | .007 | $G_7-.007\kappa_{\rm iso}$ | 1.884076174748 |

Every listed upper ratio is strictly smaller than
$1.884197<C_{7,\rm iso}$. This supplies the complete scalar component of
isosceles proximity.

## A.6. The retained $\varepsilon\ge2/5$ exclusion

Use $L_0$ for the aspect-descent constant, to distinguish it from
$L=\pi/14$:
$$
b=\frac{1+\sqrt2}{2},\quad L_0=b+1,\quad
m=\frac{38\sqrt{95}-185}{105},\quad
\alpha_0=\frac{\pi}{12m},\quad
\kappa_0=\frac{110}{7m}\left(1-\frac1{\sqrt2}\right).
$$
With $D_0,\xi,\eta$ as above, define
$$
\Gamma_0=\frac{\kappa_0\sqrt2}{2L_0},\quad
j(x)=\frac{2\alpha_0x}{1+\sqrt{1+4\Gamma_0\alpha_0x}},
\quad z(x)=\frac{j(x)^2}{2L_0},
$$
$$
P(x)=\frac{(b-z(x))^2}{D_0-\xi x^2-\eta\sqrt2\,z(x)},
\quad
K_1=\frac{2\xi L_0}{\alpha_0^2}+\eta\sqrt2.
$$
The equality
$\alpha_0x=\sqrt{2L_0z(x)}+\kappa_0\sqrt2\,z(x)$
follows by squaring positive quantities.

| Expression | Lower endpoint | Upper endpoint |
|---|---:|---:|
| $\alpha_0$ | .148285709581 | .148285709582 |
| $\kappa_0$ | 2.606961605403 | 2.606961605404 |
| $K_1b-2D_0$ | 1.895339798493 | 1.895339798494 |
| $\sqrt2\,z(2/\pi)$ | .002477744915 | .002477744916 |
| $G_c$ | .006313453403 | .006313453404 |
| $\eta(b+G_c/\sqrt2)-(2/\sqrt2)(D_0-\xi M^2)$ | −.894536668429 | −.894536668428 |
| $P(2/\pi-2/5)$ | 1.875932278861 | 1.875932278862 |

The positive third row makes the balanced peak increasing in $x$.
The fourth and fifth rows put agreement below $G_c$ even at $x=M$.
The sixth row proves the decreasing-branch sign, since its expression
increases in $x$ and $G$. The last row proves
$$
P(2/\pi-2/5)<1.875933<C_{7,\rm rt}.
$$

For RF6 set $x_0=2/\pi-2/5$ and $c_0=9\pi B_0/2240$.
Its entire ratio bound
$$
\frac{(\beta-G_c)^2}
 {2[\pi/4-c_0-\xi x_0^2-\pi/896
       -7\pi(2-\sqrt2)(9/1000)^2]}
$$
belongs to $[1.866493105333,1.866493105334]$, and is therefore
strictly below $1.867$.
All scalar signs in the retained outer exclusion are now explicit.

## A.7. Farther-range slope and convexity comparisons

Put $C_0=937981/500000$,
$K=(80\sqrt2-32)/\pi$, and $x_{\max}=2/\pi-1/6$.
For $G_0=x^2/160$, the required slope comparison is
$$
\sqrt{\frac{2L_0}{160\sqrt2}}+\frac{\kappa_0x_{\max}}{160}
\in[.147329130382,.147329130383]
<.14828<\alpha_0.
$$
Also
$x_{\max}^2/160<.001380349510<G_c$.

Let $y_{\max}=2\sqrt2/5+(9/1000)K$.
Differentiating the two envelopes and using
$\varepsilon\le2/5,G\le9/1000$ gives
$$
D_s'\le\eta+\frac{9\pi K}{1120}y_{\max}
<.683035027974<.684,
$$
$$
D_g'\le\frac{9\pi K}{1120}y_{\max}
 +14\pi(2-\sqrt2)\frac9{1000}
<.752251840900<.753.
$$
The required-deficit derivative is at least
$$
\frac{\beta-9/1000}{C_0}>.905192525854>.905.
$$
Finally, the coefficient of $x^2$ in the farther quartic satisfies
$$
\frac{11\pi}{1344}+\frac{\eta}{160}
-\frac{2b}{160\sqrt2 C_0}
\in[.021041635005,.021041635006].
$$
It is positive, as needed for the convexity argument. The two quartic
endpoint comparisons are already printed in the hand-proof section.

## A.8. Analytic audit: arbitrary bodies and the measure normalization

The support/curvature reduction does cover every constant-width body.
For its support function $h$, the nonnegative curvature measure is
$\rho=h+h''$. Width one gives
$\rho+\rho(\cdot+\pi)=d\theta$, so
$0\le\rho\le d\theta$. Consequently $\rho$ has an $L^\infty$
density in $[0,1]$, and $h\in W^{2,\infty}$.
The area formula follows by smoothing the support function and passing
to the limit in $\tfrac12\int(h^2-(h')^2)$.
Thus neither corners nor a singular curvature measure are being excluded
by an unstated regularity assumption.

The energy kernel
$$
K(u)=\frac{\cos u+(2u-\pi)\sin u}{4\pi},\quad0\le u\le\pi,
$$
extended evenly and antipodally, has derivative jumps $-1/2$ at zero
and $1/2$ at $\pi$. Hence
$$
-(D^2+1)K=\tfrac12(\delta_0-\delta_\pi)-\cos u/\pi.
$$
Its standard complex Fourier coefficients, using normalization $1/(2\pi)$
and omitting the first harmonic, are
$1/[2\pi(n^2-1)]$.
For any finite antipodal signed measure $\nu$,
$$
E(\nu)=\frac12\langle\nu,K*\nu\rangle
=\frac\pi2\sum_{\substack{n\ge3\\n\ {\rm odd}}}
\frac{|\nu_n|^2}{n^2-1}.
$$
The series converges absolutely because its coefficients are bounded by
$\|\nu\|_{\rm TV}/\pi$ and $\sum n^{-2}<\infty$.
This is a positive semidefinite form, with Cauchy--Schwarz inherited from
the weighted Fourier sum.

For the switch decomposition
$\mu=\sum_{j=0}^6m_j(\delta_{\tau_j}-\delta_{\tau_j+\pi})$,
$\eta=w\,d\theta-\mu=P'$, the cell primitive $P$ vanishes at
both endpoints, has one sign in each cell, and satisfies
$\int|P|=T$. Its two half-cell ramps have slopes of magnitude at most
one. The jump at the switch is exactly the subtracted atom.
The one-cell tent inequality is therefore valid for arbitrary measurable
densities, by the substitution inequality for monotone absolutely
continuous functions. Plateaus contribute a nonnegative term.

Moreover,
$$
E(\eta)=\frac12\int P^2-\frac\pi2|P_1|^2+E(P)
\le\frac12\int P^2+\frac{T^2}{8\pi},
$$
because $\|K\|_\infty\le1/(4\pi)$.
The cross term is exactly
$$
\langle\mu,K*\eta\rangle=-\int P(K*\mu)'.
$$
This integration by parts is valid for periodic BV $P$ and Lipschitz
$K*\mu$. There is one cross term in
$E(w)=E(\mu)+E(\eta)+\langle\mu,K*\eta\rangle$.

With
$$
z_n=\frac2\pi\sum_{j=0}^6m_je^{-in\tau_j},
$$
one has $z_{n+14}=-z_n$, $z_{-n}=\overline{z_n}$, and $z_7$
purely imaginary. Closure and phase alignment give
$c_1\le T/\pi$, $c_7\le7T/\pi$.
Discrete Fourier inversion and Parseval give exactly
$$
m_{\max}\le\frac\pi7(c_1+c_3+c_5+c_7/2),
$$
$$
\sum_{j=0}^{13}m_j^2
=\frac{\pi^2}{7}(c_1^2+c_3^2+c_5^2+c_7^2/2).
$$
The self-conjugate seventh mode accounts for the factor $1/2$.

These facts justify the regularity, normalization, primitive energy, and
measure manipulations used by both full-body local theorems. The explicit
calibrations and arithmetic above remove their remaining scalar-script
dependencies. If $T=0$, the discrepancy density vanishes almost
everywhere because the switch set is finite; equal curvature makes the
support functions differ only by a first harmonic, hence by translation.

The retained logical input in (A.2) is the analytic uniqueness and
monotonicity proof for the reference heptagon aspect equation, already
included in the main text. No unprovided computational certificate is
needed for any result established in this appendix.


---

# Appendix B. True residual bounds and the middle-range exclusion

This appendix supplies the arithmetic and geometric details behind Sections G4,
G6, G7 and G8 of the global proof above. It uses the exact heptagon aspect root,
not a rounded replacement, and controls the true interpolation coefficients.
All numbers below are rational endpoints. No numerical optimizer, parameter
mesh, or external verifier is a premise.

## 1. A finite rational recipe for the true constants

For an integer $m\ge1$, write
$$
 T_m(x)=\sum_{j=0}^{m-1}\frac{(-1)^jx^{2j+1}}{2j+1},\quad
 S_m(x)=\sum_{j=0}^{m-1}\frac{(-1)^jx^{2j+1}}{(2j+1)!},\quad
 C_m(x)=\sum_{j=0}^{m-1}\frac{(-1)^jx^{2j}}{(2j)!}.
$$
For the arguments used here, the alternating terms decrease. An even partial
sum is a lower bound and the next odd partial sum is an upper bound.

Machin's identity and four rational comparisons give
$$
\begin{aligned}
 \pi&=16\arctan(1/5)-4\arctan(1/239),\\
 16T_{18}(1/5)-4T_7(1/239)&>\pi_-,
 &16T_{19}(1/5)-4T_6(1/239)&<\pi_+,\\
 \pi_-&=3.14159265358979323846,
 &\pi_+&=3.14159265358979323847.
\end{aligned}
\tag{B1}
$$
Thus $\pi_-<\pi<\pi_+$. Machin's identity follows by applying the tangent
addition formula to $4\arctan(1/5)-\arctan(1/239)$: its tangent is one and
the angle lies in $(0,\pi/2)$.

Put $L_\pm=\pi_\pm/14$. The following inequalities are rational polynomial
comparisons:
$$
\begin{aligned}
 S_{12}(L_-)&>.22252093395631440428,&
 S_{13}(L_+)&<.22252093395631440429,\\
 C_{12}(L_+)&>.97492791218182360701,&
 C_{13}(L_-)&<.97492791218182360702.
\end{aligned}
\tag{B2}
$$
Monotonicity of sine and cosine on this short interval therefore gives
$$
\begin{aligned}
 .22252093395631440428&<\sin L<.22252093395631440429,\\
 .97492791218182360701&<\cos L<.97492791218182360702.
\end{aligned}
\tag{B3}
$$

Here are precise rules for reproducing every remaining arithmetic bound.

1. Use the four endpoints in (B1), (B3) and the rational root endpoints below.
   Treat their occurrences as interval quantities; do not correlate rounded
   approximations.
2. For addition and subtraction, use the endpoint sums and differences.
   For multiplication, take the minimum and maximum of the four endpoint
   products. For reciprocals of a positive interval $[a,b]$, use
   $[1/b,1/a]$.
3. A square-root interval is certified by integer squaring. One convenient
   entirely rational choice is the following. Set $D=10^{30}$, and after
   every operation round the lower endpoint down and upper endpoint up to
   multiples of $D^{-1}$. If the radicand interval is $[a/D,b/D]$, use
   $
   [\lfloor\sqrt{aD}\rfloor/D,\ \lceil\sqrt{bD}\rceil/D].
   $
   Each of these two integers is specified by two comparisons of integer
   squares. Square roots of negative intervals and inverses of intervals
   meeting zero are never used.
4. Represent a complex interval by its two real component intervals.
   Compute complex division as $z/w=z\overline w/|w|^2$.
   Compute positive integer powers by repeated multiplication.

These are rules for rational inequalities. They introduce no evaluation
oracle. Keeping exact fractions instead of rounding to $D^{-1}$ is also
valid.

Set
$$
 q=\cos L+i\sin L,\quad p=\pi/7,\quad
 a_7=4\sin^2L,\quad
 d=2\sin L\,\operatorname{Im}(q^4),\quad
 e=2\sin L\,\operatorname{Re}(q^4).
$$
The identity $d^2+e^2=a_7$ follows from $|q|=1$. Let
$$
 f(z)=z+\frac{z^2-1}{\sqrt{1+z^2}}
       -\frac{z^2-a_7}{\sqrt{z^2-2dz+a_7}},
$$
and put
$$
 z_- = 1.11839772805040713,\qquad
 z_+ = 1.11839772805040714.
$$
The preceding rational operations, using (B1), (B3), give
$$
\begin{aligned}
 -4.72\cdot10^{-18}&<f(z_-)<-4.58\cdot10^{-18},\\
  6.81\cdot10^{-18}&<f(z_+)< 6.95\cdot10^{-18}.
\end{aligned}
\tag{B4}
$$
For a more precise check, the endpoint enclosures are
$[-471869,-458492]10^{-23}$ and
$[681529,694905]10^{-23}$.
Both radical denominators stay positive throughout this interval.
The intermediate-value theorem and the uniqueness established in the aspect
calculation therefore put the exact aspect root in $(z_-,z_+)$.

No inverse trigonometric approximation is needed after (B4). Define
$$
 R=\sqrt{1+z^2},\quad \rho=\sqrt{(z-d)^2+e^2},\quad
 u_\alpha=\frac{1+iz}{R},\quad u_t=\frac{z-d+ie}{\rho}.
\tag{B5}
$$
These are exactly $e^{i\alpha}$ and $e^{it}$. The real and imaginary parts
are positive. Crude alternating-arctangent inequalities give
$.84<\alpha<.85$, $.34<t<.35$; hence the angle sums used below have the
stated branches. For example use
$\alpha=\pi/4+\arctan((z-1)/(z+1))$ and
$t=\arctan(e/(z-d))$.

The exact constants can now be evaluated using radicals and rational
operations:
$$
\begin{aligned}
 A&=(\pi-7\sin L/\cos L)/2,&
 H&=(R+z-\rho)/R,\\
 B&=(1+(1+z)/R)/2,&M_7&=B-H,\\
 S&=2z/(1+z^2),&
 a&=\sqrt{2/S},\qquad s=\sqrt2 .
\end{aligned}
\tag{B6}
$$
Here is a compact enclosure table. Every displayed integer interval is
multiplied by $10^{-15}$.

| Quantity | Lower numerator | Upper numerator |
|---|---:|---:|
| $A$ | 771944166429371 | 771944166429372 |
| $H$ | 1199632892945931 | 1199632892945932 |
| $B$ | 1206004960977072 | 1206004960977073 |
| $M_7$ | 6372068031141 | 6372068031142 |
| $S$ | 993772019696949 | 993772019696950 |
| $a$ | 1418638087127858 | 1418638087127859 |
| $s$ | 1414213562373095 | 1414213562373096 |
| $\cos\alpha$ | 666546184060364 | 666546184060365 |
| $\sin\alpha$ | 745463737893780 | 745463737893781 |
| $\cos t$ | 940841841505263 | 940841841505264 |
| $\sin t$ | 338846025907025 | 338846025907026 |
| $C_7=H^2/(AS)$ | 1875962169397620 | 1875962169397621 |

The wider constant boxes printed in Section 6 of the global proof above follow
immediately.

## 2. The exact reflected interpolant

For $n\in\{3,5,9,11\}$, the Bloch Green function is
$$
 F_n(v)=A_n^B\cos v+B_n^B\sin v\quad(0\le v\le p),
$$
where
$$
 A_n^B=\frac{p\sin p}{2(\cos p-\cos np)},\qquad
 B_n^B=-p/2+i\,\frac{p\sin np}{2(\cos p-\cos np)}.
$$
Extend it by $F_n(v+jp)=e^{injp}F_n(v)$.
The displayed formula is continuous at cell endpoints and its derivative
jump at $jp$ is $-p e^{injp}$. Consequently its Fourier coefficients
are exactly
$$
 F_n(v)=\sum_{k\in\mathbb Z}
       \frac{e^{i(n+14k)v}}{(n+14k)^2-1}.
\tag{B7}
$$
One can also verify (B7) by integrating twice on one Bloch cell. The series
converges absolutely, so its later integrals against bounded curvature
densities can be taken term by term.

Let $c=\cos\alpha,\ s_\alpha=\sin\alpha$, and define $S_n^\pm$ as in the
companion. Since $F_n(-v)=\overline{F_n(v)}$ and
$\pi/2-L=3p$, direct substitution gives the exact reflection law
$$
 S_n^-(L+u)=e^{3inp}\,\overline{S_n^+(L-u)}.
\tag{B8}
$$
Writing $S_0=S_n^+(L)$, $F^+(u)=S_n^+(L+u)/S_0$, it follows that the
normalized second interpolant is $\overline{F^+(-u)}$.
For $\zeta=1/2+ib$, the centered mixed residual is therefore
$$
 \mathscr R(u)=\zeta F^+(u)+\overline\zeta\,
       \overline{F^+(-u)}-e^{-inu}.
\tag{B9}
$$
In particular $\mathscr R(-u)=\overline{\mathscr R(u)}$.
Its norm is even, and Bloch periodicity reduces the entire circle to
$-L\le u\le L$.

Put
$$
 a_1=t+\alpha-5L,\qquad a_2=p-t,\qquad a_3=t-L.
$$
The coarse angle bounds above put these angles in $(0,L)$. Their order and
the outward tangent intervals are certified by
$$
\begin{array}{c|c}
\text{quantity}&10^{15}\text{ times its containing interval}\\ \hline
\tan a_1 &[65014390482007,\ 65014390482008]\\
\tan a_2 &[103475816903672,\ 103475816903673]\\
\tan a_3 &[121888923890693,\ 121888923890694]\\
\tan L   &[228243474390149,\ 228243474390150].
\end{array}
\tag{B10}
$$
Thus $0<a_1<a_2<a_3<L$, and the four rational intervals in the global proof above
contain all four true pieces.

There are precisely three derivative jumps in $F^+$ on this cell.
They are
$$
 J_\ell=-s_\alpha p e^{4inp}/S_0
 \quad\text{at }u=-a_2,\qquad
 J_3=p e^{2inp}/S_0\quad\text{at }u=a_1,\qquad
 J_t=-cp/S_0\quad\text{at }u=a_3.
$$
For example the argument of the first term of $S_n^+$ crosses $2p$
when $u=a_1$. Its minus sign and the reversal of the argument give the
positive jump $p e^{2inp}/S_0$. The same calculation gives the other two
signs. Between jumps each term solves $F''+F=0$.

Let $B_n^R=(S_n^+)'(L)/S_0$, and
$$
 \beta_n=\operatorname{Im}B_n^R+2b\operatorname{Re}B_n^R.
$$
Equations (B8)--(B9) show that the central coefficients are exactly
$C_0=1,D_0=i\beta_n$. On the positive half-cell the successive jumps are
$$
 Q_1=\zeta J_3,\qquad Q_2=\overline{\zeta J_\ell},\qquad Q_3=\zeta J_t.
$$
Using
$\sin(u-a)=\sin u\cos a-\cos u\sin a$ proves, without approximation,
$$
 C_j=C_{j-1}-Q_j\sin a_j,\qquad
 D_j=D_{j-1}+Q_j\cos a_j,\qquad
 \mathscr R(u)=C_j\cos u+D_j\sin u-e^{-inu}
\tag{B11}
$$
on the $j$-th piece.

### True coefficient enclosures from rational inputs

The following gives intermediate data sufficient to reproduce the printed
eight-decimal centers; it makes the normalization divisions explicit.
Use
$$
 e^{ia_1}=u_tu_\alpha\overline q^{\,5},\quad
 e^{ia_2}=q^2\overline{u_t},\quad
 e^{ia_3}=u_t\overline q.
\tag{B12}
$$
The real and imaginary component intervals of these three unit numbers,
scaled by $10^{15}$, are

| Unit number | Real component | Imaginary component |
|---|---|---|
| $e^{ia_1}$ | [997893240916674,997893240916675] | [64877420824312,64877420824313] |
| $e^{ia_2}$ | [994688989521889,994688989521890] | [102926255755866,102926255755867] |
| $e^{ia_3}$ | [992653306384245,992653306384246] | [120993443311714,120993443311715] |

Compute $S_0,S_1$ from
$$
\begin{aligned}
 S_0&=-q^{4n}F_n(a_1)+cF_n(a_3)+s_\alpha q^{6n}F_n(t),\\
 S_1&=q^{4n}F_n'(a_1)-cF_n'(a_3)-s_\alpha q^{6n}F_n'(t).
\end{aligned}
\tag{B13}
$$
In this calculation $\cos np,\sin np$ are the components of $q^{2n}$;
all exponential factors are powers of $q$.
Apply the rational rules after (B3). The resulting containing intervals below
are scaled by $10^{14}$.

| $n$ | Quantity | Real component | Imaginary component |
|---:|---|---|---|
| 3 | $S_0$ | [23810832319952,23810832319953] | [−9612535665260,−9612535665259] |
| 3 | $B_n^R$ | [65448922030842,65448922030843] | [−231800852994232,−231800852994231] |
| 3 | $J_\ell$ | [−113462671354412,−113462671354411] | [64048898016970,64048898016971] |
| 3 | $J_3$ | [−174409704065118,−174409704065117] | [11370714104991,11370714104992] |
| 3 | $J_t$ | [−108027994279627,−108027994279626] | [−43611367041094,−43611367041093] |
| 5 | $S_0$ | [449945213656,449945213657] | [7991748203641,7991748203642] |
| 5 | $B_n^R$ | [189344094541496,189344094541497] | [−624613093799324,−624613093799322] |
| 5 | $J_\ell$ | [−159896920376624,−159896920376623] | [−386180387709150,−386180387709148] |
| 5 | $J_3$ | [−552781349684523,−552781349684521] | [93840580892750,93840580892752] |
| 5 | $J_t$ | [−21007949740082,−21007949740081] | [373134860649513,373134860649514] |

There is no independent transcendental computation for $n=9,11$.
The alias identities $F_9=\overline{F_5}$ and
$F_{11}=\overline{F_3}$ give conjugate values of all five quantities in
this table. In particular
$\mathcal A_9=-\overline{\mathcal A_5}$ and
$\mathcal A_{11}=-\overline{\mathcal A_3}$.

Use the listed rational mixes
$b=-13/20,7/20,-23/4,-14$, and apply (B11) to the printed
component intervals in (B12)--(B13). The maximum absolute error in any of
the four components of $C_j,D_j$, relative to the eight-decimal center
in the global proof above, is bounded by the following integer times $10^{-11}$:

| $n$ | $j=0$ | $j=1$ | $j=2$ | $j=3$ |
|---:|---:|---:|---:|---:|
| 3 | 366 | 232 | 462 | 477 |
| 5 | 380 | 459 | 490 | 476 |
| 9 | 428 | 449 | 450 | 447 |
| 11 | 131 | 472 | 445 | 211 |

Every entry is below 500, proving the stronger component error bound
$5\cdot10^{-9}<10^{-8}$. On the central piece the equalities
$C_0=1,\operatorname{Re}D_0=0$ remain exact. All divisions used above
have positive squared-norm denominators; the displayed $S_0$ intervals
also give $|S_{0,3}|>.256$ and $|S_{0,5}|>.08$.

## 3. From the true trigonometric residual to polynomial positivity

For $T=\tan u$, with $0\le u\le L<\pi/2$, let
$$
 U_n(T)+iV_n(T)=(1+iT)^n.
$$
Since $e^{iu}=(1+iT)/\sqrt{1+T^2}$, expansion of the squared modulus gives
$$
\begin{aligned}
 &(1+T^2)^7
 \left(a_n^2\sin^2(7u)-|C\cos u+D\sin u-e^{-inu}|^2\right)\\
 &\quad=a_n^2V_7(T)^2-(1+T^2)^7\\
 &\qquad-\left(|C|^2+2\operatorname{Re}(C\overline D)T+
               |D|^2T^2\right)(1+T^2)^6\\
 &\qquad+2\operatorname{Re}\left[(C+DT)(U_n+iV_n)\right]
                      (1+T^2)^{(13-n)/2}.
\end{aligned}
\tag{B14}
$$
The exponent is a nonnegative integer for all four odd $n$.
This identity includes the cross-term sign coming from $e^{-inu}$.
Every term has degree at most fourteen.

On the central piece $C=1,D=i\beta$. The constant and linear terms in
(B14) vanish exactly; hence the polynomial has a factor $T^2$.
Dividing by that factor gives a degree-at-most-twelve polynomial. At $T=0$
the original residual is exactly zero, so dividing away $T^2$ loses no
endpoint case.

For a polynomial $P(T)=\sum_{i=0}^d p_iT^i$, the normalized Bernstein
coefficients on $[A,B]$ are
$$
 b_k=\sum_{j=0}^k\frac{\binom kj}{\binom dj}(B-A)^j
           \sum_{i=j}^d p_i\binom ij A^{i-j}.
\tag{B15}
$$
Expansion of $P(A+(B-A)t)$, followed by
$$
 t^j=\sum_{k=j}^d
       \frac{\binom kj}{\binom dj}\binom dk t^k(1-t)^{d-k},
$$
proves the Bernstein identity. In particular
$$
 (B-A)^dP(T)=
 \sum_{k=0}^d\binom dk b_k(T-A)^k(B-T)^{d-k}.
\tag{B16}
$$
Thus strictly positive coefficients imply positivity throughout the closed
interval, including both endpoints.

There is also a useful quantitative fact. If $0\le A\le B\le b$,
the normalized Bernstein coefficient of $T^i$, for $i\le d$, lies in
$[0,b^i]$. Indeed its formula in (B15) has nonnegative terms, and
$\binom kj/\binom dj\le1$; summing the resulting binomial bound gives
$(A+B-A)^i=B^i\le b^i$. Consequently the change of every normalized
coefficient is at most
$$
 \sum_i|\Delta p_i|b^i .
\tag{B17}
$$

Apply (B15) to the rational centers, using exactly the four intervals and
the sixteen coefficient lower bounds printed in the global proof above.
These are explicit rational sums, with thirteen or fifteen terms per
coefficient; the bounds hold for all 232 coefficients.

To pass to the true $C,D$, let $\delta=10^{-8}$.
On a noncentral piece, take $b\le.229$.
The printed component bounds give
$$
 |C|_1<3.6,\quad |D|_1<24.1,\quad
 F=|C|_1+b|D|_1<10,\quad
 e_0=2\delta(1+b)\le2.458\cdot10^{-8}.
$$
Use the weighted coefficient norm
$\|P\|_b=\sum|p_i|b^i$, which is submultiplicative.
For $W=C+DT$, the difference in $W\overline W$ is bounded by
$2Fe_0+e_0^2$, while the cross-term difference is bounded by
$2e_0(1+b)^n$. Hence (B14) changes by at most
$$
 (2Fe_0+e_0^2)(1+b^2)^6+
 2e_0(1+b)^n(1+b^2)^{(13-n)/2}
 <1.4\cdot10^{-6}.
\tag{B18}
$$
For a direct rational check use
$1.229^{11}<10$, $1.052441^6<1.4$ and
$$
 (20e_0+e_0^2)\frac75+20e_0\frac75<\frac7{5000000}.
$$
Equation (B17) transfers the same bound to every coefficient in (B15).

On the central interval $b<.066$, only $\beta$ varies.
After division by $T^2$ the error is exactly
$$
 -(2\beta\Delta\beta+\Delta\beta^2)(1+T^2)^6
 -2\Delta\beta\,\frac{V_n(T)}T(1+T^2)^{(13-n)/2}.
$$
Here $|\beta|<17$, $|\Delta\beta|\le\delta$, and
$\|V_n/T\|_b\le n(1+b)^{n-1}$. The rational inequalities
$1.066^{10}<2$, $1.004356^6<1.03$ give
$$
 (34\delta+\delta^2)1.03+44\delta\cdot1.03<10^{-6}.
\tag{B19}
$$
All sixteen printed center margins exceed these error budgets. The true
Bernstein coefficients are therefore strictly positive. Equations
(B14)--(B16), followed by square roots of nonnegative quantities, prove
$$
 |\mathscr R(u)|\le a_n\sin(7|u|)
$$
on the entire Bloch cell.

### The global curvature implication

For a phase-aligned width-one body, put
$w=r-r^{(7)}=\operatorname{sign}(\cos7\theta)v$, $0\le v\le1$.
Then
$$
 \frac1\pi\int v|\cos7\theta|=\varepsilon.
$$
The absolutely convergent Fourier representation (B7) gives the two sampled
array coefficients as
$d_n^\pm=\pi^{-1}\int w S_n^\pm$.
The reference curvature has no coefficient in these alias classes.
Integrating the residual estimate therefore gives
$$
 \left|r_n-
 \zeta\,d_n^+/\mathcal A_n^+
 -(1-\zeta)d_n^-/\mathcal A_n^-\right|\le a_n\varepsilon.
$$

Here $M$ is the maximum over both full reflected orientation families,
$\bar g$ is the mean of the fourteen sampled active oscillations, and
$\gamma=M-\bar g$. This is the global spread used in this subsection.
If $\bar g_+,\bar g_-$ are the two seven-point means, their deficits
$\delta_\pm=M-\bar g_\pm$ obey
$\delta_++\delta_-=2\gamma$.

The numerator arrays and the centered oscillation arrays have opposite
nonconstant coefficients: the change $g_j=B-H_j$ adds only a constant and
reverses sign. Their coefficient moduli are identical, so the following
oscillation bound applies to the sampled coefficients $d_n^\pm$ as well.

For any seven real values $g_j\le M$, a nonconstant normalized real Fourier
amplitude is at most $2(M-\bar g)$: subtract $M$, use the vanishing sum
of the seventh roots of unity, and apply the triangle inequality.
The two active-array deficits add to $2\gamma$. By (B8) the multipliers
have equal norms, and $|\zeta|=|1-\zeta|$. Hence
$$
 |r_n|\le a_n\varepsilon+\frac{4|\zeta|}{|\mathcal A_n|}\gamma.
\tag{B20}
$$
The rational squared comparisons printed in the global proof above, together with
the true $S_0$ bounds above, give the four spread constants
$13,31,300,230$. Since $\gamma\le\Gamma$, this proves all four
global recovery inequalities for the true curvature coefficients.

## 4. The middle envelopes and exact balance reduction

Let $x=2/\pi-\varepsilon$ and $y=\min(Y_1,Y_2,Y_3)$, with the three
affine caps in the global proof above. Their derivation from the positive-moment
inequality uses only
$$
 (3\varepsilon/2+U/4)^2-
 (2\varepsilon^2+\varepsilon U)=(U-2\varepsilon)^2/16
$$
and the now-proved recovery inequalities.

Retain invisible Fourier degrees $7,9,15$, and bound every remaining
invisible denominator by $288$. The invisible deficit is at most
$$
 \frac{\pi E_I}{576}+\frac{5\pi x^2}{576}
       +\frac{13\pi y^2}{2880}+\frac{\pi\varepsilon^2}{504}.
$$
The last term uses $|r_{15}|\le2\varepsilon$.
Adding the visible bound leaves the scalar function
$$
 \phi(E)=\frac{\pi E}{576}
   +\frac{\pi G}{4}\sqrt{(2-\sqrt2)(1/2-E)}.
$$
For $E\le E_*=(2+\sqrt2)/8$, its derivative is nonnegative whenever
$G\le\sqrt2/288$; evaluation at $E_*$ gives $D_{\rm lo}$.
Writing $t=\sqrt{1/2-E}$ and completing a square gives
$$
 \phi(E)\le\pi/1152+9\pi(2-\sqrt2)G^2,
$$
which gives $D_{\rm hi}$. The two formulae satisfy the exact identity
$$
 D_{\rm hi}-D_{\rm lo}
 =9\pi(2-\sqrt2)(G-\sqrt2/288)^2 .
\tag{B21}
$$
In particular the selected envelope is continuously differentiable across
the changeover.

For fixed $\varepsilon,\Gamma$, each cap is nondecreasing in $G$.
On an active cap piece,
$$
 0\le y\le\tfrac14+56(.373)(.009)=.437992,\qquad
 0\le y_G\le56(.373)=20.888.
$$
Using $\pi<22/7,\ 2-\sqrt2<.586,\ \eta<.163$, direct rational
substitution bounds the $G$-derivatives of $D_{\rm lo},D_{\rm hi}$
by $0.422578393$ and $0.557936107$, respectively.
On the other hand, $\beta>1.707$ and $C_7<1.876$ give
$$
 \partial_G L_{\rm iso}=(\beta-G)/C_7
 >1.698/1.876=849/938>.9.
$$
Continuity at cap changes is automatic because equal caps have equal
values.

Let $g_0=\beta-aH$, $a=\sqrt{2/S}$.
The two required deficits agree exactly when
$$
 G=G_{\rm bal}=g_0-a\kappa\varepsilon+a\Gamma .
\tag{B22}
$$
The interval data below show that this point belongs to $(0,.009)$
throughout the parameter trapezoid.
Below it the larger required deficit is $L_{\rm rt}$, so the comparison
gap is nondecreasing in $G$.
Above it the larger required deficit is $L_{\rm iso}$, so the comparison
gap is strictly decreasing.
This proves the balance reduction globally, across every cap change.

## 5. The true intersections and a proof of polygon coverage

Write
$$
\begin{array}{lll}
 d_{12}=1063/4-30ka,&u_{12}=173/400-30ka\kappa,&v_{12}=30kg_0,\\
 d_{13}=300-56ka,&u_{13}=3/10-56ka\kappa,&v_{13}=56kg_0,\\
 d_{23}=137/4-26ka,&u_{23}=-53/400-26ka\kappa,&v_{23}=26kg_0.
\end{array}
$$
Then $B_{ij}(\varepsilon)=(u_{ij}\varepsilon+v_{ij})/d_{ij}$.
The exact common intersection is
$$
 \varepsilon_0=
 \frac{v_{13}d_{12}-v_{12}d_{13}}
      {u_{12}d_{13}-u_{13}d_{12}} .
\tag{B23}
$$
All four denominators in these formulae are strictly positive.
For checking this, their intervals, multiplied by $10^{10}$, are
$$
\begin{array}{c|c}
d_{12}&[2498787071309,2498787071310]\\
d_{13}&[2703735866444,2703735866445]\\
d_{23}&[204948795134,204948795135]\\
u_{12}d_{13}-u_{13}d_{12}&[985347256865,985347256866].
\end{array}
$$

Evaluate (B23), the $B_{ij}$, $\Gamma_c$, and $\Gamma_{\max}$
using (B1), (B3), (B4)--(B6). This gives
$$
 \varepsilon_0\in[117137283759197,117137283759203]10^{-15}.
\tag{B24}
$$
The following intervals for the actual intersections, scaled by $10^{15}$,
are narrower than the boxes used for the ten gap evaluations.

| Vertex | $\Gamma$ interval | $G_{\rm bal}$ interval |
|---|---|---|
| $A_0$ | [0,0] | [3327943204916,3327943204917] |
| $B_0$ | [0,0] | [964256510614,964256510615] |
| $C_0$ | [278813351225,278813351226] | [3723478444164,3723478444165] |
| $D_0$ | [303099193950,303099193951] | [2671393044297,2671393044298] |
| $E_0$ | [259408640218,259408640219] | [1332263487758,1332263487759] |
| $F_0$ | [1089552657402,1089552657403] | [4873624102638,4873624102639] |
| $G_0$ | [1115520982893,1115520982895] | [4910463758239,4910463758240] |
| $H_0$ | [2781687086672,2781687086673] | [4910463758239,4910463758240] |
| $I_0$ | [3991158781041,3991158781042] | [8989953063476,8989953063477] |
| $J_0$ | [5657324884820,5657324884821] | [8989953063476,8989953063477] |

These bounds refer to the symbolically defined intersections; the displayed
intervals are not substituted points. For $G_0,H_0$ one can simplify
$G_{\rm bal}=\sqrt2/288$, and for $I_0,J_0$ simplify
$G_{\rm bal}=g_0+a(.009-M_7)$ before evaluation.
The smallest possible balance value on the entire trapezoid occurs at
$B_0$; the largest occurs on its top edge and equals the value at
$I_0,J_0$. Both are strictly between zero and $.009$.

Here is the coverage argument in half-plane form. After substituting
(B22), direct algebra gives
$$
\begin{aligned}
 Y_1-Y_2&=d_{12}(\Gamma-B_{12}(\varepsilon)),\\
 Y_1-Y_3&=d_{13}(\Gamma-B_{13}(\varepsilon)),\\
 Y_2-Y_3&=d_{23}(\Gamma-B_{23}(\varepsilon)).
\end{aligned}
\tag{B25}
$$
The coefficient identities $d_{13}=d_{12}+d_{23}$,
$u_{13}=u_{12}+u_{23}$, and $v_{13}=v_{12}+v_{23}$ give
$$
 B_{13}=\frac{d_{12}B_{12}+d_{23}B_{23}}{d_{12}+d_{23}}.
$$
Thus $B_{13}$ lies strictly between the other two lines except at their
common intersection. The table proves $B_{12}(l)<B_{23}(l)$, and (B24)
places their unique crossing strictly inside $(l,u)$. Their affine
difference therefore changes sign there. In particular the left-edge inequalities
$B_{12}(l)<B_{13}(l)<B_{23}(l)$ reverse on the right of
$\varepsilon_0$.
The strict outer inequalities needed here also follow from the displayed
left and right vertex orderings. Thus:

- $Y_1$ is minimal below $B_{12}$ for
  $l\le\varepsilon\le\varepsilon_0$, and below $B_{13}$ for
  $\varepsilon_0\le\varepsilon\le u$.
- $Y_2$ is minimal precisely between $B_{12}$ and $B_{23}$ on
  the left of $\varepsilon_0$. There is no corresponding region on the
  right, where their order is reversed.
- $Y_3$ is minimal above $B_{23}$ on the left and above $B_{13}$
  on the right.

At the three endpoints $l,\varepsilon_0,u$, the table gives a strict gap
between this last cap boundary and $\Gamma_c$.
Since each difference is affine on the relevant interval, the strict gap
persists throughout. Consequently every point with $\Gamma\ge\Gamma_c$
has $Y_3$ minimal. There are no $Y_1$-high or $Y_2$-high cells;
this follows from the affine inequalities and is not an omitted case. Likewise $\Gamma_c$ stays between zero and
$\Gamma_{\max}$.
Consequently the four cells are exactly
$$
 A_0B_0E_0D_0C_0,\quad F_0C_0D_0,\quad
 E_0H_0G_0F_0D_0,\quad H_0J_0I_0G_0 .
$$
They cover the entire closed trapezoid, with common boundaries counted in
both adjacent cells. Each cell is an intersection of affine half-planes
and hence is convex.

On every cell the gap $D-L_{\rm rt}$ is a sum of nonnegative multiples
of squares of affine functions, plus an affine function.
The coefficients are positive because $\pi,A,H,S>0$ and
$2-\sqrt2>0$. The gap is therefore convex on that cell.
A point in a convex polygon is a convex combination of its vertices;
the defining convexity inequality bounds its gap by the largest vertex gap.

Finally substitute the true-coordinate boxes above into the literal
formulae (9)--(11), (2). The resulting upper bounds are the ten integers
printed in Section 4, divided by $10^{10}$.
Shared vertices are checked in every incident cap and envelope: there
are seventeen such incidences, including both envelopes at $G_0,H_0$.
All seventeen upper bounds are less than $-1/25000$.
The interval-evaluation soundness and these literal rational checks are
also drafted explicitly in `Linderholm/MiddleCertificates.lean`.
Thus every middle-range comparison gap is strictly negative.

## Audit conclusion

The trigonometric residual identity, reflected interpolation, central
factor, true coefficient error transfer, exact intersection enclosures,
and polygon coverage all hold with the stated constants.
The previously abbreviated arithmetic is supplied by (B1)--(B6),
(B10)--(B13), (B23)--(B24), using only the stated finite rational rules.
This closes the true-residual and middle-range steps at manuscript level.
It does not claim that the entire geometric theorem has been kernel-checked
in Lean; the accompanying Lean files remain uncompiled drafts.


---

# Assembly of the two sharp geometric theorems

Let $K$ be any planar convex body of positive constant width $w$.
Scaling by $1/w$ preserves each triangle class and containment, and scales
both areas by $w^{-2}$. It suffices to work at width one.

For isosceles triangles, if the attained minimum $R_{\rm iso}(K)$ is already
less than $C_{\rm iso}$, there is nothing further to prove. Otherwise the
spectral proximity theorem gives $G<1/500$ and $\varepsilon<1/500$.
Full-body isosceles rigidity then gives $R_{\rm iso}(K)\le C_{\rm iso}$,
strictly whenever the phase-aligned curvature differs from the heptagon
on a set of positive measure. Equality therefore forces zero switch-distance
moment and a translate of a rotated heptagon. The exact heptagon computation
proves the converse.

For arbitrary right triangles, suppose $R_{\rm rt}(K)\ge C_{\rm rt}$.
Align the seventh coefficient and set $\varepsilon=2/\pi-|r_7|\ge0$.
If $\varepsilon\le1/160$, full-body right rigidity proves the bound and
identifies the equality body. Otherwise the outer-range proposition gives
$G,M<9/1000$. The near argument excludes $1/160\le\varepsilon\le3/40$;
the polygon argument excludes $3/40\le\varepsilon\le1/6$;
the quartic excludes $1/6\le\varepsilon\le2/5$;
and aspect descent excludes $\varepsilon\ge2/5$.
These closed ranges include all shared endpoints and cover every remaining
value. The second case is impossible. Hence
$R_{\rm rt}(K)\le C_{\rm rt}$ for every body, with equality exactly for
the heptagon, whose exact optimal enclosure establishes the converse.

The support construction attains the minima, so these inequalities give
actual containing triangles. If a smaller constant were universal in either
class, applying it to the explicit width-one heptagon would contradict its
computed minimum. Both constants are best possible.

Finally, every similarity preserves the two triangle classes and scales
body and triangle areas by the same positive factor. Undoing normalization
therefore gives exactly all sets similar to the seven-disk heptagon.
$\square$

## Written proof and Lean status

The preceding text is the complete proposed mathematical proof, including
finite arithmetic and the arbitrary-body reduction. Exact arithmetic
cross-checks helped prepare it; the displayed recurrences, rational input
intervals, polynomial formulas and strict margins are its written proof data.

The accompanying Lean source does not yet prove this assembled theorem.
Its faithful target remains Linderholm.SharpConstantWidthTheory, with
actual Euclidean bodies and Lebesgue area. Conditional scalar statements
are not substituted for that target. The exact boundary is recorded in
[FORMALIZATION_STATUS.md](../FORMALIZATION_STATUS.md).

Collaborating AI agents independently inspected the mathematical sections.
There has been no external expert review, successful Lean elaboration,
kernel verification or Palomar acceptance.
