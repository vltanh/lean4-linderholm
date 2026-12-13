# Hand proof of the sharp constant-width theorem

This companion replaces the 190-box global certificate and the residual interval meshes in the constant-width right-triangle manuscript. The replacement uses convexity, monotonicity, and explicitly positive polynomial expansions. All arithmetic data needed for the new finite checks are printed below; no optimizer, parameter mesh, or external program is a premise.

**Theorem.** For every planar convex body of positive constant width, the minimum area of a containing right triangle is at most the body's area multiplied by

$$
C_7=1.87596216939762040335\ldots.
$$

The constant is sharp. Equality holds precisely for regular Reuleaux heptagons, up to similarity. Together with the already analytic isosceles theorem, whose sharp constant is 1.8841974735258338…, this gives a hand-checkable proof of both sharp constant-width results.

This is a mathematical research proof, not a Lean formalization or an externally reviewed publication. The unrestricted Linderholm problem for convex bodies without constant width is outside its scope.

# 1. Exact constants and notation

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

The earlier analytic heptagon calculation proves that H²/S is its actual minimum right-triangle area. In particular it supplies attainment, rather than just a selected containing triangle.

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

# 2. Comparison triangles and analytic inputs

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

We retain three analytic results from the preceding manuscript:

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

These are the elementary octagonal projection, coefficient, and Cauchy–Schwarz inequalities from the analytic manuscript. No sharp rotor minimum is needed in the new global argument.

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

# 3. The near global range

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

# 4. The middle range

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

# 5. The farther range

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

# 6. Arithmetic data for the ten middle vertices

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

# 7. Polynomial proof of the four recovery inequalities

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

# 8. Printed positive-polynomial certificates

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

# 9. Completion and equality

Every width-one constant-width body lies in one of the following ranges.

| Seventh-harmonic deficit ε | Argument |
|---|---|
| 0≤ε≤1/160 | Existing analytic full-body local rigidity |
| 1/160≤ε≤1/20 | Parseval cutoff N=37 and six endpoint checks |
| 1/20≤ε≤3/40 | Parseval cutoff N=21 and six endpoint checks |
| 3/40≤ε≤1/6 | Four convex polygons and ten vertex comparisons |
| 1/6≤ε≤2/5 | One convex polynomial and two endpoint comparisons |
| ε≥2/5 | Existing analytic far-harmonic exclusion |

The three new global arguments are strict. Therefore equality can occur only in the local-rigidity range, where the earlier analytic theorem forces the regular Reuleaux heptagon. Its exact triangle calculation proves attainment. Rescaling the width gives the result up to similarity.

The global exclusion now uses twelve near-range, ten middle-range, and two farther-range arithmetic comparisons, together with the sixteen positive polynomial expansions on natural intervals. The former 190-box rational dual cover and the thousands of residual interval checks are no longer dependencies. All Fourier tails remain analytically bounded; arbitrary measurable curvatures are included.

The algebra and endpoint bounds were cross-checked with exact arithmetic during discovery. The proof itself is supplied by the displayed identities, monotonicity and convexity arguments, rational tables, and positive expansions. No checker output or unprovided computational certificate is invoked.

Research date: 12 December 2026.
