# Exact optimality with fixed contacts, and a general curvature condition

## Results and scope

Let `m(K)` be the minimum area of a containing right triangle, let `A(K)`
be area, and put `R(K)=m(K)/A(K)`. The exact rational-parameter body
`K₀` in [continuum-sharp-candidate.md](continuum-sharp-candidate.md)
satisfies `m(K₀)=2M₀` and `R(K₀)>2.02648738`.

This note proves two further results.

1. There is an explicit trapezoid `P₄` and an explicit pentagon `Q`, with
   `P₄ ⊂ K₀ ⊂ Q`, such that **K₀ is the unique maximizer of R among all
   convex bodies L with P₄ ⊂ L ⊂ Q**. Competitors need not be symmetric or
   smooth, and their minimum triangle area need not equal `2M₀`.
2. Every unrestricted local maximizer satisfies a curvature-measure
   obstacle condition. This includes bodies with flat faces and corners.
   For a strictly convex maximizer the obstacle vanishes, giving the same
   measure balance previously proved only under positive smooth curvature.

The first result closes an infinite-dimensional class with fixed contact
geometry. It does **not** reduce unrestricted bodies to that class. The
second result is necessary, not sufficient. Neither determines the sharp
unrestricted constant.

All proofs below are mathematical arguments. The optional Python program
replays the rational comparisons and separately explores a numerical
first-variation condition. No Lean compilation or kernel verification is
claimed.

## 1. The four anchors and the cage

Use the exact parameters

\[
b=\frac{273}{250},\qquad h=\frac{29391}{20000},\qquad
B=b+1,\quad d=b-1,\quad r=d/h,
\]

\[
M_0=\frac{2bh(h^2-d^2)}{h^2+d^2}
=\frac{6903991800306783}{2168041202500000}.
\tag{1}
\]

The anchors and their convex hull are

\[
a_\pm=(\pm1,0),\qquad s_\pm=(\pm b,h),\qquad
P_4=\operatorname{conv}\{a_-,a_+,s_-,s_+\}.
\]

Its area is

\[
A_c:=A(P_4)=Bh=\frac{15371493}{5000000}.
\tag{2}
\]

For a parameter `M`, write

\[
H_M(t)=\frac{M(1+t^2)}{B-ht}-t,\qquad
x_M(t)=H'_M(t)
=\frac{M(2Bt-ht^2+h)}{(B-ht)^2}-1.
\tag{3}
\]

Let `tₛ=tₛ(M₀)` be the smaller positive root of

\[
P_M(t)=(M+hB)t^2+(h^2-B^2)t+M-hB.
\tag{4}
\]

The cage is the intersection of five closed half-planes:

\[
Q=\{(x,y):y\ge0,\ |x|\le1+ry,
\ y+t_s|x|\le H_{M_0}(t_s)\}.
\tag{5}
\]

Since `P_{M₀}(tₛ)=0`, one has `H_{M₀}(tₛ)=h+btₛ`. Thus `Q`
is the pentagon with the four anchors and apex `(0,H_{M₀}(tₛ))`.
The construction and tangent calculations in the continuum note give

\[
P_4\subset K_0\subset Q,\qquad
0<t_s<r<\frac1{10},\qquad x_{M_0}(t_s)<\frac9{25}.
\tag{6}
\]

### The cage has the same minimum triangle area

Set

\[
u=\frac{(h,d)}{\sqrt{h^2+d^2}},\qquad
v=\frac{(-d,h)}{\sqrt{h^2+d^2}},\qquad
s=\frac{2bh}{h^2-d^2}.
\]

The support of `Q` at `−u` is its left flank, and the support at `−v`
contains `a₊`. The normal

\[
u+sv\quad\hbox{is proportional to}\quad(h-sd,d+sh)
\]

belongs to the normal cone of the right shoulder. Indeed, direct rational
comparison gives

\[
s<2,\qquad h-sd>\frac45,\qquad
t_s(d+sh)<\frac1{10}(d+sh)<\frac45.
\]

These inequalities place it between the right-flank normal and the
right-roof normal. The three supporting lines therefore give the same
triangle for `P₄`, `K₀` and `Q`. Its area is

\[
2\left(\frac{2bh}{\sqrt{h^2+d^2}}\right)
\left(\frac{h^2-d^2}{\sqrt{h^2+d^2}}\right)=2M_0.
\]

Since `m(K₀)=2M₀` and `K₀ ⊂ Q`, this proves

\[
m(Q)=2M_0.
\tag{7}
\]

## 2. Auxiliary roofs for smaller triangle area

Throughout Sections 2–5 let

\[
\frac{31}{10}\le M\le M_0,\qquad X=\frac9{25}.
\]

Define `f_M(x)>1`, for `0≤x≤1`, by

\[
F_M(x,f_M(x))=0,\qquad
F_M(x,y)=(x^2+y^2-1)^2+8My-4M^2.
\tag{8}
\]

Define the outer graph by

\[
p_M(x)=\frac{2\sqrt{M(B^2+h^2)[M+h(x+1)]}
-B[h(x+1)+2M]}{h^2}.
\tag{9}
\]

Equivalently, it is the positive root in `y` of

\[
G_M(x,y)=[B(x+1)+hy]^2-4M[M+h(x+1)-By]=0.
\tag{10}
\]

The auxiliary body is

\[
K_M=\operatorname{conv}\left(P_4\cup
\{(\pm x,f_M(x)),(\pm x,p_M(x)):0\le x\le1\}\right).
\tag{11}
\]

No equality `m(K_M)=2M` is needed or asserted for these auxiliary bodies.
Their role is to be forced subsets of competitors with `m(L)=2M`.

### Elementary properties

The root in (8) exists and is unique: `F_M(x,1)<0`, while
`F_{M,y}>0` for `y≥1`. It satisfies

\[
1<f_M(x)\le f_M(0)=\sqrt{2M}-1<1.53<M.
\tag{12}
\]

With `y=f_M(x)`, `q=x²+y²−1` and `D=yq+2M`, differentiation gives

\[
f'_M=-\frac{xq}{D},\qquad
-f''_M=\frac{q(1+(f'_M)^2)}D+\frac{8M^2x^2}{D^3}>0,
\qquad
\partial_M f_M=\frac{2(M-y)}D>0.
\tag{13}
\]

For the parabola, `G_M(x,0)<0` because `B<M` and `x+1≤2`;
also `G_{M,y}>0` for `y≥0`. Hence `p_M(x)>0`. The parametrization

\[
x=x_M(t),\qquad p_M(x)=H_M(t)-tx,
\qquad H''_M(t)=\frac{2M(B^2+h^2)}{(B-ht)^3}>0
\tag{14}
\]

has `t<B/h`, and gives

\[
p'_M(x)=-t,\qquad p''_M(x)=-1/H''_M(t)<0,
\qquad \partial_Mp_M(x)=\frac{1+t^2}{B-ht}>0.
\tag{15}
\]

The root signs in Section 4 imply

\[
f_M(1)<1.43<h,\qquad p_M(1)<h,\qquad x_M(0)>0.
\tag{16}
\]

In particular, `p'_M(0)>0`. Both graphs move upward with `M`.

### The endpoint body is the original body

In the definition of `K₀` in the continuum note, the outer generating
arc is `x_{M₀}(0)≤x≤x_{M₀}(tₛ)`. The extended graph in (11) adds
no points outside that body.

For the initial part, `x_{M₀}(0)<1/10`, and

\[
p_{M_0}(x)\le M_0/B<1.5227
<f_{M_0}(1/10)\le f_{M_0}(x)
\quad(0\le x\le x_{M_0}(0)).
\]

For the remaining part, concavity places the graph below its tangent
through `s₊` at `x_{M₀}(tₛ)`. Points below these upper segments and
above `y=0`, with `|x|≤1`, already belong to the original convex hull.
Reflection handles the other half. Thus

\[
K_{M_0}=K_0.
\tag{17}
\]

Monotonicity of the generators, together with the fixed base segment,
also proves `P₄ ⊂ K_M ⊂ K₀ ⊂ Q`.

## 3. A competitor must contain its auxiliary roof

### Forced-envelope lemma

If `P₄ ⊂ L ⊂ Q` and `m(L)=2M`, where `31/10≤M≤M₀`, then

\[
K_M\subset L.
\tag{18}
\]

#### Support-functional fact

For perpendicular unit vectors `u,v` with `v=Ju`, and `s>0`, write

\[
L_{u,s}(k)=\frac{k(-u)+s k(-v)+k(u+sv)}{\sqrt{2s}},
\]

where `k` is a positively homogeneous support function. Tightening the
three triangle sides gives

\[
\sqrt{m(L)}=\min_{u,s}L_{u,s}(h_L).
\tag{19}
\]

Therefore every such functional is at least `√(2M)` for the body `L`.
If two of its three support values are fixed by the cage, this inequality
gives a lower bound for the remaining support value.

#### Central supporting points

Take `z=(x,f_M(x))`, `0≤x≤1`, and put `y=f_M(x)`. There is a unique
`θ∈(0,π/4]` with

\[
\cos2\theta=\frac{xy}{M-y},\qquad
\sin2\theta=\frac{1-x^2+y^2}{2(M-y)}.
\tag{20}
\]

The two expressions have squares summing to one by (8). Set
`u=(cos θ,sin θ)`, `v=(-sin θ,cos θ)`, and

\[
U=(z-a_-)\cdot u,\qquad V=(z-a_+)\cdot v.
\]

Both are positive and `UV=M`. Substitution from (20) gives the explicit
gradient identity

\[
Vu+Uv=\frac{(xq,D)}{2(M-y)},
\]

so this vector is normal to the central graph at `z`, with positive
vertical component.
Choose `s=U/V`. With leg supports at the two base anchors and hypotenuse
through `z`, the functional in (19) is exactly `√(2M)`.

The matching angle decreases with `x`; the calculation is

\[
\frac{d}{dx}\arg\left(xy+i\frac{1-x^2+y^2}{2}\right)
=\frac{-y(x^2+y^2+1)+xqf'_M(x)}{2(M-y)^2}<0.
\]

At the endpoint,

\[
\tan\theta(1)=\frac{f_M(1)}{\sqrt{4+f_M(1)^2}+2}
>\sqrt5-2>\frac15>r.
\]

Thus `−u` and `−v` belong to the two base normal cones of `Q`.
Their support values are fixed at the anchors for every cage body `L`.
Whenever `z` supplies an upper support of `K_M`, inequality (19) forces
`h_L` at that normal to be at least the support value at `z`.

#### Parabolic supporting points

By reflection it is enough to consider a normal `(t,1)` with `t≥0`.
If the support of `K_M` comes from the parabola rather than an anchor,
its abscissa is interior to `(0,1)`: the derivative at zero is positive,
and (16) makes the shoulder strictly dominate the endpoint at one.
Consequently `t=-p'_M(x)≥0`.

Let `t_s(M)` be the smaller positive root of (4), and put
`x_s(M)=x_M(t_s(M))`. The root signs in Section 4 give

\[
0<t_s(M)\le t_s(M_0)<r,\qquad
0<x_s(M)\le x_s(M_0)<X.
\tag{21}
\]

The quantity

\[
p_M(x)+(b-x)p'_M(x)-h
\]

has derivative `(b-x)p''_M(x)<0` and vanishes at `x_s(M)`.
For a parabolic point to beat the shoulder at normal `(t,1)`, this
quantity must be nonnegative. Thus `x≤x_s(M)` and `t≤t_s(M)<r`.

Use the frame

\[
u=\frac{(-1,t)}{\sqrt{1+t^2}},\qquad
v=\frac{(-t,-1)}{\sqrt{1+t^2}}.
\]

The support at `−u` is fixed at `s₊`. Put

\[
U=B-ht,\qquad V=\frac{M(1+t^2)}{B-ht},\qquad s=U/V.
\]

Here `U≥2` and `0<V<2`. The hypotenuse normal is proportional to
`(-V-tU,tV-U)`. It lies in the left-base normal cone, because

\[
U(1-rt)-V(r+t)>2(1-1/100)-2(1/5)>0.
\]

Hence its support is fixed at `a₋`. At the remaining leg, the target
support value from the parabola is `H_M(t)/√(1+t²)`. These three values
give `L_{u,s}=√(2M)`, since `UV=M(1+t²)`. Inequality (19) therefore
forces `h_L(t,1)≥H_M(t)` whenever this graph supplies the support.

#### All directions

For normals with nonpositive vertical component the base anchors dominate
all moving graph points, since `|x|≤1` and `y>0`. For upper normals,
reflection gives `(t,1)` with `t≥0`. A maximizing generator is an anchor,
a central point, or a parabolic point; the preceding arguments cover all
three cases. Thus `h_L≥h_{K_M}` in every direction, proving (18).

In particular,

\[
m(L)=2M_0\quad\Longleftrightarrow\quad K_0\subset L
\qquad(P_4\subset L\subset Q).
\tag{22}
\]

The forward implication is (18), and the reverse implication follows
from `m(K₀)=m(Q)=2M₀` and monotonicity.

## 4. Uniform truncation and speed bounds

Only generators with `|x|≤X=0.36` are needed in (11). On that interval
their upward speed as `M` increases is less than `3/5`. The estimates
below establish both facts uniformly on `31/10≤M≤M₀`.

All finite decimals in this section are rational numbers. The scalar
root signs are direct substitutions in the displayed polynomials; they
are also replayed with exact fractions by `--cage-audit` in
[stationarity_exploration.py](../../research/unrestricted/stationarity_exploration.py).

### Central estimates

One has

\[
3.1\le M\le M_0<3.185,\qquad
1.4<f_M(x)<1.53\quad(0\le x\le X).
\tag{23}
\]

For the lower root bound it suffices to substitute
`F_{3.1}(X,1.4)<0`; for the upper bound use
`F_{M₀}(0,1.53)>0`. Monotonicity in `x` and `M` then gives (23).
Consequently

\[
0.96<q<1.4705,\qquad 7.544<D<8.619865.
\]

Writing `a=∂_M f_M=2(M-y)/D`, direct comparison gives

\[
\frac{2(3.1-1.53)}{8.619865}>0.36,
\qquad
\frac{2(3.185-1.4)}{7.544}<0.6,
\quad\hbox{so}\quad 0.36<a<0.6.
\tag{24}
\]

Let `t_M(x)=-f'_M(x)=xq/D`. At fixed `x`,

\[
\partial_Mt_M(x)
=\frac{x\{a(4My-q^2)-2q\}}{D^2}
<\frac{X(0.6)4(3.185)(1.53)}{7.544^2}<0.1.
\tag{25}
\]

The shoulder surplus over the tangent at `X` is

\[
S(M)=h-f_M(X)+(b-X)t_M(X).
\]

Equations (24)–(25) show

\[
S'(M)<-0.36+0.1(b-X)<0.
\]

The rational root bracket

\[
1.5131536052164<f_{M_0}(X)<1.5131536052165
\tag{26}
\]

follows by substituting its endpoints in `F_{M₀}(X,y)`.
Using the upper endpoint for the subtractive `f` term and denominator,
and the lower endpoint for the numerator of `t`, gives `S(M₀)>0.0003`.
Thus `S(M)>0` throughout the parameter interval. Concavity now places
the entire central tail `X≤x≤1` below the segment joining
`(X,f_M(X))` to `s₊`. As the tail is above the base segment, it is
redundant in the convex hull.

### Parabolic estimates

Direct rational substitutions give

\[
P_{3.1}(0)>0,\qquad P_{M_0}(r)<0.
\]

Since `∂_M P_M(t)=1+t²>0`, every `P_M` has its smaller root in `(0,r)`.
At that root `P'_M<0`, so

\[
t_s'(M)=-\frac{1+t_s(M)^2}{P'_M(t_s(M))}>0.
\]

The function `x_M(t)` increases in both `M` and `t` for `t≥0`.
Together with `x_{3.1}(0)>0` and the endpoint bound in (6), this proves
(21). Its tangent at `x_s(M)` passes through `s₊`; strict concavity
places the whole tail `X≤x≤1` below that retained point-to-shoulder
segment. Thus this tail too is redundant.

For `0≤x≤X`, the parameter in (14) lies in `(-0.1,0.1)`, by the
direct comparisons

\[
x_{M_0}(-0.1)<0,\qquad x_{3.1}(0.1)>X.
\]

At the negative endpoint, the needed monotonicity in `M` follows from
`h-B/5-h/100>0`, the numerator of `∂_M x_M(-0.1)`.
Equation (15) therefore gives

\[
0<\partial_Mp_M(x)<\frac{1.01}{B-0.1h}<0.6.
\tag{27}
\]

For completeness, the other endpoint comparisons used above are

\[
\begin{gathered}
F_{3.1}(1,1)<0<F_{M_0}(1,1.43),\qquad G_{M_0}(1,h)>0,\\
0<x_{3.1}(0)\le x_{M_0}(0)<0.1,\\
M_0/B<1.5227,\qquad F_{M_0}(0.1,1.5227)<0.
\end{gathered}
\tag{28}
\]

They prove (16) and the initial-arc claim preceding (17).

## 5. Exact ratio optimality in the whole cage

Write `A₀=A(K₀)` and `Δ=M₀−M≥0`. After Section 4's truncation, the
only moving generators have `|x|≤X` and move vertically by at most
`ε=(3/5)Δ`. The four anchors stay fixed.

Let `U_M(x)` be the upper boundary height of `K_M`. Represent
`(x,U_{M₀}(x))` as a convex combination of fixed anchors and moving
generators, and let `w` be the total weight on the latter. Replacing each
moving generator by its same-abscissa version at parameter `M` gives
a point of `K_M` with the same abscissa and height loss at most `εw`.

For `|x|≤X`, use `w≤1`. For `X≤x≤b`, every moving abscissa is at most
`X`, and every fixed abscissa is at most `b`; hence
`x≤wX+(1-w)b` and `w≤(b-x)/(b-X)`. Reflection gives the analogous
bound on the other side. Thus

\[
0\le U_{M_0}(x)-U_M(x)
\le\frac35\Delta
\min\left(1,\frac{b-|x|}{b-X}\right).
\]

All lower boundaries are the same base and flanks: the generators lie
above `y=0` at `|x|<1`, and the bodies lie in the cage. Integration gives

\[
A_0-A(K_M)\le\kappa(M_0-M),\qquad
\kappa=\frac35(b+X)=\frac{1089}{1250}.
\tag{29}
\]

Indeed, the integral of the displayed tapered weight over `[-b,b]` is
`2X+(b-X)=b+X`.

### Fixed-cage theorem

For every convex body `L` with `P₄ ⊂ L ⊂ Q`,

\[
\boxed{\qquad R(L)\le R(K_0),\qquad
R(L)=R(K_0)\ \Longleftrightarrow\ L=K_0.\qquad}
\tag{30}
\]

**Proof.** By (7), write `m(L)=2M` with `M≤M₀`. If `M≤3.1`, the
fixed trapezoid already gives

\[
R(L)\le\frac{6.2}{A_c}<2.02<2.02648738<R(K_0).
\tag{31}
\]

If `3.1≤M<M₀`, the forced-envelope lemma and (29) give

\[
R(L)\le\frac{2M}{A(K_M)}
\le\frac{2M}{A_0-\kappa(M_0-M)}
<\frac{2M_0}{A_0}.
\tag{32}
\]

The denominator is positive, because direct rational comparison gives
`κM₀<A_c≤A₀`. The same strict inequality proves the last comparison
in (32) by cross multiplication.

Finally, if `M=M₀`, (22) gives `K₀⊂L`, hence `A(L)≥A₀`. Equality
of areas forces equality of convex bodies: a point of `L\K₀`, together
with an interior disk of `K₀`, would otherwise add a set of positive
area. This proves (30). QED.

This theorem includes changes to all free roof points, replacement of
curves by arbitrary convex arcs, nonsymmetric perturbations, and changes
of the minimum triangle area. Moving the four anchors or relaxing the
five cage supports remains outside its hypotheses.

## 6. A curvature obstacle for unrestricted extremizers

This section is independent of the fixed-cage theorem. Let `K` be any
full-dimensional planar convex body, translated so its interior contains
the origin. Write `k(φ)=h_K(cos φ,sin φ)` and

\[
\rho=k''+k,
\]

where derivatives are distributions. This is the nonnegative curvature
measure; its atoms are the lengths of flat faces. It has zero vector
first moment. Put `f=√m(K)` and let `𝓜` be the compact active set of
triangle parameters in (19).

For `τ=(u,s)`, with `v=Ju` and `w=(u+sv)/√(1+s²)`, set

\[
\mu_\tau=
\frac{\delta_{-u}+s\delta_{-v}+\sqrt{1+s^2}\,\delta_w}{\sqrt{2s}}.
\tag{33}
\]

Thus `L_τ(k)=∫k dμ_τ`. Each `μ_τ` has zero vector first moment.

Use the periodic Green kernel

\[
G(\phi)=\frac{(\pi-\phi)\sin\phi}{2\pi}
-\frac{\cos\phi}{4\pi},\qquad0\le\phi\le2\pi.
\tag{34}
\]

It is continuous and even on the circle. Its derivative has jump one at
zero, and direct differentiation away from zero gives

\[
G''+G=\delta_0-\pi^{-1}\cos\phi.
\]

Consequently `(G*η)''+G*η=η` for every finite signed measure `η` with
zero vector first moment. In particular `k−G*ρ` is a first harmonic,
representing translation.

### Necessary obstacle theorem

If `K` is a local maximizer of `R` in the Hausdorff topology, there are
a probability measure `λ` on `𝓜` and a vector `ν∈ℝ²` such that, with

\[
\overline\mu=\frac{2A(K)}f\int_{\mathcal M}\mu_\tau\,d\lambda(\tau),
\qquad
g(\phi)=k(\phi)-(G*\overline\mu)(\phi)
-\nu\cdot(\cos\phi,\sin\phi),
\]

one has

\[
\boxed{\quad g\ge0,\qquad g=0\text{ on }\operatorname{supp}\rho,
\qquad g''+g=\rho-\overline\mu.\quad}
\tag{35}
\]

#### Proof

Consider every finite signed measure `η` with zero vector first moment
whose negative part satisfies `η⁻≤cρ` for some finite `c`. These
measures form a convex cone `𝓣`. For each `η∈𝓣`, put `q=G*η`.
Then `ρ+tη≥0` for all sufficiently small positive `t`, so `k+tq` is
a support function. This uses the elementary support criterion
`k''+k≥0`; the resulting bodies remain full-dimensional and converge
uniformly to `K`.

The area formula and symmetry of `G` give the exact expansion

\[
A(k+tq)=A(K)+t\int k\,d\eta
+\frac{t^2}{2}\int q\,d\eta.
\tag{36}
\]

Let `a(η)=∫k dη` and `b_η(τ)=L_τ(q)`, a continuous function on
`𝓜`. There cannot be an `η∈𝓣` with `a(η)<0` and `b_η>0` everywhere
on `𝓜`. Compactness would make the latter inequality uniform. It
would persist on a neighborhood of `𝓜`; all other triangle parameters
in a fixed compact parameter domain have a positive gap above `f`.
Outside that domain the interior-disk aspect bound applies. Hence the
nearby body would have minimum triangle area at least `m(K)` and, by
(36), strictly smaller area, contradicting local maximality.

The cone
`{(a(η),b_η):η∈𝓣} ⊂ ℝ×C(𝓜)` is therefore disjoint from the open
convex cone `{(a,b):a<0,b>0}`. Separation gives a nonzero functional

\[
\alpha a-\int_{\mathcal M}b\,d\Lambda
\]

nonnegative on the first cone, where `α≥0` and `Λ` is a finite
positive measure. If `α=0`, the admissible dilation `η=ρ` gives
`b_ρ=f>0`, contradicting nonnegativity. Normalize to `α=1`.
Both `ρ` and `−ρ` are admissible, so

\[
\Lambda(\mathcal M)=\frac{2A(K)}f.
\tag{37}
\]

Writing `μ̄=∫μ_τ dΛ` and using symmetry of `G`, the separating
inequality becomes

\[
\int [k-G*\overline\mu]\,d\eta\ge0\qquad(\eta\in\mathcal T),
\quad\text{with equality for }\eta=\rho.
\tag{38}
\]

Every positive measure of zero vector first moment is admissible.
The following elementary moment-duality argument applies to the
continuous function `g₀=k−G*μ̄`. Take the convex hull of the graph
`{((cos φ,sin φ),g₀(φ))}` in `ℝ³`, and let `F(x)` be the lower
boundary height above `x` in the closed unit disk. This is a finite
convex function, and (38) implies `F(0)≥0`. A supporting affine plane
at the interior point zero gives some `ν` with

\[
g_0(\phi)=F(\cos\phi,\sin\phi)
\ge F(0)+\nu\cdot(\cos\phi,\sin\phi)
\ge\nu\cdot(\cos\phi,\sin\phi).
\]

Subtract this first harmonic. Then `g≥0`, while (38) and the zero
first moment of `ρ` give `∫g dρ=0`. Continuity forces `g=0` on
`supp ρ`. Applying `D²+1` gives the last equation in (35), and
normalizing (37) gives the claimed probability measure. QED.

### Strict convexity removes the obstacle

If a local maximizer `K` is strictly convex, it has no flat faces and
`ρ` has no atoms. In this case

\[
\boxed{\qquad
\rho=\frac{2A(K)}{\sqrt{m(K)}}
\int_{\mathcal M}\mu_\tau\,d\lambda(\tau).
\qquad}
\tag{39}
\]

To prove this, suppose `g>0` on a connected component `(a,b)`.
By (35) the interval is disjoint from `supp ρ`. Such an interval is
contained in the normal cone of a single boundary point and has length
less than `π`: a full-dimensional body contains an interior disk,
whose directions from that point have positive angular width.

Since `g''` is a finite signed measure, its derivative has one-sided
limits. At the minimum `g(a)=0`,
`g'_-(a)≤0≤g'_+(a)`. The derivative jump at `a` equals
`ρ{a}−μ̄{a}=−μ̄{a}≤0`. Hence both one-sided derivatives are zero.
On `(a,b)`, equation (35) now yields

\[
g(x)=-\int_{(a,x)}\sin(x-t)\,d\overline\mu(t)\le0
\qquad(a<x<b),
\]

because `x−a<π`. This contradicts positivity. Thus `g=0` everywhere,
proving (39). No differentiability or absolute continuity of `ρ` is
required.

For bodies with flat faces, the corresponding endpoint derivative jump
can be positive. The obstacle in (35) records that extra freedom. On a
corner interval of length less than `π`, zero endpoint values and the
equation `g''+g=−μ̄` imply `g≥0` by the positive Dirichlet Green kernel
for `−D²−1`. This is useful when seeking explicit certificates.

## 7. Numerical stationarity evidence and its limit

The default mode of
[stationarity_exploration.py](../../research/unrestricted/stationarity_exploration.py)
uses the numerically optimized roof parameters
`b≈1.0920021672677134`, `h≈1.46954842346277`, not the exact rational
pair in (1). It constructs candidate active-triangle measures as follows.

- Match curvature on each curved roof arc by the active family whose
  free support contact lies on that arc.
- Split the common-tangent face mass between the central and outer
  active families, with a share `κ∈[0,1]`.
- Add the outer-endpoint and flank active triangles, with unknown masses
  `j` and `q`, and impose obstacle complementarity at the base and flank.

At 100-point Gauss quadrature the resulting affine relations are

\[
j\approx0.3578956942+0.0183704134\kappa,\qquad
q\approx0.2329439332-0.0112860600\kappa.
\]

The corresponding face lengths are about `0.7341632533` and
`1.4724255389`. The masses are positive and below these lengths for
the sampled shares, and the sampled obstacle is nonnegative up to
floating-point error. These are numerical diagnostics, not an exact
certificate or a proof of local optimality.

Even an exact proof of (35) would establish only a necessary first-order
condition. There is also a geometric issue with promoting fixed
Minkowski-direction calculations to uniform local control when flat
faces can rotate. For a centered `a×b` rectangle `K` and its rotation
`K_ε`, with small positive `ε`, direct mixed-area calculation gives

\[
V(K,K_\varepsilon)=ab\cos\varepsilon
+\frac{a^2+b^2}{2}\sin\varepsilon.
\]

If `q=h_{K_ε}−h_K`, the quadratic signed area term is therefore

\[
A(q)=2ab(1-\cos\varepsilon)-(a^2+b^2)\sin\varepsilon
=-(a^2+b^2)\varepsilon+O(\varepsilon^2).
\]

It can be first order in a Hausdorff-small displacement, rather than
uniformly second order. A global proof still needs a structural
reduction or a finite-difference inequality controlling this freedom.

## 8. Reproduction and remaining step

The exact scalar replay is

```text
python research/unrestricted/stationarity_exploration.py --cage-audit
```

It uses rational arithmetic for the comparisons in Sections 1–5. Its
execution is optional: the proof consists of the formulas, root signs,
support inequalities and convex-hull estimate above. The numerical
obstacle mode is separate:

```text
python research/unrestricted/stationarity_exploration.py --quadrature 100
```

The decisive unresolved implication is that an unrestricted maximizer
can be placed, without decreasing its ratio, into a class with these
four anchors and five cage supports, or into a comparably tractable
class. The fixed-cage theorem supplies exact optimality after that
geometry is fixed; it does not supply the missing implication.
