# Smooth extremizers require intervals of active frames

## Scope

Write `m(K)` for the least area of an enclosing right triangle and
`R(K)=m(K)/A(K)`. An oriented frame specifies which two perpendicular
support lines are the legs, including the choice of quadrant. Let
`m_theta(K)` be the least enclosing right-triangle area in that frame.

The following are hand-proof structural restrictions on a possible local
or global maximizer. They do **not** identify the unrestricted sharp
constant or reduce every maximizer to the four-anchor roof class.

1. If the boundary is `C^2` with strictly positive curvature, a local
   maximizer has a nonempty open interval of frames for which
   `m_theta(K)=m(K)`.
2. If its support function is real analytic and its curvature is strictly
   positive, every frame is active: `m_theta(K)` is constant in `theta`.
3. If every frame is active and the optimal aspect is independent of the
   frame, the body is a disk, up to translation and scale. This third
   statement does not require analyticity.
4. A disk is not a local maximizer. An explicit constant-width deformation
   has a strictly larger ratio arbitrarily close to it.

Consequently an analytic positively curved maximizer, if one exists, must
have a constant frame-area function and a genuinely varying optimal
aspect. No proof that such bodies are impossible is supplied.

## 1. Regularity of the optimum in an oriented frame

Let

\[
u_\theta=(\cos\theta,\sin\theta),\qquad v_\theta=Ju_\theta.
\]

The two leg support lines define nonnegative coordinates

\[
X_\theta(z)=z\cdot u_\theta+h_K(-u_\theta),\qquad
Y_\theta(z)=z\cdot v_\theta+h_K(-v_\theta).
\]

The point-product construction gives

\[
m_\theta(K)=2\max_{z\in K}X_\theta(z)Y_\theta(z).
\tag{1}
\]

The maximizing point `z_theta` is unique. The maximum is positive, so its
coordinates are positive; on that quadrant the function
`log X + log Y` is strictly concave. Two distinct maximizers would give
a strictly larger value at their midpoint.

The point lies on the boundary because the gradient of this logarithm
does not vanish. At the maximum its gradient is a positive multiple of
the outward normal. If `s` is arc length and the boundary has positive
curvature `kappa`, then

\[
\frac{d^2}{ds^2}(\log X+\log Y)
=-\frac{(X')^2}{X^2}-\frac{(Y')^2}{Y^2}
  -\kappa\left|\nabla(\log X+\log Y)\right|<0.
\tag{2}
\]

Thus the stationary point is nondegenerate. The implicit function theorem
makes `z_theta`, its outward normal angle `psi(theta)`, and its optimal
aspect `s(theta)=X_theta(z_theta)/Y_theta(z_theta)` continuously
differentiable for a `C^2` positively curved boundary. They are real
analytic when the support function is real analytic. In particular,
`m_theta(K)` is real analytic in the latter case. Local branches join
globally because the maximizing point is unique.

The hypotenuse contact is exactly `z_theta`, and the actual enclosing
triangle in each frame is unique: its leg intercepts are `2X_theta(z_theta)`
and `2Y_theta(z_theta)`.

## 2. A local maximizer has an interval of active frames

Let

\[
E=\{\theta:m_\theta(K)=m(K)\}.
\]

This is a nonempty compact subset of the angle circle. The
[contact-hull theorem](sharp-global-analysis.md#2-every-extreme-point-must-be-used-by-an-active-triangle)
says that a local maximizer is the convex hull of all contact faces of its
active enclosing triangles. For a smooth strictly convex body, every
boundary point is extreme and has a unique outward normal. Therefore the
active contact normal directions must cover the whole circle:

\[
S^1=(E+\pi)\ \cup\ (E-\pi/2)\ \cup\ \psi(E).
\tag{3}
\]

We use an elementary one-dimensional regularity fact: if `E` is compact
and nowhere dense, and `psi` is `C^1`, then `psi(E)` is nowhere dense.
Here is a proof. The image of the critical set `{psi'=0}` has measure zero.
For an elementary justification, cover that compact set by an open set on
which `|psi'|<epsilon`; summing the lengths of its component intervals
bounds the image length by `epsilon` times the total domain length. Let
`epsilon` tend to zero. Away from the critical set, use countably many
compact intervals on which `psi` is a diffeomorphism. Each maps its
intersection with `E` to a compact nowhere dense set. Thus `psi(E)` is
meagre; since it is also compact, it has empty interior.

If `E` had empty interior, it would be nowhere dense. All three sets on
the right of (3) would then be nowhere dense, which cannot cover a circle.
Hence `E` has nonempty interior. This proves the first structural result.

## 3. Analyticity forces every frame to be active

For an analytic positively curved local maximizer, Section 2 gives an open
interval on which the analytic function `m_theta(K)-m(K)` vanishes.
The identity theorem makes it identically zero on the angle circle.

There is also a direct proof: a nonconstant real-analytic function on a
compact circle has only finitely many global minima. Equation (1) would
then give only finitely many active triangles; the contact-hull theorem
would make the body a polygon, contradicting its positive curvature.

This provides a concrete improving deformation whenever the analytic
frame function is nonconstant. There are finitely many active contacts;
shave a sufficiently small cap away from them. The support values on a
neighborhood of the active normals remain unchanged, and compactness gives
a positive gap at the other triangle parameters. For a sufficiently small
cap, `m` is unchanged while area decreases. The full gap argument is in
the cited contact-hull proof.

## 4. Constant frame area and constant aspect force a disk

For a support function `h`, set

\[
L_{\theta,s}(h)=
\frac{h(\theta+\pi)+s h(\theta-\pi/2)
+\sqrt{1+s^2}\,h(\theta+\arctan s)}{\sqrt{2s}}.
\tag{4}
\]

The square root of (1) is `min_{s>0} L_{theta,s}(h)`.
Suppose that it has a constant value `f` and that one fixed `s_0>0`
minimizes it for every `theta`. Then

\[
L_{\theta,s_0}(h)=f,\qquad
\partial_s L_{\theta,s}(h)|_{s=s_0}=0
\quad\hbox{for every }\theta.
\tag{5}
\]

Average the second identity over `theta`. The mean support value is
positive, so

\[
\left.\frac{d}{ds}
\frac{1+s+\sqrt{1+s^2}}{\sqrt{2s}}\right|_{s=s_0}=0.
\]

After multiplication by the positive factor `2s sqrt(2s)`, the derivative
has numerator

\[
(s-1)\left(1+\frac{s+1}{\sqrt{1+s^2}}\right).
\]

Consequently `s_0=1`.

For the Fourier mode `e^{in phi}`, the multiplier of (4) is

\[
A_n(s)=\frac{(-1)^n+s(-i)^n
+\sqrt{1+s^2}\,e^{in\arctan s}}{\sqrt{2s}}.
\tag{6}
\]

For each nonzero frequency, (5) requires

\[
\widehat h(n)A_n(1)=0,\qquad
\widehat h(n)A'_n(1)=0.
\]

The first multiplier vanishes only at `n congruent to 1 or -1 modulo 8`.
At those frequencies direct differentiation gives

\[
\begin{aligned}
n\equiv1\pmod8:&\qquad
A'_n(1)=\frac{(n-1)(-1+i)}{2\sqrt2},\\
n\equiv-1\pmod8:&\qquad
A'_n(1)=\frac{(n+1)(1+i)}{2\sqrt2}.
\end{aligned}
\tag{7}
\]

Thus the only surviving nonconstant Fourier modes are `n=1,-1`, which
are translations. The support function has the form

\[
h(\phi)=r+a\cos\phi+b\sin\phi,\qquad r>0.
\]

The body is a disk. This argument only needs enough regularity to
differentiate (4) in `s`; Fourier coefficient identities themselves can
be obtained by integration and do not require termwise convergence.

## 5. An explicit deformation increases the disk's ratio

Take

\[
h_\varepsilon(\phi)=1+\varepsilon\cos7\phi,
\qquad |\varepsilon|<1/48.
\tag{8}
\]

It is an analytic support function with strictly positive curvature
radius

\[
h_\varepsilon+h''_\varepsilon
=1-48\varepsilon\cos7\phi>0.
\]

Its width is constantly two. The support-function area formula gives

\[
A(K_\varepsilon)=\frac12\int_0^{2\pi}
h_\varepsilon(h_\varepsilon+h''_\varepsilon)\,d\phi
=\pi(1-24\varepsilon^2).
\tag{9}
\]

Write

\[
a=1+\sqrt2,\qquad b=\frac{2+\sqrt2}{4}.
\]

For the unit disk, `L_0(s)=(1+s+sqrt(1+s^2))/sqrt(2s)` has its
unique minimum at `s=1`, with `L_0(1)=a` and `L_0''(1)=b`.
For (8),

\[
L_{\theta,s}(h_\varepsilon)
=L_0(s)+\varepsilon\operatorname{Re}(e^{7i\theta}A_7(s)).
\]

Equations (6)--(7) give

\[
A_7(1)=0,\qquad A'_7(1)=2\sqrt2(1+i),\qquad |A'_7(1)|=4.
\]

Put `beta(theta)=Re(e^{7i theta}A'_7(1))`. Uniform Taylor expansion
at the nondegenerate minimum gives

\[
s_\varepsilon(\theta)
=1-\frac{\varepsilon\beta(\theta)}b+O(\varepsilon^2),
\]

\[
\min_s L_{\theta,s}(h_\varepsilon)
=a-\frac{\varepsilon^2\beta(\theta)^2}{2b}
+O(\varepsilon^3).
\tag{10}
\]

For completeness, these expansions cover the global aspect minimum.
Since `|A_7(s)|<=L_0(s)`, one has
`L_{theta,s}(h_epsilon)>=(1-|epsilon|)L_0(s)`. Outside any fixed
neighborhood of one, `L_0` has a uniform positive gap above `a` and tends
to infinity at both aspect endpoints. At `s=1` the perturbed value is
exactly `a`. Thus every minimizing aspect lies in that neighborhood for
small enough `epsilon`. There the implicit-function theorem and compactness
of the angle circle give the uniform remainders in (10).

Since `max beta^2=16`, minimizing (10) also over `theta` yields

\[
\sqrt{m(K_\varepsilon)}=a-\frac8b\varepsilon^2
+O(\varepsilon^3),
\]

\[
m(K_\varepsilon)=3+2\sqrt2-32\sqrt2\,\varepsilon^2
+O(\varepsilon^3).
\]

Combining this with (9) gives

\[
\boxed{
R(K_\varepsilon)
=\frac{3+2\sqrt2}{\pi}
+\frac{72+16\sqrt2}{\pi}\varepsilon^2
+O(\varepsilon^3).
}
\tag{11}
\]

The quadratic coefficient is strictly positive, proving that the disk is
not a local maximizer, even within analytic positively curved
constant-width bodies.

## Remaining obstruction

The results above do not exclude a smooth maximizer with a continuum of
active frames and a varying optimal aspect. Nor do they exclude a
nonanalytic smooth maximizer, one with corners, or one with flat faces.
In particular they do not establish the missing implication that a global
maximizer can be deformed into the fixed four-anchor class without
decreasing `R`.

Another possible structural lemma would be `R<=2` for Minkowski sums of
right triangles. Together with the earlier curvature balance, it would
exclude strictly convex maximizers. No proof or counterexample to that
auxiliary assertion was obtained here; it is not a premise of any result
above.

No Lean source, compilation, build, numerical optimization, or external
certificate is used in these proofs.
