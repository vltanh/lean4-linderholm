# A hand proof of the two-cap inequality with constant \(12/5\)

## Result and scope

This note proves the scalar inequality

\[
 J(c,m)+J(1-c,m)\ge \frac{5m}{6}
 \qquad
 \left(\frac35\le m\le1,\quad0\le c\le1\right).
 \tag{1}
\]

Here \(J(c,m)\) is the infimum of the areas of concave upper caps above
the full horizontal chord at height \(c\), reaching height \(1\), with
both lower-corner product maxima at least \(m\). Set \(J(c,m)=+\infty\)
when there is no admissible cap; equivalently, the conclusion may be
read directly for any pair of actual admissible caps. The argument uses the
peak-sliding cap reduction established in the accompanying global upper
bound proof. All subsequent estimates are exact elementary algebra;
there is no numerical minimization or computer-assisted inequality.

Combined with that geometric reduction and the enclosing-triangle
construction from a corner product maximizer, (1) gives the unrestricted
upper bound

\[
 \boxed{C_*\le\frac{12}{5}.}
\]

This is an upper bound, not a determination of the sharp unrestricted
constant. It does not claim the stronger proposed two-cap inequality
\(J(c,m)+J(1-c,m)\ge8m/9\).

## 1. The cap reduction

Write \(H=1-c\). Every cap has area at least \(H/2\). If \(c<m\),
the peak-sliding reduction gives

\[
 J(c,m)\ge\frac12
 \inf_{m\le s\le t\le1}
 \max\left\{H,\;Ht+k_c(s)\left(\frac mt-c\right)\right\},
 \tag{2}
\]

where

\[
 k_c(s)=\frac{m-s+(1-c)s^2}{m-cs}.
 \tag{3}
\]

Only the lower-bound direction of (2) is needed. All denominators in
(2)--(3) are positive: \(m-cs\ge m-c>0\), and \(t\ge m>0\).

### A baseline estimate

For every \(0\le c\le1\) and \(1/2<m\le1\),

\[
 J(c,m)\ge
 \max\left\{\frac{1-c}{2},\;m-\frac{c(1+m)}2\right\}.
 \tag{4}
\]

To prove the second term, it suffices to consider
\(c<2-1/m\), because otherwise the first term is already at least the
second. This assumption implies \(c<m\), since
\(m-(2-1/m)=(1-m)^2/m\). The factorization

\[
 k_c(s)-m=
 \frac{(1-c)(s-m)\left(s-\frac{1-m}{1-c}\right)}{m-cs}
 \tag{5}
\]

shows \(k_c(s)\ge m\): indeed
\(c\le2-1/m\) implies \((1-m)/(1-c)\le m\le s\).
Consequently the second entry in (2) is at least
\((1-c)t+m^2/t-cm\). Its difference from
\(2m-c(1+m)\), multiplied by \(t\), is

\[
 (t-m)^2+ct(1-t)\ge0.
\]

This proves (4), including the cases \(c\ge m\) where no use of (2)
is needed.

### Converting a lower bound for \(k\) into area

Suppose \(c<m\), \(0<\kappa\le m\), and
\(k_c(s)\ge\kappa\) for every \(s\in[m,1]\). Because
\(m/t-c>0\), arithmetic--geometric mean gives

\[
\begin{aligned}
 (1-c)t+k_c(s)(m/t-c)
 &\ge (1-c)t+m\kappa/t-c\kappa\\
 &\ge2\sqrt{(1-c)m\kappa}-c\kappa\\
 &\ge\kappa\bigl(2\sqrt{1-c}-c\bigr).
\end{aligned}
\]

Therefore

\[
 J(c,m)\ge\kappa\left(\sqrt{1-c}-\frac c2\right).
 \tag{6}
\]

For \(0\le c\le1/2\), squaring nonnegative quantities shows

\[
 \sqrt{1-c}\ge1-\frac{3c}{5},
\]

since
\(1-c-(1-3c/5)^2=c(5-9c)/25\ge0\). Hence

\[
 J(c,m)\ge\kappa\left(1-\frac{11c}{10}\right)
 \qquad(0\le c\le1/2).
 \tag{7}
\]

## 2. Three rational lower bounds for \(k\)

We will use the following estimates:

| Range of \(m\) | Range of \(c\) | Lower bound valid for every \(m\le s\le1\) |
|---|---|---|
| \(3/5\le m\le1\) | \(0\le c\le1/2\) | \(k_c(s)\ge m-1/48\) |
| \(5/8\le m\le1\) | \(0\le c\le1/2\) | \(k_c(s)\ge m-1/128\) |
| \(16/25\le m\le1\) | \(0\le c\le3/5\) | \(k_c(s)\ge m-1/25\) |

Here each displayed range has \(c<m\), so the denominators are positive.

For completeness, all three follow from one elementary calculation. Set
\(\kappa=m-\delta\). Clearing the denominator in (3) gives

\[
 (m-cs)(k_c(s)-\kappa)
 =(1-c)s^2+\bigl(c(m-\delta)-1\bigr)s+m-m^2+m\delta.
 \tag{8}
\]

The right side decreases as \(c\) increases, because its coefficient
of \(c\) is \(s(m-\delta-s)\le0\). It is enough to replace \(c\)
by the upper endpoint \(C\). Denote the resulting polynomial by

\[
 P_C(m,s)=(1-C)s^2+\bigl(C(m-\delta)-1\bigr)s+m-m^2+m\delta.
\]

Put

\[
 T=\frac{1+C\delta}{2-C},\qquad
 Q(m)=m-m^2+m\delta-
       \frac{\bigl(1-C(m-\delta)\bigr)^2}{4(1-C)}.
 \tag{9}
\]

If \(m\ge T\), the vertex of \(s\mapsto P_C(m,s)\) is at or
to the left of \(s=m\). Consequently

\[
 P_C(m,s)\ge P_C(m,m)=\delta m(1-C)>0
 \qquad(s\ge m).
 \tag{10}
\]

If \(m_0\le m\le T\), completing the square gives
\(P_C(m,s)\ge Q(m)\). The coefficient of \(m^2\) in \(Q\) is
\(-(2-C)^2/[4(1-C)]<0\), so \(Q\) is concave. Its values on this
interval are therefore at least the smaller of its two endpoint values.
At the upper endpoint,

\[
 Q(T)=\delta T(1-C)>0.
\]

The remaining endpoint calculations are:

| \(C\) | \(\delta\) | \(m_0\) | \(T\) | \(Q(m_0)\) |
|---|---|---|---|---|
| \(1/2\) | \(1/48\) | \(3/5\) | \(97/144\) | \(71/460800\) |
| \(1/2\) | \(1/128\) | \(5/8\) | \(257/384\) | \(31/131072\) |
| \(3/5\) | \(1/25\) | \(16/25\) | \(128/175\) | \(0\) |

All three are nonnegative, proving the table of \(k\) estimates.
The third estimate is attained at
\((m,c,s)=(16/25,3/5,4/5)\); no strict inequality is needed.

## 3. Proof of the two-cap inequality

Reflecting vertically if necessary, assume \(0\le c\le1/2\), and
write

\[
 S=J(c,m)+J(1-c,m).
\]

We prove \(S\ge5m/6\) in four regions.

### Region I: \(3/5\le m\le5/8\)

Use \(\kappa=m-1/48\) in (7), and the baseline
\(J(1-c,m)\ge c/2\). Then

\[
 S\ge\kappa+\left(\frac12-\frac{11\kappa}{10}\right)c.
\]

The coefficient of \(c\) is negative throughout this region, so its
minimum for \(c\le1/2\) occurs at \(c=1/2\). Thus

\[
 S\ge\frac9{20}\left(m-\frac1{48}\right)+\frac14
   =\frac{9m}{20}+\frac{77}{320}.
\]

Subtracting \(5m/6\) gives
\(77/320-23m/60\), a decreasing affine function of \(m\). At
\(m=5/8\) it is \(1/960>0\).

### Region II: \(5/8\le m\le16/25\)

Repeat the preceding argument with \(\kappa=m-1/128\). It gives

\[
 S\ge\frac9{20}\left(m-\frac1{128}\right)+\frac14
   =\frac{9m}{20}+\frac{631}{2560}.
\]

After subtracting \(5m/6\), the minimum occurs at \(m=16/25\),
where the margin is \(221/192000>0\).

### Region III: \(16/25\le m\le1\) and \(2/5\le c\le1/2\)

Both \(c\) and \(1-c\) are at most \(3/5<m\). Apply (6) to
both caps with \(\kappa=m-1/25\):

\[
 S\ge\left(m-\frac1{25}\right)
       \left(\sqrt c+\sqrt{1-c}-\frac12\right).
 \tag{11}
\]

On the stated interval, \(c(1-c)\ge6/25\). Squaring the positive
sum of square roots therefore gives

\[
 \sqrt c+\sqrt{1-c}\ge\sqrt{2/5}+\sqrt{3/5}>
 \frac{63}{100}+\frac{77}{100}=\frac75.
\]

The strict rational comparisons follow directly by squaring:
\((63/100)^2<2/5\) and \((77/100)^2<3/5\). Equation (11) now gives

\[
 S>\frac9{10}\left(m-\frac1{25}\right).
\]

Its difference from \(5m/6\) is
\(m/15-9/250\ge1/150>0\).

### Region IV: \(16/25\le m\le1\) and \(0\le c\le2/5\)

Here \(m\ge5/8\) and \(c\le2/5\), so
\(c\le2-1/m\). Equation (5) gives \(k_c(s)\ge m\). Applying
(7) to this cap and (4) to the other cap yields

\[
 S\ge m\left(1-\frac{11c}{10}\right)+
 \max\left\{\frac c2,\frac{m-1+(1+m)c}{2}\right\}.
 \tag{12}
\]

For real numbers \(a,b\) and \(0\le c\le1\), their convex combination
\((1-c)a+cb\) is at most \(\max(a,b)\). In (12), the particular
combination with weights \(1-c,c\) simplifies to

\[
 (1-c)\frac c2+c\frac{m-1+(1+m)c}{2}
 =\frac{mc(1+c)}2.
\]

Consequently

\[
 S\ge m\left(1-\frac{3c}{5}+\frac{c^2}{2}\right)
 \ge\frac{21m}{25}\ge\frac{5m}{6}.
 \tag{13}
\]

The middle inequality follows from the exact factorization

\[
 1-\frac{3c}{5}+\frac{c^2}{2}-\frac{21}{25}
 =\left(\frac25-c\right)\left(\frac25-\frac c2\right)\ge0,
\]

and the final inequality follows from \(21/25-5/6=1/150>0\).
This proves Region IV without an additional subdivision, and completes
(1).

## 4. Consequence for the unrestricted enclosing-triangle problem

Normalize a diameter-aligned bounding rectangle to the unit square.
Let \(A\) be the normalized body area and \(M\) the least of its four
corner product maxima. A diameter supplies a full horizontal chord;
the top and bottom triangles on this chord show \(A\ge1/2\).
The two caps have total area \(A\), so the cap reduction gives

\[
 A\ge J(c,M)+J(1-c,M).
\]

The corner-product construction supplies an enclosing right triangle
of normalized area at most \(2M\). If \(M\le3/5\), then

\[
 \frac{2M}{A}\le4M\le\frac{12}{5}.
\]

If \(M\ge3/5\), (1) gives \(A\ge5M/6\), and therefore

\[
 \frac{2M}{A}\le\frac{12}{5}.
\]

The rectangle normalization scales both areas by the same factor and
preserves the right angle of these axis-parallel-leg triangles. Thus
the ratio bound also holds in the original Euclidean coordinates.

## Audit status

The rational identities and endpoint margins above have been checked
independently by exact arithmetic. The proof itself consists of the
displayed identities, completing a square, elementary concavity, and
the arithmetic--geometric mean inequality. No search output is used
as evidence for a universal claim. No Lean build, compilation, or CI
was run. The finite cap reduction remains a geometric prerequisite,
proved separately; this note does not replace that prerequisite by an
assumption presented as the main geometric theorem.
