# An adaptive enclosure for the asymmetric cap pentagon

## Statement and exact limitation

Let
\[
 \frac58\le m\le\frac34,\quad t=\sqrt m,\quad c=1-m,
 \quad 0\le q\le1,\quad0<e\le1,
\]
and let
\[
 P_e=\operatorname{conv}\{A=(0,ce),\ E=(q,0),\ B=(1,ce),
                              \ D=(t,te),\ C=(c,e)\}.
\]
Then there is an explicitly described enclosing right triangle with
\[
 \frac{\operatorname{area}(T)}{\operatorname{area}(P_e)}<\frac{11}{5}.
 \tag{1}
\]
This is a specified family of asymmetric pentagons suggested by the
paired-cap area relaxation. No classification of all minimizers of that
relaxation is asserted here. This is not a universal bound for arbitrary
convex bodies: no estimate transferring (1) to nearby bodies is asserted.
The physical vertical aspect is arbitrary in \((0,1]\); no affine-invariance
claim about right triangles is used.

Set
\[
 a=1-t,\quad b=t-c,\quad d=2t+m-2=b-a,\quad w=e^2,
 \quad A_0=mt+\frac{c^2}{2},\quad J=c^2+t(2m-1).
\]
Direct shoelace calculation gives \(\operatorname{area}(P_e)=eA_0\).
Useful uniform inequalities are
\[
 \frac{79}{100}<t<\frac78,\quad0<a<\frac{21}{100},\quad
 b>\frac{83}{200},\quad0<d<\frac12,
 \quad bc-am=a(mt-c)>0.                                      \tag{2}
\]
The coordinates \((x,y)\) used below are normalized coordinates; their
physical location is \((x,ey)\).

## 1. Bottom vertex in the left half: \(q\le1/2\)

Put \(\delta=1-q\) and use the two perpendicular physical coordinates
\[
 X=mt-ax-by,\qquad Y=bx-awy+acw.
\]
Here \(X=0\) is the line \(CD\), and \(Y=0\) passes through \(A\).
Every vertex has \(X,Y\ge0\): for \(Y\), the only non-immediate comparison is
\(Y(C)=bc-amw\ge bc-am>0\).
Define
\[
 L=b^2+a^2w,\quad \alpha=a\delta+bc,\quad\beta=b\delta-acw,
 \quad Z=cb^2+bJ\delta-acmdw.
\]
Both coefficients are positive by (2). The supporting line \(EB\), whose
inner half-plane is \(-cx+\delta y\ge-cq\), becomes
\[
 \beta X+\alpha Y\le Z.
\]
The determinant of the physical coordinate map is \(L/e\). Consequently
these three half-planes enclose a right triangle with ratio
\[
 F(\delta,w)=\frac{Z^2}{2A_0\alpha\beta L}.                    \tag{3}
\]
For fixed \(\delta\), \(Z\) is affine in \(w\), whereas
\(\beta L\) is a positive concave quadratic. The square-over-positive
function is convex, and decreases in its second variable; hence (3) is
convex in \(w\). Equivalently, the assertion follows directly from weighted
Cauchy--Schwarz and concavity of \(\beta L\).

For fixed \(w\), write \(Z=p+r\delta\), where
\[
 p=cb^2-acmdw>0,\quad r=bJ>0.
\]
Indeed, \(p\ge c(b^2-amd)=c(tb^2+a^3)>0\), using \(a+b=m\)
and \(d=b-a\). The denominator factor depending on \(\delta\) is
\[
 \alpha\beta=ab\delta^2+d_1\delta+d_0,
 \quad d_1=c(b^2-a^2w)>0,\quad d_0=-abc^2w\le0.
\]
After removal of positive factors, its derivative has sign
\[
 (r d_1-2pab)\delta+(2r d_0-pd_1).
\]
The constant term is strictly negative, so any interior critical point is
a minimum. It follows that the maximum in (3) is bounded by its four values
at
\[
 \delta\in\{1/2,1\},\qquad w\in\{0,1\}.
\]
The endpoint \(w=0\) is only a continuous algebraic limit; no degenerate
triangle is used. The four endpoint inequalities \(F<2\) are proved in
Section 4 below.

## 2. Bottom vertex in the right half, moderate or large aspect

Assume \(q\ge1/2\) and
\[
 w\ge w_0:=\frac{ac}{bm}.
\]
Use
\[
 X=mt-bx-ay,\qquad Y=ax-bwy-ac+bw.
\]
The coordinate directions are perpendicular in the physical plane;
\(X=0\) is the line \(DB\), and \(Y=0\) passes through \(C\).
All vertices have nonnegative coordinates. In particular
\[
 Y(A)=bmw-ac\ge0,\quad Y(D)=ab(1+w)>0,\quad
 Y(E)=a(q-c)+bw>0.
\]
Put
\[
 L=a^2+b^2w,\quad\alpha=aq+bcw,\quad\beta=bq-ac,
 \quad W=mq+c^2,\quad Z=\alpha md+LW.
\]
The supporting line \(AE\) becomes \(\alpha X+\beta Y\le Z\).
Its two coefficients are positive, so the resulting enclosing right
triangle has ratio
\[
 G(q,w)=\frac{Z^2}{2A_0\alpha\beta L}.                        \tag{4}
\]
For fixed \(w\), the same derivative argument as in Section 1 applies,
since
\[
 \alpha\beta=abq^2+c(b^2w-a^2)q-abc^2w
\]
and \(b^2w-a^2\ge a(bc-am)/m>0\).
Thus the maximum over \(q\in[1/2,1]\) occurs at an endpoint.

For fixed \(q\), write
\[
 Z=p+rw,\quad p=a(qmd+aW),\quad r=b(cmd+bW),
\]
and \(\alpha L=d_0+d_1w+d_2w^2\), where
\[
 d_0=a^3q,\quad d_1=ab(bq+ac),\quad d_2=b^3c.
\]
The derivative of (4), after removal of positive factors, is linear in
\(w\). Its slope is
\[
 r d_1-2p d_2=ab^2(bq-ac)(bW-cmd)>0.
\]
Indeed \(bW-cmd=bc^2+m(bq-cd)>0\), because
\(bq-cd>83/400-3/16=1/50\).
There is again no interior maximum. Therefore it suffices to check
\[
 q\in\{1/2,1\},\qquad w\in\{w_0,1\}.
\]
Their four strict bounds \(G<11/5\) are proved in Section 4.

## 3. Bottom vertex in the right half, small aspect

Assume \(q\ge1/2\) and \(w\le w_0\). Apply a Euclidean motion putting
\(A\) at the origin and \(AE\) on the horizontal axis. Write
\[
 \ell^2=q^2+c^2w,\quad W=mq+c^2,\quad
 \Delta=x_B-x_C=\frac{m(q+cw)}\ell,
 \quad y_B=\frac{ec}\ell,\quad y_C=\frac{eW}\ell.
\]
Choose \(\rho=y_C/\Delta\). Take \(AE\) as the hypotenuse line and the
perpendicular leg lines
\[
 x+\rho y=x_B+\rho y_B,
 \qquad x-y/\rho=x_C-\Delta.                                 \tag{5}
\]
We verify containment explicitly. All vertices are above \(AE\).
The left intercept in (5) is
\((q(2c-1)-2cmw)/\ell<0\), so \(A,E\) satisfy the left inequality.
The other checks are as follows.

* \(A\) satisfies the right inequality immediately.
* For \(E\), the right inequality follows from
  \(W-cm(q+cw)=m^2q+c^2(1-mw)>0\).
* \(B\) lies on the right leg and satisfies the left inequality because
  \(2W>c\).
* \(C\) lies on the left leg. Its right inequality is
  \(wW(q-c)\le m(q+cw)^2\), whose right-minus-left side is
  \[
  mq^2(1-w)+wcq(3m-c)+wc^3+mc^2w^2>0.
  \]
* For \(D\), the right inequality is
  \[
  (aq+bcw)m(q+cw)-wW(bq-ac)\ge0.
  \]
  Its left-hand side equals
  \[
  mq^2(a-bw)+wq[2mac+bc(m-c)]+w^2mbc^2+wac^3>0,
  \]
  since \(w\le w_0<a/b\).
* For \(D\), the left inequality is equivalent to
  \[
  Q=m^2q^2-bc(2m-1)q+wc(2maq+c^2a-bcm)\ge0.
  \]
  The first two terms increase with \(q\ge1/2\). Dropping positive terms,
  using \(w\le ac/(bm)\), \(bc\le cm\le1/4\), and (2), gives
  \[
  Q\ge\frac{m^2}4-\frac{bc(2m-1)}2-ac^3
    >\frac{25}{256}-\frac1{16}-\frac{21}{100}\frac{27}{512}
     =\frac{1233}{51200}>0.
  \]

The area of the triangle (5) is
\[
 |T|=\frac{y_C(2\Delta^2+y_By_C)^2}
              {2\Delta(\Delta^2+y_C^2)}.
\]
It is at most \(2\Delta y_C\) provided
\(y_B^2y_C\le4\Delta^2(y_C-y_B)\), equivalently
\[
 wc^2W\le4m^3(q+cw)^2(q-c).                                  \tag{6}
\]
Here \(w\le w_0<a/b<8/15\), and
\[
 \frac{W}{q-c}=m+\frac{c}{q-c}\le\frac{15}{4}.
\]
The function \(w/(1/2+cw)^2\) increases up to \(w=8/15\) in this range,
and \(c^2/(1/2+cw)^2\) increases with \(c\). Consequently the ratio of
the left side to the right side in (6) is at most
\[
 \frac{(8/15)(3/8)^2(15/4)}
 {4(5/8)^3(1/2+(3/8)(8/15))^2}=\frac{144}{245}<1.
\]
It follows that
\[
 \frac{|T|}{|P_e|}\le
 H(q,w):=\frac{2m(q+cw)(mq+c^2)}{(q^2+c^2w)A_0}.              \tag{7}
\]
This expression increases with \(w\). It decreases with \(q\ge1/2\) when
\(w\le8/15\): writing \(U=c^2+mcw\), the numerator controlling its
\(q\)-derivative is
\[
 -U(q^2-c^2w)+2c^2w(m-c)q.
\]
Use
\[
 c^2w\le\frac3{40},\qquad
 \frac{2c^2w(m-c)}{U}\le\frac{2c(m-c)}m
 =6-4m-\frac2m<\frac7{20}.
\]
The last inequality follows from the negative discriminant of
\(4m^2-(113/20)m+2\). The derivative is therefore at most
\(-U(q-1/2)(q+3/20)\le0\).
Thus \(H(q,w)\le H(1/2,8/15)\).

For completeness this last scalar comparison is elementary. Concavity of
\(\sqrt m\), and the two endpoint checks, give
\[
 \sqrt m\ge\frac35m+\frac{83}{200},\qquad
 A_0\ge A_{\rm low}:=\frac{11}{10}m^2-\frac{117}{200}m+\frac12.
\]
Set
\[
 N=2m(1/2+8c/15)(m/2+c^2),\quad
 D=(1/4+8c^2/15)A_{\rm low}.
\]
For \(x=m-5/8\in[0,1/8]\), direct expansion gives
\[
 \frac{11}{5}D-N=
 \frac{884}{375}x^4-\frac{1952}{1875}x^3+
 \frac{681}{1250}x^2-\frac{169}{3750}x+\frac{873}{128000}
 \ge\frac{311}{750}x^2-\frac{169}{3750}x+\frac{873}{128000}>0.
\]
The final quadratic has discriminant
\(-16706917/1800000000<0\). This proves (1) in the small-aspect case.

## 4. Exact endpoint sign certificate

This section records rational polynomial inequalities; numerical sampling
is not a premise. Put \(u=t-79/100\), so \(0<u<r:=17/200\).
For an explicitly specified polynomial \(p\), let
\[
 B_k=\sum_{j=k}^{\deg p}p_j\binom jk(79/100)^{j-k}
 \quad\text{when }p(t)=\sum_jp_jt^j.
\]
Thus \(p(t)=\sum_k B_ku^k\). If
\[
 B_0\ge A,\quad B_1\ge B,\quad
 \sum_{k=2}^{\deg p}\max(0,-B_k)r^{k-2}\le C,
\]
then \(p(t)\ge A+Bu-Cu^2\), whose minimum on \([0,r]\) occurs at
an endpoint.

The eight polynomials below have coefficient lists in **descending order**.

| Polynomial | Coefficient list |
|---|---|
| \(p_1\) | \(-4,-16,-1,46,4,-54,12,22,-9,-2,1\) |
| \(p_2\) | \(-2,-8,0,22,-3,-24,12,6,-4\) |
| \(p_3\) | \(8,24,-52,-185,96,557,-104,-1041,400,957,-662,-272,338,-32,-44,11\) |
| \(p_4\) | \(2,5,-18,-49,38,144,-54,-256,152,195,-196,-4,56,-16\) |
| \(p_5\) | \(22,55,-187,-318,640,289,-819,108,368,-140,-46,23\) |
| \(p_6\) | \(44,134,-200,-1191,199,3831,-562,-6242,2627,4312,-3234,-433,960,-292,56,-14\) |
| \(p_7\) | \(11,22,-121,-170,408,164,-541,84,255,-100,-34,17\) |
| \(p_8\) | \(11,28,-78,-335,133,1115,-344,-1785,1088,990,-1108,240,108,-128,80,-20\) |

Here are convenient rational bounds from the displayed binomial formula:

| \(p\) | \(A\) | \(B\) | \(C\) | \(A+Br-Cr^2\) |
|---|---:|---:|---:|---:|
| \(p_1\) | \(65/1000\) | \(95/100\) | 9 | \(3229/40000\) |
| \(p_2\) | \(15/100\) | \(26/100\) | 18 | \(841/20000\) |
| \(p_3\) | \(3/1000\) | \(45/100\) | 3 | \(783/40000\) |
| \(p_4\) | \(35/1000\) | \(44/100\) | 6 | \(581/20000\) |
| \(p_5\) | \(13/100\) | 7 | 51 | \(14261/40000\) |
| \(p_6\) | \(14/1000\) | \(19/10\) | 11 | \(3841/40000\) |
| \(p_7\) | \(53/100\) | \(59/10\) | 59 | \(24209/40000\) |
| \(p_8\) | \(1/10\) | \(6/5\) | 23 | \(1433/40000\) |

To make the tail estimates checkable without hidden algebra, the following
rows give integer upper bounds for \(\max(0,-B_k)\), starting at \(k=2\).
Unlisted later entries are zero. Multiplying these entries successively by
\(1,r,r^2,\ldots\) and summing gives a number smaller than the corresponding
\(C\) above.

| \(p\) | Tail coefficient upper bounds |
|---|---|
| \(p_1\) | \(3,47,222,556,749,557,228,48,4\) |
| \(p_2\) | \(13,40,109,139,80,21,2\) |
| \(p_3\) | \(0,4,181,1015,3079,6370,7184,2439\) |
| \(p_4\) | \(1,29,229,599,1250,1451,671\) |
| \(p_5\) | \(15,308,1097,2284,1848\) |
| \(p_6\) | \(0,17,695,4411,17846,39617,43097,12271\) |
| \(p_7\) | \(25,295,984,2108,2199,670\) |
| \(p_8\) | \(5,100,817,3263,9919,19843,23542,14398,1446\) |

All eight polynomials are strictly positive. Finally the following identities
connect them to the geometric endpoint comparisons:

| Case | Endpoint | Difference | Positive factor multiplying \(p_i\) |
|---|---|---|---|
| 1 | \((\delta,w)=(1/2,0)\) | \(4A_0\alpha\beta L-Z^2\) | \(b^2/4\) times \(p_1\) |
| 1 | \((1,0)\) | same | \(t^2b^2\) times \(p_2\) |
| 1 | \((1/2,1)\) | same | \(p_3/4\) |
| 1 | \((1,1)\) | same | \(t^2p_4\) |
| 2 | \((q,w)=(1/2,w_0)\) | \((22/5)A_0\alpha\beta L-Z^2\) | \(a^2(2t^4-3t^2+2)/(20t^4)\) times \(p_5\) |
| 2 | \((1/2,1)\) | same | \(p_6/20\) |
| 2 | \((1,w_0)\) | same | \(a^2(t^4-t^2+1)/(5t^4)\) times \(p_7\) |
| 2 | \((1,1)\) | same | \(p_8/5\) |

This completes the claimed enclosure construction for every stated
parameter, including every physical aspect \(0<e\le1\).
