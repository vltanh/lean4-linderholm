# Support-height search beyond the joined roof

## Outcome

This continuation found no stronger unrestricted example than the continuum
roof already recorded in [the hand proof](continuum-sharp-candidate.md).
It tested independently varying support heights, including asymmetric corner
splitting and new normals near the base and flanks. The final active-contact
linear programs found first-order area changes only at numerical roundoff
scale. This is numerical evidence about the tested discretizations, not a
proof of local or global optimality.

The useful byproduct is a numerical collection of dual multipliers for the
area gradient. It supplies a check on the separate analytic stationarity
calculation. Those multipliers are not exact certificates.

Implementation:
[`beyond_roof_search.py`](../../research/unrestricted/beyond_roof_search.py).
Recorded numerical outputs, including unsuccessful solver statuses:
[`beyond_roof_results.json`](../../research/unrestricted/beyond_roof_results.json).

## 1. The fixed-normal formulation

Choose outward unit normals

\[
n_i=(\cos\alpha_i,\sin\alpha_i),\qquad
0<\alpha_{i+1}-\alpha_i<\pi
\]

cyclically, with gaps interpreted modulo 2π. A support vector h defines the
intersection of the half-planes n_i·x≤h_i. Write Δ_i=α_{i+1}−α_i. Its
edge lengths are the entries of Qh, where

\[
Q_{ii}=-\cot\Delta_{i-1}-\cot\Delta_i,\qquad
Q_{i,i+1}=Q_{i+1,i}=\csc\Delta_i.
\]

For a nondegenerate convex member, Qh≥0 and its area is

\[
A(h)=\tfrac12h^{\mathsf T}Qh,
\qquad \nabla A(h)=Qh.
\]

These formulas follow by intersecting adjacent support lines and splitting
each edge at the perpendicular projection of the origin. They also allow
zero-length edges: redundant normals through a corner can acquire a
positive edge length during a deformation. Thus the search does not hold
the number or positions of actual vertices fixed.

For an arbitrary unit direction n(φ) between n_i and n_{i+1}, the support
value is the linear interpolation

\[
h(n(\phi))=
\frac{\sin(\alpha_{i+1}-\phi)}{\sin\Delta_i}h_i+
\frac{\sin(\phi-\alpha_i)}{\sin\Delta_i}h_{i+1}.
\]

This is an identity because the supporting point in that normal cone is
the intersection of those two support lines. Positive homogeneity handles
nonunit directions.

For orthonormal u,v and s>0, the square root of the corresponding tight
right-triangle area is the linear expression

\[
L_{u,s}(h)=
\frac{h(-u)+s h(-v)+h(u+sv)}{\sqrt{2s}}.
\]

Consequently the condition m(K_h)≥m₀ becomes the family of **linear**
inequalities L_{u,s}(h)≥√m₀ for every u,s, together with the linear
convexity constraints Qh≥0. Two linear equalities remove translations.
The objective A(h) is quadratic. The research code uses finitely many of
these triangle inequalities at each iteration; it does not equate that
finite relaxation with the full geometric problem.

This is a computational formulation derived from the support-linear identity
already in [the global note](sharp-global-analysis.md), not a claim to a new
general enclosing-triangle algorithm or complexity bound.

## 2. Search design

The starting bodies are polygons circumscribed about the numerical
two-parameter roof candidate, with b≈1.0920021672677134 and
h≈1.46954842346277. The normal systems contain:

- Tangent normals sampled on both curved pieces of both halves of the roof.
- The original base and flank normals.
- A coarse grid across all remaining normal cones, permitting a corner to
  split into several nearby vertices.
- In the final rounding experiment, additional normals 0.002 radians to
  either side of the base and flank normals.

Support heights can change independently; no reflection constraint is
imposed. Each local step is bounded by a specified small radius. A linear
program minimizes the first area variation. Some runs then minimize the
actual quadratic area under the same linear constraints using SLSQP.

After each trial, the enclosing-triangle minimum is recomputed numerically.
The minimizing orientation, every current leg-flush direction, and updated
optimal aspects are added to the constraints. The best independently
evaluated body is retained, including the starting body. Final retained
polygons are checked in two independent ways:

1. An 8,192-angle grid, augmented by all leg-flush directions, with local
   scalar minimization.
2. The complete floating-point flush-side enumeration, including the
   quartic stationary equations for a flush hypotenuse.

The second calculation resolves narrow orientation minima that an angular
grid can miss. Both calculations remain floating point.

## 3. Results and numerical limitations

| Normal count | Main variation | Starting ratio | Best validated ratio |
|---:|---|---:|---:|
| 58 | Linear support-height steps | 2.02648587909 | 2.02648587909 |
| 118 | Quadratic area steps | 2.02648705901 | 2.02648705901 |
| 202 | Finer curved normals | 2.02648731237 | 2.02648731237 |
| 148 | Added normals near the base and flanks | 2.02648720962 | 2.02648720962 |

The final two orientation procedures agreed to better than 10⁻¹⁴ on the
retained polygons. All these finite polygons have ratios below the continuum
family value, approximately 2.02648739024. The experiment therefore provides
no new lower bound beyond the existing exact continuum proof.

An important refinement was to include the analytically matched active triangle associated
with **each tangent line used by the starting polygon**, instead of merely a
nearby angular grid point. On the 202-normal system, the apparent negative
first area variation changed from approximately −7.6·10⁻⁹ to −4.6·10⁻¹².
In the 148-normal experiment with those active triangles included, the
quadratic optimizer stopped after one iteration with an area change of
approximately −1.7·10⁻¹⁵ and no material change in the ratio.

Some preliminary SLSQP iterations reported failed line searches. Other
linear-program iterates had convexity or triangle-constraint residuals of
order 10⁻⁸ even when the nominal solver tolerance was smaller. These are
recorded in the JSON output. Convex hulls were used for independent geometric
validation, so no infeasible support vector or finite-angle score became a
claimed improved bound. The observations do not establish even exact
first-order stationarity, let alone the sharp unrestricted constant.

## 4. Reproduction and remaining task

The final script includes those analytically matched active orientations,
evaluated numerically.
Representative commands, run from the repository root, are:

```text
OPENBLAS_NUM_THREADS=1 python research/unrestricted/beyond_roof_search.py --curve-points 48 --corner-normals 60 --rounds 1 --radius 0.0001 --dual-output /tmp/roof-dual.npz --output /tmp/roof-support.json
OPENBLAS_NUM_THREADS=1 python research/unrestricted/beyond_roof_search.py --curve-points 32 --corner-normals 48 --near-edge 0.002 --rounds 2 --radius 0.0003 --quadratic --maxiter 70 --output /tmp/roof-rounding.json
```

The output paths must not already exist. The optional dual file contains the
normal directions, area matrix, triangle rows and their angles, numerical
dual weights, translation multipliers, and bound multipliers. Numerical
results can vary in their last digits across optimization libraries.

The mathematical problem remains to prove a universal comparison theorem or
exclude other contact patterns. A stationary roof and unsuccessful searches
cannot supply that implication. No Lean, Lake, build, compilation, kernel
replay, Comparator, or CI was invoked.
