# Broad unrestricted shape search: results and limits

## Outcome

These searches found **no materially stronger body** than the certified
64-gon. They did not establish that the 64-gon, its limiting smooth roof, or
any symmetric family is globally extremal. No reduction from arbitrary convex
bodies to the roof family has been proved.

The useful rigorous outcome of the investigation is separate from the
optimization: the [prescribed-side theorem](prescribed-side-and-flat-limit.md)
gives a containing triangle of area at most `2 A(K)` with a side in any
prescribed direction. Its proof uses concave section widths and includes
nonsmooth bodies. This supplies the geometric ingredient for excluding thin
bodies from a maximizing sequence whose enclosure ratio stays above `2`.

## Search families

The implementation is
[`global_shape_search.py`](../../research/unrestricted/global_shape_search.py).
The exact-aspect fixed-frame formula and the separate flush-side quartic
calculation are imported from the earlier discovery module, which credits
Seamons's point-product method. Every retained polygon is convexified before
evaluation; no reflection or central-symmetry constraint is imposed except
where the starting body itself happens to possess one.

| Family explored | Scope | Best numerical ratio observed |
|---|---|---:|
| Affine images of the certified 64-gon | Logarithmic stretch in `[-0.9,0.9]`, shear in `[-1.5,1.5]`; seed 41 | 2.0264864892 |
| Independent free points above a fixed supporting edge | Budgets 5, 6, 8, 12; differential-evolution seeds based on 41 and 137; asymmetric coordinates | 2.0250577606 |
| Asymmetric Fourier radial hulls | Degrees through 4, 6, 9; both sine and cosine modes; 96 radial sample points; seeds based on 43 and 149 | 1.9913462837 |
| Sparse roof polygons with independent perturbations | 14 initial vertices; Gaussian noise levels 0, 0.01, 0.05, 0.15; seed 47 | 2.0264382487 |
| Full-vertex perturbations of the 64-gon | All nonfixed vertices free; asymmetric quadratic/cubic warps 0, 0.005, −0.01 | 2.0264864888, retaining the original body |

The affine result differs from the original body's numerical ratio by less
than `4×10⁻¹⁰`. This is not a useful certified improvement. The free-pentagon
result approaches the previously found symmetric-pentagon value; that
observation proves neither symmetry nor optimality. Fourier hulls often shed
most sampled points when convexified. The searches cover those finite
parameterizations and bounded parameter boxes only.

The table includes preliminary and final exploratory passes. Refinement
settings were adjusted during the work; no last-digit reproducibility of a
nonsmooth optimizer is asserted. The final script writes every retained
polygon's coordinates and both independent numerical evaluations to the
requested new JSON file. It refuses to overwrite an existing output file.

## Orientation validation and a false improvement

Discovery uses a uniform angular grid augmented by current edge directions.
The free-vertex optimizer also adds angular minimizers found after each
optimization round. Its own epigraph score is never accepted as a global
orientation minimum.

Every reported retained polygon was evaluated by both:

1. An 8,192-angle grid augmented by all leg-flush directions, with scalar
   refinement around each detected local minimum.
2. The independent finite flush-side candidate enumeration: every polygon
   edge as a possible leg or hypotenuse, with quartic stationary equations
   on hypotenuse contact cells.

For the unflattened retained polygons, these procedures agreed to less than
`10⁻¹⁴` in the area ratio. Both procedures still use floating-point
arithmetic. Their agreement does not replace a rational certificate.

There was a concrete misleading optimizer result. One warped 64-gon run
reported

\[
 2.0265878946644507
\]

and returned “Optimization terminated successfully.” Independent unrestricted
angular minimization gave only

\[
 2.0256228735216015.
\]

The apparent improvement came from orientations missing from that iteration's
finite constraints. This candidate is not a lower bound above the existing
certificate. Some high-dimensional iterations also left the useful basin or
reached their iteration limit. The script retains the best independently
minimized iterate, including the starting body, and records these failures.
Failure to improve under these conditions is weak evidence about extremality.

## Flattening experiment

The certified roof and sixteen unrelated random convex hulls were transformed
by `diag(1,ε)`, for `ε=1,0.1,0.01,0.001,0.0001`. The random hulls used input
point budgets 5, 8, 16, 32, four trials each, and seed 59. Narrow orientation
basins make a uniform angle grid particularly unreliable here, so the listed
ratios come from the flush-side candidate enumeration.

For the roof the numerical results were:

| `ε` | Right-triangle enclosure ratio |
|---:|---:|
| 1 | 2.026486488846103 |
| 0.1 | 1.955459980065785 |
| 0.01 | 1.963648051856443 |
| 0.001 | 1.963728695109585 |
| 0.0001 | 1.963729501422441 |

The prescribed-vertical-side triangle formula, independently evaluated using
the polygon's piecewise linear vertical section widths, gives

\[
 1.9637295095670035.
\]

All sixteen random hulls remained below `2` at the smallest flattening scale.
The two floating-point orientation procedures agreed within `3.1×10⁻⁹` there.
Rectangles give `2` in the prescribed-side formula. These calculations helped
check the geometric argument; the theorem and its consequence for degenerating
sequences require the written proof, not these examples.

## Reproduction

These are optional NumPy/SciPy research calculations. They do not invoke Lean,
Lake, a build, compilation, a kernel checker, or CI. Example final-pass
commands, run from the repository root:

```text
python research/unrestricted/global_shape_search.py affine --seed 41 --maxiter 160 --output /tmp/affine.json
python research/unrestricted/global_shape_search.py polygons --seed 41 --maxiter 220 --rounds 12 --output /tmp/polygons.json
python research/unrestricted/global_shape_search.py radial --seed 149 --maxiter 200 --output /tmp/radial.json
python research/unrestricted/global_shape_search.py local --seed 47 --maxiter 180 --rounds 12 --output /tmp/local.json
python research/unrestricted/global_shape_search.py full_local --seed 47 --maxiter 50 --rounds 4 --output /tmp/full_local.json
python research/unrestricted/global_shape_search.py flatten --seed 59 --output /tmp/flatten.json
```

The sharp unrestricted constant remains undetermined by this search. A
universal comparison theorem, a valid reduction to a candidate class, or a
different global argument is still needed to identify it.
