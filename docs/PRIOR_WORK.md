# Prior work on right-triangle enclosures

For a planar convex body $K$, the enclosure ratio is the area of a smallest
containing right triangle divided by the area of $K$. One can vary both
acute angles or prescribe them to be equal. A universal bound on either ratio
is a maximum over bodies of a minimum over enclosures.

## The Linderholm problem

| Source | Result and relation to the enclosure ratios |
| --- | --- |
| G. D. Chakerian, *Minimum area of circumscribed polygons*, Corollary 1 (1973). | Every planar convex body is contained in a triangle of at most twice its area. The triangle may have any angles. [Article](https://doi.org/10.5169/seals-29458) |
| J. N. Lillington, *Geometric inequalities involving the stretch of a set*, Theorem 5 (1977). | Bounds the minimum width of a circumscribed triangle by $\sqrt3$ times the width of the enclosed constant-width body. Equality requires a Reuleaux triangle. The objective is the triangle's width. [Article](https://doi.org/10.1017/S0013091500026341) |
| Carl E. Linderholm, *Intuitive Geometry*, Siófok 1985, proceedings p. 698 (1987). | Linderholm asks whether a convex body of area one always fits in a right triangle of area two. Scaling gives the factor-two conjecture for arbitrary planar convex bodies. The proceedings reference is corroborated by Thäle, Trenn and Rebel, and Seamons. [Proceedings record](https://katalog.slub-dresden.de/id/0-02741552X), [Seamons, §1](https://doi.org/10.5281/zenodo.24095174) |
| Victor Klee and Michael C. Laskowski (1985), and Joseph O'Rourke, Alok Aggarwal, Sanjeev Maddila and Michael Baldwin (1986). | For a given convex polygon, the earlier algorithm finds all locally minimum-area enclosing triangles in $O(n\log^2 n)$ time, and the latter gives optimal $\Theta(n)$ time for finding all such minima or one global minimum. The triangles may have any angles. [Klee and Laskowski](https://doi.org/10.1016/0196-6774(85)90005-7), [O'Rourke et al.](https://doi.org/10.1016/0196-6774(86)90007-6) |
| Werner Mögling, *Über Trapezen umbeschriebene rechtwinklige Dreiecke* (1989). | Proves the factor-two enclosure bound for trapezoids. [Journal volume](https://gdz.sub.uni-goettingen.de/id/PPN301416052_0029), [Thäle’s account](https://doi.org/10.1007/s00022-025-00783-4) |
| Werner Mögling, *Über ein Problem von Linderholm: Konvexen Vierecken umbeschriebene rechtwinklige Dreiecke* (1991), *Wiss. Z. Pädagog. Hochsch. Erfurt/Mühlhausen*, math.-naturwiss. series 27(1), pp. 7–19. | Extends the bound to arbitrary convex quadrilaterals. The result is documented in the accounts of Thäle, Ozols and Seamons. [Thäle’s account](https://doi.org/10.1007/s00022-025-00783-4), [Ozols, p. 66](https://de.du.lv/lmb2016abstracts.pdf#page=66) |
| Stephan Trenn and Christian Rebel, *Kürschaksche 2n-Ecke*, parts I and II, *Die Wurzel* (2000). | Give factor-two constructions for convex Kürschák $2n$-gons with $n=2,3,4,8,9$ or $n\ge 10$. They leave $n=5,6,7$ open in this family. The constructions use corner cutting, midpoint contact and, for large $n$, isosceles enclosures of the circumdisk. [Magazine index](https://www.wurzel.org/zeitschrift/inhalt-text.html), [Part I reproduction](https://studylibde.com/doc/3123757/k%C3%BCrschaksche-2n-ecke---research-stephan-trenn), [Part II reproduction](https://studylibde.com/doc/11086421/k%C3%BCrschaksche-2n-ecke--ii-) |
| Christine Licht and Daniela Treutler, *Das Problem von Linderholm*, *Die Wurzel*, February 2003, p. 26. | Thäle cites this article in his account of investigations involving disks, regular polygons, Kürschák polygons and the Reuleaux triangle. The magazine index verifies the citation. The available index and secondary account leave its precise statements undetermined. [Magazine index](https://www.wurzel.org/zeitschrift/inhalt-text.html), [Thäle’s account](https://doi.org/10.1007/s00022-025-00783-4) |
| Prosenjit Bose and Jean-Lou De Carufel, *Minimum-area enclosing triangle with a fixed angle* (2014). | Gives an algorithm for finding all minimum-area enclosing triangles with a specified angle, including a right angle, for a given finite point set. Its running time is $O(n\log n)$, or $\Theta(n)$ for a convex polygon given in boundary order. Its objective is the minimum for a given input. [Article](https://doi.org/10.1016/j.comgeo.2013.07.002), [Preprint](https://arxiv.org/abs/1009.3006) |
| Prosenjit Bose and Jean-Lou De Carufel, *Isoperimetric triangular enclosures with a fixed angle* (2013). | For a finite planar input in general position, gives quadratic-time algorithms for extremizing the enclosing triangle's area at fixed perimeter, or perimeter at fixed area, while specifying one angle. The article also gives an algebraic computation-tree lower bound. [Article](https://doi.org/10.1007/s00022-013-0167-1) |
| Raitis Ozols, *On minimal right triangle circumscribing circular and parabolic segment* (2016). | Reports uniform bounds strictly below two for circular segments and axially symmetric parabolic segments. The abstract also considers bodies bounded by two parabolic segments and asks for an orthogonal-corner simplex with volume ratio at most $n^n/n!$ in dimension $n$. [Conference abstract, p. 66](https://de.du.lv/lmb2016abstracts.pdf#page=66) |
| Christoph Thäle, *A note on a problem posed by Linderholm*, *Journal of Geometry* 117, article 1 (2026), online 22 November 2025. | States the constant-width upper bound $2.07016\ldots$, using an isosceles right-triangle construction, Fourier series and the Blaschke area bound. The paper provides the direct published comparison for both enclosure classes. [Article](https://doi.org/10.1007/s00022-025-00783-4) |
| John W. G. Seamons, *A Pentagonal Counterexample to the Linderholm Conjecture* (2026 preprint). | Gives an explicit pentagon with exact minimum ratio $794766/392605=2.024339985\ldots$, and certifies ratios in $(2.02644,2.026444)$ for a decagon and $(2.026485,2.026486)$ for a 32-gon. A fixed-frame maximum of the product of shifted leg coordinates reduces the polygon certificates to rational quadratics. The witnesses disprove the factor-two assertion over arbitrary convex bodies and have nonconstant width. The optimal factor over all convex bodies remains undetermined in the preprint. [Paper and rational certificates](https://doi.org/10.5281/zenodo.24095174) |

### The support direction in Thäle’s construction

In §2, the hypotenuse normal is $u(t)+u(t+\pi/2)$, which equals
$\sqrt2\,u(t+\pi/4)$. The support number for this normal is therefore
$\sqrt2\,h(t+\pi/4)$. Equation (2.1) instead uses
$\sqrt2\,h(t)$, and the Fourier multiplier displayed after (2.1) uses the
same unshifted term. The support formulas in the [written proof](full-draft-proof.md#support-functions-and-the-two-enclosure-parameters)
use the hypotenuse normal in each direction. [Thäle, §2](https://link.springer.com/article/10.1007/s00022-025-00783-4#Sec2)

The mean leg length of these isosceles enclosures is $(2+\sqrt2)w/2$ at
width $w$, by $h(t)+h(t+\pi)=w$. Choosing an orientation at or below the
mean and applying the Blaschke–Lebesgue area lower bound gives the elementary
ratio bound $(3+2\sqrt2)/(2(\pi-\sqrt3))=2.0674899\ldots$ for both
enclosure classes. This bound uses the mean leg length, with the squaring
performed after the choice of orientation. [Hynd, *The Blaschke–Lebesgue theorem revisited*](https://doi.org/10.1016/j.exmath.2024.125617)

## Constant-width geometry and methods

| Source | Relation to the proof |
| --- | --- |
| Adolf Hurwitz, *Sur quelques applications géométriques des séries de Fourier* (1902), and Helmut Groemer, *Geometric Applications of Fourier Series and Spherical Harmonics* (1996). | Classical Fourier methods for planar support functions and geometric inequalities. The enclosure argument combines the area deficit with estimates on the harmonics visible to the triangle functionals. [Hurwitz](https://www.numdam.org/articles/10.24033/asens.514/), [Groemer](https://www.cambridge.org/core/books/geometric-applications-of-fourier-series-and-spherical-harmonics/13DF62702900BE0560420729C0808474) |
| Henri Lebesgue (1914) and Wilhelm Blaschke, *Konvexe Bereiche gegebener konstanter Breite und kleinsten Inhalts* (1915). | The Blaschke–Lebesgue theorem minimizes the area of the body at a given width, with the Reuleaux triangle as the minimizer. The enclosure ratio depends on the area of the containing triangle as well. [Lebesgue bibliographic record](https://www.numdam.org/item/BSMF_1914__42__v1_0/), [Blaschke](https://doi.org/10.1007/BF01458221) |
| Tommy Bonnesen and Werner Fenchel, *Theorie der konvexen Körper* (1934), §66. | Classical treatment of constant-width area bounds cited by Thäle. The upper endpoint is the disk area at the given width. [Book](https://doi.org/10.1007/978-3-642-47404-0) |
| Rolf Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, second expanded edition (2014), and Horst Martini, Luis Montejano and Déborah Oliveros, *Bodies of Constant Width* (2019). | Reference treatments of supporting half-planes, support and curvature measures, and the geometry of constant-width bodies. [Schneider](https://www.cambridge.org/core/books/convex-bodies-the-brunnminkowski-theory/400F6173EE613859F144E9598DDD8BDF), [Martini, Montejano and Oliveros](https://doi.org/10.1007/978-3-030-03868-7) |
| Helmut Groemer, *Stability theorems for convex domains of constant width* (1988). | Controls Hausdorff proximity to the disk and Reuleaux triangle from near-maximal or near-minimal body area at fixed width. The enclosure problem uses the triangle ratio to obtain proximity to the regular Reuleaux heptagon. [Article](https://doi.org/10.4153/CMB-1988-048-3) |
| Greg Kuperberg, *Circumscribing constant-width bodies with polytopes* (1999). | Describes support-function methods for circumscribing constant-width bodies, including the planar regular-hexagon circumscription. The objective here varies right-triangle shape or orientation and scales the area by that of the body. [Article, §§1–2](https://nyjm.albany.edu/j/1999/5-6.pdf) |
| Térence Bayen, *Analytical parameterization of rotors and proof of a Goldberg conjecture by optimal control theory* (2009), Theorem 1.1 and Proposition 2.11. | Classifies the minimum-area rotors of a prescribed regular polygon. The regular-octagon case relates to constant-width bodies whose isosceles enclosure size is independent of orientation, and to the area energy carried by harmonics invisible to these enclosures. [Article](https://doi.org/10.1137/070705325), [Author manuscript](https://hal.science/hal-00798653) |
| Bernd Kawohl and Guido Sweers, *On a formula for sets of constant width in 2d* (2019). | Gives a parametrization of all planar constant-width bodies by bounded curvature data and derives approximation by Reuleaux polygons and by smooth constant-width bodies. The nonsmooth support and curvature representation used here applies directly to each body. [Article](https://doi.org/10.3934/cpaa.2019095) |
| Ryan Hynd, *The Blaschke–Lebesgue theorem revisited* (2024), and Beniamin Bogosel, *New variational arguments regarding the Blaschke–Lebesgue theorem* (2025). | Hynd uses Reuleaux-polygon approximation and geometric reduction for the area minimum. Bogosel’s vertex variations show that regular Reuleaux polygons are the critical points of the body-area functional under the fixed-width constraints. The present local analysis also controls the active enclosing triangles. [Hynd](https://doi.org/10.1016/j.exmath.2024.125617), [Bogosel](https://doi.org/10.1016/j.exmath.2025.125700) |
| Javier Falco and Sergii Myroshnychenko, *Area minimization among group-invariant planar convex bodies of constant width* (2026 preprint). | Under prescribed odd cyclic or dihedral symmetry the regular Reuleaux polygon minimizes body area. For even rotation order the disk is the only admissible body. The enclosure problem allows every positive-width constant-width body and requires joint control of the enclosure and body areas. [Preprint, Theorem 1.1](https://arxiv.org/abs/2608.05125) |

## Prior formalizations and search scope

Joshua Bald’s Lean 4 work formalizes Barbier’s perimeter theorem in a
support-function model that includes a geometric Reuleaux triangle, and
formalizes the four-vertex theorem under smooth support hypotheses. Its
results concern perimeter, support and curvature. [Preprint](https://doi.org/10.5281/zenodo.23653270),
[Lean source](https://github.com/jpbald93/barbier)

Tejasvi Singh Tomar formalizes regular Reuleaux polygons, including the
heptagon, for Lebesgue's universal covering problem. The proofs bound the
area of the convex hull of congruent copies of a disk and Reuleaux polygons.
They give lower bounds of $0.8347$ with the triangle and pentagon, $0.836$
with the heptagon included, and $0.8366$ with the nonagon included. The
optimization is over simultaneous placements in a common cover. The triangle
enclosure problem optimizes a separate right triangle for each body. [Preprint, §5](https://hexagonmath.org/2611.00382v2),
[Lean source](https://github.com/tejasvi/lebesgue-cover-bound/tree/v9/formal)

Ujjwal Mishra's analysis of the same covering problem gives the bound
$0.8344$ using the disk and Reuleaux triangle and pentagon. The certificate
subdivides placement space and bounds the hull area across each box using
fixed subsets of the moving bodies. [Preprint](https://arxiv.org/abs/2608.30538v2)

The literature search covered both triangle classes, the exact constants,
regular Reuleaux heptagons, and historical terminology in English and German.
It followed references from Thäle and Seamons and checked indexed citations
to Thäle. Searches for formal statements and proofs covered GitHub, Mathlib,
Formal Conjectures, Lean Zulip and Palomar. The search did not locate an
independent statement or proof of the two sharp enclosure factors or their
heptagon equality classifications. Access to the original text of some
historical sources is limited as noted in the table.
