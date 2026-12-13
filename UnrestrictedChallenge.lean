module

public import Mathlib

/-!
# Independent challenge for unrestricted supporting results

Six deliberate stubs are compared with UnrestrictedSolution. All required
geometric definitions are copied from the draft proof modules; this file
imports only canonical Mathlib. It does not assume a shoelace/Lebesgue-area
identity and does not state that the sharp unrestricted constant is known.
No compilation, Comparator run, or kernel verification has been performed.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped BigOperators

namespace Linderholm

/-- The Euclidean plane with its Euclidean, rather than product-sup, norm. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Lebesgue area. For compact sets this is finite. -/
def planarArea (s : Set Plane) : ℝ :=
  (volume s).toReal

/-- A genuine planar convex body. In particular, line segments are excluded. -/
structure ConvexBody where
  carrier : Set Plane
  compact : IsCompact carrier
  convex : Convex ℝ carrier
  interior_nonempty : (interior carrier).Nonempty

def ConvexBody.area (K : ConvexBody) : ℝ :=
  planarArea K.carrier

/-- The support function, defined directly from the body. -/
def support (s : Set Plane) (u : Plane) : ℝ :=
  sSup ((fun x : Plane => inner ℝ x u) '' s)

def directionalWidth (s : Set Plane) (u : Plane) : ℝ :=
  support s u + support s (-u)

/-- Constant width in every Euclidean unit direction. -/
def HasConstantWidth (s : Set Plane) (w : ℝ) : Prop :=
  ∀ u : Plane, ‖u‖ = 1 → directionalWidth s u = w

def PositiveConstantWidth (K : ConvexBody) : Prop :=
  ∃ w : ℝ, 0 < w ∧ HasConstantWidth K.carrier w

/-- A geometric right triangle, described by the two nonzero orthogonal legs
emanating from its right-angle vertex. -/
structure RightTriangle where
  vertex : Plane
  leg₁ : Plane
  leg₂ : Plane
  leg₁_ne_zero : leg₁ ≠ 0
  leg₂_ne_zero : leg₂ ≠ 0
  orthogonal : inner ℝ leg₁ leg₂ = 0

/-- The usual closed triangular region in barycentric coordinates. -/
def RightTriangle.carrier (T : RightTriangle) : Set Plane :=
  {x | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 ∧
    x = T.vertex + a • T.leg₁ + b • T.leg₂}

def RightTriangle.area (T : RightTriangle) : ℝ :=
  planarArea T.carrier

def RightTriangle.Isosceles (T : RightTriangle) : Prop :=
  ‖T.leg₁‖ = ‖T.leg₂‖

def RightTriangle.Contains (T : RightTriangle) (s : Set Plane) : Prop :=
  s ⊆ T.carrier

/-- Reflections are allowed: the isometry need not preserve orientation. -/
def SimilarSets (s t : Set Plane) : Prop :=
  ∃ r : ℝ, 0 < r ∧
    ∃ p : Plane, ∃ U : Plane ≃ₗᵢ[ℝ] Plane,
      t = (fun x : Plane => p + r • U x) '' s

def normal (θ : ℝ) : Plane :=
  !₂[Real.cos θ, Real.sin θ]

/-- Half of the angular spacing used in the heptagon calculations. -/
def heptagonL : ℝ :=
  Real.pi / 14

def heptagonP : ℝ :=
  Real.pi / 7

/-- The largest vertex-to-vertex distance of this regular seven-gon is one. -/
def heptagonCircumradius : ℝ :=
  1 / (2 * Real.cos heptagonL)

def heptagonVertex (i : Fin 7) : Plane :=
  heptagonCircumradius • normal (2 * Real.pi * (i.val : ℝ) / 7)

/-- The regular Reuleaux heptagon as an intersection of seven unit disks.
Its constant width and area are geometric proof obligations, not assumptions
built into the representation. -/
def reuleauxHeptagon : Set Plane :=
  ⋂ i : Fin 7, Metric.closedBall (heptagonVertex i) 1

def SimilarToHeptagon (K : ConvexBody) : Prop :=
  SimilarSets reuleauxHeptagon K.carrier

/-- The exact proposed area of the width-one Reuleaux heptagon. -/
def heptagonArea : ℝ :=
  (Real.pi - 7 * Real.tan heptagonL) / 2

def isoscelesBeta : ℝ :=
  1 + 1 / Real.sqrt 2

def heptagonIsoscelesOscillation : ℝ :=
  Real.sqrt
      (2 + 4 * Real.sin (heptagonL / 2) ^ 2 -
        4 * Real.sqrt 2 * Real.sin heptagonL * Real.sin (heptagonL / 2)) /
      (2 * Real.cos heptagonL) -
    1 / Real.sqrt 2

/-- Approximately 1.8841974735258338. The definition is exact. -/
def isoscelesConstant : ℝ :=
  (isoscelesBeta - heptagonIsoscelesOscillation) ^ 2 /
    (2 * heptagonArea)

def heptagonA₇ : ℝ :=
  4 * Real.sin heptagonL ^ 2

def heptagonD : ℝ :=
  2 * Real.sin heptagonL * Real.sin (2 * heptagonP)

def heptagonE : ℝ :=
  2 * Real.sin heptagonL * Real.cos (2 * heptagonP)

/-- The stationarity equation for the optimal unequal-leg aspect. -/
def aspectStationarity (z : ℝ) : ℝ :=
  z + (z ^ 2 - 1) / Real.sqrt (1 + z ^ 2) -
    (z ^ 2 - heptagonA₇) /
      Real.sqrt (z ^ 2 - 2 * heptagonD * z + heptagonA₇)

/-- Root existence and uniqueness are explicit obligations. In particular,
no default value of an infimum or unproved choice names the constant. -/
def RootSpecification (z : ℝ) : Prop :=
  (111 / 100 : ℝ) < z ∧ z < (113 / 100 : ℝ) ∧
    aspectStationarity z = 0

def heptagonAlpha (z : ℝ) : ℝ :=
  Real.arctan z

def heptagonS (z : ℝ) : ℝ :=
  Real.sin (2 * heptagonAlpha z)

def heptagonH (z : ℝ) : ℝ :=
  (Real.sqrt (1 + z ^ 2) + z -
      Real.sqrt (z ^ 2 - 2 * heptagonD * z + heptagonA₇)) /
    Real.sqrt (1 + z ^ 2)

/-- Approximately 1.87596216939762040335 at the specified root. -/
def rightConstantAt (z : ℝ) : ℝ :=
  heptagonH z ^ 2 / (heptagonArea * heptagonS z)

/-- Every body in the unrestricted constant-width class has an actual
containing right triangle satisfying the given area bound. -/
def UniversalRightBound (c : ℝ) : Prop :=
  ∀ K : ConvexBody, PositiveConstantWidth K →
    ∃ T : RightTriangle, T.Contains K.carrier ∧ T.area ≤ c * K.area

def UniversalIsoscelesBound (c : ℝ) : Prop :=
  ∀ K : ConvexBody, PositiveConstantWidth K →
    ∃ T : RightTriangle,
      T.Isosceles ∧ T.Contains K.carrier ∧ T.area ≤ c * K.area

/-- An extremal body has no smaller enclosing right triangle.
Combined with the universal bound, this asserts attainment of equality. -/
def RightExtremal (K : ConvexBody) (c : ℝ) : Prop :=
  ∀ T : RightTriangle, T.Contains K.carrier → c * K.area ≤ T.area

def IsoscelesExtremal (K : ConvexBody) (c : ℝ) : Prop :=
  ∀ T : RightTriangle, T.Isosceles →
    T.Contains K.carrier → c * K.area ≤ T.area

def RightBestConstant (c : ℝ) : Prop :=
  ∀ d : ℝ, d < c → ¬ UniversalRightBound d

def IsoscelesBestConstant (c : ℝ) : Prop :=
  ∀ d : ℝ, d < c → ¬ UniversalIsoscelesBound d

/-- Required geometric facts about the concrete seven-disk intersection. -/
def HeptagonGeometricFacts : Prop :=
  IsCompact reuleauxHeptagon ∧
  Convex ℝ reuleauxHeptagon ∧
  (interior reuleauxHeptagon).Nonempty ∧
  HasConstantWidth reuleauxHeptagon 1 ∧
  planarArea reuleauxHeptagon = heptagonArea

/-- The full right-triangle target: exact root, unique root, universal bound,
sharpness, and every equality case. This is a proposition definition. -/
def SharpRightTheorem : Prop :=
  ∃ z : ℝ, RootSpecification z ∧
    (∀ y : ℝ, RootSpecification y → y = z) ∧
    UniversalRightBound (rightConstantAt z) ∧
    RightBestConstant (rightConstantAt z) ∧
    ∀ K : ConvexBody, PositiveConstantWidth K →
      (RightExtremal K (rightConstantAt z) ↔ SimilarToHeptagon K)

/-- The full isosceles-right-triangle target, including equality cases. -/
def SharpIsoscelesTheorem : Prop :=
  UniversalIsoscelesBound isoscelesConstant ∧
  IsoscelesBestConstant isoscelesConstant ∧
  ∀ K : ConvexBody, PositiveConstantWidth K →
    (IsoscelesExtremal K isoscelesConstant ↔ SimilarToHeptagon K)

/-- The exact joint target, including both sharp bounds and equality cases. -/
def SharpConstantWidthTheory : Prop :=
  HeptagonGeometricFacts ∧ SharpRightTheorem ∧ SharpIsoscelesTheorem

end Linderholm

namespace Linderholm.UnrestrictedPentagonCertificates

abbrev Point := ℝ × ℝ

end Linderholm.UnrestrictedPentagonCertificates

namespace Linderholm.UnrestrictedRefinedCertificates

abbrev Point := UnrestrictedPentagonCertificates.Point

def vertex (i : Fin 64) : Point :=
  ![(-1091968785000, 1469472656000),
    (-1000000000000, 0),
    (1000000000000, 0),
    (1091968785000, 1469472656000),
    (349869742000, 1513802973000),
    (328918963000, 1514981454000),
    (305114055000, 1516208895000),
    (281551473000, 1517313391000),
    (258227939000, 1518297352000),
    (245278210000, 1518782967000),
    (224508512750, 1519550298402),
    (213133330481, 1519953314773),
    (205292069284, 1520213101431),
    (198425543321, 1520438409281),
    (185632398943, 1520833054781),
    (177360742500, 1521069465683),
    (170492488875, 1521262635443),
    (158131411691, 1521588072918),
    (149247330506, 1521802067507),
    (142376841122, 1521963094474),
    (130630374403, 1522219863355),
    (120975412861, 1522409506152),
    (114102449026, 1522538374187),
    (103129293887, 1522729687044),
    (92570793947, 1522890556653),
    (85696836470, 1522987221777),
    (75628177974, 1523118568703),
    (64063904287, 1523244166305),
    (57189730595, 1523308611642),
    (48127035362, 1523387294344),
    (35487354245, 1523469549184),
    (28614036572, 1523501767869),
    (20625875426, 1523536409361),
    (6875292018, 1523566217182),
    (-6875292018, 1523566217182),
    (-20625875426, 1523536409361),
    (-28614036572, 1523501767869),
    (-35487354245, 1523469549184),
    (-48127035362, 1523387294344),
    (-57189730595, 1523308611642),
    (-64063904287, 1523244166305),
    (-75628177974, 1523118568703),
    (-85696836470, 1522987221777),
    (-92570793947, 1522890556653),
    (-103129293887, 1522729687044),
    (-114102449026, 1522538374187),
    (-120975412861, 1522409506152),
    (-130630374403, 1522219863355),
    (-142376841122, 1521963094474),
    (-149247330506, 1521802067507),
    (-158131411691, 1521588072918),
    (-170492488875, 1521262635443),
    (-177360742500, 1521069465683),
    (-185632398943, 1520833054781),
    (-198425543321, 1520438409281),
    (-205292069284, 1520213101431),
    (-213133330481, 1519953314773),
    (-224508512750, 1519550298402),
    (-245278210000, 1518782967000),
    (-258227939000, 1518297352000),
    (-281551473000, 1517313391000),
    (-305114055000, 1516208895000),
    (-328918963000, 1514981454000),
    (-349869742000, 1513802973000)] i

def polygonArea : ℝ := 3142575332998384317298978

def lowerRatio : ℝ := (633277 / 312500)

def targetProduct : ℝ := (995060339577608912653072445453 / 312500)

def certifiedProduct : ℝ := targetProduct + 1

end Linderholm.UnrestrictedRefinedCertificates

namespace Linderholm.UnrestrictedRefinedGeometry

def toPlane (p : UnrestrictedRefinedCertificates.Point) : Plane := !₂[p.1, p.2]

def vertex (i : Fin 64) : Plane := toPlane (UnrestrictedRefinedCertificates.vertex i)

def polygon : Set Plane := convexHull ℝ (range vertex)

end Linderholm.UnrestrictedRefinedGeometry

namespace Linderholm.UnrestrictedSmoothing

def facetSlack (z : Plane) : Fin 5 → ℝ :=
  ![-z 1,
    55 * z 0 - 3 * z 1 - 2090,
    2 * z 0 + 41 * z 1 - 2337,
    -2 * z 0 + 41 * z 1 - 2337,
    -55 * z 0 - 3 * z 1 - 2090]

def pentagon : Set Plane := {z | ∀ i, facetSlack z i ≤ 0}

def potential (z : Plane) : ℝ :=
  ∑ i : Fin 5, Real.exp (100 * facetSlack z i)

def smoothedPentagon : Set Plane := {z | potential z ≤ 1}

def shrink (z : Plane) : Plane :=
  !₂[(999 / 1000 : ℝ) * z 0,
    28 + (999 / 1000 : ℝ) * (z 1 - 28)]

def hessianForm (z v : Plane) : ℝ :=
  Real.exp (100 * facetSlack z 0) * (-v 1) ^ 2 +
  Real.exp (100 * facetSlack z 1) * (55 * v 0 - 3 * v 1) ^ 2 +
  Real.exp (100 * facetSlack z 2) * (2 * v 0 + 41 * v 1) ^ 2 +
  Real.exp (100 * facetSlack z 3) * (-2 * v 0 + 41 * v 1) ^ 2 +
  Real.exp (100 * facetSlack z 4) * (-55 * v 0 - 3 * v 1) ^ 2

end Linderholm.UnrestrictedSmoothing

namespace Linderholm.UnrestrictedPalomarDraft

theorem refined_all_containing_triangles (T : RightTriangle)
    (hT : T.Contains UnrestrictedRefinedGeometry.polygon) :
    2 * UnrestrictedRefinedCertificates.certifiedProduct ≤ T.area := by
  sorry

theorem refined_actual_upper_triangle :
    ∃ T : RightTriangle, T.Contains UnrestrictedRefinedGeometry.polygon ∧
      T.area = (6368386452502269192021124 : ℝ) := by
  sorry

theorem refined_strict_comparison :
    (6368386456630823524 / 3142577444171462949 : ℝ) <
      UnrestrictedRefinedCertificates.lowerRatio := by
  sorry

theorem smooth_set_sandwich :
    UnrestrictedSmoothing.shrink '' UnrestrictedSmoothing.pentagon ⊆
        UnrestrictedSmoothing.smoothedPentagon ∧
      UnrestrictedSmoothing.smoothedPentagon ⊆ UnrestrictedSmoothing.pentagon := by
  sorry

theorem smooth_quadratic_form_positive (z v : Plane) (hv : v ≠ 0) :
    0 < UnrestrictedSmoothing.hessianForm z v := by
  sorry

theorem hypotenuse_stationarity (A B C t : ℝ) :
    2 * (B + 2 * C * t) * t * (1 + t ^ 2) -
        (A + B * t + C * t ^ 2) * (1 + 3 * t ^ 2) =
      C * t ^ 4 - B * t ^ 3 + 3 * (C - A) * t ^ 2 + B * t - A := by
  sorry

end Linderholm.UnrestrictedPalomarDraft
