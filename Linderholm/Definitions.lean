/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Geometric definitions and exact targets

This is an uncompiled research draft. All geometric areas below are actual
two-dimensional Lebesgue measures. The sharp conclusions are defined here
independently of their proof drafts. See FORMALIZATION_STATUS.md.

The definitions in this file may be copied verbatim into the standalone
Palomar challenge, whose only import is Mathlib.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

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
