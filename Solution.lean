module

public import Linderholm

/-!
# Proofs of the sharp theory and compared supporting declarations

Uncompiled draft. The corresponding Challenge has only canonical imports and
its definitions are copied verbatim from the proof modules. This Solution
does not import Challenge. The final three declarations supply proof drafts
for both unrestricted sharp theorems and their joint geometric target.
No compilation or kernel acceptance is claimed.
-/

@[expose] public section

namespace Linderholm.PalomarDraft

theorem octagonal_projection_bound {x₀ x₁ x₂ x₃ : ℝ}
    (h₀ : |x₀| ≤ 1) (h₁ : |x₁| ≤ 1)
    (h₂ : |x₂| ≤ 1) (h₃ : |x₃| ≤ 1) :
    Octagonal.projectionA x₀ x₁ x₃ ^ 2 + Octagonal.projectionB x₁ x₂ x₃ ^ 2 ≤
      (2 + Real.sqrt 2) / 8 := by
  exact Octagonal.projection_energy_le h₀ h₁ h₂ h₃

theorem near_rational_endpoints (row : Fin 4) (column : Fin 3) :
    Certificate.nearRationalUpper (Certificate.nearCutoff row)
      (Certificate.nearEpsilon row) (Certificate.nearSlope column) < 0 := by
  exact Certificate.near_rational_exclusions row column

theorem residual_center_positivity (h piece : Fin 4) (x : ℝ)
    (hx : x ∈ Set.Icc (Certificate.residualIntervalLower piece : ℝ)
      (Certificate.residualIntervalUpper piece : ℝ)) :
    0 ≤ Certificate.rawResidualExpression h piece x := by
  exact Certificate.rawResidualExpression_nonneg h piece x hx

theorem far_range_quartic_negative {ε : ℝ}
    (hε : ε ∈ Set.Icc (1 / 6 : ℝ) (2 / 5)) :
    Far.actual Real.pi (Real.sqrt 2) ε < 0 := by
  exact Far.pi_sqrt_two_negative hε


/-- Actual geometric compactness and width, with actual Lebesgue area. -/
theorem heptagon_geometric_facts : HeptagonGeometricFacts := by
  exact heptagonGeometricFacts

/-- Root existence and uniqueness are proved, rather than encoded by choice. -/
theorem aspect_root_exists_unique : ∃! z : ℝ, RootSpecification z := by
  exact _root_.Linderholm.existsUnique_rootSpecification

/-- An actual minimum over every enclosing right triangle is attained. -/
theorem right_minimum_exists (K : ConvexBody) (hw : PositiveConstantWidth K) :
    ∃ T : RightTriangle, T.Contains K.carrier ∧
      ∀ S : RightTriangle, S.Contains K.carrier → T.area ≤ S.area := by
  exact exists_minimal_right_triangle K hw

/-- An actual minimum over every enclosing isosceles right triangle is attained. -/
theorem isosceles_minimum_exists (K : ConvexBody) (hw : PositiveConstantWidth K) :
    ∃ T : RightTriangle, T.Isosceles ∧ T.Contains K.carrier ∧
      ∀ S : RightTriangle, S.Isosceles → S.Contains K.carrier → T.area ≤ S.area := by
  exact exists_minimal_isosceles_triangle K hw

/-- The reference heptagon's exact optimum in the isosceles class. -/
theorem heptagon_isosceles_optimum :
    (∀ T : RightTriangle, T.Isosceles → T.Contains reuleauxHeptagon →
      isoscelesConstant * heptagonArea ≤ T.area) ∧
    ∃ T : RightTriangle, T.Isosceles ∧ T.Contains reuleauxHeptagon ∧
      T.area = isoscelesConstant * heptagonArea := by
  refine ⟨?_, heptagon_isosceles_exact.2⟩
  intro T hi hc
  have h := heptagon_isosceles_exact.1 T hi hc
  simpa only [reuleauxHeptagon_area] using h

/-- Direct geometric consequence of the actual infinite Fourier area formula. -/
theorem body_area_bounds (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) :
    7 * Real.pi * w ^ 2 / 32 ≤ K.area ∧ K.area ≤ Real.pi * w ^ 2 / 4 := by
  have h := RealFourier.area_deficit_bounds K hw
  dsimp [RealFourier.areaDeficit] at h
  constructor <;> nlinarith


/-- The exact reference optimum over all actual enclosing right triangles. -/
theorem heptagon_right_optimum {z : ℝ} (hz : RootSpecification z) :
    (∀ T : RightTriangle, T.Contains reuleauxHeptagon →
      rightConstantAt z * heptagonArea ≤ T.area) ∧
    ∃ T : RightTriangle, T.Contains reuleauxHeptagon ∧
      T.area = rightConstantAt z * heptagonArea := by
  refine ⟨?_, (heptagon_right_exact hz).2⟩
  intro T hc
  have h := (heptagon_right_exact hz).1 T hc
  simpa only [reuleauxHeptagon_area] using h

/-- Every positive-width convex body, the exact best arbitrary-right
constant, and all equality cases. -/
theorem sharp_right_theorem : SharpRightTheorem := by
  exact _root_.Linderholm.sharp_right_theorem

/-- Every positive-width convex body, the exact best isosceles-right
constant, and all equality cases. -/
theorem sharp_isosceles_theorem : SharpIsoscelesTheorem := by
  exact _root_.Linderholm.sharp_isosceles_theorem

/-- The unchanged complete geometric target, with no additional premises. -/
theorem sharp_constant_width_theory : SharpConstantWidthTheory := by
  exact _root_.Linderholm.sharp_constant_width_theory

end Linderholm.PalomarDraft
