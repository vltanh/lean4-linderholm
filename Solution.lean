module

public import Linderholm

/-!
# Proofs of the compared supporting declarations

Uncompiled draft. The corresponding Challenge has only canonical imports and
its definitions are copied verbatim from the proof modules. This Solution
does not import Challenge. No assertion of SharpConstantWidthTheory occurs
here; see FORMALIZATION_STATUS.md for the missing geometric development.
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

end Linderholm.PalomarDraft
