/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.MiddleConstants
public import Linderholm.NearCertificates

/-!
# Whole near-range scalar exclusion with the actual heptagon constants

The parameter boxes formerly supplied to Near.near_actual_gap_negative are
now derived from the exact aspect root and actual heptagon area. Both signs
of the linear deficit coefficient are handled by the existing near proof.
No transcendental constant enclosure is a premise of the final theorem.

-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Linderholm.NearConstants

open IntervalCertificate

def parameters (z : ℝ) : Fin 4 → ℝ :=
  ![Real.pi / 4 - heptagonArea, 2 * heptagonArea / heptagonH z,
    heptagonArea / heptagonH z ^ 2, 81 * Real.pi / 14000]

def parameterExpr : Fin 4 → Expr :=
  ![Expr.var 0 / 4 - Expr.var 2, 2 * Expr.var 2 / Expr.var 3,
    Expr.var 2 / (Expr.var 3 * Expr.var 3), 81 * Expr.var 0 / 14000]

def parameterBox : Fin 4 → Interval :=
  ![⟨Certificate.nearPiLower / 4 - Certificate.nearAreaUpper, 1⟩,
    ⟨2 * (7719441 / 10000000) / (1199633 / 1000000),
      2 * Certificate.nearAreaUpper / Certificate.nearHLower⟩,
    ⟨0, Certificate.nearAreaUpper / Certificate.nearHLower ^ 2⟩,
    ⟨19 / 4340, Certificate.nearKappaUpper⟩]

theorem parameterExpr_value (z : ℝ) (j : Fin 4) :
    Expr.value (MiddleConstants.values z) (parameterExpr j) = parameters z j := by
  fin_cases j <;> simp [parameterExpr, parameters, MiddleConstants.values,
    Expr.value, pow_two]

theorem parameter_checks : ∀ j : Fin 4,
    Expr.safe MiddleConstants.boxes (parameterExpr j) = true ∧
    (parameterBox j).lower ≤ (Expr.bounds MiddleConstants.boxes (parameterExpr j)).lower ∧
    (Expr.bounds MiddleConstants.boxes (parameterExpr j)).upper ≤ (parameterBox j).upper := by
  decide +kernel

theorem parameters_contained {z : ℝ} (hz : RootSpecification z) (j : Fin 4) :
    (parameterBox j).Contains (parameters z j) := by
  have h := MiddleConstants.enclosed_by hz (parameterExpr j) (parameterBox j)
    (parameter_checks j).1 (parameter_checks j).2.1 (parameter_checks j).2.2
  rwa [parameterExpr_value] at h

theorem required_constants {z : ℝ} (hz : RootSpecification z) :
    Near.δᵣ ≤ Real.pi / 4 - heptagonArea ∧
    Near.lambdaLo ≤ 2 * heptagonArea / heptagonH z ∧
    2 * heptagonArea / heptagonH z ≤ Near.lambdaRational ∧
    0 ≤ heptagonArea / heptagonH z ^ 2 ∧
    heptagonArea / heptagonH z ^ 2 ≤ Near.μᵣ ∧
    Near.t₁₁ ≤ 81 * Real.pi / 14000 ∧
    81 * Real.pi / 14000 ≤ Near.kappaUpper := by
  have h0 := parameters_contained hz 0
  have h1 := parameters_contained hz 1
  have h2 := parameters_contained hz 2
  have h3 := parameters_contained hz 3
  norm_num [parameterBox, parameters, Interval.Contains,
    Near.δᵣ, Near.lambdaRational, Near.μᵣ, Near.kappaUpper, Near.piLower, Near.areaUpper, Near.numeratorLower,
    Near.lambdaLo, Near.t₁₁, Certificate.nearPiLower, Certificate.nearAreaUpper,
    Certificate.nearHLower, Certificate.nearKappaUpper, Certificate.nearPiUpper]
    at h0 h1 h2 h3 ⊢
  exact ⟨h0.1, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩

theorem amplitude_lower {z : ℝ} (hz : RootSpecification z) :
    (1593 / 250000 : ℝ) ≤ MiddleConstants.referenceAmplitude z := by
  have h := MiddleConstants.geometry_contained hz 3
  change MiddleConstants.amplitudeBox.Contains (MiddleConstants.referenceAmplitude z) at h
  have hl : (1593 / 250000 : ℝ) ≤ MiddleConstants.amplitudeBox.lower := by
    norm_num [MiddleConstants.amplitudeBox]
  exact hl.trans h.1

/-- Whole near-band comparison, including arbitrarily large nonnegative
normalized spread allowed by the actual outer-range cap. -/
theorem actual_near_exclusion {z ε Γ : ℝ} (hz : RootSpecification z)
    (hε : ε ∈ Set.Icc (1 / 160 : ℝ) (3 / 40)) (hΓ : 0 ≤ Γ)
    (hcap : Γ ≤ 9 / 1000 - MiddleConstants.referenceAmplitude z +
      (81 * Real.pi / 14000) * ε) :
    Near.energyUpper (Near.cutoffAt ε) ε (Γ / ε) -
      Analytic.requiredDeficit (Real.pi / 4 - heptagonArea)
        (2 * heptagonArea / heptagonH z) (heptagonArea / heptagonH z ^ 2)
        (81 * Real.pi / 14000) ε Γ < 0 := by
  have hεpos : 0 < ε := lt_of_lt_of_le (by norm_num) hε.1
  have ht : 0 ≤ Γ / ε := div_nonneg hΓ hεpos.le
  have hcancel : ε * (Γ / ε) = Γ := by field_simp [ne_of_gt hεpos]
  have hΓcap : ε * (Γ / ε) ≤ 657 / 250000 + (81 * Real.pi / 14000) * ε := by
    rw [hcancel]
    linarith [amplitude_lower hz]
  obtain ⟨hδ, hLambdalo, hLambdahi, hμlo, hμhi, hκlo, hκhi⟩ := required_constants hz
  have h := Near.near_actual_gap_negative hε ht hδ hLambdalo hLambdahi hμlo hμhi hκlo hκhi hΓcap
  simpa only [hcancel] using h

end Linderholm.NearConstants
