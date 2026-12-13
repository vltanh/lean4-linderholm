/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.AspectFourier
public import Linderholm.OuterRange
public import Linderholm.FarCertificates

/-!
# Rational bounds for the actual descent constants

Only square comparisons and rational arithmetic are used. These modest
precision bounds suffice for the far and tail exclusions.

Uncompiled source draft.
-/

@[expose] public section
noncomputable section

namespace Linderholm.AspectBounds

open AspectDescent

def massLo : ℝ := 1765506 / 1000000
def massHi : ℝ := 1765507 / 1000000
def alphaLo : ℝ := 1482856 / 10000000
def alphaHi : ℝ := 1482859 / 10000000
def kappaHi : ℝ := 260698 / 100000
def meanLo : ℝ := (1 + Far.sLo) / 2
def meanHi : ℝ := (1 + Far.sHi) / 2
def lengthLo : ℝ := meanLo + 1
def lengthHi : ℝ := meanHi + 1

theorem sqrt95_bounds : (9746794 / 1000000 : ℝ) ≤ Real.sqrt 95 ∧
    Real.sqrt 95 ≤ 9746795 / 1000000 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 95 by norm_num)
  constructor <;> nlinarith [Real.sqrt_nonneg (95 : ℝ)]

theorem mass_bounds : massLo ≤ AspectCosineTest.massConstant ∧
    AspectCosineTest.massConstant ≤ massHi := by
  unfold AspectCosineTest.massConstant massLo massHi
  constructor <;> linarith [sqrt95_bounds.1, sqrt95_bounds.2]

theorem mean_bounds : meanLo ≤ mean ∧ mean ≤ meanHi := by
  unfold meanLo meanHi mean
  constructor <;> linarith [Far.sqrt_two_enclosure.1, Far.sqrt_two_enclosure.2]

theorem length_bounds : lengthLo ≤ length ∧ length ≤ lengthHi := by
  unfold lengthLo lengthHi length
  constructor <;> linarith [mean_bounds.1, mean_bounds.2]

theorem alpha_bounds : alphaLo ≤ alphaZero ∧ alphaZero ≤ alphaHi := by
  have hm := AspectCosineTest.massConstant_pos
  have hden : 0 < 12 * AspectCosineTest.massConstant := by positivity
  constructor
  · unfold alphaZero
    apply (le_div_iff₀ hden).mpr
    have h := mul_le_mul_of_nonneg_left mass_bounds.2 (show 0 ≤ 12 * alphaLo by norm_num [alphaLo])
    have he : alphaLo * (12 * massHi) ≤ Far.pLo := by norm_num [alphaLo, massHi, Far.pLo]
    nlinarith [Far.pi_enclosure.1]
  · unfold alphaZero
    apply (div_le_iff₀ hden).mpr
    have h := mul_le_mul_of_nonneg_left mass_bounds.1 (show 0 ≤ 12 * alphaHi by norm_num [alphaHi])
    have he : Far.pHi ≤ alphaHi * (12 * massLo) := by norm_num [alphaHi, massLo, Far.pHi]
    nlinarith [Far.pi_enclosure.2]

theorem kappa_nonneg : 0 ≤ kappa := by
  have hm := AspectCosineTest.massConstant_pos
  have hs : 1 ≤ Real.sqrt (2 : ℝ) := by
    nlinarith [Real.sqrt_nonneg (2 : ℝ), Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hspos : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hrec : 1 / Real.sqrt 2 ≤ (1 : ℝ) := (div_le_one hspos).mpr hs
  unfold kappa
  exact mul_nonneg (by positivity) (by linarith)

theorem kappa_le : kappa ≤ kappaHi := by
  have hm := AspectCosineTest.massConstant_pos
  have hspos : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hprod := mul_le_mul mass_bounds.1 Far.sqrt_two_enclosure.1
    (by norm_num [Far.sLo] : (0 : ℝ) ≤ Far.sLo) hm.le
  have hprod' := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 7 * kappaHi by norm_num [kappaHi])
  have he : 110 * (Far.sHi - 1) ≤ 7 * kappaHi * (massLo * Far.sLo) := by
    norm_num [Far.sHi, Far.sLo, kappaHi, massLo]
  have hfrac : kappa = 110 * (Real.sqrt 2 - 1) /
      (7 * AspectCosineTest.massConstant * Real.sqrt 2) := by
    unfold kappa
    field_simp [ne_of_gt hm, ne_of_gt hspos]
    <;> ring
  rw [hfrac]
  apply (div_le_iff₀ (by positivity : 0 < 7 * AspectCosineTest.massConstant * Real.sqrt 2)).mpr
  nlinarith [Far.sqrt_two_enclosure.2]

theorem alpha_pos : 0 < alphaZero :=
  lt_of_lt_of_le (by norm_num [alphaLo]) alpha_bounds.1

theorem alpha_far_lower : (14828 / 100000 : ℝ) ≤ alphaZero :=
  (by norm_num [alphaLo] : (14828 / 100000 : ℝ) ≤ alphaLo).trans alpha_bounds.1

theorem far_derivative_margin {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 47 / 100) :
    (7 / 50 : ℝ) ≤ alphaZero - kappa * x / 160 := by
  have hprod := mul_le_mul kappa_le hx1 hx0 (by norm_num [kappaHi] : 0 ≤ kappaHi)
  have hnum : (14828 / 100000 : ℝ) - kappaHi * (47 / 100) / 160 ≥ 7 / 50 := by
    norm_num [kappaHi]
  linarith [alpha_far_lower]

theorem far_derivative_square :
    2 * length ≤ (160 * Real.sqrt 2) * (7 / 50 : ℝ) ^ 2 := by
  have hslo := Far.sqrt_two_enclosure.1
  have hshi := Far.sqrt_two_enclosure.2
  unfold Far.sLo Far.sHi at hslo hshi
  unfold length mean
  nlinarith

theorem exact_ratio_gt_floor {z : ℝ} (hz : RootSpecification z) :
    Far.c₀ < rightConstantAt z := by
  have hH := (MiddleConstants.geometry_contained hz 1).1
  have hA := (MiddleConstants.geometry_contained hz 0).2
  have hS := (MiddleConstants.geometry_contained hz 2).2
  change (MiddleConstants.tightHBox.lower : ℝ) ≤ heptagonH z at hH
  change heptagonArea ≤ (MiddleConstants.tightAreaBox.upper : ℝ) at hA
  change heptagonS z ≤ (MiddleConstants.sBox.upper : ℝ) at hS
  have hH0 : (0 : ℝ) ≤ MiddleConstants.tightHBox.lower := by norm_num [MiddleConstants.tightHBox]
  have hA0 : (0 : ℝ) ≤ MiddleConstants.tightAreaBox.upper := by norm_num [MiddleConstants.tightAreaBox]
  have hSq := Analytic.square_monotone hH0 hH
  have hSp := heptagonS_pos hz.pos
  have hprod := mul_le_mul hA hS hSp.le hA0
  have hscaled := mul_le_mul_of_nonneg_left hprod Far.c₀_pos.le
  have hscalar : Far.c₀ * ((MiddleConstants.tightAreaBox.upper : ℝ) *
      (MiddleConstants.sBox.upper : ℝ)) < (MiddleConstants.tightHBox.lower : ℝ) ^ 2 := by
    norm_num [Far.c₀, MiddleConstants.tightAreaBox, MiddleConstants.sBox, MiddleConstants.tightHBox]
  unfold rightConstantAt
  apply (lt_div_iff₀ (mul_pos heptagonArea_pos hSp)).mpr
  linarith

theorem floor_competitor (K : ConvexBody) {z : ℝ} (hz : RootSpecification z)
    (hcomp : RightExtremal K (rightConstantAt z)) : RightExtremal K Far.c₀ := by
  intro T hT
  exact (mul_le_mul_of_nonneg_right (exact_ratio_gt_floor hz).le K.area_nonneg).trans (hcomp T hT)

end Linderholm.AspectBounds
