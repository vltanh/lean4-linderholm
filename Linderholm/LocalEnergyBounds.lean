module

public import Linderholm.LocalMassResponse
public import Linderholm.SwitchMassEnergy
public import Linderholm.LocalCompetitor
public import Linderholm.SwitchPotentialPairing

@[expose] public section

/-!
# Actual mass and primitive energies in the local right-triangle argument

The switch-mass and primitive Fourier series give a Young inequality for
the curvature perturbation energy. The finer energy bounds depend on the
common triangle spread.
-/

noncomputable section

namespace Linderholm.LocalEnergy

open Set MeasureTheory
open scoped BigOperators
open SwitchPrimitive FourierPrimitiveEnergy CurvaturePerturbationEnergy

theorem young_norm_square (a b : ℂ) :
    ‖a + b‖ ^ 2 ≤ (24 / 19 : ℝ) * ‖a‖ ^ 2 + (24 / 5 : ℝ) * ‖b‖ ^ 2 := by
  have ht := norm_add_le a b
  have hs := sq_nonneg (5 * ‖a‖ - 19 * ‖b‖)
  have hn := norm_nonneg (a + b)
  have hA := norm_nonneg a
  have hB := norm_nonneg b
  nlinarith

/-- The genuine weak Fourier split gives the weighted Young inequality for
the complete actual energy, including all infinitely many odd modes. -/
theorem actual_energy_young (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    actualEnergy K ≤ (24 / 19 : ℝ) * SwitchMass.energy (SwitchMass.bodyMasses K) +
      (24 / 5 : ℝ) * residualEnergy K := by
  let a : ℕ → ℝ := fun k => SwitchMass.amplitude (SwitchMass.bodyMasses K)
    ((2 * k + 3 : ℕ) : ℤ) ^ 2 / ((2 * (k : ℝ) + 3) ^ 2 - 1)
  let b : ℕ → ℝ := fun k => ‖residualCoefficient K ((2 * k + 3 : ℕ) : ℤ)‖ ^ 2 /
    ((2 * (k : ℝ) + 3) ^ 2 - 1)
  let w : ℕ → ℝ := fun k => ‖harmonic (ActualRecovery.deviation K)
    ((2 * k + 3 : ℕ) : ℤ)‖ ^ 2 / ((2 * (k : ℝ) + 3) ^ 2 - 1)
  have ha : Summable a := by
    simpa only [a, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      SwitchMass.energy_summable (SwitchMass.bodyMasses K)
  have hb : Summable b := residual_energy_terms_summable K hw
  have hwS : Summable w := by
    simpa only [w, square, frequency, denominator] using
      weighted_squares_summable (ActualRecovery.deviation K)
  have hp (k : ℕ) : w k ≤ (24 / 19 : ℝ) * a k + (24 / 5 : ℝ) * b k := by
    have hodd : Odd ((2 * k + 3 : ℕ) : ℤ) := by
      refine ⟨(k : ℤ) + 1, ?_⟩
      omega
    have hs := actual_harmonic_split K hw _ hodd
    change harmonic (ActualRecovery.deviation K) ((2 * k + 3 : ℕ) : ℤ) =
      SwitchMass.coefficient (SwitchMass.bodyMasses K) ((2 * k + 3 : ℕ) : ℤ) +
        residualCoefficient K ((2 * k + 3 : ℕ) : ℤ) at hs
    have hy := young_norm_square
      (SwitchMass.coefficient (SwitchMass.bodyMasses K) ((2 * k + 3 : ℕ) : ℤ))
      (residualCoefficient K ((2 * k + 3 : ℕ) : ℤ))
    rw [← hs] at hy
    have hd : 0 ≤ (2 * (k : ℝ) + 3) ^ 2 - 1 := (denominator_pos k).le
    have h := div_le_div_of_nonneg_right hy hd
    simpa only [w, a, b, SwitchMass.amplitude, add_div, mul_div_assoc] using h
  have ht := hwS.tsum_le_tsum hp ((ha.mul_left _).add (hb.mul_left _))
  rw [Summable.tsum_add (ha.mul_left _) (hb.mul_left _), tsum_mul_left, tsum_mul_left] at ht
  have h := mul_le_mul_of_nonneg_left ht (show 0 ≤ Real.pi / 2 by positivity)
  rw [residual_energy_eq]
  unfold actualEnergy CurvaturePerturbationEnergy.energy SwitchMass.energy
  simpa only [a, b, w, FourierPrimitiveEnergy.harmonic, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    mul_add, mul_assoc, mul_left_comm] using h

theorem reciprocal_eight_pi : 1 / (8 * Real.pi) ≤ (1 / 25 : ℝ) := by
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 8 * Real.pi)).2
  linarith [Real.pi_gt_d6]

theorem primitive_energy_coarse (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hTu : localMoment K ≤ 1 / 225) : residualEnergy K ≤ (9 / 400 : ℝ) * localMoment K := by
  have hT := localMoment_nonneg K hw
  have hs : Real.sqrt (localMoment K) ≤ (1 / 15 : ℝ) := by
    have he := Real.sq_sqrt hT
    nlinarith [Real.sqrt_nonneg (localMoment K)]
  have hr := mul_le_mul_of_nonneg_left hs hT
  have hq := mul_le_mul_of_nonneg_left hTu hT
  have hpi := mul_le_mul_of_nonneg_right reciprocal_eight_pi (sq_nonneg (localMoment K))
  have he := residualEnergy_mass_free K hw
  simp only [div_eq_mul_inv, one_mul] at hpi he
  nlinarith

theorem sqrt_two_coefficient : 1 / (3 * Real.sqrt 2) ≤ (59 / 250 : ℝ) := by
  have hs := Real.sqrt_nonneg (2 : ℝ)
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hp : 0 < 3 * Real.sqrt 2 := by positivity
  apply (div_le_iff₀ hp).2
  nlinarith

theorem primitive_energy_fine (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {z : ℝ} (hz : RootSpecification z)
    (hphase : curvatureComplexCoefficient K 1 7 =
      -(‖curvatureComplexCoefficient K 1 7‖ : ℂ)) :
    residualEnergy K ≤ (59 / 250 : ℝ) * localMoment K * Real.sqrt (localMoment K) +
      (117 / 175 : ℝ) * (localMoment K) ^ 2 +
      (55 / 14 : ℝ) * ActualRecovery.spread K z * localMoment K := by
  have hT := localMoment_nonneg K hw
  have he := residualEnergy_mass_linear K hw
  have hm := mul_le_mul_of_nonneg_right (LocalResponse.actual_max_mass_bound K hw hz hphase) hT
  have hs := mul_le_mul_of_nonneg_right sqrt_two_coefficient
    (mul_nonneg hT (Real.sqrt_nonneg (localMoment K)))
  have hpi := mul_le_mul_of_nonneg_right reciprocal_eight_pi (sq_nonneg (localMoment K))
  simp only [div_eq_mul_inv, one_mul] at hs hpi he
  nlinarith

theorem first_seventh_mass_rational (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hphase : curvatureComplexCoefficient K 1 7 =
      -(‖curvatureComplexCoefficient K 1 7‖ : ℂ)) :
    SwitchMass.amplitude (SwitchMass.bodyMasses K) 1 ≤ localMoment K / 3 ∧
    SwitchMass.amplitude (SwitchMass.bodyMasses K) 7 ≤ 7 * localMoment K / 3 := by
  have hπ : (3 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d6]
  have hT := localMoment_nonneg K hw
  constructor
  · exact (actual_first_mass_bound K hw).trans
      (div_le_div_of_nonneg_left hT (by norm_num) hπ)
  · exact (actual_seventh_mass_bound K hw hphase).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) hπ)

theorem mass_energy_fine (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {z : ℝ} (hz : RootSpecification z)
    (hphase : curvatureComplexCoefficient K 1 7 =
      -(‖curvatureComplexCoefficient K 1 7‖ : ℂ)) :
    SwitchMass.energy (SwitchMass.bodyMasses K) ≤
      (630001 / 450000 : ℝ) * (localMoment K) ^ 2 +
      (4993 / 250 : ℝ) * ActualRecovery.spread K z * localMoment K +
      (88093 / 1000 : ℝ) * (ActualRecovery.spread K z) ^ 2 := by
  obtain ⟨h1, h7⟩ := first_seventh_mass_rational K hw hphase
  obtain ⟨h3, h5⟩ := LocalResponse.actual_third_fifth_mass_bounds K hw hz
  have h1s := pow_le_pow_left₀ (SwitchMass.amplitude_nonneg _ 1) h1 2
  have h3s := pow_le_pow_left₀ (SwitchMass.amplitude_nonneg _ 3) h3 2
  have h5s := pow_le_pow_left₀ (SwitchMass.amplitude_nonneg _ 5) h5 2
  have h7s := pow_le_pow_left₀ (SwitchMass.amplitude_nonneg _ 7) h7 2
  have he := SwitchMass.energy_le (SwitchMass.bodyMasses K)
  nlinarith

def potentialSlope (K : ConvexBody) : ℝ :=
  (Real.pi / 2) * SwitchMass.amplitude (SwitchMass.bodyMasses K) 1 +
    (21 / 50) * SwitchMass.amplitude (SwitchMass.bodyMasses K) 3 +
    (27 / 100) * SwitchMass.amplitude (SwitchMass.bodyMasses K) 5 +
    (3 / 25) * SwitchMass.amplitude (SwitchMass.bodyMasses K) 7

theorem potentialSlope_nonneg (K : ConvexBody) : 0 ≤ potentialSlope K := by
  unfold potentialSlope
  exact add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (by positivity) (SwitchMass.amplitude_nonneg _ _))
    (mul_nonneg (by norm_num) (SwitchMass.amplitude_nonneg _ _)))
    (mul_nonneg (by norm_num) (SwitchMass.amplitude_nonneg _ _)))
    (mul_nonneg (by norm_num) (SwitchMass.amplitude_nonneg _ _))

theorem potentialSlope_fine (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {z : ℝ} (hz : RootSpecification z)
    (hphase : curvatureComplexCoefficient K 1 7 =
      -(‖curvatureComplexCoefficient K 1 7‖ : ℂ)) :
    potentialSlope K ≤ (1041 / 500 : ℝ) * localMoment K +
      (213 / 20 : ℝ) * ActualRecovery.spread K z := by
  have h1 := mul_le_mul_of_nonneg_left (actual_first_mass_bound K hw)
    (show 0 ≤ Real.pi / 2 by positivity)
  have he : (Real.pi / 2) * (localMoment K / Real.pi) = localMoment K / 2 := by
    field_simp [Real.pi_ne_zero]
  rw [he] at h1
  have h7 := (first_seventh_mass_rational K hw hphase).2
  obtain ⟨h3, h5⟩ := LocalResponse.actual_third_fifth_mass_bounds K hw hz
  unfold potentialSlope
  linarith

theorem potential_difference_fine (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {z : ℝ} (hz : RootSpecification z)
    (hphase : curvatureComplexCoefficient K 1 7 =
      -(‖curvatureComplexCoefficient K 1 7‖ : ℂ)) (x y : ℝ) :
    |SwitchMass.potential (SwitchMass.bodyMasses K) x -
      SwitchMass.potential (SwitchMass.bodyMasses K) y| ≤
      ((1041 / 500 : ℝ) * localMoment K + (213 / 20 : ℝ) * ActualRecovery.spread K z) *
        |x - y| :=
  (SwitchMass.potential_difference_le _ x y).trans
    (mul_le_mul_of_nonneg_right (potentialSlope_fine K hw hz hphase) (abs_nonneg _))

theorem actual_mass_parseval (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    (∑ j ∈ Finset.range 14, (mass K j) ^ 2) = (Real.pi ^ 2 / 7) *
      (SwitchMass.amplitude (SwitchMass.bodyMasses K) 1 ^ 2 +
       SwitchMass.amplitude (SwitchMass.bodyMasses K) 3 ^ 2 +
       SwitchMass.amplitude (SwitchMass.bodyMasses K) 5 ^ 2 +
       SwitchMass.amplitude (SwitchMass.bodyMasses K) 7 ^ 2 / 2) := by
  have hp := sum_fourteen_eq_twice_seven (fun j => (mass K j) ^ 2)
    (fun j => by rw [mass_antipodal K hw j]; ring)
  rw [← Fin.sum_univ_eq_sum_range (fun j => (mass K j) ^ 2) 7] at hp
  have he := SwitchMass.finite_parseval (SwitchMass.bodyMasses K)
  change (∑ j : Fin 7, (mass K j.val) ^ 2) = _ at he
  rw [hp, he]
  ring

theorem mass_energy_coarse (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    SwitchMass.energy (SwitchMass.bodyMasses K) ≤ (13 / 40 : ℝ) * localMoment K := by
  let S := SwitchMass.amplitude (SwitchMass.bodyMasses K) 1 ^ 2 +
    SwitchMass.amplitude (SwitchMass.bodyMasses K) 3 ^ 2 +
    SwitchMass.amplitude (SwitchMass.bodyMasses K) 5 ^ 2 +
    SwitchMass.amplitude (SwitchMass.bodyMasses K) 7 ^ 2 / 2
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hp := sum_mass_sq_le K hw
  rw [actual_mass_parseval K hw] at hp
  change (Real.pi ^ 2 / 7) * S ≤ 2 * localMoment K at hp
  have hπ : (49 / 5 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_d6]
  have hprod := mul_le_mul_of_nonneg_right hπ hS
  have hSup : S ≤ (10 / 7 : ℝ) * localMoment K := by nlinarith
  have he := SwitchMass.energy_le (SwitchMass.bodyMasses K)
  have heS : SwitchMass.energy (SwitchMass.bodyMasses K) ≤ (113 / 500 : ℝ) * S := by
    dsimp [S]
    nlinarith [sq_nonneg (SwitchMass.amplitude (SwitchMass.bodyMasses K) 1),
      sq_nonneg (SwitchMass.amplitude (SwitchMass.bodyMasses K) 5),
      sq_nonneg (SwitchMass.amplitude (SwitchMass.bodyMasses K) 7)]
  nlinarith [localMoment_nonneg K hw]

/-- No phase, small spread, or finite-arc assumption enters the coarse
energy estimate. Smallness is only the actual full switch moment. -/
theorem actual_energy_coarse (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hTu : localMoment K ≤ 1 / 225) : actualEnergy K ≤ (13 / 25 : ℝ) * localMoment K := by
  have hm := mass_energy_coarse K hw
  have he := primitive_energy_coarse K hw hTu
  have hy := actual_energy_young K hw
  nlinarith [localMoment_nonneg K hw]

/-- The local triangle spread bound follows from the actual competitor
inequality, rather than being supplied as an extra local hypothesis. -/
theorem competitive_spread_le_half (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {z : ℝ} (hz : RootSpecification z)
    (hcomp : RightExtremal K (rightConstantAt z))
    (hTu : localMoment K ≤ 1 / 225) : ActualRecovery.spread K z ≤ localMoment K / 2 := by
  have hc := LocalCompetitor.right_competitor K hw hz hcomp
  have he := actual_energy_coarse K hw hTu
  have hLambda := mul_le_mul_of_nonneg_right (HeptagonCalibration.lambda_lower hz).le
    (ActualRecovery.spread_nonneg K hw z)
  nlinarith [localMoment_nonneg K hw]

/-- The complete sharp actual local energy estimate (RT19). Every mass,
primitive, cross-term and common-spread input has been derived from `K`. -/
theorem actual_energy_fine (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {z : ℝ} (hz : RootSpecification z)
    (hphase : curvatureComplexCoefficient K 1 7 =
      -(‖curvatureComplexCoefficient K 1 7‖ : ℂ)) :
    actualEnergy K ≤ (59 / 250 : ℝ) * localMoment K * Real.sqrt (localMoment K) +
      (21 / 5 : ℝ) * (localMoment K) ^ 2 +
      35 * ActualRecovery.spread K z * localMoment K +
      89 * (ActualRecovery.spread K z) ^ 2 := by
  have hT := localMoment_nonneg K hw
  have hg := ActualRecovery.spread_nonneg K hw z
  have hm := mass_energy_fine K hw hz hphase
  have he := primitive_energy_fine K hw hz hphase
  have hs := mul_le_mul_of_nonneg_right (potentialSlope_fine K hw hz hphase) hT
  have hc := SwitchPotentialPairing.actual_energy_upper K hw
  change actualEnergy K ≤ SwitchMass.energy (SwitchMass.bodyMasses K) +
    residualEnergy K + potentialSlope K * localMoment K at hc
  nlinarith [sq_nonneg (localMoment K), sq_nonneg (ActualRecovery.spread K z),
    mul_nonneg hg hT]

end Linderholm.LocalEnergy
