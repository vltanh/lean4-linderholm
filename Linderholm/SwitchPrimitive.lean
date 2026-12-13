module

public import Linderholm.PrimitiveRamp
public import Linderholm.DihedralDefect
public import Linderholm.WeightedRigidity

@[expose] public section

/-!
# Actual switch-cell masses and antipodally paired primitive moments

The cell data below are integrals of the actual curvature discrepancy.
Antipodality is proved almost everywhere, so exceptional support directions
and the values chosen at the reference switches do not affect the argument.
The full-circle estimates retain the indispensable antipodal factor.

-/

noncomputable section

namespace Linderholm.SwitchPrimitive

open Set MeasureTheory
open scoped BigOperators
open PrimitiveRamp

def switch (j : ℕ) : ℝ := (j : ℝ) * heptagonP + heptagonL

def mass (K : ConvexBody) (j : ℕ) : ℝ :=
  ∫ θ in (j : ℝ) * heptagonP..((j + 1 : ℕ) : ℝ) * heptagonP,
    ActualRecovery.deviation K θ

def density (K : ConvexBody) (θ : ℝ) : ℝ := |ActualRecovery.deviation K θ|

def leftDensity (K : ConvexBody) (j : ℕ) : ℝ → ℝ :=
  actualLeftDensity K (switch j) heptagonL

def rightDensity (K : ConvexBody) (j : ℕ) : ℝ → ℝ :=
  actualRightDensity K (switch j) heptagonL

def cellMoment (K : ConvexBody) (j : ℕ) : ℝ :=
  tentMoment (leftDensity K j) (rightDensity K j) heptagonL

def cellSquare (K : ConvexBody) (j : ℕ) : ℝ :=
  tentSquare (leftDensity K j) (rightDensity K j) heptagonL

def localMoment (K : ConvexBody) : ℝ := ∑ j ∈ Finset.range 14, cellMoment K j

def primitiveSquare (K : ConvexBody) : ℝ := ∑ j ∈ Finset.range 14, cellSquare K j

theorem leftDensity_value (K : ConvexBody) (j : ℕ) (u : ℝ) :
    leftDensity K j u = density K ((j : ℝ) * heptagonP + u) := by
  unfold leftDensity actualLeftDensity switch density
  congr 2
  ring

theorem rightDensity_value (K : ConvexBody) (j : ℕ) (u : ℝ) :
    rightDensity K j u = density K (((j + 1 : ℕ) : ℝ) * heptagonP - u) := by
  unfold rightDensity actualRightDensity switch density
  congr 2
  push_cast
  unfold heptagonP heptagonL
  ring

theorem density_isDensity (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    IsDensity (density K) :=
  ⟨(ActualRecovery.deviation_measurable K).abs,
    fun θ => ⟨abs_nonneg _, ActualRecovery.deviation_abs_le K hw θ⟩⟩

theorem leftDensity_isDensity (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (j : ℕ) : IsDensity (leftDensity K j) :=
  actualLeftDensity_isDensity K hw (switch j) heptagonL

theorem rightDensity_isDensity (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (j : ℕ) : IsDensity (rightDensity K j) :=
  actualRightDensity_isDensity K hw (switch j) heptagonL

theorem referenceStep_antipodal {θ : ℝ} (hθ : Real.cos (7 * θ) ≠ 0) :
    ActualRecovery.referenceStep (θ + Real.pi) = -ActualRecovery.referenceStep θ := by
  rw [ActualRecovery.referenceStep, DihedralAverage.cosine_seven_antipodal,
    ActualRecovery.referenceStep]
  by_cases h : 0 ≤ Real.cos (7 * θ)
  · have hpos : 0 < Real.cos (7 * θ) := lt_of_le_of_ne h (Ne.symm hθ)
    rw [if_pos h, if_neg (by linarith)]
    norm_num
  · rw [if_neg h, if_pos (by linarith [lt_of_not_ge h])]
    norm_num

theorem deviation_antipodal (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    ∀ᵐ θ : ℝ, ActualRecovery.deviation K (θ + Real.pi) = -ActualRecovery.deviation K θ := by
  filter_upwards [centeredCurvature_antipodal_ae K hw,
    WeightedRigidity.abs_cosine_pos_ae 7 0 (by norm_num)] with θ hρ hcos
  have hc : Real.cos (7 * θ) ≠ 0 := by
    apply abs_pos.mp
    simpa only [add_zero] using hcos
  unfold ActualRecovery.deviation
  rw [hρ, referenceStep_antipodal hc]
  ring

theorem density_antipodal (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    ∀ᵐ θ : ℝ, density K (θ + Real.pi) = density K θ := by
  filter_upwards [deviation_antipodal K hw] with θ hθ
  simp only [density, hθ, abs_neg]

theorem mass_antipodal (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (j : ℕ) :
    mass K (j + 7) = -mass K j := by
  have h : (∫ θ in (j : ℝ) * heptagonP..((j + 1 : ℕ) : ℝ) * heptagonP,
      ActualRecovery.deviation K (θ + Real.pi)) =
      -(∫ θ in (j : ℝ) * heptagonP..((j + 1 : ℕ) : ℝ) * heptagonP,
        ActualRecovery.deviation K θ) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [deviation_antipodal K hw] with θ hθ _
    exact hθ
  rw [intervalIntegral.integral_comp_add_right] at h
  unfold mass
  convert h using 1 <;> congr 1 <;> push_cast <;> unfold heptagonP <;> ring

theorem leftDensity_antipodal (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (j : ℕ) : leftDensity K (j + 7) =ᵐ[volume] leftDensity K j := by
  filter_upwards [DihedralAverage.ae_shift (density_antipodal K hw)
    ((j : ℝ) * heptagonP)] with u hu
  rw [leftDensity_value, leftDensity_value]
  convert hu using 1 <;> congr 1 <;> push_cast <;> unfold heptagonP <;> ring

theorem rightDensity_antipodal (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (j : ℕ) : rightDensity K (j + 7) =ᵐ[volume] rightDensity K j := by
  filter_upwards [DihedralAverage.ae_reflected_shift (density_antipodal K hw)
    (((j + 1 : ℕ) : ℝ) * heptagonP)] with u hu
  rw [rightDensity_value, rightDensity_value]
  convert hu using 1 <;> congr 1 <;> push_cast <;> unfold heptagonP <;> ring

theorem ramp_congr_ae {v w : ℝ → ℝ} (h : v =ᵐ[volume] w) : ramp v = ramp w := by
  funext x
  apply intervalIntegral.integral_congr_ae
  filter_upwards [h] with t ht _
  exact ht

theorem cellMoment_antipodal (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (j : ℕ) : cellMoment K (j + 7) = cellMoment K j := by
  have hL := ramp_congr_ae (leftDensity_antipodal K hw j)
  have hR := ramp_congr_ae (rightDensity_antipodal K hw j)
  simp only [cellMoment, tentMoment, firstMoment, hL, hR]

theorem cellSquare_antipodal (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (j : ℕ) : cellSquare K (j + 7) = cellSquare K j := by
  have hL := ramp_congr_ae (leftDensity_antipodal K hw j)
  have hR := ramp_congr_ae (rightDensity_antipodal K hw j)
  simp only [cellSquare, tentSquare, squareMoment, hL, hR]

theorem sum_fourteen_eq_twice_seven (f : ℕ → ℝ)
    (hf : ∀ j, f (j + 7) = f j) :
    (∑ j ∈ Finset.range 14, f j) = 2 * ∑ j ∈ Finset.range 7, f j := by
  rw [show (14 : ℕ) = 7 + 7 by decide, Finset.sum_range_add]
  have he : (∑ j ∈ Finset.range 7, f (7 + j)) = ∑ j ∈ Finset.range 7, f j := by
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.add_comm 7 j, hf]
  rw [he]
  ring

theorem localMoment_paired (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    localMoment K = 2 * ∑ j ∈ Finset.range 7, cellMoment K j :=
  sum_fourteen_eq_twice_seven _ (cellMoment_antipodal K hw)

theorem primitiveSquare_paired (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    primitiveSquare K = 2 * ∑ j ∈ Finset.range 7, cellSquare K j :=
  sum_fourteen_eq_twice_seven _ (cellSquare_antipodal K hw)

theorem cellMoment_nonneg (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (j : ℕ) :
    0 ≤ cellMoment K j :=
  tentMoment_nonneg (leftDensity_isDensity K hw j) (rightDensity_isDensity K hw j)
    heptagonL_pos.le

theorem localMoment_nonneg (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    0 ≤ localMoment K := Finset.sum_nonneg fun j _ => cellMoment_nonneg K hw j

/-- The full-circle sharp mass-free primitive bound (RP8). -/
theorem primitiveSquare_mass_free (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    primitiveSquare K ≤ (2 / 3 : ℝ) * localMoment K * Real.sqrt (localMoment K) := by
  have hsum : (∑ j ∈ Finset.range 7, cellSquare K j) ≤
      (2 * Real.sqrt 2 / 3) *
        ∑ j ∈ Finset.range 7, cellMoment K j * Real.sqrt (cellMoment K j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    simpa only [cellSquare, cellMoment, mul_assoc] using
      tent_mass_free (leftDensity_isDensity K hw j) (rightDensity_isDensity K hw j)
        heptagonL_pos.le
  have hp := paired_sum_mul_sqrt_le (Finset.range 7) (cellMoment K)
    (fun j _ => cellMoment_nonneg K hw j)
  rw [← localMoment_paired K hw] at hp
  have hs := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 * Real.sqrt 2 / 3 by positivity)
  have he : (2 * Real.sqrt 2 / 3) *
      (localMoment K * Real.sqrt (localMoment K) / Real.sqrt 2) =
      (2 / 3 : ℝ) * localMoment K * Real.sqrt (localMoment K) := by
    field_simp
    <;> ring
  rw [he] at hs
  rw [primitiveSquare_paired K hw]
  nlinarith

theorem cosine_weight_lower {u : ℝ} (hu : u ∈ Icc 0 heptagonL) :
    (14 / Real.pi) * (heptagonL - u) ≤ Real.cos (7 * u) := by
  have hd : 0 ≤ 7 * (heptagonL - u) := by linarith [hu.2]
  have hdu : 7 * (heptagonL - u) ≤ Real.pi / 2 := by
    unfold heptagonL
    linarith [hu.1]
  have h := Real.mul_le_sin hd hdu
  have hc : Real.sin (7 * (heptagonL - u)) = Real.cos (7 * u) := by
    rw [show 7 * (heptagonL - u) = Real.pi / 2 - 7 * u by unfold heptagonL; ring,
      Real.sin_pi_div_two_sub]
  rw [hc] at h
  convert h using 1 <;> ring

def cellWeight (K : ConvexBody) (j : ℕ) : ℝ :=
  (∫ u in (0 : ℝ)..heptagonL, Real.cos (7 * u) * leftDensity K j u) +
  ∫ u in (0 : ℝ)..heptagonL, Real.cos (7 * u) * rightDensity K j u

theorem cellMoment_le_weight (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (j : ℕ) : (14 / Real.pi) * cellMoment K j ≤ cellWeight K j := by
  have hleft := leftDensity_isDensity K hw j
  have hright := rightDensity_isDensity K hw j
  have hbound (v : ℝ → ℝ) (hv : IsDensity v) :
      (14 / Real.pi) * firstMoment v heptagonL ≤
        ∫ u in (0 : ℝ)..heptagonL, Real.cos (7 * u) * v u := by
    rw [firstMoment_eq_distanceMoment hv, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on heptagonL_pos.le
      (((hv.intervalIntegrable _ _).continuousOn_mul (by fun_prop)).const_mul _)
      ((hv.intervalIntegrable _ _).continuousOn_mul (by fun_prop))
    intro u hu
    have h := mul_le_mul_of_nonneg_right (cosine_weight_lower hu) (hv.2 u).1
    simpa only [mul_assoc] using h
  have hl := hbound _ hleft
  have hr := hbound _ hright
  unfold cellMoment tentMoment cellWeight
  linarith

theorem abs_cosine_left (j : ℕ) {u : ℝ} (hu : u ∈ Icc 0 heptagonL) :
    |Real.cos (7 * ((j : ℝ) * heptagonP + u))| = Real.cos (7 * u) := by
  rw [show 7 * ((j : ℝ) * heptagonP + u) = 7 * u + (j : ℝ) * Real.pi by
    unfold heptagonP; ring, Real.cos_add_nat_mul_pi, abs_mul, abs_pow]
  simp only [abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (DihedralAverage.cosine_seven_nonneg hu)]

theorem abs_cosine_right (j : ℕ) {u : ℝ} (hu : u ∈ Icc 0 heptagonL) :
    |Real.cos (7 * (((j + 1 : ℕ) : ℝ) * heptagonP - u))| = Real.cos (7 * u) := by
  rw [show 7 * (((j + 1 : ℕ) : ℝ) * heptagonP - u) =
    -(7 * u) + ((j + 1 : ℕ) : ℝ) * Real.pi by unfold heptagonP; ring,
    Real.cos_add_nat_mul_pi, Real.cos_neg, abs_mul, abs_pow]
  simp only [abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (DihedralAverage.cosine_seven_nonneg hu)]

theorem cellWeight_eq_integral (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (j : ℕ) : cellWeight K j =
      ∫ θ in (j : ℝ) * heptagonP..((j + 1 : ℕ) : ℝ) * heptagonP,
        DihedralAverage.defectWeight K θ := by
  have hleft : (∫ u in (0 : ℝ)..heptagonL, Real.cos (7 * u) * leftDensity K j u) =
      ∫ u in (0 : ℝ)..heptagonL,
        DihedralAverage.defectWeight K ((j : ℝ) * heptagonP + u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le heptagonL_pos.le] at hu
    dsimp only
    unfold DihedralAverage.defectWeight
    rw [abs_cosine_left j hu, leftDensity_value]
    unfold density
    ring
  have hright : (∫ u in (0 : ℝ)..heptagonL, Real.cos (7 * u) * rightDensity K j u) =
      ∫ u in (0 : ℝ)..heptagonL,
        DihedralAverage.defectWeight K (((j + 1 : ℕ) : ℝ) * heptagonP - u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le heptagonL_pos.le] at hu
    dsimp only
    unfold DihedralAverage.defectWeight
    rw [abs_cosine_right j hu, rightDensity_value]
    unfold density
    ring
  unfold cellWeight
  rw [hleft, hright, intervalIntegral.integral_comp_add_left,
    intervalIntegral.integral_comp_sub_left, add_zero, sub_zero]
  have hmid : ((j + 1 : ℕ) : ℝ) * heptagonP - heptagonL =
      (j : ℝ) * heptagonP + heptagonL := by
    push_cast
    unfold heptagonP heptagonL
    ring
  rw [hmid]
  exact intervalIntegral.integral_add_adjacent_intervals
    (DihedralAverage.defectWeight_intervalIntegrable K hw _ _)
    (DihedralAverage.defectWeight_intervalIntegrable K hw _ _)

theorem sum_cellWeight (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    (∑ j ∈ Finset.range 14, cellWeight K j) = Real.pi * ActualRecovery.seventhDefect K := by
  simp_rw [cellWeight_eq_integral K hw]
  rw [intervalIntegral.sum_integral_adjacent_intervals]
  · simp only [Nat.cast_zero, Nat.cast_ofNat, zero_mul]
    rw [show (14 : ℝ) * heptagonP = 2 * Real.pi by unfold heptagonP; ring]
    unfold ActualRecovery.seventhDefect DihedralAverage.defectWeight
    field_simp [Real.pi_ne_zero]
  · intro k hk
    exact DihedralAverage.defectWeight_intervalIntegrable K hw _ _

/-- The local moment is automatically small in the near-heptagon range. -/
theorem localMoment_le_defect (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    localMoment K ≤ (Real.pi ^ 2 / 14) * ActualRecovery.seventhDefect K := by
  have hsum := Finset.sum_le_sum (s := Finset.range 14)
    (fun j _ => cellMoment_le_weight K hw j)
  rw [← Finset.mul_sum, sum_cellWeight K hw] at hsum
  change (14 / Real.pi) * localMoment K ≤ Real.pi * ActualRecovery.seventhDefect K at hsum
  have h := mul_le_mul_of_nonneg_left hsum Real.pi_pos.le
  field_simp [Real.pi_ne_zero] at h
  nlinarith

theorem localMoment_small (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (he : ActualRecovery.seventhDefect K ≤ 1 / 160) : localMoment K ≤ 1 / 225 := by
  have h := localMoment_le_defect K hw
  have hbound := mul_le_mul_of_nonneg_left he (show 0 ≤ Real.pi ^ 2 / 14 by positivity)
  have hp₀ : Real.pi < (22 / 7 : ℝ) := by linarith [Real.pi_lt_d6]
  have hp : Real.pi ^ 2 < (22 / 7 : ℝ) ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hp₀) (show 0 < 22 / 7 + Real.pi by positivity)]
  nlinarith

end Linderholm.SwitchPrimitive
