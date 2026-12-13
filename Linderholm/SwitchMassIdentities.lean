module

public import Linderholm.SwitchPrimitive

@[expose] public section

/-!
# The signed cell masses are the jumps of the actual tents

The reference curvature fixes the sign on both open half-cells. Consequently
the physical cell mass is the signed difference of the two primitive heights.
This proves the full-circle squared-mass bound and the sharp mass-linear
primitive estimate for arbitrary width-one bodies.

Uncompiled source draft.
-/

noncomputable section

namespace Linderholm.SwitchPrimitive

open Set MeasureTheory
open scoped BigOperators
open PrimitiveRamp

def cellSign (j : ℕ) : ℝ := (-1) ^ j

theorem cellSign_abs (j : ℕ) : |cellSign j| = 1 := by simp [cellSign, abs_pow]

theorem cellSign_sq (j : ℕ) : (cellSign j) ^ 2 = 1 := by
  rw [← sq_abs, cellSign_abs]
  norm_num

theorem cellSign_succ (j : ℕ) : cellSign (j + 1) = -cellSign j := by
  simp [cellSign, pow_succ]

theorem deviation_mul_cosine (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (θ : ℝ) :
    ActualRecovery.deviation K θ * Real.cos (7 * θ) = density K θ * |Real.cos (7 * θ)| := by
  have h := ActualRecovery.weighted_deviation_identity K hw θ
  have hr : ActualRecovery.referenceStep θ * Real.cos (7 * θ) = -|Real.cos (7 * θ)| / 2 := by
    by_cases hc : 0 ≤ Real.cos (7 * θ)
    · simp only [ActualRecovery.referenceStep, if_pos hc, abs_of_nonneg hc]
      ring
    · simp only [ActualRecovery.referenceStep, if_neg hc, abs_of_neg (lt_of_not_ge hc)]
      ring
  unfold density ActualRecovery.deviation at *
  nlinarith

theorem deviation_of_cell_cosine (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (j : ℕ) {θ c : ℝ} (hc : 0 < c) (hcos : Real.cos (7 * θ) = cellSign j * c) :
    ActualRecovery.deviation K θ = cellSign j * density K θ := by
  have h := deviation_mul_cosine K hw θ
  rw [hcos, abs_mul, cellSign_abs, one_mul, abs_of_pos hc] at h
  have he : ActualRecovery.deviation K θ * cellSign j = density K θ := by
    apply mul_right_cancel₀ hc.ne'
    simpa only [mul_assoc] using h
  calc
    _ = ActualRecovery.deviation K θ * (cellSign j) ^ 2 := by rw [cellSign_sq]; ring
    _ = (ActualRecovery.deviation K θ * cellSign j) * cellSign j := by ring
    _ = _ := by rw [he]; ring

theorem cosine_positive_half {u : ℝ} (hu : u ∈ Ioo 0 heptagonL) :
    0 < Real.cos (7 * u) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> unfold heptagonL at hu <;> linarith [hu.1, hu.2, Real.pi_pos]

theorem deviation_left (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (j : ℕ)
    {u : ℝ} (hu : u ∈ Ioo 0 heptagonL) :
    ActualRecovery.deviation K ((j : ℝ) * heptagonP + u) = cellSign j * leftDensity K j u := by
  rw [leftDensity_value]
  apply deviation_of_cell_cosine K hw j (cosine_positive_half hu)
  rw [show 7 * ((j : ℝ) * heptagonP + u) = 7 * u + (j : ℝ) * Real.pi by
    unfold heptagonP; ring, Real.cos_add_nat_mul_pi]
  rfl

theorem deviation_right (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (j : ℕ)
    {u : ℝ} (hu : u ∈ Ioo 0 heptagonL) :
    ActualRecovery.deviation K (((j + 1 : ℕ) : ℝ) * heptagonP - u) =
      -cellSign j * rightDensity K j u := by
  rw [rightDensity_value, ← cellSign_succ]
  apply deviation_of_cell_cosine K hw (j + 1) (cosine_positive_half hu)
  rw [show 7 * (((j + 1 : ℕ) : ℝ) * heptagonP - u) =
    -(7 * u) + ((j + 1 : ℕ) : ℝ) * Real.pi by unfold heptagonP; ring,
    Real.cos_add_nat_mul_pi, Real.cos_neg]
  rfl

theorem deviation_intervalIntegrable (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (a b : ℝ) : IntervalIntegrable (ActualRecovery.deviation K) volume a b :=
  RealFourier.bounded_intervalIntegrable (ActualRecovery.deviation_measurable K)
    (ActualRecovery.deviation_abs_le K hw) a b

theorem mass_eq_signed_tent (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (j : ℕ) :
    mass K j = cellSign j * tentMass (leftDensity K j) (rightDensity K j) heptagonL := by
  have hleft : (∫ u in (0 : ℝ)..heptagonL,
      ActualRecovery.deviation K ((j : ℝ) * heptagonP + u)) =
      cellSign j * ramp (leftDensity K j) heptagonL := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le heptagonL_pos.le
    intro u hu
    exact deviation_left K hw j hu
  have hright : (∫ u in (0 : ℝ)..heptagonL,
      ActualRecovery.deviation K (((j + 1 : ℕ) : ℝ) * heptagonP - u)) =
      -cellSign j * ramp (rightDensity K j) heptagonL := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le heptagonL_pos.le
    intro u hu
    exact deviation_right K hw j hu
  rw [intervalIntegral.integral_comp_add_left, add_zero] at hleft
  rw [intervalIntegral.integral_comp_sub_left, sub_zero] at hright
  have hmid : ((j + 1 : ℕ) : ℝ) * heptagonP - heptagonL =
      (j : ℝ) * heptagonP + heptagonL := by
    push_cast
    unfold heptagonP heptagonL
    ring
  rw [hmid] at hright
  unfold mass
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (deviation_intervalIntegrable K hw ((j : ℝ) * heptagonP)
      ((j : ℝ) * heptagonP + heptagonL))
    (deviation_intervalIntegrable K hw ((j : ℝ) * heptagonP + heptagonL)
      (((j + 1 : ℕ) : ℝ) * heptagonP)), hleft, hright]
  unfold tentMass
  ring

theorem mass_abs_eq_tent (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (j : ℕ) :
    |mass K j| = |tentMass (leftDensity K j) (rightDensity K j) heptagonL| := by
  rw [mass_eq_signed_tent K hw, abs_mul, cellSign_abs, one_mul]

theorem mass_sq_le_cellMoment (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (j : ℕ) :
    (mass K j) ^ 2 ≤ 2 * cellMoment K j := by
  rw [mass_eq_signed_tent K hw, mul_pow, cellSign_sq, one_mul]
  exact tentMass_sq_le (leftDensity_isDensity K hw j) (rightDensity_isDensity K hw j)
    heptagonL_pos.le

/-- The full fourteen-cell mass bound in RT10. -/
theorem sum_mass_sq_le (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    (∑ j ∈ Finset.range 14, (mass K j) ^ 2) ≤ 2 * localMoment K := by
  rw [localMoment, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => mass_sq_le_cellMoment K hw j

def maxMass (K : ConvexBody) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 7 => |mass K j.val|)

theorem mass_le_maxMass (K : ConvexBody) (j : Fin 7) : |mass K j.val| ≤ maxMass K :=
  Finset.le_sup' (fun j : Fin 7 => |mass K j.val|) (Finset.mem_univ j)

theorem maxMass_nonneg (K : ConvexBody) : 0 ≤ maxMass K :=
  (abs_nonneg (mass K 0)).trans (mass_le_maxMass K 0)

theorem cellSquare_mass_linear (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (j : ℕ) :
    cellSquare K j ≤ (2 / 3 : ℝ) * cellMoment K j * Real.sqrt (cellMoment K j) +
      |mass K j| * cellMoment K j / 2 := by
  rw [mass_abs_eq_tent K hw]
  exact tent_mass_linear (leftDensity_isDensity K hw j) (rightDensity_isDensity K hw j)
    heptagonL_pos.le

/-- The sharp mass-linear full-circle primitive estimate (RP9). -/
theorem primitiveSquare_mass_linear (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    primitiveSquare K ≤ (2 / (3 * Real.sqrt 2)) * localMoment K *
      Real.sqrt (localMoment K) + maxMass K * localMoment K / 2 := by
  have hsum : (∑ j ∈ Finset.range 7, cellSquare K j) ≤
      (2 / 3 : ℝ) * ∑ j ∈ Finset.range 7, cellMoment K j * Real.sqrt (cellMoment K j) +
        (maxMass K / 2) * ∑ j ∈ Finset.range 7, cellMoment K j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j hj
    have hj7 : j < 7 := Finset.mem_range.mp hj
    have hmass := mass_le_maxMass K ⟨j, hj7⟩
    have hprod := mul_le_mul_of_nonneg_right hmass (cellMoment_nonneg K hw j)
    have h := cellSquare_mass_linear K hw j
    nlinarith
  have hp := paired_sum_mul_sqrt_le (Finset.range 7) (cellMoment K)
    (fun j _ => cellMoment_nonneg K hw j)
  rw [← localMoment_paired K hw] at hp
  have he : (2 / (3 * Real.sqrt 2)) * localMoment K * Real.sqrt (localMoment K) =
      (2 / 3 : ℝ) * (localMoment K * Real.sqrt (localMoment K) / Real.sqrt 2) := by ring
  rw [he, primitiveSquare_paired K hw]
  have hT := localMoment_paired K hw
  have hTm := congrArg (fun x : ℝ => maxMass K * x / 2) hT
  nlinarith

end Linderholm.SwitchPrimitive
