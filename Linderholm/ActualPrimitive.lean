module

public import Linderholm.FourierPrimitiveEnergy

@[expose] public section

/-!
# The actual bounded switch primitive on the whole circle

The primitive is assembled from twenty-eight explicit half-cell ramps.
Its jumps are retained, and its first and second integral moments are
identified with the previously proved cell moments.  Thus the sharp
primitive energy estimate is instantiated with an actual function of the
given body, with no assumed moment identities.

-/

noncomputable section

namespace Linderholm.SwitchPrimitive

open Set MeasureTheory
open scoped BigOperators
open PrimitiveRamp

abbrev Piece := Fin 14 × Fin 2

def pieceIndex (i : Piece) : ℕ := 2 * i.1.val + i.2.val

def pieceInterval (i : Piece) : Set ℝ :=
  Ioc ((pieceIndex i : ℝ) * heptagonL) (((pieceIndex i + 1 : ℕ) : ℝ) * heptagonL)

def pieceValue (K : ConvexBody) (i : Piece) (θ : ℝ) : ℝ :=
  if i.2 = 0 then
    cellSign i.1.val * ramp (leftDensity K i.1.val) (θ - (i.1.val : ℝ) * heptagonP)
  else
    cellSign i.1.val * ramp (rightDensity K i.1.val)
      (((i.1.val + 1 : ℕ) : ℝ) * heptagonP - θ)

def piece (K : ConvexBody) (i : Piece) : ℝ → ℝ :=
  (pieceInterval i).indicator (pieceValue K i)

def primitive (K : ConvexBody) (θ : ℝ) : ℝ := ∑ i : Piece, piece K i θ

theorem pieceIndex_injective : Function.Injective pieceIndex := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  change 2 * i.val + a.val = 2 * j.val + b.val at h
  apply Prod.ext <;> apply Fin.ext
  · change i.val = j.val
    omega
  · change a.val = b.val
    omega

theorem pieceIndex_lt (i : Piece) : pieceIndex i < 28 := by
  unfold pieceIndex
  omega

theorem pieceInterval_subset (i : Piece) : pieceInterval i ⊆ Ioc 0 (2 * Real.pi) := by
  intro θ hθ
  obtain ⟨hlo, hhi⟩ := hθ
  have hi : ((pieceIndex i + 1 : ℕ) : ℝ) ≤ 28 := by
    exact_mod_cast Nat.succ_le_of_lt (pieceIndex_lt i)
  have hmul := mul_le_mul_of_nonneg_right hi heptagonL_pos.le
  have hzero : 0 ≤ (pieceIndex i : ℝ) * heptagonL :=
    mul_nonneg (Nat.cast_nonneg _) heptagonL_pos.le
  have hperiod : (28 : ℝ) * heptagonL = 2 * Real.pi := by unfold heptagonL; ring
  exact ⟨hzero.trans_lt hlo, hhi.trans (hmul.trans_eq hperiod)⟩

theorem pieceInterval_unique {i j : Piece} {θ : ℝ}
    (hi : θ ∈ pieceInterval i) (hj : θ ∈ pieceInterval j) : i = j := by
  apply pieceIndex_injective
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have h' : ((pieceIndex i + 1 : ℕ) : ℝ) ≤ (pieceIndex j : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt h
    have hmul := mul_le_mul_of_nonneg_right h' heptagonL_pos.le
    exact (not_lt_of_ge (hi.2.trans hmul)) hj.1
  · have h' : ((pieceIndex j + 1 : ℕ) : ℝ) ≤ (pieceIndex i : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt h
    have hmul := mul_le_mul_of_nonneg_right h' heptagonL_pos.le
    exact (not_lt_of_ge (hj.2.trans hmul)) hi.1

theorem pieceValue_continuous (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (i : Piece) : Continuous (pieceValue K i) := by
  have hL := (ramp_lipschitz (leftDensity_isDensity K hw i.1.val)).continuous
  have hR := (ramp_lipschitz (rightDensity_isDensity K hw i.1.val)).continuous
  unfold pieceValue
  split_ifs <;> fun_prop

theorem piece_measurable (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (i : Piece) : Measurable (piece K i) :=
  (pieceValue_continuous K hw i).measurable.indicator measurableSet_Ioc

theorem primitive_measurable (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    Measurable (primitive K) := by
  exact Finset.measurable_sum Finset.univ (fun i _ => piece_measurable K hw i)

theorem ramp_abs_le {v : ℝ → ℝ} (hv : IsDensity v) (x : ℝ) : |ramp v x| ≤ |x| := by
  have h := (lipschitzWith_iff_norm_sub_le.mp (ramp_lipschitz hv)) x 0
  simpa only [ramp_zero, sub_zero, Real.norm_eq_abs, NNReal.coe_one, one_mul] using h

theorem pieceValue_abs_le (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (i : Piece) {θ : ℝ} (hθ : θ ∈ pieceInterval i) : |pieceValue K i θ| ≤ heptagonL := by
  rcases i with ⟨j, b⟩
  fin_cases b
  · have hu : θ - (j.val : ℝ) * heptagonP ∈ Icc 0 heptagonL := by
      simp only [pieceInterval, pieceIndex, Prod.fst, Prod.snd, Fin.val_zero,
        add_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mem_Ioc] at hθ
      unfold heptagonP heptagonL at *
      constructor <;> linarith [hθ.1, hθ.2]
    simp [pieceValue, abs_mul, cellSign_abs]
    exact (ramp_abs_le (leftDensity_isDensity K hw j.val) _).trans
      ((abs_of_nonneg hu.1).trans_le hu.2)
  · have hu : ((j.val + 1 : ℕ) : ℝ) * heptagonP - θ ∈ Icc 0 heptagonL := by
      simp only [pieceInterval, pieceIndex, Prod.fst, Prod.snd, Fin.val_one,
        Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mem_Ioc] at hθ
      push_cast
      unfold heptagonP heptagonL at *
      constructor <;> linarith [hθ.1, hθ.2]
    simp [pieceValue, abs_mul, cellSign_abs]
    push_cast at hu
    exact (ramp_abs_le (rightDensity_isDensity K hw j.val) _).trans
      ((abs_of_nonneg hu.1).trans_le hu.2)

theorem piece_abs_le (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (i : Piece) (θ : ℝ) : |piece K i θ| ≤ heptagonL := by
  by_cases hθ : θ ∈ pieceInterval i
  · rw [piece, indicator_of_mem hθ]
    exact pieceValue_abs_le K hw i hθ
  · rw [piece, indicator_of_notMem hθ, abs_zero]
    exact heptagonL_pos.le

theorem primitive_abs_le (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (θ : ℝ) :
    |primitive K θ| ≤ 28 * heptagonL := by
  calc
    _ ≤ ∑ i : Piece, |piece K i θ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Piece, heptagonL := Finset.sum_le_sum fun i _ => piece_abs_le K hw i θ
    _ = _ := by simp [Fintype.card_prod, smul_eq_mul]

/-- Composition commutes with this disjoint finite assembly whenever it
preserves zero. This handles both the absolute value and the square. -/
theorem primitive_composition (K : ConvexBody) (F : ℝ → ℝ) (hF : F 0 = 0) (θ : ℝ) :
    F (primitive K θ) =
      ∑ i : Piece, (pieceInterval i).indicator (fun θ => F (pieceValue K i θ)) θ := by
  classical
  by_cases hex : ∃ i : Piece, θ ∈ pieceInterval i
  · obtain ⟨i, hi⟩ := hex
    have hnot (j : Piece) (hji : j ≠ i) : θ ∉ pieceInterval j := by
      intro hj
      exact hji (pieceInterval_unique hj hi)
    have hleft : primitive K θ = pieceValue K i θ := by
      unfold primitive
      rw [Finset.sum_eq_single i]
      · exact indicator_of_mem hi _
      · intro j _ hji
        exact indicator_of_notMem (hnot j hji) _
      · simp
    rw [hleft, Finset.sum_eq_single i]
    · rw [indicator_of_mem hi]
    · intro j _ hji
      exact indicator_of_notMem (hnot j hji) _
    · simp
  · have hnot (i : Piece) : θ ∉ pieceInterval i := fun hi => hex ⟨i, hi⟩
    have hz (i : Piece) : piece K i θ = 0 := indicator_of_notMem (hnot i) _
    have hFz (i : Piece) :
        (pieceInterval i).indicator (fun θ => F (pieceValue K i θ)) θ = 0 :=
      indicator_of_notMem (hnot i) _
    simp only [primitive, hz, hFz, Finset.sum_const_zero, hF]

theorem integral_piece_function (K : ConvexBody) (i : Piece) (F : ℝ → ℝ) :
    (∫ θ in (0 : ℝ)..2 * Real.pi,
      (pieceInterval i).indicator (fun θ => F (pieceValue K i θ)) θ) =
      ∫ θ in (pieceIndex i : ℝ) * heptagonL..((pieceIndex i + 1 : ℕ) : ℝ) * heptagonL,
        F (pieceValue K i θ) := by
  rw [intervalIntegral.integral_of_le (by positivity),
    MeasureTheory.integral_indicator (show MeasurableSet (pieceInterval i) from measurableSet_Ioc),
    Measure.restrict_restrict_of_subset (pieceInterval_subset i),
    intervalIntegral.integral_of_le (by
      have h : (pieceIndex i : ℝ) ≤ ((pieceIndex i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      exact mul_le_mul_of_nonneg_right h heptagonL_pos.le)]
  rfl

theorem integral_primitive_composition (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (F : ℝ → ℝ) (hF : Continuous F) (hF0 : F 0 = 0) :
    (∫ θ in (0 : ℝ)..2 * Real.pi, F (primitive K θ)) =
      ∑ i : Piece, ∫ θ in (pieceIndex i : ℝ) * heptagonL..
        ((pieceIndex i + 1 : ℕ) : ℝ) * heptagonL, F (pieceValue K i θ) := by
  simp_rw [primitive_composition K F hF0]
  rw [intervalIntegral.integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => integral_piece_function K i F
  · intro i _
    have hi : Integrable
        ((pieceInterval i).indicator (fun θ => F (pieceValue K i θ))) volume := by
      apply (integrable_indicator_iff measurableSet_Ioc).mpr
      exact ((hF.comp (pieceValue_continuous K hw i)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    exact hi.intervalIntegrable

theorem left_piece_interval (j : Fin 14) :
    (pieceIndex (j, 0) : ℝ) * heptagonL = (j.val : ℝ) * heptagonP ∧
    ((pieceIndex (j, 0) + 1 : ℕ) : ℝ) * heptagonL = switch j.val := by
  simp only [pieceIndex, Prod.fst, Prod.snd, Fin.val_zero, add_zero,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, switch]
  constructor <;> unfold heptagonP heptagonL <;> ring

theorem right_piece_interval (j : Fin 14) :
    (pieceIndex (j, 1) : ℝ) * heptagonL = switch j.val ∧
    ((pieceIndex (j, 1) + 1 : ℕ) : ℝ) * heptagonL = ((j.val + 1 : ℕ) : ℝ) * heptagonP := by
  simp only [pieceIndex, Prod.fst, Prod.snd, Fin.val_one,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, switch]
  constructor <;> unfold heptagonP heptagonL <;> ring

theorem left_piece_firstMoment (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (j : Fin 14) :
    (∫ θ in (pieceIndex (j, 0) : ℝ) * heptagonL..
      ((pieceIndex (j, 0) + 1 : ℕ) : ℝ) * heptagonL, |pieceValue K (j, 0) θ|) =
      firstMoment (leftDensity K j.val) heptagonL := by
  rw [(left_piece_interval j).1, (left_piece_interval j).2]
  have he : (∫ θ in (j.val : ℝ) * heptagonP..switch j.val, |pieceValue K (j, 0) θ|) =
      ∫ θ in (j.val : ℝ) * heptagonP..switch j.val,
        ramp (leftDensity K j.val) (θ - (j.val : ℝ) * heptagonP) := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le (by unfold switch; linarith [heptagonL_pos])] at hθ
    simp [pieceValue, abs_mul, cellSign_abs]
    exact ramp_nonneg (leftDensity_isDensity K hw j.val) (sub_nonneg.mpr hθ.1)
  rw [he, intervalIntegral.integral_comp_sub_right, sub_self]
  have hend : switch j.val - (j.val : ℝ) * heptagonP = heptagonL := by unfold switch; ring
  rw [hend]
  rfl

theorem right_piece_firstMoment (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (j : Fin 14) :
    (∫ θ in (pieceIndex (j, 1) : ℝ) * heptagonL..
      ((pieceIndex (j, 1) + 1 : ℕ) : ℝ) * heptagonL, |pieceValue K (j, 1) θ|) =
      firstMoment (rightDensity K j.val) heptagonL := by
  rw [(right_piece_interval j).1, (right_piece_interval j).2]
  have he : (∫ θ in switch j.val..((j.val + 1 : ℕ) : ℝ) * heptagonP,
      |pieceValue K (j, 1) θ|) =
      ∫ θ in switch j.val..((j.val + 1 : ℕ) : ℝ) * heptagonP,
        ramp (rightDensity K j.val) (((j.val + 1 : ℕ) : ℝ) * heptagonP - θ) := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    have horder : switch j.val ≤ ((j.val + 1 : ℕ) : ℝ) * heptagonP := by
      unfold switch heptagonP heptagonL
      push_cast
      linarith [Real.pi_pos]
    rw [uIcc_of_le horder] at hθ
    simp only [pieceValue, show (1 : Fin 2) ≠ 0 by decide, if_false,
      abs_mul, cellSign_abs, one_mul]
    exact abs_of_nonneg (ramp_nonneg (rightDensity_isDensity K hw j.val) (by linarith [hθ.2]))
  rw [he, intervalIntegral.integral_comp_sub_left, sub_self]
  have hend : ((j.val + 1 : ℕ) : ℝ) * heptagonP - switch j.val = heptagonL := by
    unfold switch heptagonP heptagonL
    push_cast
    ring
  rw [hend]
  rfl

theorem left_piece_squareMoment (K : ConvexBody) (j : Fin 14) :
    (∫ θ in (pieceIndex (j, 0) : ℝ) * heptagonL..
      ((pieceIndex (j, 0) + 1 : ℕ) : ℝ) * heptagonL, (pieceValue K (j, 0) θ) ^ 2) =
      squareMoment (leftDensity K j.val) heptagonL := by
  rw [(left_piece_interval j).1, (left_piece_interval j).2]
  simp [pieceValue, mul_pow, cellSign_sq]
  rw [intervalIntegral.integral_comp_sub_right (f := fun u => ramp (leftDensity K j.val) u ^ 2),
    sub_self]
  have hend : switch j.val - (j.val : ℝ) * heptagonP = heptagonL := by unfold switch; ring
  rw [hend]
  rfl

theorem right_piece_squareMoment (K : ConvexBody) (j : Fin 14) :
    (∫ θ in (pieceIndex (j, 1) : ℝ) * heptagonL..
      ((pieceIndex (j, 1) + 1 : ℕ) : ℝ) * heptagonL, (pieceValue K (j, 1) θ) ^ 2) =
      squareMoment (rightDensity K j.val) heptagonL := by
  rw [(right_piece_interval j).1, (right_piece_interval j).2]
  simp only [pieceValue, show (1 : Fin 2) ≠ 0 by decide, if_false,
    mul_pow, cellSign_sq, one_mul]
  rw [intervalIntegral.integral_comp_sub_left (f := fun u => ramp (rightDensity K j.val) u ^ 2),
    sub_self]
  have hend : ((j.val + 1 : ℕ) : ℝ) * heptagonP - switch j.val = heptagonL := by
    unfold switch heptagonP heptagonL
    push_cast
    ring
  rw [hend]
  rfl

theorem primitive_l1 (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    FourierPrimitiveEnergy.l1 (primitive K) = localMoment K := by
  have h := integral_primitive_composition K hw abs continuous_abs (abs_zero : |(0 : ℝ)| = 0)
  rw [Fintype.sum_prod_type] at h
  simp only [Fin.sum_univ_two, left_piece_firstMoment K hw, right_piece_firstMoment K hw] at h
  change FourierPrimitiveEnergy.l1 (primitive K) = ∑ j : Fin 14, cellMoment K j.val at h
  rw [Fin.sum_univ_eq_sum_range] at h
  exact h

theorem primitive_l2 (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    FourierPrimitiveEnergy.l2Squared (primitive K) = primitiveSquare K := by
  have h := integral_primitive_composition K hw (fun x => x ^ 2) (by fun_prop) (by norm_num)
  rw [Fintype.sum_prod_type] at h
  simp only [Fin.sum_univ_two, left_piece_squareMoment, right_piece_squareMoment] at h
  change FourierPrimitiveEnergy.l2Squared (primitive K) = ∑ j : Fin 14, cellSquare K j.val at h
  rw [Fin.sum_univ_eq_sum_range] at h
  exact h

def residualEnergy (K : ConvexBody) : ℝ := FourierPrimitiveEnergy.derivativeEnergy (primitive K)

/-- The actual mass-free residual-energy estimate in RT8. -/
theorem residualEnergy_mass_free (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    residualEnergy K ≤ localMoment K * Real.sqrt (localMoment K) / 3 +
      (localMoment K) ^ 2 / (8 * Real.pi) := by
  have h := FourierPrimitiveEnergy.derivativeEnergy_le (primitive_measurable K hw)
    (primitive_abs_le K hw)
  rw [primitive_l1 K hw, primitive_l2 K hw] at h
  have hp := primitiveSquare_mass_free K hw
  change FourierPrimitiveEnergy.derivativeEnergy (primitive K) ≤ _
  linarith

/-- The actual mass-linear residual-energy estimate in RT8. -/
theorem residualEnergy_mass_linear (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    residualEnergy K ≤ localMoment K * Real.sqrt (localMoment K) / (3 * Real.sqrt 2) +
      maxMass K * localMoment K / 4 + (localMoment K) ^ 2 / (8 * Real.pi) := by
  have h := FourierPrimitiveEnergy.derivativeEnergy_le (primitive_measurable K hw)
    (primitive_abs_le K hw)
  rw [primitive_l1 K hw, primitive_l2 K hw] at h
  have hp := primitiveSquare_mass_linear K hw
  change FourierPrimitiveEnergy.derivativeEnergy (primitive K) ≤ _
  have hs := div_le_div_of_nonneg_right hp (show 0 ≤ (2 : ℝ) by norm_num)
  have he : ((2 / (3 * Real.sqrt 2)) * localMoment K * Real.sqrt (localMoment K) +
      maxMass K * localMoment K / 2) / 2 =
      localMoment K * Real.sqrt (localMoment K) / (3 * Real.sqrt 2) +
        maxMass K * localMoment K / 4 := by ring
  rw [he] at hs
  exact h.trans (add_le_add hs le_rfl)

end Linderholm.SwitchPrimitive
