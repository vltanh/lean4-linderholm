/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.SwitchMomentFold
public import Linderholm.SimilarityClassification

/-!
# Vanishing actual switch moment determines the heptagon

The reverse comparison between the seventh defect and the switch moment
is an elementary sine bound on the true dihedral density. Thus vanishing
moment implies the already established actual zero-defect rigidity.

Uncompiled source draft.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace Linderholm.SwitchPrimitive

theorem cosine_weight_upper {u : ℝ} (hu : u ∈ Icc 0 heptagonL) :
    Real.cos (7 * u) ≤ 7 * (heptagonL - u) := by
  have h := Real.sin_le (show 0 ≤ 7 * (heptagonL - u) by linarith [hu.2])
  rw [show 7 * (heptagonL - u) = Real.pi / 2 - 7 * u by unfold heptagonL; ring,
    Real.sin_pi_div_two_sub] at h
  unfold heptagonL
  linarith

theorem defect_le_localMoment (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    ActualRecovery.seventhDefect K ≤ (7 / Real.pi) * localMoment K := by
  have hd := DihedralAverage.density_intervalIntegrable K hw 0 heptagonL
  have hc : Continuous (fun u : ℝ => Real.cos (7 * u)) := by fun_prop
  have ht : Continuous (fun u : ℝ => 7 * (heptagonL - u)) := by fun_prop
  have h := intervalIntegral.integral_mono_on heptagonL_pos.le
    (hd.continuousOn_mul hc.continuousOn) (hd.continuousOn_mul ht.continuousOn)
    (fun u hu => mul_le_mul_of_nonneg_right (cosine_weight_upper hu)
      (DihedralAverage.density_bounds K hw u).1)
  have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ 28 / Real.pi by positivity)
  rw [DihedralAverage.seventhDefect_eq_density K hw, localMoment_folded K hw]
  simp only [mul_assoc, intervalIntegral.integral_const_mul] at hm
  convert hm using 1 <;> ring

theorem defect_zero_of_localMoment_zero (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hT : localMoment K = 0) : ActualRecovery.seventhDefect K = 0 := by
  have h := defect_le_localMoment K hw
  rw [hT, mul_zero] at h
  exact le_antisymm h (ActualRecovery.seventhDefect_nonneg K hw)

theorem similar_to_heptagon_of_localMoment_zero (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) (hT : localMoment K = 0) : SimilarToHeptagon K :=
  ZeroDefect.similar_to_heptagon_of_zero K hw (defect_zero_of_localMoment_zero K hw hT)

end Linderholm.SwitchPrimitive
