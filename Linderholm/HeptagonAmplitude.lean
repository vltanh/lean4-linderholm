/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.HeptagonRightMinimum
public import Linderholm.ActualActiveAverage
public import Linderholm.OuterRange

/-!
# Actual global amplitudes of the reference heptagon

The arbitrary-right amplitude is identified from the actual sharp enclosure
minimum and the explicit attaining orientation. This is a supremum over
every orientation in both reflected families.
-/

@[expose] public section
noncomputable section

open Set

namespace Linderholm.HeptagonAmplitude

theorem reference_reflected_amplitude {z : ℝ} (hz : RootSpecification z) :
    AspectComparison.reflectedAmplitude heptagonBody (heptagonAlpha z) =
      MiddleConstants.referenceAmplitude z := by
  have hα : heptagonAlpha z ∈ Ioo 0 (Real.pi / 2) :=
    ⟨Real.arctan_pos.mpr hz.pos, Real.arctan_lt_pi_div_two z⟩
  have hS := heptagonS_pos hz.pos
  have hH := heptagonH_pos hz.pos
  have hcomp := AspectComparison.reflected_comparison heptagonBody
    reuleauxHeptagon_constantWidth hα (heptagon_right_exact hz).1
  change rightConstantAt z * planarArea reuleauxHeptagon ≤
    (SupportModel.numeratorMean (heptagonAlpha z) -
      AspectComparison.reflectedAmplitude heptagonBody (heptagonAlpha z)) ^ 2 / heptagonS z at hcomp
  rw [reuleauxHeptagon_area] at hcomp
  have hscaled := (le_div_iff₀ hS).mp hcomp
  have he : rightConstantAt z * heptagonArea * heptagonS z = heptagonH z ^ 2 := by
    unfold rightConstantAt
    field_simp [heptagonArea_pos.ne', hS.ne']
  rw [he] at hscaled
  have hminimum := AspectComparison.reflected_minimum_ge_one heptagonBody
    reuleauxHeptagon_constantWidth hα
  have hupper : AspectComparison.reflectedAmplitude heptagonBody (heptagonAlpha z) ≤
      MiddleConstants.referenceAmplitude z := by
    have hHle := Analytic.le_of_sq_le_sq_right (le_trans (by norm_num : (0 : ℝ) ≤ 1)
      hminimum) hscaled
    rw [OuterRange.reference_mean_eq] at hHle
    unfold MiddleConstants.referenceAmplitude
    linarith only [hHle]
  have hvalue : AspectComparison.oscillation heptagonBody (heptagonAlpha z)
      (HeptagonRight.orientation z) = -MiddleConstants.referenceAmplitude z := by
    unfold AspectComparison.oscillation SupportModel.numeratorOscillation angularSupport
    rw [← SupportTriangles.numerator_eq_supportModel,
      show SupportTriangles.numerator heptagonBody (HeptagonRight.orientation z) (heptagonAlpha z) =
        heptagonH z from HeptagonRight.numerator_at_orientation hz.1.le hz.2.1.le,
      OuterRange.reference_mean_eq]
    unfold MiddleConstants.referenceAmplitude
    ring
  have hpoint := (AspectComparison.amplitude_spec heptagonBody
    reuleauxHeptagon_constantWidth (heptagonAlpha z)).1 (HeptagonRight.orientation z)
  have hlower : MiddleConstants.referenceAmplitude z ≤
      AspectComparison.reflectedAmplitude heptagonBody (heptagonAlpha z) := by
    have h := neg_le_abs (AspectComparison.oscillation heptagonBody (heptagonAlpha z)
      (HeptagonRight.orientation z))
    rw [hvalue] at h hpoint
    unfold AspectComparison.reflectedAmplitude
    linarith [le_max_left (AspectComparison.amplitude heptagonBody (heptagonAlpha z))
      (AspectComparison.amplitude heptagonBody (Real.pi / 2 - heptagonAlpha z))]
  exact le_antisymm hupper hlower

end Linderholm.HeptagonAmplitude
