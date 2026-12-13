/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.CandidateDeficit
public import Linderholm.ActualActiveAverage
public import Linderholm.FiniteEnergyCutoff
public import Linderholm.NearMomentAliases
public import Linderholm.NearConstants
public import Linderholm.MiddleSpectral

/-!
# Near and middle exclusion for arbitrary actual competitors

Both exclusions now use actual-body theorems throughout: the averaged
support calibration, sampled recovery, positive moments, infinite Fourier
tail, containing-triangle comparisons, and exact scalar inequalities.

The phase premise is discharged for every body by RotationNormalization.
There are no assumed numerical constant boxes, energy estimates, or
recovery bounds in the final statements. Uncompiled source draft.
-/

@[expose] public section
noncomputable section

namespace Linderholm.ActualExclusion

open RealFourier

theorem spread_le_gamma (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {z : ℝ} (hz : RootSpecification z) :
    ActualRecovery.spread K z ≤ CandidateDeficit.gamma K z :=
  DihedralAverage.spread_le_gamma K hw hz

theorem gamma_nonneg (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {z : ℝ} (hz : RootSpecification z) : 0 ≤ CandidateDeficit.gamma K z :=
  (ActualRecovery.spread_nonneg K hw z).trans (spread_le_gamma K hw hz)

theorem near_contradiction (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {z : ℝ} (hz : RootSpecification z)
    (hphase : curvatureComplexCoefficient K 1 7 = -(‖curvatureComplexCoefficient K 1 7‖ : ℂ))
    (hcomp : RightExtremal K (rightConstantAt z))
    (he : ActualRecovery.seventhDefect K ∈ Set.Icc (1 / 160 : ℝ) (3 / 40)) : False := by
  let e := ActualRecovery.seventhDefect K
  let g := CandidateDeficit.gamma K z
  have hepos : 0 < e := lt_of_lt_of_le (by norm_num) he.1
  have hN : Near.cutoffAt e = 21 ∨ Near.cutoffAt e = 37 := by
    unfold Near.cutoffAt
    split_ifs <;> simp
  have hNj : (Near.cutoffAt e - 3) / 2 ≤ 17 := by
    rcases hN with h | h <;> rw [h] <;> norm_num
  have hspread : ActualRecovery.spread K z ≤ e * (g / e) := by
    rw [show e * (g / e) = g by field_simp [ne_of_gt hepos]]
    exact spread_le_gamma K hw hz
  have hu : ∀ j ∈ Finset.range ((Near.cutoffAt e - 3) / 2),
      ‖PositiveMoments.curvatureHarmonic K ((2 * j + 3 : ℕ) : ℤ)‖ ≤
        Near.realAmplitude (2 * j + 3) e (g / e) := by
    intro j hj
    have hj17 : j < 17 := lt_of_lt_of_le (Finset.mem_range.mp hj) hNj
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      NearMomentAliases.actual_near_amplitudes K hw hz hphase he.2 hspread j hj17
  have hupper := FiniteEnergyCutoff.near_energy_upper K hw hN e (g / e) hu
  have hlower := CandidateDeficit.rightRequired_le K hw hz hcomp
  have hgap := NearConstants.actual_near_exclusion hz he (gamma_nonneg K hw hz)
    (CandidateDeficit.gamma_cap K hw hz hcomp)
  change Near.energyUpper (Near.cutoffAt e) e (g / e) -
    MiddleBalance.rightRequired z e g < 0 at hgap
  linarith

theorem middle_contradiction (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {z : ℝ} (hz : RootSpecification z)
    (hphase : curvatureComplexCoefficient K 1 7 = -(‖curvatureComplexCoefficient K 1 7‖ : ℂ))
    (hcomp : RightExtremal K (rightConstantAt z))
    (he : ActualRecovery.seventhDefect K ∈ Set.Icc (3 / 40 : ℝ) (1 / 6)) : False := by
  have hupper := MiddleSpectral.selected_envelope K hw hz (spread_le_gamma K hw hz)
    hphase (NearMomentAliases.actual_fifteenth_alias K hw)
  have hlower := CandidateDeficit.max_required_le K hw hz hcomp
  have hg : 0 ≤ CandidateDeficit.gamma K z ∧ CandidateDeficit.gamma K z ≤
      MiddleRange.top z (ActualRecovery.seventhDefect K) := by
    refine ⟨gamma_nonneg K hw hz, ?_⟩
    rw [MiddleRange.top, MiddleBalance.kappa_eq]
    exact CandidateDeficit.gamma_cap K hw hz hcomp
  have hG : isoscelesAmplitude K ∈ Set.Icc 0 MiddleBalance.ceiling :=
    ⟨(isoscelesAmplitude_bounds K hw).1,
      (OuterRange.actual_outer_exclusions K hw hz hcomp).1.le⟩
  have hgap := MiddleBalance.actual_middle_exclusion hz he hg hG
  linarith

/-- Every actual competitor in this closed combined band is excluded. -/
theorem near_middle_contradiction (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {z : ℝ} (hz : RootSpecification z)
    (hphase : curvatureComplexCoefficient K 1 7 = -(‖curvatureComplexCoefficient K 1 7‖ : ℂ))
    (hcomp : RightExtremal K (rightConstantAt z))
    (he : ActualRecovery.seventhDefect K ∈ Set.Icc (1 / 160 : ℝ) (1 / 6)) : False := by
  by_cases h : ActualRecovery.seventhDefect K ≤ 3 / 40
  · exact near_contradiction K hw hz hphase hcomp ⟨he.1, h⟩
  · exact middle_contradiction K hw hz hphase hcomp ⟨(lt_of_not_ge h).le, he.2⟩

end Linderholm.ActualExclusion
