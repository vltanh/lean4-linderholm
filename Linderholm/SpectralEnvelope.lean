/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.VisibleSupport
public import Linderholm.JointHarmonicIntegration
public import Linderholm.AnalyticBounds

/-!
# The complete spectral area envelope of an actual body

Integer classes 8m+1 and 8m+3 encode the invisible and visible real residue
pairs. Every sum here is infinite. The discarded invisible frequencies are
bounded at their actual first tail denominator 224; visible energy is
controlled by the actual global isosceles amplitude. Uncompiled source draft.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ComplexConjugate

namespace Linderholm.SpectralEnvelope

open RealFourier

def curvatureCoefficient (K : ConvexBody) (n : ℤ) : ℂ :=
  complexCoefficient (centeredCurvature K 1) n

def supportCoefficient (K : ConvexBody) (n : ℤ) : ℂ :=
  complexCoefficient (centeredSupport K 1) n

def frequencyWeight (K : ConvexBody) (n : ℤ) : ℝ :=
  ‖curvatureCoefficient K n‖ ^ 2 / ((n : ℝ) ^ 2 - 1)

def invisibleEnergy (K : ConvexBody) : ℝ :=
  4 * ∑' m : ℤ, ‖curvatureCoefficient K (8 * m + 1)‖ ^ 2

def visibleEnergy (K : ConvexBody) : ℝ :=
  4 * ∑' m : ℤ, ‖curvatureCoefficient K (8 * m + 3)‖ ^ 2

def invisibleWeight (K : ConvexBody) : ℝ :=
  4 * ∑' m : ℤ, frequencyWeight K (8 * m + 1)

def visibleWeight (K : ConvexBody) : ℝ :=
  4 * ∑' m : ℤ, frequencyWeight K (8 * m + 3)

def seventhEnergy (K : ConvexBody) : ℝ := 4 * ‖curvatureCoefficient K 7‖ ^ 2

def invisibleCap : ℝ := (2 + Real.sqrt 2) / 8
def constantTerm : ℝ := Real.pi * invisibleCap / 448 +
  9 * Real.pi * JointHarmonic.energyBound / 2240
def amplitudeSlope : ℝ := Real.pi * (Real.sqrt 2 - 1) / 8
def criticalAmplitude : ℝ := 1 / (112 * Real.sqrt 2)

theorem curvature_sq_summable (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    Summable (fun n : ℤ => ‖curvatureCoefficient K n‖ ^ 2) :=
  (bounded_parseval (centeredCurvature_measurable K 1) (centeredCurvature_abs_le K hw)).summable

theorem support_sq_summable (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    Summable (fun n : ℤ => ‖supportCoefficient K n‖ ^ 2) :=
  (bounded_parseval (centeredSupport_continuous K 1).measurable (centeredSupport_abs_le K hw)).summable

theorem cross_summable (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    Summable (fun n : ℤ => inner ℝ (supportCoefficient K n) (curvatureCoefficient K n)) :=
  (bounded_parseval_product (centeredSupport_continuous K 1).measurable
    (centeredSupport_abs_le K hw) (centeredCurvature_measurable K 1)
    (centeredCurvature_abs_le K hw)).summable

theorem frequencyWeight_summable (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    Summable (frequencyWeight K) := (area_deficit_complex_hasSum K hw).summable

theorem curvatureCoefficient_neg (K : ConvexBody) (n : ℤ) :
    curvatureCoefficient K (-n) = conj (curvatureCoefficient K n) :=
  complexCoefficient_neg_index _ n

theorem invisibleEnergy_nonneg (K : ConvexBody) : 0 ≤ invisibleEnergy K :=
  mul_nonneg (by norm_num) (tsum_nonneg fun _ => sq_nonneg _)

theorem visibleEnergy_nonneg (K : ConvexBody) : 0 ≤ visibleEnergy K :=
  mul_nonneg (by norm_num) (tsum_nonneg fun _ => sq_nonneg _)

theorem invisibleEnergy_le (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    invisibleEnergy K ≤ invisibleCap := by
  simpa only [curvatureComplexCoefficient_eq, invisibleEnergy, invisibleCap,
    curvatureCoefficient, tsum_mul_left] using
    OctagonalFourier.actual_curvature_octagonal_energy K hw

theorem energy_split_le (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    invisibleEnergy K + visibleEnergy K ≤ (1 / 2 : ℝ) := by
  have hsplit := IntegerResidues.sum_two_odd_classes (curvature_sq_summable K hw)
    (fun n => by simp only [curvatureCoefficient_neg, Complex.norm_conj])
    (fun n => by simp only [curvatureCoefficient, centered_curvature_even_int_zero K hw,
      norm_zero, zero_pow (by decide : 2 ≠ 0)])
  have hb := curvature_complex_energy_le K hw
  simp only [curvatureComplexCoefficient_eq] at hb
  change (∑' n : ℤ, ‖curvatureCoefficient K n‖ ^ 2) ≤ (1 : ℝ) ^ 2 / 4 at hb
  unfold invisibleEnergy visibleEnergy
  nlinarith

theorem area_deficit_split (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    areaDeficit K 1 = (Real.pi / 2) * (invisibleWeight K + visibleWeight K) := by
  have hneg : ∀ n : ℤ, frequencyWeight K (-n) = frequencyWeight K n := by
    intro n
    simp only [frequencyWeight, curvatureCoefficient_neg, Complex.norm_conj, Int.cast_neg, neg_sq]
  have heven : ∀ n : ℤ, frequencyWeight K (2 * n) = 0 := by
    intro n
    simp only [frequencyWeight, curvatureCoefficient, centered_curvature_even_int_zero K hw,
      norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div]
  have hsplit := IntegerResidues.sum_two_odd_classes (frequencyWeight_summable K hw) hneg heven
  have harea := (area_deficit_complex_hasSum K hw).tsum_eq
  change (∑' n : ℤ, frequencyWeight K n) = areaDeficit K 1 / Real.pi at harea
  rw [harea] at hsplit
  unfold invisibleWeight visibleWeight
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hp] at hsplit ⊢
  nlinarith

/-- Cauchy--Schwarz for convergent coefficient series, proved from the
nonnegative quadratic norm series. No summability of a formal product is
inferred without proof. -/
theorem series_inner_sq_le {ι : Type*} (a b : ι → ℂ)
    (ha : Summable (fun i => ‖a i‖ ^ 2)) (hb : Summable (fun i => ‖b i‖ ^ 2))
    (hc : Summable (fun i => inner ℝ (a i) (b i))) :
    (∑' i, inner ℝ (a i) (b i)) ^ 2 ≤ (∑' i, ‖a i‖ ^ 2) * ∑' i, ‖b i‖ ^ 2 := by
  classical
  let A := ∑' i, ‖a i‖ ^ 2
  let B := ∑' i, ‖b i‖ ^ 2
  let C := ∑' i, inner ℝ (a i) (b i)
  have hA : 0 ≤ A := tsum_nonneg fun _ => sq_nonneg _
  by_cases hA0 : A = 0
  · have haz : ∀ i, a i = 0 := by
      intro i
      have hle := Summable.sum_le_tsum ({i} : Finset ι)
        (fun j _ => sq_nonneg ‖a j‖) ha
      have hnorm : ‖a i‖ ^ 2 ≤ 0 := by
        simpa only [Finset.sum_singleton,
          show (∑' j, ‖a j‖ ^ 2) = 0 from hA0] using hle
      apply norm_eq_zero.mp
      nlinarith [norm_nonneg (a i)]
    simp only [haz, norm_zero, inner_zero_left, zero_pow (by decide : 2 ≠ 0), tsum_zero,
      zero_mul, le_refl]
  · have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    let t := -C / A
    have hs := ((ha.hasSum.mul_left (t ^ 2)).add (hc.hasSum.mul_left (2 * t))).add hb.hasSum
    have hn : HasSum (fun i => ‖t • a i + b i‖ ^ 2) (t ^ 2 * A + (2 * t) * C + B) := by
      convert hs using 1
      funext i
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_left]
      ring
    have hpos : 0 ≤ ∑' i, ‖t • a i + b i‖ ^ 2 :=
      tsum_nonneg (fun i => sq_nonneg ‖t • a i + b i‖)
    rw [hn.tsum_eq] at hpos
    have hid : (t ^ 2 * A + (2 * t) * C + B) * A = A * B - C ^ 2 := by
      dsimp [t]
      field_simp [hA0]
      <;> ring
    have hproduct := mul_nonneg hpos hAp.le
    rw [hid] at hproduct
    change C ^ 2 ≤ A * B
    linarith

theorem visibleWeight_nonneg (K : ConvexBody) : 0 ≤ visibleWeight K := by
  apply mul_nonneg (by norm_num)
  apply tsum_nonneg
  intro m
  have hm : (8 * m + 3 : ℤ) ≤ -5 ∨ 3 ≤ 8 * m + 3 := by omega
  have hd : 0 < ((8 * m + 3 : ℤ) : ℝ) ^ 2 - 1 := by
    rcases hm with hm | hm
    · have h : ((8 * m + 3 : ℤ) : ℝ) ≤ -5 := by exact_mod_cast hm
      nlinarith
    · have h : (3 : ℝ) ≤ ((8 * m + 3 : ℤ) : ℝ) := by exact_mod_cast hm
      nlinarith
  exact div_nonneg (sq_nonneg _) hd.le

theorem visibleWeight_sq_le (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    visibleWeight K ^ 2 ≤ VisibleSupport.supportEnergy K * visibleEnergy K := by
  have h := series_inner_sq_le
    (fun m : ℤ => supportCoefficient K (8 * m + 3))
    (fun m : ℤ => curvatureCoefficient K (8 * m + 3))
    (IntegerResidues.class_summable (support_sq_summable K hw) 3)
    (IntegerResidues.class_summable (curvature_sq_summable K hw) 3)
    (IntegerResidues.class_summable (cross_summable K hw) 3)
  have he : visibleWeight K = -4 *
      ∑' m : ℤ, inner ℝ (supportCoefficient K (8 * m + 3))
        (curvatureCoefficient K (8 * m + 3)) := by
    simp only [visibleWeight, frequencyWeight, curvatureCoefficient,
      complex_weight_identity K hw, tsum_neg, supportCoefficient]
    ring
  rw [he]
  simp only [VisibleSupport.supportEnergy, visibleEnergy, supportCoefficient,
    curvatureCoefficient] at h ⊢
  nlinarith

theorem visibleWeight_le (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    visibleWeight K ≤ (isoscelesAmplitude K / 2) *
      Real.sqrt ((2 - Real.sqrt 2) * (1 / 2 - invisibleEnergy K)) := by
  have hG := (isoscelesAmplitude_bounds K hw).1
  have hE := visibleEnergy_nonneg K
  have hrem : 0 ≤ (1 / 2 : ℝ) - invisibleEnergy K := by linarith [energy_split_le K hw]
  have hs : 0 ≤ 2 - Real.sqrt (2 : ℝ) := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2 : ℝ)]
  have hp := VisibleSupport.supportEnergy_le K hw
  have hP : 0 ≤ VisibleSupport.supportEnergy K :=
    mul_nonneg (by norm_num) (tsum_nonneg fun _ => sq_nonneg _)
  have hcap := mul_le_mul hp (show visibleEnergy K ≤ 1 / 2 - invisibleEnergy K by
    linarith [energy_split_le K hw]) hE (by positivity)
  have hsq := (visibleWeight_sq_le K hw).trans hcap
  have hroot := Real.sq_sqrt (mul_nonneg hs hrem)
  apply Analytic.le_of_sq_le_sq_right (by positivity)
  have he : ((isoscelesAmplitude K / 2) *
      Real.sqrt ((2 - Real.sqrt 2) * (1 / 2 - invisibleEnergy K))) ^ 2 =
      ((2 - Real.sqrt 2) / 4) * isoscelesAmplitude K ^ 2 * (1 / 2 - invisibleEnergy K) := by
    rw [mul_pow, hroot]
    ring
  rw [he]
  exact hsq

theorem seventhEnergy_eq (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    seventhEnergy K = coefficientEnergy (centeredCurvature K 1) 7 := by
  have h := complexCoefficient_nat_norm_sq
    (centeredCurvature_measurable K 1) (centeredCurvature_abs_le K hw) 7
  simp only [Nat.cast_ofNat] at h
  rw [seventhEnergy, curvatureCoefficient, h]
  unfold coefficientEnergy
  ring

/-- The complete invisible tail starts at absolute frequency fifteen.
The exceptional modes are exactly -7 and 9 in the class 8m+1. -/
theorem invisibleWeight_le (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    invisibleWeight K ≤ invisibleEnergy K / 224 + seventhEnergy K / 120 +
      9 * JointHarmonic.energyBound / 1120 := by
  let a : ℤ → ℝ := fun m => ‖curvatureCoefficient K (8 * m + 1)‖ ^ 2
  let a7 := ‖curvatureCoefficient K 7‖ ^ 2
  let a9 := ‖curvatureCoefficient K 9‖ ^ 2
  let c7 := ((1 / 48 : ℝ) - 1 / 224) * a7
  let c9 := ((1 / 80 : ℝ) - 1 / 224) * a9
  let upper : ℤ → ℝ := fun m => (1 / 224 : ℝ) * a m +
    (if m = -1 then c7 else 0) + (if m = 1 then c9 else 0)
  have ha := IntegerResidues.class_summable (curvature_sq_summable K hw) 1
  have hu : HasSum upper ((1 / 224 : ℝ) * (∑' m, a m) + c7 + c9) :=
    ((ha.hasSum.mul_left (1 / 224 : ℝ)).add (hasSum_ite_eq (-1 : ℤ) c7)).add
      (hasSum_ite_eq (1 : ℤ) c9)
  have hpoint : ∀ m : ℤ, frequencyWeight K (8 * m + 1) ≤ upper m := by
    intro m
    by_cases h0 : m = 0
    · subst m
      simp [frequencyWeight, upper, a, curvatureCoefficient, centered_curvature_first_zero K hw]
    · by_cases h7 : m = -1
      · subst m
        norm_num [frequencyWeight, upper, a, c7, a7, curvatureCoefficient_neg, Complex.norm_conj]
        <;> linarith
      · by_cases h9 : m = 1
        · subst m
          norm_num [frequencyWeight, upper, a, c9, a9]
          <;> linarith
        · have hm : 8 * m + 1 ≤ (-15 : ℤ) ∨ 17 ≤ 8 * m + 1 := by omega
          have hd : 224 ≤ ((8 * m + 1 : ℤ) : ℝ) ^ 2 - 1 := by
            rcases hm with hm | hm
            · have h : ((8 * m + 1 : ℤ) : ℝ) ≤ -15 := by exact_mod_cast hm
              nlinarith
            · have h : (17 : ℝ) ≤ ((8 * m + 1 : ℤ) : ℝ) := by exact_mod_cast hm
              nlinarith
          simp only [upper, h7, h9, if_false, add_zero]
          unfold frequencyWeight
          apply (div_le_iff₀ (by linarith [hd])).mpr
          have h := mul_nonneg (sq_nonneg ‖curvatureCoefficient K (8 * m + 1)‖)
            (show 0 ≤ ((8 * m + 1 : ℤ) : ℝ) ^ 2 - 1 - 224 by linarith)
          dsimp [a]
          nlinarith
  have hsum := Summable.tsum_le_tsum hpoint
    (IntegerResidues.class_summable (frequencyWeight_summable K hw) 1) hu.summable
  rw [hu.tsum_eq] at hsum
  have hj := JointHarmonicIntegration.actual_curvature_joint_seven_nine K hw
  simp only [curvatureComplexCoefficient_eq] at hj
  change 4 * a7 + 4 * a9 ≤ JointHarmonic.energyBound at hj
  unfold invisibleWeight invisibleEnergy seventhEnergy
  dsimp [c7, c9, a, a7, a9] at hsum hj ⊢
  nlinarith

/-- The exact all-mode area estimate before eliminating the projected energy. -/
theorem area_envelope_with_energy (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    areaDeficit K 1 ≤ Real.pi * invisibleEnergy K / 448 +
      Real.pi * seventhEnergy K / 240 + 9 * Real.pi * JointHarmonic.energyBound / 2240 +
      (Real.pi * isoscelesAmplitude K / 4) *
        Real.sqrt ((2 - Real.sqrt 2) * (1 / 2 - invisibleEnergy K)) := by
  rw [area_deficit_split K hw]
  have h := mul_le_mul_of_nonneg_left
    (add_le_add (invisibleWeight_le K hw) (visibleWeight_le K hw))
    (show 0 ≤ Real.pi / 2 by positivity)
  nlinarith

theorem sqrt_energy_tangent {E : ℝ} (hE : E ≤ invisibleCap) :
    Real.sqrt ((2 - Real.sqrt 2) * (1 / 2 - E)) ≤
      (Real.sqrt 2 - 1) / 2 + Real.sqrt 2 * (invisibleCap - E) := by
  have hs : 0 ≤ Real.sqrt (2 : ℝ) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 ≤ Real.sqrt (2 : ℝ) := by nlinarith
  have hsupper : Real.sqrt (2 : ℝ) ≤ 2 := by nlinarith
  have hD : 0 ≤ invisibleCap - E := sub_nonneg.mpr hE
  have hsminus : 0 ≤ Real.sqrt (2 : ℝ) - 1 := sub_nonneg.mpr hs1
  have hrem : 0 ≤ (1 / 2 : ℝ) - E := by dsimp [invisibleCap] at hE; nlinarith
  have hroot := Real.sq_sqrt (mul_nonneg (by linarith : 0 ≤ 2 - Real.sqrt 2) hrem)
  apply Analytic.le_of_sq_le_sq_right (by positivity)
  have he : ((Real.sqrt 2 - 1) / 2 + Real.sqrt 2 * (invisibleCap - E)) ^ 2 =
      (2 - Real.sqrt 2) * (1 / 2 - E) + 2 * (invisibleCap - E) ^ 2 := by
    have hs3 : Real.sqrt (2 : ℝ) ^ 3 = 2 * Real.sqrt 2 := by
      calc
        _ = Real.sqrt 2 * Real.sqrt 2 ^ 2 := by ring
        _ = _ := by rw [hs2, mul_comm]
    have hs4 : Real.sqrt (2 : ℝ) ^ 4 = 4 := by
      calc
        _ = (Real.sqrt 2 ^ 2) ^ 2 := by ring
        _ = _ := by rw [hs2]; norm_num
    unfold invisibleCap
    ring_nf
    simp only [hs2, hs3, hs4]
    ring
  rw [he, hroot]
  nlinarith [sq_nonneg (invisibleCap - E)]

/-- The manuscript's sharp spectral envelope, with actual body invariants
and no hypothesis representing an unproved spectral bound. -/
theorem area_envelope (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hG : isoscelesAmplitude K ≤ criticalAmplitude) :
    areaDeficit K 1 ≤ constantTerm + Real.pi * seventhEnergy K / 240 +
      amplitudeSlope * isoscelesAmplitude K := by
  have hE := invisibleEnergy_le K hw
  have hG0 := (isoscelesAmplitude_bounds K hw).1
  have hs : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hGscale : Real.sqrt 2 * isoscelesAmplitude K ≤ (1 / 112 : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hG hs.le
    have he : Real.sqrt 2 * criticalAmplitude = (1 / 112 : ℝ) := by
      unfold criticalAmplitude
      field_simp [ne_of_gt hs]
    exact h.trans_eq he
  have ht := mul_le_mul_of_nonneg_left (sqrt_energy_tangent hE)
    (show 0 ≤ Real.pi * isoscelesAmplitude K / 4 by positivity)
  have hnonneg := mul_nonneg
    (sub_nonneg.mpr hE) (sub_nonneg.mpr hGscale)
  have hnonneg' := mul_nonneg Real.pi_pos.le hnonneg
  have he := area_envelope_with_energy K hw
  unfold constantTerm amplitudeSlope
  nlinarith

end Linderholm.SpectralEnvelope
