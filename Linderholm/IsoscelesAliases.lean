/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.IsoscelesPreliminary
public import Linderholm.FiniteEnergyCutoff

/-!
# The actual curvature aliases through frequency 69

The two extra exceptional coefficients of |cos 7t| are integrated exactly.
Keeping the negative-real seventh coefficient until the final triangle
inequality yields the sharp corrections 5 epsilon and 7 epsilon at
frequencies 49 and 63. All other entries follow from the genuine positive
moment relation, repeatedly, and the visible coefficient bound.

-/

@[expose] public section
noncomputable section

open Set MeasureTheory AddCircle
open scoped ComplexConjugate BigOperators

namespace Linderholm.IsoscelesProximity

open NearMomentAliases PositiveMoments
open BlochGreen
open ResidualTrig (phase)

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem phase_at_forty_nine : phase (49 * heptagonL) = -Complex.I := by
  rw [show 49 * heptagonL = 21 * heptagonL + (1 : ℤ) * (2 * Real.pi) by
    unfold heptagonL; norm_num; ring, ResidualTrig.phase_add, phase_int_period,
    mul_one, phase_at_twenty_one]

theorem phase_at_sixty_three : phase (63 * heptagonL) = Complex.I := by
  rw [show 63 * heptagonL = 7 * heptagonL + (2 : ℤ) * (2 * Real.pi) by
    unfold heptagonL; norm_num; ring, ResidualTrig.phase_add, phase_int_period,
    mul_one, phase_at_seven]

theorem integral_phase_forty_nine :
    (∫ t in -heptagonL..heptagonL, phase (-49 * t)) = (-2 / 49 : ℂ) := by
  rw [integral_phase_cell 49 (by norm_num),
    show -49 * heptagonL = -(49 * heptagonL) by ring,
    phase_neg, phase_at_forty_nine]
  apply Complex.ext <;> norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im]

theorem integral_phase_sixty_three :
    (∫ t in -heptagonL..heptagonL, phase (-63 * t)) = (2 / 63 : ℂ) := by
  rw [integral_phase_cell 63 (by norm_num),
    show -63 * heptagonL = -(63 * heptagonL) by ring,
    phase_neg, phase_at_sixty_three]
  apply Complex.ext <;> norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im]

theorem abs_seventh_coefficient_forty_two :
    coefficient (fun x => |realCharacter 7 x|) 42 = (2 / (35 * Real.pi) : ℂ) := by
  rw [abs_seventh_coefficient_integral]
  have h := absWave_full_from_cell 3
  norm_num only [show (14 : ℤ) * 3 = 42 by norm_num] at h
  rw [h, absWave_cell_formula]
  norm_num only [Int.cast_ofNat, show (42 : ℝ) - 7 = 35 by norm_num,
    show (42 : ℝ) + 7 = 49 by norm_num]
  rw [integral_phase_thirty_five, integral_phase_forty_nine]
  simp only [Complex.real_smul]
  push_cast
  field_simp [Real.pi_ne_zero]
  <;> ring

theorem abs_seventh_coefficient_fifty_six :
    coefficient (fun x => |realCharacter 7 x|) 56 = (-2 / (63 * Real.pi) : ℂ) := by
  rw [abs_seventh_coefficient_integral]
  have h := absWave_full_from_cell 4
  norm_num only [show (14 : ℤ) * 4 = 56 by norm_num] at h
  rw [h, absWave_cell_formula]
  norm_num only [Int.cast_ofNat, show (56 : ℝ) - 7 = 49 by norm_num,
    show (56 : ℝ) + 7 = 63 by norm_num]
  rw [integral_phase_forty_nine, integral_phase_sixty_three]
  simp only [Complex.real_smul]
  push_cast
  field_simp [Real.pi_ne_zero]
  <;> ring

theorem exceptional_higher_aliases (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hphase : curvatureComplexCoefficient K 1 7 = -(‖curvatureComplexCoefficient K 1 7‖ : ℂ))
    (he : ActualRecovery.seventhDefect K ≤ 7 / 1000) :
    ‖curvatureHarmonic K 49‖ ≤ 2 / (7 * Real.pi) + 5 * ActualRecovery.seventhDefect K ∧
    ‖curvatureHarmonic K 63‖ ≤ 2 / (9 * Real.pi) + 7 * ActualRecovery.seventhDefect K := by
  let e := ActualRecovery.seventhDefect K
  let p := moment (curvatureWeight K) 14
  let q := moment (curvatureWeight K) 28
  let r := moment (curvatureWeight K) 42
  let s := moment (curvatureWeight K) 56
  have h14 := actual_moment_identity K hw 14
  have h28 := actual_moment_identity K hw 28
  have h42 := actual_moment_identity K hw 42
  have h56 := actual_moment_identity K hw 56
  norm_num only [show (14 - 7 : ℤ) = 7 by norm_num,
    show (14 + 7 : ℤ) = 21 by norm_num] at h14
  norm_num only [show (28 - 7 : ℤ) = 21 by norm_num,
    show (28 + 7 : ℤ) = 35 by norm_num] at h28
  norm_num only [show (42 - 7 : ℤ) = 35 by norm_num,
    show (42 + 7 : ℤ) = 49 by norm_num] at h42
  norm_num only [show (56 - 7 : ℤ) = 49 by norm_num,
    show (56 + 7 : ℤ) = 63 by norm_num] at h56
  rw [abs_seventh_coefficient_fourteen, aligned_seventh K hw hphase] at h14
  rw [abs_seventh_coefficient_twenty_eight] at h28
  rw [abs_seventh_coefficient_forty_two] at h42
  rw [abs_seventh_coefficient_fifty_six] at h56
  have h49 : curvatureHarmonic K 49 = ((2 / (7 * Real.pi) - e : ℝ) : ℂ) +
      2 * ((r - q) + p) := by
    have heq : curvatureHarmonic K 49 =
        2 * r - 2 * q + 2 * p - ((-(2 / Real.pi) + e : ℝ) : ℂ) -
        2 * (2 / (3 * Real.pi) : ℂ) + 2 * (-2 / (15 * Real.pi) : ℂ) -
        2 * (2 / (35 * Real.pi) : ℂ) := by
      dsimp [e, p, q, r]
      linear_combination -h42 + h28 - h14
    rw [heq]
    push_cast
    field_simp [Real.pi_ne_zero]
    <;> ring
  have h63 : curvatureHarmonic K 63 = ((-2 / (9 * Real.pi) + e : ℝ) : ℂ) +
      2 * ((s - r) + (q - p)) := by
    calc
      _ = 2 * s - curvatureHarmonic K 49 - 2 * (-2 / (63 * Real.pi) : ℂ) := by
        dsimp [s]
        linear_combination -h56
      _ = _ := by
        rw [h49]
        push_cast
        field_simp [Real.pi_ne_zero]
        <;> ring
  have hp := actual_moment_norm K hw 14
  have hq := actual_moment_norm K hw 28
  have hr := actual_moment_norm K hw 42
  have hs := actual_moment_norm K hw 56
  have he7 : e ≤ 2 / (7 * Real.pi) := by
    apply he.trans
    apply (le_div_iff₀ (by positivity : 0 < 7 * Real.pi)).mpr
    linarith [Real.pi_lt_four]
  have he9 : e ≤ 2 / (9 * Real.pi) := by
    apply he.trans
    apply (le_div_iff₀ (by positivity : 0 < 9 * Real.pi)).mpr
    linarith [Real.pi_lt_four]
  have hrqp : ‖(r - q) + p‖ ≤ 3 * e := by
    have h1 := norm_add_le (r - q) p
    have h2 := norm_sub_le r q
    dsimp [p, q, r, e] at *
    linarith
  have hsrqp : ‖(s - r) + (q - p)‖ ≤ 4 * e := by
    have h1 := norm_add_le (s - r) (q - p)
    have h2 := norm_sub_le s r
    have h3 := norm_sub_le q p
    dsimp [p, q, r, s, e] at *
    linarith
  constructor
  · rw [h49]
    have hn := norm_add_le (((2 / (7 * Real.pi) - e : ℝ) : ℂ)) (2 * ((r - q) + p))
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr he7), norm_mul] at hn
    norm_num only [Complex.norm_ofNat] at hn
    linarith only [hn, hrqp]
  · rw [h63]
    have hn := norm_add_le (((-2 / (9 * Real.pi) + e : ℝ) : ℂ)) (2 * ((s - r) + (q - p)))
    have hn₀ : -2 / (9 * Real.pi) + e ≤ 0 := by rw [neg_div]; linarith
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hn₀,
      norm_mul] at hn
    norm_num only [Complex.norm_ofNat, neg_div, neg_neg] at hn
    rw [neg_div]
    linarith only [hn, hsrqp]

def amplitudeBase : ℕ → ℚ
  | 7 => 1
  | 21 => 1 / 3
  | 35 => 1 / 5
  | 49 => 1 / 7
  | 63 => 1 / 9
  | _ => 0

def amplitudeSlope : ℕ → ℚ
  | 7 => -1
  | 21 => 1
  | 35 => 3
  | 49 => 5
  | 63 => 7
  | n => 2 * ((n + 7) / 14 : ℕ)

def amplitudeVisible (n : ℕ) : ℚ :=
  if n % 14 = 3 ∨ n % 14 = 11 then 8
  else if n % 14 = 5 ∨ n % 14 = 9 then 24 else 0

def amplitude69 (n : ℕ) (e G : ℝ) : ℝ :=
  (amplitudeBase n : ℝ) * mHi + (amplitudeSlope n : ℝ) * e +
    (amplitudeVisible n : ℝ) * kHi * G

theorem actual_amplitudes69 (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hphase : curvatureComplexCoefficient K 1 7 = -(‖curvatureComplexCoefficient K 1 7‖ : ℂ))
    (he : ActualRecovery.seventhDefect K ≤ 7 / 1000)
    (j : ℕ) (hj : j < 34) :
    ‖curvatureHarmonic K (2 * j + 3)‖ ≤
      amplitude69 (2 * j + 3) (ActualRecovery.seventhDefect K) (isoscelesAmplitude K) := by
  let e := ActualRecovery.seventhDefect K
  let G := isoscelesAmplitude K
  have hG := (isoscelesAmplitude_bounds K hw).1
  have hk := mul_le_mul_of_nonneg_right visible_constant_upper hG
  obtain ⟨h3, h5, _⟩ := VisibleCoefficients.actual_visible_three_five_eleven K hw
  have hthree : ‖curvatureHarmonic K 3‖ ≤ 8 * kHi * G := by
    norm_num [curvatureHarmonic, norm_mul]
    dsimp [G]
    linarith
  have hfive : ‖curvatureHarmonic K 5‖ ≤ 24 * kHi * G := by
    norm_num [curvatureHarmonic, norm_mul]
    dsimp [G]
    linarith
  have hfirst : ‖curvatureHarmonic K 1‖ = 0 := by rw [curvatureHarmonic_one K hw, norm_zero]
  have hneg (n : ℤ) : ‖curvatureHarmonic K (-n)‖ = ‖curvatureHarmonic K n‖ := by
    rw [curvatureHarmonic_neg, Complex.norm_conj]
  have hseven : ‖curvatureHarmonic K 7‖ ≤ mHi - e := by
    have heq := ActualRecovery.seventhDefect_eq K hw
    rw [hphase] at heq
    simp only [Complex.neg_re, Complex.ofReal_re] at heq
    norm_num [curvatureHarmonic, norm_mul]
    dsimp [e]
    linarith [seventh_upper]
  obtain ⟨h21, h35⟩ := actual_special_aliases K hw hphase (by linarith : e ≤ 3 / 40)
  obtain ⟨h49, h63⟩ := exceptional_higher_aliases K hw hphase he
  have h21' : ‖curvatureHarmonic K 21‖ ≤ mHi / 3 + e := by
    have hid : 2 / (3 * Real.pi) = (2 / Real.pi) / 3 := by ring
    rw [hid] at h21
    dsimp [e]
    linarith [seventh_upper]
  have h35' : ‖curvatureHarmonic K 35‖ ≤ mHi / 5 + 3 * e := by
    have hid : 2 / (5 * Real.pi) = (2 / Real.pi) / 5 := by ring
    rw [hid] at h35
    dsimp [e]
    linarith [seventh_upper]
  have h49' : ‖curvatureHarmonic K 49‖ ≤ mHi / 7 + 5 * e := by
    have hid : 2 / (7 * Real.pi) = (2 / Real.pi) / 7 := by ring
    rw [hid] at h49
    dsimp [e]
    linarith [seventh_upper]
  have h63' : ‖curvatureHarmonic K 63‖ ≤ mHi / 9 + 7 * e := by
    have hid : 2 / (9 * Real.pi) = (2 / Real.pi) / 9 := by ring
    rw [hid] at h63
    dsimp [e]
    linarith [seventh_upper]
  have a2 := actual_alias K hw 2 (by norm_num)
  have a4 := actual_alias K hw 4 (by norm_num)
  have a6 := actual_alias K hw 6 (by norm_num)
  have a8 := actual_alias K hw 8 (by norm_num)
  have a10 := actual_alias K hw 10 (by norm_num)
  have a12 := actual_alias K hw 12 (by norm_num)
  have a16 := actual_alias K hw 16 (by norm_num)
  have a18 := actual_alias K hw 18 (by norm_num)
  have a20 := actual_alias K hw 20 (by norm_num)
  have a22 := actual_alias K hw 22 (by norm_num)
  have a24 := actual_alias K hw 24 (by norm_num)
  have a26 := actual_alias K hw 26 (by norm_num)
  have a30 := actual_alias K hw 30 (by norm_num)
  have a32 := actual_alias K hw 32 (by norm_num)
  have a34 := actual_alias K hw 34 (by norm_num)
  have a36 := actual_alias K hw 36 (by norm_num)
  have a38 := actual_alias K hw 38 (by norm_num)
  have a40 := actual_alias K hw 40 (by norm_num)
  have a44 := actual_alias K hw 44 (by norm_num)
  have a46 := actual_alias K hw 46 (by norm_num)
  have a48 := actual_alias K hw 48 (by norm_num)
  have a50 := actual_alias K hw 50 (by norm_num)
  have a52 := actual_alias K hw 52 (by norm_num)
  have a54 := actual_alias K hw 54 (by norm_num)
  have a58 := actual_alias K hw 58 (by norm_num)
  have a60 := actual_alias K hw 60 (by norm_num)
  have a62 := actual_alias K hw 62 (by norm_num)
  norm_num at a2 a4 a6 a8 a10 a12 a16 a18 a20 a22 a24 a26 a30 a32 a34
  norm_num at a36 a38 a40 a44 a46 a48 a50 a52 a54 a58 a60 a62
  rw [hneg 5] at a2
  rw [hneg 3] at a4
  rw [hneg 1, hfirst, zero_add] at a6
  rw [hfirst, zero_add] at a8
  change ‖curvatureHarmonic K (2 * j + 3)‖ ≤ amplitude69 (2 * j + 3) e G
  interval_cases j <;>
    norm_num [amplitude69, amplitudeBase, amplitudeSlope, amplitudeVisible] <;>
    dsimp [e, G] at * <;> linarith

end Linderholm.IsoscelesProximity
