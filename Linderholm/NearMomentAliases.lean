module

public import Linderholm.RotationNormalization
public import Linderholm.NearCertificates

@[expose] public section

/-!
# Actual positive-moment aliases through harmonic 35

Positivity bounds every normalized moment by the actual seventh defect.
The short period eliminates all nonmultiples of 14, and direct integrations
on one positive cosine cell give the exact exceptional coefficients at 14
and 28.  These identities produce the full amplitude table used by the
near-range spectral cutoff, including the sharper modes 21 and 35.

-/

noncomputable section

namespace Linderholm.NearMomentAliases

open Set MeasureTheory AddCircle
open scoped ComplexConjugate BigOperators
open PositiveMoments
open ResidualTrig (phase)
open BlochGreen

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem coefficient_norm_le_mass {a : OctagonalFourier.Circle → ℝ} (ha : ∀ x, 0 ≤ a x) (n : ℤ) :
    ‖coefficient a n‖ ≤ mass a := by
  change ‖∫ x : OctagonalFourier.Circle, fourier (-n) x * (a x : ℂ) ∂haarAddCircle‖ ≤ _
  calc
    _ ≤ ∫ x : OctagonalFourier.Circle, ‖fourier (-n) x * (a x : ℂ)‖ ∂haarAddCircle :=
      norm_integral_le_integral_norm _
    _ = mass a := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        simp only [norm_mul, JointHarmonicIntegration.character_norm, one_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha x)]

theorem moment_norm_le_epsilon {a : OctagonalFourier.Circle → ℝ} (ha : ∀ x, 0 ≤ a x) (n : ℤ) :
    ‖moment a n‖ ≤ epsilon a := by
  have h := coefficient_norm_le_mass ha n
  simp only [moment, epsilon, norm_mul]
  norm_num
  linarith

theorem actual_epsilon (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    epsilon (curvatureWeight K) = ActualRecovery.seventhDefect K := by
  rw [curvatureWeight_epsilon K hw, ActualRecovery.seventhDefect_eq K hw]
  simp [curvatureHarmonic, Complex.mul_re]

theorem actual_moment_norm (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (n : ℤ) :
    ‖moment (curvatureWeight K) n‖ ≤ ActualRecovery.seventhDefect K := by
  rw [← actual_epsilon K hw]
  exact moment_norm_le_epsilon (fun x => (curvatureWeight_bounds K hw x).1) n

theorem character_step_ne_one_of_not_dvd (n : ℤ) (hn : ¬14 ∣ n) :
    fourier n heptagonStep ≠ 1 := by
  intro he
  have hr := congrArg Complex.re he
  rw [heptagonStep, fourier_real] at hr
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.one_re] at hr
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp hr
  have hnr : (n : ℝ) = 14 * (k : ℝ) := by
    apply mul_right_cancel₀ Real.pi_ne_zero
    nlinarith [hk]
  have hni : n = 14 * k := by exact_mod_cast hnr
  exact hn ⟨k, hni⟩

/-- The absolute seventh character has Fourier coefficients only at multiples of fourteen. -/
theorem abs_seventh_coefficient_zero (n : ℤ) (hn : ¬14 ∣ n) :
    coefficient (fun x => |realCharacter 7 x|) n = 0 := by
  have hshift : (fun x : OctagonalFourier.Circle => ((|realCharacter 7 (x + heptagonStep)| : ℝ) : ℂ)) =
      fun x : OctagonalFourier.Circle => ((|realCharacter 7 x| : ℝ) : ℂ) := by
    funext x
    rw [abs_seventh_period]
  have h := OctagonalFourier.coefficient_shift
    (fun x => ((|realCharacter 7 x| : ℝ) : ℂ)) n heptagonStep
  rw [hshift] at h
  change coefficient (fun x => |realCharacter 7 x|) n =
    fourier n heptagonStep * coefficient (fun x => |realCharacter 7 x|) n at h
  have he : (fourier n heptagonStep - 1) *
      coefficient (fun x => |realCharacter 7 x|) n = 0 := by
    rw [sub_mul, one_mul, ← h, sub_self]
  exact (mul_eq_zero.mp he).resolve_left
    (sub_ne_zero.mpr (character_step_ne_one_of_not_dvd n hn))

def absWave (n : ℤ) (t : ℝ) : ℂ := phase (-(n : ℝ) * t) * ((|Real.cos (7 * t)| : ℝ) : ℂ)

theorem absWave_continuous (n : ℤ) : Continuous (absWave n) := by
  unfold absWave
  exact (phase_continuous.comp (by fun_prop)).mul (by fun_prop)

theorem absWave_short_period (k : ℤ) :
    Function.Periodic (absWave (14 * k)) heptagonP := by
  intro t
  have hc : 7 * (t + heptagonP) = 7 * t + Real.pi := by unfold heptagonP; ring
  have he : -((14 * k : ℤ) : ℝ) * (t + heptagonP) =
      -((14 * k : ℤ) : ℝ) * t + (-k : ℤ) * (2 * Real.pi) := by
    push_cast
    unfold heptagonP
    ring
  simp only [absWave, he, ResidualTrig.phase_add, phase_int_period, mul_one,
    hc, Real.cos_add_pi, abs_neg]

theorem absWave_full_from_cell (k : ℤ) :
    (∫ t in (0 : ℝ)..2 * Real.pi, absWave (14 * k) t) =
      14 * ∫ t in -heptagonL..heptagonL, absWave (14 * k) t := by
  have hp := absWave_short_period k
  have hi : ∀ a b : ℝ, IntervalIntegrable (absWave (14 * k)) volume a b :=
    fun a b => (absWave_continuous _).intervalIntegrable a b
  have hmul := hp.intervalIntegral_add_zsmul_eq (14 : ℤ) 0 hi
  have hshift := hp.intervalIntegral_add_eq (-heptagonL) 0
  have hperiod : (14 : ℝ) * heptagonP = 2 * Real.pi := by unfold heptagonP; ring
  have hcell : -heptagonL + heptagonP = heptagonL := by
    unfold heptagonL heptagonP
    ring
  simp only [zero_add, zsmul_eq_mul, Int.cast_ofNat, hperiod] at hmul
  simp only [zero_add, hcell] at hshift
  rw [hmul, ← hshift]

theorem abs_seventh_coefficient_integral (n : ℤ) :
    coefficient (fun x => |realCharacter 7 x|) n =
      (1 / (2 * Real.pi : ℝ) : ℝ) • ∫ t in (0 : ℝ)..2 * Real.pi, absWave n t := by
  have h := fourierCoeff_eq_intervalIntegral
    (fun x : OctagonalFourier.Circle => ((|realCharacter 7 x| : ℝ) : ℂ)) n 0
  change coefficient (fun x => |realCharacter 7 x|) n = _ at h
  rw [h]
  simp only [zero_add, one_div, smul_eq_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  change fourier (-n) (t : OctagonalFourier.Circle) *
    ((|realCharacter 7 (t : OctagonalFourier.Circle)| : ℝ) : ℂ) = absWave n t
  rw [realCharacter_coe, SupportFourier.character_eq_phase]
  simp [absWave]

theorem integral_phase_cell (m : ℝ) (hm : m ≠ 0) :
    (∫ t in -heptagonL..heptagonL, phase (-m * t)) =
      (phase (-m * heptagonL) - phase (m * heptagonL)) /
        (-Complex.I * (m : ℂ)) := by
  have hd (x : ℝ) : HasDerivAt
      (fun x : ℝ => phase (-m * x) / (-Complex.I * (m : ℂ))) (phase (-m * x)) x := by
    convert (phase_scaled_hasDerivAt m x).div_const (-Complex.I * (m : ℂ)) using 1
    field_simp [hm]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((phase_continuous.comp (by fun_prop)).intervalIntegrable _ _)]
  rw [show -m * -heptagonL = m * heptagonL by ring]
  ring

theorem phase_at_seven : phase (7 * heptagonL) = Complex.I := by
  rw [show 7 * heptagonL = Real.pi / 2 by unfold heptagonL; ring]
  apply Complex.ext <;> simp [phase]

theorem phase_at_twenty_one : phase (21 * heptagonL) = -Complex.I := by
  rw [show 21 * heptagonL = Real.pi / 2 + Real.pi by unfold heptagonL; ring,
    ResidualTrig.phase_add]
  have hhalf : phase (Real.pi / 2) = Complex.I := by apply Complex.ext <;> simp [phase]
  have hpi : phase Real.pi = -1 := by apply Complex.ext <;> simp [phase]
  rw [hhalf, hpi]
  ring

theorem phase_at_thirty_five : phase (35 * heptagonL) = Complex.I := by
  rw [show 35 * heptagonL = Real.pi / 2 + (1 : ℤ) * (2 * Real.pi) by
    unfold heptagonL; norm_num; ring, ResidualTrig.phase_add, phase_int_period, mul_one]
  apply Complex.ext <;> simp [phase]

theorem integral_phase_seven :
    (∫ t in -heptagonL..heptagonL, phase (-7 * t)) = (2 / 7 : ℂ) := by
  rw [integral_phase_cell 7 (by norm_num), show -7 * heptagonL = -(7 * heptagonL) by ring,
    phase_neg, phase_at_seven]
  apply Complex.ext <;> norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im]

theorem integral_phase_twenty_one :
    (∫ t in -heptagonL..heptagonL, phase (-21 * t)) = (-2 / 21 : ℂ) := by
  rw [integral_phase_cell 21 (by norm_num),
    show -21 * heptagonL = -(21 * heptagonL) by ring, phase_neg, phase_at_twenty_one]
  apply Complex.ext <;> norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im]

theorem integral_phase_thirty_five :
    (∫ t in -heptagonL..heptagonL, phase (-35 * t)) = (2 / 35 : ℂ) := by
  rw [integral_phase_cell 35 (by norm_num),
    show -35 * heptagonL = -(35 * heptagonL) by ring, phase_neg, phase_at_thirty_five]
  apply Complex.ext <;> norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im]

theorem phase_cos_product (n t : ℝ) :
    phase (-n * t) * (Real.cos (7 * t) : ℂ) =
      (phase (-(n - 7) * t) + phase (-(n + 7) * t)) / 2 := by
  have he : (Real.cos (7 * t) : ℂ) = (phase (7 * t) + phase (-(7 * t))) / 2 := by
    apply Complex.ext <;> norm_num only [phase, Complex.ofReal_re, Complex.ofReal_im,
      Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im, Complex.normSq_apply,
      Complex.re_ofNat, Complex.im_ofNat, Real.cos_neg, Real.sin_neg] <;> ring
  rw [he]
  have hp := ResidualTrig.phase_add (-n * t) (7 * t)
  have hm := ResidualTrig.phase_add (-n * t) (-(7 * t))
  rw [show -n * t + 7 * t = -(n - 7) * t by ring] at hp
  rw [show -n * t + -(7 * t) = -(n + 7) * t by ring] at hm
  rw [hp, hm]
  ring

theorem absWave_cell_formula (n : ℤ) :
    (∫ t in -heptagonL..heptagonL, absWave n t) =
      ((∫ t in -heptagonL..heptagonL, phase (-((n : ℝ) - 7) * t)) +
        ∫ t in -heptagonL..heptagonL, phase (-((n : ℝ) + 7) * t)) / 2 := by
  have he : (∫ t in -heptagonL..heptagonL, absWave n t) =
      ∫ t in -heptagonL..heptagonL,
        (phase (-((n : ℝ) - 7) * t) + phase (-((n : ℝ) + 7) * t)) / 2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    have hL : 0 < heptagonL := by unfold heptagonL; positivity
    rw [uIcc_of_le (by linarith)] at ht
    have hcos : 0 ≤ Real.cos (7 * t) := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [ht.1, show heptagonL = Real.pi / 14 by rfl],
       by linarith [ht.2, show heptagonL = Real.pi / 14 by rfl]⟩
    rw [absWave, abs_of_nonneg hcos, phase_cos_product]
  have hm : Continuous (fun t : ℝ => phase (-((n : ℝ) - 7) * t)) :=
    phase_continuous.comp (by fun_prop)
  have hp : Continuous (fun t : ℝ => phase (-((n : ℝ) + 7) * t)) :=
    phase_continuous.comp (by fun_prop)
  rw [he, intervalIntegral.integral_div,
    intervalIntegral.integral_add (hm.intervalIntegrable _ _) (hp.intervalIntegrable _ _)]

theorem abs_seventh_coefficient_fourteen :
    coefficient (fun x => |realCharacter 7 x|) 14 = (2 / (3 * Real.pi) : ℂ) := by
  rw [abs_seventh_coefficient_integral]
  have h := absWave_full_from_cell 1
  norm_num only [mul_one] at h
  rw [h, absWave_cell_formula]
  norm_num only [Int.cast_ofNat, show (14 : ℝ) - 7 = 7 by norm_num,
    show (14 : ℝ) + 7 = 21 by norm_num]
  rw [integral_phase_seven, integral_phase_twenty_one]
  simp only [Complex.real_smul]
  push_cast
  field_simp [Real.pi_ne_zero]
  <;> ring

theorem abs_seventh_coefficient_twenty_eight :
    coefficient (fun x => |realCharacter 7 x|) 28 = (-2 / (15 * Real.pi) : ℂ) := by
  rw [abs_seventh_coefficient_integral]
  have h := absWave_full_from_cell 2
  norm_num only [show (14 : ℤ) * 2 = 28 by norm_num] at h
  rw [h, absWave_cell_formula]
  norm_num only [Int.cast_ofNat, show (28 : ℝ) - 7 = 21 by norm_num,
    show (28 : ℝ) + 7 = 35 by norm_num]
  rw [integral_phase_twenty_one, integral_phase_thirty_five]
  simp only [Complex.real_smul]
  push_cast
  field_simp [Real.pi_ne_zero]
  <;> ring

theorem actual_moment_identity (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (n : ℤ) :
    2 * moment (curvatureWeight K) n =
      curvatureHarmonic K (n - 7) + curvatureHarmonic K (n + 7) +
        2 * coefficient (fun x => |realCharacter 7 x|) n := by
  rw [moment, curvatureWeight_coefficient K hw]
  unfold curvatureHarmonic
  ring

theorem actual_alias (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (n : ℤ) (hn : ¬14 ∣ n) :
    ‖curvatureHarmonic K (n + 7)‖ ≤ ‖curvatureHarmonic K (n - 7)‖ +
      2 * ActualRecovery.seventhDefect K := by
  have he := actual_moment_identity K hw n
  rw [abs_seventh_coefficient_zero n hn, mul_zero, add_zero] at he
  have hnorm : ‖curvatureHarmonic K (n + 7)‖ ≤
      ‖2 * moment (curvatureWeight K) n‖ + ‖curvatureHarmonic K (n - 7)‖ := by
    calc
      _ = ‖2 * moment (curvatureWeight K) n - curvatureHarmonic K (n - 7)‖ := by
        congr 1
        linear_combination -he
      _ ≤ _ := norm_sub_le _ _
  have hm := actual_moment_norm K hw n
  norm_num [norm_mul] at hnorm
  linarith

theorem curvatureHarmonic_one (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    curvatureHarmonic K 1 = 0 := by
  rw [curvatureHarmonic, RealFourier.curvatureComplexCoefficient_eq,
    RealFourier.centered_curvature_first_zero K hw, mul_zero]

/-- The fifteenth-mode alias needed by the full middle spectral envelope. -/
theorem actual_fifteenth_alias (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    2 * ‖curvatureComplexCoefficient K 1 15‖ ≤ 2 * ActualRecovery.seventhDefect K := by
  have h := actual_alias K hw 8 (by norm_num)
  norm_num only [show (8 + 7 : ℤ) = 15 by norm_num,
    show (8 - 7 : ℤ) = 1 by norm_num] at h
  rw [curvatureHarmonic_one K hw, norm_zero, zero_add] at h
  simpa [curvatureHarmonic, norm_mul] using h

theorem aligned_seventh (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hphase : curvatureComplexCoefficient K 1 7 =
      -(‖curvatureComplexCoefficient K 1 7‖ : ℂ)) :
    curvatureHarmonic K 7 = (-(2 / Real.pi) + ActualRecovery.seventhDefect K : ℝ) := by
  have he := ActualRecovery.seventhDefect_eq K hw
  rw [hphase] at he
  simp only [Complex.neg_re, Complex.ofReal_re] at he
  rw [curvatureHarmonic, hphase]
  apply Complex.ext
  · norm_num [Complex.mul_re]
    linarith
  · simp

theorem near_small_defect_constants {e : ℝ} (he : e ≤ 3 / 40) :
    e ≤ 2 / (3 * Real.pi) ∧ e ≤ 2 / (5 * Real.pi) := by
  have hp : 0 < Real.pi := Real.pi_pos
  constructor
  · apply he.trans
    apply (le_div_iff₀ (by positivity : 0 < 3 * Real.pi)).2
    linarith [Real.pi_lt_four]
  · apply he.trans
    apply (le_div_iff₀ (by positivity : 0 < 5 * Real.pi)).2
    linarith [Real.pi_lt_four]

/-- The exceptional aliases exploit the actual negative-real phase of the
seventh coefficient; taking a triangle inequality too early loses a factor. -/
theorem actual_special_aliases (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hphase : curvatureComplexCoefficient K 1 7 =
      -(‖curvatureComplexCoefficient K 1 7‖ : ℂ))
    (he : ActualRecovery.seventhDefect K ≤ 3 / 40) :
    ‖curvatureHarmonic K 21‖ ≤ 2 / (3 * Real.pi) + ActualRecovery.seventhDefect K ∧
    ‖curvatureHarmonic K 35‖ ≤ 2 / (5 * Real.pi) + 3 * ActualRecovery.seventhDefect K := by
  let e := ActualRecovery.seventhDefect K
  let p := moment (curvatureWeight K) 14
  let q := moment (curvatureWeight K) 28
  have h14 := actual_moment_identity K hw 14
  have h28 := actual_moment_identity K hw 28
  norm_num only [show (14 - 7 : ℤ) = 7 by norm_num,
    show (14 + 7 : ℤ) = 21 by norm_num] at h14
  norm_num only [show (28 - 7 : ℤ) = 21 by norm_num,
    show (28 + 7 : ℤ) = 35 by norm_num] at h28
  rw [abs_seventh_coefficient_fourteen, aligned_seventh K hw hphase] at h14
  rw [abs_seventh_coefficient_twenty_eight] at h28
  have hp := actual_moment_norm K hw 14
  have hq := actual_moment_norm K hw 28
  obtain ⟨h21, h35⟩ := near_small_defect_constants he
  have he21 : curvatureHarmonic K 21 = ((2 / (3 * Real.pi) - e : ℝ) : ℂ) + 2 * p := by
    calc
      _ = 2 * p - ((-(2 / Real.pi) + e : ℝ) : ℂ) -
          2 * (2 / (3 * Real.pi) : ℂ) := by
        dsimp [p, e]
        linear_combination -h14
      _ = _ := by
        push_cast
        field_simp [Real.pi_ne_zero]
        <;> ring
  have he35 : curvatureHarmonic K 35 = ((-2 / (5 * Real.pi) + e : ℝ) : ℂ) +
      2 * (q - p) := by
    calc
      _ = 2 * q - curvatureHarmonic K 21 - 2 * (-2 / (15 * Real.pi) : ℂ) := by
        dsimp [q]
        linear_combination -h28
      _ = _ := by
        rw [he21]
        push_cast
        field_simp [Real.pi_ne_zero]
        <;> ring
  constructor
  · have hnorm := norm_add_le (((2 / (3 * Real.pi) - e : ℝ) : ℂ)) (2 * p)
    rw [← he21, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr h21)] at hnorm
    norm_num at hnorm
    dsimp [p, e] at hnorm
    linarith
  · have hnorm := norm_add_le (((-2 / (5 * Real.pi) + e : ℝ) : ℂ)) (2 * (q - p))
    rw [← he35, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by dsimp [e]; rw [neg_div]; linarith)] at hnorm
    have hsub := norm_sub_le q p
    norm_num at hnorm
    dsimp [p, q, e] at hnorm hsub
    linarith [show (-2 : ℝ) / (5 * Real.pi) = -(2 / (5 * Real.pi)) by rw [neg_div]]

theorem seventh_upper_constant : 2 / Real.pi ≤ Near.amplitudeUpper := by
  apply (div_le_iff₀ Real.pi_pos).2
  have hp := HeptagonEnclosures.pi_contains.1
  norm_num [HeptagonEnclosures.pi20Box, IntervalCertificate.Interval.Contains] at hp
  norm_num [Near.amplitudeUpper, Certificate.nearMUpper]
  nlinarith

/-- Every entry in the actual near spectral table. The spread upper bound
is the sole interface to the separate active-average calibration theorem. -/
theorem actual_near_amplitudes (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {z : ℝ} (hz : RootSpecification z)
    (hphase : curvatureComplexCoefficient K 1 7 =
      -(‖curvatureComplexCoefficient K 1 7‖ : ℂ))
    (he : ActualRecovery.seventhDefect K ≤ 3 / 40) {t : ℝ}
    (hspread : ActualRecovery.spread K z ≤ ActualRecovery.seventhDefect K * t)
    (j : ℕ) (hj : j < 17) :
    ‖curvatureHarmonic K (2 * j + 3)‖ ≤
      Near.realAmplitude (2 * j + 3) (ActualRecovery.seventhDefect K) t := by
  let e := ActualRecovery.seventhDefect K
  have h0 := ActualRecovery.seventhDefect_nonneg K hw
  obtain ⟨h3, h5, h9, h11⟩ := ActualRecovery.actual_four_recovery_bounds K hw hz
  have hthree : ‖curvatureHarmonic K 3‖ ≤ e / 20 + 13 * e * t := by
    norm_num [curvatureHarmonic, norm_mul] at *
    dsimp [e]
    linarith
  have hfive : ‖curvatureHarmonic K 5‖ ≤ 3 * e / 25 + 31 * e * t := by
    norm_num [curvatureHarmonic, norm_mul] at *
    dsimp [e]
    linarith
  have hnine : ‖curvatureHarmonic K 9‖ ≤ 6 * e / 5 + 300 * e * t := by
    norm_num [curvatureHarmonic, norm_mul] at *
    dsimp [e]
    linarith
  have heleven : ‖curvatureHarmonic K 11‖ ≤ 11 * e / 10 + 230 * e * t := by
    norm_num [curvatureHarmonic, norm_mul] at *
    dsimp [e]
    linarith
  have hfirst : ‖curvatureHarmonic K 1‖ = 0 := by rw [curvatureHarmonic_one K hw, norm_zero]
  have hneg (n : ℤ) : ‖curvatureHarmonic K (-n)‖ = ‖curvatureHarmonic K n‖ := by
    rw [curvatureHarmonic_neg, Complex.norm_conj]
  have hseven : ‖curvatureHarmonic K 7‖ ≤ Near.amplitudeUpper - e := by
    have hx := ActualRecovery.seventhDefect_eq K hw
    rw [hphase] at hx
    simp only [Complex.neg_re, Complex.ofReal_re] at hx
    norm_num [curvatureHarmonic, norm_mul]
    dsimp [e]
    linarith [seventh_upper_constant]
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
  norm_num at a2 a4 a6 a8 a10 a12 a16 a18 a20 a22 a24 a26
  rw [hneg 5] at a2
  rw [hneg 3] at a4
  rw [hneg 1, hfirst, zero_add] at a6
  rw [hfirst, zero_add] at a8
  obtain ⟨h21, h35⟩ := actual_special_aliases K hw hphase he
  have h21' : ‖curvatureHarmonic K 21‖ ≤ Near.amplitudeUpper / 3 + e := by
    have hm := seventh_upper_constant
    have hid : 2 / (3 * Real.pi) = (2 / Real.pi) / 3 := by ring
    rw [hid] at h21
    dsimp [e]
    linarith
  have h35' : ‖curvatureHarmonic K 35‖ ≤ Near.amplitudeUpper / 5 + 3 * e := by
    have hm := seventh_upper_constant
    have hid : 2 / (5 * Real.pi) = (2 / Real.pi) / 5 := by ring
    rw [hid] at h35
    dsimp [e]
    linarith
  change ‖curvatureHarmonic K (2 * j + 3)‖ ≤ Near.realAmplitude (2 * j + 3) e t
  interval_cases j <;> norm_num only [Near.realAmplitude] <;>
    first
    | exact hthree
    | exact hfive
    | exact hseven
    | exact h21'
    | exact h35'
    | apply le_min <;> dsimp [e] at * <;> linarith
    | dsimp [e] at *; linarith

end Linderholm.NearMomentAliases
