/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.AnalyticBounds
public import Linderholm.AspectComparison

/-!
# Exact descent in the acute angle

The unit disk centered at the opposite contact point gives an exact bound
for changing the acute angle. The comparison uses the continuous derivative
of the support function of a width-one body.
-/

@[expose] public section
noncomputable section

open Set

namespace Linderholm.AspectDescent

open SupportTriangles

def mean : ℝ := (1 + Real.sqrt 2) / 2
def length : ℝ := mean + 1

def numeratorDerivative (K : ConvexBody) (t α : ℝ) : ℝ :=
  deriv (angularSupport K) (t + α) -
    Real.sin α * angularSupport K (t + Real.pi) +
    Real.cos α * angularSupport K (t + 3 * Real.pi / 2)

def J (K : ConvexBody) (t : ℝ) : ℝ := numeratorDerivative K t (Real.pi / 4)

def derivativeAmplitude (K : ConvexBody) : ℝ := sSup (range (fun t : ℝ => |J K t|))

theorem mean_eq : SupportModel.numeratorMean (Real.pi / 4) = mean := by
  simp only [SupportModel.numeratorMean, Real.cos_pi_div_four, Real.sin_pi_div_four, mean]
  ring

theorem mean_gt_one : 1 < mean := by
  have hs : 1 < Real.sqrt (2 : ℝ) := by
    nlinarith [Real.sqrt_nonneg (2 : ℝ), Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  unfold mean
  linarith

theorem length_pos : 0 < length := by unfold length; linarith [mean_gt_one]

theorem angularSupport_deriv_antipodal (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (t : ℝ) : deriv (angularSupport K) (t + Real.pi) = -deriv (angularSupport K) t := by
  rw [angularSupport_deriv K hw, angularSupportPoint_antipodal K hw, tangent_add_pi,
    angularSupport_deriv K hw]
  simp only [one_smul, inner_sub_left, inner_neg_right, normal_inner_tangent]
  ring

/-- The geometric containing disk supplies an exact global support bound. -/
theorem support_disk_upper (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (s v : ℝ) :
    angularSupport K (s + v) ≤ 1 + (angularSupport K s - 1) * Real.cos v +
      deriv (angularSupport K) s * Real.sin v := by
  have hnorm := diameter_le_width K hw
    (K.supportPoint_mem (normal (s + v))) (K.supportPoint_mem (normal (s + Real.pi)))
  change ‖angularSupportPoint K (s + v) - angularSupportPoint K (s + Real.pi)‖ ≤ 1 at hnorm
  have hinner := real_inner_le_norm
    (angularSupportPoint K (s + v) - angularSupportPoint K (s + Real.pi)) (normal (s + v))
  rw [normal_norm, mul_one] at hinner
  have h := hinner.trans hnorm
  rw [inner_sub_left, angularSupportPoint_inner, angularSupportPoint_antipodal K hw,
    one_smul, inner_sub_left, inner_normal_add, inner_normal_add,
    angularSupportPoint_inner, ← angularSupport_deriv K hw,
    normal_inner_self, normal_inner_tangent] at h
  nlinarith

theorem numerator_hasDerivAt (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (t α : ℝ) : HasDerivAt (numerator K t) (numeratorDerivative K t α) α := by
  have hh := (angularSupport_hasDerivAt K hw (t + α)).comp α
    ((hasDerivAt_id α).const_add t)
  have hc := (Real.hasDerivAt_cos α).mul_const (angularSupport K (t + Real.pi))
  have hs := (Real.hasDerivAt_sin α).mul_const (angularSupport K (t + 3 * Real.pi / 2))
  have hsum := (hh.add hc).add hs
  convert hsum using 1
  · funext a
    exact numerator_eq_supportModel K t a
  · rw [← angularSupport_deriv K hw]
    simp only [numeratorDerivative, mul_one, neg_mul]
    ring

theorem numerator_disk_upper (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (t α v : ℝ) :
    numerator K t (α + v) ≤ 1 + (numerator K t α - 1) * Real.cos v +
      numeratorDerivative K t α * Real.sin v := by
  have h := support_disk_upper K hw (t + α) v
  have hid : numerator K t (α + v) -
      (1 + (numerator K t α - 1) * Real.cos v + numeratorDerivative K t α * Real.sin v) =
      angularSupport K ((t + α) + v) -
        (1 + (angularSupport K (t + α) - 1) * Real.cos v +
          deriv (angularSupport K) (t + α) * Real.sin v) := by
    simp only [numerator_eq_supportModel, SupportModel.numerator, numeratorDerivative,
      Real.cos_add, Real.sin_add, add_assoc]
    unfold angularSupport
    ring
  linarith

theorem J_continuous (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) : Continuous (J K) := by
  unfold J numeratorDerivative
  exact (((angularSupport_continuous_deriv K hw).comp (continuous_id.add continuous_const)).sub
    (continuous_const.mul ((angularSupport_continuous K).comp
      (continuous_id.add continuous_const)))).add
    (continuous_const.mul ((angularSupport_continuous K).comp
      (continuous_id.add continuous_const)))

theorem J_antipodal (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (t : ℝ) :
    J K (t + Real.pi) = -J K t := by
  have h₁ := angularSupport_antipodal K hw (t + Real.pi)
  have h₂ := angularSupport_antipodal K hw (t + 3 * Real.pi / 2)
  have hd := angularSupport_deriv_antipodal K hw (t + Real.pi / 4)
  unfold J numeratorDerivative
  rw [show t + Real.pi + Real.pi / 4 = (t + Real.pi / 4) + Real.pi by ring,
    hd, show t + Real.pi + Real.pi = (t + Real.pi) + Real.pi by ring,
    show t + Real.pi + 3 * Real.pi / 2 = (t + 3 * Real.pi / 2) + Real.pi by ring,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  have he₁ : angularSupport K ((t + Real.pi) + Real.pi) = 1 - angularSupport K (t + Real.pi) :=
    by linarith
  have he₂ : angularSupport K ((t + 3 * Real.pi / 2) + Real.pi) =
      1 - angularSupport K (t + 3 * Real.pi / 2) := by linarith
  rw [he₁, he₂]
  ring

theorem J_periodic (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    Function.Periodic (J K) (2 * Real.pi) := by
  intro t
  rw [show t + 2 * Real.pi = (t + Real.pi) + Real.pi by ring,
    J_antipodal K hw, J_antipodal K hw, neg_neg]

theorem derivativeAmplitude_spec (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    (∀ t, |J K t| ≤ derivativeAmplitude K) ∧ ∃ t, |J K t| = derivativeAmplitude K := by
  obtain ⟨t, ht⟩ := periodic_abs_maximum (J_continuous K hw) (J_periodic K hw) (by positivity)
  have hb : BddAbove (range (fun u : ℝ => |J K u|)) := by
    refine ⟨|J K t|, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact ht u
  have he : derivativeAmplitude K = |J K t| := by
    apply le_antisymm
    · apply csSup_le (range_nonempty _)
      rintro _ ⟨u, rfl⟩
      exact ht u
    · exact le_csSup hb (mem_range_self t)
  exact ⟨fun u => (ht u).trans_eq he.symm, t, he.symm⟩

theorem favorable_orientation (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {j : ℝ} (hj : j ≤ derivativeAmplitude K) :
    ∃ t, numerator K t (Real.pi / 4) ≤ mean ∧ j ≤ |J K t| := by
  obtain ⟨t, ht⟩ := (derivativeAmplitude_spec K hw).2
  have hp := SupportModel.numerator_antipodal (angularSupport_widthOne K hw) t (Real.pi / 4)
  have he (u : ℝ) : numerator K u (Real.pi / 4) =
      SupportModel.numerator (angularSupport K) u (Real.pi / 4) :=
    numerator_eq_supportModel K u (Real.pi / 4)
  rw [mean_eq, ← he (t + Real.pi), ← he t] at hp
  by_cases h : numerator K t (Real.pi / 4) ≤ mean
  · exact ⟨t, h, hj.trans_eq ht.symm⟩
  · refine ⟨t + Real.pi, by linarith, ?_⟩
    rw [J_antipodal K hw, abs_neg, ht]
    exact hj

theorem derivativeAmplitude_le_mean_sub_one (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) : derivativeAmplitude K ≤ mean - 1 := by
  obtain ⟨t, hmean, hJ⟩ := favorable_orientation K hw (le_refl (derivativeAmplitude K))
  have hzero : numerator K t 0 = 1 := by
    rw [numerator_eq_supportModel]
    change SupportModel.numerator (angularSupport K) t 0 = 1
    simpa [SupportModel.numerator] using angularSupport_antipodal K hw t
  have hhalf : numerator K t (Real.pi / 2) = 1 := by
    rw [numerator_eq_supportModel]
    change SupportModel.numerator (angularSupport K) t (Real.pi / 2) = 1
    have h := angularSupport_antipodal K hw (t + Real.pi / 2)
    simpa [SupportModel.numerator,
      show t + Real.pi / 2 + Real.pi = t + 3 * Real.pi / 2 by ring] using h
  have hplus := numerator_disk_upper K hw t (Real.pi / 4) (Real.pi / 4)
  have hminus := numerator_disk_upper K hw t (Real.pi / 4) (-(Real.pi / 4))
  rw [show Real.pi / 4 + Real.pi / 4 = Real.pi / 2 by ring, hhalf,
    Real.cos_pi_div_four, Real.sin_pi_div_four] at hplus
  rw [add_neg_cancel, hzero, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_four, Real.sin_pi_div_four] at hminus
  change 1 ≤ 1 + (numerator K t (Real.pi / 4) - 1) * (Real.sqrt 2 / 2) +
    J K t * (Real.sqrt 2 / 2) at hplus
  change 1 ≤ 1 + (numerator K t (Real.pi / 4) - 1) * (Real.sqrt 2 / 2) +
    J K t * (-(Real.sqrt 2 / 2)) at hminus
  have hs : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hlow : -(numerator K t (Real.pi / 4) - 1) ≤ J K t := by nlinarith
  have hupp : J K t ≤ numerator K t (Real.pi / 4) - 1 := by nlinarith
  have habs := abs_le.mpr ⟨hlow, hupp⟩
  linarith

theorem descent_value_pos (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {j : ℝ} (hj0 : 0 ≤ j) (hj : j ≤ derivativeAmplitude K) :
    0 < mean - j ^ 2 / (2 * length) := by
  have hs : Real.sqrt (2 : ℝ) < 3 := by
    nlinarith [Real.sqrt_nonneg (2 : ℝ), Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hm : mean < 2 := by unfold mean; linarith
  have hj1 : j ≤ 1 := by linarith [derivativeAmplitude_le_mean_sub_one K hw]
  have hj2 := Analytic.square_monotone hj0 hj1
  apply sub_pos.mpr
  apply (div_lt_iff₀ (mul_pos (by norm_num) length_pos)).mpr
  unfold length
  nlinarith [mean_gt_one]

def descentAngle (v : ℝ) : ℝ := Real.arctan (v / Real.sqrt (1 + v ^ 2))

theorem descentAngle_bounds {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ descentAngle v ∧ descentAngle v < Real.pi / 4 := by
  have ha : 0 < Real.sqrt (1 + v ^ 2) := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg v])
  have hvlt : v < Real.sqrt (1 + v ^ 2) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 1 + v ^ 2 by nlinarith [sq_nonneg v])]
  constructor
  · exact Real.arctan_nonneg.mpr (div_nonneg hv ha.le)
  · rw [descentAngle, ← Real.arctan_one, Real.arctan_lt_arctan_iff]
    exact (div_lt_one ha).mpr hvlt

theorem descentAngle_trig {v : ℝ} (hv : 0 ≤ v) :
    Real.cos (descentAngle v) = Real.sqrt (1 + v ^ 2) / Real.sqrt (1 + 2 * v ^ 2) ∧
    Real.sin (descentAngle v) = v / Real.sqrt (1 + 2 * v ^ 2) ∧
    Real.sqrt (Real.cos (2 * descentAngle v)) = 1 / Real.sqrt (1 + 2 * v ^ 2) := by
  let a := Real.sqrt (1 + v ^ 2)
  let b := Real.sqrt (1 + 2 * v ^ 2)
  have ha : 0 < a := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg v])
  have hb : 0 < b := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg v])
  have ha2 : a ^ 2 = 1 + v ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg v])
  have hb2 : b ^ 2 = 1 + 2 * v ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg v])
  have hr : Real.sqrt (1 + (v / a) ^ 2) = b / a := by
    have hsq := Real.sq_sqrt (show 0 ≤ 1 + (v / a) ^ 2 by nlinarith [sq_nonneg (v / a)])
    have hid : (b / a) ^ 2 = 1 + (v / a) ^ 2 := by
      field_simp [ne_of_gt ha]
      nlinarith
    nlinarith [Real.sqrt_nonneg (1 + (v / a) ^ 2), div_pos hb ha]
  have hcos : Real.cos (descentAngle v) = a / b := by
    change Real.cos (Real.arctan (v / a)) = a / b
    rw [Real.cos_arctan, hr]
    field_simp [ne_of_gt ha, ne_of_gt hb]
  have hsin : Real.sin (descentAngle v) = v / b := by
    change Real.sin (Real.arctan (v / a)) = v / b
    rw [Real.sin_arctan, hr]
    field_simp [ne_of_gt ha, ne_of_gt hb]
  refine ⟨hcos, hsin, ?_⟩
  have hc2 : Real.cos (2 * descentAngle v) = 1 / b ^ 2 := by
    rw [Real.cos_two_mul, hcos]
    field_simp [ne_of_gt hb]
    nlinarith
  rw [hc2]
  have hs := Real.sq_sqrt (show 0 ≤ 1 / b ^ 2 by positivity)
  have hsq : (1 / b) ^ 2 = 1 / b ^ 2 := by ring
  nlinarith [Real.sqrt_nonneg (1 / b ^ 2), div_pos (by norm_num : (0 : ℝ) < 1) hb]

theorem sqrt_one_add_le {x : ℝ} (hx : 0 ≤ x) : Real.sqrt (1 + x) ≤ 1 + x / 2 := by
  have h := Real.sq_sqrt (show 0 ≤ 1 + x by linarith)
  nlinarith [Real.sqrt_nonneg (1 + x), sq_nonneg x]

theorem descent_scalar (j : ℝ) :
    Real.sqrt (1 + 2 * (j / length) ^ 2) +
      (mean - 1) * Real.sqrt (1 + (j / length) ^ 2) - j * (j / length) ≤
      mean - j ^ 2 / (2 * length) := by
  have h₁ := sqrt_one_add_le (show 0 ≤ 2 * (j / length) ^ 2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (sqrt_one_add_le (sq_nonneg (j / length)))
    (show 0 ≤ mean - 1 by linarith [mean_gt_one])
  have he : (1 + 2 * (j / length) ^ 2 / 2) +
      (mean - 1) * (1 + (j / length) ^ 2 / 2) - j * (j / length) =
      mean - j ^ 2 / (2 * length) := by
    field_simp [ne_of_gt length_pos]
    unfold length
    ring
  linarith

/-- An actual containing triangle realizes the exact quadratic descent.
The hypothesis only specifies how much of the actual attained derivative
norm to use; it contains no geometric comparison or Fourier conclusion. -/
theorem exists_triangle_of_derivative (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {j : ℝ} (hj0 : 0 ≤ j) (hj : j ≤ derivativeAmplitude K) :
    ∃ T : RightTriangle, T.Contains K.carrier ∧
      T.area ≤ (mean - j ^ 2 / (2 * length)) ^ 2 := by
  obtain ⟨t, hmean, hJ⟩ := favorable_orientation K hw hj
  let v := j / length
  let u := descentAngle v
  have hv : 0 ≤ v := div_nonneg hj0 length_pos.le
  obtain ⟨hu0, hu1⟩ := descentAngle_bounds hv
  change 0 ≤ u at hu0
  change u < Real.pi / 4 at hu1
  obtain ⟨hcos, hsin, hroot⟩ := descentAngle_trig hv
  change Real.cos u = Real.sqrt (1 + v ^ 2) / Real.sqrt (1 + 2 * v ^ 2) at hcos
  change Real.sin u = v / Real.sqrt (1 + 2 * v ^ 2) at hsin
  change Real.sqrt (Real.cos (2 * u)) = 1 / Real.sqrt (1 + 2 * v ^ 2) at hroot
  have hc0 : 0 ≤ Real.cos u := by rw [hcos]; positivity
  have hs0 : 0 ≤ Real.sin u := by rw [hsin]; positivity
  have hstep : ∃ α, α ∈ Ioo 0 (Real.pi / 2) ∧ Real.sin (2 * α) = Real.cos (2 * u) ∧
      numerator K t α ≤ 1 + (mean - 1) * Real.cos u - j * Real.sin u := by
    by_cases hsign : J K t ≤ 0
    · have hj' : J K t ≤ -j := by rw [abs_of_nonpos hsign] at hJ; linarith
      have hbound := numerator_disk_upper K hw t (Real.pi / 4) u
      have hmul₁ := mul_le_mul_of_nonneg_right hmean hc0
      have hmul₂ := mul_le_mul_of_nonneg_right hj' hs0
      refine ⟨Real.pi / 4 + u, ⟨by linarith [Real.pi_pos], by linarith⟩, ?_, ?_⟩
      · rw [show 2 * (Real.pi / 4 + u) = Real.pi / 2 + 2 * u by ring,
          Real.sin_add]
        simp
      · change numerator K t (Real.pi / 4 + u) ≤
          1 + (numerator K t (Real.pi / 4) - 1) * Real.cos u + J K t * Real.sin u at hbound
        nlinarith
    · have hj' : j ≤ J K t := by rw [abs_of_pos (lt_of_not_ge hsign)] at hJ; exact hJ
      have hbound := numerator_disk_upper K hw t (Real.pi / 4) (-u)
      rw [Real.cos_neg, Real.sin_neg] at hbound
      have hmul₁ := mul_le_mul_of_nonneg_right hmean hc0
      have hmul₂ := mul_le_mul_of_nonneg_right hj' hs0
      refine ⟨Real.pi / 4 - u, ⟨by linarith, by linarith [Real.pi_pos]⟩, ?_, ?_⟩
      · rw [show 2 * (Real.pi / 4 - u) = Real.pi / 2 - 2 * u by ring,
          Real.sin_sub]
        simp
      · change numerator K t (Real.pi / 4 - u) ≤
          1 + (numerator K t (Real.pi / 4) - 1) * Real.cos u + J K t * (-Real.sin u) at hbound
        nlinarith
  obtain ⟨α, hα, hangle, hnum⟩ := hstep
  have hc : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
  have hs : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, Real.pi_pos])
  have hS : 0 < Real.sin (2 * α) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2])
  have hH := numerator_pos K (by norm_num : (0 : ℝ) < 1) hw t α hc.le hs.le
  have hB : 0 < Real.sqrt (1 + 2 * v ^ 2) := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg v])
  have hq : numerator K t α / Real.sqrt (Real.sin (2 * α)) ≤
      mean - j ^ 2 / (2 * length) := by
    have hdiv := div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg (Real.sin (2 * α)))
    have he : (1 + (mean - 1) * Real.cos u - j * Real.sin u) /
        Real.sqrt (Real.sin (2 * α)) =
        Real.sqrt (1 + 2 * v ^ 2) + (mean - 1) * Real.sqrt (1 + v ^ 2) - j * v := by
      rw [hangle, hroot, hcos, hsin]
      field_simp [ne_of_gt hB]
    rw [he] at hdiv
    exact hdiv.trans (descent_scalar j)
  have hqpos : 0 ≤ numerator K t α / Real.sqrt (Real.sin (2 * α)) :=
    div_nonneg hH.le (Real.sqrt_nonneg _)
  refine ⟨triangle K (by norm_num) hw t α hc hs,
    contains K (by norm_num) hw t α hc hs, ?_⟩
  rw [triangle_area]
  have hsq := Analytic.square_monotone hqpos hq
  simpa only [div_pow, Real.sq_sqrt hS.le] using hsq

theorem derivative_comparison (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {c j : ℝ} (hcomp : RightExtremal K c) (hj0 : 0 ≤ j) (hj : j ≤ derivativeAmplitude K) :
    c * K.area ≤ (mean - j ^ 2 / (2 * length)) ^ 2 := by
  obtain ⟨T, hT, harea⟩ := exists_triangle_of_derivative K hw hj0 hj
  exact (hcomp T hT).trans harea

end Linderholm.AspectDescent
