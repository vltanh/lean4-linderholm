/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.SupportFourier

/-!
# Seven-point support projections are actual curvature convolutions

Finite root-of-unity cancellation is applied to the absolutely convergent
support series. Antipodality reduces the selected frequencies from a class
modulo seven to its odd class modulo fourteen. The actual weak support ODE
then identifies the resulting series with the proved Bloch Green integral.

-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ComplexConjugate

namespace Linderholm.SevenPointConvolution

open RealFourier SupportFourier
open ResidualTrig (phase)

def sampleShift (j : Fin 7) : ℝ := (j.val : ℝ) * (2 * Real.pi) / 7

def root (d : ℤ) : ℂ := phase ((d : ℝ) * (2 * Real.pi) / 7)

def coefficient (n : ℕ) (f : ℝ → ℝ) (t : ℝ) : ℂ :=
  (2 / 7 : ℂ) * ∑ j : Fin 7, (f (t + sampleShift j) : ℂ) *
    phase (-(n : ℝ) * sampleShift j)

def aliasFrequency (n : ℕ) (k : ℤ) : ℤ := (n : ℤ) + 14 * k

theorem aliasFrequency_cast (n : ℕ) (k : ℤ) :
    (aliasFrequency n k : ℝ) = BlochGreen.frequency n k := by
  simp [aliasFrequency, BlochGreen.frequency]

theorem root_mod (d : ℤ) : root d = root (d % 7) := by
  have hd : d = d % 7 + 7 * (d / 7) := by omega
  have hdR : (d : ℝ) = ((d % 7 : ℤ) : ℝ) + 7 * ((d / 7 : ℤ) : ℝ) := by exact_mod_cast hd
  have he : (d : ℝ) * (2 * Real.pi) / 7 =
      ((d % 7 : ℤ) : ℝ) * (2 * Real.pi) / 7 + ((d / 7 : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hdR]
    ring
  unfold root
  rw [he, ResidualTrig.phase_add, BlochGreen.phase_int_period, mul_one]

theorem root_sum (d : ℤ) :
    (∑ j : Fin 7, root d ^ j.val) = if d % 7 = 0 then (7 : ℂ) else 0 := by
  rw [root_mod]
  by_cases hd : d % 7 = 0
  · simp [hd, root, BlochGreen.phase_zero]
  · rw [if_neg hd]
    let k : Fin 6 := ⟨(d % 7).toNat - 1, by omega⟩
    have hk : ((k.val + 1 : ℕ) : ℤ) = d % 7 := by dsimp [k]; omega
    have hkR : ((k.val + 1 : ℕ) : ℝ) = ((d % 7 : ℤ) : ℝ) := by exact_mod_cast hk
    have he : root (d % 7) = ResidualRecovery.sampleRoot k := by
      unfold root ResidualRecovery.sampleRoot ResidualRecovery.sampleAngle
      rw [hkR]
    rw [he]
    exact ResidualRecovery.sampleRoot_sum k

theorem phase_sample (m : ℤ) (n : ℕ) (t : ℝ) (j : Fin 7) :
    phase ((m : ℝ) * (t + sampleShift j)) * phase (-(n : ℝ) * sampleShift j) =
      phase ((m : ℝ) * t) * root (m - n) ^ j.val := by
  simp only [root, ← ResidualTrig.phase_nat_mul]
  rw [← ResidualTrig.phase_add, ← ResidualTrig.phase_add]
  congr 1
  simp only [sampleShift]
  push_cast
  ring

theorem phase_weight (n : ℕ) (j : Fin 7) :
    phase (-(n : ℝ) * sampleShift j) = root (-(n : ℤ)) ^ j.val := by
  simp only [root, ← ResidualTrig.phase_nat_mul]
  congr 1
  unfold sampleShift
  push_cast
  ring

def residualSampleIndex : Fin 4 → Fin 6 := ![3, 1, 4, 2]

theorem residual_root (h : Fin 4) :
    root (-(Certificate.residualHarmonic h : ℤ)) =
      ResidualRecovery.sampleRoot (residualSampleIndex h) := by
  rw [root_mod]
  fin_cases h <;> norm_num [Certificate.residualHarmonic, residualSampleIndex,
    root, ResidualRecovery.sampleRoot, ResidualRecovery.sampleAngle]

/-- The exact indices identifying these negative-phase projections with the
positive-root normalization of the finite-array recovery theorem. -/
theorem coefficient_eq_sampleCoefficient (h : Fin 4) (f : ℝ → ℝ) (t : ℝ) :
    coefficient (Certificate.residualHarmonic h) f t =
      ResidualRecovery.sampleCoefficient (residualSampleIndex h)
        (fun j => f (t + sampleShift j)) := by
  simp only [coefficient, phase_weight, residual_root,
    ResidualRecovery.sampleCoefficient]
  push_cast
  rfl

theorem support_projection_filtered_hasSum (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) (n : ℕ) (t : ℝ) :
    HasSum (fun m : ℤ => if (m - n) % 7 = 0 then
      2 * complexCoefficient (centeredSupport K 1) m * phase ((m : ℝ) * t) else 0)
      (coefficient n (centeredSupport K 1) t) := by
  have hs : HasSum (fun m : ℤ => ∑ j : Fin 7,
      (complexCoefficient (centeredSupport K 1) m * phase ((m : ℝ) * (t + sampleShift j))) *
        phase (-(n : ℝ) * sampleShift j))
      (∑ j : Fin 7, (centeredSupport K 1 (t + sampleShift j) : ℂ) *
        phase (-(n : ℝ) * sampleShift j)) :=
    hasSum_sum (fun j _ => (support_hasSum K hw (t + sampleShift j)).mul_right (phase (-(n : ℝ) * sampleShift j)))
  convert hs.mul_left (2 / 7 : ℂ) using 1
  · funext m
    have he (j : Fin 7) :
        (complexCoefficient (centeredSupport K 1) m * phase ((m : ℝ) * (t + sampleShift j))) *
            phase (-(n : ℝ) * sampleShift j) =
          (complexCoefficient (centeredSupport K 1) m * phase ((m : ℝ) * t)) *
            root (m - n) ^ j.val := by
      rw [mul_assoc, phase_sample]
      ring
    simp only [he, ← Finset.mul_sum, root_sum]
    split_ifs <;> ring
  · rfl

/-- The seven samples select precisely n+14k for an odd input frequency. -/
theorem support_projection_hasSum (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) (n : ℕ) (hn : n % 2 = 1) (t : ℝ) :
    HasSum (fun k : ℤ => 2 * complexCoefficient (centeredSupport K 1) (aliasFrequency n k) *
      phase (BlochGreen.frequency n k * t)) (coefficient n (centeredSupport K 1) t) := by
  let F : ℤ → ℂ := fun m => if (m - n) % 7 = 0 then
    2 * complexCoefficient (centeredSupport K 1) m * phase ((m : ℝ) * t) else 0
  have hs : HasSum F (coefficient n (centeredSupport K 1) t) :=
    support_projection_filtered_hasSum K hw n t
  have hinj : Function.Injective (aliasFrequency n) := by
    intro i j hij
    unfold aliasFrequency at hij
    omega
  have hsupport : ∀ m, m ∉ range (aliasFrequency n) → F m = 0 := by
    intro m hm
    dsimp [F]
    by_cases h7 : (m - n) % 7 = 0
    · rw [if_pos h7]
      by_cases h2 : m % 2 = 0
      · have hm2 : m = 2 * (m / 2) := by omega
        rw [hm2, centeredSupport_even_int_zero K hw, mul_zero, zero_mul]
      · exfalso
        apply hm
        refine ⟨(m - n) / 14, ?_⟩
        unfold aliasFrequency
        omega
    · rw [if_neg h7]
  have h := (hinj.hasSum_iff hsupport).mpr hs
  convert h using 1
  funext k
  have hk : (aliasFrequency n k - n) % 7 = 0 := by unfold aliasFrequency; omega
  simp only [Function.comp_apply, F, hk, if_true, aliasFrequency_cast]

theorem weightedTerm_integral (f : ℝ → ℝ) (n : ℕ) (k : ℤ) (t : ℝ) :
    (∫ x in (0 : ℝ)..2 * Real.pi, BlochGreen.weightedTerm n f t k x) =
      (2 * Real.pi : ℂ) * complexCoefficient f (aliasFrequency n k) *
        phase (BlochGreen.frequency n k * t) / (BlochGreen.denominator n k : ℂ) := by
  have he (x : ℝ) : BlochGreen.weightedTerm n f t k x =
      (phase (BlochGreen.frequency n k * t) / (BlochGreen.denominator n k : ℂ)) *
        (kernel (aliasFrequency n k) x * (f x : ℂ)) := by
    unfold BlochGreen.weightedTerm
    rw [kernel_eq_phase, aliasFrequency_cast]
    have hphase : phase (BlochGreen.frequency n k * (t - x)) =
        phase (BlochGreen.frequency n k * t) * phase (-BlochGreen.frequency n k * x) := by
      rw [← ResidualTrig.phase_add]
      congr 1
      ring
    rw [hphase]
    ring
  simp only [he]
  rw [intervalIntegral.integral_const_mul, kernel_integral_eq]
  ring

/-- The exact actual support/curvature convolution, including the complete
alias series and all seven samples. -/
theorem support_projection_eq_convolution (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) (n : ℕ) (hn : n % 2 = 1)
    (hlo : 3 ≤ n) (hhi : n ≤ 11) (hgap : BlochGreen.gap n ≠ 0) (t : ℝ) :
    coefficient n (centeredSupport K 1) t =
      -(1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi,
        (centeredCurvature K 1 x : ℂ) * BlochGreen.green n hgap (t - x) := by
  have hi : Integrable (centeredCurvature K 1) (volume.restrict (Ioc 0 (2 * Real.pi))) :=
    (bounded_intervalIntegrable (centeredCurvature_measurable K 1)
      (centeredCurvature_abs_le K hw) 0 (2 * Real.pi)).1
  have hg := BlochGreen.integral_green_hasSum hlo hhi hgap hi t
  have hscaled := hg.mul_left (-(1 / Real.pi : ℂ))
  have hsum := support_projection_hasSum K hw n hn t
  apply hsum.unique
  convert hscaled using 1
  · funext k
    rw [← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity),
      weightedTerm_integral]
    have hrel := centered_curvature_coefficient_int K hw (aliasFrequency n k)
    have hdR : BlochGreen.frequency n k ^ 2 - 1 ≠ 0 :=
      (BlochGreen.denominator_pos hlo hhi k).ne'
    have hd : (BlochGreen.frequency n k : ℂ) ^ 2 - 1 ≠ 0 := by exact_mod_cast hdR
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [hrel, Complex.real_smul]
    rw [aliasFrequency_cast]
    unfold BlochGreen.denominator
    push_cast
    field_simp [hp, hd]
    <;> ring
  · rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity)]

theorem coefficient_sub (n : ℕ) (f g : ℝ → ℝ) (t : ℝ) :
    coefficient n (fun u => f u - g u) t = coefficient n f t - coefficient n g t := by
  simp only [coefficient, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, mul_sub]

theorem coefficient_const_mul (n : ℕ) (f : ℝ → ℝ) (c t : ℝ) :
    coefficient n (fun u => c * f u) t = (c : ℂ) * coefficient n f t := by
  simp only [coefficient, Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum]
  ring

theorem coefficient_shift (n : ℕ) (f : ℝ → ℝ) (t a : ℝ) :
    coefficient n (fun u => f (u + a)) t = coefficient n f (t + a) := by
  unfold coefficient
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 2
  ring

def triangleOscillation (K : ConvexBody) (α u : ℝ) : ℝ :=
  centeredSupport K 1 (u + α) - Real.cos α * centeredSupport K 1 u -
    Real.sin α * centeredSupport K 1 (u + Real.pi / 2)

theorem triangleOscillation_eq (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (α u : ℝ) : triangleOscillation K α u =
      SupportModel.numeratorOscillation (angularSupport K) u α := by
  have h₁ := angularSupport_antipodal K hw u
  have h₂ := angularSupport_antipodal K hw (u + Real.pi / 2)
  rw [show u + Real.pi / 2 + Real.pi = u + 3 * Real.pi / 2 by ring] at h₂
  have he₁ : angularSupport K (u + Real.pi) = 1 - angularSupport K u := by linarith
  have he₂ : angularSupport K (u + 3 * Real.pi / 2) =
      1 - angularSupport K (u + Real.pi / 2) := by linarith
  unfold triangleOscillation centeredSupport SupportModel.numeratorOscillation
    SupportModel.numerator SupportModel.numeratorMean
  rw [he₁, he₂]
  ring

theorem curvature_green_intervalIntegrable (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) (n : ℕ) (hgap : BlochGreen.gap n ≠ 0) (t : ℝ) :
    IntervalIntegrable (fun x => (centeredCurvature K 1 x : ℂ) *
      BlochGreen.green n hgap (t - x)) volume 0 (2 * Real.pi) := by
  have hr : IntervalIntegrable (fun x => (centeredCurvature K 1 x : ℂ)) volume 0 (2 * Real.pi) := by
    apply complexBounded_intervalIntegrable
      (Complex.continuous_ofReal.measurable.comp (centeredCurvature_measurable K 1))
    intro x
    simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using
      centeredCurvature_abs_le K hw x
  exact hr.mul_continuousOn ((BlochGreen.green_continuous n hgap).comp (continuous_const.sub continuous_id)).continuousOn

/-- The actual supporting-triangle array equals the projected curvature
kernel used in the reflected residual argument. -/
theorem triangle_projection_eq_convolution (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) (n : ℕ) (hn : n % 2 = 1)
    (hlo : 3 ≤ n) (hhi : n ≤ 11) (hgap : BlochGreen.gap n ≠ 0) (t α : ℝ) :
    coefficient n (triangleOscillation K α) t =
      (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi,
        (centeredCurvature K 1 x : ℂ) * BlochGreen.projectedTriangle n hgap t α x := by
  have h₁ := curvature_green_intervalIntegrable K hw n hgap (t + α)
  have h₂ := curvature_green_intervalIntegrable K hw n hgap t
  have h₃ := curvature_green_intervalIntegrable K hw n hgap (t + Real.pi / 2)
  unfold triangleOscillation
  rw [coefficient_sub, coefficient_sub, coefficient_const_mul, coefficient_const_mul,
    coefficient_shift, coefficient_shift,
    support_projection_eq_convolution K hw n hn hlo hhi hgap,
    support_projection_eq_convolution K hw n hn hlo hhi hgap,
    support_projection_eq_convolution K hw n hn hlo hhi hgap]
  have he : (fun x : ℝ => (centeredCurvature K 1 x : ℂ) *
      BlochGreen.projectedTriangle n hgap t α x) = fun x =>
        -((centeredCurvature K 1 x : ℂ) * BlochGreen.green n hgap (t + α - x)) +
        (Real.cos α : ℂ) * ((centeredCurvature K 1 x : ℂ) * BlochGreen.green n hgap (t - x)) +
        (Real.sin α : ℂ) * ((centeredCurvature K 1 x : ℂ) *
          BlochGreen.green n hgap (t + Real.pi / 2 - x)) := by
    funext x
    unfold BlochGreen.projectedTriangle
    ring
  have hneg : IntervalIntegrable (fun x => -((centeredCurvature K 1 x : ℂ) *
      BlochGreen.green n hgap (t + α - x))) volume 0 (2 * Real.pi) := h₁.neg
  rw [he, intervalIntegral.integral_add (hneg.add (h₂.const_mul _)) (h₃.const_mul _),
    intervalIntegral.integral_add hneg (h₂.const_mul _), intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

theorem projectedTriangle_continuous (n : ℕ) (hgap : BlochGreen.gap n ≠ 0) (t α : ℝ) :
    Continuous (BlochGreen.projectedTriangle n hgap t α) := by
  have hc (a : ℝ) : Continuous (fun x => BlochGreen.green n hgap (a - x)) :=
    (BlochGreen.green_continuous n hgap).comp (continuous_const.sub continuous_id)
  exact (((hc (t + α)).neg).add (continuous_const.mul (hc t))).add
    (continuous_const.mul (hc (t + Real.pi / 2)))

theorem curvature_projected_intervalIntegrable (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) (n : ℕ) (hgap : BlochGreen.gap n ≠ 0) (t α : ℝ) :
    IntervalIntegrable (fun x => (centeredCurvature K 1 x : ℂ) *
      BlochGreen.projectedTriangle n hgap t α x) volume 0 (2 * Real.pi) := by
  have hr : IntervalIntegrable (fun x => (centeredCurvature K 1 x : ℂ)) volume 0 (2 * Real.pi) := by
    apply complexBounded_intervalIntegrable
      (Complex.continuous_ofReal.measurable.comp (centeredCurvature_measurable K 1))
    intro x
    simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using
      centeredCurvature_abs_le K hw x
  exact hr.mul_continuousOn (projectedTriangle_continuous n hgap t α).continuousOn

/-- The same identity for the actual perturbation of any two width-one
bodies. Taking the reference body to be the heptagon is now a specialization,
not an assumption about an abstract support model. -/
theorem triangle_projection_difference_eq_convolution (K J : ConvexBody)
    (hK : HasConstantWidth K.carrier 1) (hJ : HasConstantWidth J.carrier 1)
    (n : ℕ) (hn : n % 2 = 1) (hlo : 3 ≤ n) (hhi : n ≤ 11)
    (hgap : BlochGreen.gap n ≠ 0) (t α : ℝ) :
    coefficient n (fun u => triangleOscillation K α u - triangleOscillation J α u) t =
      (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi,
        ((centeredCurvature K 1 x - centeredCurvature J 1 x : ℝ) : ℂ) *
          BlochGreen.projectedTriangle n hgap t α x := by
  rw [coefficient_sub, triangle_projection_eq_convolution K hK n hn hlo hhi hgap,
    triangle_projection_eq_convolution J hJ n hn hlo hhi hgap]
  simp only [Complex.ofReal_sub, sub_mul]
  rw [intervalIntegral.integral_sub (curvature_projected_intervalIntegrable K hK n hgap t α)
    (curvature_projected_intervalIntegrable J hJ n hgap t α)]
  ring

theorem residual_triangle_projection (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (h : Fin 4) (t α : ℝ) :
    ResidualRecovery.sampleCoefficient (residualSampleIndex h)
      (fun j => SupportModel.numeratorOscillation (angularSupport K) (t + sampleShift j) α) =
      (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi,
        (centeredCurvature K 1 x : ℂ) * BlochGreen.projectedTriangle
          (Certificate.residualHarmonic h) (BlochGreen.residual_gap_pos h).ne' t α x := by
  have hodd : Certificate.residualHarmonic h % 2 = 1 := by fin_cases h <;> decide
  have he := triangle_projection_eq_convolution K hw (Certificate.residualHarmonic h) hodd
    (BlochGreen.residual_frequency_range h).1 (BlochGreen.residual_frequency_range h).2
    (BlochGreen.residual_gap_pos h).ne' t α
  simpa only [coefficient_eq_sampleCoefficient, triangleOscillation_eq K hw] using he

end Linderholm.SevenPointConvolution
