/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.OctagonalFourier
public import Linderholm.RealFourierTools

/-!
# Positive Fourier moments of the actual curvature box

The three-vector bound is proved in an arbitrary complex inner-product
space, then applied to square-root-weighted characters in L². Thus the
Toeplitz inequality is a consequence of a nonnegative density, rather than
an additional hypothesis on its Fourier coefficients.

-/

@[expose] public section
noncomputable section

open MeasureTheory AddCircle
open scoped ComplexConjugate BigOperators

namespace Linderholm.PositiveMoments

/-- The two-column Gram estimate, without a matrix eigenvalue calculation. -/
theorem three_vectors {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (z u v : E) (e : ℝ)
    (hz : ‖z‖ ^ 2 = e) (hu : ‖u‖ ^ 2 = e) (hv : ‖v‖ ^ 2 = e) :
    ‖inner ℂ u z‖ ^ 2 + ‖inner ℂ v z‖ ^ 2 ≤
      e * (e + ‖inner ℂ u v‖) := by
  let a : ℂ := inner ℂ u z
  let b : ℂ := inner ℂ v z
  let q : ℝ := ‖a‖ ^ 2 + ‖b‖ ^ 2
  let w : E := a • u + b • v
  have he : 0 ≤ e := hz ▸ sq_nonneg ‖z‖
  have hq : 0 ≤ q := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hi : inner ℂ w z = (q : ℂ) := by
    dsimp [w, q, a, b]
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_mul, Complex.ofReal_add, Complex.ofReal_pow]
    rfl
  have hcross : (conj a * b * inner ℂ u v).re ≤
      ‖a‖ * ‖b‖ * ‖inner ℂ u v‖ := by
    simpa only [norm_mul, Complex.norm_conj] using
      Complex.re_le_norm (conj a * b * inner ℂ u v)
  have hnorm : ‖w‖ ^ 2 ≤ (e + ‖inner ℂ u v‖) * q := by
    have hbalance : 2 * ‖a‖ * ‖b‖ ≤ q := by
      dsimp [q]
      nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    have hweighted := mul_le_mul_of_nonneg_right hbalance (norm_nonneg (inner ℂ u v))
    have hformula : ‖w‖ ^ 2 =
        e * q + 2 * (conj a * b * inner ℂ u v).re := by
      dsimp [w, q]
      rw [norm_add_sq (𝕜 := ℂ), norm_smul, norm_smul, mul_pow, mul_pow,
        inner_smul_left, inner_smul_right, hu, hv]
      simp only [mul_assoc, RCLike.re_eq_complex_re]
      ring
    rw [hformula]
    nlinarith
  have hc := norm_inner_le_norm (𝕜 := ℂ) w z
  rw [hi, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq] at hc
  have hsq : q ^ 2 ≤ ‖w‖ ^ 2 * e := by
    have hmul := mul_le_mul hc hc hq (mul_nonneg (norm_nonneg w) (norm_nonneg z))
    rw [← hz]
    nlinarith [hmul]
  have hupper := mul_le_mul_of_nonneg_right hnorm he
  by_cases hzero : q = 0
  · change q ≤ e * (e + ‖inner ℂ u v‖)
    rw [hzero]
    positivity
  · have hpos : 0 < q := lt_of_le_of_ne hq (Ne.symm hzero)
    change q ≤ e * (e + ‖inner ℂ u v‖)
    apply (le_of_mul_le_mul_right _ hpos)
    nlinarith [hsq, hupper]

abbrev Circle := OctagonalFourier.Circle
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def coefficient (a : Circle → ℝ) (n : ℤ) : ℂ :=
  fourierCoeff (fun x => (a x : ℂ)) n

def mass (a : Circle → ℝ) : ℝ := ∫ x : Circle, a x ∂haarAddCircle

theorem coefficient_zero (a : Circle → ℝ) : coefficient a 0 = (mass a : ℂ) := by
  simp only [coefficient, fourierCoeff, neg_zero, fourier_zero, one_smul, mass]
  exact integral_ofReal

theorem coefficient_neg (a : Circle → ℝ) (n : ℤ) :
    coefficient a (-n) = conj (coefficient a n) := by
  simp only [coefficient, fourierCoeff, smul_eq_mul, neg_neg]
  rw [← integral_conj]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by simp [fourier_neg]

def wave (a : Circle → ℝ) (n : ℤ) (x : Circle) : ℂ :=
  (Real.sqrt (a x) : ℂ) * fourier n x

theorem wave_measurable {a : Circle → ℝ} (ha : Measurable a) (n : ℤ) :
    Measurable (wave a n) := by
  exact (Complex.continuous_ofReal.measurable.comp
    (Real.continuous_sqrt.measurable.comp ha)).mul (fourier n).continuous.measurable

theorem wave_norm (a : Circle → ℝ) (n : ℤ) (x : Circle) :
    ‖wave a n x‖ = Real.sqrt (a x) := by
  simp only [wave, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have h : ‖fourier n x‖ = 1 := _root_.Circle.norm_coe _
  rw [h, mul_one]

theorem wave_memLp {a : Circle → ℝ} {C : ℝ}
    (ha : Measurable a) (hC : ∀ x, a x ≤ C) (n : ℤ) :
    MemLp (wave a n) 2 haarAddCircle := by
  apply MemLp.of_bound (wave_measurable ha n).aestronglyMeasurable (Real.sqrt C)
  exact Filter.Eventually.of_forall fun x => by
    rw [wave_norm]
    exact Real.sqrt_le_sqrt (hC x)

def vector {a : Circle → ℝ} {C : ℝ}
    (ha : Measurable a) (hC : ∀ x, a x ≤ C) (n : ℤ) :
    Lp ℂ 2 (haarAddCircle : Measure Circle) :=
  (wave_memLp ha hC n).toLp (wave a n)

theorem vector_inner {a : Circle → ℝ} {C : ℝ}
    (ha : Measurable a) (h0 : ∀ x, 0 ≤ a x) (hC : ∀ x, a x ≤ C) (i j : ℤ) :
    inner ℂ (vector ha hC i) (vector ha hC j) = coefficient a (i - j) := by
  rw [L2.inner_def]
  change (∫ x : Circle, inner ℂ (vector ha hC i x) (vector ha hC j x)
      ∂haarAddCircle) = ∫ x : Circle, fourier (-(i - j)) x * (a x : ℂ)
        ∂haarAddCircle
  apply integral_congr_ae
  filter_upwards [(wave_memLp ha hC i).coeFn_toLp,
    (wave_memLp ha hC j).coeFn_toLp] with x hi hj
  change inner ℂ (vector ha hC i x) (vector ha hC j x) = _
  change inner ℂ ((wave_memLp ha hC i).toLp (wave a i) x)
    ((wave_memLp ha hC j).toLp (wave a j) x) = _
  rw [hi, hj]
  simp only [wave, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
    ← fourier_neg]
  have hsq : (Real.sqrt (a x) : ℂ) ^ 2 = (a x : ℂ) := by
    exact_mod_cast Real.sq_sqrt (h0 x)
  calc
    _ = (Real.sqrt (a x) : ℂ) ^ 2 * (fourier j x * fourier (-i) x) := by ring
    _ = _ := by
      have hind : j + -i = -(i - j) := by ring
      rw [hsq, ← fourier_add, hind, mul_comm]

theorem vector_norm_sq {a : Circle → ℝ} {C : ℝ}
    (ha : Measurable a) (h0 : ∀ x, 0 ≤ a x) (hC : ∀ x, a x ≤ C) (i : ℤ) :
    ‖vector ha hC i‖ ^ 2 = mass a := by
  have h := congrArg Complex.re (vector_inner ha h0 hC i i)
  rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq, sub_self, coefficient_zero] at h
  exact h

/-- Every nonnegative bounded measurable density satisfies the three-moment
Toeplitz constraint, including the zero-mass case. -/
theorem three_moments {a : Circle → ℝ} {C : ℝ}
    (ha : Measurable a) (h0 : ∀ x, 0 ≤ a x) (hC : ∀ x, a x ≤ C) (j k : ℤ) :
    ‖coefficient a j‖ ^ 2 + ‖coefficient a k‖ ^ 2 ≤
      mass a * (mass a + ‖coefficient a (j - k)‖) := by
  have h := three_vectors (vector ha hC 0) (vector ha hC j) (vector ha hC k)
    (mass a) (vector_norm_sq ha h0 hC 0)
    (vector_norm_sq ha h0 hC j) (vector_norm_sq ha h0 hC k)
  simpa only [vector_inner ha h0 hC, sub_zero] using h

/-- The manuscript's moment convention is twice the Haar mean convention. -/
def moment (a : Circle → ℝ) (n : ℤ) : ℂ := 2 * coefficient a n
def epsilon (a : Circle → ℝ) : ℝ := 2 * mass a

theorem three_moments_normalized {a : Circle → ℝ} {C : ℝ}
    (ha : Measurable a) (h0 : ∀ x, 0 ≤ a x) (hC : ∀ x, a x ≤ C) (j k : ℤ) :
    ‖moment a j‖ ^ 2 + ‖moment a k‖ ^ 2 ≤
      epsilon a * (epsilon a + ‖moment a (j - k)‖) := by
  have h := three_moments ha h0 hC j k
  simp only [moment, epsilon, norm_mul]
  norm_num
  nlinarith

theorem first_second_moment {a : Circle → ℝ} {C : ℝ}
    (ha : Measurable a) (h0 : ∀ x, 0 ≤ a x) (hC : ∀ x, a x ≤ C) (j : ℤ) :
    ‖moment a j‖ ^ 2 ≤
      (epsilon a / 2) * (epsilon a + ‖moment a (2 * j)‖) := by
  have h := three_moments_normalized ha h0 hC j (-j)
  have hn : ‖moment a (-j)‖ = ‖moment a j‖ := by
    simp [moment, coefficient_neg, norm_mul]
  have hi : j - -j = 2 * j := by ring
  rw [hn, hi] at h
  nlinarith

/-- A nonnegative density built directly from the actual curvature box.
For a phase-aligned body its total normalized mass is the seventh-harmonic
deficit. Positivity itself requires no phase choice. -/
def curvatureWeight (K : ConvexBody) (x : Circle) : ℝ :=
  OctagonalFourier.liftedCurvature K x * (fourier 7 x).re +
    |(fourier 7 x).re| / 2

theorem curvatureWeight_measurable (K : ConvexBody) :
    Measurable (curvatureWeight K) := by
  exact ((OctagonalFourier.liftedCurvature_measurable K).mul
    (Complex.continuous_re.measurable.comp (fourier 7).continuous.measurable)).add
      ((Complex.continuous_re.measurable.comp
        (fourier 7).continuous.measurable).abs.div_const 2)

theorem curvatureWeight_bounds (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) (x : Circle) :
    0 ≤ curvatureWeight K x ∧ curvatureWeight K x ≤ 1 := by
  have hr := OctagonalFourier.liftedCurvature_abs_le K hw x
  have hc : |(fourier 7 x).re| ≤ 1 := by
    exact (Complex.abs_re_le_norm _).trans_eq (_root_.Circle.norm_coe _)
  have hp : |OctagonalFourier.liftedCurvature K x * (fourier 7 x).re| ≤
      |(fourier 7 x).re| / 2 := by
    rw [abs_mul]
    nlinarith [mul_le_mul_of_nonneg_right hr (abs_nonneg (fourier 7 x).re)]
  have hp' := abs_le.mp hp
  unfold curvatureWeight
  constructor <;> linarith [hp'.1, hp'.2]

/-- An actual-body positive-moment constraint, with all measure and Gram
hypotheses discharged from constant width. -/
theorem actual_curvature_three_moments (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) (j k : ℤ) :
    ‖moment (curvatureWeight K) j‖ ^ 2 + ‖moment (curvatureWeight K) k‖ ^ 2 ≤
      epsilon (curvatureWeight K) *
        (epsilon (curvatureWeight K) + ‖moment (curvatureWeight K) (j - k)‖) :=
  three_moments_normalized (curvatureWeight_measurable K)
    (fun x => (curvatureWeight_bounds K hw x).1)
    (fun x => (curvatureWeight_bounds K hw x).2) j k

theorem actual_curvature_first_second_moment (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) :
    ‖moment (curvatureWeight K) 2‖ ^ 2 ≤
      (epsilon (curvatureWeight K) / 2) *
        (epsilon (curvatureWeight K) + ‖moment (curvatureWeight K) 4‖) := by
  simpa using first_second_moment (curvatureWeight_measurable K)
    (fun x => (curvatureWeight_bounds K hw x).1)
    (fun x => (curvatureWeight_bounds K hw x).2) (2 : ℤ)

end Linderholm.PositiveMoments
