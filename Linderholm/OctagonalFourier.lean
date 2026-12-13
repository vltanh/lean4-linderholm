module

public import Linderholm.OctagonalProjection
public import Linderholm.ResidualTrig
public import Linderholm.CurvatureParseval

@[expose] public section

/-!
# The integrated octagonal projection, including all Fourier modes

The subgroup-projection multiplier and Parseval give the sharp energy
bound for the full residue class 1 modulo 8. For real curvature, taking
positive frequencies pairs the residue classes 1 and 7 modulo 8.
Mathlib's complex mean normalization gives the factor four in the sum.
-/

noncomputable section

namespace Linderholm.OctagonalFourier

open MeasureTheory AddCircle
open scoped BigOperators

abbrev Circle := AddCircle (2 * Real.pi)

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def step : Circle := ((Real.pi / 4 : ℝ) : Circle)

theorem character_add (n : ℤ) (x y : Circle) :
    fourier n (x + y) = fourier n x * fourier n y := by
  simp only [fourier_apply, zsmul_add, toCircle_add, _root_.Circle.coe_mul]

theorem character_nsmul (n : ℤ) (j : ℕ) (x : Circle) :
    fourier n (j • x) = fourier n x ^ j := by
  induction j with
  | zero => simp [fourier_eval_zero]
  | succ j ih =>
      rw [succ_nsmul, character_add, ih, pow_succ]

theorem character_neg_argument (n : ℤ) (x : Circle) :
    fourier (-n) (-x) = fourier n x := by
  simp only [fourier_apply, neg_smul, smul_neg, neg_neg]

/-- Haar translation gives the exact multiplier, with no differentiability
or pointwise Fourier-convergence hypothesis. -/
theorem coefficient_shift (f : Circle → ℂ) (n : ℤ) (t : Circle) :
    fourierCoeff (fun x => f (x + t)) n = fourier n t * fourierCoeff f n := by
  simp only [fourierCoeff, smul_eq_mul]
  calc
    (∫ x : Circle, fourier (-n) x * f (x + t) ∂haarAddCircle) =
        ∫ x : Circle, fourier (-n) (x - t) * f x ∂haarAddCircle := by
      rw [← integral_add_right_eq_self
        (fun x : Circle => fourier (-n) (x - t) * f x) t]
      simp
    _ = ∫ x : Circle,
        fourier n t * (fourier (-n) x * f x) ∂haarAddCircle := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        change fourier (-n) (x - t) * f x = fourier n t * (fourier (-n) x * f x)
        rw [sub_eq_add_neg, character_add, character_neg_argument]
        ring
    _ = _ := integral_const_mul _ _

theorem eight_step : (8 : ℤ) • step = 0 := by
  unfold step
  rw [← QuotientAddGroup.mk_zsmul]
  have h : (8 : ℤ) • (Real.pi / 4) = 2 * Real.pi := by
    simp only [zsmul_eq_mul]
    ring
  rw [h, AddCircle.coe_period]

theorem selected_character (m : ℤ) (j : ℕ) :
    fourier (8 * m + 1) (j • step) = fourier 1 (j • step) := by
  have hm : (8 * m + 1) • step = step := by
    rw [add_zsmul, one_zsmul, mul_comm (8 : ℤ) m, mul_zsmul, eight_step]
    simp
  have he : fourier (8 * m + 1) step = fourier 1 step := by
    simp only [fourier_apply, hm, one_zsmul]
  rw [character_nsmul, character_nsmul, he]

/-- The normalization is twice the usual complex one-class projection. -/
def projection (f : Circle → ℝ) (x : Circle) : ℂ :=
  (1 / 4 : ℂ) * ∑ j : Fin 8,
    fourier (-1) (j.val • step) * (f (x + j.val • step) : ℂ)

theorem projection_coefficient (f : Circle → ℝ)
    (hf : Integrable (fun x => (f x : ℂ)) haarAddCircle) (m : ℤ) :
    fourierCoeff (projection f) (8 * m + 1) =
      2 * fourierCoeff (fun x => (f x : ℂ)) (8 * m + 1) := by
  unfold projection
  rw [fourierCoeff.const_mul]
  have he : (fun x : Circle => ∑ j : Fin 8,
      fourier (-1) (j.val • step) * (f (x + j.val • step) : ℂ)) =
      ∑ j : Fin 8, fun x : Circle =>
        fourier (-1) (j.val • step) * (f (x + j.val • step) : ℂ) := by
    funext x
    rw [Finset.sum_apply]
  have hsum := fourierCoeff.sum Finset.univ
    (fun j : Fin 8 => fun x : Circle =>
      fourier (-1) (j.val • step) * (f (x + j.val • step) : ℂ))
    (fun j _ => (hf.comp_add_right (j.val • step)).const_mul _)
  have heval := congrFun hsum (8 * m + 1)
  simp only [Finset.sum_apply] at heval
  rw [he, heval]
  simp_rw [fourierCoeff.const_mul, coefficient_shift (fun x : Circle => (f x : ℂ)),
    selected_character, ← mul_assoc, ← fourier_add]
  norm_num [fourier_zero] <;> ring

def weightRe : Fin 8 → ℝ :=
  ![1, Real.sqrt 2 / 2, 0, -Real.sqrt 2 / 2,
    -1, -Real.sqrt 2 / 2, 0, Real.sqrt 2 / 2]
def weightIm : Fin 8 → ℝ :=
  ![0, -Real.sqrt 2 / 2, -1, -Real.sqrt 2 / 2,
    0, Real.sqrt 2 / 2, 1, Real.sqrt 2 / 2]

theorem step_character :
    fourier (-1) step = (⟨Real.sqrt 2 / 2, -Real.sqrt 2 / 2⟩ : ℂ) := by
  unfold step
  rw [fourier_coe_apply]
  simp only [Int.cast_neg, Int.cast_one]
  have he : (2 * (Real.pi : ℂ) * Complex.I * (-1) *
      ((Real.pi / 4 : ℝ) : ℂ) / ((2 * Real.pi : ℝ) : ℂ)) =
      ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I := by
    push_cast
    field_simp [Real.pi_ne_zero] <;> ring
  rw [he]
  apply Complex.ext <;>
    simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four] <;> ring

theorem weight_formula (j : Fin 8) :
    fourier (-1) (j.val • step) = (⟨weightRe j, weightIm j⟩ : ℂ) := by
  rw [character_nsmul, step_character]
  have h2 : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt (2 : ℝ) ^ 3 = 2 * Real.sqrt 2 := by
    calc
      _ = Real.sqrt 2 * (Real.sqrt 2 ^ 2) := by ring
      _ = _ := by rw [h2]; ring
  have h4 : Real.sqrt (2 : ℝ) ^ 4 = 4 := by
    calc
      _ = (Real.sqrt 2 ^ 2) ^ 2 := by ring
      _ = _ := by rw [h2]; norm_num
  have h5 : Real.sqrt (2 : ℝ) ^ 5 = 4 * Real.sqrt 2 := by
    calc
      _ = Real.sqrt 2 * (Real.sqrt 2 ^ 4) := by ring
      _ = _ := by rw [h4]; ring
  have h6 : Real.sqrt (2 : ℝ) ^ 6 = 8 := by
    calc
      _ = (Real.sqrt 2 ^ 2) ^ 3 := by ring
      _ = _ := by rw [h2]; norm_num
  have h7 : Real.sqrt (2 : ℝ) ^ 7 = 8 * Real.sqrt 2 := by
    calc
      _ = Real.sqrt 2 * (Real.sqrt 2 ^ 6) := by ring
      _ = _ := by rw [h6]; ring
  fin_cases j <;> apply Complex.ext <;>
    norm_num [weightRe, weightIm, pow_succ, Complex.mul_re, Complex.mul_im] <;>
    ring_nf <;> simp [h2, h3, h4, h5, h6, h7] <;> ring

theorem projection_coordinates (f : Circle → ℝ)
    (ha : ∀ x, f (x + (4 : ℕ) • step) = -f x) (x : Circle) :
    projection f x =
      (⟨Octagonal.projectionA (2 * f x) (2 * f (x + step))
          (2 * f (x + (3 : ℕ) • step)),
        -Octagonal.projectionB (2 * f (x + step))
          (2 * f (x + (2 : ℕ) • step))
          (2 * f (x + (3 : ℕ) • step))⟩ : ℂ) := by
  have hshift (j : ℕ) :
      f (x + (j + 4) • step) = -f (x + j • step) := by
    simpa only [add_nsmul, add_assoc] using ha (x + j • step)
  have h4 := hshift 0
  have h5 := hshift 1
  have h6 := hshift 2
  have h7 := hshift 3
  norm_num at h4 h5 h6 h7
  unfold projection
  simp_rw [weight_formula]
  apply Complex.ext <;>
    norm_num [Fin.sum_univ_succ, weightRe, weightIm,
      Complex.mul_re, Complex.mul_im, h4, h5, h6, h7,
      Octagonal.projectionA, Octagonal.projectionB] <;> ring

/-- The finite sharp cube estimate now controls the actual projected function. -/
theorem projection_sq_norm_le (f : Circle → ℝ)
    (ha : ∀ x, f (x + (4 : ℕ) • step) = -f x)
    (hb : ∀ x, |f x| ≤ (1 / 2 : ℝ)) (x : Circle) :
    ‖projection f x‖ ^ 2 ≤ (2 + Real.sqrt 2) / 8 := by
  have h2 (y : Circle) : |2 * f y| ≤ 1 := by
    rw [abs_mul]
    norm_num
    linarith [hb y]
  have he := Octagonal.projection_energy_le (h2 x) (h2 (x + step))
    (h2 (x + (2 : ℕ) • step)) (h2 (x + (3 : ℕ) • step))
  rw [projection_coordinates f ha x, Complex.sq_norm, Complex.normSq_apply]
  nlinarith

theorem projection_measurable (f : Circle → ℝ) (hf : Measurable f) :
    Measurable (projection f) := by
  unfold projection
  fun_prop

theorem projection_memLp (f : Circle → ℝ) (hf : Measurable f)
    (ha : ∀ x, f (x + (4 : ℕ) • step) = -f x)
    (hb : ∀ x, |f x| ≤ (1 / 2 : ℝ)) :
    MemLp (projection f) 2 haarAddCircle := by
  apply MemLp.of_bound (projection_measurable f hf).aestronglyMeasurable 1
  apply Filter.Eventually.of_forall
  intro x
  have he := projection_sq_norm_le f ha hb x
  have hs : Real.sqrt (2 : ℝ) ≤ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2 : ℝ)]
  nlinarith [norm_nonneg (projection f x)]

theorem projection_parseval (f : Circle → ℝ) (hf : Measurable f)
    (ha : ∀ x, f (x + (4 : ℕ) • step) = -f x)
    (hb : ∀ x, |f x| ≤ (1 / 2 : ℝ)) :
    HasSum (fun n : ℤ => ‖fourierCoeff (projection f) n‖ ^ 2)
      (∫ x : Circle, ‖projection f x‖ ^ 2 ∂haarAddCircle) := by
  let hLp := projection_memLp f hf ha hb
  let g := hLp.toLp (projection f)
  have h := hasSum_sq_fourierCoeff g
  have hcoe : (g : Circle → ℂ) =ᵐ[haarAddCircle] projection f := MemLp.coeFn_toLp hLp
  have hc := fourierCoeff_congr_ae hcoe
  have hi : (∫ x : Circle, ‖g x‖ ^ 2 ∂haarAddCircle) =
      ∫ x : Circle, ‖projection f x‖ ^ 2 ∂haarAddCircle := by
    apply integral_congr_ae
    filter_upwards [hcoe] with x hx
    rw [hx]
  rw [hc, hi] at h
  exact h

theorem projection_energy_le (f : Circle → ℝ) (hf : Measurable f)
    (ha : ∀ x, f (x + (4 : ℕ) • step) = -f x)
    (hb : ∀ x, |f x| ≤ (1 / 2 : ℝ)) :
    ∑' n : ℤ, ‖fourierCoeff (projection f) n‖ ^ 2 ≤
      (2 + Real.sqrt 2) / 8 := by
  rw [(projection_parseval f hf ha hb).tsum_eq]
  have hi : Integrable (fun x : Circle => ‖projection f x‖ ^ 2) haarAddCircle :=
    (memLp_two_iff_integrable_sq_norm
      (projection_measurable f hf).aestronglyMeasurable).mp
        (projection_memLp f hf ha hb)
  calc
    _ ≤ ∫ _x : Circle, (2 + Real.sqrt 2) / 8 ∂haarAddCircle :=
      integral_mono hi (integrable_const _) (projection_sq_norm_le f ha hb)
    _ = _ := by simp

/-- The full infinite residue-class estimate, with the real-amplitude
normalization already restored. No frequency cutoff occurs. -/
theorem residue_class_energy_le (f : Circle → ℝ) (hf : Measurable f)
    (ha : ∀ x, f (x + (4 : ℕ) • step) = -f x)
    (hb : ∀ x, |f x| ≤ (1 / 2 : ℝ)) :
    ∑' m : ℤ, 4 * ‖fourierCoeff (fun x => (f x : ℂ)) (8 * m + 1)‖ ^ 2 ≤
      (2 + Real.sqrt 2) / 8 := by
  have hI : Integrable (fun x : Circle => (f x : ℂ)) haarAddCircle := by
    apply Integrable.of_bound
      (Complex.continuous_ofReal.measurable.comp hf).aestronglyMeasurable (1 / 2)
    exact Filter.Eventually.of_forall fun x => by
      simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using hb x
  have hsum := (projection_parseval f hf ha hb).summable
  have hinj : Function.Injective (fun m : ℤ => 8 * m + 1) := by
    intro m n hmn
    change 8 * m + 1 = 8 * n + 1 at hmn
    omega
  have hcomp := hsum.comp_injective hinj
  have hle := hcomp.tsum_le_tsum_of_inj (fun m : ℤ => 8 * m + 1) hinj
    (fun n _ => sq_nonneg ‖fourierCoeff (projection f) n‖)
    (fun _ => le_rfl) hsum
  have he : ∀ m : ℤ,
      ‖fourierCoeff (projection f) (8 * m + 1)‖ ^ 2 =
        4 * ‖fourierCoeff (fun x => (f x : ℂ)) (8 * m + 1)‖ ^ 2 := by
    intro m
    rw [projection_coefficient f hI m, norm_mul, mul_pow]
    norm_num
  simpa only [Function.comp_apply, he] using
    hle.trans (projection_energy_le f hf ha hb)

/-! ## Antipodal symmetrization: no symmetry premise is needed in the bound -/

def oddPart (f : Circle → ℝ) (x : Circle) : ℝ :=
  (f x - f (x + (4 : ℕ) • step)) / 2

theorem eight_step_nat : (8 : ℕ) • step = 0 := by
  have h : ((8 : ℕ) : ℤ) • step = 0 := eight_step
  simpa only [natCast_zsmul] using h

theorem oddPart_antipodal (f : Circle → ℝ) (x : Circle) :
    oddPart f (x + (4 : ℕ) • step) = -oddPart f x := by
  have hx : (x + (4 : ℕ) • step) + (4 : ℕ) • step = x := by
    rw [add_assoc, ← add_nsmul]
    norm_num [eight_step_nat]
  simp only [oddPart, hx]
  ring

theorem oddPart_measurable (f : Circle → ℝ) (hf : Measurable f) :
    Measurable (oddPart f) := by
  unfold oddPart
  fun_prop

theorem oddPart_abs_le (f : Circle → ℝ)
    (hb : ∀ x, |f x| ≤ (1 / 2 : ℝ)) (x : Circle) :
    |oddPart f x| ≤ (1 / 2 : ℝ) := by
  have hs := abs_sub (f x) (f (x + (4 : ℕ) • step))
  unfold oddPart
  rw [abs_div]
  norm_num
  linarith [hb x, hb (x + (4 : ℕ) • step)]

theorem coefficient_sub (f g : Circle → ℂ)
    (hf : Integrable f haarAddCircle) (hg : Integrable g haarAddCircle) (n : ℤ) :
    fourierCoeff (fun x => f x - g x) n = fourierCoeff f n - fourierCoeff g n := by
  simp only [fourierCoeff, smul_eq_mul, mul_sub]
  exact integral_sub
    (by simpa only [smul_eq_mul] using hf.fourier_smul (-n))
    (by simpa only [smul_eq_mul] using hg.fourier_smul (-n))

theorem halfturn_character : fourier 1 ((4 : ℕ) • step) = (-1 : ℂ) := by
  have h : fourier (-1) ((4 : ℕ) • step) = (-1 : ℂ) := by
    have h := weight_formula (4 : Fin 8)
    apply Complex.ext
    · simpa [weightRe, weightIm] using congrArg Complex.re h
    · simpa [weightRe, weightIm] using congrArg Complex.im h
  rw [fourier_neg] at h
  change star (fourier 1 ((4 : ℕ) • step)) = (-1 : ℂ) at h
  have hc := congrArg star h
  simpa only [star_star, star_neg, star_one] using hc

/-- Odd-class coefficients are unchanged by antipodal symmetrization. -/
theorem oddPart_coefficient (f : Circle → ℝ)
    (hf : Integrable (fun x => (f x : ℂ)) haarAddCircle) (m : ℤ) :
    fourierCoeff (fun x => (oddPart f x : ℂ)) (8 * m + 1) =
      fourierCoeff (fun x => (f x : ℂ)) (8 * m + 1) := by
  have he : (fun x : Circle => (oddPart f x : ℂ)) =
      fun x => (1 / 2 : ℂ) *
        ((f x : ℂ) - (f (x + (4 : ℕ) • step) : ℂ)) := by
    funext x
    simp [oddPart, div_eq_mul_inv] <;> ring
  rw [he, fourierCoeff.const_mul,
    coefficient_sub _ _ hf (hf.comp_add_right ((4 : ℕ) • step)),
    coefficient_shift (fun x : Circle => (f x : ℂ)), selected_character, halfturn_character]
  ring

/-- This sharp infinite energy bound holds for every measurable bounded real
function; exceptional points of a curvature density cause no difficulty. -/
theorem residue_class_energy_le_of_bound (f : Circle → ℝ) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ (1 / 2 : ℝ)) :
    ∑' m : ℤ, 4 * ‖fourierCoeff (fun x => (f x : ℂ)) (8 * m + 1)‖ ^ 2 ≤
      (2 + Real.sqrt 2) / 8 := by
  have hI : Integrable (fun x : Circle => (f x : ℂ)) haarAddCircle := by
    apply Integrable.of_bound
      (Complex.continuous_ofReal.measurable.comp hf).aestronglyMeasurable (1 / 2)
    exact Filter.Eventually.of_forall fun x => by
      simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using hb x
  have h := residue_class_energy_le (oddPart f) (oddPart_measurable f hf)
    (oddPart_antipodal f) (oddPart_abs_le f hb)
  simpa only [oddPart_coefficient f hI] using h

/-! ## Actual arbitrary constant-width bodies -/

def liftedCurvature (K : ConvexBody) : Circle → ℝ :=
  AddCircle.liftIoc (2 * Real.pi) 0 (centeredCurvature K 1)

theorem liftedCurvature_measurable (K : ConvexBody) :
    Measurable (liftedCurvature K) := by
  exact (centeredCurvature_measurable K 1).comp
    (measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (2 * Real.pi) 0).measurable)

theorem liftedCurvature_abs_le (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) (x : Circle) :
    |liftedCurvature K x| ≤ (1 / 2 : ℝ) := by
  exact centeredCurvature_abs_le K hw
    (AddCircle.equivIoc (2 * Real.pi) 0 x : ℝ)

theorem liftedCurvature_coefficient (K : ConvexBody) (n : ℤ) :
    fourierCoeff (fun x => (liftedCurvature K x : ℂ)) n =
      curvatureComplexCoefficient K 1 n := by
  have he : (fun x : Circle => (liftedCurvature K x : ℂ)) =
      AddCircle.liftIoc (2 * Real.pi) 0 (complexCenteredCurvature K 1) := by
    rfl
  rw [he, fourierCoeff_liftIoc_eq]
  simp only [curvatureComplexCoefficient, zero_add]

/-- Lemma 4 for the actual measurable curvature of every width-one convex
body, in the exact complex indexing used by the Parseval development. -/
theorem actual_curvature_octagonal_energy (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) :
    ∑' m : ℤ, 4 * ‖curvatureComplexCoefficient K 1 (8 * m + 1)‖ ^ 2 ≤
      (2 + Real.sqrt 2) / 8 := by
  have h := residue_class_energy_le_of_bound (liftedCurvature K)
    (liftedCurvature_measurable K) (liftedCurvature_abs_le K hw)
  simpa only [liftedCurvature_coefficient] using h

end Linderholm.OctagonalFourier
