module

public import Linderholm.JointHarmonicPolynomial
public import Linderholm.OctagonalFourier

@[expose] public section

/-!
# Actual seventh/ninth moments and the joint curvature bound

The finite character expansion is integrated against normalized Haar measure.
Its zero-frequency terms are evaluated exactly through degree fourteen.
This supplies the actual moment identities needed by the polynomial
majorant; no numerical quadrature or sampled trigonometric values occur.
-/

noncomputable section

set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Linderholm.JointHarmonicIntegration

open MeasureTheory AddCircle
open scoped BigOperators

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem character_norm (n : ℤ) (x : OctagonalFourier.Circle) : ‖fourier n x‖ = 1 := by
  rw [fourier_apply]
  exact _root_.Circle.norm_coe _

theorem character_integrable (n : ℤ) :
    Integrable (fun x : OctagonalFourier.Circle => fourier n x) haarAddCircle := by
  apply Integrable.of_bound (fourier n).continuous.aestronglyMeasurable 1
  exact Filter.Eventually.of_forall fun x => (character_norm n x).le

theorem integral_character (n : ℤ) :
    (∫ x : OctagonalFourier.Circle, fourier n x ∂haarAddCircle) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · simp [hn, fourier_zero]
  · rw [if_neg hn]
    exact integral_eq_zero_of_add_right_eq_neg
      (fourier_add_half_inv_index hn (show (0 : ℝ) < 2 * Real.pi by positivity))

theorem character_index_nat_mul (n : ℤ) (j : ℕ) (x : OctagonalFourier.Circle) :
    fourier (n * (j : ℤ)) x = fourier n x ^ j := by
  induction j with
  | zero => simp [fourier_zero]
  | succ j ih =>
      rw [Nat.cast_succ, mul_add, mul_one, fourier_add, ih, pow_succ]

def pair (n : ℤ) (a b : ℂ) (x : OctagonalFourier.Circle) : ℂ :=
  a * fourier n x + b * fourier (-n) x

def termCoefficient (N j : ℕ) (a b : ℂ) : ℂ :=
  (Nat.choose N j : ℂ) * a ^ j * b ^ (N - j)

def termFrequency (n : ℤ) (N j : ℕ) : ℤ := n * (2 * (j : ℤ) - N)

/-- The ordinary binomial theorem in the character algebra. -/
theorem pair_pow (n : ℤ) (a b : ℂ) (N : ℕ) (x : OctagonalFourier.Circle) :
    pair n a b x ^ N =
      ∑ j ∈ Finset.range (N + 1),
        termCoefficient N j a b * fourier (termFrequency n N j) x := by
  unfold pair
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro j hj
  have hjN : j ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  calc
    (a * fourier n x) ^ j * (b * fourier (-n) x) ^ (N - j) *
        (Nat.choose N j : ℂ) =
      termCoefficient N j a b *
        (fourier n x ^ j * fourier (-n) x ^ (N - j)) := by
          rw [mul_pow, mul_pow]
          unfold termCoefficient
          ring
    _ = termCoefficient N j a b *
        fourier (termFrequency n N j) x := by
      rw [← character_index_nat_mul, ← character_index_nat_mul, ← fourier_add]
      congr 2
      unfold termFrequency
      rw [Nat.cast_sub hjN]
      ring

def productIndexSet (i j : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range (i + 1) ×ˢ Finset.range (j + 1)

def productCoefficient (i j : ℕ) (a b c d : ℂ) (rs : ℕ × ℕ) : ℂ :=
  termCoefficient i rs.1 a b * termCoefficient j rs.2 c d

def productFrequency (i j : ℕ) (rs : ℕ × ℕ) : ℤ :=
  termFrequency 7 i rs.1 + termFrequency 9 j rs.2

theorem pair_product_expansion (i j : ℕ) (a b c d : ℂ) (x : OctagonalFourier.Circle) :
    pair 7 a b x ^ i * pair 9 c d x ^ j =
      ∑ rs ∈ productIndexSet i j,
        productCoefficient i j a b c d rs * fourier (productFrequency i j rs) x := by
  rw [pair_pow, pair_pow]
  unfold productIndexSet
  rw [Finset.sum_product, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [productCoefficient, productFrequency, fourier_add]
  ring

theorem character_sum_integrable {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (n : ι → ℤ) :
    Integrable (fun x : OctagonalFourier.Circle => ∑ i ∈ s, c i * fourier (n i) x) haarAddCircle :=
  integrable_finsetSum s (fun i _ => (character_integrable (n i)).const_mul (c i))

theorem integral_character_sum {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (n : ι → ℤ) :
    (∫ x : OctagonalFourier.Circle, (∑ i ∈ s, c i * fourier (n i) x) ∂haarAddCircle) =
      ∑ i ∈ s, c i * (if n i = 0 then 1 else 0) := by
  rw [integral_finsetSum s (fun i _ => (character_integrable (n i)).const_mul (c i))]
  simp_rw [integral_const_mul, integral_character]

def mixedMoment (i j : ℕ) (a b c d : ℂ) : ℂ :=
  ∑ rs ∈ productIndexSet i j,
    productCoefficient i j a b c d rs * (if productFrequency i j rs = 0 then 1 else 0)

theorem pair_product_integrable (i j : ℕ) (a b c d : ℂ) :
    Integrable (fun x : OctagonalFourier.Circle => pair 7 a b x ^ i * pair 9 c d x ^ j)
      haarAddCircle := by
  have he : (fun x : OctagonalFourier.Circle => pair 7 a b x ^ i * pair 9 c d x ^ j) =
      fun x => ∑ rs ∈ productIndexSet i j,
        productCoefficient i j a b c d rs * fourier (productFrequency i j rs) x :=
    funext (pair_product_expansion i j a b c d)
  rw [he]
  exact character_sum_integrable _ _ _

theorem integral_pair_product (i j : ℕ) (a b c d : ℂ) :
    (∫ x : OctagonalFourier.Circle, pair 7 a b x ^ i * pair 9 c d x ^ j ∂haarAddCircle) =
      mixedMoment i j a b c d := by
  simp_rw [pair_product_expansion]
  exact integral_character_sum _ _ _

def twoPairMoment (N : ℕ) (a b c d : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (N + 1), (Nat.choose N i : ℂ) * mixedMoment i (N - i) a b c d

theorem integral_two_pair_power (N : ℕ) (a b c d : ℂ) :
    (∫ x : OctagonalFourier.Circle, (pair 7 a b x + pair 9 c d x) ^ N ∂haarAddCircle) =
      twoPairMoment N a b c d := by
  simp_rw [add_pow]
  rw [integral_finsetSum]
  · simp_rw [integral_mul_const, integral_pair_product]
    unfold twoPairMoment
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro i hi
    exact (pair_product_integrable i (N - i) a b c d).mul_const _

/-- No nontrivial 7/9 resonance can occur through total degree fourteen. -/
theorem low_degree_nonresonance (i j r s : ℕ)
    (hij : i + j ≤ 14) (hr : r ≤ i) (hs : s ≤ j)
    (hzero : productFrequency i j (r, s) = 0) :
    2 * r = i ∧ 2 * s = j := by
  unfold productFrequency termFrequency at hzero
  omega

theorem norm_one_mul_star {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  have hn : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz]; norm_num
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply] at * <;>
    nlinarith

theorem norm_one_star_eq_inv {z : ℂ} (hz : ‖z‖ = 1) : star z = z⁻¹ := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  apply mul_left_cancel₀ hz0
  rw [norm_one_mul_star hz, mul_inv_cancel₀ hz0]

/-- The surviving zero-frequency terms give the exact independent moments.
The finite algebra includes both arbitrary phases; neither is fixed to zero. -/
theorem even_moment_algebra (k : Fin 8) (u w : ℝ) (z₇ z₉ : ℂ)
    (h₇ : ‖z₇‖ = 1) (h₉ : ‖z₉‖ = 1) :
    twoPairMoment (2 * k.val)
      ((u : ℂ) * z₇ / 2) ((u : ℂ) * star z₇ / 2)
      ((w : ℂ) * z₉ / 2) ((w : ℂ) * star z₉ / 2) =
      (JointHarmonic.independentMoment k.val (u ^ 2) (w ^ 2) : ℂ) := by
  have hz₇ : z₇ ≠ 0 := by intro h; simp [h] at h₇
  have hz₉ : z₉ ≠ 0 := by intro h; simp [h] at h₉
  rw [norm_one_star_eq_inv h₇, norm_one_star_eq_inv h₉]
  fin_cases k <;>
    norm_num [twoPairMoment, mixedMoment, productIndexSet,
      productCoefficient, productFrequency, termCoefficient, termFrequency,
      JointHarmonic.independentMoment, Finset.sum_product,
      Finset.sum_range_succ, Nat.choose] <;>
    push_cast <;> field_simp [hz₇, hz₉] <;> ring

def wave (u w : ℝ) (z₇ z₉ : ℂ) (x : OctagonalFourier.Circle) : ℝ :=
  u * (z₇ * fourier 7 x).re + w * (z₉ * fourier 9 x).re

theorem ofReal_re_half (z : ℂ) : ((z.re : ℝ) : ℂ) = (z + star z) / 2 := by
  apply Complex.ext <;> simp [Complex.div_re, Complex.div_im] <;> ring

theorem ofReal_wave (u w : ℝ) (z₇ z₉ : ℂ) (x : OctagonalFourier.Circle) :
    (wave u w z₇ z₉ x : ℂ) =
      pair 7 ((u : ℂ) * z₇ / 2) ((u : ℂ) * star z₇ / 2) x +
      pair 9 ((w : ℂ) * z₉ / 2) ((w : ℂ) * star z₉ / 2) x := by
  simp only [wave, Complex.ofReal_add, Complex.ofReal_mul, ofReal_re_half,
    star_mul, pair, fourier_neg, Complex.star_def]
  ring

theorem wave_even_moment (k : Fin 8) (u w : ℝ) (z₇ z₉ : ℂ)
    (h₇ : ‖z₇‖ = 1) (h₉ : ‖z₉‖ = 1) :
    (∫ x : OctagonalFourier.Circle, wave u w z₇ z₉ x ^ (2 * k.val) ∂haarAddCircle) =
      JointHarmonic.independentMoment k.val (u ^ 2) (w ^ 2) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [Complex.ofReal_pow, ofReal_wave]
  rw [integral_two_pair_power]
  exact even_moment_algebra k u w z₇ z₉ h₇ h₉

theorem wave_continuous (u w : ℝ) (z₇ z₉ : ℂ) :
    Continuous (wave u w z₇ z₉) := by
  unfold wave
  fun_prop

theorem wave_abs_le (u w : ℝ) (z₇ z₉ : ℂ)
    (h₇ : ‖z₇‖ = 1) (h₉ : ‖z₉‖ = 1) (x : OctagonalFourier.Circle) :
    |wave u w z₇ z₉ x| ≤ |u| + |w| := by
  have h7 : |(z₇ * fourier 7 x).re| ≤ 1 := by
    simpa only [norm_mul, h₇, character_norm, one_mul] using
      Complex.abs_re_le_norm (z₇ * fourier 7 x)
  have h9 : |(z₉ * fourier 9 x).re| ≤ 1 := by
    simpa only [norm_mul, h₉, character_norm, one_mul] using
      Complex.abs_re_le_norm (z₉ * fourier 9 x)
  calc
    _ ≤ |u * (z₇ * fourier 7 x).re| + |w * (z₉ * fourier 9 x).re| := abs_add_le _ _
    _ ≤ |u| * 1 + |w| * 1 := by
      simp only [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left h7 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left h9 (abs_nonneg _))
    _ = _ := by ring

theorem wave_power_integrable (N : ℕ) (u w : ℝ) (z₇ z₉ : ℂ)
    (h₇ : ‖z₇‖ = 1) (h₉ : ‖z₉‖ = 1) :
    Integrable (fun x : OctagonalFourier.Circle => wave u w z₇ z₉ x ^ N) haarAddCircle := by
  apply Integrable.of_bound ((wave_continuous u w z₇ z₉).pow N).aestronglyMeasurable
    ((|u| + |w|) ^ N)
  apply Filter.Eventually.of_forall
  intro x
  simpa only [Pi.pow_apply, Real.norm_eq_abs, abs_pow] using
    pow_le_pow_left₀ (abs_nonneg _) (wave_abs_le u w z₇ z₉ h₇ h₉ x) N

/-- The polynomial majorant is now instantiated with the actual 7/9 waves. -/
theorem wave_mean_abs_le (u w : ℝ) (z₇ z₉ : ℂ)
    (h₇ : ‖z₇‖ = 1) (h₉ : ‖z₉‖ = 1) (huw : u ^ 2 + w ^ 2 = 1) :
    (∫ x : OctagonalFourier.Circle, |wave u w z₇ z₉ x| ∂haarAddCircle) ≤
      JointHarmonic.amplitudeBound := by
  have hI (k : Fin 8) :
      Integrable (fun x : OctagonalFourier.Circle => (JointHarmonic.coefficient k : ℝ) *
        wave u w z₇ z₉ x ^ (2 * k.val)) haarAddCircle :=
    (wave_power_integrable (2 * k.val) u w z₇ z₉ h₇ h₉).const_mul _
  have hmajorant : (fun x : OctagonalFourier.Circle => JointHarmonic.majorant (wave u w z₇ z₉ x ^ 2)) =
      fun x => ∑ k : Fin 8, (JointHarmonic.coefficient k : ℝ) *
        wave u w z₇ z₉ x ^ (2 * k.val) := by
    funext x
    simp only [JointHarmonic.majorant, ← pow_mul]
  have hmajorantI : Integrable
      (fun x : OctagonalFourier.Circle => JointHarmonic.majorant (wave u w z₇ z₉ x ^ 2)) haarAddCircle := by
    rw [hmajorant]
    exact integrable_finsetSum _ (fun k _ => hI k)
  have habsI : Integrable (fun x : OctagonalFourier.Circle => |wave u w z₇ z₉ x|) haarAddCircle := by
    simpa only [pow_one, Real.norm_eq_abs] using
      (wave_power_integrable 1 u w z₇ z₉ h₇ h₉).norm
  have hle := integral_mono habsI hmajorantI
    (fun x => JointHarmonic.abs_le_majorant (wave u w z₇ z₉ x))
  rw [hmajorant, integral_finsetSum Finset.univ (fun k _ => hI k)] at hle
  simp_rw [integral_const_mul, wave_even_moment _ _ _ _ _ h₇ h₉] at hle
  rw [JointHarmonic.moment_contraction huw] at hle
  obtain ⟨hp, hpu⟩ := JointHarmonic.product_le_quarter (sq_nonneg u) (sq_nonneg w) huw
  exact hle.trans (JointHarmonic.cubic_le hp hpu)

/-! ## Duality with the actual Fourier coefficients -/

/-- A unit direction with a harmless value at the origin.  This avoids a
separate nonzero hypothesis on either Fourier coefficient. -/
def unitDirection (z : ℂ) : ℂ := if z = 0 then 1 else z / (‖z‖ : ℂ)

theorem unitDirection_norm (z : ℂ) : ‖unitDirection z‖ = 1 := by
  by_cases hz : z = 0
  · simp [unitDirection, hz]
  · simp only [unitDirection, if_neg hz, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)]
    exact div_self (norm_ne_zero_iff.mpr hz)

theorem unitDirection_alignment (z : ℂ) :
    star (unitDirection z) * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [unitDirection, hz]
  · have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have hs : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [unitDirection, if_neg hz]
    calc
      star (z / (‖z‖ : ℂ)) * z = (star z * z) / (‖z‖ : ℂ) := by
        simp [div_eq_mul_inv] <;> ring
      _ = ((‖z‖ ^ 2 : ℝ) : ℂ) / (‖z‖ : ℂ) := by rw [hs]
      _ = (‖z‖ : ℂ) := by push_cast; field_simp [hn]

theorem pairing_integrand (f : OctagonalFourier.Circle → ℝ) (n : ℤ) (z : ℂ) (x : OctagonalFourier.Circle) :
    (star z * (fourier (-n) x * (f x : ℂ))).re =
      f x * (z * fourier n x).re := by
  rw [fourier_neg]
  simp [Complex.mul_re, Complex.mul_im] <;> ring

theorem pairing_integrable (f : OctagonalFourier.Circle → ℝ)
    (hf : Integrable (fun x => (f x : ℂ)) haarAddCircle) (n : ℤ) (z : ℂ) :
    Integrable (fun x => f x * (z * fourier n x).re) haarAddCircle := by
  have hI : Integrable (fun x => star z * (fourier (-n) x * (f x : ℂ)))
      haarAddCircle := by
    simpa only [smul_eq_mul] using (hf.fourier_smul (-n)).const_mul (star z)
  simpa only [RCLike.re_eq_complex_re, pairing_integrand] using hI.re

/-- The sign and conjugation convention agrees with Mathlib's normalized
complex Fourier coefficient. -/
theorem integral_pairing (f : OctagonalFourier.Circle → ℝ)
    (hf : Integrable (fun x => (f x : ℂ)) haarAddCircle) (n : ℤ) (z : ℂ) :
    (∫ x : OctagonalFourier.Circle, f x * (z * fourier n x).re ∂haarAddCircle) =
      (star z * fourierCoeff (fun x => (f x : ℂ)) n).re := by
  have hI : Integrable (fun x => star z * (fourier (-n) x * (f x : ℂ)))
      haarAddCircle := by
    simpa only [smul_eq_mul] using (hf.fourier_smul (-n)).const_mul (star z)
  calc
    _ = ∫ x : OctagonalFourier.Circle, (star z * (fourier (-n) x * (f x : ℂ))).re
        ∂haarAddCircle := by simp only [pairing_integrand]
    _ = (∫ x : OctagonalFourier.Circle, star z * (fourier (-n) x * (f x : ℂ))
        ∂haarAddCircle).re := integral_re hI
    _ = _ := by rw [integral_const_mul]; rfl

theorem wave_pairing_expansion (f : OctagonalFourier.Circle → ℝ) (u w : ℝ) (z₇ z₉ : ℂ) :
    (fun x => f x * wave u w z₇ z₉ x) =
      fun x => u * (f x * (z₇ * fourier 7 x).re) +
        w * (f x * (z₉ * fourier 9 x).re) := by
  funext x
  unfold wave
  ring

theorem wave_pairing_integrable (f : OctagonalFourier.Circle → ℝ)
    (hf : Integrable (fun x => (f x : ℂ)) haarAddCircle)
    (u w : ℝ) (z₇ z₉ : ℂ) :
    Integrable (fun x => f x * wave u w z₇ z₉ x) haarAddCircle := by
  rw [wave_pairing_expansion]
  exact ((pairing_integrable f hf 7 z₇).const_mul u).add
    ((pairing_integrable f hf 9 z₉).const_mul w)

theorem integral_wave_pairing (f : OctagonalFourier.Circle → ℝ)
    (hf : Integrable (fun x => (f x : ℂ)) haarAddCircle)
    (u w : ℝ) (z₇ z₉ : ℂ) :
    (∫ x : OctagonalFourier.Circle, f x * wave u w z₇ z₉ x ∂haarAddCircle) =
      u * (star z₇ * fourierCoeff (fun x => (f x : ℂ)) 7).re +
      w * (star z₉ * fourierCoeff (fun x => (f x : ℂ)) 9).re := by
  rw [wave_pairing_expansion, integral_add
    ((pairing_integrable f hf 7 z₇).const_mul u)
    ((pairing_integrable f hf 9 z₉).const_mul w)]
  simp only [integral_const_mul, integral_pairing f hf]

/-- The joint seventh/ninth estimate holds for every bounded measurable
real function.  In particular its proof does not assume that a body has a
finite Fourier expansion. -/
theorem joint_energy_le_of_bound (f : OctagonalFourier.Circle → ℝ) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ (1 / 2 : ℝ)) :
    4 * ‖fourierCoeff (fun x => (f x : ℂ)) 7‖ ^ 2 +
      4 * ‖fourierCoeff (fun x => (f x : ℂ)) 9‖ ^ 2 ≤
      JointHarmonic.energyBound := by
  have hI : Integrable (fun x : OctagonalFourier.Circle => (f x : ℂ)) haarAddCircle := by
    apply Integrable.of_bound
      (Complex.continuous_ofReal.measurable.comp hf).aestronglyMeasurable (1 / 2)
    exact Filter.Eventually.of_forall fun x => by
      simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using hb x
  let A : ℂ := fourierCoeff (fun x => (f x : ℂ)) 7
  let B : ℂ := fourierCoeff (fun x => (f x : ℂ)) 9
  let t : ℝ := Real.sqrt (‖A‖ ^ 2 + ‖B‖ ^ 2)
  have ht₀ : 0 ≤ t := Real.sqrt_nonneg _
  have ht₂ : t ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  change 4 * ‖A‖ ^ 2 + 4 * ‖B‖ ^ 2 ≤ JointHarmonic.energyBound
  by_cases ht : t = 0
  · have he₀ : 0 ≤ JointHarmonic.energyBound := sq_nonneg _
    nlinarith [sq_nonneg ‖A‖, sq_nonneg ‖B‖]
  · let u : ℝ := ‖A‖ / t
    let w : ℝ := ‖B‖ / t
    have huw : u ^ 2 + w ^ 2 = 1 := by
      dsimp [u, w]
      field_simp [ht]
      nlinarith [ht₂]
    have h7 : ‖unitDirection A‖ = 1 := unitDirection_norm A
    have h9 : ‖unitDirection B‖ = 1 := unitDirection_norm B
    have hmean := wave_mean_abs_le u w (unitDirection A) (unitDirection B) h7 h9 huw
    have hpair := integral_wave_pairing f hI u w (unitDirection A) (unitDirection B)
    change (∫ x : OctagonalFourier.Circle, f x * wave u w (unitDirection A) (unitDirection B) x
      ∂haarAddCircle) = u * (star (unitDirection A) * A).re +
        w * (star (unitDirection B) * B).re at hpair
    rw [unitDirection_alignment, unitDirection_alignment] at hpair
    simp only [Complex.ofReal_re] at hpair
    have hsum : u * ‖A‖ + w * ‖B‖ = t := by
      dsimp [u, w]
      field_simp [ht]
      nlinarith [ht₂]
    rw [hsum] at hpair
    have hprod := wave_pairing_integrable f hI u w (unitDirection A) (unitDirection B)
    have habs : Integrable (fun x : OctagonalFourier.Circle =>
        |wave u w (unitDirection A) (unitDirection B) x|) haarAddCircle := by
      simpa only [pow_one, Real.norm_eq_abs] using
        (wave_power_integrable 1 u w (unitDirection A) (unitDirection B) h7 h9).norm
    have hpoint (x : OctagonalFourier.Circle) :
        2 * (f x * wave u w (unitDirection A) (unitDirection B) x) ≤
          |wave u w (unitDirection A) (unitDirection B) x| := by
      have hmul := mul_le_mul_of_nonneg_right (hb x)
        (abs_nonneg (wave u w (unitDirection A) (unitDirection B) x))
      have hab := le_abs_self (f x * wave u w (unitDirection A) (unitDirection B) x)
      rw [abs_mul] at hab
      nlinarith
    have hdual := integral_mono (hprod.const_mul 2) habs hpoint
    rw [integral_const_mul, hpair] at hdual
    have htB : 2 * t ≤ JointHarmonic.amplitudeBound := hdual.trans hmean
    have hsquare := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 * t by positivity) htB 2
    unfold JointHarmonic.energyBound
    nlinarith [ht₂]

/-- The manuscript's joint 7/9 constant for the actual measurable curvature
of every width-one convex body, in complex mean normalization. -/
theorem actual_curvature_joint_seven_nine (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) :
    4 * ‖curvatureComplexCoefficient K 1 7‖ ^ 2 +
      4 * ‖curvatureComplexCoefficient K 1 9‖ ^ 2 ≤
      JointHarmonic.energyBound := by
  have h := joint_energy_le_of_bound (OctagonalFourier.liftedCurvature K)
    (OctagonalFourier.liftedCurvature_measurable K)
    (OctagonalFourier.liftedCurvature_abs_le K hw)
  simpa only [OctagonalFourier.liftedCurvature_coefficient] using h

end Linderholm.JointHarmonicIntegration
