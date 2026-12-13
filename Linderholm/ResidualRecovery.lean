module

public import Linderholm.ResidualTrig

@[expose] public section

/-!
# Integrating residual bounds and recovering from two sampled arrays

This uncompiled draft proves the norm estimates used after equation (B14).
The seven roots of unity, their cancellation, the sample normalization, and
the factor four in the reflected-array estimate are all derived here. The
spread is the global maximum minus the mean of all fourteen samples.

Connecting the actual support-family arrays to the integral Bloch kernels
still requires their Fourier representation. The results here do not assume
or assert that missing identification.
-/

noncomputable section

namespace Linderholm.ResidualRecovery

open MeasureTheory
open scoped BigOperators
open Linderholm.ResidualTrig

/-- An integrated residual bound, with no regularity restriction beyond the
integrability of its explicit scalar majorant. -/
theorem weighted_integral_norm_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (w q : X → ℝ) (R : X → ℂ) (a : ℝ)
    (hq : Integrable (fun x => |w x| * q x) μ)
    (hR : ∀ᵐ x ∂μ, ‖R x‖ ≤ a * q x) :
    ‖∫ x, (w x : ℂ) * R x ∂μ‖ ≤ a * ∫ x, |w x| * q x ∂μ := by
  have hmajor : ∀ᵐ x ∂μ,
      ‖(w x : ℂ) * R x‖ ≤ a * (|w x| * q x) := by
    filter_upwards [hR] with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      |w x| * ‖R x‖ ≤ |w x| * (a * q x) :=
        mul_le_mul_of_nonneg_left hx (abs_nonneg _)
      _ = a * (|w x| * q x) := by ring
  have h := norm_integral_le_of_norm_le (hq.const_mul a) hmajor
  simpa only [integral_const_mul] using h

theorem phase_norm (u : ℝ) : ‖phase u‖ = 1 := by
  have hs : ‖phase u‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [phase]
    nlinarith [Real.sin_sq_add_cos_sq u]
  nlinarith [norm_nonneg (phase u)]

/-- Six nonconstant frequencies of a seven-point real array. -/
def sampleAngle (k : Fin 6) : ℝ :=
  ((k.val + 1 : ℕ) : ℝ) * (2 * Real.pi) / 7

def sampleRoot (k : Fin 6) : ℂ := phase (sampleAngle k)

theorem sampleAngle_pos (k : Fin 6) : 0 < sampleAngle k := by
  unfold sampleAngle
  positivity

theorem sampleAngle_lt_two_pi (k : Fin 6) : sampleAngle k < 2 * Real.pi := by
  have hk : (((k.val + 1 : ℕ) : ℝ)) ≤ 6 := by exact_mod_cast Nat.succ_le_of_lt k.isLt
  have hprod := mul_le_mul_of_nonneg_right hk
    (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
  unfold sampleAngle
  linarith [Real.pi_pos]

theorem sampleRoot_ne_one (k : Fin 6) : sampleRoot k ≠ 1 := by
  intro h
  have hc := congrArg Complex.re h
  change Real.cos (sampleAngle k) = 1 at hc
  have hz := (Real.cos_eq_one_iff_of_lt_of_lt
    (show -(2 * Real.pi) < sampleAngle k by
      linarith [sampleAngle_pos k, Real.pi_pos])
    (sampleAngle_lt_two_pi k)).mp hc
  linarith [sampleAngle_pos k]

theorem sampleRoot_pow_seven (k : Fin 6) : sampleRoot k ^ 7 = 1 := by
  unfold sampleRoot
  rw [← phase_nat_mul]
  have ha : (7 : ℝ) * sampleAngle k =
      ((k.val + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
    unfold sampleAngle
    ring
  rw [ha]
  apply Complex.ext
  · simp [phase, Real.cos_nat_mul_two_pi]
  · simpa [phase] using Real.sin_add_nat_mul_two_pi 0 (k.val + 1)

theorem sampleRoot_norm (k : Fin 6) : ‖sampleRoot k‖ = 1 :=
  phase_norm _

/-- Cancellation is proved algebraically from the actual seventh root. -/
theorem sampleRoot_sum (k : Fin 6) :
    (∑ j : Fin 7, sampleRoot k ^ j.val) = 0 := by
  have hpoly : (sampleRoot k - 1) *
      (∑ j : Fin 7, sampleRoot k ^ j.val) = sampleRoot k ^ 7 - 1 := by
    norm_num [Fin.sum_univ_succ]
    ring
  have hzero : (sampleRoot k - 1) *
      (∑ j : Fin 7, sampleRoot k ^ j.val) = 0 := by
    rw [hpoly, sampleRoot_pow_seven]
    ring
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr (sampleRoot_ne_one k))

def sampleMean (g : Fin 7 → ℝ) : ℝ := (∑ j, g j) / 7

/-- Normalized real Fourier amplitude, represented by its complex coefficient. -/
def sampleCoefficient (k : Fin 6) (g : Fin 7 → ℝ) : ℂ :=
  ((2 / 7 : ℝ) : ℂ) * ∑ j, (g j : ℂ) * sampleRoot k ^ j.val

theorem sampleMean_le {g : Fin 7 → ℝ} {M : ℝ} (hg : ∀ j, g j ≤ M) :
    sampleMean g ≤ M := by
  have hsum : (∑ j, g j) ≤ ∑ _j : Fin 7, M :=
    Finset.sum_le_sum (fun j _ => hg j)
  norm_num at hsum
  unfold sampleMean
  linarith

/-- A nonconstant seven-point amplitude is bounded by twice the mean deficit.
There is no assumption about the signs of the original samples. -/
theorem sampleCoefficient_norm_le (k : Fin 6) (g : Fin 7 → ℝ) (M : ℝ)
    (hg : ∀ j, g j ≤ M) :
    ‖sampleCoefficient k g‖ ≤ 2 * (M - sampleMean g) := by
  have hshift :
      (∑ j : Fin 7, ((M - g j : ℝ) : ℂ) * sampleRoot k ^ j.val) =
        -(∑ j : Fin 7, (g j : ℂ) * sampleRoot k ^ j.val) := by
    simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, sampleRoot_sum, mul_zero, zero_sub]
  have hnorm :
      ‖∑ j : Fin 7, (g j : ℂ) * sampleRoot k ^ j.val‖ ≤
        7 * M - ∑ j : Fin 7, g j := by
    calc
      _ = ‖∑ j : Fin 7, ((M - g j : ℝ) : ℂ) * sampleRoot k ^ j.val‖ := by
        rw [hshift, norm_neg]
      _ ≤ ∑ j : Fin 7, ‖((M - g j : ℝ) : ℂ) * sampleRoot k ^ j.val‖ :=
        norm_sum_le _ _
      _ = ∑ j : Fin 7, (M - g j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (hg j)), norm_pow,
          sampleRoot_norm, one_pow, mul_one]
      _ = 7 * M - ∑ j : Fin 7, g j := by
        simp [Finset.sum_sub_distrib]
  unfold sampleCoefficient
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  norm_num
  have h := mul_le_mul_of_nonneg_left hnorm (show (0 : ℝ) ≤ 2 / 7 by norm_num)
  dsimp [sampleMean]
  nlinarith

/-- The complex mixes in the manuscript all have real part one half. -/
def symmetricMix (b : ℝ) : ℂ := ⟨1 / 2, b⟩

theorem symmetricMix_norm_complement (b : ℝ) :
    ‖1 - symmetricMix b‖ = ‖symmetricMix b‖ := by
  have hs : ‖1 - symmetricMix b‖ ^ 2 = ‖symmetricMix b‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm]
    norm_num [Complex.normSq_apply, symmetricMix] <;> ring
  nlinarith [norm_nonneg (1 - symmetricMix b), norm_nonneg (symmetricMix b)]

/-- Global spread: the maximum over both orientation families minus the
mean of the fourteen active samples. -/
def globalSpread (M : ℝ) (gplus gminus : Fin 7 → ℝ) : ℝ :=
  M - (sampleMean gplus + sampleMean gminus) / 2

theorem globalSpread_nonneg {M : ℝ} {gplus gminus : Fin 7 → ℝ}
    (hp : ∀ j, gplus j ≤ M) (hm : ∀ j, gminus j ≤ M) :
    0 ≤ globalSpread M gplus gminus := by
  have h₁ := sampleMean_le hp
  have h₂ := sampleMean_le hm
  unfold globalSpread
  linarith

/-- The factor four is derived from the two actual sample arrays. -/
theorem reflected_correction_norm_le
    (kp km : Fin 6) (gp gm : Fin 7 → ℝ) (M b : ℝ)
    (Ap Am : ℂ) (hA : ‖Ap‖ = ‖Am‖)
    (hp : ∀ j, gp j ≤ M) (hm : ∀ j, gm j ≤ M) :
    ‖symmetricMix b * sampleCoefficient kp gp / Ap +
      (1 - symmetricMix b) * sampleCoefficient km gm / Am‖ ≤
      (4 * ‖symmetricMix b‖ / ‖Ap‖) * globalSpread M gp gm := by
  have hcp := sampleCoefficient_norm_le kp gp M hp
  have hcm := sampleCoefficient_norm_le km gm M hm
  calc
    _ ≤ ‖symmetricMix b * sampleCoefficient kp gp / Ap‖ +
        ‖(1 - symmetricMix b) * sampleCoefficient km gm / Am‖ := norm_add_le _ _
    _ = ‖symmetricMix b‖ * ‖sampleCoefficient kp gp‖ / ‖Ap‖ +
        ‖symmetricMix b‖ * ‖sampleCoefficient km gm‖ / ‖Ap‖ := by
      rw [norm_div, norm_div, norm_mul, norm_mul,
        symmetricMix_norm_complement, ← hA]
    _ ≤ ‖symmetricMix b‖ * (2 * (M - sampleMean gp)) / ‖Ap‖ +
        ‖symmetricMix b‖ * (2 * (M - sampleMean gm)) / ‖Ap‖ := by
      exact add_le_add
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcp (norm_nonneg _)) (norm_nonneg _))
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcm (norm_nonneg _)) (norm_nonneg _))
    _ = _ := by unfold globalSpread; ring

/-- Combining a genuine integrated interpolation error with the sample
estimate gives the recovery inequality, without choosing a sampled maximum. -/
theorem recovery_from_reflected_arrays
    (kp km : Fin 6) (gp gm : Fin 7 → ℝ) (M b a ε : ℝ)
    (r Ap Am : ℂ) (hA : ‖Ap‖ = ‖Am‖)
    (hp : ∀ j, gp j ≤ M) (hm : ∀ j, gm j ≤ M)
    (herr : ‖r - (symmetricMix b * sampleCoefficient kp gp / Ap +
      (1 - symmetricMix b) * sampleCoefficient km gm / Am)‖ ≤ a * ε) :
    ‖r‖ ≤ a * ε +
      (4 * ‖symmetricMix b‖ / ‖Ap‖) * globalSpread M gp gm := by
  let q := symmetricMix b * sampleCoefficient kp gp / Ap +
    (1 - symmetricMix b) * sampleCoefficient km gm / Am
  have hq := reflected_correction_norm_le kp km gp gm M b Ap Am hA hp hm
  calc
    ‖r‖ = ‖(r - q) + q‖ := by rw [sub_add_cancel]
    _ ≤ ‖r - q‖ + ‖q‖ := norm_add_le _ _
    _ ≤ a * ε +
        (4 * ‖symmetricMix b‖ / ‖Ap‖) * globalSpread M gp gm :=
      add_le_add herr hq

end Linderholm.ResidualRecovery
