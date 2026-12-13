module

public import Linderholm.CurvaturePerturbationEnergy
public import Linderholm.SwitchMassIdentities

@[expose] public section

/-!
# The sharp Fourier energy estimate for a bounded primitive

Parseval and the exact telescoping odd resolvent sum prove
`E(P') <= (1/2) * integral(P^2) + integral(|P|)^2/(8*pi)`.
The proof needs no pointwise derivative of the primitive. In particular it
applies to primitives with the jumps produced by collapsing switch masses.
The derivative is represented by its genuine Fourier multiplier.

-/

noncomputable section

namespace Linderholm.FourierPrimitiveEnergy

open Set MeasureTheory Filter
open scoped BigOperators Topology
open RealFourier

def frequency (k : ℕ) : ℕ := 2 * k + 3

def denominator (k : ℕ) : ℝ := (2 * (k : ℝ) + 3) ^ 2 - 1

def harmonic (P : ℝ → ℝ) (n : ℤ) : ℂ := 2 * complexCoefficient P n

def square (P : ℝ → ℝ) (k : ℕ) : ℝ := ‖harmonic P (frequency k)‖ ^ 2

def derivativeEnergy (P : ℝ → ℝ) : ℝ :=
  (Real.pi / 2) * ∑' k : ℕ, (2 * (k : ℝ) + 3) ^ 2 * square P k / denominator k

def l1 (P : ℝ → ℝ) : ℝ := ∫ t in (0 : ℝ)..2 * Real.pi, |P t|

def l2Squared (P : ℝ → ℝ) : ℝ := ∫ t in (0 : ℝ)..2 * Real.pi, (P t) ^ 2

theorem denominator_pos (k : ℕ) : 0 < denominator k := by
  unfold denominator
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem reciprocal_identity (k : ℕ) :
    1 / denominator k = (1 / 4 : ℝ) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
  have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have hd := (denominator_pos k).ne'
  unfold denominator at hd ⊢
  field_simp [h1, h2, hd]
  <;> ring

theorem reciprocal_partial_sum (N : ℕ) :
    (∑ k ∈ Finset.range N, 1 / denominator k) =
      (1 / 4 : ℝ) * (1 - 1 / ((N : ℝ) + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, reciprocal_identity]
    push_cast
    ring

theorem reciprocal_hasSum : HasSum (fun k : ℕ => 1 / denominator k) (1 / 4 : ℝ) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg
    (fun k => div_nonneg zero_le_one (denominator_pos k).le)]
  simp_rw [reciprocal_partial_sum]
  convert (tendsto_const_nhds.sub
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).const_mul (1 / 4 : ℝ) using 1 <;> norm_num

theorem l1_nonneg (P : ℝ → ℝ) : 0 ≤ l1 P :=
  intervalIntegral.integral_nonneg (by positivity) (fun t _ => abs_nonneg _)

theorem harmonic_norm_le_l1 (P : ℝ → ℝ) (n : ℤ) :
    ‖harmonic P n‖ ≤ l1 P / Real.pi := by
  have hi := intervalIntegral.norm_integral_le_integral_norm
    (μ := volume) (f := fun t => kernel n t * (P t : ℂ)) (a := (0 : ℝ)) (b := 2 * Real.pi)
    (by positivity)
  have he : (∫ t in (0 : ℝ)..2 * Real.pi, ‖kernel n t * (P t : ℂ)‖) = l1 P := by
    unfold l1
    apply intervalIntegral.integral_congr
    intro t _
    simp [norm_mul, kernel_norm, Complex.norm_real, Real.norm_eq_abs]
  rw [he] at hi
  rw [SupportFourier.kernel_integral_eq, norm_mul] at hi
  have hπ : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    norm_num
  rw [hπ] at hi
  unfold harmonic
  rw [norm_mul]
  norm_num
  apply (le_div_iff₀ Real.pi_pos).mpr
  nlinarith

theorem squares_summable {P : ℝ → ℝ} {C : ℝ}
    (hP : Measurable P) (hC : ∀ t, |P t| ≤ C) : Summable (square P) := by
  have hinj : Function.Injective (fun k : ℕ => ((frequency k : ℕ) : ℤ)) := by
    intro i j hij
    change (((2 * i + 3 : ℕ) : ℤ)) = ((2 * j + 3 : ℕ) : ℤ) at hij
    omega
  have hs := (bounded_parseval hP hC).summable.comp_injective hinj
  convert hs.mul_left 4 using 1
  funext k
  norm_num [square, harmonic, norm_mul, mul_pow]

/-- Only positive odd modes are retained. The missing zero/even modes have
nonnegative energy and therefore improve the upper bound. -/
theorem square_sum_le_l2 {P : ℝ → ℝ} {C : ℝ}
    (hP : Measurable P) (hC : ∀ t, |P t| ≤ C) :
    (Real.pi / 2) * ∑' k : ℕ, square P k ≤ l2Squared P / 2 := by
  have hp := (bounded_parseval hP hC).nat_add_neg
  have hn : HasSum (fun n : ℕ => 2 * ‖complexCoefficient P (n : ℤ)‖ ^ 2)
      ((2 * Real.pi)⁻¹ * l2Squared P + ‖complexCoefficient P 0‖ ^ 2) := by
    convert hp using 1
    · funext n
      rw [complexCoefficient_neg_index, Complex.norm_conj]
      ring
    · rfl
  have hs := (hasSum_nat_add_iff' 1).mpr hn
  simp only [Finset.sum_range_one, Nat.cast_zero] at hs
  have hinj : Function.Injective (fun k : ℕ => 2 * k + 2) := by
    intro i j hij
    change 2 * i + 2 = 2 * j + 2 at hij
    omega
  have hsub := hs.summable.comp_injective hinj
  have hle := hsub.tsum_le_tsum_of_inj (fun k : ℕ => 2 * k + 2) hinj
    (fun n _ => by positivity) (fun _ => le_rfl) hs.summable
  rw [hs.tsum_eq] at hle
  have he : (fun k : ℕ => 2 * ‖complexCoefficient P (((2 * k + 2) + 1 : ℕ) : ℤ)‖ ^ 2) =
      fun k => square P k / 2 := by
    funext k
    rw [show 2 * k + 2 + 1 = 2 * k + 3 by omega]
    norm_num [square, harmonic, frequency, norm_mul, mul_pow]
    ring
  change (∑' k : ℕ, 2 * ‖complexCoefficient P (((2 * k + 2) + 1 : ℕ) : ℤ)‖ ^ 2) ≤ _ at hle
  rw [he, tsum_div_const] at hle
  have hmul := mul_le_mul_of_nonneg_left hle Real.pi_pos.le
  have hz := sq_nonneg ‖complexCoefficient P 0‖
  have hdrop := mul_nonneg Real.pi_pos.le hz
  field_simp [Real.pi_ne_zero] at hmul
  nlinarith

theorem weighted_squares_summable (P : ℝ → ℝ) :
    Summable (fun k : ℕ => square P k / denominator k) := by
  apply Summable.of_nonneg_of_le (fun k => div_nonneg (sq_nonneg _) (denominator_pos k).le)
    (fun k => ?_) (reciprocal_hasSum.summable.mul_left ((l1 P / Real.pi) ^ 2))
  have hn := harmonic_norm_le_l1 P (frequency k)
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hdiv := div_le_div_of_nonneg_right hs (denominator_pos k).le
  simpa only [square, div_eq_mul_inv, one_mul] using hdiv

theorem energy_le_l1_squared (P : ℝ → ℝ) :
    CurvaturePerturbationEnergy.energy P ≤ (l1 P) ^ 2 / (8 * Real.pi) := by
  have hle := (weighted_squares_summable P).tsum_le_tsum
    (g := fun k : ℕ => (l1 P / Real.pi) ^ 2 * (1 / denominator k))
    (fun k => by
      have hn := harmonic_norm_le_l1 P (frequency k)
      have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
      simpa only [square, div_eq_mul_inv, one_mul] using
        div_le_div_of_nonneg_right hs (denominator_pos k).le)
    (reciprocal_hasSum.summable.mul_left _)
  rw [tsum_mul_left, reciprocal_hasSum.tsum_eq] at hle
  have h := mul_le_mul_of_nonneg_left hle (show 0 ≤ Real.pi / 2 by positivity)
  change (Real.pi / 2) * (∑' k : ℕ, square P k / denominator k) ≤ _
  have he : (Real.pi / 2) * ((l1 P / Real.pi) ^ 2 * (1 / 4)) =
      (l1 P) ^ 2 / (8 * Real.pi) := by
    field_simp [Real.pi_ne_zero]
    <;> ring
  exact h.trans_eq he

theorem derivative_term_identity (P : ℝ → ℝ) (k : ℕ) :
    (2 * (k : ℝ) + 3) ^ 2 * square P k / denominator k =
      square P k + square P k / denominator k := by
  have hd := (denominator_pos k).ne'
  unfold denominator at *
  field_simp [hd]
  <;> ring

theorem derivative_terms_summable {P : ℝ → ℝ} {C : ℝ}
    (hP : Measurable P) (hC : ∀ t, |P t| ≤ C) :
    Summable (fun k : ℕ => (2 * (k : ℝ) + 3) ^ 2 * square P k / denominator k) := by
  simpa only [derivative_term_identity] using
    (squares_summable hP hC).add (weighted_squares_summable P)

/-- RP11 in the normalization used by the actual curvature energy. -/
theorem derivativeEnergy_le {P : ℝ → ℝ} {C : ℝ}
    (hP : Measurable P) (hC : ∀ t, |P t| ≤ C) :
    derivativeEnergy P ≤ l2Squared P / 2 + (l1 P) ^ 2 / (8 * Real.pi) := by
  have hsq := square_sum_le_l2 hP hC
  have hw := energy_le_l1_squared P
  unfold derivativeEnergy
  simp_rw [derivative_term_identity]
  rw [Summable.tsum_add (squares_summable hP hC) (weighted_squares_summable P), mul_add]
  change (Real.pi / 2) * (∑' k : ℕ, square P k) +
    CurvaturePerturbationEnergy.energy P ≤ _
  exact add_le_add hsq hw

end Linderholm.FourierPrimitiveEnergy
