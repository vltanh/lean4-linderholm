/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Exact polynomial majorant for the seventh/ninth moment estimate

An explicit factorization proves the square-root majorant for every real
argument.  This replaces the manuscript's Hermite-remainder argument by
finite algebra with a positive-coefficient quotient.  The moment contraction
and the final cubic bound are also proved symbolically.

The final integration lemma explicitly requires the eight moment identities;
it does not assert them for the actual trigonometric polynomial. The needed
nonresonance/integration proof is a separate obligation.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped BigOperators

namespace Linderholm.JointHarmonic

def coefficientNumerator : Fin 8 → ℤ :=
  ![134254333967500, 3751594780098475, -10768911819353312,
    23874491901298445, -31483910854480960, 23659697629806080,
    -9337554796953600, 1498471968079872]

def coefficient (k : Fin 8) : ℚ :=
  (coefficientNumerator k : ℚ) / 1328133142462500

def majorant (x : ℝ) : ℝ := ∑ k : Fin 8, (coefficient k : ℝ) * x ^ k.val

def positiveQuotient (y : ℝ) : ℝ :=
  650378458368 * y ^ 6 + 4119063569664 * y ^ 5 +
  10987243691360 * y ^ 4 + 15928148390896 * y ^ 3 +
  13399965170157 * y ^ 2 + 6319801334630 * y + 1342543339675

/-- The exact algebraic identity certifying the global majorant. -/
theorem majorant_factorization (y : ℝ) :
    majorant (y ^ 2) - y =
      (y - 1) ^ 2 * (3 * y - 2) ^ 2 * (4 * y - 5) ^ 2 * (4 * y - 1) ^ 2 *
        positiveQuotient y / 1328133142462500 := by
  norm_num [majorant, coefficient, coefficientNumerator, Fin.sum_univ_succ,
    positiveQuotient]
  <;> ring

theorem positiveQuotient_pos {y : ℝ} (hy : 0 ≤ y) : 0 < positiveQuotient y := by
  unfold positiveQuotient
  positivity

theorem abs_le_majorant (x : ℝ) : |x| ≤ majorant (x ^ 2) := by
  have he := majorant_factorization |x|
  rw [sq_abs] at he
  have hp := positiveQuotient_pos (abs_nonneg x)
  have hnonneg : 0 ≤
      (|x| - 1) ^ 2 * (3 * |x| - 2) ^ 2 * (4 * |x| - 5) ^ 2 *
        (4 * |x| - 1) ^ 2 * positiveQuotient |x| / 1328133142462500 := by
    positivity
  linarith

/-- Independent cosine moment; a,b are the squares of the two amplitudes. -/
def independentMoment (k : ℕ) (a b : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    ((Nat.choose (2 * k) (2 * j) * Nat.choose (2 * j) j *
        Nat.choose (2 * (k - j)) (k - j) : ℕ) : ℝ) /
      (4 : ℝ) ^ k * a ^ j * b ^ (k - j)

def cubic (p : ℝ) : ℝ :=
  (9685468955796480 * p ^ 3 - 3410159274487280 * p ^ 2 -
    948359510732254 * p + 4552417071303563) / 7083376759800000

def amplitudeBound : ℝ := 4552417071303563 / 7083376759800000

def energyBound : ℝ := amplitudeBound ^ 2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
/-- The weighted sum of the independent cosine moments equals the cubic. -/
theorem moment_contraction {a b : ℝ} (hab : a + b = 1) :
    (∑ k : Fin 8, (coefficient k : ℝ) * independentMoment k.val a b) = cubic (a * b) := by
  have hb : b = 1 - a := by linarith
  rw [hb]
  norm_num [coefficient, coefficientNumerator, independentMoment,
    Fin.sum_univ_succ, Finset.sum_range_succ, Nat.choose, cubic]
  <;> ring

/-- A one-line cubic comparison after p^3 <= p^2/4. No root search or
derivative estimate is needed. -/
theorem cubic_le {p : ℝ} (hp : 0 ≤ p) (hpu : p ≤ 1 / 4) :
    cubic p ≤ amplitudeBound := by
  have hs : p ^ 2 ≤ p / 4 := by
    have h := mul_nonneg hp (sub_nonneg.mpr hpu)
    nlinarith
  have hc : p ^ 3 ≤ p ^ 2 / 4 := by
    have h := mul_le_mul_of_nonneg_left hs hp
    nlinarith
  unfold cubic amplitudeBound
  nlinarith [sq_nonneg p]

theorem product_le_quarter {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : 0 ≤ a * b ∧ a * b ≤ 1 / 4 := by
  exact ⟨mul_nonneg ha hb, by nlinarith [sq_nonneg (a - b)]⟩

def mean (f : ℝ → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..2 * Real.pi, f t) / (2 * Real.pi)

theorem majorant_continuous : Continuous majorant := by
  unfold majorant
  fun_prop

theorem mean_majorant (f : ℝ → ℝ) (hf : Continuous f) :
    mean (fun t => majorant (f t ^ 2)) =
      ∑ k : Fin 8, (coefficient k : ℝ) * mean (fun t => f t ^ (2 * k.val)) := by
  unfold mean majorant
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul, ← pow_mul]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    ring
  · intro k _
    exact (continuous_const.mul ((hf.pow 2).pow k.val)).intervalIntegrable _ _

/-- Genuine integration of the global majorant, given exactly the eight
moment identities and no pre-assumed norm or energy bound. -/
theorem mean_abs_le_of_moments (f : ℝ → ℝ) (hf : Continuous f)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hmom : ∀ k : Fin 8, mean (fun t => f t ^ (2 * k.val)) =
      independentMoment k.val a b) :
    mean (fun t => |f t|) ≤ amplitudeBound := by
  have hm : mean (fun t => |f t|) ≤ mean (fun t => majorant (f t ^ 2)) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact intervalIntegral.integral_mono (by positivity)
      (hf.abs.intervalIntegrable _ _)
      ((majorant_continuous.comp (hf.pow 2)).intervalIntegrable _ _)
      (fun t => abs_le_majorant (f t))
  rw [mean_majorant f hf] at hm
  simp_rw [hmom] at hm
  rw [moment_contraction hab] at hm
  obtain ⟨hp, hpu⟩ := product_le_quarter ha hb hab
  exact hm.trans (cubic_le hp hpu)

end Linderholm.JointHarmonic
