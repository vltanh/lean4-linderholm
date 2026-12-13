/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.FourierDeficit
public import Linderholm.PositiveMomentIdentification
public import Linderholm.NearCertificates

/-!
# A finite coefficient bound with a proved infinite Fourier tail

The actual area deficit is bounded by a finite list of actual curvature
coefficients and the full curvature-energy budget. Frequencies beyond the
cutoff are bounded by their first possible denominator. No frequency is
discarded and no finite-support hypothesis is made.

-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace Linderholm.FiniteEnergyCutoff

open RealFourier

def denominator (k : ℕ) : ℝ := ((2 * k + 3 : ℕ) : ℝ) ^ 2 - 1

theorem denominator_pos (k : ℕ) : 0 < denominator k := by
  unfold denominator
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem denominator_mono {k m : ℕ} (hkm : k ≤ m) : denominator k ≤ denominator m := by
  have h : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
  unfold denominator
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) m]

/-- General summable tail replacement, before any geometric instantiation. -/
theorem weighted_series_le {q : ℕ → ℝ} (hq : ∀ k, 0 ≤ q k)
    (hs : Summable q) (hw : Summable (fun k => q k / denominator k)) (m : ℕ) :
    (∑' k, q k / denominator k) ≤
      (∑' k, q k) / denominator m +
        ∑ k ∈ Finset.range m, (1 / denominator k - 1 / denominator m) * q k := by
  let correction (k : ℕ) : ℝ :=
    if k ∈ Finset.range m then (1 / denominator k - 1 / denominator m) * q k else 0
  have hc : HasSum correction
      (∑ k ∈ Finset.range m, (1 / denominator k - 1 / denominator m) * q k) := by
    have h : HasSum correction (∑ k ∈ Finset.range m, correction k) :=
      hasSum_sum_of_ne_finset_zero (s := Finset.range m)
      (f := correction) (by intro k hk; simp only [correction, if_neg hk])
    have he : (∑ k ∈ Finset.range m, correction k) =
        ∑ k ∈ Finset.range m, (1 / denominator k - 1 / denominator m) * q k := by
      apply Finset.sum_congr rfl
      intro k hk
      simp only [correction, if_pos hk]
    rw [he] at h
    exact h
  have hu : HasSum (fun k => (1 / denominator m) * q k + correction k)
      ((1 / denominator m) * (∑' k, q k) +
        ∑ k ∈ Finset.range m, (1 / denominator k - 1 / denominator m) * q k) :=
    (hs.hasSum.mul_left (1 / denominator m)).add hc
  have hp (k : ℕ) : q k / denominator k ≤ (1 / denominator m) * q k + correction k := by
    by_cases hk : k ∈ Finset.range m
    · simp only [correction, if_pos hk]
      ring_nf
      exact le_rfl
    · have hmk : m ≤ k := by simpa only [Finset.mem_range, not_lt] using hk
      have hd := denominator_mono hmk
      have hdiv : q k / denominator k ≤ q k / denominator m :=
        div_le_div_of_nonneg_left (hq k) (denominator_pos m) hd
      simpa only [correction, if_neg hk, add_zero, div_eq_mul_inv, one_mul, mul_comm] using hdiv
  have h := Summable.tsum_le_tsum hp hw hu.summable
  rw [hu.tsum_eq] at h
  simpa only [div_eq_mul_inv, one_mul, mul_comm] using h

theorem actual_cutoff_energy (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (m : ℕ) :
    areaDeficit K 1 ≤ Real.pi / (4 * denominator m) +
      (Real.pi / 2) * ∑ k ∈ Finset.range m,
        (1 / denominator k - 1 / denominator m) *
          coefficientEnergy (centeredCurvature K 1) (2 * k + 3) := by
  let q : ℕ → ℝ := fun k => coefficientEnergy (centeredCurvature K 1) (2 * k + 3)
  have h := weighted_series_le (q := q) (fun k => coefficientEnergy_nonneg _ _)
    (curvature_energy_hasSum K hw).summable (area_deficit_hasSum K hw).summable m
  have hbudget : (∑' k, q k) ≤ (1 / 2 : ℝ) := by
    simpa only [one_pow, q] using curvature_real_energy_le K hw
  have hdivide := div_le_div_of_nonneg_right hbudget (denominator_pos m).le
  have hbound : (∑' k, q k / denominator k) ≤ (1 / 2 : ℝ) / denominator m +
      ∑ k ∈ Finset.range m, (1 / denominator k - 1 / denominator m) * q k :=
    h.trans (add_le_add hdivide le_rfl)
  have hweighted := mul_le_mul_of_nonneg_left hbound
    (show 0 ≤ Real.pi / 2 by positivity)
  rw [area_deficit_eq_series K hw]
  change (Real.pi / 2) * (∑' k, q k / denominator k) ≤ _
  calc
    _ ≤ (Real.pi / 2) * ((1 / 2 : ℝ) / denominator m +
        ∑ k ∈ Finset.range m, (1 / denominator k - 1 / denominator m) * q k) := hweighted
    _ = _ := by dsimp [q]; ring

theorem coefficientEnergy_eq_harmonic_sq (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) (n : ℕ) :
    coefficientEnergy (centeredCurvature K 1) n =
      ‖PositiveMoments.curvatureHarmonic K (n : ℤ)‖ ^ 2 := by
  have h := complexCoefficient_nat_norm_sq (centeredCurvature_measurable K 1)
    (centeredCurvature_abs_le K hw) n
  unfold PositiveMoments.curvatureHarmonic
  rw [curvatureComplexCoefficient_eq, norm_mul, mul_pow]
  norm_num
  change ‖complexCoefficient (centeredCurvature K 1) (n : ℤ)‖ ^ 2 =
    coefficientEnergy (centeredCurvature K 1) n / 4 at h
  linarith

theorem correction_nonneg {k m : ℕ} (hkm : k < m) :
    0 ≤ 1 / denominator k - 1 / denominator m := by
  apply sub_nonneg.mpr
  exact one_div_le_one_div_of_le (denominator_pos k) (denominator_mono hkm.le)

/-- The finite amplitude interface used by the near-range calculation.
Only the finitely many individual bounds remain inputs to this theorem. -/
theorem actual_cutoff_amplitude (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (m : ℕ) (u : ℕ → ℝ)
    (hu : ∀ k ∈ Finset.range m,
      ‖PositiveMoments.curvatureHarmonic K ((2 * k + 3 : ℕ) : ℤ)‖ ≤ u (2 * k + 3)) :
    areaDeficit K 1 ≤ Real.pi / (4 * denominator m) +
      (Real.pi / 2) * ∑ k ∈ Finset.range m,
        (1 / denominator k - 1 / denominator m) * u (2 * k + 3) ^ 2 := by
  refine (actual_cutoff_energy K hw m).trans (add_le_add le_rfl ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro k hk
  rw [coefficientEnergy_eq_harmonic_sq K hw]
  exact mul_le_mul_of_nonneg_left
    (Analytic.square_monotone (norm_nonneg _) (hu k hk))
    (correction_nonneg (Finset.mem_range.mp hk))

theorem pi_le_near_upper : Real.pi ≤ Near.piUpper := by
  norm_num [Near.piUpper, Certificate.nearPiUpper]
  linarith [Real.pi_lt_d20]

/-- Replace pi in an expression all of whose displayed coefficients are
nonnegative. This does not involve the signed required-deficit expression. -/
theorem actual_cutoff_rational (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (m : ℕ) (u : ℕ → ℝ)
    (hu : ∀ k ∈ Finset.range m,
      ‖PositiveMoments.curvatureHarmonic K ((2 * k + 3 : ℕ) : ℤ)‖ ≤ u (2 * k + 3)) :
    areaDeficit K 1 ≤ Near.piUpper / (4 * denominator m) +
      (Near.piUpper / 2) * ∑ k ∈ Finset.range m,
        (1 / denominator k - 1 / denominator m) * u (2 * k + 3) ^ 2 := by
  have hsum : 0 ≤ ∑ k ∈ Finset.range m,
      (1 / denominator k - 1 / denominator m) * u (2 * k + 3) ^ 2 := by
    apply Finset.sum_nonneg
    intro k hk
    exact mul_nonneg (correction_nonneg (Finset.mem_range.mp hk)) (sq_nonneg _)
  have h₀ := div_le_div_of_nonneg_right pi_le_near_upper
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (denominator_pos m).le)
  have h₁ := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right pi_le_near_upper (by norm_num : (0 : ℝ) ≤ 2)) hsum
  exact (actual_cutoff_amplitude K hw m u hu).trans (add_le_add h₀ h₁)

/-- The source of the exact `Near.energyUpper` used by the rational endpoint
proof, with its complete infinite tail still accounted for. -/
theorem near_energy_upper (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {N : ℕ} (hN : N = 21 ∨ N = 37) (e t : ℝ)
    (hu : ∀ k ∈ Finset.range ((N - 3) / 2),
      ‖PositiveMoments.curvatureHarmonic K ((2 * k + 3 : ℕ) : ℤ)‖ ≤
        Near.realAmplitude (2 * k + 3) e t) :
    areaDeficit K 1 ≤ Near.energyUpper N e t := by
  have h := actual_cutoff_rational K hw ((N - 3) / 2)
    (fun n => Near.realAmplitude n e t) hu
  rcases hN with rfl | rfl
  all_goals
    simpa [Near.energyUpper, denominator] using h

end Linderholm.FiniteEnergyCutoff
