/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.BlochGreen
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Exact alias-potential bounds for the switch masses

The alias energies are the values of the already identified Bloch Green
series at zero. Rational interval evaluation supplies the strict numerical
bounds for the third, fifth and seventh classes. The derivative estimates
hold on every cell and are extended across the actual derivative jumps by
one-sided differentiation and the mean-value inequality.
-/

@[expose] public section
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0

open Set MeasureTheory Filter
open scoped Topology

namespace Linderholm.SwitchPotential

open BlochGreen IntervalCertificate ResidualCoefficients
open ResidualTrig (phase)

def mode : Fin 3 → ℕ := ![3, 5, 7]
def derivativeBound : Fin 3 → ℚ := ![21 / 50, 27 / 100, 6 / 25]
def energyBound : Fin 3 → ℚ := ![113 / 500, 101 / 1000, 41 / 1000]
def pExpr : Expr := Expr.var 0 / 7
def aExpr (n : ℕ) : Expr := pExpr * (qExpr.powExpr 2).im / (2 * gapExpr n)
def bExpr (n : ℕ) : Expr := pExpr * (qExpr.powExpr (2 * n)).im / (2 * gapExpr n)
def derivativeSqExpr (n : ℕ) : Expr :=
  aExpr n * aExpr n + (pExpr / 2) * (pExpr / 2) + bExpr n * bExpr n
def energyExpr (j : Fin 3) : Expr :=
  Expr.var 0 / Expr.const (if j = 2 then 4 else 2) * aExpr (mode j)

theorem pExpr_value (z : ℝ) : Expr.value (inputValues z) pExpr = heptagonP := by
  norm_num [pExpr, Expr.value, inputValues, heptagonP]

theorem power_imag_value (z : ℝ) (n : ℕ) :
    Expr.value (inputValues z) (qExpr.powExpr (2 * n)).im = Real.sin ((n : ℝ) * heptagonP) := by
  have h := congrArg Complex.im (qPower_value z (2 * n))
  change Expr.value (inputValues z) (qExpr.powExpr (2 * n)).im =
    Real.sin (((2 * n : ℕ) : ℝ) * heptagonL) at h
  convert h using 1
  congr 1
  unfold heptagonP heptagonL
  push_cast
  ring

theorem aExpr_value (z : ℝ) (n : ℕ) : Expr.value (inputValues z) (aExpr n) = greenA n := by
  have h := power_imag_value z 1
  norm_num only [Nat.mul_one, Nat.cast_one, one_mul] at h
  simp only [aExpr, Expr.value_div, Expr.value_mul, Expr.value_nat, pExpr_value,
    gapExpr_value, h, greenA, Nat.cast_ofNat]
  norm_num [Expr.value]

theorem bExpr_value (z : ℝ) (n : ℕ) : Expr.value (inputValues z) (bExpr n) = (greenB n).im := by
  simp only [bExpr, Expr.value_div, Expr.value_mul, Expr.value_nat, pExpr_value,
    gapExpr_value, power_imag_value, greenB, Nat.cast_ofNat]
  norm_num [Expr.value]

theorem derivativeSqExpr_value (z : ℝ) (n : ℕ) :
    Expr.value (inputValues z) (derivativeSqExpr n) = (greenA n) ^ 2 + ‖greenB n‖ ^ 2 := by
  simp only [derivativeSqExpr, Expr.value_add, Expr.value_mul, Expr.value_div,
    Expr.value_nat, aExpr_value, bExpr_value, pExpr_value, Nat.cast_ofNat]
  rw [← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, greenB]
  norm_num [Expr.value]
  ring

theorem energyExpr_value (z : ℝ) (j : Fin 3) :
    Expr.value (inputValues z) (energyExpr j) =
      (Real.pi / (if j = 2 then 4 else 2)) * greenA (mode j) := by
  rw [energyExpr, Expr.value_mul, aExpr_value]
  fin_cases j <;> norm_num [Expr.value_div, Expr.value, inputValues]

theorem data_checks : ∀ j : Fin 3,
    Expr.safe inputBoxes (gapExpr (mode j)) = true ∧
    0 < (Expr.bounds inputBoxes (gapExpr (mode j))).lower ∧
    Expr.safe inputBoxes (derivativeSqExpr (mode j)) = true ∧
    (Expr.bounds inputBoxes (derivativeSqExpr (mode j))).upper < derivativeBound j ^ 2 ∧
    Expr.safe inputBoxes (energyExpr j) = true ∧
    (Expr.bounds inputBoxes (energyExpr j)).upper < energyBound j := by decide +kernel

theorem mode_gap_pos (j : Fin 3) : 0 < gap (mode j) := by
  obtain ⟨z, hz, _⟩ := existsUnique_rootSpecification
  have h := Expr.bounds_sound inputBoxes (inputValues z) (input_values_contained hz)
    (gapExpr (mode j)) (data_checks j).1
  rw [gapExpr_value] at h
  exact lt_of_lt_of_le (by exact_mod_cast (data_checks j).2.1) h.1

theorem derivative_energy_bound (j : Fin 3) :
    (greenA (mode j)) ^ 2 + ‖greenB (mode j)‖ ^ 2 < (derivativeBound j : ℝ) ^ 2 := by
  obtain ⟨z, hz, _⟩ := existsUnique_rootSpecification
  have h := Expr.bounds_sound inputBoxes (inputValues z) (input_values_contained hz)
    (derivativeSqExpr (mode j)) (data_checks j).2.2.1
  rw [derivativeSqExpr_value] at h
  exact lt_of_le_of_lt h.2 (by exact_mod_cast (data_checks j).2.2.2.1)

theorem alias_energy_bound (j : Fin 3) :
    (Real.pi / (if j = 2 then 4 else 2)) * greenA (mode j) < (energyBound j : ℝ) := by
  obtain ⟨z, hz, _⟩ := existsUnique_rootSpecification
  have h := Expr.bounds_sound inputBoxes (inputValues z) (input_values_contained hz)
    (energyExpr j) (data_checks j).2.2.2.2.1
  rw [energyExpr_value] at h
  exact lt_of_le_of_lt h.2 (by exact_mod_cast (data_checks j).2.2.2.2.2)

theorem cell_energy (n : ℕ) (x : ℝ) :
    ‖cell n x‖ ^ 2 + ‖cellDerivative n x‖ ^ 2 = (greenA n) ^ 2 + ‖greenB n‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, cell, cellDerivative,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, add_zero,
    sub_zero, neg_zero]
  have h := congrArg (fun y : ℝ => ((greenA n) ^ 2 + (greenB n).re ^ 2 + (greenB n).im ^ 2) * y)
    (Real.cos_sq_add_sin_sq x)
  nlinarith only [h]

theorem cellDerivative_bound (j : Fin 3) (x : ℝ) :
    ‖cellDerivative (mode j) x‖ < (derivativeBound j : ℝ) := by
  have h := derivative_energy_bound j
  have he := cell_energy (mode j) x
  have hc : 0 < (derivativeBound j : ℝ) := by fin_cases j <;> norm_num [derivativeBound]
  nlinarith [sq_nonneg ‖cell (mode j) x‖, norm_nonneg (cellDerivative (mode j) x)]

theorem norm_phase (t : ℝ) : ‖phase t‖ = 1 := by
  have h : ‖phase t‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    simpa only [phase, Complex.normSq_apply, pow_two] using Real.cos_sq_add_sin_sq t
  nlinarith [norm_nonneg (phase t)]

def cellIndex (x : ℝ) : ℤ := ⌊x / heptagonP⌋
def cellCoordinate (x : ℝ) : ℝ := x - (cellIndex x : ℝ) * heptagonP

theorem cellCoordinate_mem (x : ℝ) : cellCoordinate x ∈ Ico 0 heptagonP := by
  have hp : 0 < heptagonP := by unfold heptagonP; positivity
  have hlo := (le_div_iff₀ hp).mp (Int.floor_le (x / heptagonP))
  have hhi := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (x / heptagonP))
  unfold cellCoordinate cellIndex
  constructor <;> nlinarith

def rightDerivative (n : ℕ) (x : ℝ) : ℂ :=
  phase ((n : ℝ) * (cellIndex x : ℝ) * heptagonP) * cellDerivative n (cellCoordinate x)

theorem green_right_derivative (n : ℕ) (hn : gap n ≠ 0) (x : ℝ) :
    HasDerivWithinAt (green n hn) (rightDerivative n x) (Ici x) x := by
  let j := cellIndex x
  let r := (j : ℝ) * heptagonP
  have hx := cellCoordinate_mem x
  have hxr : x < r + heptagonP := by dsimp [r, j, cellCoordinate] at *; linarith [hx.2]
  have heq (y : ℝ) (hy : y ∈ Icc x (r + heptagonP)) :
      green n hn y = phase ((n : ℝ) * (j : ℝ) * heptagonP) * cell n (y - r) := by
    have hc : y - r ∈ Icc 0 heptagonP := by
      have hlow : r ≤ x := by
        have hc := hx.1
        change 0 ≤ x - r at hc
        linarith
      constructor <;> linarith [hy.1, hy.2]
    have hs := green_add_int_period n hn (y - r) j
    have hy' : y - r + (j : ℝ) * heptagonP = y := by dsimp [r]; ring
    rw [hy', green_eq_cell n hn hc] at hs
    exact hs
  have hd := ((cell_hasDerivAt n (x - r)).scomp x ((hasDerivAt_id x).sub_const r)).const_mul
    (phase ((n : ℝ) * (j : ℝ) * heptagonP))
  have hh : (green n hn) =ᶠ[𝓝[Ici x] x]
      (fun y => phase ((n : ℝ) * (j : ℝ) * heptagonP) * cell n (y - r)) := by
    filter_upwards [Icc_mem_nhdsGE hxr] with y hy
    exact heq y hy
  have h := hd.hasDerivWithinAt.congr_of_eventuallyEq hh (heq x ⟨le_rfl, hxr.le⟩)
  simpa only [rightDerivative, cellCoordinate, j, r, one_smul] using h

theorem green_lipschitz_of_cell_bound (n : ℕ) (hn : gap n ≠ 0) {C : NNReal}
    (hC : ∀ x, ‖cellDerivative n x‖ ≤ C) : LipschitzWith C (green n hn) := by
  have hbound (x : ℝ) : ‖rightDerivative n x‖ ≤ C := by
    rw [rightDerivative, norm_mul, norm_phase, one_mul]
    exact hC _
  apply LipschitzWith.of_dist_le_mul
  intro x y
  wlog hxy : x ≤ y generalizing x y
  · simpa only [dist_comm] using this y x (le_of_not_ge hxy)
  have h := norm_image_sub_le_of_norm_deriv_right_le_segment
    (green_continuous n hn).continuousOn
    (fun t _ => green_right_derivative n hn t) (fun t _ => hbound t) y ⟨hxy, le_rfl⟩
  rw [dist_eq_norm, norm_sub_rev (green n hn x) (green n hn y), Real.dist_eq,
    abs_of_nonpos (sub_nonpos.mpr hxy)]
  convert h using 1 <;> ring

theorem green_lipschitz (j : Fin 3) :
    LipschitzWith (Real.toNNReal (derivativeBound j : ℝ))
      (green (mode j) (mode_gap_pos j).ne') := by
  apply green_lipschitz_of_cell_bound
  intro x
  rw [Real.toNNReal_of_nonneg (by fin_cases j <;> norm_num [derivativeBound])]
  exact (cellDerivative_bound j x).le

theorem alias_reciprocals_hasSum (j : Fin 3) :
    HasSum (fun k : ℤ => 1 / denominator (mode j) k) (greenA (mode j)) := by
  have hlo : 3 ≤ mode j := by fin_cases j <;> decide
  have hhi : mode j ≤ 11 := by fin_cases j <;> decide
  have h := Complex.hasSum_re (green_hasSum hlo hhi (mode_gap_pos j).ne' 0)
  rw [green_eq_cell _ _ ⟨le_rfl, by unfold heptagonP; positivity⟩, cell_zero] at h
  have he (d : ℝ) : (1 / (d : ℂ)).re = 1 / d := by
    have hd := Complex.ofReal_div (1 : ℝ) d
    rw [Complex.ofReal_one] at hd
    simpa only [Complex.ofReal_re] using congrArg Complex.re hd.symm
  simpa only [mul_zero, phase_zero, he, Complex.ofReal_re] using h

end Linderholm.SwitchPotential
