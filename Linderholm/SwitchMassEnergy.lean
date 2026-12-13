/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.SwitchMassPotential

/-!
# Exact point-mass energy and its four finite Fourier classes

The infinite positive-frequency energy is first identified with the actual
finite potential pairing. Its diagonalization is then a seven-point Fourier
calculation. In particular the small first-class coefficient is enclosed from
the explicit full Green kernel, without a floating-point or tail oracle.
-/

@[expose] public section
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0

open Set MeasureTheory
open scoped BigOperators

namespace Linderholm.SwitchMass

open ResidualTrig (phase)
open SwitchPrimitive (switch)

def energy (m : Fin 7 → ℝ) : ℝ :=
  (Real.pi / 2) * ∑' k : ℕ,
    amplitude m (2 * k + 3) ^ 2 / (((2 * k + 3 : ℕ) : ℝ) ^ 2 - 1)

theorem coefficient_phase_re (m : Fin 7 → ℝ) (n : ℤ) (x : ℝ) :
    (coefficient m n * phase ((n : ℝ) * x)).re =
      (2 / Real.pi) * ∑ j : Fin 7, m j * Real.cos ((n : ℝ) * (x - switch j.val)) := by
  have he (j : Fin 7) : phase (-(n : ℝ) * switch j.val) * phase ((n : ℝ) * x) =
      phase ((n : ℝ) * (x - switch j.val)) := by
    rw [← ResidualTrig.phase_add]
    congr 1
    ring
  unfold coefficient
  rw [mul_assoc, Finset.sum_mul]
  simp only [mul_assoc, he]
  rw [Finset.mul_sum]
  rw [← Complex.reCLM_apply, map_sum]
  simp only [Complex.reCLM_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hc : (2 / Real.pi : ℂ) = ((2 / Real.pi : ℝ) : ℂ) := by push_cast; rfl
  rw [hc]
  simp [Complex.mul_re, phase]
  <;> ring

/-- The actual finite convolution has precisely the mass Fourier series. -/
theorem potential_hasSum (m : Fin 7 → ℝ) (x : ℝ) :
    HasSum (fun k : ℕ =>
      (coefficient m (2 * k + 3) * phase (((2 * k + 3 : ℕ) : ℝ) * x)).re /
        (((2 * k + 3 : ℕ) : ℝ) ^ 2 - 1)) (potential m x) := by
  have hs : HasSum (fun k : ℕ => ∑ j : Fin 7,
      (2 * m j / Real.pi) *
        (Real.cos (((2 * k + 3 : ℕ) : ℝ) * (x - switch j.val)) /
          (((2 * k + 3 : ℕ) : ℝ) ^ 2 - 1)))
      (∑ j : Fin 7, (2 * m j / Real.pi) * OddGreen.value (x - switch j.val)) :=
    hasSum_sum (fun j _ => (OddGreen.value_hasSum (x - switch j.val)).mul_left
      (2 * m j / Real.pi))
  convert hs using 1
  · funext k
    have hn : ((2 * k + 3 : ℕ) : ℤ) = 2 * (k : ℤ) + 3 := by
      push_cast <;> rfl
    rw [← hn]
    have hk := coefficient_phase_re m ((2 * k + 3 : ℕ) : ℤ) x
    rw [Int.cast_natCast] at hk
    rw [hk]
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · unfold potential OddGreen.kernel
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem mass_character (m : Fin 7 → ℝ) (n : ℤ) :
    (∑ j : Fin 7, (m j : ℂ) * phase ((n : ℝ) * switch j.val)) =
      (Real.pi / 2 : ℂ) * star (coefficient m n) := by
  have h := coefficient_neg m n
  change (2 / Real.pi : ℂ) *
    (∑ j : Fin 7, (m j : ℂ) * phase (-((-n : ℤ) : ℝ) * switch j.val)) =
      star (coefficient m n) at h
  simp only [Int.cast_neg, neg_neg] at h
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  calc
    _ = (Real.pi / 2 : ℂ) * ((2 / Real.pi : ℂ) *
        ∑ j : Fin 7, (m j : ℂ) * phase ((n : ℝ) * switch j.val)) := by
      field_simp [hπ]
      <;> ring
    _ = _ := by rw [h]

theorem mode_mass_pairing (m : Fin 7 → ℝ) (n : ℤ) :
    (∑ j : Fin 7, m j * (coefficient m n * phase ((n : ℝ) * switch j.val)).re) =
      (Real.pi / 2) * amplitude m n ^ 2 := by
  have he : (∑ j : Fin 7, m j *
      (coefficient m n * phase ((n : ℝ) * switch j.val)).re) =
      (coefficient m n * ∑ j : Fin 7, (m j : ℂ) * phase ((n : ℝ) * switch j.val)).re := by
    rw [Finset.mul_sum]
    rw [← Complex.reCLM_apply, map_sum]
    simp only [Complex.reCLM_apply]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [he, mass_character]
  unfold amplitude
  rw [← Complex.normSq_eq_norm_sq]
  have hc : (Real.pi / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hc]
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Parseval for the seven independent masses. Doubling this identity gives
the fourteen-switch formula after antipodality. -/
theorem finite_parseval (m : Fin 7 → ℝ) :
    (∑ j : Fin 7, m j ^ 2) = (Real.pi ^ 2 / 14) *
      (amplitude m 1 ^ 2 + amplitude m 3 ^ 2 + amplitude m 5 ^ 2 +
        amplitude m 7 ^ 2 / 2) := by
  have hj (j : Fin 7) : m j ^ 2 =
      (Real.pi / 7) *
        (m j * (coefficient m 1 * phase (switch j.val)).re +
         m j * (coefficient m 3 * phase (3 * switch j.val)).re +
         m j * (coefficient m 5 * phase (5 * switch j.val)).re) +
      (Real.pi / 14) * m j * (coefficient m 7 * phase (7 * switch j.val)).re := by
    calc
      _ = m j * m j := by ring
      _ = _ := by nth_rw 2 [inversion_real m j]; ring
  simp_rw [hj]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
  have h1 := mode_mass_pairing m 1
  have h3 := mode_mass_pairing m 3
  have h5 := mode_mass_pairing m 5
  have h7 := mode_mass_pairing m 7
  norm_num only [Int.cast_ofNat, one_mul] at h1 h3 h5 h7
  rw [h1, h3, h5, h7]
  ring

theorem energy_hasSum (m : Fin 7 → ℝ) :
    HasSum (fun k : ℕ => (Real.pi / 2) *
      (amplitude m (2 * k + 3) ^ 2 / (((2 * k + 3 : ℕ) : ℝ) ^ 2 - 1)))
      (∑ j : Fin 7, m j * potential m (switch j.val)) := by
  have hs : HasSum (fun k : ℕ => ∑ j : Fin 7,
      m j * ((coefficient m (2 * k + 3) *
        phase (((2 * k + 3 : ℕ) : ℝ) * switch j.val)).re /
          (((2 * k + 3 : ℕ) : ℝ) ^ 2 - 1)))
      (∑ j : Fin 7, m j * potential m (switch j.val)) :=
    hasSum_sum (fun j _ => (potential_hasSum m (switch j.val)).mul_left (m j))
  convert hs using 1
  funext k
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div]
  have hn : ((2 * k + 3 : ℕ) : ℤ) = 2 * (k : ℤ) + 3 := by
    push_cast <;> rfl
  rw [← hn]
  have hp := mode_mass_pairing m ((2 * k + 3 : ℕ) : ℤ)
  rw [Int.cast_natCast] at hp
  rw [hp]

theorem energy_eq_pairing (m : Fin 7 → ℝ) :
    energy m = ∑ j : Fin 7, m j * potential m (switch j.val) := by
  have h := (energy_hasSum m).tsum_eq
  rw [tsum_mul_left] at h
  exact h

theorem energy_summable (m : Fin 7 → ℝ) :
    Summable (fun k : ℕ => amplitude m (2 * k + 3) ^ 2 /
      (((2 * k + 3 : ℕ) : ℝ) ^ 2 - 1)) := by
  have h := (energy_hasSum m).summable.mul_left (2 / Real.pi)
  convert h using 1
  funext k
  field_simp [Real.pi_ne_zero]
  <;> ring

theorem energy_terms_summable (m : Fin 7 → ℝ) :
    Summable (fun k : ℕ => amplitude m (2 * k + 3) ^ 2 /
      (((2 * k + 3 : ℕ) : ℝ) ^ 2 - 1)) := energy_summable m

def diagonal (r : ℕ) : ℝ :=
  (phase (-((2 * r + 1 : ℕ) : ℝ) * heptagonL) * projectedKernel r heptagonL).re

def diagonalTerm (r : ℕ) (k : ℤ) : ℝ :=
  if (r - k) % 7 = 0 then 2 * OddGreen.coefficient k else 0

theorem diagonal_complex_hasSum (r : ℕ) :
    HasSum (fun k : ℤ => (diagonalTerm r k : ℂ))
      (phase (-((2 * r + 1 : ℕ) : ℝ) * heptagonL) * projectedKernel r heptagonL) := by
  have hs := (projectedKernel_filtered_hasSum r heptagonL).mul_left
    (phase (-((2 * r + 1 : ℕ) : ℝ) * heptagonL))
  convert hs using 1
  funext k
  unfold diagonalTerm
  split_ifs with hk
  · have he : OddGreen.frequency k * heptagonL +
        2 * (((r : ℤ) - k : ℤ) : ℝ) * heptagonL =
        (((2 * r + 1 : ℕ) : ℝ) * heptagonL) := by
      unfold OddGreen.frequency
      push_cast
      ring
    have hp : phase (-((2 * r + 1 : ℕ) : ℝ) * heptagonL) *
        (phase (OddGreen.frequency k * heptagonL) *
          phase (2 * (((r : ℤ) - k : ℤ) : ℝ) * heptagonL)) = 1 := by
      rw [← ResidualTrig.phase_add, he,
        show -((2 * r + 1 : ℕ) : ℝ) * heptagonL =
          -(((2 * r + 1 : ℕ) : ℝ) * heptagonL) by ring,
        BlochGreen.phase_neg_mul]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
    calc
      _ = (2 * OddGreen.coefficient k : ℂ) * 1 := by ring
      _ = _ := by rw [← hp]; ring
  · simp

theorem diagonal_hasSum (r : ℕ) : HasSum (diagonalTerm r) (diagonal r) := by
  simpa only [Complex.ofReal_re, diagonal] using Complex.hasSum_re (diagonal_complex_hasSum r)

theorem projectedKernel_at_switch (r : ℕ) (j : Fin 7) :
    projectedKernel r (switch j.val) =
      phase (((2 * r + 1 : ℕ) : ℝ) * switch j.val) * (diagonal r : ℂ) := by
  have hs := projectedKernel_filtered_hasSum r (switch j.val)
  have he (k : ℤ) :
      (if (r - k) % 7 = 0 then
        (2 * OddGreen.coefficient k : ℂ) * phase (OddGreen.frequency k * switch j.val) *
          phase (2 * ((r - k : ℤ) : ℝ) * heptagonL) else 0) =
      phase (((2 * r + 1 : ℕ) : ℝ) * switch j.val) * (diagonalTerm r k : ℂ) := by
    unfold diagonalTerm
    split_ifs with hk
    · let q : ℤ := (k - r) / 7
      have hq : k = (r : ℤ) + 7 * q := by dsimp [q]; omega
      have hqR : (k : ℝ) = (r : ℝ) + 7 * (q : ℝ) := by exact_mod_cast hq
      have hp : OddGreen.frequency k * switch j.val +
          2 * ((r - k : ℤ) : ℝ) * heptagonL =
          (((2 * r + 1 : ℕ) : ℝ) * switch j.val) +
            (((j.val : ℤ) * q : ℤ) : ℝ) * (2 * Real.pi) := by
        unfold OddGreen.frequency switch heptagonP heptagonL
        push_cast
        rw [hqR]
        ring
      calc
        _ = (2 * OddGreen.coefficient k : ℂ) *
            (phase (OddGreen.frequency k * switch j.val) *
              phase (2 * ((r - k : ℤ) : ℝ) * heptagonL)) := by ring
        _ = _ := by
          rw [← ResidualTrig.phase_add, hp, ResidualTrig.phase_add,
            BlochGreen.phase_int_period]
          push_cast
          ring
    · simp
  simp_rw [he] at hs
  exact hs.unique ((Complex.hasSum_ofReal.mpr (diagonal_hasSum r)).mul_left
    (phase (((2 * r + 1 : ℕ) : ℝ) * switch j.val)))

theorem diagonal_nonresonant (j : Fin 3) :
    diagonal (j.val + 1) = BlochGreen.greenA (SwitchPotential.mode j) := by
  have hn : 2 * (j.val + 1) + 1 = SwitchPotential.mode j := by fin_cases j <;> decide
  have hgap : BlochGreen.gap (2 * (j.val + 1) + 1) ≠ 0 := by
    rw [hn]
    exact (SwitchPotential.mode_gap_pos j).ne'
  unfold diagonal
  rw [projectedKernel_eq_bloch (by omega) (by omega) hgap, sub_self,
    BlochGreen.green_eq_cell _ _ ⟨le_rfl, by unfold heptagonP; positivity⟩,
    BlochGreen.cell_zero, ← mul_assoc,
    show -((2 * (j.val + 1) + 1 : ℕ) : ℝ) * heptagonL =
      -(((2 * (j.val + 1) + 1 : ℕ) : ℝ) * heptagonL) by ring,
    BlochGreen.phase_neg_mul, one_mul, Complex.ofReal_re, hn]

/-- The first diagonal is an exact seven-point value of the full kernel. -/
theorem diagonal_first : diagonal 0 =
    (2 / 7 : ℝ) * ∑ j : Fin 7,
      Real.cos ((j.val : ℝ) * heptagonP) * OddGreen.cell ((j.val : ℝ) * heptagonP) := by
  have hval (j : Fin 7) : OddGreen.complexValue (heptagonL - switch j.val) =
      (OddGreen.cell ((j.val : ℝ) * heptagonP) : ℂ) := by
    rw [complexValue_real, show heptagonL - switch j.val =
      -((j.val : ℝ) * heptagonP) by unfold switch; ring, OddGreen.value_neg]
    rw [OddGreen.value_eq_cell]
    have hj : (j.val : ℝ) < 7 := by exact_mod_cast j.isLt
    constructor
    · unfold heptagonP
      positivity
    · unfold heptagonP
      have hj' : (j.val : ℝ) ≤ 7 := hj.le
      nlinarith [mul_nonneg (sub_nonneg.mpr hj') Real.pi_pos.le]
  have hp (j : Fin 7) : phase (-heptagonL) * phase (switch j.val) =
      phase ((j.val : ℝ) * heptagonP) := by
    rw [← ResidualTrig.phase_add]
    congr 1
    unfold switch
    ring
  unfold diagonal projectedKernel
  norm_num only [Nat.cast_zero, Nat.cast_one, zero_mul, mul_zero, zero_add, one_mul, neg_one_mul]
  simp_rw [hval]
  rw [← mul_assoc, Finset.mul_sum]
  rw [← Complex.reCLM_apply, map_sum]
  simp only [Complex.reCLM_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he : (phase (-heptagonL) * (2 / 7 : ℂ)) * (phase (switch j.val) *
        (OddGreen.cell ((j.val : ℝ) * heptagonP) : ℂ)) =
      (2 / 7 : ℂ) * phase ((j.val : ℝ) * heptagonP) *
        (OddGreen.cell ((j.val : ℝ) * heptagonP) : ℂ) := by
    calc
      _ = (2 / 7 : ℂ) * (phase (-heptagonL) * phase (switch j.val)) *
          (OddGreen.cell ((j.val : ℝ) * heptagonP) : ℂ) := by ring
      _ = _ := by rw [hp]
  rw [he]
  simp [phase, Complex.mul_re]
  <;> ring

open IntervalCertificate ResidualCoefficients in
def firstTermExpr (j : ℕ) : Expr :=
  let c := (qExpr.powExpr (2 * j)).re
  let s := (qExpr.powExpr (2 * j)).im
  c * (c + (.const (2 * j : ℚ) * .var 0 / 7 - .var 0) * s) / 4

open IntervalCertificate ResidualCoefficients in
def firstEnergyExpr : Expr :=
  .var 0 / 7 * (firstTermExpr 0 + firstTermExpr 1 + firstTermExpr 2 +
    firstTermExpr 3 + firstTermExpr 4 + firstTermExpr 5 + firstTermExpr 6)

theorem firstEnergyExpr_value (z : ℝ) :
    IntervalCertificate.Expr.value (ResidualCoefficients.inputValues z) firstEnergyExpr =
      (Real.pi / 2) * diagonal 0 := by
  have ht (j : ℕ) : IntervalCertificate.Expr.value (ResidualCoefficients.inputValues z)
      (firstTermExpr j) = Real.cos ((j : ℝ) * heptagonP) * OddGreen.cell ((j : ℝ) * heptagonP) := by
    have hc := congrArg Complex.re (ResidualCoefficients.qPower_value z (2 * j))
    have hs := congrArg Complex.im (ResidualCoefficients.qPower_value z (2 * j))
    change IntervalCertificate.Expr.value (ResidualCoefficients.inputValues z)
      (ResidualCoefficients.qExpr.powExpr (2 * j)).re =
        Real.cos (((2 * j : ℕ) : ℝ) * heptagonL) at hc
    change IntervalCertificate.Expr.value (ResidualCoefficients.inputValues z)
      (ResidualCoefficients.qExpr.powExpr (2 * j)).im =
        Real.sin (((2 * j : ℕ) : ℝ) * heptagonL) at hs
    have hangle : (((2 * j : ℕ) : ℝ) * heptagonL) = (j : ℝ) * heptagonP := by
      unfold heptagonL heptagonP
      push_cast
      ring
    rw [hangle] at hc hs
    simp only [firstTermExpr, IntervalCertificate.Expr.value_add, IntervalCertificate.Expr.value_sub,
      IntervalCertificate.Expr.value_mul, IntervalCertificate.Expr.value_div]
    rw [hc, hs]
    norm_num [IntervalCertificate.Expr.value, ResidualCoefficients.inputValues]
    unfold OddGreen.cell
    push_cast
    have hp : 2 * (j : ℝ) * Real.pi / 7 = 2 * ((j : ℝ) * heptagonP) := by
      unfold heptagonP
      ring
    rw [hp]
    ring
  rw [diagonal_first]
  simp only [firstEnergyExpr, IntervalCertificate.Expr.value_add, IntervalCertificate.Expr.value_mul,
    IntervalCertificate.Expr.value_div, ht]
  norm_num [IntervalCertificate.Expr.value, ResidualCoefficients.inputValues, Fin.sum_univ_succ]
  <;> ring

theorem firstEnergyExpr_check :
    IntervalCertificate.Expr.safe ResidualCoefficients.inputBoxes firstEnergyExpr = true ∧
      (IntervalCertificate.Expr.bounds ResidualCoefficients.inputBoxes firstEnergyExpr).upper < 27 / 1000 := by
  decide +kernel

theorem first_energy_bound : (Real.pi / 2) * diagonal 0 < 27 / 1000 := by
  obtain ⟨z, hz, _⟩ := existsUnique_rootSpecification
  have h := IntervalCertificate.Expr.bounds_sound ResidualCoefficients.inputBoxes
    (ResidualCoefficients.inputValues z) (ResidualCoefficients.input_values_contained hz)
      firstEnergyExpr firstEnergyExpr_check.1
  rw [firstEnergyExpr_value] at h
  exact h.2.trans_lt (by simpa using (Rat.cast_lt (K := ℝ)).2 firstEnergyExpr_check.2)

theorem energy_diagonal (m : Fin 7 → ℝ) :
    energy m = (Real.pi / 2) *
      (diagonal 0 * amplitude m 1 ^ 2 + diagonal 1 * amplitude m 3 ^ 2 +
        diagonal 2 * amplitude m 5 ^ 2 + (diagonal 3 / 2) * amplitude m 7 ^ 2) := by
  rw [energy_eq_pairing]
  simp_rw [potential_decomposition, projectedKernel_at_switch]
  have he (z w : ℂ) (d : ℝ) : (z * (w * (d : ℂ))).re = d * (z * w).re := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  simp_rw [he]
  norm_num only [show 2 * 0 + 1 = (1 : ℕ) by decide,
    show 2 * 1 + 1 = (3 : ℕ) by decide, show 2 * 2 + 1 = (5 : ℕ) by decide,
    show 2 * 3 + 1 = (7 : ℕ) by decide, Nat.cast_ofNat, one_mul]
  simp only [mul_add, mul_div_assoc, Finset.sum_add_distrib, Finset.sum_div]
  have hsum (n : ℤ) (d : ℝ) :
      (∑ j : Fin 7, m j * (d *
        (coefficient m n * phase ((n : ℝ) * switch j.val)).re)) =
          d * ((Real.pi / 2) * amplitude m n ^ 2) := by
    rw [← mode_mass_pairing, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h₁ := hsum 1 (diagonal 0)
  have h₃ := hsum 3 (diagonal 1)
  have h₅ := hsum 5 (diagonal 2)
  have h₇ := hsum 7 (diagonal 3 / 2)
  norm_num only [Int.cast_one, Int.cast_ofNat, one_mul] at h₁ h₃ h₅ h₇
  simp_rw [show ∀ v : ℝ, diagonal 3 * (v / 2) = (diagonal 3 / 2) * v by intro v; ring]
  rw [h₁, h₃, h₅, h₇]
  ring

/-- Equation (A5), for every real antipodal switch mass vector. -/
theorem energy_le (m : Fin 7 → ℝ) :
    energy m ≤ (27 / 1000) * amplitude m 1 ^ 2 +
      (113 / 500) * amplitude m 3 ^ 2 + (101 / 1000) * amplitude m 5 ^ 2 +
      (41 / 1000) * amplitude m 7 ^ 2 := by
  have h1 := mul_le_mul_of_nonneg_right first_energy_bound.le (sq_nonneg (amplitude m 1))
  have h3 := mul_le_mul_of_nonneg_right (SwitchPotential.alias_energy_bound 0).le
    (sq_nonneg (amplitude m 3))
  have h5 := mul_le_mul_of_nonneg_right (SwitchPotential.alias_energy_bound 1).le
    (sq_nonneg (amplitude m 5))
  have h7 := mul_le_mul_of_nonneg_right (SwitchPotential.alias_energy_bound 2).le
    (sq_nonneg (amplitude m 7))
  rw [energy_diagonal]
  have hd1 := diagonal_nonresonant 0
  have hd2 := diagonal_nonresonant 1
  have hd3 := diagonal_nonresonant 2
  norm_num [SwitchPotential.mode, SwitchPotential.energyBound] at h3 h5 h7 hd1 hd2 hd3
  rw [hd1, hd2, hd3]
  nlinarith only [h1, h3, h5, h7]

end Linderholm.SwitchMass
