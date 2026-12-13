/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.SwitchMassFourier
public import Linderholm.OddGreenLipschitz

/-!
# The actual point-mass potential and its four alias classes

The potential is the finite convolution with the proved full odd Green
kernel. Finite Fourier inversion and root-of-unity cancellation identify its
three nonresonant components with the proved Bloch kernels. The exceptional
first component is bounded using the global full-kernel estimate. Thus the
derivative estimate is about the actual mass potential.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace Linderholm.SwitchMass

open ResidualTrig (phase)
open SwitchPrimitive (switch)

def potential (m : Fin 7 → ℝ) (x : ℝ) : ℝ :=
  2 * ∑ j : Fin 7, m j * OddGreen.kernel (x - switch j.val)

def projectedKernel (r : ℕ) (x : ℝ) : ℂ :=
  (2 / 7 : ℂ) * ∑ j : Fin 7,
    phase (((2 * r + 1 : ℕ) : ℝ) * switch j.val) *
      OddGreen.complexValue (x - switch j.val)

theorem complexValue_real (x : ℝ) :
    OddGreen.complexValue x = (OddGreen.value x : ℂ) := by
  let j := OddGreen.cellIndex x
  let u := OddGreen.cellCoordinate x
  have hu : u ∈ Icc 0 Real.pi := ⟨(OddGreen.cellCoordinate_mem x).1,
    (OddGreen.cellCoordinate_mem x).2.le⟩
  have he : u + (j : ℝ) * Real.pi = x := by
    dsimp [u, j, OddGreen.cellCoordinate]
    ring
  have h := OddGreen.complexValue_add_int_pi u j
  rw [he, OddGreen.complexValue_eq_cell hu] at h
  apply Complex.ext
  · simp only [Complex.ofReal_re, OddGreen.value]
  · rw [h]
    simp [phase, Complex.mul_im]

theorem switch_character_sum (d : ℤ) :
    (∑ j : Fin 7, phase (2 * (d : ℝ) * switch j.val)) =
      if d % 7 = 0 then 7 * phase (2 * (d : ℝ) * heptagonL) else 0 := by
  have he (j : Fin 7) : phase (2 * (d : ℝ) * switch j.val) =
      phase (2 * (d : ℝ) * heptagonL) * SevenPointConvolution.root d ^ j.val := by
    rw [SevenPointConvolution.root, ← ResidualTrig.phase_nat_mul,
      ← ResidualTrig.phase_add]
    congr 1
    unfold switch heptagonP
    ring
  simp_rw [he]
  rw [← Finset.mul_sum, SevenPointConvolution.root_sum]
  split_ifs <;> ring

theorem projectedKernel_filtered_hasSum (r : ℕ) (x : ℝ) :
    HasSum (fun k : ℤ => if (r - k) % 7 = 0 then
      (2 * OddGreen.coefficient k : ℂ) * phase (OddGreen.frequency k * x) *
        phase (2 * ((r - k : ℤ) : ℝ) * heptagonL) else 0)
      (projectedKernel r x) := by
  have hs : HasSum (fun k : ℤ => ∑ j : Fin 7,
      phase (((2 * r + 1 : ℕ) : ℝ) * switch j.val) *
        ((OddGreen.coefficient k : ℂ) *
          phase (OddGreen.frequency k * (x - switch j.val))))
      (∑ j : Fin 7, phase (((2 * r + 1 : ℕ) : ℝ) * switch j.val) *
        OddGreen.complexValue (x - switch j.val)) :=
    hasSum_sum (fun j _ => (OddGreen.complexValue_hasSum (x - switch j.val)).mul_left
      (phase (((2 * r + 1 : ℕ) : ℝ) * switch j.val)))
  convert hs.mul_left (2 / 7 : ℂ) using 1 <;> try rfl
  funext k
  have he (j : Fin 7) :
      phase (((2 * r + 1 : ℕ) : ℝ) * switch j.val) *
        ((OddGreen.coefficient k : ℂ) *
          phase (OddGreen.frequency k * (x - switch j.val))) =
      ((OddGreen.coefficient k : ℂ) * phase (OddGreen.frequency k * x)) *
        phase (2 * ((r - k : ℤ) : ℝ) * switch j.val) := by
    have ha : (((2 * r + 1 : ℕ) : ℝ) * switch j.val) +
        OddGreen.frequency k * (x - switch j.val) =
        OddGreen.frequency k * x + 2 * ((r - k : ℤ) : ℝ) * switch j.val := by
      unfold OddGreen.frequency
      push_cast
      ring
    calc
      _ = (OddGreen.coefficient k : ℂ) *
          (phase (((2 * r + 1 : ℕ) : ℝ) * switch j.val) *
            phase (OddGreen.frequency k * (x - switch j.val))) := by ring
      _ = _ := by rw [← ResidualTrig.phase_add, ha, ResidualTrig.phase_add]; ring
  simp only [he, ← Finset.mul_sum, switch_character_sum]
  split_ifs <;> push_cast <;> ring

/-- Every selected class except the two first harmonics has the actual Bloch
kernel. The proof reindexes a convergent series through an injective affine
map; all omitted terms are proved zero. -/
theorem projectedKernel_eq_bloch {r : ℕ} (hlo : 1 ≤ r) (hhi : r ≤ 5)
    (hgap : BlochGreen.gap (2 * r + 1) ≠ 0) (x : ℝ) :
    projectedKernel r x = phase (((2 * r + 1 : ℕ) : ℝ) * heptagonL) *
      BlochGreen.green (2 * r + 1) hgap (x - heptagonL) := by
  let F : ℤ → ℂ := fun k => if (r - k) % 7 = 0 then
    (2 * OddGreen.coefficient k : ℂ) * phase (OddGreen.frequency k * x) *
      phase (2 * ((r - k : ℤ) : ℝ) * heptagonL) else 0
  let a : ℤ → ℤ := fun k => (r : ℤ) + 7 * k
  have hinj : Function.Injective a := by intro i j hij; dsimp [a] at hij; omega
  have hsupp : ∀ k, k ∉ range a → F k = 0 := by
    intro k hk
    dsimp [F]
    by_cases hm : (r - k) % 7 = 0
    · exfalso
      apply hk
      refine ⟨(k - r) / 7, ?_⟩
      dsimp [a]
      omega
    · rw [if_neg hm]
  have hs := (hinj.hasSum_iff hsupp).mpr (projectedKernel_filtered_hasSum r x)
  have he (k : ℤ) : F (a k) =
      phase (((2 * r + 1 : ℕ) : ℝ) * heptagonL) *
        (phase (BlochGreen.frequency (2 * r + 1) k * (x - heptagonL)) /
          (BlochGreen.denominator (2 * r + 1) k : ℂ)) := by
    have hmod : ((r : ℤ) - a k) % 7 = 0 := by dsimp [a]; omega
    have h₀ : a k ≠ 0 := by dsimp [a]; omega
    have h₁ : a k ≠ -1 := by dsimp [a]; omega
    have hfreq : OddGreen.frequency (a k) = BlochGreen.frequency (2 * r + 1) k := by
      dsimp [a, OddGreen.frequency, BlochGreen.frequency]
      push_cast
      ring
    have hden : OddGreen.denominator (a k) = BlochGreen.denominator (2 * r + 1) k := by
      simp only [OddGreen.denominator, BlochGreen.denominator, hfreq]
    have hphase : BlochGreen.frequency (2 * r + 1) k * x +
        2 * (((r : ℤ) - a k : ℤ) : ℝ) * heptagonL =
        (((2 * r + 1 : ℕ) : ℝ) * heptagonL) +
          BlochGreen.frequency (2 * r + 1) k * (x - heptagonL) := by
      dsimp [a, BlochGreen.frequency]
      push_cast
      ring
    dsimp [F]
    rw [if_pos hmod, OddGreen.coefficient, if_neg (not_or.mpr ⟨h₀, h₁⟩), hden, hfreq]
    have hd := BlochGreen.denominator_pos (n := 2 * r + 1) (by omega) (by omega) k
    have hd' : (BlochGreen.denominator (2 * r + 1) k : ℂ) ≠ 0 := by
      exact_mod_cast hd.ne'
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    calc
      _ = (phase (BlochGreen.frequency (2 * r + 1) k * x) *
          phase (2 * (((r : ℤ) - a k : ℤ) : ℝ) * heptagonL)) /
            (BlochGreen.denominator (2 * r + 1) k : ℂ) := by
              field_simp [hd']
              push_cast
              ring
      _ = _ := by rw [← ResidualTrig.phase_add, hphase, ResidualTrig.phase_add]; ring
  have hs' : HasSum (fun k : ℤ =>
      phase (((2 * r + 1 : ℕ) : ℝ) * heptagonL) *
        (phase (BlochGreen.frequency (2 * r + 1) k * (x - heptagonL)) /
          (BlochGreen.denominator (2 * r + 1) k : ℂ))) (projectedKernel r x) := by
    simpa only [Function.comp_def, he] using hs
  exact hs'.unique ((BlochGreen.green_hasSum (n := 2 * r + 1)
    (by omega) (by omega) hgap (x - heptagonL)).mul_left
      (phase (((2 * r + 1 : ℕ) : ℝ) * heptagonL)))

theorem potential_decomposition (m : Fin 7 → ℝ) (x : ℝ) :
    potential m x =
      (coefficient m 1 * projectedKernel 0 x).re +
      (coefficient m 3 * projectedKernel 1 x).re +
      (coefficient m 5 * projectedKernel 2 x).re +
      (coefficient m 7 * projectedKernel 3 x).re / 2 := by
  have hlocal (j : Fin 7) : 2 * m j * OddGreen.kernel (x - switch j.val) =
      (2 / 7 : ℝ) *
        ((coefficient m 1 * phase (switch j.val)).re +
         (coefficient m 3 * phase (3 * switch j.val)).re +
         (coefficient m 5 * phase (5 * switch j.val)).re) * OddGreen.value (x - switch j.val) +
      (1 / 7 : ℝ) * (coefficient m 7 * phase (7 * switch j.val)).re *
        OddGreen.value (x - switch j.val) := by
    rw [inversion_real m j]
    unfold OddGreen.kernel
    field_simp [Real.pi_ne_zero]
    <;> ring
  have hRe (z : ℂ) (r : ℕ) :
      (z * projectedKernel r x).re = (2 / 7 : ℝ) * ∑ j : Fin 7,
        (z * phase (((2 * r + 1 : ℕ) : ℝ) * switch j.val)).re *
          OddGreen.value (x - switch j.val) := by
    simp only [projectedKernel, complexValue_real]
    rw [← mul_assoc, Finset.mul_sum]
    simp only [Finset.mul_sum]
    rw [← Complex.reCLM_apply, map_sum]
    simp only [Complex.reCLM_apply]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    norm_num
    ring
  simp only [hRe]
  norm_num only [Nat.cast_ofNat, show 2 * 0 + 1 = (1 : ℕ) by decide,
    show 2 * 1 + 1 = (3 : ℕ) by decide, show 2 * 2 + 1 = (5 : ℕ) by decide,
    show 2 * 3 + 1 = (7 : ℕ) by decide, one_mul]
  unfold potential
  rw [Finset.mul_sum]
  simp only [← mul_assoc, hlocal]
  simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem first_projected_difference (x y : ℝ) :
    ‖projectedKernel 0 x - projectedKernel 0 y‖ ≤ (Real.pi / 2) * |x - y| := by
  have hlocal (j : Fin 7) :
      ‖phase (switch j.val) * (OddGreen.complexValue (x - switch j.val) -
        OddGreen.complexValue (y - switch j.val))‖ ≤ (Real.pi / 4) * |x - y| := by
    rw [norm_mul, SwitchPotential.norm_phase, one_mul]
    have h := OddGreen.complexValue_lipschitz.dist_le_mul (x - switch j.val) (y - switch j.val)
    simpa only [dist_eq_norm, Real.norm_eq_abs, sub_sub_sub_cancel_right,
      Real.toNNReal_of_nonneg (by positivity : 0 ≤ Real.pi / 4), NNReal.coe_mk] using h
  have hsum := (norm_sum_le (s := Finset.univ)
    (f := fun j : Fin 7 => phase (switch j.val) *
      (OddGreen.complexValue (x - switch j.val) - OddGreen.complexValue (y - switch j.val)))).trans
        (Finset.sum_le_sum (fun j _ => hlocal j))
  have he : projectedKernel 0 x - projectedKernel 0 y = (2 / 7 : ℂ) * ∑ j : Fin 7,
      phase (switch j.val) *
        (OddGreen.complexValue (x - switch j.val) - OddGreen.complexValue (y - switch j.val)) := by
    simp only [projectedKernel]
    norm_num only [Nat.cast_zero, Nat.cast_one, zero_mul, mul_zero, zero_add, one_mul]
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [he, norm_mul]
  norm_num only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, norm_div, Complex.norm_ofNat] at *
  nlinarith only [hsum]

theorem projected_difference (j : Fin 3) (x y : ℝ) :
    ‖projectedKernel (j.val + 1) x - projectedKernel (j.val + 1) y‖ ≤
      (SwitchPotential.derivativeBound j : ℝ) * |x - y| := by
  have hn : 2 * (j.val + 1) + 1 = SwitchPotential.mode j := by
    fin_cases j <;> decide
  have hgap : BlochGreen.gap (2 * (j.val + 1) + 1) ≠ 0 := by
    rw [hn]
    exact (SwitchPotential.mode_gap_pos j).ne'
  rw [projectedKernel_eq_bloch (by omega) (by omega) hgap,
    projectedKernel_eq_bloch (by omega) (by omega) hgap, ← mul_sub,
    norm_mul, SwitchPotential.norm_phase, one_mul]
  have h := (SwitchPotential.green_lipschitz j).dist_le_mul (x - heptagonL) (y - heptagonL)
  rw [Real.toNNReal_of_nonneg (by fin_cases j <;> norm_num [SwitchPotential.derivativeBound])] at h
  simpa only [hn, dist_eq_norm, Real.norm_eq_abs, sub_sub_sub_cancel_right, NNReal.coe_mk] using h

/-- Equation (A7), in a form usable for every Lipschitz test and every
primitive pairing, including points at the switch seams. -/
theorem potential_difference_le (m : Fin 7 → ℝ) (x y : ℝ) :
    |potential m x - potential m y| ≤
      ((Real.pi / 2) * amplitude m 1 + (21 / 50) * amplitude m 3 +
        (27 / 100) * amplitude m 5 + (3 / 25) * amplitude m 7) * |x - y| := by
  have hre (n : ℤ) (r : ℕ) :
      |(coefficient m n * projectedKernel r x).re -
        (coefficient m n * projectedKernel r y).re| ≤
          amplitude m n * ‖projectedKernel r x - projectedKernel r y‖ := by
    have h := Complex.abs_re_le_norm (coefficient m n * (projectedKernel r x - projectedKernel r y))
    rw [norm_mul, mul_sub, Complex.sub_re] at h
    exact h
  have h1 := (hre 1 0).trans (mul_le_mul_of_nonneg_left (first_projected_difference x y)
    (amplitude_nonneg m 1))
  have h3 := (hre 3 1).trans (mul_le_mul_of_nonneg_left (projected_difference 0 x y)
    (amplitude_nonneg m 3))
  have h5 := (hre 5 2).trans (mul_le_mul_of_nonneg_left (projected_difference 1 x y)
    (amplitude_nonneg m 5))
  have h7 := (hre 7 3).trans (mul_le_mul_of_nonneg_left (projected_difference 2 x y)
    (amplitude_nonneg m 7))
  rw [show (SwitchPotential.derivativeBound 0 : ℝ) = 21 / 50 by
    norm_num [SwitchPotential.derivativeBound]] at h3
  rw [show (SwitchPotential.derivativeBound 1 : ℝ) = 27 / 100 by
    norm_num [SwitchPotential.derivativeBound]] at h5
  rw [show (SwitchPotential.derivativeBound 2 : ℝ) = 6 / 25 by
    norm_num [SwitchPotential.derivativeBound]] at h7
  rw [potential_decomposition, potential_decomposition]
  have htri (a b c d : ℝ) : |a + b + c + d / 2| ≤ |a| + |b| + |c| + |d| / 2 := by
    calc
      _ ≤ |a + b + c| + |d / 2| := abs_add_le _ _
      _ ≤ (|a| + |b| + |c|) + |d| / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact add_le_add (abs_add_le (a + b) c |>.trans
          (add_le_add (abs_add_le a b) le_rfl)) le_rfl
  have ht := htri
    ((coefficient m 1 * projectedKernel 0 x).re - (coefficient m 1 * projectedKernel 0 y).re)
    ((coefficient m 3 * projectedKernel 1 x).re - (coefficient m 3 * projectedKernel 1 y).re)
    ((coefficient m 5 * projectedKernel 2 x).re - (coefficient m 5 * projectedKernel 2 y).re)
    ((coefficient m 7 * projectedKernel 3 x).re - (coefficient m 7 * projectedKernel 3 y).re)
  calc
    _ = _ := by
      congr 1
      ring
    _ ≤ _ := ht
    _ ≤ _ := by nlinarith only [h1, h3, h5, h7]

end Linderholm.SwitchMass
