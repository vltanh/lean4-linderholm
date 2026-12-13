/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.HeptagonSupport
public import Linderholm.HeptagonEnclosures
public import Linderholm.SupportTriangles

/-!
# An elementary seventh-harmonic approximation

The exact support function is approximated uniformly by a single rational
multiple of `cos (7*t)`. The proof is a degree-seven polynomial calculation
on one vertex cell, followed by the already proved support symmetries.
It uses neither a Fourier-series tail estimate nor an extremum search.

The polynomial upper bound is cubic. On `[0, 2/125]` a completed square
proves the bound; thereafter the cubic decreases by an explicit factorization.
All constants in those calculations are exact rationals.
-/

@[expose] public section
noncomputable section

open Set

namespace Linderholm.HeptagonSeventh

open HeptagonSupport

def amplitude : ℝ := 53 / 4000
def error : ℝ := 11 / 20000
def numeratorError : ℝ := 27 / 20000

def residual (t : ℝ) : ℝ :=
  angularSupport heptagonBody t - 1 / 2 - amplitude * Real.cos (7 * t)

def residualPolynomial (r y : ℝ) : ℝ :=
  r - 1 / 2 - amplitude + (49 * amplitude - r) * y -
    392 * amplitude * y ^ 2 + 1176 * amplitude * y ^ 3 -
    1680 * amplitude * y ^ 4 + 1232 * amplitude * y ^ 5 -
    448 * amplitude * y ^ 6 + 64 * amplitude * y ^ 7

def cubic (y : ℝ) : ℝ :=
  -783 / 2000000 + 340979 / 2500000 * y -
    2597 / 500 * y ^ 2 + 7791 / 500 * y ^ 3

theorem radius_bounds :
    (5128584 / 10000000 : ℝ) ≤ heptagonCircumradius ∧
      heptagonCircumradius ≤ 5128585 / 10000000 := by
  have hc := HeptagonEnclosures.cos_contains
  norm_num [HeptagonEnclosures.cosBox] at hc
  have hd : 0 < 2 * Real.cos heptagonL := mul_pos (by norm_num) heptagon_cos_pos
  constructor
  · unfold heptagonCircumradius
    apply (le_div_iff₀ hd).2
    nlinarith [hc.2]
  · unfold heptagonCircumradius
    apply (div_le_iff₀ hd).2
    nlinarith [hc.1]

theorem cos_seven (t : ℝ) :
    Real.cos (7 * t) = 64 * Real.cos t ^ 7 - 112 * Real.cos t ^ 5 +
      56 * Real.cos t ^ 3 - 7 * Real.cos t := by
  have hs : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq t]
  calc
    Real.cos (7 * t) = Real.cos t ^ 7 -
        21 * Real.cos t ^ 5 * Real.sin t ^ 2 +
        35 * Real.cos t ^ 3 * Real.sin t ^ 4 -
        7 * Real.cos t * Real.sin t ^ 6 := by
      rw [show 7 * t = t + (t + (t + (t + (t + (t + t))))) by ring]
      simp only [Real.cos_add, Real.sin_add]
      ring
    _ = _ := by
      rw [show Real.sin t ^ 6 = (Real.sin t ^ 2) ^ 3 by ring,
        show Real.sin t ^ 4 = (Real.sin t ^ 2) ^ 2 by ring, hs]
      ring

theorem polynomial_identity (r t : ℝ) :
    r * Real.cos t - 1 / 2 - amplitude * Real.cos (7 * t) =
      residualPolynomial r (1 - Real.cos t) := by
  rw [cos_seven]
  unfold residualPolynomial
  ring

theorem polynomial_lower {r y : ℝ}
    (hrₗ : 5128584 / 10000000 ≤ r) (hrᵤ : r ≤ 5128585 / 10000000)
    (hy₀ : 0 ≤ y) (hy₁ : y ≤ 251 / 10000) :
    -error ≤ residualPolynomial r y := by
  have h₁ : 0 ≤ 49 * amplitude - r - 392 * amplitude * y := by
    unfold amplitude
    linarith
  have h₂ : 0 ≤ 1176 - 1680 * y := by linarith
  have h₃ : 0 ≤ 1232 - 448 * y + 64 * y ^ 2 := by
    nlinarith [sq_nonneg y]
  have hp₁ := mul_nonneg hy₀ h₁
  have hp₂ := mul_nonneg (mul_nonneg (show 0 ≤ amplitude by norm_num [amplitude])
    (pow_nonneg hy₀ 3)) h₂
  have hp₃ := mul_nonneg (mul_nonneg (show 0 ≤ amplitude by norm_num [amplitude])
    (pow_nonneg hy₀ 5)) h₃
  have he : residualPolynomial r y = r - 1 / 2 - amplitude +
      y * (49 * amplitude - r - 392 * amplitude * y) +
      amplitude * y ^ 3 * (1176 - 1680 * y) +
      amplitude * y ^ 5 * (1232 - 448 * y + 64 * y ^ 2) := by
    unfold residualPolynomial
    ring
  rw [he]
  norm_num [amplitude, error] at *
  linarith

theorem polynomial_le_cubic {r y : ℝ}
    (hrₗ : 5128584 / 10000000 ≤ r) (hrᵤ : r ≤ 5128585 / 10000000)
    (hy₀ : 0 ≤ y) (hy₁ : y ≤ 251 / 10000) :
    residualPolynomial r y ≤ cubic y := by
  have hy3 : y ^ 3 ≤ (251 / 10000 : ℝ) ^ 3 :=
    pow_le_pow_left₀ hy₀ hy₁ 3
  have ht : 0 ≤ 1680 - 1232 * y + 448 * y ^ 2 - 64 * y ^ 3 := by
    nlinarith [sq_nonneg y]
  have hp := mul_nonneg
    (mul_nonneg (show 0 ≤ amplitude by norm_num [amplitude]) (pow_nonneg hy₀ 4)) ht
  have hr := mul_le_mul_of_nonneg_right hrₗ hy₀
  unfold residualPolynomial cubic amplitude at *
  nlinarith

theorem cubic_first_piece {y : ℝ} (hy₀ : 0 ≤ y) (hy₁ : y ≤ 2 / 125) :
    cubic y < error := by
  have hy3 : y ^ 3 ≤ (2 / 125 : ℝ) * y ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hy₁)]
  have hs := sq_nonneg (2 * (309043 / 62500 : ℝ) * y - 340979 / 2500000)
  unfold cubic error
  nlinarith

theorem cubic_second_piece {y : ℝ}
    (hy₀ : 2 / 125 ≤ y) (hy₁ : y ≤ 251 / 10000) :
    cubic y ≤ cubic (2 / 125) := by
  have hypos : 0 ≤ y := by linarith
  have hy2 : y ^ 2 ≤ (251 / 10000 : ℝ) * y := by
    nlinarith [mul_nonneg hypos (sub_nonneg.mpr hy₁)]
  have hfactor : 340979 / 2500000 - 2597 / 500 * (y + 2 / 125) +
      7791 / 500 * (y ^ 2 + y * (2 / 125) + (2 / 125 : ℝ) ^ 2) ≤ 0 := by
    nlinarith
  have hp := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy₀) hfactor
  have he : cubic y - cubic (2 / 125) = (y - 2 / 125) *
      (340979 / 2500000 - 2597 / 500 * (y + 2 / 125) +
        7791 / 500 * (y ^ 2 + y * (2 / 125) + (2 / 125 : ℝ) ^ 2)) := by
    unfold cubic
    ring
  linarith

theorem polynomial_abs_bound {r y : ℝ}
    (hrₗ : 5128584 / 10000000 ≤ r) (hrᵤ : r ≤ 5128585 / 10000000)
    (hy₀ : 0 ≤ y) (hy₁ : y ≤ 251 / 10000) :
    |residualPolynomial r y| ≤ error := by
  apply abs_le.mpr
  refine ⟨polynomial_lower hrₗ hrᵤ hy₀ hy₁, ?_⟩
  apply (polynomial_le_cubic hrₗ hrᵤ hy₀ hy₁).trans
  by_cases hy : y ≤ 2 / 125
  · exact (cubic_first_piece hy₀ hy).le
  · exact (cubic_second_piece (le_of_not_ge hy) hy₁).trans
      (by norm_num [cubic, error])

theorem residual_cell_bound {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ heptagonL) :
    |residual t| ≤ error := by
  have hc : Real.cos heptagonL ≤ Real.cos t :=
    Real.cos_le_cos_of_nonneg_of_le_pi ht₀
      (by unfold heptagonL; linarith [Real.pi_pos]) ht₁
  have hy₀ : 0 ≤ 1 - Real.cos t := sub_nonneg.mpr (Real.cos_le_one t)
  have hy₁ : 1 - Real.cos t ≤ 251 / 10000 := by
    linarith [HeptagonRoot.cos_bounds.1]
  have hh := support_vertex_cell 0 (t := t)
    (by linarith [heptagonL_pos]) ht₁
  simp only [angle, Int.cast_zero, mul_zero, zero_add] at hh
  unfold residual angularSupport
  change |support reuleauxHeptagon (normal t) - 1 / 2 - amplitude * Real.cos (7 * t)| ≤ error
  rw [hh, polynomial_identity]
  exact polynomial_abs_bound radius_bounds.1 radius_bounds.2 hy₀ hy₁

theorem residual_even (t : ℝ) : residual (-t) = residual t := by
  unfold residual
  rw [support_even, show 7 * -t = -(7 * t) by ring, Real.cos_neg]

theorem residual_half_period (t : ℝ) : residual (t + heptagonP) = -residual t := by
  unfold residual
  rw [support_half_period,
    show 7 * (t + heptagonP) = 7 * t + Real.pi by unfold heptagonP; ring,
    Real.cos_add_pi]
  ring

theorem abs_residual_periodic : Function.Periodic (fun t => |residual t|) heptagonP := by
  intro t
  change |residual (t + heptagonP)| = |residual t|
  rw [residual_half_period, abs_neg]

/-- Uniform error of the actual support function, with no Fourier premise. -/
theorem residual_bound (t : ℝ) : |residual t| ≤ error := by
  obtain ⟨q, hq, he⟩ := abs_residual_periodic.exists_mem_Ico₀ p_pos t
  rw [he]
  by_cases hqL : q ≤ heptagonL
  · exact residual_cell_bound hq.1 hqL
  · have hsym : |residual (heptagonP - q)| = |residual q| := by
      rw [show heptagonP - q = -q + heptagonP by ring,
        residual_half_period, residual_even, abs_neg]
    rw [← hsym]
    apply residual_cell_bound
    · linarith [hq.2]
    · rw [p_eq_two_l]
      linarith

theorem seventh_multiplier (t a : ℝ) :
    Real.cos (7 * (t + a)) - Real.cos a * Real.cos (7 * t) -
        Real.sin a * Real.cos (7 * (t + Real.pi / 2)) =
      -2 * Real.sin (4 * a) * Real.sin (7 * t + 3 * a) := by
  have hq : Real.cos (7 * (t + Real.pi / 2)) = Real.sin (7 * t) := by
    rw [show 7 * (t + Real.pi / 2) = (7 * t + Real.pi / 2) + Real.pi + 2 * Real.pi
      by ring, Real.cos_add_two_pi, Real.cos_add_pi, Real.cos_add_pi_div_two]
    ring
  have hc : Real.cos (7 * a) - Real.cos a = -2 * Real.sin (4 * a) * Real.sin (3 * a) := by
    rw [Real.cos_sub_cos]
    congr 2 <;> congr 1 <;> ring
  have hs : Real.sin (7 * a) + Real.sin a = 2 * Real.sin (4 * a) * Real.cos (3 * a) := by
    calc
      _ = Real.sin (4 * a + 3 * a) + Real.sin (4 * a - 3 * a) := by
        congr 1 <;> congr 1 <;> ring
      _ = _ := by rw [Real.sin_add, Real.sin_sub]; ring
  rw [hq, mul_add, Real.cos_add, Real.sin_add]
  nlinarith [congrArg (fun q : ℝ => q * Real.cos (7 * t)) hc,
    congrArg (fun q : ℝ => q * Real.sin (7 * t)) hs]

theorem numerator_decomposition (t a : ℝ) :
    SupportTriangles.numerator heptagonBody t a =
      (1 + Real.cos a + Real.sin a) / 2 -
        2 * amplitude * Real.sin (4 * a) * Real.sin (7 * t + 3 * a) +
        residual (t + a) - Real.cos a * residual t -
          Real.sin a * residual (t + Real.pi / 2) := by
  have hπ := angularSupport_antipodal heptagonBody reuleauxHeptagon_constantWidth t
  have h3 := angularSupport_antipodal heptagonBody reuleauxHeptagon_constantWidth (t + Real.pi / 2)
  rw [show t + Real.pi / 2 + Real.pi = t + 3 * Real.pi / 2 by ring] at h3
  rw [SupportTriangles.numerator_eq_supportModel]
  unfold SupportModel.numerator
  change angularSupport heptagonBody (t + a) +
    Real.cos a * angularSupport heptagonBody (t + Real.pi) +
    Real.sin a * angularSupport heptagonBody (t + 3 * Real.pi / 2) = _
  have he₁ : angularSupport heptagonBody (t + Real.pi) = 1 - angularSupport heptagonBody t := by
    linarith
  have he₂ : angularSupport heptagonBody (t + 3 * Real.pi / 2) =
      1 - angularSupport heptagonBody (t + Real.pi / 2) := by linarith
  rw [he₁, he₂]
  have hm := congrArg (fun q : ℝ => amplitude * q) (seventh_multiplier t a)
  unfold residual
  nlinarith

/-- Every orientation has the elementary lower envelope used to exclude
aspects far from the isosceles one. -/
theorem numerator_lower_bound (t a : ℝ)
    (hc : 0 ≤ Real.cos a) (hs : 0 ≤ Real.sin a) :
    (1 + Real.cos a + Real.sin a) / 2 -
        2 * amplitude * |Real.sin (4 * a)| - numeratorError ≤
      SupportTriangles.numerator heptagonBody t a := by
  have hsum : Real.cos a + Real.sin a ≤ 10 / 7 := by
    nlinarith [Real.sin_sq_add_cos_sq a, sq_nonneg (Real.cos a - Real.sin a)]
  have hr₀ := (abs_le.mp (residual_bound (t + a))).1
  have hr₁ := mul_le_mul_of_nonneg_left (abs_le.mp (residual_bound t)).2 hc
  have hr₂ := mul_le_mul_of_nonneg_left (abs_le.mp (residual_bound (t + Real.pi / 2))).2 hs
  have hp : Real.sin (4 * a) * Real.sin (7 * t + 3 * a) ≤ |Real.sin (4 * a)| := by
    have hab := abs_mul (Real.sin (4 * a)) (Real.sin (7 * t + 3 * a))
    have hm := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (7 * t + 3 * a))
      (abs_nonneg (Real.sin (4 * a)))
    rw [← hab, mul_one] at hm
    exact (le_abs_self _).trans hm
  rw [numerator_decomposition]
  unfold amplitude error numeratorError at *
  nlinarith

end Linderholm.HeptagonSeventh
