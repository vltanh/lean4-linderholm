/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.HeptagonIsoscelesScalar
public import Linderholm.HeptagonAreaIntegral
public import Linderholm.IsoscelesMinimum

/-!
# The exact isosceles enclosure of the actual heptagon

The global oscillation reduces by proved symmetries to two harmonic pieces.
Their global maximum is bounded by Cauchy--Schwarz and attained at an
interior stationary orientation. The reference body's minimum is then
transferred to all containing isosceles right triangles by the cofinal
support-family theorem.
-/

@[expose] public section
noncomputable section

open Set

namespace Linderholm.HeptagonIsosceles

open HeptagonSupport

def f (t : ℝ) : ℝ := angularSupport heptagonBody t - 1 / 2
def g (t : ℝ) : ℝ := s * f t - f (t - heptagonL / 2) - f (t + heptagonL / 2)
def harmonic (t : ℝ) : ℝ := u * Real.cos t + v * Real.sin t
def slope (t : ℝ) : ℝ := v * Real.cos t - u * Real.sin t

theorem f_even (t : ℝ) : f (-t) = f t := by simp [f, support_even]
theorem f_half_period (t : ℝ) : f (t + heptagonP) = -f t := by
  unfold f
  rw [support_half_period]
  ring
theorem f_periodic : Function.Periodic f (2 * heptagonP) := by
  intro t
  rw [two_mul, ← add_assoc, f_half_period, f_half_period, neg_neg]

theorem g_even (t : ℝ) : g (-t) = g t := by
  unfold g
  rw [f_even, show -t - heptagonL / 2 = -(t + heptagonL / 2) by ring,
    show -t + heptagonL / 2 = -(t - heptagonL / 2) by ring,
    f_even, f_even]
  ring

theorem g_half_period (t : ℝ) : g (t + heptagonP) = -g t := by
  unfold g
  rw [show t + heptagonP - heptagonL / 2 = (t - heptagonL / 2) + heptagonP by ring,
    show t + heptagonP + heptagonL / 2 = (t + heptagonL / 2) + heptagonP by ring,
    f_half_period, f_half_period, f_half_period]
  ring

theorem abs_g_periodic : Function.Periodic (fun t => |g t|) heptagonP := by
  intro t
  change |g (t + heptagonP)| = |g t|
  rw [g_half_period, abs_neg]

theorem first_piece {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ heptagonL / 2) :
    g t = heptagonCircumradius * (s - 2 * c) * Real.cos t + 1 - 1 / s := by
  have h₀ := support_vertex_cell 0 (t := t)
    (by linarith [heptagonL_pos]) (by linarith [heptagonL_pos])
  have h₁ := support_vertex_cell 0 (t := t - heptagonL / 2)
    (by linarith [heptagonL_pos]) (by linarith [heptagonL_pos])
  have h₂ := support_vertex_cell 0 (t := t + heptagonL / 2)
    (by linarith [heptagonL_pos]) (by linarith)
  simp only [angle, Int.cast_zero, mul_zero, zero_add] at h₀ h₁ h₂
  unfold g f angularSupport
  change s * (support reuleauxHeptagon (normal t) - 1 / 2) -
    (support reuleauxHeptagon (normal (t - heptagonL / 2)) - 1 / 2) -
    (support reuleauxHeptagon (normal (t + heptagonL / 2)) - 1 / 2) = _
  rw [h₀, h₁, h₂, Real.cos_sub, Real.cos_add, inv_s]
  dsimp [c]
  ring

theorem cosine_difference (t : ℝ) :
    Real.cos (t + heptagonL / 2 - heptagonP) - Real.cos (t - heptagonL / 2) =
      -2 * Real.sin heptagonL * b * Real.cos t +
        2 * Real.cos heptagonL * b * Real.sin t := by
  rw [Real.cos_sub_cos]
  have h₁ : ((t + heptagonL / 2 - heptagonP) + (t - heptagonL / 2)) / 2 =
      t - heptagonL := by rw [p_eq_two_l]; ring
  have h₂ : ((t + heptagonL / 2 - heptagonP) - (t - heptagonL / 2)) / 2 =
      -(heptagonL / 2) := by rw [p_eq_two_l]; ring
  rw [h₁, h₂, Real.sin_neg, Real.sin_sub]
  dsimp [b]
  ring

theorem second_piece {t : ℝ} (ht₀ : heptagonL / 2 ≤ t) (ht₁ : t ≤ heptagonL) :
    g t = heptagonCircumradius * harmonic t - 1 / s := by
  have h₀ := support_vertex_cell 0 (t := t)
    (by linarith [heptagonL_pos]) ht₁
  have h₁ := support_vertex_cell 0 (t := t - heptagonL / 2)
    (by linarith [heptagonL_pos]) (by linarith [heptagonL_pos])
  have h₂ := support_arc_cell 0 (t := t + heptagonL / 2)
    (by linarith) (by linarith [heptagonL_pos])
  simp only [angle, Int.cast_zero, mul_zero, zero_add] at h₀ h₁ h₂
  unfold g f angularSupport
  change s * (support reuleauxHeptagon (normal t) - 1 / 2) -
    (support reuleauxHeptagon (normal (t - heptagonL / 2)) - 1 / 2) -
    (support reuleauxHeptagon (normal (t + heptagonL / 2)) - 1 / 2) = _
  rw [h₀, h₁, h₂, inv_s]
  calc
    _ = heptagonCircumradius *
        (s * Real.cos t + (Real.cos (t + heptagonL / 2 - heptagonP) -
          Real.cos (t - heptagonL / 2))) - s / 2 := by ring
    _ = _ := by rw [cosine_difference]; dsimp [harmonic, u, v]; ring

theorem value_at_half : g (heptagonL / 2) = junction := by
  rw [first_piece (by linarith [heptagonL_pos]) le_rfl]
  rfl

theorem value_at_l : g heptagonL = 0 := by
  rw [second_piece (by linarith [heptagonL_pos]) le_rfl]
  unfold harmonic u v heptagonCircumradius
  rw [inv_s]
  field_simp [ne_of_gt heptagon_cos_pos]
  <;> ring

theorem first_piece_bounds {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ heptagonL / 2) :
    d₀ ≤ g t ∧ g t ≤ junction := by
  have hcₗ : c ≤ Real.cos t := by
    apply Real.cos_le_cos_of_nonneg_of_le_pi ht₀
    · unfold heptagonL; linarith [Real.pi_pos]
    · exact ht₁
  have hcᵤ := Real.cos_le_one t
  have hA : heptagonCircumradius * (s - 2 * c) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos heptagonCircumradius_pos.le (by linarith [two_c_gt_s])
  have hl := mul_le_mul_of_nonpos_left hcᵤ hA
  have hu := mul_le_mul_of_nonpos_left hcₗ hA
  rw [first_piece ht₀ ht₁]
  unfold d₀ junction
  constructor <;> nlinarith

theorem harmonic_circle (t : ℝ) : harmonic t ^ 2 + slope t ^ 2 = u ^ 2 + v ^ 2 := by
  have hu := congrArg (fun q : ℝ => u ^ 2 * q) (Real.cos_sq_add_sin_sq t)
  have hv := congrArg (fun q : ℝ => v ^ 2 * q) (Real.cos_sq_add_sin_sq t)
  unfold harmonic slope
  nlinarith

theorem harmonic_le_amplitude (t : ℝ) : harmonic t ≤ amplitude := by
  have hs : amplitude ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
  have ha : 0 ≤ amplitude := Real.sqrt_nonneg _
  nlinarith [harmonic_circle t, sq_nonneg (slope t)]

theorem harmonic_pos {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ heptagonL) :
    0 < harmonic t := by
  have hc : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], lt_of_le_of_lt ht₁ heptagonL_lt_pi_div_two⟩
  have hs : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht₀
    (by linarith [heptagonL_lt_pi_div_two, Real.pi_pos])
  exact add_pos_of_pos_of_nonneg (mul_pos u_pos hc) (mul_nonneg v_pos.le hs)

theorem second_piece_upper {t : ℝ} (ht₀ : heptagonL / 2 ≤ t) (ht₁ : t ≤ heptagonL) :
    g t ≤ peak := by
  rw [second_piece ht₀ ht₁]
  exact sub_le_sub_right
    (mul_le_mul_of_nonneg_left (harmonic_le_amplitude t) heptagonCircumradius_pos.le) _

theorem harmonic_interpolation (a d t : ℝ) (h : Real.sin (d - a) ≠ 0) :
    harmonic t = (Real.sin (d - t) / Real.sin (d - a)) * harmonic a +
      (Real.sin (t - a) / Real.sin (d - a)) * harmonic d := by
  have he := congrArg (fun x : Plane => u * x 0 + v * x 1)
    (normal_interpolation a d t h)
  simpa [normal, harmonic, mul_add, add_mul, mul_assoc, mul_left_comm, mul_comm,
    add_assoc, add_left_comm, add_comm] using he

theorem second_piece_nonneg {t : ℝ}
    (ht₀ : heptagonL / 2 ≤ t) (ht₁ : t ≤ heptagonL) : 0 ≤ g t := by
  have hab : 0 < heptagonL - heptagonL / 2 := by linarith [heptagonL_pos]
  have hπ : heptagonL - heptagonL / 2 < Real.pi := by
    unfold heptagonL
    linarith [Real.pi_pos]
  obtain ⟨hA, hB, hsum⟩ := interpolation_weights hab hπ ht₀ ht₁
  have hd := Real.sin_pos_of_pos_of_lt_pi hab hπ
  have hi := harmonic_interpolation (heptagonL / 2) heptagonL t (ne_of_gt hd)
  have hleft : 1 / s ≤ heptagonCircumradius * harmonic (heptagonL / 2) := by
    have he := second_piece (t := heptagonL / 2) le_rfl (by linarith [heptagonL_pos])
    rw [value_at_half] at he
    linarith [junction_pos]
  have hright : 1 / s ≤ heptagonCircumradius * harmonic heptagonL := by
    have he := second_piece (t := heptagonL) (by linarith [heptagonL_pos]) le_rfl
    rw [value_at_l] at he
    linarith
  have hpa := mul_le_mul_of_nonneg_left hleft hA
  have hpb := mul_le_mul_of_nonneg_left hright hB
  have hps := mul_le_mul_of_nonneg_right hsum (le_of_lt (one_div_pos.mpr s_pos))
  rw [second_piece ht₀ ht₁]
  nlinarith [congrArg (fun q : ℝ => heptagonCircumradius * q) hi]

theorem local_abs_bound {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ heptagonL) : |g t| ≤ peak := by
  apply abs_le.mpr
  by_cases ht : t ≤ heptagonL / 2
  · obtain ⟨hl, hu⟩ := first_piece_bounds ht₀ ht
    have hj := second_piece_upper (t := heptagonL / 2) le_rfl (by linarith [heptagonL_pos])
    rw [value_at_half] at hj
    exact ⟨zero_gt_neg_peak.le.trans hl, hu.trans hj⟩
  · have ht' : heptagonL / 2 ≤ t := le_of_not_ge ht
    exact ⟨(by linarith [second_piece_nonneg ht' ht₁, peak_pos]), second_piece_upper ht' ht₁⟩

theorem global_abs_bound (t : ℝ) : |g t| ≤ peak := by
  obtain ⟨q, hq, he⟩ := abs_g_periodic.exists_mem_Ico₀ p_pos t
  rw [he]
  by_cases hqL : q ≤ heptagonL
  · exact local_abs_bound hq.1 hqL
  · have hsym : |g (heptagonP - q)| = |g q| := by
      rw [show heptagonP - q = -q + heptagonP by ring, g_half_period, g_even, abs_neg]
    rw [← hsym]
    apply local_abs_bound
    · linarith [hq.2]
    · rw [p_eq_two_l]
      linarith

theorem slope_at_half : slope (heptagonL / 2) = b * (2 * c - s) := by
  have hcos : Real.cos heptagonL * c + Real.sin heptagonL * b = c := by
    have h := Real.cos_sub heptagonL (heptagonL / 2)
    rw [show heptagonL - heptagonL / 2 = heptagonL / 2 by ring] at h
    simpa only [c, b] using h.symm
  have hm := congrArg (fun q : ℝ => 2 * b * q) hcos
  unfold slope u v
  change (2 * Real.cos heptagonL * b) * c - (s - 2 * Real.sin heptagonL * b) * b = _
  nlinarith

theorem slope_at_l : slope heptagonL = 2 * b * (1 - s * c) := by
  have hcircle := congrArg (fun q : ℝ => 2 * b * q)
    (Real.sin_sq_add_cos_sq heptagonL)
  have hsin := congrArg (fun q : ℝ => s * q) half_sin
  unfold slope u v
  nlinarith

theorem peak_attained : ∃ t ∈ Icc (heptagonL / 2) heptagonL, g t = peak := by
  have hl : 0 < slope (heptagonL / 2) := by
    rw [slope_at_half]
    exact mul_pos b_pos (sub_pos.mpr two_c_gt_s)
  have hu : slope heptagonL < 0 := by
    rw [slope_at_l]
    exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) b_pos) (by linarith [sc_gt_one])
  have hcont : Continuous slope := by unfold slope; fun_prop
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc'
    (show heptagonL / 2 ≤ heptagonL by linarith [heptagonL_pos])
    hcont.continuousOn ⟨hu.le, hl.le⟩
  have hh : harmonic t = amplitude := by
    have hsq : amplitude ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
    have hhpos := harmonic_pos (t := t) (by linarith [ht.1, heptagonL_pos]) ht.2
    have he := harmonic_circle t
    rw [ht0] at he
    have hapos : 0 ≤ amplitude := Real.sqrt_nonneg _
    nlinarith
  refine ⟨t, ht, ?_⟩
  rw [second_piece ht.1 ht.2, hh]
  rfl

/-- The symmetric two-piece functional is exactly the actual isosceles
oscillation, with a specified change of orientation variable. -/
theorem oscillation_eq (t : ℝ) : isoscelesOscillation heptagonBody t = g (t + Real.pi / 4) := by
  have hπ : angularSupport heptagonBody (t + Real.pi) = 1 - angularSupport heptagonBody t := by
    linarith [angularSupport_antipodal heptagonBody reuleauxHeptagon_constantWidth t]
  have h3 : angularSupport heptagonBody (t + 3 * Real.pi / 2) =
      1 - angularSupport heptagonBody (t + Real.pi / 2) := by
    have h := angularSupport_antipodal heptagonBody reuleauxHeptagon_constantWidth (t + Real.pi / 2)
    rw [show (t + Real.pi / 2) + Real.pi = t + 3 * Real.pi / 2 by ring] at h
    linarith
  have hright : angularSupport heptagonBody (t + Real.pi / 4 + heptagonL / 2) =
      angularSupport heptagonBody t := by
    have ha : t + Real.pi / 4 + heptagonL / 2 = t + 2 * heptagonP := by
      unfold heptagonL heptagonP
      ring
    rw [ha, support_periodic]
  have hleft : angularSupport heptagonBody (t + Real.pi / 4 - heptagonL / 2) =
      angularSupport heptagonBody (t + Real.pi / 2) := by
    have h := support_periodic (t + Real.pi / 4 - heptagonL / 2)
    have ha : (t + Real.pi / 4 - heptagonL / 2) + 2 * heptagonP =
        t + Real.pi / 2 := by unfold heptagonL heptagonP; ring
    rw [ha] at h
    exact h.symm
  unfold isoscelesOscillation isoscelesLeg SupportModel.leg SupportModel.legMean g f s
  rw [hπ, h3, hleft, hright]
  ring

end Linderholm.HeptagonIsosceles

namespace Linderholm

theorem heptagon_isoscelesAmplitude :
    isoscelesAmplitude heptagonBody = heptagonIsoscelesOscillation := by
  obtain ⟨hbound, q, hq⟩ := isoscelesAmplitude_spec heptagonBody reuleauxHeptagon_constantWidth
  obtain ⟨t, _, ht⟩ := HeptagonIsosceles.peak_attained
  have hl := hbound (t - Real.pi / 4)
  rw [HeptagonIsosceles.oscillation_eq,
    show t - Real.pi / 4 + Real.pi / 4 = t by ring, ht,
    abs_of_pos HeptagonIsosceles.peak_pos] at hl
  have hu := HeptagonIsosceles.global_abs_bound (q + Real.pi / 4)
  rw [← HeptagonIsosceles.oscillation_eq, hq] at hu
  rw [← HeptagonIsosceles.peak_eq_named]
  exact le_antisymm hu hl

theorem heptagon_isoscelesMinimumArea :
    isoscelesMinimumArea heptagonBody = isoscelesConstant * heptagonArea := by
  unfold isoscelesMinimumArea
  rw [heptagon_isoscelesAmplitude]
  have hmean : SupportModel.legMean = isoscelesBeta := by
    unfold SupportModel.legMean isoscelesBeta
    rw [show 1 / Real.sqrt 2 = Real.sqrt 2 / 2 from HeptagonIsosceles.inv_s]
  rw [hmean]
  unfold isoscelesConstant
  field_simp [ne_of_gt heptagonArea_pos]
  <;> ring

/-- Every actual containing isosceles right triangle satisfies the exact
reference lower bound, and a geometric triangle attains equality. -/
theorem heptagon_isosceles_exact :
    IsoscelesExtremal heptagonBody isoscelesConstant ∧
      ∃ T : RightTriangle, T.Isosceles ∧ T.Contains reuleauxHeptagon ∧
        T.area = isoscelesConstant * heptagonArea := by
  obtain ⟨hlower, T, hi, hc, ha⟩ :=
    exact_isosceles_minimum heptagonBody reuleauxHeptagon_constantWidth
  rw [heptagon_isoscelesMinimumArea] at hlower ha
  refine ⟨?_, T, hi, hc, ha⟩
  intro S hS hcontains
  have harea : heptagonBody.area = heptagonArea := reuleauxHeptagon_area
  rw [harea]
  exact hlower S hS hcontains

theorem isoscelesConstant_best : IsoscelesBestConstant isoscelesConstant :=
  isosceles_best_of_extremal heptagonBody_positiveConstantWidth heptagon_isosceles_exact.1

end Linderholm
