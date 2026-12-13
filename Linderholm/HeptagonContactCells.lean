/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.HeptagonA
public import Linderholm.ConstantWidthRegularity
public import Linderholm.HarmonicCellMinima

/-!
# Exhausting all heptagon contact cells

At a fixed admissible aspect the actual support numerator attains a global
orientation minimum. Its closed B0, C, and D0 cells are excluded by the
harmonic-cell lemma, including every switch endpoint. The A cell is excluded
by its strict numerical gap. The two remaining open cells are related by an
exact reflection, leaving the genuine B1 configuration. Uncompiled draft.
-/

@[expose] public section
noncomputable section

open Set

namespace Linderholm.HeptagonRight

open HeptagonSupport

theorem support_period_four_l (t : ℝ) :
    angularSupport heptagonBody (t + 4 * heptagonL) = angularSupport heptagonBody t := by
  simpa only [p_eq_two_l, show 2 * (2 * heptagonL) = 4 * heptagonL by ring]
    using support_periodic t

theorem numerator_periodic (a : ℝ) : Function.Periodic (fun t => numerator t a) (4 * heptagonL) := by
  intro t
  change numerator (t + 4 * heptagonL) a = numerator t a
  rw [numerator_complement, numerator_complement,
    show t + 4 * heptagonL + a = (t + a) + 4 * heptagonL by ring,
    show t + 4 * heptagonL + Real.pi / 2 = (t + Real.pi / 2) + 4 * heptagonL by ring,
    support_period_four_l, support_period_four_l, support_period_four_l]

theorem numerator_differentiable (a : ℝ) : Differentiable ℝ (fun t => numerator t a) := by
  have hh : Differentiable ℝ (angularSupport heptagonBody) :=
    fun t => (angularSupport_hasDerivAt heptagonBody reuleauxHeptagon_constantWidth t).differentiableAt
  have he : (fun t => numerator t a) = fun t =>
      Real.cos a + Real.sin a + angularSupport heptagonBody (t + a) -
        Real.cos a * angularSupport heptagonBody t -
        Real.sin a * angularSupport heptagonBody (t + Real.pi / 2) :=
    funext (fun t => numerator_complement t a)
  rw [he]
  fun_prop

theorem orientation_minimum (a : ℝ) :
    ∃ t ∈ Ico 0 (4 * heptagonL), ∀ u : ℝ, numerator t a ≤ numerator u a := by
  have hp : 0 < 4 * heptagonL := by linarith [heptagonL_pos]
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn
    (s := Icc 0 (4 * heptagonL)) ⟨0, le_rfl, hp.le⟩
    (numerator_differentiable a).continuous.continuousOn
  obtain ⟨t, ht, hxt⟩ := (numerator_periodic a).exists_mem_Ico₀ hp x
  refine ⟨t, ht, ?_⟩
  intro u
  obtain ⟨v, hv, huv⟩ := (numerator_periodic a).exists_mem_Ico₀ hp u
  rw [← hxt, huv]
  exact hmin ⟨hv.1, hv.2.le⟩

theorem support_vertex_absolute (k : ℤ) {t : ℝ}
    (hl : angle k - heptagonL ≤ t) (hu : t ≤ angle k + heptagonL) :
    angularSupport heptagonBody t = heptagonCircumradius * Real.cos (t - angle k) := by
  have h := support_vertex_cell k (t := t - angle k) (by linarith) (by linarith)
  change support reuleauxHeptagon (normal t) = _
  simpa only [show angle k + (t - angle k) = t by ring] using h

theorem support_arc_absolute (k : ℤ) {t : ℝ}
    (hl : angle k + heptagonL ≤ t) (hu : t ≤ angle k + 3 * heptagonL) :
    angularSupport heptagonBody t =
      1 - heptagonCircumradius * Real.cos (t - angle k - heptagonP) := by
  have h := support_arc_cell k (t := t - angle k) (by linarith) (by linarith)
  change support reuleauxHeptagon (normal t) = _
  simpa only [show angle k + (t - angle k) = t by ring] using h

theorem angle_zero : angle 0 = 0 := by simp [angle]
theorem angle_one : angle 1 = 4 * heptagonL := by norm_num [angle, p_eq_two_l]; ring
theorem angle_two : angle 2 = 8 * heptagonL := by norm_num [angle, p_eq_two_l]; ring
theorem pi_half_eq : Real.pi / 2 = 7 * heptagonL := by unfold heptagonL; ring

def b0Value (t a : ℝ) : ℝ := Real.sin a +
  heptagonCircumradius * Real.cos (t + a - 4 * heptagonL) +
  heptagonCircumradius * Real.cos a * Real.cos (t - 2 * heptagonL) -
  heptagonCircumradius * Real.sin a * Real.cos (t - heptagonL)

def cValue (t a : ℝ) : ℝ := 1 -
  heptagonCircumradius * Real.cos (t + a - 6 * heptagonL) +
  heptagonCircumradius * Real.cos a * Real.cos (t - 2 * heptagonL) +
  heptagonCircumradius * Real.sin a * Real.cos (t - 3 * heptagonL)

def d0Value (t a : ℝ) : ℝ := Real.cos a +
  heptagonCircumradius * Real.cos (t + a - 8 * heptagonL) -
  heptagonCircumradius * Real.cos a * Real.cos (t - 4 * heptagonL) +
  heptagonCircumradius * Real.sin a * Real.cos (t - 3 * heptagonL)

theorem b0_formula_closed {t a : ℝ}
    (ha : 3 * heptagonL < a ∧ a < 4 * heptagonL)
    (ht : t ∈ Icc heptagonL (5 * heptagonL - a)) : numerator t a = b0Value t a := by
  have h₀ := support_arc_absolute 0 (t := t)
    (by rw [angle_zero]; linarith [ht.1])
    (by rw [angle_zero]; linarith [ht.2, ha.1, heptagonL_pos])
  have hq := support_vertex_absolute 2 (t := t + Real.pi / 2)
    (by rw [angle_two, pi_half_eq]; linarith [ht.1, heptagonL_pos])
    (by rw [angle_two, pi_half_eq]; linarith [ht.2, ha.1])
  have hh := support_vertex_absolute 1 (t := t + a)
    (by rw [angle_one]; linarith [ht.1, ha.1, heptagonL_pos])
    (by rw [angle_one]; linarith [ht.2])
  rw [numerator_complement, h₀, hq, hh, angle_zero, angle_one, angle_two, pi_half_eq, p_eq_two_l]
  rw [sub_zero, show t + 7 * heptagonL - 8 * heptagonL = t - heptagonL by ring]
  dsimp [b0Value]
  ring

theorem c_formula_closed {t a : ℝ}
    (ha : 3 * heptagonL < a ∧ a < 4 * heptagonL)
    (ht : t ∈ Icc (2 * heptagonL) (3 * heptagonL)) : numerator t a = cValue t a := by
  have h₀ := support_arc_absolute 0 (t := t)
    (by rw [angle_zero]; linarith [ht.1, heptagonL_pos])
    (by rw [angle_zero]; linarith [ht.2])
  have hq := support_arc_absolute 2 (t := t + Real.pi / 2)
    (by rw [angle_two, pi_half_eq]; linarith [ht.1])
    (by rw [angle_two, pi_half_eq]; linarith [ht.2, heptagonL_pos])
  have hh := support_arc_absolute 1 (t := t + a)
    (by rw [angle_one]; linarith [ht.1, ha.1])
    (by rw [angle_one]; linarith [ht.2, ha.2])
  rw [numerator_complement, h₀, hq, hh, angle_zero, angle_one, angle_two, pi_half_eq, p_eq_two_l]
  rw [sub_zero,
    show t + 7 * heptagonL - 8 * heptagonL - 2 * heptagonL = t - 3 * heptagonL by ring,
    show t + a - 4 * heptagonL - 2 * heptagonL = t + a - 6 * heptagonL by ring]
  dsimp [cValue]
  ring

theorem d0_formula_closed {t a : ℝ}
    (ha : 3 * heptagonL < a ∧ a < 4 * heptagonL)
    (ht : t ∈ Icc (7 * heptagonL - a) (4 * heptagonL)) : numerator t a = d0Value t a := by
  have h₀ := support_vertex_absolute 1 (t := t)
    (by rw [angle_one]; linarith [ht.1, ha.2])
    (by rw [angle_one]; linarith [ht.2, heptagonL_pos])
  have hq := support_arc_absolute 2 (t := t + Real.pi / 2)
    (by rw [angle_two, pi_half_eq]; linarith [ht.1, ha.2, heptagonL_pos])
    (by rw [angle_two, pi_half_eq]; linarith [ht.2])
  have hh := support_vertex_absolute 2 (t := t + a)
    (by rw [angle_two]; linarith [ht.1])
    (by rw [angle_two]; linarith [ht.2, ha.2, heptagonL_pos])
  rw [numerator_complement, h₀, hq, hh, angle_one, angle_two, pi_half_eq, p_eq_two_l]
  rw [show t + 7 * heptagonL - 8 * heptagonL - 2 * heptagonL = t - 3 * heptagonL by ring]
  dsimp [d0Value]
  ring

theorem b0_harmonic (a : ℝ) : ∃ A B : ℝ,
    ∀ t, b0Value t a = HarmonicCell.value (Real.sin a) A B t := by
  refine ⟨heptagonCircumradius * (Real.cos (a - 4 * heptagonL) +
      Real.cos a * Real.cos (2 * heptagonL) - Real.sin a * Real.cos heptagonL),
    heptagonCircumradius * (-Real.sin (a - 4 * heptagonL) +
      Real.cos a * Real.sin (2 * heptagonL) - Real.sin a * Real.sin heptagonL), ?_⟩
  intro t
  unfold b0Value HarmonicCell.value
  rw [show t + a - 4 * heptagonL = t + (a - 4 * heptagonL) by ring,
    Real.cos_add t (a - 4 * heptagonL), Real.cos_sub t (2 * heptagonL),
    Real.cos_sub t heptagonL]
  ring

theorem c_harmonic (a : ℝ) : ∃ A B : ℝ,
    ∀ t, cValue t a = HarmonicCell.value 1 A B t := by
  refine ⟨heptagonCircumradius * (-Real.cos (a - 6 * heptagonL) +
      Real.cos a * Real.cos (2 * heptagonL) + Real.sin a * Real.cos (3 * heptagonL)),
    heptagonCircumradius * (Real.sin (a - 6 * heptagonL) +
      Real.cos a * Real.sin (2 * heptagonL) + Real.sin a * Real.sin (3 * heptagonL)), ?_⟩
  intro t
  unfold cValue HarmonicCell.value
  rw [show t + a - 6 * heptagonL = t + (a - 6 * heptagonL) by ring,
    Real.cos_add t (a - 6 * heptagonL), Real.cos_sub t (2 * heptagonL),
    Real.cos_sub t (3 * heptagonL)]
  ring

theorem d0_harmonic (a : ℝ) : ∃ A B : ℝ,
    ∀ t, d0Value t a = HarmonicCell.value (Real.cos a) A B t := by
  refine ⟨heptagonCircumradius * (Real.cos (a - 8 * heptagonL) -
      Real.cos a * Real.cos (4 * heptagonL) + Real.sin a * Real.cos (3 * heptagonL)),
    heptagonCircumradius * (-Real.sin (a - 8 * heptagonL) -
      Real.cos a * Real.sin (4 * heptagonL) + Real.sin a * Real.sin (3 * heptagonL)), ?_⟩
  intro t
  unfold d0Value HarmonicCell.value
  rw [show t + a - 8 * heptagonL = t + (a - 8 * heptagonL) by ring,
    Real.cos_add t (a - 8 * heptagonL), Real.cos_sub t (4 * heptagonL),
    Real.cos_sub t (3 * heptagonL)]
  ring

theorem no_b0_minimum {t a : ℝ}
    (ha : 3 * heptagonL < a ∧ a < 4 * heptagonL)
    (ht : t ∈ Icc heptagonL (5 * heptagonL - a)) :
    ¬ (∀ u, numerator t a ≤ numerator u a) := by
  obtain ⟨A, B, hform⟩ := b0_harmonic a
  apply HarmonicCell.not_global_minimum_of_constant_le_one
    (by linarith [ha.2]) (by unfold heptagonL at *; linarith [ha.1, Real.pi_pos]) ht
    (numerator_differentiable a t) (A := A) (B := B) ?_ (Real.sin_le_one a)
    (numerator_gt_one_in_strip ha t)
  intro u hu
  exact (b0_formula_closed ha hu).trans (hform u)

theorem no_c_minimum {t a : ℝ}
    (ha : 3 * heptagonL < a ∧ a < 4 * heptagonL)
    (ht : t ∈ Icc (2 * heptagonL) (3 * heptagonL)) :
    ¬ (∀ u, numerator t a ≤ numerator u a) := by
  obtain ⟨A, B, hform⟩ := c_harmonic a
  apply HarmonicCell.not_global_minimum_of_constant_le_one
    (by linarith [heptagonL_pos]) (by unfold heptagonL; linarith [Real.pi_pos]) ht
    (numerator_differentiable a t) (A := A) (B := B) ?_ (le_refl 1)
    (numerator_gt_one_in_strip ha t)
  intro u hu
  exact (c_formula_closed ha hu).trans (hform u)

theorem no_d0_minimum {t a : ℝ}
    (ha : 3 * heptagonL < a ∧ a < 4 * heptagonL)
    (ht : t ∈ Icc (7 * heptagonL - a) (4 * heptagonL)) :
    ¬ (∀ u, numerator t a ≤ numerator u a) := by
  obtain ⟨A, B, hform⟩ := d0_harmonic a
  apply HarmonicCell.not_global_minimum_of_constant_le_one
    (by linarith [ha.1]) (by unfold heptagonL at *; linarith [ha.2, Real.pi_pos]) ht
    (numerator_differentiable a t) (A := A) (B := B) ?_ (Real.cos_le_one a)
    (numerator_gt_one_in_strip ha t)
  intro u hu
  exact (d0_formula_closed ha hu).trans (hform u)

theorem numerator_reflection (t a : ℝ) :
    numerator (5 * heptagonL - t) (Real.pi / 2 - a) = numerator t a := by
  have h₁ : angularSupport heptagonBody ((5 * heptagonL - t) + (Real.pi / 2 - a)) =
      angularSupport heptagonBody (t + a) := by
    rw [pi_half_eq,
      show (5 * heptagonL - t) + (7 * heptagonL - a) =
        ((-(t + a) + 4 * heptagonL) + 4 * heptagonL) + 4 * heptagonL by ring,
      support_period_four_l, support_period_four_l, support_period_four_l, support_even]
  have h₂ : angularSupport heptagonBody (5 * heptagonL - t) =
      angularSupport heptagonBody (t + Real.pi / 2) := by
    rw [show 5 * heptagonL - t = -(t - heptagonL) + 4 * heptagonL by ring,
      support_period_four_l, support_even, pi_half_eq,
      show t + 7 * heptagonL = ((t - heptagonL) + 4 * heptagonL) + 4 * heptagonL by ring,
      support_period_four_l, support_period_four_l]
  have h₃ : angularSupport heptagonBody ((5 * heptagonL - t) + Real.pi / 2) =
      angularSupport heptagonBody t := by
    rw [pi_half_eq,
      show (5 * heptagonL - t) + 7 * heptagonL =
        ((-t + 4 * heptagonL) + 4 * heptagonL) + 4 * heptagonL by ring,
      support_period_four_l, support_period_four_l, support_period_four_l, support_even]
  rw [numerator_complement, numerator_complement,
    Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, h₁, h₂, h₃]
  ring

theorem reflected_aspect_strip {a : ℝ} (ha : 3 * heptagonL < a ∧ a < 4 * heptagonL) :
    3 * heptagonL < Real.pi / 2 - a ∧ Real.pi / 2 - a < 4 * heptagonL := by
  rw [pi_half_eq]
  constructor <;> linarith [ha.1, ha.2]

theorem minimizer_contact {t a : ℝ}
    (ha : 3 * heptagonL < a ∧ a < 4 * heptagonL) (ht : t ∈ Ico 0 (4 * heptagonL))
    (hmin : ∀ u, numerator t a ≤ numerator u a)
    (hsmall : numerator t a ^ 2 / Real.sin (2 * a) ≤ rootArea (28 / 25)) :
    B1 t a ∨ B1 (5 * heptagonL - t) (Real.pi / 2 - a) := by
  by_cases hA : t ≤ heptagonL
  · have hgap := a_area_lower ht.1 hA ha
    exact False.elim (by linarith [comparison_triangle_area_strong])
  have htL : heptagonL < t := lt_of_not_ge hA
  by_cases ht2 : t < 2 * heptagonL
  · by_cases hb : t + a ≤ 5 * heptagonL
    · exact False.elim (no_b0_minimum ha ⟨htL.le, by linarith⟩ hmin)
    · left
      exact ⟨htL, ht2, lt_of_not_ge hb, by linarith [ha.2, heptagonL_pos]⟩
  have ht2' : 2 * heptagonL ≤ t := le_of_not_gt ht2
  by_cases ht3 : t ≤ 3 * heptagonL
  · exact False.elim (no_c_minimum ha ⟨ht2', ht3⟩ hmin)
  have ht3' : 3 * heptagonL < t := lt_of_not_ge ht3
  by_cases hd : 7 * heptagonL ≤ t + a
  · exact False.elim (no_d0_minimum ha ⟨by linarith, ht.2.le⟩ hmin)
  · right
    unfold B1
    rw [pi_half_eq]
    exact ⟨by linarith [ht.2], by linarith, by linarith,
      by linarith [ha.1, heptagonL_pos]⟩

end Linderholm.HeptagonRight
