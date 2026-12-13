/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.HeptagonAspectExclusion

/-!
# Direct exclusion of the three-vertex contact cell

The entire A cell has normalized area parameter greater than 6017/5000,
whereas an actual B1 triangle has parameter below that rational threshold.
This direct comparison replaces the manuscript's moving stationary-branch
argument. Its only scalar calculation is a quadratic endpoint comparison
after squaring twice; no minimizer or differentiability assumption is needed.

Uncompiled draft.
-/

@[expose] public section
noncomputable section

open Set

namespace Linderholm.HeptagonRight

open HeptagonSupport

theorem acute_of_strip {a : ℝ} (ha : 3 * heptagonL < a ∧ a < 4 * heptagonL) :
    a ∈ Ioo 0 (Real.pi / 2) := by
  constructor
  · linarith [heptagonL_pos]
  · unfold heptagonL at ha
    linarith [Real.pi_pos]

theorem sin_double_strip {a : ℝ} (ha : 3 * heptagonL < a ∧ a < 4 * heptagonL) :
    (9749 / 10000 : ℝ) < Real.sin (2 * a) ∧ Real.sin (2 * a) ≤ 1 := by
  have hacute := acute_of_strip ha
  have hx : |a - Real.pi / 4| < cutoff := by
    apply abs_lt.mpr
    unfold cutoff heptagonL at *
    constructor <;> linarith
  have hden := (deviation_identities hacute).2.2.2.1
  have hc : Real.cos heptagonL ≤ Real.cos (2 * |a - Real.pi / 4|) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (by unfold heptagonL; linarith [Real.pi_pos])
      (by unfold cutoff at hx; linarith)
  exact ⟨by rw [hden]; exact HeptagonRoot.cos_bounds.1.trans_le hc,
    Real.sin_le_one _⟩

theorem cosecant_bounds {a : ℝ} (ha : 3 * heptagonL < a ∧ a < 4 * heptagonL) :
    (1 : ℝ) ≤ 1 / Real.sin (2 * a) ∧ 1 / Real.sin (2 * a) ≤ 5129 / 5000 := by
  obtain ⟨hl, hu⟩ := sin_double_strip ha
  have hd : 0 < Real.sin (2 * a) := by linarith
  constructor
  · apply (le_div_iff₀ hd).2
    linarith
  · apply (div_le_iff₀ hd).2
    linarith

theorem numerator_gt_one_in_strip {a : ℝ}
    (ha : 3 * heptagonL < a ∧ a < 4 * heptagonL) (t : ℝ) : 1 < numerator t a := by
  have hacute := acute_of_strip ha
  have hc : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hacute.1, Real.pi_pos], hacute.2⟩
  have hs : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi hacute.1
    (by linarith [hacute.2, Real.pi_pos])
  have hden := (sin_double_strip ha).1
  rw [Real.sin_two_mul] at hden
  have hsum : (7 / 5 : ℝ) < Real.cos a + Real.sin a := by
    nlinarith [Real.sin_sq_add_cos_sq a]
  have hbound := HeptagonSeventh.numerator_lower_bound t a hc.le hs.le
  have hsin := Real.abs_sin_le_one (4 * a)
  unfold HeptagonSeventh.amplitude HeptagonSeventh.numeratorError at hbound
  change 1 < SupportTriangles.numerator heptagonBody t a
  nlinarith

theorem tan_three_l_gt : (79 / 100 : ℝ) < Real.tan (3 * heptagonL) := by
  have hx₀ : 0 ≤ 3 * heptagonL := by linarith [heptagonL_pos]
  have hxₗ : (6731 / 10000 : ℝ) < 3 * heptagonL := by linarith [HeptagonRoot.angle_bounds.1]
  have hxᵤ : 3 * heptagonL < 674 / 1000 := by linarith [HeptagonRoot.angle_bounds.2]
  have hs := Real.sin_ge_sub_cube hx₀
  have hcube := pow_le_pow_left₀ hx₀ hxᵤ.le 3
  have hsₗ : (622 / 1000 : ℝ) < Real.sin (3 * heptagonL) := by norm_num at hcube; linarith
  have hc₀ : 0 < Real.cos (3 * heptagonL) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> unfold heptagonL <;> linarith [Real.pi_pos]
  have hcᵤ : Real.cos (3 * heptagonL) < 784 / 1000 := by
    nlinarith [Real.sin_sq_add_cos_sq (3 * heptagonL)]
  rw [Real.tan_eq_sin_div_cos]
  apply (lt_div_iff₀ hc₀).2
  linarith

theorem tan_strip_lower {a : ℝ} (ha : 3 * heptagonL < a ∧ a < 4 * heptagonL) :
    (79 / 100 : ℝ) < Real.tan a := by
  have hacute := acute_of_strip ha
  have h₁ := arctan_tan_small (t := 3 * heptagonL)
    (by linarith [heptagonL_pos]) (by unfold heptagonL; linarith [Real.pi_pos])
  have h₂ := arctan_tan_small hacute.1 hacute.2
  have htan : Real.tan (3 * heptagonL) < Real.tan a := by
    apply Real.arctan_lt_arctan_iff.mp
    rw [h₁, h₂]
    exact ha.1
  exact tan_three_l_gt.trans htan

theorem a_coefficient_identities :
    heptagonCircumradius * (Real.cos (4 * heptagonL) - 1) =
      -2 * Real.sin heptagonL * Real.sin (2 * heptagonL) ∧
    heptagonCircumradius * Real.sin (4 * heptagonL) =
      2 * Real.sin heptagonL * Real.cos (2 * heptagonL) ∧
    heptagonCircumradius * (Real.sin (4 * heptagonL) - Real.cos heptagonL) =
      -2 * Real.sin heptagonL ^ 2 ∧
    heptagonCircumradius * (-Real.cos (4 * heptagonL) - Real.sin heptagonL) =
      -2 * Real.sin heptagonL * Real.cos heptagonL := by
  have hs2 := Real.sin_two_mul heptagonL
  have hc4 : Real.cos (4 * heptagonL) - 1 = -2 * Real.sin (2 * heptagonL) ^ 2 := by
    rw [show 4 * heptagonL = 2 * (2 * heptagonL) by ring, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (2 * heptagonL)]
  have hs4 : Real.sin (4 * heptagonL) =
      2 * Real.sin (2 * heptagonL) * Real.cos (2 * heptagonL) := by
    rw [show 4 * heptagonL = 2 * (2 * heptagonL) by ring, Real.sin_two_mul]
  have hc5 : Real.cos (5 * heptagonL) = Real.sin (2 * heptagonL) := by
    rw [show 5 * heptagonL = Real.pi / 2 - 2 * heptagonL by unfold heptagonL; ring,
      Real.cos_pi_div_two_sub]
  have hsdiff : Real.sin (4 * heptagonL) - Real.cos heptagonL =
      -2 * Real.sin (2 * heptagonL) * Real.sin heptagonL := by
    rw [← six_l_complements.1]
    calc
      _ = Real.sin (5 * heptagonL - heptagonL) -
          Real.sin (5 * heptagonL + heptagonL) := by congr 1 <;> congr 1 <;> ring
      _ = _ := by rw [Real.sin_sub, Real.sin_add, hc5]; ring
  have hcsum : -Real.cos (4 * heptagonL) - Real.sin heptagonL =
      -2 * Real.sin (2 * heptagonL) * Real.cos heptagonL := by
    rw [← six_l_complements.2]
    calc
      _ = -Real.cos (5 * heptagonL - heptagonL) -
          Real.cos (5 * heptagonL + heptagonL) := by congr 1 <;> congr 1 <;> ring
      _ = _ := by rw [Real.cos_sub, Real.cos_add, hc5]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hc4, hs2]
    unfold heptagonCircumradius
    field_simp [ne_of_gt heptagon_cos_pos]
    <;> ring
  · rw [hs4, hs2]
    unfold heptagonCircumradius
    field_simp [ne_of_gt heptagon_cos_pos]
    <;> ring
  · rw [hsdiff, hs2]
    unfold heptagonCircumradius
    field_simp [ne_of_gt heptagon_cos_pos]
    <;> ring
  · rw [hcsum, hs2]
    unfold heptagonCircumradius
    field_simp [ne_of_gt heptagon_cos_pos]
    <;> ring

def aOscillation (t a : ℝ) : ℝ :=
  2 * Real.sin heptagonL *
    (Real.cos a * Real.sin (t - 2 * heptagonL) - Real.sin a * Real.sin (t + heptagonL))
def aCompanion (t a : ℝ) : ℝ :=
  2 * Real.sin heptagonL *
    (Real.cos a * Real.cos (t - 2 * heptagonL) - Real.sin a * Real.cos (t + heptagonL))

theorem a_formula_closed {t a : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ heptagonL)
    (ha : 3 * heptagonL < a ∧ a < 4 * heptagonL) :
    numerator t a = Real.cos a + Real.sin a + aOscillation t a := by
  have h₀ := support_vertex_cell 0 (t := t) (by linarith [heptagonL_pos]) ht₁
  have hq := support_vertex_cell 2 (t := t - heptagonL) (by linarith) (by linarith [heptagonL_pos])
  have hh := support_vertex_cell 1 (t := t + a - 4 * heptagonL) (by linarith [ha.1]) (by linarith [ha.2])
  have hqangle : angle 2 + (t - heptagonL) = t + Real.pi / 2 := by
    unfold angle heptagonP heptagonL
    norm_num
    ring
  have hhangle : angle 1 + (t + a - 4 * heptagonL) = t + a := by
    unfold angle heptagonP heptagonL
    norm_num
    ring
  simp only [angle, Int.cast_zero, mul_zero, zero_add] at h₀
  rw [hqangle] at hq
  rw [hhangle] at hh
  rw [numerator_complement]
  change Real.cos a + Real.sin a + support reuleauxHeptagon (normal (t + a)) -
    Real.cos a * support reuleauxHeptagon (normal t) -
    Real.sin a * support reuleauxHeptagon (normal (t + Real.pi / 2)) = _
  rw [h₀, hq, hh]
  obtain ⟨h₁, h₂, h₃, h₄⟩ := a_coefficient_identities
  unfold aOscillation
  rw [Real.cos_sub, Real.cos_add, Real.sin_add, Real.cos_sub,
    Real.sin_sub, Real.sin_add]
  nlinarith [congrArg (fun q : ℝ => Real.cos a * Real.cos t * q) h₁,
    congrArg (fun q : ℝ => Real.cos a * Real.sin t * q) h₂,
    congrArg (fun q : ℝ => Real.sin a * Real.cos t * q) h₃,
    congrArg (fun q : ℝ => Real.sin a * Real.sin t * q) h₄]

theorem a_circle (t a : ℝ) :
    aOscillation t a ^ 2 + aCompanion t a ^ 2 =
      heptagonA₇ * (1 - Real.sin (4 * heptagonL) * Real.sin (2 * a)) := by
  have hcross : Real.cos (t - 2 * heptagonL) * Real.cos (t + heptagonL) +
      Real.sin (t - 2 * heptagonL) * Real.sin (t + heptagonL) = Real.sin (4 * heptagonL) := by
    rw [← Real.cos_sub,
      show (t - 2 * heptagonL) - (t + heptagonL) = -(3 * heptagonL) by ring,
      Real.cos_neg,
      show 3 * heptagonL = Real.pi / 2 - 4 * heptagonL by unfold heptagonL; ring,
      Real.cos_pi_div_two_sub]
  have h₁ := congrArg (fun q : ℝ => 4 * Real.sin heptagonL ^ 2 * Real.cos a ^ 2 * q)
    (Real.sin_sq_add_cos_sq (t - 2 * heptagonL))
  have h₂ := congrArg (fun q : ℝ => 4 * Real.sin heptagonL ^ 2 * Real.sin a ^ 2 * q)
    (Real.sin_sq_add_cos_sq (t + heptagonL))
  have h₃ := congrArg (fun q : ℝ => 8 * Real.sin heptagonL ^ 2 * Real.cos a * Real.sin a * q) hcross
  have h₄ := congrArg (fun q : ℝ => 4 * Real.sin heptagonL ^ 2 * q) (Real.sin_sq_add_cos_sq a)
  unfold aOscillation aCompanion heptagonA₇
  rw [Real.sin_two_mul]
  nlinarith

theorem a_oscillation_lower (t a : ℝ) :
    -Real.sqrt (heptagonA₇ * (1 - Real.sin (4 * heptagonL) * Real.sin (2 * a))) ≤
      aOscillation t a := by
  have hcircle := a_circle t a
  have hnonneg : 0 ≤ heptagonA₇ * (1 - Real.sin (4 * heptagonL) * Real.sin (2 * a)) := by
    nlinarith [sq_nonneg (aOscillation t a), sq_nonneg (aCompanion t a)]
  have hs := Real.sq_sqrt hnonneg
  have hp := Real.sqrt_nonneg (heptagonA₇ * (1 - Real.sin (4 * heptagonL) * Real.sin (2 * a)))
  nlinarith [sq_nonneg (aCompanion t a)]

/-- Exact rational quadratic check after squaring the proposed lower bound
twice. This works uniformly on the entire aspect strip. -/
theorem relaxed_a_bound {w : ℝ} (hw₀ : 1 ≤ w) (hw₁ : w ≤ 5129 / 5000) :
    (6017 / 5000 : ℝ) < Real.sqrt (1 + w) -
      Real.sqrt ((1981 / 10000 : ℝ) * (w - 39091 / 50000)) := by
  let A : ℝ := 1981 / 10000
  let k : ℝ := 39091 / 50000
  let q : ℝ := 6017 / 5000
  let b : ℝ := 5129 / 5000
  let B : ℝ := 1 + w - A * (w - k) - q ^ 2
  let P : ℝ → ℝ := fun y => (1 + y - A * (y - k) - q ^ 2) ^ 2 - 4 * q ^ 2 * A * (y - k)
  have hfactor : (1 - A) ^ 2 * (w + b) +
      2 * (1 - A) * (1 + A * k - q ^ 2) - 4 * q ^ 2 * A ≤ 0 := by
    dsimp [A, k, q, b]
    linarith
  have hp := mul_nonneg_of_nonpos_of_nonpos (show w - b ≤ 0 by dsimp [b]; linarith) hfactor
  have hid : P w - P b = (w - b) * ((1 - A) ^ 2 * (w + b) +
      2 * (1 - A) * (1 + A * k - q ^ 2) - 4 * q ^ 2 * A) := by dsimp [P]; ring
  have hPb : 0 < P b := by norm_num [P, A, k, q, b]
  have hP : 0 < P w := by linarith
  have hB : 0 < B := by dsimp [B, A, k, q]; linarith
  have hR : 0 ≤ A * (w - k) := by dsimp [A, k]; nlinarith
  have hV := Real.sqrt_nonneg (A * (w - k))
  have hV2 := Real.sq_sqrt hR
  have hU := Real.sqrt_nonneg (1 + w)
  have hU2 := Real.sq_sqrt (show 0 ≤ 1 + w by linarith)
  have hgap : 2 * q * Real.sqrt (A * (w - k)) < B := by
    have hq : 0 < q := by norm_num [q]
    dsimp [P] at hP
    change 0 < B ^ 2 - 4 * q ^ 2 * A * (w - k) at hP
    nlinarith [congrArg (fun y : ℝ => 4 * q ^ 2 * y) hV2]
  change q < Real.sqrt (1 + w) - Real.sqrt (A * (w - k))
  dsimp [B] at hgap
  have hq : 0 < q := by norm_num [q]
  nlinarith

theorem exact_a_bound {w : ℝ} (hw₀ : 1 ≤ w) (hw₁ : w ≤ 5129 / 5000) :
    (6017 / 5000 : ℝ) < Real.sqrt (1 + w) -
      Real.sqrt (heptagonA₇ * (w - Real.sin (4 * heptagonL))) := by
  have hterm : 0 ≤ w - Real.sin (4 * heptagonL) := by linarith [Real.sin_le_one (4 * heptagonL)]
  have hrad : heptagonA₇ * (w - Real.sin (4 * heptagonL)) ≤
      (1981 / 10000 : ℝ) * (w - 39091 / 50000) :=
    mul_le_mul fine_parameter_bounds.2.1.le
      (by linarith [fine_parameter_bounds.2.2.2]) hterm (by norm_num)
  have hs := Real.sqrt_le_sqrt hrad
  exact (relaxed_a_bound hw₀ hw₁).trans_le (sub_le_sub_left hs _)

theorem a_area_lower {t a : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ heptagonL)
    (ha : 3 * heptagonL < a ∧ a < 4 * heptagonL) :
    (6017 / 5000 : ℝ) ^ 2 < numerator t a ^ 2 / Real.sin (2 * a) := by
  let d := Real.sin (2 * a)
  let w := 1 / d
  let r := Real.sqrt d
  let V := Real.sqrt (heptagonA₇ * (1 - Real.sin (4 * heptagonL) * d))
  have hd : 0 < d := by dsimp [d]; linarith [(sin_double_strip ha).1]
  have hr : 0 < r := Real.sqrt_pos.mpr hd
  have hr2 : r ^ 2 = d := Real.sq_sqrt hd.le
  obtain ⟨hw₀, hw₁⟩ := cosecant_bounds ha
  have hrad₁ : 0 ≤ heptagonA₇ * (1 - Real.sin (4 * heptagonL) * d) := by
    have h := a_circle t a
    dsimp [d]
    nlinarith [sq_nonneg (aOscillation t a), sq_nonneg (aCompanion t a)]
  have hV2 : V ^ 2 = heptagonA₇ * (1 - Real.sin (4 * heptagonL) * d) := Real.sq_sqrt hrad₁
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hsumpos : 0 ≤ Real.cos a + Real.sin a := by
    have hacute := acute_of_strip ha
    have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [hacute.1, Real.pi_pos], hacute.2⟩
    have hs := Real.sin_pos_of_pos_of_lt_pi hacute.1 (by linarith [hacute.2, Real.pi_pos])
    linarith
  have hsumSquare : (Real.cos a + Real.sin a) ^ 2 = 1 + d := by
    dsimp [d]
    rw [Real.sin_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq a]
  have hsum : (Real.cos a + Real.sin a) / r = Real.sqrt (1 + w) := by
    have hs : ((Real.cos a + Real.sin a) / r) ^ 2 = 1 + w := by
      rw [div_pow, hr2, hsumSquare]
      dsimp [w]
      field_simp [ne_of_gt hd]
      <;> ring
    have hw : 0 ≤ 1 + w := by dsimp [w]; positivity
    nlinarith [Real.sq_sqrt hw, Real.sqrt_nonneg (1 + w), div_nonneg hsumpos hr.le]
  have hrad₂ : 0 ≤ heptagonA₇ * (w - Real.sin (4 * heptagonL)) := by
    apply mul_nonneg heptagonA₇_pos.le
    have hw : 1 ≤ w := hw₀
    linarith [Real.sin_le_one (4 * heptagonL)]
  have hvnorm : V / r = Real.sqrt (heptagonA₇ * (w - Real.sin (4 * heptagonL))) := by
    have hs : (V / r) ^ 2 = heptagonA₇ * (w - Real.sin (4 * heptagonL)) := by
      rw [div_pow, hr2, hV2]
      dsimp [w]
      field_simp [ne_of_gt hd]
      <;> ring
    nlinarith [Real.sq_sqrt hrad₂, Real.sqrt_nonneg (heptagonA₇ * (w - Real.sin (4 * heptagonL))),
      div_nonneg hV hr.le]
  have hlower : (Real.cos a + Real.sin a - V) / r ≤ numerator t a / r := by
    apply div_le_div_of_nonneg_right _ hr.le
    rw [a_formula_closed ht₀ ht₁ ha]
    have h := a_oscillation_lower t a
    change -V ≤ aOscillation t a at h
    linarith
  rw [sub_div, hsum, hvnorm] at hlower
  have hq : (6017 / 5000 : ℝ) < numerator t a / r := (exact_a_bound hw₀ hw₁).trans_le hlower
  have he : (numerator t a / r) ^ 2 = numerator t a ^ 2 / Real.sin (2 * a) := by
    rw [div_pow, hr2]
  rw [← he]
  nlinarith

end Linderholm.HeptagonRight
