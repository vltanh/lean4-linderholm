/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.HeptagonB1
public import Linderholm.HeptagonIsoscelesScalar

/-!
# Restricting every minimizing heptagon aspect

The elementary seventh-harmonic support approximation gives a lower envelope
depending only on the distance from the isosceles aspect. Its derivative is
strictly positive beyond pi/28 by uniform rational bounds. A concrete B1
triangle has smaller area than that entire excluded region.

Consequently any supporting triangle no larger than this concrete comparison
triangle has aspect strictly between 3*pi/14 and 2*pi/7. There is no numerical
search or Fourier-series assumption in this reduction. Uncompiled draft.
-/

@[expose] public section
noncomputable section

open Set

namespace Linderholm.HeptagonRight

open HeptagonSupport HeptagonSeventh

def cutoff : ℝ := heptagonL / 2
def envelopeNumerator (x : ℝ) : ℝ :=
  (1 + Real.sqrt 2 * Real.cos x) / 2 - 2 * HeptagonSeventh.amplitude * Real.sin (4 * x) -
    numeratorError
def envelope (x : ℝ) : ℝ := envelopeNumerator x / Real.sqrt (Real.cos (2 * x))
def envelopeSlope (x : ℝ) : ℝ :=
  Real.sin x * ((1 - 2 * numeratorError) * Real.cos x + Real.sqrt 2 / 2) -
    4 * HeptagonSeventh.amplitude * Real.cos (2 * x) *
      (3 * Real.cos (2 * x) ^ 2 - 1)

theorem cutoff_pos : 0 < cutoff := by unfold cutoff; linarith [heptagonL_pos]

theorem cutoff_bounds :
    (11 / 100 : ℝ) < Real.sin cutoff ∧
      (9937 / 10000 : ℝ) < Real.cos cutoff := by
  have hb := HeptagonIsosceles.b_contains
  have hc := HeptagonIsosceles.c_contains
  norm_num [HeptagonIsosceles.bBox, HeptagonIsosceles.cBox] at hb hc
  change (11 / 100 : ℝ) < HeptagonIsosceles.b ∧
    (9937 / 10000 : ℝ) < HeptagonIsosceles.c
  constructor <;> linarith [hb.1, hc.1]

theorem cos_double_pos {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < Real.pi / 4) :
    0 < Real.cos (2 * x) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith [Real.pi_pos]

theorem envelopeSlope_pos {x : ℝ}
    (hx₀ : cutoff ≤ x) (hx₁ : x < Real.pi / 4) : 0 < envelopeSlope x := by
  have hxpos : 0 < x := cutoff_pos.trans_le hx₀
  have hs : Real.sin cutoff ≤ Real.sin x :=
    Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [cutoff_pos, Real.pi_pos]) (by linarith [Real.pi_pos]) hx₀
  have hs2 : Real.sin (2 * cutoff) ≤ Real.sin (2 * x) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [cutoff_pos, Real.pi_pos]) (by linarith) (by linarith)
  rw [Real.sin_two_mul] at hs2
  have hprod : (1089 / 10000 : ℝ) < Real.sin cutoff * Real.cos cutoff := by
    have h := mul_lt_mul_of_pos_left cutoff_bounds.2
      (lt_trans (by norm_num) cutoff_bounds.1)
    nlinarith [cutoff_bounds.1]
  have hsin : (11 / 100 : ℝ) < Real.sin x := cutoff_bounds.1.trans_le hs
  have hsin2 : (1089 / 5000 : ℝ) < Real.sin (2 * x) := by linarith
  have hc : 0 ≤ Real.cos (2 * x) := (cos_double_pos hxpos.le hx₁).le
  have hc₁ := Real.cos_le_one (2 * x)
  have hfactor : 0 ≤ 3 * Real.cos (2 * x) ^ 2 + 3 * Real.cos (2 * x) + 2 := by
    positivity
  have hpolynomial := mul_nonneg (sub_nonneg.mpr hc₁) hfactor
  have hterm : Real.cos (2 * x) * (3 * Real.cos (2 * x) ^ 2 - 1) ≤ 2 := by
    nlinarith
  have hsqrt : (7 / 10 : ℝ) < Real.sqrt 2 / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2 : ℝ)]
  have hm := mul_lt_mul_of_pos_right hsqrt (lt_trans (by norm_num) hsin)
  rw [Real.sin_two_mul] at hsin2
  unfold envelopeSlope HeptagonSeventh.amplitude numeratorError
  nlinarith

theorem envelope_hasDerivAt {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < Real.pi / 4) :
    HasDerivAt envelope
      (envelopeSlope x / Real.sqrt (Real.cos (2 * x)) ^ 3) x := by
  have hc := cos_double_pos hx₀ hx₁
  have hr := Real.sqrt_pos.mpr hc
  have hcos : HasDerivAt (fun y : ℝ => Real.cos (2 * y)) (-2 * Real.sin (2 * x)) x := by
    convert (Real.hasDerivAt_cos (2 * x)).comp x ((hasDerivAt_id x).const_mul 2) using 1
    · funext y
      rfl
    · ring
  have hsin : HasDerivAt (fun y : ℝ => Real.sin (4 * y)) (4 * Real.cos (4 * x)) x := by
    convert (Real.hasDerivAt_sin (4 * x)).comp x ((hasDerivAt_id x).const_mul 4) using 1
    · funext y
      rfl
    · ring
  have hn : HasDerivAt envelopeNumerator
      (-Real.sqrt 2 / 2 * Real.sin x - 8 * HeptagonSeventh.amplitude * Real.cos (4 * x)) x := by
    have h := ((((Real.hasDerivAt_cos x).const_mul (Real.sqrt 2)).const_add 1).div_const 2).sub
      (hsin.const_mul (2 * HeptagonSeventh.amplitude))
    convert h.sub_const numeratorError using 1 <;> first | rfl | ring
  have hroot := hcos.sqrt (ne_of_gt hc)
  convert hn.div hroot (ne_of_gt hr) using 1
  · rfl
  · have hsin2 := Real.sin_two_mul x
    have hcos2 := Real.cos_two_mul x
    have hsin4 : Real.sin (4 * x) = 2 * Real.sin (2 * x) * Real.cos (2 * x) := by
      rw [show 4 * x = 2 * (2 * x) by ring, Real.sin_two_mul]
    have hcos4 : Real.cos (4 * x) = 2 * Real.cos (2 * x) ^ 2 - 1 := by
      rw [show 4 * x = 2 * (2 * x) by ring, Real.cos_two_mul]
    have hid :
        (-Real.sqrt 2 / 2 * Real.sin x - 8 * HeptagonSeventh.amplitude * Real.cos (4 * x)) *
            Real.cos (2 * x) + envelopeNumerator x * Real.sin (2 * x) = envelopeSlope x := by
      have hcircle := Real.sin_sq_add_cos_sq (2 * x)
      unfold envelopeNumerator envelopeSlope
      rw [hcos4, hsin4, hsin2]
      rw [hsin2] at hcircle
      linear_combination
        -(Real.sqrt 2 * Real.sin x / 2) * hcos2 -
          (4 * HeptagonSeventh.amplitude * Real.cos (2 * x)) * hcircle
    let r := Real.sqrt (Real.cos (2 * x))
    have hr_ne : r ≠ 0 := ne_of_gt hr
    have hrsq : r ^ 2 = Real.cos (2 * x) := Real.sq_sqrt hc.le
    change envelopeSlope x / r ^ 3 =
      ((-Real.sqrt 2 / 2 * Real.sin x - 8 * HeptagonSeventh.amplitude * Real.cos (4 * x)) *
        r - envelopeNumerator x * (-2 * Real.sin (2 * x) / (2 * r))) / r ^ 2
    rw [← hid, ← hrsq]
    field_simp [hr_ne] <;> ring

theorem envelope_strictMono : StrictMonoOn envelope (Ico cutoff (Real.pi / 4)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico _ _) ?_ ?_
  · unfold envelope envelopeNumerator
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro x hx
      exact ne_of_gt (Real.sqrt_pos.mpr (cos_double_pos (cutoff_pos.le.trans hx.1) hx.2))
  · intro x hx
    have hx' : x ∈ Ico cutoff (Real.pi / 4) := interior_subset hx
    rw [(envelope_hasDerivAt (cutoff_pos.le.trans hx'.1) hx'.2).deriv]
    exact div_pos (envelopeSlope_pos hx'.1 hx'.2)
      (pow_pos (Real.sqrt_pos.mpr (cos_double_pos (cutoff_pos.le.trans hx'.1) hx'.2)) _)

theorem envelope_cutoff_gt : (301 / 250 : ℝ) < envelope cutoff := by
  have hroot : (7071 / 5000 : ℝ) < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2 : ℝ)]
  have hcpos : 0 < Real.cos cutoff := lt_trans (by norm_num) cutoff_bounds.2
  have hprod : (7071 / 5000 : ℝ) * (9937 / 10000) < Real.sqrt 2 * Real.cos cutoff := by
    have h := mul_lt_mul_of_pos_left cutoff_bounds.2 (lt_trans (by norm_num) hroot)
    nlinarith
  have hsine : 2 * HeptagonSeventh.amplitude * Real.sin (4 * cutoff) < 1 / 84 := by
    have h := Real.sin_le (show (0 : ℝ) ≤ 4 * cutoff by linarith [cutoff_pos])
    unfold cutoff heptagonL HeptagonSeventh.amplitude at *
    linarith [Real.pi_lt_d6]
  have hcos : Real.cos (2 * cutoff) = Real.cos heptagonL := by
    unfold cutoff
    congr 1
    ring
  have hdenarg : 0 < Real.cos (2 * cutoff) := by rw [hcos]; exact heptagon_cos_pos
  have hden := Real.sqrt_pos.mpr hdenarg
  have hden_sq := Real.sq_sqrt hdenarg.le
  have hden_upper : Real.sqrt (Real.cos (2 * cutoff)) < 79 / 80 := by
    rw [hcos] at *
    nlinarith [HeptagonRoot.cos_bounds.2]
  unfold envelope
  apply (lt_div_iff₀ hden).2
  unfold envelopeNumerator numeratorError
  nlinarith

theorem envelope_outside_gt {x : ℝ}
    (hx₀ : cutoff ≤ x) (hx₁ : x < Real.pi / 4) : (301 / 250 : ℝ) < envelope x := by
  apply envelope_cutoff_gt.trans_le
  exact envelope_strictMono.monotoneOn
    ⟨le_rfl, by unfold cutoff heptagonL; linarith [Real.pi_pos]⟩ ⟨hx₀, hx₁⟩ hx₀

theorem deviation_identities {a : ℝ} (ha : a ∈ Ioo 0 (Real.pi / 2)) :
    0 ≤ |a - Real.pi / 4| ∧ |a - Real.pi / 4| < Real.pi / 4 ∧
      Real.cos a + Real.sin a = Real.sqrt 2 * Real.cos |a - Real.pi / 4| ∧
      Real.sin (2 * a) = Real.cos (2 * |a - Real.pi / 4|) ∧
      |Real.sin (4 * a)| = Real.sin (4 * |a - Real.pi / 4|) := by
  have hx : |a - Real.pi / 4| < Real.pi / 4 := by
    apply abs_lt.mpr
    constructor <;> linarith [ha.1, ha.2]
  have hcosabs : Real.cos |a - Real.pi / 4| = Real.cos (a - Real.pi / 4) := by
    rcases le_total 0 (a - Real.pi / 4) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.cos_neg]
  have hsum : Real.cos a + Real.sin a = Real.sqrt 2 * Real.cos |a - Real.pi / 4| := by
    rw [hcosabs, Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
    nlinarith [congrArg (fun q : ℝ => q * Real.cos a)
        (Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)),
      congrArg (fun q : ℝ => q * Real.sin a)
        (Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num))]
  refine ⟨abs_nonneg _, hx, hsum, ?_, ?_⟩
  · rcases le_total (Real.pi / 4) a with h | h
    · rw [abs_of_nonneg (by linarith),
        show 2 * (a - Real.pi / 4) = -(Real.pi / 2 - 2 * a) by ring,
        Real.cos_neg, Real.cos_pi_div_two_sub]
    · rw [abs_of_nonpos (by linarith),
        show 2 * -(a - Real.pi / 4) = Real.pi / 2 - 2 * a by ring,
        Real.cos_pi_div_two_sub]
  · have hs : 0 ≤ Real.sin (4 * |a - Real.pi / 4|) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
    rcases le_total (Real.pi / 4) a with h | h
    · have ha' : 0 ≤ a - Real.pi / 4 := sub_nonneg.mpr h
      rw [abs_of_nonneg ha'] at hs ⊢
      have he : Real.sin (4 * a) = -Real.sin (4 * (a - Real.pi / 4)) := by
        conv_lhs => rw [show 4 * a = 4 * (a - Real.pi / 4) + Real.pi by ring]
        rw [Real.sin_add_pi]
      rw [he, abs_neg, abs_of_nonneg hs]
    · have ha' : a - Real.pi / 4 ≤ 0 := sub_nonpos.mpr h
      rw [abs_of_nonpos ha'] at hs ⊢
      have he : Real.sin (4 * a) = Real.sin (4 * -(a - Real.pi / 4)) := by
        conv_lhs => rw [show 4 * a = Real.pi - 4 * -(a - Real.pi / 4) by ring]
        rw [Real.sin_pi_sub]
      rw [he, abs_of_nonneg hs]

/-- Every aspect outside the narrow contact strip loses to a specific
feasible B1 triangle, uniformly in orientation. -/
theorem area_outside_gt {a : ℝ} (ha : a ∈ Ioo 0 (Real.pi / 2)) (t : ℝ)
    (hout : cutoff ≤ |a - Real.pi / 4|) :
    (301 / 250 : ℝ) ^ 2 < numerator t a ^ 2 / Real.sin (2 * a) := by
  obtain ⟨hx₀, hx₁, hsum, hden, hsin⟩ := deviation_identities ha
  have hc : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos, ha.1], ha.2⟩
  have hs : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha.1
    (by linarith [ha.2, Real.pi_pos])
  have hnum := HeptagonSeventh.numerator_lower_bound t a hc.le hs.le
  rw [show 1 + Real.cos a + Real.sin a = 1 + (Real.cos a + Real.sin a) by ring,
    hsum, hsin] at hnum
  change envelopeNumerator |a - Real.pi / 4| ≤ numerator t a at hnum
  have hcos := cos_double_pos hx₀ hx₁
  have hroot := Real.sqrt_pos.mpr hcos
  have hq : (301 / 250 : ℝ) < numerator t a / Real.sqrt (Real.cos (2 * |a - Real.pi / 4|)) :=
    (envelope_outside_gt hout hx₁).trans_le
      (div_le_div_of_nonneg_right hnum hroot.le)
  have he : (numerator t a / Real.sqrt (Real.cos (2 * |a - Real.pi / 4|))) ^ 2 =
      numerator t a ^ 2 / Real.sin (2 * a) := by
    rw [div_pow, Real.sq_sqrt hcos.le, hden]
  rw [← he]
  nlinarith

theorem small_area_aspect {t a : ℝ} (ha : a ∈ Ioo 0 (Real.pi / 2))
    (harea : numerator t a ^ 2 / Real.sin (2 * a) ≤ rootArea (28 / 25)) :
    3 * heptagonL < a ∧ a < 4 * heptagonL := by
  have hx : |a - Real.pi / 4| < cutoff := by
    by_contra h
    have hbad := area_outside_gt ha t (le_of_not_gt h)
    linarith [comparison_triangle_area]
  obtain ⟨hl, hu⟩ := abs_lt.mp hx
  unfold cutoff heptagonL at *
  constructor <;> linarith

end Linderholm.HeptagonRight
