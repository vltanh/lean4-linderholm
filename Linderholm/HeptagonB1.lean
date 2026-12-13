/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.HeptagonSeventhApproximation
public import Linderholm.TriangleArea

/-!
# The actual unequal-leg contact configuration

For every aspect parameter in the whole rational root bracket, the smaller
stationary orientation lies strictly inside the intended three-contact cell.
The support expression there is evaluated on the actual seven-disk body.
This produces actual containing triangles with the scalar profile's area.
It does not assume that all minimizing triangles belong to this cell.

-/

@[expose] public section
noncomputable section

open Set

namespace Linderholm.HeptagonRight

open HeptagonSupport

def numerator (t a : ℝ) : ℝ := SupportTriangles.numerator heptagonBody t a
def rootArea (z : ℝ) : ℝ := heptagonNumerator z ^ 2 / (2 * z)
def orientationRatio (z : ℝ) : ℝ := heptagonE / (z - heptagonD)
def orientation (z : ℝ) : ℝ := Real.arctan (orientationRatio z)

def B1 (t a : ℝ) : Prop :=
  heptagonL < t ∧ t < 2 * heptagonL ∧
    5 * heptagonL < t + a ∧ t + a < 7 * heptagonL

theorem numerator_complement (t a : ℝ) :
    numerator t a = Real.cos a + Real.sin a + angularSupport heptagonBody (t + a) -
      Real.cos a * angularSupport heptagonBody t -
      Real.sin a * angularSupport heptagonBody (t + Real.pi / 2) := by
  rw [numerator, SupportTriangles.numerator_eq_supportModel]
  have h₁ := angularSupport_antipodal heptagonBody reuleauxHeptagon_constantWidth t
  have h₂ := angularSupport_antipodal heptagonBody reuleauxHeptagon_constantWidth
    (t + Real.pi / 2)
  rw [show t + Real.pi / 2 + Real.pi = t + 3 * Real.pi / 2 by ring] at h₂
  have he₁ : angularSupport heptagonBody (t + Real.pi) =
      1 - angularSupport heptagonBody t := by linarith
  have he₂ : angularSupport heptagonBody (t + 3 * Real.pi / 2) =
      1 - angularSupport heptagonBody (t + Real.pi / 2) := by linarith
  change angularSupport heptagonBody (t + a) +
    Real.cos a * angularSupport heptagonBody (t + Real.pi) +
    Real.sin a * angularSupport heptagonBody (t + 3 * Real.pi / 2) = _
  rw [he₁, he₂]
  ring

theorem de_shift_identities :
    heptagonCircumradius * (Real.cos (2 * heptagonL) - Real.cos (6 * heptagonL)) =
      heptagonD ∧
    heptagonCircumradius * (Real.sin (6 * heptagonL) - Real.sin (2 * heptagonL)) =
      heptagonE := by
  have hc : Real.cos (2 * heptagonL) - Real.cos (6 * heptagonL) =
      2 * Real.sin (4 * heptagonL) * Real.sin (2 * heptagonL) := by
    rw [Real.cos_sub_cos,
      show (2 * heptagonL + 6 * heptagonL) / 2 = 4 * heptagonL by ring,
      show (2 * heptagonL - 6 * heptagonL) / 2 = -(2 * heptagonL) by ring,
      Real.sin_neg]
    ring
  have hs : Real.sin (6 * heptagonL) - Real.sin (2 * heptagonL) =
      2 * Real.cos (4 * heptagonL) * Real.sin (2 * heptagonL) := by
    calc
      _ = Real.sin (4 * heptagonL + 2 * heptagonL) -
          Real.sin (4 * heptagonL - 2 * heptagonL) := by
        congr 1 <;> congr 1 <;> ring
      _ = _ := by rw [Real.sin_add, Real.sin_sub]; ring
  constructor
  · rw [hc, Real.sin_two_mul]
    unfold heptagonCircumradius heptagonD
    rw [p_eq_two_l]
    field_simp [ne_of_gt heptagon_cos_pos]
    <;> ring
  · rw [hs, Real.sin_two_mul]
    unfold heptagonCircumradius heptagonE
    rw [p_eq_two_l]
    field_simp [ne_of_gt heptagon_cos_pos]
    <;> ring

theorem six_l_complements :
    Real.sin (6 * heptagonL) = Real.cos heptagonL ∧
      Real.cos (6 * heptagonL) = Real.sin heptagonL := by
  rw [show 6 * heptagonL = Real.pi / 2 - heptagonL by unfold heptagonL; ring,
    Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  exact ⟨rfl, rfl⟩

theorem b1_formula_closed {t a : ℝ}
    (ht₀ : heptagonL ≤ t) (ht₁ : t ≤ 2 * heptagonL)
    (ha₀ : 5 * heptagonL ≤ t + a) (ha₁ : t + a ≤ 7 * heptagonL) :
    numerator t a = 1 + Real.sin a +
      (Real.cos a * heptagonD - Real.sin a) * Real.cos t -
      Real.cos a * heptagonE * Real.sin t := by
  have h₀ := support_arc_cell 0 (t := t) ht₀ (by linarith [heptagonL_pos])
  have hq := support_vertex_cell 2 (t := t - heptagonL)
    (by linarith [heptagonL_pos]) (by linarith)
  have ha := support_arc_cell 1 (t := t + a - 4 * heptagonL)
    (by linarith) (by linarith)
  have hang₂ : angle 2 + (t - heptagonL) = t + Real.pi / 2 := by
    unfold angle heptagonP heptagonL
    norm_num
    ring
  have hang₁ : angle 1 + (t + a - 4 * heptagonL) = t + a := by
    unfold angle heptagonP heptagonL
    norm_num
    ring
  simp only [angle, Int.cast_zero, mul_zero, zero_add] at h₀
  rw [hang₂] at hq
  rw [hang₁, p_eq_two_l,
    show t + a - 4 * heptagonL - 2 * heptagonL = t + a - 6 * heptagonL by ring] at ha
  rw [p_eq_two_l] at h₀
  rw [numerator_complement]
  change Real.cos a + Real.sin a + support reuleauxHeptagon (normal (t + a)) -
    Real.cos a * support reuleauxHeptagon (normal t) -
    Real.sin a * support reuleauxHeptagon (normal (t + Real.pi / 2)) = _
  rw [h₀, hq, ha, Real.cos_sub, Real.cos_sub, Real.cos_sub, Real.cos_add, Real.sin_add]
  obtain ⟨hd, he⟩ := de_shift_identities
  obtain ⟨hs6, hc6⟩ := six_l_complements
  have hR : 2 * heptagonCircumradius * Real.cos heptagonL = 1 := by
    unfold heptagonCircumradius
    field_simp [ne_of_gt heptagon_cos_pos]
  rw [hc6] at hd
  rw [hs6] at he
  rw [hs6, hc6]
  nlinarith [congrArg (fun q : ℝ => Real.cos a * Real.cos t * q) hd,
    congrArg (fun q : ℝ => Real.cos a * Real.sin t * q) he,
    congrArg (fun q : ℝ => Real.sin a * Real.cos t * q) hR]

theorem e_bounds : (275 / 1000 : ℝ) < heptagonE ∧ heptagonE < 283 / 1000 := by
  obtain ⟨haₗ, haᵤ⟩ := HeptagonRoot.a_bounds
  obtain ⟨hdₗ, hdᵤ⟩ := HeptagonRoot.d_bounds
  have hpos := heptagonE_pos
  have hid := heptagonDE_identity
  constructor <;> nlinarith

theorem orientationRatio_bounds {z : ℝ}
    (hzₗ : 111 / 100 ≤ z) (hzᵤ : z ≤ 113 / 100) :
    (1 / 3 : ℝ) < orientationRatio z ∧ orientationRatio z < 2 / 5 := by
  have hd : 0 < z - heptagonD := by linarith [HeptagonRoot.d_bounds.2]
  unfold orientationRatio
  constructor
  · apply (lt_div_iff₀ hd).2
    linarith [e_bounds.1, HeptagonRoot.d_bounds.1]
  · apply (div_lt_iff₀ hd).2
    linarith [e_bounds.2, HeptagonRoot.d_bounds.2]

theorem arctan_tan_small {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < Real.pi / 2) :
    Real.arctan (Real.tan t) = t :=
  Real.arctan_tan (by linarith [Real.pi_pos]) ht₁

theorem tan_three_l_lt : Real.tan (3 * heptagonL) < 9 / 10 := by
  have hx₀ : 0 ≤ 3 * heptagonL := by linarith [heptagonL_pos]
  have hxᵤ : 3 * heptagonL < 675 / 1000 := by linarith [HeptagonRoot.angle_bounds.2]
  have hs := Real.sin_le hx₀
  have hc : 1 - (3 * heptagonL) ^ 2 / 2 ≤ Real.cos (3 * heptagonL) :=
    Real.one_sub_sq_div_two_le_cos
  have hsquare : (3 * heptagonL) ^ 2 ≤ (675 / 1000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hx₀ hxᵤ.le 2
  have hcₗ : (3 / 4 : ℝ) < Real.cos (3 * heptagonL) := by nlinarith
  rw [Real.tan_eq_sin_div_cos]
  apply (div_lt_iff₀ (by linarith : 0 < Real.cos (3 * heptagonL))).2
  linarith

theorem tan_four_l_gt : (113 / 100 : ℝ) < Real.tan (4 * heptagonL) := by
  have hx₀ : 0 ≤ 4 * heptagonL := by linarith [heptagonL_pos]
  have hxₗ : (897 / 1000 : ℝ) < 4 * heptagonL := by linarith [HeptagonRoot.angle_bounds.1]
  have hxᵤ : 4 * heptagonL < 898 / 1000 := by linarith [HeptagonRoot.angle_bounds.2]
  have hs := Real.sin_ge_sub_cube hx₀
  have hcube := pow_le_pow_left₀ hx₀ hxᵤ.le 3
  have hsₗ : (77 / 100 : ℝ) < Real.sin (4 * heptagonL) := by norm_num at hcube; linarith
  have hc₀ : 0 < Real.cos (4 * heptagonL) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> unfold heptagonL <;> linarith [Real.pi_pos]
  have hcᵤ : Real.cos (4 * heptagonL) < 65 / 100 := by
    nlinarith [Real.sin_sq_add_cos_sq (4 * heptagonL)]
  rw [Real.tan_eq_sin_div_cos]
  apply (lt_div_iff₀ hc₀).2
  linarith

theorem aspect_in_strip {z : ℝ}
    (hzₗ : 111 / 100 ≤ z) (hzᵤ : z ≤ 113 / 100) :
    3 * heptagonL < heptagonAlpha z ∧ heptagonAlpha z < 4 * heptagonL := by
  have h3 := arctan_tan_small (t := 3 * heptagonL)
    (by linarith [heptagonL_pos]) (by unfold heptagonL; linarith [Real.pi_pos])
  have h4 := arctan_tan_small (t := 4 * heptagonL)
    (by linarith [heptagonL_pos]) (by unfold heptagonL; linarith [Real.pi_pos])
  unfold heptagonAlpha
  constructor
  · rw [← h3]
    exact Real.arctan_strictMono (by linarith [tan_three_l_lt])
  · rw [← h4]
    exact Real.arctan_strictMono (by linarith [tan_four_l_gt])

theorem orientation_in_strip {z : ℝ}
    (hzₗ : 111 / 100 ≤ z) (hzᵤ : z ≤ 113 / 100) :
    heptagonL < orientation z ∧ orientation z < 2 * heptagonL := by
  obtain ⟨hrₗ, hrᵤ⟩ := orientationRatio_bounds hzₗ hzᵤ
  have hl : Real.tan heptagonL < 1 / 3 := by
    rw [Real.tan_eq_sin_div_cos]
    apply (div_lt_iff₀ heptagon_cos_pos).2
    linarith [HeptagonRoot.sin_bounds.2, HeptagonRoot.cos_bounds.1]
  have hu : 2 / 5 < Real.tan (2 * heptagonL) := by
    have h := Real.lt_tan (x := 2 * heptagonL) (by linarith [heptagonL_pos])
      (by unfold heptagonL; linarith [Real.pi_pos])
    linarith [HeptagonRoot.angle_bounds.1]
  have h₁ := arctan_tan_small heptagonL_pos heptagonL_lt_pi_div_two
  have h₂ := arctan_tan_small (t := 2 * heptagonL)
    (by linarith [heptagonL_pos]) (by unfold heptagonL; linarith [Real.pi_pos])
  unfold orientation
  constructor
  · rw [← h₁]
    exact Real.arctan_strictMono (hl.trans hrₗ)
  · rw [← h₂]
    exact Real.arctan_strictMono (hrᵤ.trans hu)

theorem feasible_b1 {z : ℝ} (hzₗ : 111 / 100 ≤ z) (hzᵤ : z ≤ 113 / 100) :
    B1 (orientation z) (heptagonAlpha z) := by
  obtain ⟨ht₀, ht₁⟩ := orientation_in_strip hzₗ hzᵤ
  obtain ⟨hrₗ, hrᵤ⟩ := orientationRatio_bounds hzₗ hzᵤ
  have hzpos : 0 < z := by linarith
  have hmulₗ : (37 / 100 : ℝ) < z * orientationRatio z := by
    have h := mul_lt_mul_of_pos_left hrₗ hzpos
    nlinarith
  have hmulᵤ : z * orientationRatio z < 1 := by
    have h := mul_lt_mul_of_pos_left hrᵤ hzpos
    nlinarith
  have hfrac : (433 / 189 : ℝ) < (z + orientationRatio z) / (1 - z * orientationRatio z) := by
    apply (lt_div_iff₀ (sub_pos.mpr hmulᵤ)).2
    linarith
  have htanp : 11 / 25 < Real.tan (2 * heptagonL) := by
    have h := Real.lt_tan (x := 2 * heptagonL) (by linarith [heptagonL_pos])
      (by unfold heptagonL; linarith [Real.pi_pos])
    linarith [HeptagonRoot.angle_bounds.1]
  have htan5 : Real.tan (5 * heptagonL) < 25 / 11 := by
    rw [show 5 * heptagonL = Real.pi / 2 - 2 * heptagonL by unfold heptagonL; ring,
      Real.tan_pi_div_two_sub, inv_eq_one_div]
    apply (div_lt_iff₀ (by linarith : 0 < Real.tan (2 * heptagonL))).2
    linarith
  have htaninv := arctan_tan_small (t := 5 * heptagonL)
    (by linarith [heptagonL_pos]) (by unfold heptagonL; linarith [Real.pi_pos])
  have hsum : orientation z + heptagonAlpha z =
      Real.arctan ((z + orientationRatio z) / (1 - z * orientationRatio z)) := by
    unfold orientation heptagonAlpha
    rw [add_comm, Real.arctan_add hmulᵤ]
  refine ⟨ht₀, ht₁, ?_, ?_⟩
  · rw [hsum, ← htaninv]
    exact Real.arctan_strictMono (by linarith)
  · unfold orientation heptagonAlpha
    have h := Real.arctan_add_arctan_lt_pi_div_two hmulᵤ
    unfold heptagonL
    linarith

theorem orientation_components {z : ℝ}
    (hzₗ : 111 / 100 ≤ z) (hzᵤ : z ≤ 113 / 100) :
    Real.cos (orientation z) = (z - heptagonD) / HeptagonRoot.V z ∧
      Real.sin (orientation z) = heptagonE / HeptagonRoot.V z := by
  have hd : 0 < z - heptagonD := by linarith [HeptagonRoot.d_bounds.2]
  have hv := HeptagonRoot.v_pos z
  have hsqrt : Real.sqrt (1 + orientationRatio z ^ 2) =
      HeptagonRoot.V z / (z - heptagonD) := by
    have he : 1 + orientationRatio z ^ 2 =
        (HeptagonRoot.V z / (z - heptagonD)) ^ 2 := by
      unfold orientationRatio
      rw [div_pow, div_pow, HeptagonRoot.v_sq, heptagon_radicand_eq]
      field_simp [ne_of_gt hd]
      <;> ring
    rw [he, Real.sqrt_sq_eq_abs, abs_of_pos (div_pos hv hd)]
  unfold orientation
  rw [Real.cos_arctan, Real.sin_arctan, hsqrt]
  constructor
  · field_simp [ne_of_gt hd, ne_of_gt hv]
  · unfold orientationRatio
    field_simp [ne_of_gt hd, ne_of_gt hv]

/-- The stationary scalar profile is the numerator of a genuine contact
configuration on the actual body, throughout the root bracket. -/
theorem numerator_at_orientation {z : ℝ}
    (hzₗ : 111 / 100 ≤ z) (hzᵤ : z ≤ 113 / 100) :
    numerator (orientation z) (heptagonAlpha z) = heptagonH z := by
  obtain ⟨ht₀, ht₁, ha₀, ha₁⟩ := feasible_b1 hzₗ hzᵤ
  rw [b1_formula_closed ht₀.le ht₁.le ha₀.le ha₁.le]
  obtain ⟨hc, hs⟩ := orientation_components hzₗ hzᵤ
  rw [hc, hs]
  unfold heptagonAlpha
  rw [Real.cos_arctan, Real.sin_arctan]
  have hu := HeptagonRoot.u_pos z
  have hv := HeptagonRoot.v_pos z
  change 1 + z / HeptagonRoot.U z +
      (1 / HeptagonRoot.U z * heptagonD - z / HeptagonRoot.U z) *
        ((z - heptagonD) / HeptagonRoot.V z) -
      1 / HeptagonRoot.U z * heptagonE * (heptagonE / HeptagonRoot.V z) =
    (HeptagonRoot.U z + z - HeptagonRoot.V z) / HeptagonRoot.U z
  field_simp [ne_of_gt hu, ne_of_gt hv]
  nlinarith [HeptagonRoot.v_sq z, heptagonDE_identity]

theorem profile_area_identity {z : ℝ} (hz : 0 < z) :
    rootArea z = rightConstantAt z * heptagonArea := by
  rw [rightConstantAt_formula]
  unfold rootArea
  field_simp [ne_of_gt hz, ne_of_gt heptagonArea_pos]
  <;> ring

/-- An actual triangle attains the displayed profile. This is feasibility,
not the separate global-optimality claim. -/
theorem exists_profile_triangle {z : ℝ}
    (hzₗ : 111 / 100 ≤ z) (hzᵤ : z ≤ 113 / 100) :
    ∃ T : RightTriangle, T.Contains reuleauxHeptagon ∧ T.area = rootArea z := by
  have hz : 0 < z := by linarith
  have hc : 0 < Real.cos (heptagonAlpha z) := Real.cos_arctan_pos z
  have hs : 0 < Real.sin (heptagonAlpha z) := Real.sin_arctan_pos.mpr hz
  have hw : HasConstantWidth heptagonBody.carrier 1 := reuleauxHeptagon_constantWidth
  let T := SupportTriangles.triangle heptagonBody (by norm_num : (0 : ℝ) < 1)
    hw (orientation z) (heptagonAlpha z) hc hs
  refine ⟨T, SupportTriangles.contains heptagonBody (by norm_num)
    hw (orientation z) (heptagonAlpha z) hc hs, ?_⟩
  dsimp only [T]
  rw [SupportTriangles.triangle_area]
  change numerator (orientation z) (heptagonAlpha z) ^ 2 / heptagonS z = rootArea z
  rw [numerator_at_orientation hzₗ hzᵤ, heptagonS_formula]
  unfold heptagonH rootArea heptagonNumerator
  rw [div_pow, Real.sq_sqrt (by nlinarith [sq_nonneg z])]
  field_simp [ne_of_gt hz, show 1 + z ^ 2 ≠ 0 by nlinarith [sq_nonneg z]]
  <;> ring

open IntervalCertificate HeptagonEnclosures

theorem refined_d_bounds : (3479 / 10000 : ℝ) < heptagonD ∧ heptagonD < 348 / 1000 := by
  have hcheck : Expr.safe (smallBoxes 0) dExpr = true ∧
      3479 / 10000 < (Expr.bounds (smallBoxes 0) dExpr).lower ∧
      (Expr.bounds (smallBoxes 0) dExpr).upper < 348 / 1000 := by decide +kernel
  have h := Expr.bounds_sound (smallBoxes 0) (smallValues 0)
    (small_values_contained 0) dExpr hcheck.1
  have he : Expr.value (smallValues 0) dExpr = heptagonD := by
    rw [HeptagonRoot.d_double_angle]
    norm_num [Expr.value, dExpr, smallValues]
    <;> ring
  rw [he] at h
  constructor
  · apply lt_of_lt_of_le _ h.1
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hcheck.2.1
  · apply lt_of_le_of_lt h.2
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hcheck.2.2

def sinFourExpr : Expr :=
  4 * Expr.var 1 * Expr.var 2 * (2 * Expr.var 2 * Expr.var 2 - 1)

theorem fine_parameter_bounds :
    (19806 / 100000 : ℝ) < heptagonA₇ ∧ heptagonA₇ < 1981 / 10000 ∧
      heptagonD < 34795 / 100000 ∧
      (39091 / 50000 : ℝ) < Real.sin (4 * heptagonL) := by
  have hcheck : Expr.safe (smallBoxes 0) aExpr = true ∧
      Expr.safe (smallBoxes 0) dExpr = true ∧
      Expr.safe (smallBoxes 0) sinFourExpr = true ∧
      19806 / 100000 < (Expr.bounds (smallBoxes 0) aExpr).lower ∧
      (Expr.bounds (smallBoxes 0) aExpr).upper < 1981 / 10000 ∧
      (Expr.bounds (smallBoxes 0) dExpr).upper < 34795 / 100000 ∧
      39091 / 50000 < (Expr.bounds (smallBoxes 0) sinFourExpr).lower := by decide +kernel
  have ha := Expr.bounds_sound (smallBoxes 0) (smallValues 0)
    (small_values_contained 0) aExpr hcheck.1
  have hd := Expr.bounds_sound (smallBoxes 0) (smallValues 0)
    (small_values_contained 0) dExpr hcheck.2.1
  have hs := Expr.bounds_sound (smallBoxes 0) (smallValues 0)
    (small_values_contained 0) sinFourExpr hcheck.2.2.1
  have hea : Expr.value (smallValues 0) aExpr = heptagonA₇ := by
    norm_num [Expr.value, aExpr, smallValues, heptagonA₇]
    <;> ring
  have hed : Expr.value (smallValues 0) dExpr = heptagonD := by
    rw [HeptagonRoot.d_double_angle]
    norm_num [Expr.value, dExpr, smallValues]
    <;> ring
  have hes : Expr.value (smallValues 0) sinFourExpr = Real.sin (4 * heptagonL) := by
    rw [show 4 * heptagonL = 2 * (2 * heptagonL) by ring,
      Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul]
    norm_num [Expr.value, sinFourExpr, smallValues]
    <;> ring
  rw [hea] at ha
  rw [hed] at hd
  rw [hes] at hs
  refine ⟨lt_of_lt_of_le ?_ ha.1, lt_of_le_of_lt ha.2 ?_,
    lt_of_le_of_lt hd.2 ?_, lt_of_lt_of_le ?_ hs.1⟩
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hcheck.2.2.2.1
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hcheck.2.2.2.2.1
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr hcheck.2.2.2.2.2.1
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr hcheck.2.2.2.2.2.2

theorem comparison_triangle_area_strong : rootArea (28 / 25) < (6017 / 5000 : ℝ) ^ 2 := by
  have hU := HeptagonRoot.u_pos (28 / 25)
  have hV := HeptagonRoot.v_pos (28 / 25)
  have hU2 := HeptagonRoot.u_sq (28 / 25)
  have hV2 := HeptagonRoot.v_sq (28 / 25)
  have hu : HeptagonRoot.U (28 / 25) < 150147 / 100000 := by nlinarith
  have hv : 82039 / 100000 < HeptagonRoot.V (28 / 25) := by
    nlinarith [fine_parameter_bounds.1, fine_parameter_bounds.2.2.1]
  have hNpos := heptagonNumerator_pos (show (0 : ℝ) < 28 / 25 by norm_num)
  have hNu : heptagonNumerator (28 / 25) < 45027 / 25000 := by
    change HeptagonRoot.U (28 / 25) + 28 / 25 - HeptagonRoot.V (28 / 25) < _
    linarith
  unfold rootArea
  norm_num
  nlinarith

theorem comparison_triangle_area : rootArea (28 / 25) < (301 / 250 : ℝ) ^ 2 := by
  have hU := HeptagonRoot.u_pos (28 / 25)
  have hV := HeptagonRoot.v_pos (28 / 25)
  have hU2 := HeptagonRoot.u_sq (28 / 25)
  have hV2 := HeptagonRoot.v_sq (28 / 25)
  have hu : HeptagonRoot.U (28 / 25) < 15015 / 10000 := by nlinarith
  have hv : 8202 / 10000 < HeptagonRoot.V (28 / 25) := by
    nlinarith [refined_d_bounds.2, HeptagonRoot.a_bounds.1]
  have hNpos := heptagonNumerator_pos (show (0 : ℝ) < 28 / 25 by norm_num)
  have hNu : heptagonNumerator (28 / 25) < 18013 / 10000 := by
    change HeptagonRoot.U (28 / 25) + 28 / 25 - HeptagonRoot.V (28 / 25) < _
    linarith
  unfold rootArea
  norm_num
  nlinarith

theorem exists_comparison_triangle :
    ∃ T : RightTriangle, T.Contains reuleauxHeptagon ∧ T.area < (301 / 250 : ℝ) ^ 2 := by
  obtain ⟨T, hc, ha⟩ := exists_profile_triangle (z := 28 / 25) (by norm_num) (by norm_num)
  exact ⟨T, hc, ha.trans_lt comparison_triangle_area⟩

end Linderholm.HeptagonRight
