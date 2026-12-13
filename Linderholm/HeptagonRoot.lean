/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.AspectGeometry

/-!
# The exact heptagon aspect root

The defining stationarity equation has exactly one root
on `[79/100, ∞)`, and that root lies in `(111/100, 113/100)`. The explicit
aspect profile has its unique minimum there on the same half-line.

All bounds in this module concern the actual trigonometric constants. The
input enclosures are proved from `Real.pi_gt_d6`, `Real.pi_lt_d6`,
`Real.sin_bound`, and the double-angle identity. No transcendental box,
root existence, numerical sign, or monotonicity assertion is an assumption.
Identifying this explicit profile with all geometric heptagon enclosures
is a separate geometric task.
-/

@[expose] public section
noncomputable section

open Set

namespace Linderholm
namespace HeptagonRoot

/-- A deliberately coarse interval; its endpoints are exact rationals. -/
theorem angle_bounds :
    (22439 / 100000 : ℝ) < heptagonL ∧
      heptagonL < (22441 / 100000 : ℝ) := by
  constructor <;> unfold heptagonL <;>
    linarith [Real.pi_gt_d6, Real.pi_lt_d6]

theorem sin_bounds :
    (22250 / 100000 : ℝ) < Real.sin heptagonL ∧
      Real.sin heptagonL < (22254 / 100000 : ℝ) := by
  obtain ⟨hl, hu⟩ := angle_bounds
  have hn := heptagonL_pos.le
  have hcₗ : (22439 / 100000 : ℝ) ^ 3 ≤ heptagonL ^ 3 :=
    pow_le_pow_left₀ (by norm_num) hl.le 3
  have hcᵤ : heptagonL ^ 3 ≤ (22441 / 100000 : ℝ) ^ 3 :=
    pow_le_pow_left₀ hn hu.le 3
  have h5 : heptagonL ^ 5 ≤ (225 / 1000 : ℝ) ^ 5 :=
    pow_le_pow_left₀ hn (by linarith) 5
  have hlower := Real.sin_ge_sub_cube hn
  have herr := Real.sin_bound
    (show |heptagonL| ≤ 1 by rw [abs_of_nonneg hn]; linarith)
  rw [abs_of_nonneg hn] at herr
  have hupper := (abs_le.mp herr).2
  constructor <;> norm_num at hcₗ hcᵤ h5 ⊢ <;> linarith

theorem cos_bounds :
    (9749 / 10000 : ℝ) < Real.cos heptagonL ∧
      Real.cos heptagonL < (975 / 1000 : ℝ) := by
  obtain ⟨hsₗ, hsᵤ⟩ := sin_bounds
  have hidentity := Real.sin_sq_add_cos_sq heptagonL
  have hc := heptagon_cos_pos
  constructor <;> nlinarith

theorem a_bounds :
    (198 / 1000 : ℝ) < heptagonA₇ ∧
      heptagonA₇ < (199 / 1000 : ℝ) := by
  obtain ⟨hl, hu⟩ := sin_bounds
  unfold heptagonA₇
  constructor <;> nlinarith

theorem d_double_angle :
    heptagonD = 8 * Real.sin heptagonL ^ 2 *
      Real.cos heptagonL * (2 * Real.cos heptagonL ^ 2 - 1) := by
  have hangle : 2 * heptagonP = 2 * (2 * heptagonL) := by
    unfold heptagonP heptagonL
    ring
  unfold heptagonD
  rw [hangle, Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul]
  ring

theorem d_bounds :
    (347 / 1000 : ℝ) < heptagonD ∧
      heptagonD < (349 / 1000 : ℝ) := by
  obtain ⟨hsₗ, hsᵤ⟩ := sin_bounds
  obtain ⟨hcₗ, hcᵤ⟩ := cos_bounds
  have hs2ₗ : (22250 / 100000 : ℝ) ^ 2 ≤ Real.sin heptagonL ^ 2 := by
    nlinarith
  have hs2ᵤ : Real.sin heptagonL ^ 2 ≤ (22254 / 100000 : ℝ) ^ 2 := by
    nlinarith
  have hc2ₗ : (9749 / 10000 : ℝ) ^ 2 ≤ Real.cos heptagonL ^ 2 := by
    nlinarith
  have hc2ᵤ : Real.cos heptagonL ^ 2 ≤ (975 / 1000 : ℝ) ^ 2 := by
    nlinarith
  have hfpos : 0 ≤ 2 * Real.cos heptagonL ^ 2 - 1 := by nlinarith
  have hlo :
      8 * (22250 / 100000 : ℝ) ^ 2 * (9749 / 10000) *
          (2 * (9749 / 10000) ^ 2 - 1) ≤ heptagonD := by
    rw [d_double_angle]
    exact mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left hs2ₗ (by norm_num)) hcₗ.le
        (by norm_num) (by positivity))
      (by nlinarith [hc2ₗ]) (by norm_num) (by positivity)
  have hhi :
      heptagonD ≤ 8 * (22254 / 100000 : ℝ) ^ 2 * (975 / 1000) *
          (2 * (975 / 1000) ^ 2 - 1) := by
    rw [d_double_angle]
    exact mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left hs2ᵤ (by norm_num)) hcᵤ.le
        heptagon_cos_pos.le (by norm_num))
      (by nlinarith [hc2ᵤ]) hfpos (by norm_num)
  constructor <;> norm_num at hlo hhi ⊢ <;> linarith

theorem e_sq_lt : heptagonE ^ 2 < (2 / 25 : ℝ) := by
  obtain ⟨_, ha⟩ := a_bounds
  obtain ⟨hd, _⟩ := d_bounds
  nlinarith [heptagonDE_identity]

def U (z : ℝ) : ℝ := Real.sqrt (1 + z ^ 2)
def V (z : ℝ) : ℝ :=
  Real.sqrt (z ^ 2 - 2 * heptagonD * z + heptagonA₇)

theorem u_pos (z : ℝ) : 0 < U z := aspect_denominator_pos z
theorem v_pos (z : ℝ) : 0 < V z := heptagon_second_sqrt_pos z

theorem u_sq (z : ℝ) : U z ^ 2 = 1 + z ^ 2 :=
  Real.sq_sqrt (by nlinarith [sq_nonneg z])

theorem v_sq (z : ℝ) :
    V z ^ 2 = z ^ 2 - 2 * heptagonD * z + heptagonA₇ :=
  Real.sq_sqrt (heptagon_radicand_pos z).le

theorem hasDerivAt_u (z : ℝ) :
    HasDerivAt U (z / U z) z := by
  have h : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * z) z := by
    have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * z) z := by
      simpa using (hasDerivAt_id z).fun_pow 2
    exact hp.const_add 1
  unfold U
  convert h.sqrt (show 1 + z ^ 2 ≠ 0 by nlinarith [sq_nonneg z]) using 1
  field_simp [show Real.sqrt (1 + z ^ 2) ≠ 0 from ne_of_gt (u_pos z)]

theorem hasDerivAt_v (z : ℝ) :
    HasDerivAt V ((z - heptagonD) / V z) z := by
  have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * z) z := by
    simpa using (hasDerivAt_id z).fun_pow 2
  have hl : HasDerivAt (fun t : ℝ => 2 * heptagonD * t)
      (2 * heptagonD) z := by
    simpa using HasDerivAt.const_mul (2 * heptagonD) (hasDerivAt_id z)
  have h := (hp.fun_sub hl).add_const heptagonA₇
  unfold V
  convert h.sqrt (ne_of_gt (heptagon_radicand_pos z)) using 1
  field_simp [show Real.sqrt (z ^ 2 - 2 * heptagonD * z + heptagonA₇) ≠ 0
    from ne_of_gt (v_pos z)]

def stationarityDerivative (z : ℝ) : ℝ :=
  1 + z / U z + 2 * z / U z ^ 3 -
    (z - heptagonD) / V z - 2 * heptagonE ^ 2 * z / V z ^ 3

theorem hasDerivAt_stationarity (z : ℝ) :
    HasDerivAt aspectStationarity (stationarityDerivative z) z := by
  have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * z) z := by
    simpa using (hasDerivAt_id z).fun_pow 2
  have hfirst := (hp.sub_const 1).fun_div
    (hasDerivAt_u z) (ne_of_gt (u_pos z))
  have hsecond := (hp.sub_const heptagonA₇).fun_div
    (hasDerivAt_v z) (ne_of_gt (v_pos z))
  have h₁ :
      (2 * z * U z - (z ^ 2 - 1) * (z / U z)) / U z ^ 2 =
        z / U z + 2 * z / U z ^ 3 := by
    field_simp [ne_of_gt (u_pos z)]
    nlinarith only [congrArg (fun q : ℝ => z * q) (u_sq z)]
  have h₂ :
      (2 * z * V z - (z ^ 2 - heptagonA₇) * ((z - heptagonD) / V z)) /
          V z ^ 2 =
        (z - heptagonD) / V z + 2 * heptagonE ^ 2 * z / V z ^ 3 := by
    field_simp [ne_of_gt (v_pos z)]
    nlinarith only
      [congrArg (fun q : ℝ => (z + heptagonD) * q) (v_sq z),
        congrArg (fun q : ℝ => 2 * z * q) heptagonDE_identity]
  convert ((hasDerivAt_id z).fun_add hfirst).fun_sub hsecond using 1
  · rfl
  · unfold stationarityDerivative
    rw [h₁, h₂]
    ring

theorem stationarity_continuous : Continuous aspectStationarity :=
  continuous_iff_continuousAt.mpr fun z => (hasDerivAt_stationarity z).continuousAt

/-- The second radical is uniformly large enough for the monotonicity proof. -/
theorem radical_comparison {z : ℝ} (hz : (79 / 100 : ℝ) ≤ z) :
    (2 / 5 : ℝ) * U z < V z := by
  have hzpos : 0 < z := by linarith
  obtain ⟨ha, _⟩ := a_bounds
  obtain ⟨_, hd⟩ := d_bounds
  have hd' : heptagonD < (7 / 20 : ℝ) := by linarith
  have ha' : (19 / 100 : ℝ) < heptagonA₇ := by linarith
  have hq : 0 < (21 / 25 : ℝ) * z ^ 2 - (7 / 10) * z + 3 / 100 := by
    have hprod := mul_nonneg (sub_nonneg.mpr hz)
      (show 0 ≤ (21 / 25 : ℝ) * z + (21 / 25) * (79 / 100) - 7 / 10 by
        linarith)
    nlinarith
  have hsq : (4 / 25 : ℝ) * U z ^ 2 < V z ^ 2 := by
    have hm := mul_pos (sub_pos.mpr hd') hzpos
    nlinarith [u_sq z, v_sq z]
  nlinarith [u_pos z, v_pos z]

theorem stationarityDerivative_pos {z : ℝ} (hz : (79 / 100 : ℝ) ≤ z) :
    0 < stationarityDerivative z := by
  have hzpos : 0 < z := by linarith
  have hu := u_pos z
  have hv := v_pos z
  have huv := radical_comparison hz
  have hcube : (8 / 125 : ℝ) * U z ^ 3 < V z ^ 3 := by
    have hprod := mul_pos (sub_pos.mpr huv)
      (show 0 < V z ^ 2 + (2 / 5 : ℝ) * V z * U z +
          (4 / 25 : ℝ) * U z ^ 2 by positivity)
    nlinarith
  have hgap : 0 < V z - (z - heptagonD) := by
    have hsq : V z ^ 2 = (z - heptagonD) ^ 2 + heptagonE ^ 2 := by
      rw [v_sq, heptagon_radicand_eq]
    nlinarith [sq_pos_of_pos heptagonE_pos]
  have hnum : 0 < (z ^ 2 + 3) * V z ^ 3 - 2 * heptagonE ^ 2 * U z ^ 3 := by
    have hz2 := mul_nonneg (sq_nonneg z) (pow_nonneg hv.le 3)
    have he := mul_pos (sub_pos.mpr e_sq_lt) (pow_pos hu 3)
    nlinarith [pow_pos hu 3]
  have hrew : stationarityDerivative z =
      (V z - (z - heptagonD)) / V z +
        z * ((z ^ 2 + 3) * V z ^ 3 - 2 * heptagonE ^ 2 * U z ^ 3) /
          (U z ^ 3 * V z ^ 3) := by
    have hfirst : z / U z + 2 * z / U z ^ 3 =
        z * (z ^ 2 + 3) / U z ^ 3 := by
      field_simp [ne_of_gt hu]
      rw [u_sq z]
      ring
    unfold stationarityDerivative
    rw [show 1 + z / U z + 2 * z / U z ^ 3 =
        1 + (z / U z + 2 * z / U z ^ 3) by ring, hfirst]
    field_simp [ne_of_gt hu, ne_of_gt hv] <;> ring
  rw [hrew]
  exact add_pos (div_pos hgap hv)
    (div_pos (mul_pos hzpos hnum) (mul_pos (pow_pos hu 3) (pow_pos hv 3)))

theorem stationarity_strictMono :
    StrictMonoOn aspectStationarity (Ici (79 / 100 : ℝ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) stationarity_continuous.continuousOn
  intro z hz
  have hz' : (79 / 100 : ℝ) ≤ z := (interior_subset hz)
  rw [(hasDerivAt_stationarity z).deriv]
  exact stationarityDerivative_pos hz'

theorem lower_endpoint_neg : aspectStationarity (111 / 100) < 0 := by
  have hu := u_pos (111 / 100)
  have hv := v_pos (111 / 100)
  obtain ⟨haₗ, haᵤ⟩ := a_bounds
  obtain ⟨hdₗ, hdᵤ⟩ := d_bounds
  have huₗ : (1494 / 1000 : ℝ) ≤ U (111 / 100) := by
    nlinarith [u_sq (111 / 100)]
  have hvᵤ : V (111 / 100) ≤ (813 / 1000 : ℝ) := by
    nlinarith [v_sq (111 / 100)]
  have hfirst : ((111 / 100 : ℝ) ^ 2 - 1) / U (111 / 100) ≤
      (2321 / 10000 : ℝ) / (1494 / 1000) := by
    apply (div_le_iff₀ hu).2
    norm_num
    nlinarith
  have hsecond : (10331 / 10000 : ℝ) / (813 / 1000) ≤
      ((111 / 100 : ℝ) ^ 2 - heptagonA₇) / V (111 / 100) := by
    apply (le_div_iff₀ hv).2
    norm_num
    nlinarith
  change (111 / 100 : ℝ) + ((111 / 100 : ℝ) ^ 2 - 1) / U (111 / 100) -
      ((111 / 100 : ℝ) ^ 2 - heptagonA₇) / V (111 / 100) < 0
  norm_num at hfirst hsecond ⊢
  linarith

theorem upper_endpoint_pos : 0 < aspectStationarity (113 / 100) := by
  have hu := u_pos (113 / 100)
  have hv := v_pos (113 / 100)
  obtain ⟨haₗ, haᵤ⟩ := a_bounds
  obtain ⟨hdₗ, hdᵤ⟩ := d_bounds
  have huᵤ : U (113 / 100) ≤ (1509 / 1000 : ℝ) := by
    nlinarith [u_sq (113 / 100)]
  have hvₗ : (828 / 1000 : ℝ) ≤ V (113 / 100) := by
    nlinarith [v_sq (113 / 100)]
  have hfirst : (2769 / 10000 : ℝ) / (1509 / 1000) ≤
      ((113 / 100 : ℝ) ^ 2 - 1) / U (113 / 100) := by
    apply (le_div_iff₀ hu).2
    norm_num
    nlinarith
  have hsecond : ((113 / 100 : ℝ) ^ 2 - heptagonA₇) / V (113 / 100) ≤
      (10789 / 10000 : ℝ) / (828 / 1000) := by
    apply (div_le_iff₀ hv).2
    norm_num
    nlinarith
  change 0 < (113 / 100 : ℝ) + ((113 / 100 : ℝ) ^ 2 - 1) / U (113 / 100) -
      ((113 / 100 : ℝ) ^ 2 - heptagonA₇) / V (113 / 100)
  norm_num at hfirst hsecond ⊢
  linarith

end HeptagonRoot

/-- The exact constant's root is now supplied without an assumed enclosure. -/
theorem existsUnique_rootSpecification : ∃! z : ℝ, RootSpecification z := by
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc
    (show (111 / 100 : ℝ) ≤ 113 / 100 by norm_num)
    HeptagonRoot.stationarity_continuous.continuousOn
    ⟨HeptagonRoot.lower_endpoint_neg.le, HeptagonRoot.upper_endpoint_pos.le⟩
  have hzₗ : (111 / 100 : ℝ) < z := by
    rcases hz.1.eq_or_lt with heq | hlt
    · subst z
      linarith [HeptagonRoot.lower_endpoint_neg]
    · exact hlt
  have hzᵤ : z < (113 / 100 : ℝ) := by
    rcases hz.2.eq_or_lt with heq | hlt
    · subst z
      linarith [HeptagonRoot.upper_endpoint_pos]
    · exact hlt
  refine ⟨z, ⟨hzₗ, hzᵤ, hz0⟩, ?_⟩
  intro y hy
  exact HeptagonRoot.stationarity_strictMono.injOn
    (by change (79 / 100 : ℝ) ≤ y; linarith [hy.1])
    (by change (79 / 100 : ℝ) ≤ z; linarith)
    (hy.2.2.trans hz0.symm)

theorem RootSpecification.unique_on_halfline {z y : ℝ} (hz : RootSpecification z)
    (hy : (79 / 100 : ℝ) ≤ y) (hy0 : aspectStationarity y = 0) : y = z := by
  exact HeptagonRoot.stationarity_strictMono.injOn hy
    (by change (79 / 100 : ℝ) ≤ z; linarith [hz.1])
    (hy0.trans hz.2.2.symm)

theorem RootSpecification.profile_strictAnti {z : ℝ} (hz : RootSpecification z) :
    StrictAntiOn rightConstantAt (Icc (79 / 100 : ℝ) z) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · intro y hy
    have hypos : 0 < y := by linarith [hy.1]
    exact (hasDerivAt_rightConstantAt hypos.ne').continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    have hypos : 0 < y := by linarith [hy.1]
    have hA := heptagonArea_pos
    have hphi : aspectStationarity y < 0 := by
      have h := HeptagonRoot.stationarity_strictMono
        hy.1.le (by change (79 / 100 : ℝ) ≤ z; linarith [hz.1]) hy.2
      simpa only [hz.2.2] using h
    rw [(hasDerivAt_rightConstantAt (ne_of_gt hypos)).deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (heptagonNumerator_pos hypos) hphi)
      (by positivity)

theorem RootSpecification.profile_strictMono {z : ℝ} (hz : RootSpecification z) :
    StrictMonoOn rightConstantAt (Ici z) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · intro y hy
    have hypos : 0 < y := hz.pos.trans_le hy
    exact (hasDerivAt_rightConstantAt hypos.ne').continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Ici] at hy
    change z < y at hy
    have hypos : 0 < y := hz.pos.trans hy
    have hA := heptagonArea_pos
    have hphi : 0 < aspectStationarity y := by
      have h := HeptagonRoot.stationarity_strictMono
        (by change (79 / 100 : ℝ) ≤ z; linarith [hz.1])
        (by change (79 / 100 : ℝ) ≤ y; linarith [hz.1]) hy
      simpa only [hz.2.2] using h
    rw [(hasDerivAt_rightConstantAt (ne_of_gt hypos)).deriv]
    exact div_pos (mul_pos (heptagonNumerator_pos hypos) hphi) (by positivity)

/-- The explicit radical profile attains its strict minimum at the actual root. -/
theorem RootSpecification.profile_lt {z y : ℝ} (hz : RootSpecification z)
    (hy : (79 / 100 : ℝ) ≤ y) (hyz : y ≠ z) :
    rightConstantAt z < rightConstantAt y := by
  rcases lt_or_gt_of_ne hyz with hlt | hgt
  · exact hz.profile_strictAnti ⟨hy, hlt.le⟩
      ⟨by linarith [hz.1], le_rfl⟩ hlt
  · exact hz.profile_strictMono le_rfl hgt.le hgt

theorem RootSpecification.profile_min {z y : ℝ} (hz : RootSpecification z)
    (hy : (79 / 100 : ℝ) ≤ y) : rightConstantAt z ≤ rightConstantAt y := by
  by_cases h : y = z
  · simp [h]
  · exact (hz.profile_lt hy h).le

end Linderholm
