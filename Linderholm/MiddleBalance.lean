/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.MiddleRange

/-!
# Moving the middle comparison to its exact balance line

All monotonicity estimates are secant inequalities. Minima of affine caps
and the low/high changeover are handled explicitly, so no differentiability
at cap crossings is assumed. Uncompiled source draft.
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Linderholm.MiddleBalance

open IntervalCertificate

def visibleCoefficient : ℝ := 4 * (Real.sqrt 2 - 1) / (Real.pi * Real.sqrt 2)
def eta : ℝ := Real.pi * (Real.sqrt 2 - 1) / 8
def qWeight : ℝ := 13 * Real.pi / 2880
def highWeight : ℝ := 9 * Real.pi * (2 - Real.sqrt 2)
def threshold : ℝ := Real.sqrt 2 / 288
def ceiling : ℝ := 9 / 1000
def capCeiling : ℝ := 54749 / 125000
def capSlope : ℝ := 2611 / 125

def cap (e g G : ℝ) : ℝ :=
  min (capValue 0 Real.pi (Real.sqrt 2) e g G)
    (min (capValue 1 Real.pi (Real.sqrt 2) e g G)
      (capValue 2 Real.pi (Real.sqrt 2) e g G))

def envelope (high : Bool) (e g G : ℝ) : ℝ :=
  (if high then Real.pi / 1152 else Real.pi * (2 + Real.sqrt 2) / 4608) +
    5 * Real.pi * (2 / Real.pi - e) ^ 2 / 576 +
    qWeight * cap e g G ^ 2 + Real.pi * e ^ 2 / 504 +
    (if high then highWeight * G ^ 2 else eta * G)

def selectedEnvelope (e g G : ℝ) : ℝ :=
  if G ≤ threshold then envelope false e g G else envelope true e g G

def rightRequired (z e g : ℝ) : ℝ :=
  Analytic.requiredDeficit (Real.pi / 4 - heptagonArea)
    (2 * heptagonArea / heptagonH z) (heptagonArea / heptagonH z ^ 2)
    (81 * Real.pi / 14000) e g

def isoRequired (z G : ℝ) : ℝ :=
  Real.pi / 4 - (isoscelesBeta - G) ^ 2 / (2 * rightConstantAt z)

def scalarExpr : Fin 6 → Expr :=
  ![MiddleConstants.kExpr,
    Expr.var 0 * (Expr.var 1 - 1) / 8,
    13 * Expr.var 0 / 2880,
    9 * Expr.var 0 * (2 - Expr.var 1),
    1 + 1 / Expr.var 1,
    (Expr.var 3 * Expr.var 3) / (Expr.var 2 * Expr.var 6)]
def scalarBox : Fin 6 → Interval :=
  ![⟨0, 373 / 1000⟩, ⟨0, 163 / 1000⟩,
    ⟨0, 13 * (22 / 7) / 2880⟩,
    ⟨0, 9 * (22 / 7) * (293 / 500)⟩,
    ⟨1707 / 1000, 2⟩, ⟨1, 469 / 250⟩]
def scalarValue (z : ℝ) : Fin 6 → ℝ :=
  ![visibleCoefficient, eta, qWeight, highWeight, isoscelesBeta, rightConstantAt z]

theorem scalarExpr_value (z : ℝ) (j : Fin 6) :
    Expr.value (MiddleConstants.values z) (scalarExpr j) = scalarValue z j := by
  fin_cases j <;>
    simp [scalarExpr, scalarValue, Expr.value, MiddleConstants.values,
      MiddleConstants.kExpr, visibleCoefficient, eta, qWeight, highWeight,
      isoscelesBeta, rightConstantAt, pow_two]

theorem scalar_checks : ∀ j : Fin 6,
    Expr.safe MiddleConstants.boxes (scalarExpr j) = true ∧
    (scalarBox j).lower ≤ (Expr.bounds MiddleConstants.boxes (scalarExpr j)).lower ∧
    (Expr.bounds MiddleConstants.boxes (scalarExpr j)).upper ≤ (scalarBox j).upper := by
  decide +kernel

theorem scalar_bounds {z : ℝ} (hz : RootSpecification z) (j : Fin 6) :
    (scalarBox j).Contains (scalarValue z j) := by
  have h := MiddleConstants.enclosed_by hz (scalarExpr j) (scalarBox j)
    (scalar_checks j).1 (scalar_checks j).2.1 (scalar_checks j).2.2
  rwa [scalarExpr_value] at h

theorem cap_nonneg {e g G : ℝ} (he : 0 ≤ e) (hg : 0 ≤ g) (hG : 0 ≤ G) :
    0 ≤ cap e g G := by
  have hs : 1 ≤ Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hk : 0 ≤ visibleCoefficient := by unfold visibleCoefficient; positivity
  unfold cap capValue
  norm_num
  exact ⟨by positivity, by positivity, by positivity⟩

theorem cap_le (e g G : ℝ) (j : Fin 3) :
    cap e g G ≤ capValue j Real.pi (Real.sqrt 2) e g G := by
  fin_cases j
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

theorem cap_secant {z e g u v : ℝ} (hz : RootSpecification z) (huv : u ≤ v) :
    cap e g u ≤ cap e g v ∧ cap e g v - cap e g u ≤ capSlope * (v - u) := by
  have hk := scalar_bounds hz 0
  norm_num [scalarBox, scalarValue, Interval.Contains] at hk
  unfold visibleCoefficient at hk
  have hmono (j : Fin 3) :
      capValue j Real.pi (Real.sqrt 2) e g u ≤
        capValue j Real.pi (Real.sqrt 2) e g v := by
    fin_cases j <;> norm_num [capValue]
    all_goals nlinarith [mul_nonneg hk.1 (sub_nonneg.mpr huv)]
  have hupper (j : Fin 3) :
      capValue j Real.pi (Real.sqrt 2) e g v ≤
        capValue j Real.pi (Real.sqrt 2) e g u + capSlope * (v - u) := by
    fin_cases j <;> norm_num [capValue, capSlope]
    all_goals
      have hprod := mul_le_mul_of_nonneg_right hk.2 (sub_nonneg.mpr huv)
      nlinarith [mul_nonneg hk.1 (sub_nonneg.mpr huv)]
  constructor
  · exact min_le_min (hmono 0) (min_le_min (hmono 1) (hmono 2))
  · have h := min_le_min (hupper 0) (min_le_min (hupper 1) (hupper 2))
    have heq : min
        (capValue 0 Real.pi (Real.sqrt 2) e g u + capSlope * (v - u))
        (min (capValue 1 Real.pi (Real.sqrt 2) e g u + capSlope * (v - u))
          (capValue 2 Real.pi (Real.sqrt 2) e g u + capSlope * (v - u))) =
        cap e g u + capSlope * (v - u) := by simp only [cap, min_add_add_right]
    rw [heq] at h
    change cap e g v ≤ _ at h
    linarith

theorem cap_le_ceiling {z e g G : ℝ} (hz : RootSpecification z)
    (he : e ≤ 1 / 6) (hG0 : 0 ≤ G) (hG1 : G ≤ ceiling) :
    cap e g G ≤ capCeiling := by
  have hk := scalar_bounds hz 0
  norm_num [scalarBox, scalarValue, Interval.Contains] at hk
  have h := cap_le e g G 2
  change cap e g G ≤ (3 / 2 : ℝ) * e + 56 * visibleCoefficient * G at h
  have hprod := mul_le_mul hk.2 hG1 hG0 (by norm_num : (0 : ℝ) ≤ 373 / 1000)
  dsimp [ceiling, capCeiling] at *
  nlinarith

theorem square_secant {x y B L d : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hyB : y ≤ B)
    (hd : 0 ≤ d) (hL : 0 ≤ L) (hs : y - x ≤ L * d) :
    y ^ 2 - x ^ 2 ≤ 2 * B * L * d := by
  have hsum : x + y ≤ 2 * B := by linarith
  have hprod := mul_le_mul hs hsum (by linarith : 0 ≤ x + y)
    (mul_nonneg hL hd)
  nlinarith

theorem envelope_secant {z e g u v : ℝ} (hz : RootSpecification z)
    (he : 0 ≤ e ∧ e ≤ 1 / 6) (hg : 0 ≤ g)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ ceiling) (high : Bool) :
    envelope high e g u ≤ envelope high e g v ∧
      envelope high e g v - envelope high e g u ≤ (14 / 25 : ℝ) * (v - u) := by
  have hcu := cap_nonneg he.1 hg hu
  have hcv := cap_nonneg he.1 hg (hu.trans huv)
  have hcaps := cap_secant (e := e) (g := g) hz huv
  have hcmax := cap_le_ceiling (g := g) hz he.2 (hu.trans huv) hv
  have hsquare := square_secant hcu hcaps.1 hcmax (sub_nonneg.mpr huv)
    (show 0 ≤ capSlope by norm_num [capSlope]) hcaps.2
  have hq := scalar_bounds hz 2
  have hη := scalar_bounds hz 1
  have hH := scalar_bounds hz 3
  norm_num [scalarBox, scalarValue, Interval.Contains] at hq hη hH
  have hquad : 0 ≤ cap e g v ^ 2 - cap e g u ^ 2 := by nlinarith
  have hqbound := mul_le_mul hq.2 hsquare hquad (by norm_num)
  have hlinear := mul_le_mul_of_nonneg_right hη.2 (sub_nonneg.mpr huv)
  have hGquad : 0 ≤ v ^ 2 - u ^ 2 := by nlinarith
  have hGbound : v ^ 2 - u ^ 2 ≤ 2 * ceiling * (v - u) := by
    have hprod := mul_nonneg (sub_nonneg.mpr huv) (show 0 ≤ 2 * ceiling - u - v by linarith)
    nlinarith
  have hHbound := mul_le_mul hH.2 hGbound hGquad (by norm_num)
  have hqpos := mul_nonneg hq.1 hquad
  have hηpos := mul_nonneg hη.1 (sub_nonneg.mpr huv)
  have hHpos := mul_nonneg hH.1 hGquad
  cases high <;>
    simp only [envelope, Bool.false_eq_true, if_false, if_true] <;>
    dsimp [capCeiling, capSlope, ceiling] at * <;>
    constructor <;> nlinarith

theorem envelope_difference (e g G : ℝ) :
    envelope true e g G - envelope false e g G = highWeight * (G - threshold) ^ 2 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  unfold envelope highWeight eta threshold
  norm_num
  linear_combination Real.pi * (-576 * G + Real.sqrt 2 - 2) / 9216 * hs

theorem envelope_match (e g : ℝ) : envelope true e g threshold = envelope false e g threshold := by
  have h := envelope_difference e g threshold
  apply sub_eq_zero.mp
  simpa only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using h

theorem threshold_bounds : 0 ≤ threshold ∧ threshold ≤ ceiling := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs0 := Real.sqrt_nonneg 2
  dsimp [threshold, ceiling]
  constructor <;> nlinarith

theorem selected_secant {z e g u v : ℝ} (hz : RootSpecification z)
    (he : 0 ≤ e ∧ e ≤ 1 / 6) (hg : 0 ≤ g)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ ceiling) :
    selectedEnvelope e g u ≤ selectedEnvelope e g v ∧
      selectedEnvelope e g v - selectedEnvelope e g u ≤ (14 / 25 : ℝ) * (v - u) := by
  by_cases hvT : v ≤ threshold
  · have huT : u ≤ threshold := huv.trans hvT
    simpa only [selectedEnvelope, if_pos huT, if_pos hvT] using
      envelope_secant hz he hg hu huv hv false
  by_cases huT : u ≤ threshold
  · have hleft := envelope_secant hz he hg hu huT threshold_bounds.2 false
    have hright := envelope_secant hz he hg threshold_bounds.1 (le_of_not_ge hvT) hv true
    rw [envelope_match] at hright
    simp only [selectedEnvelope, if_pos huT, if_neg hvT]
    constructor <;> linarith
  · simpa only [selectedEnvelope, if_neg huT, if_neg hvT] using
      envelope_secant hz he hg hu huv hv true

theorem iso_secant {z u v : ℝ} (hz : RootSpecification z)
    (huv : u ≤ v) (hv : v ≤ ceiling) :
    (9 / 10 : ℝ) * (v - u) ≤ isoRequired z v - isoRequired z u := by
  have hb := scalar_bounds hz 4
  have hC := scalar_bounds hz 5
  norm_num [scalarBox, scalarValue, Interval.Contains] at hb hC
  have hCp : 0 < rightConstantAt z := by linarith
  have hfactor : (9 / 10 : ℝ) ≤
      (2 * isoscelesBeta - u - v) / (2 * rightConstantAt z) := by
    apply (le_div_iff₀ (by positivity)).mpr
    dsimp [ceiling] at hv
    nlinarith
  have hscaled := mul_le_mul_of_nonneg_right hfactor (sub_nonneg.mpr huv)
  have hid : isoRequired z v - isoRequired z u =
      (2 * isoscelesBeta - u - v) / (2 * rightConstantAt z) * (v - u) := by
    unfold isoRequired
    field_simp [ne_of_gt hCp]
    <;> ring
  rw [hid]
  exact hscaled

theorem aspectScale_sq {z : ℝ} (hz : RootSpecification z) :
    MiddleConstants.aspectScale z ^ 2 * heptagonS z = 2 := by
  have hs := heptagonS_pos hz.pos
  rw [MiddleConstants.aspectScale, Real.sq_sqrt (by positivity)]
  field_simp [ne_of_gt hs]

theorem offset_eq (z : ℝ) :
    MiddleRange.offset z = isoscelesBeta - MiddleConstants.aspectScale z * heptagonH z := by
  simp [MiddleRange.offset, MiddleConstants.offsetExpr, MiddleConstants.values,
    Expr.value, isoscelesBeta]

theorem kappa_eq (z : ℝ) : MiddleRange.kappa z = 81 * Real.pi / 14000 := by
  norm_num [MiddleRange.kappa, MiddleConstants.kappaExpr, MiddleConstants.values, Expr.value]

theorem balance_required_eq {z : ℝ} (hz : RootSpecification z) (e g : ℝ) :
    isoRequired z (MiddleRange.balance z e g) = rightRequired z e g := by
  have hH := ne_of_gt (heptagonH_pos hz.pos)
  have hS := ne_of_gt (heptagonS_pos hz.pos)
  have hA := ne_of_gt heptagonArea_pos
  have ha := aspectScale_sq hz
  have hleg : isoscelesBeta - MiddleRange.balance z e g =
      MiddleConstants.aspectScale z * (heptagonH z - g + (81 * Real.pi / 14000) * e) := by
    rw [MiddleRange.balance, offset_eq, kappa_eq]
    ring
  have hquot (X : ℝ) :
      (MiddleConstants.aspectScale z * X) ^ 2 / (2 * rightConstantAt z) =
        heptagonArea * X ^ 2 / heptagonH z ^ 2 := by
    calc
      _ = (MiddleConstants.aspectScale z ^ 2 * heptagonS z) *
          (heptagonArea * X ^ 2 / (2 * heptagonH z ^ 2)) := by
        unfold rightConstantAt
        field_simp [hH, hS, hA]
        <;> ring
      _ = _ := by rw [ha]; ring
  unfold isoRequired
  rw [hleg, hquot]
  unfold rightRequired Analytic.requiredDeficit
  field_simp [hH]
  <;> ring

theorem balance_mem {z e g : ℝ} (hz : RootSpecification z)
    (he : MiddleRange.lower ≤ e ∧ e ≤ MiddleRange.upper)
    (hg : 0 ≤ g ∧ g ≤ MiddleRange.top z e) :
    MiddleRange.balance z e g ∈ Set.Icc 0 ceiling := by
  have hscale := MiddleRange.scale_pos hz
  have hk : 0 ≤ MiddleRange.kappa z := by rw [kappa_eq]; positivity
  have hB := (MiddleConstants.coordinates_contained hz 1).2.2
  rw [MiddleRange.balancedCoordinate_eq] at hB
  simp only [MiddleConstants.epsilonCoordinate, MiddleConstants.gammaCoordinate,
    MiddleConstants.epsilonExpr, MiddleConstants.gammaExpr] at hB
  norm_num [Expr.value, MiddleRange.upper] at hB ⊢
  have hBpos : 0 < MiddleRange.balance z MiddleRange.upper 0 := by
    have hl : (0 : ℝ) < (balancedGBox 1).lower := by
      norm_num [balancedGBox, scaledBox]
    exact hl.trans_le hB.1
  have hI := (MiddleConstants.coordinates_contained hz 8).2.2
  rw [MiddleRange.balancedCoordinate_eq] at hI
  have hv := congrArg (fun p : ℝ × ℝ => MiddleRange.balance z p.1 p.2)
    (MiddleRange.vertex_coordinates z 8)
  change MiddleRange.balance z MiddleRange.lower (MiddleRange.top z MiddleRange.lower) =
    MiddleRange.balance z (MiddleConstants.epsilonCoordinate z 8)
      (MiddleConstants.gammaCoordinate z 8) at hv
  rw [← hv] at hI
  have hIlt : MiddleRange.balance z MiddleRange.lower
      (MiddleRange.top z MiddleRange.lower) < ceiling := by
    have hu : ((balancedGBox 8).upper : ℝ) < ceiling := by
      norm_num [balancedGBox, scaledBox, ceiling]
    exact hI.2.trans_lt hu
  have hlo : 0 ≤ MiddleConstants.aspectScale z * MiddleRange.kappa z *
      (MiddleRange.upper - e) + MiddleConstants.aspectScale z * g := by
    exact add_nonneg (mul_nonneg (mul_nonneg hscale.le hk) (sub_nonneg.mpr he.2))
      (mul_nonneg hscale.le hg.1)
  have hhi : 0 ≤ MiddleConstants.aspectScale z * (MiddleRange.top z e - g) :=
    mul_nonneg hscale.le (sub_nonneg.mpr hg.2)
  have hleft : MiddleRange.balance z e g - MiddleRange.balance z MiddleRange.upper 0 =
      MiddleConstants.aspectScale z * MiddleRange.kappa z * (MiddleRange.upper - e) +
        MiddleConstants.aspectScale z * g := by dsimp [MiddleRange.balance]; ring
  have hright : MiddleRange.balance z MiddleRange.lower
      (MiddleRange.top z MiddleRange.lower) - MiddleRange.balance z e g =
      MiddleConstants.aspectScale z * (MiddleRange.top z e - g) := by
    dsimp [MiddleRange.balance, MiddleRange.top]
    ring
  exact ⟨by linarith, by linarith⟩

theorem selected_eq_of_branch {e g G : ℝ} (high : Bool)
    (h : if high then threshold ≤ G else G ≤ threshold) :
    selectedEnvelope e g G = envelope high e g G := by
  cases high
  · exact if_pos h
  · by_cases hG : G ≤ threshold
    · have heq : G = threshold := le_antisymm hG h
      rw [heq, selectedEnvelope, if_pos le_rfl, envelope_match]
    · exact if_neg hG

theorem selected_gap_at_balance {z e g : ℝ} (hz : RootSpecification z)
    (he : MiddleRange.lower ≤ e ∧ e ≤ MiddleRange.upper)
    (hg : 0 ≤ g ∧ g ≤ MiddleRange.top z e) :
    selectedEnvelope e g (MiddleRange.balance z e g) - rightRequired z e g < 0 := by
  obtain ⟨high, j, hbranch, hnegative⟩ := MiddleRange.actual_middle_exclusion hz he hg
  have hb := balance_mem hz he hg
  have he0 : 0 ≤ e := by have h := he.1; dsimp [MiddleRange.lower] at h; linarith
  have hc0 := cap_nonneg he0 hg.1 hb.1
  have hcj := cap_le e g (MiddleRange.balance z e g) j
  have hsquare := Analytic.square_monotone hc0 hcj
  have hw : 0 ≤ qWeight := by unfold qWeight; positivity
  have hweighted := mul_le_mul_of_nonneg_left hsquare hw
  dsimp [qWeight] at hweighted
  have hselected := selected_eq_of_branch (e := e) (g := g) high hbranch
  rw [hselected]
  have hcompare : envelope high e g (MiddleRange.balance z e g) - rightRequired z e g ≤
      MiddleRange.gap z high j (e, g) := by
    dsimp [MiddleRange.gap, middleGap, envelope, rightRequired,
      Analytic.requiredDeficit, qWeight, eta, highWeight]
    cases high <;> simp <;> nlinarith [hweighted]
  exact hcompare.trans_lt hnegative

/-- Complete scalar exclusion throughout the original three-parameter
middle domain, including cap crossings and the low/high threshold. -/
theorem actual_middle_exclusion {z e g G : ℝ} (hz : RootSpecification z)
    (he : e ∈ Set.Icc MiddleRange.lower MiddleRange.upper)
    (hg : 0 ≤ g ∧ g ≤ MiddleRange.top z e) (hG : G ∈ Set.Icc 0 ceiling) :
    selectedEnvelope e g G - max (isoRequired z G) (rightRequired z e g) < 0 := by
  have heb : 0 ≤ e ∧ e ≤ 1 / 6 := by
    have h := he.1
    dsimp [MiddleRange.lower] at h
    exact ⟨by linarith, he.2⟩
  have hmono : MonotoneOn (selectedEnvelope e g) (Set.Icc 0 ceiling) := by
    intro u hu v hv huv
    exact (selected_secant hz heb hg.1 hu.1 huv hv.2).1
  have hanti : AntitoneOn (fun t => selectedEnvelope e g t - isoRequired z t)
      (Set.Icc 0 ceiling) := by
    intro u hu v hv huv
    have hD := (selected_secant hz heb hg.1 hu.1 huv hv.2).2
    have hI := iso_secant hz huv hv.2
    change selectedEnvelope e g v - isoRequired z v ≤
      selectedEnvelope e g u - isoRequired z u
    linarith
  have hbest := Analytic.balance_gap_upper (D := selectedEnvelope e g) (I := isoRequired z)
    (R := rightRequired z e g) (balance_mem hz he hg) hG hmono hanti
    (balance_required_eq hz e g)
  exact hbest.trans_lt (selected_gap_at_balance hz he hg)

end Linderholm.MiddleBalance
