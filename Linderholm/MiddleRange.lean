/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.MiddleConstants
public import Linderholm.ConvexStrips

/-!
# Whole-domain middle-range exclusion at the exact balance point

The ten exact intersections cover the full parameter trapezoid by six affine
strips. Every point receives a negative comparison branch. This proof does
not need to assume which ninth-harmonic cap is minimal: each available cap
is an upper bound and the chosen branch suffices. This removes the need to
install an unproved polygon-incidence interface.

Uncompiled source draft.
-/

@[expose] public section
noncomputable section

namespace Linderholm.MiddleRange

open IntervalCertificate ConvexStrips

def k (z : ℝ) : ℝ := Expr.value (MiddleConstants.values z) MiddleConstants.kExpr
def kappa (z : ℝ) : ℝ := Expr.value (MiddleConstants.values z) MiddleConstants.kappaExpr
def offset (z : ℝ) : ℝ := Expr.value (MiddleConstants.values z) MiddleConstants.offsetExpr
def denominator (z : ℝ) (j : Fin 3) : ℝ :=
  Expr.value (MiddleConstants.values z) (MiddleConstants.denominatorExpr j)
def slopeNumerator (z : ℝ) (j : Fin 3) : ℝ :=
  Expr.value (MiddleConstants.values z) (MiddleConstants.slopeNumeratorExpr j)
def interceptNumerator (z : ℝ) (j : Fin 3) : ℝ :=
  Expr.value (MiddleConstants.values z) (MiddleConstants.interceptNumeratorExpr j)
def line (z : ℝ) (j : Fin 3) (e : ℝ) : ℝ :=
  (slopeNumerator z j * e + interceptNumerator z j) / denominator z j
def crossing (z : ℝ) : ℝ := Expr.value (MiddleConstants.values z) MiddleConstants.crossingExpr
def threshold (z e : ℝ) : ℝ :=
  (Real.sqrt 2 / 288 - offset z + MiddleConstants.aspectScale z * kappa z * e) / MiddleConstants.aspectScale z
def top (z e : ℝ) : ℝ := 9 / 1000 - MiddleConstants.referenceAmplitude z + kappa z * e
def balance (z e g : ℝ) : ℝ := offset z - MiddleConstants.aspectScale z * kappa z * e + MiddleConstants.aspectScale z * g

def lower : ℝ := 3 / 40
def upper : ℝ := 1 / 6

def vertex (z : ℝ) : Fin 10 → Point :=
  ![(lower, 0), (upper, 0), (lower, line z 0 lower),
    (crossing z, line z 0 (crossing z)), (upper, line z 1 upper),
    (lower, line z 2 lower), (lower, threshold z lower),
    (upper, threshold z upper), (lower, top z lower), (upper, top z upper)]

def gap (z : ℝ) (high : Bool) (cap : Fin 3) (p : Point) : ℝ :=
  middleGap high cap Real.pi (Real.sqrt 2) heptagonArea (heptagonH z)
    p.1 p.2 (balance z p.1 p.2)

theorem vertex_coordinates (z : ℝ) (v : Fin 10) :
    vertex z v = (MiddleConstants.epsilonCoordinate z v, MiddleConstants.gammaCoordinate z v) := by
  fin_cases v <;>
    simp [vertex, MiddleConstants.epsilonCoordinate, MiddleConstants.gammaCoordinate,
      MiddleConstants.epsilonExpr, MiddleConstants.gammaExpr, MiddleConstants.intersectionLineExpr, MiddleConstants.thresholdLineExpr,
      MiddleConstants.topLineExpr, Expr.value, MiddleConstants.values, line, crossing, denominator,
      slopeNumerator, interceptNumerator, threshold, top, offset, kappa, lower, upper]

theorem balancedCoordinate_eq (z : ℝ) (v : Fin 10) :
    MiddleConstants.balancedCoordinate z v =
      balance z (MiddleConstants.epsilonCoordinate z v) (MiddleConstants.gammaCoordinate z v) := by
  simp [MiddleConstants.balancedCoordinate, MiddleConstants.balancedExpr, MiddleConstants.balanceExpr,
    MiddleConstants.epsilonCoordinate, MiddleConstants.gammaCoordinate, balance, offset, kappa, Expr.value, MiddleConstants.values]

theorem vertex_gap {z : ℝ} (hz : RootSpecification z) (i : Fin 17) :
    gap z (incidenceHigh i) (incidenceCap i) (vertex z (incidenceVertex i)) < 0 := by
  have h := MiddleConstants.actual_vertex_gap_margin hz i
  rw [balancedCoordinate_eq] at h
  rw [vertex_coordinates]
  exact lt_trans h (by norm_num)

theorem crossing_between {z : ℝ} (hz : RootSpecification z) :
    lower < crossing z ∧ crossing z < upper := by
  have h := (MiddleConstants.coordinates_contained hz 3).1
  change (IntervalCertificate.epsilonBox 3).Contains (crossing z) at h
  norm_num [IntervalCertificate.epsilonBox, IntervalCertificate.scaledBox,
    Interval.Contains, lower, upper] at h ⊢
  constructor <;> linarith

set_option maxHeartbeats 0 in
theorem denominator_checks :
    (∀ j : Fin 3, Expr.safe MiddleConstants.boxes (MiddleConstants.denominatorExpr j) = true ∧
      0 < (Expr.bounds MiddleConstants.boxes (MiddleConstants.denominatorExpr j)).lower) ∧
    Expr.safe MiddleConstants.boxes
      (MiddleConstants.slopeNumeratorExpr 0 * MiddleConstants.denominatorExpr 1 -
        MiddleConstants.slopeNumeratorExpr 1 * MiddleConstants.denominatorExpr 0) = true ∧
    0 < (Expr.bounds MiddleConstants.boxes
      (MiddleConstants.slopeNumeratorExpr 0 * MiddleConstants.denominatorExpr 1 -
        MiddleConstants.slopeNumeratorExpr 1 * MiddleConstants.denominatorExpr 0)).lower := by
  decide +kernel

theorem denominator_pos {z : ℝ} (hz : RootSpecification z) (j : Fin 3) :
    0 < denominator z j := by
  have h := Expr.bounds_sound MiddleConstants.boxes (MiddleConstants.values z) (MiddleConstants.values_contained hz)
    (MiddleConstants.denominatorExpr j) (denominator_checks.1 j).1
  have hp : (0 : ℝ) < (Expr.bounds MiddleConstants.boxes (MiddleConstants.denominatorExpr j)).lower := by
    exact_mod_cast (denominator_checks.1 j).2
  exact hp.trans_le h.1

theorem crossing_denominator_pos {z : ℝ} (hz : RootSpecification z) :
    0 < slopeNumerator z 0 * denominator z 1 -
      slopeNumerator z 1 * denominator z 0 := by
  have h := Expr.bounds_sound MiddleConstants.boxes (MiddleConstants.values z) (MiddleConstants.values_contained hz)
    (MiddleConstants.slopeNumeratorExpr 0 * MiddleConstants.denominatorExpr 1 -
      MiddleConstants.slopeNumeratorExpr 1 * MiddleConstants.denominatorExpr 0) denominator_checks.2.1
  have hp : (0 : ℝ) < (Expr.bounds MiddleConstants.boxes
      (MiddleConstants.slopeNumeratorExpr 0 * MiddleConstants.denominatorExpr 1 -
        MiddleConstants.slopeNumeratorExpr 1 * MiddleConstants.denominatorExpr 0)).lower := by
    exact_mod_cast denominator_checks.2.2
  exact hp.trans_le h.1

theorem common_crossing {z : ℝ} (hz : RootSpecification z) :
    line z 1 (crossing z) = line z 0 (crossing z) ∧
    line z 2 (crossing z) = line z 0 (crossing z) := by
  have h0 := ne_of_gt (denominator_pos hz 0)
  have h1 := ne_of_gt (denominator_pos hz 1)
  have h2 := ne_of_gt (denominator_pos hz 2)
  have hd := ne_of_gt (crossing_denominator_pos hz)
  have hD : denominator z 1 = denominator z 0 + denominator z 2 := by
    norm_num [denominator, MiddleConstants.denominatorExpr, Expr.value]
    ring
  have hU : slopeNumerator z 1 = slopeNumerator z 0 + slopeNumerator z 2 := by
    norm_num [slopeNumerator, MiddleConstants.slopeNumeratorExpr, Expr.value]
    ring
  have hV : interceptNumerator z 1 = interceptNumerator z 0 + interceptNumerator z 2 := by
    norm_num [interceptNumerator, MiddleConstants.interceptNumeratorExpr, Expr.value]
    ring
  have he : crossing z =
      (interceptNumerator z 1 * denominator z 0 -
        interceptNumerator z 0 * denominator z 1) /
      (slopeNumerator z 0 * denominator z 1 -
        slopeNumerator z 1 * denominator z 0) := by
    simp only [crossing, MiddleConstants.crossingExpr, Expr.value_div, Expr.value_sub,
      Expr.value_mul, denominator, slopeNumerator, interceptNumerator]
  have hfirst : line z 1 (crossing z) = line z 0 (crossing z) := by
    have hx : crossing z *
        (slopeNumerator z 0 * denominator z 1 - slopeNumerator z 1 * denominator z 0) =
        interceptNumerator z 1 * denominator z 0 - interceptNumerator z 0 * denominator z 1 := by
      rw [he, div_mul_cancel₀ _ hd]
    dsimp [line]
    apply (div_eq_div_iff h1 h0).mpr
    linear_combination -hx
  have hcancel (j : Fin 3) (e : ℝ) : denominator z j * line z j e =
      slopeNumerator z j * e + interceptNumerator z j := by
    dsimp [line]
    field_simp [ne_of_gt (denominator_pos hz j)]
  have hweighted : denominator z 1 * line z 1 (crossing z) =
      denominator z 0 * line z 0 (crossing z) +
        denominator z 2 * line z 2 (crossing z) := by
    rw [hcancel, hcancel, hcancel, hU, hV]
    ring
  refine ⟨hfirst, ?_⟩
  apply mul_left_cancel₀ h2
  rw [hfirst, hD] at hweighted
  nlinarith [hweighted]

theorem line_affine (z : ℝ) (j : Fin 3) : AffineLine (line z j) := by
  intro x y t
  dsimp [line]
  ring
theorem threshold_affine (z : ℝ) : AffineLine (threshold z) := by
  intro x y t
  dsimp [threshold]
  ring
theorem top_affine (z : ℝ) : AffineLine (top z) := by
  intro x y t
  dsimp [top]
  ring
theorem zero_affine : AffineLine (fun _ : ℝ => 0) := by
  intro x y t
  ring

theorem gap_convex (z : ℝ) (high : Bool) (cap : Fin 3) : ChordConvex (gap z high cap) := by
  let X : Point → ℝ := fun p => 2 / Real.pi - p.1
  let W : Point → ℝ := fun p => p.2 - kappa z * p.1
  let G : Point → ℝ := fun p => balance z p.1 p.2
  let Y : Point → ℝ := fun p => capValue cap Real.pi (Real.sqrt 2) p.1 p.2 (G p)
  let L : Point → ℝ := fun p =>
    (if high then Real.pi / 1152 else Real.pi * (2 + Real.sqrt 2) / 4608) -
      Real.pi / 4 + heptagonArea - (2 * heptagonArea / heptagonH z) * W p +
      (if high then 0 else Real.pi * (Real.sqrt 2 - 1) * G p / 8)
  have hX : Affine X := by intro p q t; dsimp [X, blend]; ring
  have hW : Affine W := by intro p q t; dsimp [W, blend]; ring
  have hG : Affine G := by intro p q t; dsimp [G, balance, blend]; ring
  have hY : Affine Y := by
    intro p q t
    dsimp [Y, G, balance, capValue, blend]
    fin_cases cap <;> norm_num <;> ring
  have he : Affine (fun p : Point => p.1) := by intro p q t; rfl
  have hL : Affine L := by
    intro p q t
    dsimp [L, W, G, balance, blend]
    cases high <;> simp <;> ring
  have hA : 0 ≤ heptagonArea := le_of_lt heptagonArea_pos
  have hs : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hlast : 0 ≤ (if high then 9 * Real.pi * (2 - Real.sqrt 2) else 0) := by
    cases high <;> simp <;> positivity
  have h := (((((hL.chordConvex.add
    (hX.square.mul_nonneg (show 0 ≤ 5 * Real.pi / 576 by positivity))).add
    (hY.square.mul_nonneg (show 0 ≤ 13 * Real.pi / 2880 by positivity))).add
    (he.square.mul_nonneg (show 0 ≤ Real.pi / 504 by positivity))).add
    (hW.square.mul_nonneg (show 0 ≤ heptagonArea / heptagonH z ^ 2 by positivity))).add
    (hG.square.mul_nonneg hlast))
  have heq : (fun p : Point =>
      L p + (5 * Real.pi / 576) * X p ^ 2 +
      (13 * Real.pi / 2880) * Y p ^ 2 + (Real.pi / 504) * p.1 ^ 2 +
      (heptagonArea / heptagonH z ^ 2) * W p ^ 2 +
      (if high then 9 * Real.pi * (2 - Real.sqrt 2) else 0) * G p ^ 2) = gap z high cap := by
    funext p
    have hk : kappa z = 81 * Real.pi / 14000 := by
      norm_num [kappa, MiddleConstants.kappaExpr, MiddleConstants.values, Expr.value]
    dsimp [gap, middleGap, L, W, X, Y, G]
    rw [hk]
    cases high <;> simp <;> ring
  rwa [heq] at h

theorem scale_pos {z : ℝ} (hz : RootSpecification z) : 0 < MiddleConstants.aspectScale z := by
  have h := MiddleConstants.scale_contained hz
  have hp : (0 : ℝ) < MiddleConstants.scaleBox.lower := by norm_num [MiddleConstants.scaleBox]
  exact hp.trans_le h.1

theorem threshold_identity {z : ℝ} (hz : RootSpecification z) (e g : ℝ) :
    balance z e g - Real.sqrt 2 / 288 =
      MiddleConstants.aspectScale z * (g - threshold z e) := by
  dsimp [balance, threshold]
  field_simp [ne_of_gt (scale_pos hz)]
  <;> ring

/-- Every point of the entire closed parameter trapezoid has a strictly
negative branch with the appropriate low/high envelope. No polygon cover,
constant enclosure, coordinate enclosure or vertex sign is a premise. -/
theorem actual_middle_exclusion {z e g : ℝ} (hz : RootSpecification z)
    (he : lower ≤ e ∧ e ≤ upper) (hg : 0 ≤ g ∧ g ≤ top z e) :
    ∃ high : Bool, ∃ cap : Fin 3,
      (if high then Real.sqrt 2 / 288 ≤ balance z e g
        else balance z e g ≤ Real.sqrt 2 / 288) ∧ gap z high cap (e, g) < 0 := by
  have hv := vertex_gap hz
  have hcross := crossing_between hz
  have hcommon := common_crossing hz
  have hlu : lower < upper := by norm_num [lower, upper]
  have hc0 : ChordConvex (gap z false 0) := gap_convex z false 0
  have hc1 : ChordConvex (gap z false 1) := gap_convex z false 1
  have hc2 : ChordConvex (gap z false 2) := gap_convex z false 2
  have hcH : ChordConvex (gap z true 2) := gap_convex z true 2
  have hA : gap z false 0 (lower, 0) < 0 := by simpa [incidenceHigh, incidenceCap, incidenceVertex, vertex] using hv 0
  have hB : gap z false 0 (upper, 0) < 0 := by simpa [incidenceHigh, incidenceCap, incidenceVertex, vertex] using hv 1
  have hE0 : gap z false 0 (upper, line z 1 upper) < 0 := by simpa [incidenceHigh, incidenceCap, incidenceVertex, vertex] using hv 2
  have hD0 : gap z false 0 (crossing z, line z 0 (crossing z)) < 0 := by simpa [incidenceHigh, incidenceCap, incidenceVertex, vertex] using hv 3
  have hC0 : gap z false 0 (lower, line z 0 lower) < 0 := by simpa [incidenceHigh, incidenceCap, incidenceVertex, vertex] using hv 4
  have hF1 : gap z false 1 (lower, line z 2 lower) < 0 := by simpa [incidenceHigh, incidenceCap, incidenceVertex, vertex] using hv 5
  have hC1 : gap z false 1 (lower, line z 0 lower) < 0 := by simpa [incidenceHigh, incidenceCap, incidenceVertex, vertex] using hv 6
  have hD1 : gap z false 1 (crossing z, line z 0 (crossing z)) < 0 := by simpa [incidenceHigh, incidenceCap, incidenceVertex, vertex] using hv 7
  have hE2 : gap z false 2 (upper, line z 1 upper) < 0 := by simpa [incidenceHigh, incidenceCap, incidenceVertex, vertex] using hv 8
  have hH2 : gap z false 2 (upper, threshold z upper) < 0 := by simpa [incidenceHigh, incidenceCap, incidenceVertex, vertex] using hv 9
  have hG2 : gap z false 2 (lower, threshold z lower) < 0 := by simpa [incidenceHigh, incidenceCap, incidenceVertex, vertex] using hv 10
  have hF2 : gap z false 2 (lower, line z 2 lower) < 0 := by simpa [incidenceHigh, incidenceCap, incidenceVertex, vertex] using hv 11
  have hD2 : gap z false 2 (crossing z, line z 0 (crossing z)) < 0 := by simpa [incidenceHigh, incidenceCap, incidenceVertex, vertex] using hv 12
  have hHH : gap z true 2 (upper, threshold z upper) < 0 := by simpa [incidenceHigh, incidenceCap, incidenceVertex, vertex] using hv 13
  have hJH : gap z true 2 (upper, top z upper) < 0 := by simpa [incidenceHigh, incidenceCap, incidenceVertex, vertex] using hv 14
  have hIH : gap z true 2 (lower, top z lower) < 0 := by simpa [incidenceHigh, incidenceCap, incidenceVertex, vertex] using hv 15
  have hGH : gap z true 2 (lower, threshold z lower) < 0 := by simpa [incidenceHigh, incidenceCap, incidenceVertex, vertex] using hv 16
  have hbottom : gap z false 0 (crossing z, 0) < 0 :=
    negative_on_line hc0 zero_affine hlu ⟨hcross.1.le, hcross.2.le⟩ hA hB
  have hthreshold : gap z false 2 (crossing z, threshold z (crossing z)) < 0 :=
    negative_on_line hc2 (threshold_affine z) hlu ⟨hcross.1.le, hcross.2.le⟩ hG2 hH2
  have hscale := scale_pos hz
  have hid := threshold_identity hz e g
  by_cases hh : threshold z e ≤ g
  · refine ⟨true, 2, ?_, ?_⟩
    · have hp := mul_nonneg hscale.le (sub_nonneg.mpr hh)
      dsimp
      linarith
    · exact negative_on_strip hcH (threshold_affine z) (top_affine z)
        hlu he ⟨hh, hg.2⟩ hGH hHH hIH hJH
  have hlow : balance z e g ≤ Real.sqrt 2 / 288 := by
    have hp := mul_nonpos_of_nonneg_of_nonpos hscale.le
      (sub_nonpos.mpr (le_of_not_ge hh))
    linarith
  have hgt : g ≤ threshold z e := le_of_not_ge hh
  by_cases hx : e ≤ crossing z
  · have hei : lower ≤ e ∧ e ≤ crossing z := ⟨he.1, hx⟩
    by_cases h0 : g ≤ line z 0 e
    · exact ⟨false, 0, hlow, negative_on_strip hc0 zero_affine (line_affine z 0)
        hcross.1 hei ⟨hg.1, h0⟩ hA hbottom hC0 hD0⟩
    by_cases h1 : g ≤ line z 2 e
    · refine ⟨false, 1, hlow, negative_on_strip hc1 (line_affine z 0) (line_affine z 2)
        hcross.1 hei ⟨le_of_not_ge h0, h1⟩ hC1 hD1 hF1 ?_⟩
      simpa only [hcommon.2] using hD1
    · refine ⟨false, 2, hlow, negative_on_strip hc2 (line_affine z 2) (threshold_affine z)
        hcross.1 hei ⟨le_of_not_ge h1, hgt⟩ hF2 ?_ hG2 hthreshold⟩
      simpa only [hcommon.2] using hD2
  · have hei : crossing z ≤ e ∧ e ≤ upper := ⟨le_of_not_ge hx, he.2⟩
    by_cases h0 : g ≤ line z 1 e
    · refine ⟨false, 0, hlow, negative_on_strip hc0 zero_affine (line_affine z 1)
        hcross.2 hei ⟨hg.1, h0⟩ hbottom hB ?_ hE0⟩
      simpa only [hcommon.1] using hD0
    · refine ⟨false, 2, hlow, negative_on_strip hc2 (line_affine z 1) (threshold_affine z)
        hcross.2 hei ⟨le_of_not_ge h0, hgt⟩ ?_ hE2 hthreshold hH2⟩
      simpa only [hcommon.1] using hD2

end Linderholm.MiddleRange
