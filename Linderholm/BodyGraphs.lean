/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.CurvatureRepresentation
public import Linderholm.VerticalArea

/-!
# The actual body's upper and lower boundary graphs

Support-point uniqueness removes any vertical segment at the left and right
extremes. The continuous semicircle parametrizations descend through compact
quotient maps to continuous graphs on the complete projection interval.
Convexity then identifies the original carrier with the closed vertical
region between these graphs. No graph or boundary regularity is assumed.

-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace Linderholm.BodyGraphs

def x (K : ConvexBody) (t : ℝ) : ℝ := angularSupportPoint K t 0
def y (K : ConvexBody) (t : ℝ) : ℝ := angularSupportPoint K t 1
def left (K : ConvexBody) : ℝ := x K Real.pi
def right (K : ConvexBody) : ℝ := x K 0

def fibre (K : ConvexBody) (a : ℝ) : Set Plane :=
  K.carrier ∩ {p : Plane | p 0 = a}

def ordinates (K : ConvexBody) (a : ℝ) : Set ℝ := (fun p : Plane => p 1) '' fibre K a
def upper (K : ConvexBody) (a : ℝ) : ℝ := sSup (ordinates K a)
def lower (K : ConvexBody) (a : ℝ) : ℝ := sInf (ordinates K a)

theorem coordinate_continuous (i : Fin 2) : Continuous (fun p : Plane => p i) :=
  PiLp.continuous_apply 2 _ i

theorem x_continuous (K : ConvexBody) {w : ℝ} (hw : HasConstantWidth K.carrier w) :
    Continuous (x K) :=
  (coordinate_continuous 0).comp (angularSupportPoint_continuous K hw)

theorem y_continuous (K : ConvexBody) {w : ℝ} (hw : HasConstantWidth K.carrier w) :
    Continuous (y K) :=
  (coordinate_continuous 1).comp (angularSupportPoint_continuous K hw)

theorem normal_inner (p : Plane) (t : ℝ) :
    inner ℝ p (normal t) = p 0 * Real.cos t + p 1 * Real.sin t := by
  simp [normal, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem x_period_end (K : ConvexBody) : x K (2 * Real.pi) = right K := by
  have h := angularSupportPoint_periodic K 0
  simpa only [x, right, zero_add] using congrArg (fun p : Plane => p 0) h

theorem coordinate_bounds (K : ConvexBody) {p : Plane} (hp : p ∈ K.carrier) :
    left K ≤ p 0 ∧ p 0 ≤ right K := by
  have hl := inner_le_support K (normal Real.pi) p hp
  have hr := inner_le_support K (normal 0) p hp
  change inner ℝ p (normal Real.pi) ≤ angularSupport K Real.pi at hl
  change inner ℝ p (normal 0) ≤ angularSupport K 0 at hr
  rw [← angularSupportPoint_inner K Real.pi, normal_inner, normal_inner] at hl
  rw [← angularSupportPoint_inner K 0, normal_inner, normal_inner] at hr
  simp only [Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero,
    mul_neg_one, mul_one, mul_zero, add_zero] at hl hr
  exact ⟨by simpa only [left, x] using (neg_le_neg_iff.mp hl), hr⟩

theorem left_le_right (K : ConvexBody) : left K ≤ right K := by
  obtain ⟨p, hp⟩ := K.nonempty
  exact (coordinate_bounds K hp).1.trans (coordinate_bounds K hp).2

theorem width_eq_projection_length (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) : right K - left K = w := by
  have he := angularSupportPoint_antipodal K hw 0
  have hc := congrArg (fun p : Plane => p 0) he
  simp [left, right, x, normal] at hc ⊢
  linarith

theorem x_mem_projection (K : ConvexBody) (t : ℝ) :
    x K t ∈ Icc (left K) (right K) :=
  coordinate_bounds K (K.supportPoint_mem _)

theorem fibre_compact (K : ConvexBody) (a : ℝ) : IsCompact (fibre K a) :=
  K.compact.inter_right (isClosed_eq (coordinate_continuous 0) continuous_const)

theorem ordinates_compact (K : ConvexBody) (a : ℝ) : IsCompact (ordinates K a) :=
  (fibre_compact K a).image (coordinate_continuous 1)

theorem ordinate_mem (K : ConvexBody) {p : Plane} (hp : p ∈ K.carrier) :
    p 1 ∈ ordinates K (p 0) := ⟨p, ⟨hp, rfl⟩, rfl⟩

theorem ordinate_bounds (K : ConvexBody) {p : Plane} (hp : p ∈ K.carrier) :
    lower K (p 0) ≤ p 1 ∧ p 1 ≤ upper K (p 0) :=
  ⟨csInf_le (ordinates_compact K _).bddBelow (ordinate_mem K hp),
    le_csSup (ordinates_compact K _).bddAbove (ordinate_mem K hp)⟩

/-- At a direction with zero vertical normal component, uniqueness of the
support point makes the entire extreme vertical fibre a singleton. -/
theorem eq_point_of_zero_sine (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) {t : ℝ} (ht : Real.sin t = 0)
    {p : Plane} (hp : p ∈ K.carrier) (hpx : p 0 = x K t) :
    p = angularSupportPoint K t := by
  apply supportPoint_unique K hw (normal_norm t) hp
  change inner ℝ p (normal t) = angularSupport K t
  rw [← angularSupportPoint_inner K t, normal_inner, normal_inner]
  simp only [ht, mul_zero, add_zero, hpx, x]

theorem upper_support_point (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) {t : ℝ} (ht : t ∈ Icc 0 Real.pi)
    {p : Plane} (hp : p ∈ K.carrier) (hpx : p 0 = x K t) : p 1 ≤ y K t := by
  have hs : 0 ≤ Real.sin t := Real.sin_nonneg_of_mem_Icc ht
  by_cases hs₀ : Real.sin t = 0
  · rw [eq_point_of_zero_sine K hw hs₀ hp hpx]
    exact le_refl _
  · have hspos : 0 < Real.sin t := lt_of_le_of_ne hs (Ne.symm hs₀)
    have h := inner_le_support K (normal t) p hp
    change inner ℝ p (normal t) ≤ angularSupport K t at h
    rw [← angularSupportPoint_inner K t, normal_inner, normal_inner] at h
    apply le_of_mul_le_mul_right _ hspos
    dsimp [y, x] at hpx ⊢
    rw [hpx] at h
    linarith

theorem lower_support_point (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) {t : ℝ}
    (ht : t ∈ Icc Real.pi (2 * Real.pi))
    {p : Plane} (hp : p ∈ K.carrier) (hpx : p 0 = x K t) : y K t ≤ p 1 := by
  have hs' : 0 ≤ Real.sin (t - Real.pi) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr ht.1) (by linarith [ht.2])
  have hs : Real.sin t ≤ 0 := by
    simpa [Real.sin_sub] using hs'
  by_cases hs₀ : Real.sin t = 0
  · rw [eq_point_of_zero_sine K hw hs₀ hp hpx]
    exact le_refl _
  · have hsneg : Real.sin t < 0 := lt_of_le_of_ne hs hs₀
    have h := inner_le_support K (normal t) p hp
    change inner ℝ p (normal t) ≤ angularSupport K t at h
    rw [← angularSupportPoint_inner K t, normal_inner, normal_inner] at h
    apply le_of_mul_le_mul_right _ (neg_pos.mpr hsneg)
    dsimp [y, x] at hpx ⊢
    rw [hpx] at h
    nlinarith

theorem upper_at (K : ConvexBody) {w : ℝ} (hw : HasConstantWidth K.carrier w)
    {t : ℝ} (ht : t ∈ Icc 0 Real.pi) : upper K (x K t) = y K t := by
  have hm := ordinate_mem K (K.supportPoint_mem (normal t))
  apply le_antisymm
  · apply csSup_le ⟨y K t, hm⟩
    rintro q ⟨p, ⟨hp, hpx⟩, rfl⟩
    exact upper_support_point K hw ht hp hpx
  · exact le_csSup (ordinates_compact K _).bddAbove hm

theorem lower_at (K : ConvexBody) {w : ℝ} (hw : HasConstantWidth K.carrier w)
    {t : ℝ} (ht : t ∈ Icc Real.pi (2 * Real.pi)) : lower K (x K t) = y K t := by
  have hm := ordinate_mem K (K.supportPoint_mem (normal t))
  apply le_antisymm
  · exact csInf_le (ordinates_compact K _).bddBelow hm
  · apply le_csInf ⟨y K t, hm⟩
    rintro q ⟨p, ⟨hp, hpx⟩, rfl⟩
    exact lower_support_point K hw ht hp hpx

theorem upper_parameter_surjective (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) :
    Icc (left K) (right K) ⊆ x K '' Icc 0 Real.pi :=
  intermediate_value_Icc' Real.pi_pos.le (x_continuous K hw).continuousOn

theorem lower_parameter_surjective (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) :
    Icc (left K) (right K) ⊆ x K '' Icc Real.pi (2 * Real.pi) := by
  have h := intermediate_value_Icc (show Real.pi ≤ 2 * Real.pi by linarith [Real.pi_pos])
    (x_continuous K hw).continuousOn
  simpa only [x_period_end, left] using h

/-- A continuous graph obtained from a continuous compact parametrization.
The parameter map may have constant pieces; injectivity is unnecessary. -/
theorem continuousOn_of_compact_parameter {a b l r : ℝ} {f g h : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) (hh : ContinuousOn h (Icc a b))
    (hmap : MapsTo g (Icc a b) (Icc l r))
    (hsurj : Icc l r ⊆ g '' Icc a b)
    (hcomp : ∀ t ∈ Icc a b, f (g t) = h t) : ContinuousOn f (Icc l r) := by
  let q : Icc a b → Icc l r := fun t => ⟨g t, hmap t.property⟩
  have hqc : Continuous q := hg.domRestrict.subtype_mk _
  have hqs : Function.Surjective q := by
    intro z
    obtain ⟨t, ht, htz⟩ := hsurj z.property
    refine ⟨⟨t, ht⟩, ?_⟩
    exact Subtype.ext htz
  have hq := Topology.IsQuotientMap.of_surjective_continuous hqs hqc
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply hq.continuous_iff.mpr
  have he : (Icc l r).domRestrict f ∘ q = (Icc a b).domRestrict h := by
    funext t
    exact hcomp t t.property
  rw [he]
  exact hh.domRestrict

theorem upper_continuousOn (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) :
    ContinuousOn (upper K) (Icc (left K) (right K)) := by
  apply continuousOn_of_compact_parameter (a := 0) (b := Real.pi)
    (g := x K) (h := y K) (x_continuous K hw).continuousOn (y_continuous K hw).continuousOn
  · intro t _
    exact x_mem_projection K t
  · exact upper_parameter_surjective K hw
  · intro t ht
    exact upper_at K hw ht

theorem lower_continuousOn (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) :
    ContinuousOn (lower K) (Icc (left K) (right K)) := by
  apply continuousOn_of_compact_parameter (a := Real.pi) (b := 2 * Real.pi)
    (g := x K) (h := y K) (x_continuous K hw).continuousOn (y_continuous K hw).continuousOn
  · intro t _
    exact x_mem_projection K t
  · exact lower_parameter_surjective K hw
  · intro t ht
    exact lower_at K hw ht

theorem upper_graph_mem (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) {a : ℝ} (ha : a ∈ Icc (left K) (right K)) :
    (!₂[a, upper K a] : Plane) ∈ K.carrier := by
  obtain ⟨t, ht, hta⟩ := upper_parameter_surjective K hw ha
  have he : (!₂[a, upper K a] : Plane) = angularSupportPoint K t := by
    rw [← hta, upper_at K hw ht]
    ext i
    fin_cases i <;> rfl
  rw [he]
  exact K.supportPoint_mem _

theorem lower_graph_mem (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) {a : ℝ} (ha : a ∈ Icc (left K) (right K)) :
    (!₂[a, lower K a] : Plane) ∈ K.carrier := by
  obtain ⟨t, ht, hta⟩ := lower_parameter_surjective K hw ha
  have he : (!₂[a, lower K a] : Plane) = angularSupportPoint K t := by
    rw [← hta, lower_at K hw ht]
    ext i
    fin_cases i <;> rfl
  rw [he]
  exact K.supportPoint_mem _

theorem lower_le_upper (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) {a : ℝ} (ha : a ∈ Icc (left K) (right K)) :
    lower K a ≤ upper K a := by
  have h := (ordinate_bounds K (upper_graph_mem K hw ha)).1
  simpa using h

/-- Convexity fills exactly the vertical segment between the two actual
extreme boundary points. -/
theorem mem_of_between (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) {p : Plane}
    (hp₀ : p 0 ∈ Icc (left K) (right K))
    (hp₁ : p 1 ∈ Icc (lower K (p 0)) (upper K (p 0))) : p ∈ K.carrier := by
  let lo := lower K (p 0)
  let hi := upper K (p 0)
  have hlo := lower_graph_mem K hw hp₀
  have hhi := upper_graph_mem K hw hp₀
  have horder : lo ≤ hi := lower_le_upper K hw hp₀
  by_cases he : lo = hi
  · have hy : p 1 = hi := by dsimp [lo, hi] at he; linarith [hp₁.1, hp₁.2]
    have hvec : p = !₂[p 0, hi] := by
      ext i
      fin_cases i
      · rfl
      · exact hy
    change !₂[p 0, hi] ∈ K.carrier at hhi
    rwa [hvec]
  · have hpos : 0 < hi - lo := sub_pos.mpr (lt_of_le_of_ne horder he)
    let β := (p 1 - lo) / (hi - lo)
    have hβ₀ : 0 ≤ β := div_nonneg (sub_nonneg.mpr hp₁.1) hpos.le
    have hβ₁ : β ≤ 1 := by
      apply (div_le_iff₀ hpos).mpr
      dsimp [lo, hi]
      linarith [hp₁.2]
    have hmem := K.convex hlo hhi (show 0 ≤ 1 - β by linarith) hβ₀ (by ring)
    have hvec : (1 - β) • (!₂[p 0, lo] : Plane) + β • (!₂[p 0, hi] : Plane) = p := by
      ext i
      fin_cases i <;> simp [β] <;> field_simp [ne_of_gt hpos] <;> ring
    exact hvec ▸ hmem

theorem carrier_eq_verticalRegion (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) :
    K.carrier = verticalRegion (left K) (right K) (lower K) (upper K) := by
  ext p
  constructor
  · intro hp
    exact ⟨coordinate_bounds K hp, ordinate_bounds K hp⟩
  · rintro ⟨hp₀, hp₁⟩
    exact mem_of_between K hw hp₀ hp₁

/-- Actual Lebesgue area, now identified with an integral of the actual
boundary graphs for every constant-width body. -/
theorem area_eq_graph_integral (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) :
    K.area = ∫ a in left K..right K, upper K a - lower K a := by
  change planarArea K.carrier = _
  rw [carrier_eq_verticalRegion K hw]
  exact planarArea_verticalRegion (left_le_right K) (lower K) (upper K)
    (lower_continuousOn K hw) (upper_continuousOn K hw)
    (fun a ha => lower_le_upper K hw ha)

end Linderholm.BodyGraphs
