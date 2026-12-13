/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.BodySupport

/-!
# Continuity and determination by support halfplanes

The estimates concern the supremum defining the support function of an actual
compact body.  No regularity or representation of that support function is
assumed.  This source draft has not been compiled.
-/

@[expose] public section
noncomputable section

open Set

namespace Linderholm

theorem support_smul_nonneg (K : ConvexBody) (u : Plane) {a : ℝ}
    (ha : 0 ≤ a) : support K.carrier (a • u) = a * support K.carrier u := by
  apply le_antisymm
  · apply (support_le_iff K _ _).2
    intro x hx
    simpa only [inner_smul_right] using
      mul_le_mul_of_nonneg_left (inner_le_support K u x hx) ha
  · obtain ⟨x, hx, he⟩ := support_attained K u
    simpa only [inner_smul_right, he] using inner_le_support K (a • u) x hx

@[simp]
theorem support_zero (K : ConvexBody) : support K.carrier 0 = 0 := by
  simpa using support_smul_nonneg K (0 : Plane) (a := 0) (le_refl 0)

theorem support_subadditive (K : ConvexBody) (u v : Plane) :
    support K.carrier (u + v) ≤ support K.carrier u + support K.carrier v := by
  apply (support_le_iff K _ _).2
  intro x hx
  simpa only [inner_add_right] using
    add_le_add (inner_le_support K u x hx) (inner_le_support K v x hx)

theorem support_sub_le_norm (K : ConvexBody) {R : ℝ}
    (hR : ∀ x ∈ K.carrier, ‖x‖ ≤ R) (u v : Plane) :
    support K.carrier u - support K.carrier v ≤ R * ‖u - v‖ := by
  obtain ⟨x, hx, he⟩ := support_attained K u
  calc
    support K.carrier u - support K.carrier v ≤
        inner ℝ x u - inner ℝ x v := by
      rw [← he]
      exact sub_le_sub_left (inner_le_support K v x hx) _
    _ = inner ℝ x (u - v) := (inner_sub_right _ _ _).symm
    _ ≤ ‖x‖ * ‖u - v‖ := real_inner_le_norm _ _
    _ ≤ R * ‖u - v‖ := mul_le_mul_of_nonneg_right (hR x hx) (norm_nonneg _)

theorem support_abs_sub_le_norm (K : ConvexBody) {R : ℝ}
    (hR : ∀ x ∈ K.carrier, ‖x‖ ≤ R) (u v : Plane) :
    |support K.carrier u - support K.carrier v| ≤ R * ‖u - v‖ := by
  apply abs_sub_le_iff.2
  exact ⟨support_sub_le_norm K hR u v,
    by simpa only [norm_sub_rev] using support_sub_le_norm K hR v u⟩

theorem support_lipschitzWith (K : ConvexBody) {R : ℝ}
    (hR : ∀ x ∈ K.carrier, ‖x‖ ≤ R) :
    LipschitzWith (Real.toNNReal R) (support K.carrier) := by
  apply LipschitzWith.of_dist_le'
  intro u v
  simpa only [dist_eq_norm, Real.norm_eq_abs] using support_abs_sub_le_norm K hR u v

theorem support_continuous (K : ConvexBody) : Continuous (support K.carrier) := by
  obtain ⟨x, _, hx⟩ := K.compact.exists_isMaxOn K.nonempty continuous_norm.continuousOn
  exact (support_lipschitzWith K (fun y hy => hx hy)).continuous

theorem normal_continuous : Continuous normal := by
  change Continuous (fun t : ℝ => WithLp.toLp 2 ![Real.cos t, Real.sin t])
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · simpa using Real.continuous_cos
  · simpa using Real.continuous_sin

theorem angularSupport_continuous (K : ConvexBody) : Continuous (angularSupport K) :=
  (support_continuous K).comp normal_continuous

theorem normal_two_pi (t : ℝ) : normal (t + 2 * Real.pi) = normal t := by
  ext i
  fin_cases i <;> simp [normal, Real.cos_add, Real.sin_add]

theorem angularSupport_periodic (K : ConvexBody) :
    Function.Periodic (angularSupport K) (2 * Real.pi) := by
  intro t
  simp only [angularSupport, normal_two_pi]

/-- A point outside a compact convex body is separated by one of its actual
support halfplanes. The separating vector is the displacement from a closest
point, supplied by the Hilbert projection theorem. -/
theorem exists_support_separating_direction (K : ConvexBody) {x : Plane}
    (hx : x ∉ K.carrier) : ∃ u : Plane, support K.carrier u < inner ℝ x u := by
  obtain ⟨y, hy, hmin⟩ :=
    exists_norm_eq_iInf_of_complete_convex K.nonempty K.compact.isComplete K.convex x
  have hproj := (norm_eq_iInf_iff_real_inner_le_zero K.convex hy).1 hmin
  have hxy : x - y ≠ 0 := by
    intro he
    exact hx ((sub_eq_zero.mp he).symm ▸ hy)
  have hupper : support K.carrier (x - y) ≤ inner ℝ y (x - y) := by
    apply (support_le_iff K _ _).2
    intro z hz
    have h := hproj z hz
    rw [inner_sub_right] at h
    rw [real_inner_comm (x - y) z, real_inner_comm (x - y) y]
    exact sub_nonpos.mp h
  refine ⟨x - y, hupper.trans_lt ?_⟩
  have hpos := sq_pos_of_pos (norm_pos_iff.mpr hxy)
  have hid : inner ℝ x (x - y) - inner ℝ y (x - y) = ‖x - y‖ ^ 2 := by
    rw [← inner_sub_left, real_inner_self_eq_norm_sq]
  linarith

theorem mem_body_iff_support_halfplanes (K : ConvexBody) (x : Plane) :
    x ∈ K.carrier ↔ ∀ u : Plane, inner ℝ x u ≤ support K.carrier u := by
  constructor
  · intro hx u
    exact inner_le_support K u x hx
  · intro hx
    by_contra hn
    obtain ⟨u, hu⟩ := exists_support_separating_direction K hn
    exact (not_lt_of_ge (hx u)) hu

/-- Equality of actual support functions determines the actual bodies. -/
theorem carrier_eq_of_support_eq (K J : ConvexBody)
    (h : ∀ u : Plane, support K.carrier u = support J.carrier u) :
    K.carrier = J.carrier := by
  ext x
  simp only [mem_body_iff_support_halfplanes, h]

/-- Every unit Euclidean vector has the angular normal parametrization. -/
theorem exists_normal_eq {u : Plane} (hu : ‖u‖ = 1) : ∃ t : ℝ, normal t = u := by
  let z : ℂ := ⟨u 0, u 1⟩
  have hu₂ : ‖u‖ ^ 2 = 1 := by rw [hu]; norm_num
  rw [EuclideanSpace.real_norm_sq_eq] at hu₂
  have hz₂ : ‖z‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    simpa [z, Complex.normSq_apply, Fin.sum_univ_two, pow_two] using hu₂
  have hz : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  have hzne : z ≠ 0 := by
    intro h
    simpa [h] using hz
  refine ⟨z.arg, ?_⟩
  ext i
  fin_cases i <;> simp [normal, Complex.cos_arg hzne, Complex.sin_arg, hz, z]

end Linderholm
