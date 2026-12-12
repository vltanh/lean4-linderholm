/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.Definitions

/-!
# Geometric infrastructure

Uncompiled proof draft. These lemmas concern the actual Euclidean sets and
Lebesgue measures defined in Definitions. None asserts the sharp theorem.
No numerical oracle or external certificate is used.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Metric

namespace Linderholm

theorem planarArea_nonneg (s : Set Plane) : 0 ≤ planarArea s :=
  ENNReal.toReal_nonneg

theorem ConvexBody.nonempty (K : ConvexBody) : K.carrier.Nonempty := by
  obtain ⟨x, hx⟩ := K.interior_nonempty
  exact ⟨x, interior_subset hx⟩

theorem ConvexBody.volume_ne_top (K : ConvexBody) :
    volume K.carrier ≠ ∞ :=
  K.compact.measure_ne_top

theorem ConvexBody.area_pos (K : ConvexBody) : 0 < K.area := by
  apply ENNReal.toReal_pos
  · exact ne_of_gt
      (Measure.measure_pos_of_nonempty_interior volume K.interior_nonempty)
  · exact K.volume_ne_top

theorem ConvexBody.area_nonneg (K : ConvexBody) : 0 ≤ K.area :=
  le_of_lt K.area_pos

theorem support_image_compact (K : ConvexBody) (u : Plane) :
    IsCompact ((fun x : Plane => inner ℝ x u) '' K.carrier) :=
  K.compact.image (continuous_id.inner continuous_const)

theorem support_attained (K : ConvexBody) (u : Plane) :
    ∃ x ∈ K.carrier, inner ℝ x u = support K.carrier u := by
  exact (support_image_compact K u).sSup_mem (K.nonempty.image _)

theorem inner_le_support (K : ConvexBody) (u x : Plane)
    (hx : x ∈ K.carrier) :
    inner ℝ x u ≤ support K.carrier u := by
  exact le_csSup (support_image_compact K u).bddAbove ⟨x, hx, rfl⟩

theorem support_le_iff (K : ConvexBody) (u : Plane) (a : ℝ) :
    support K.carrier u ≤ a ↔ ∀ x ∈ K.carrier, inner ℝ x u ≤ a := by
  constructor
  · intro h x hx
    exact (inner_le_support K u x hx).trans h
  · intro h
    apply csSup_le (K.nonempty.image _)
    rintro y ⟨x, hx, rfl⟩
    exact h x hx

theorem body_subset_support_halfplane (K : ConvexBody) (u : Plane) :
    K.carrier ⊆ {x | inner ℝ x u ≤ support K.carrier u} := by
  intro x hx
  exact inner_le_support K u x hx

theorem directionalWidth_nonneg (K : ConvexBody) (u : Plane) :
    0 ≤ directionalWidth K.carrier u := by
  obtain ⟨x, hx⟩ := K.nonempty
  have h := add_le_add (inner_le_support K u x hx)
    (inner_le_support K (-u) x hx)
  simpa [directionalWidth] using h

theorem directionalWidth_neg (s : Set Plane) (u : Plane) :
    directionalWidth s (-u) = directionalWidth s u := by
  simp [directionalWidth, add_comm]

theorem normal_norm (θ : ℝ) : ‖normal θ‖ = 1 := by
  have hs : ‖normal θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa [normal, Fin.sum_univ_two] using Real.cos_sq_add_sin_sq θ
  nlinarith [norm_nonneg (normal θ)]

theorem normal_add_pi (θ : ℝ) : normal (θ + Real.pi) = -normal θ := by
  ext i
  fin_cases i <;> simp [normal, Real.cos_add, Real.sin_add]

theorem constantWidth_unique (s : Set Plane) {w v : ℝ}
    (hw : HasConstantWidth s w) (hv : HasConstantWidth s v) : w = v := by
  have hw₀ := hw (normal 0) (normal_norm 0)
  have hv₀ := hv (normal 0) (normal_norm 0)
  exact hw₀.symm.trans hv₀

theorem constantWidth_nonneg (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) : 0 ≤ w := by
  rw [← hw (normal 0) (normal_norm 0)]
  exact directionalWidth_nonneg K _

theorem SimilarSets.refl (s : Set Plane) : SimilarSets s s := by
  refine ⟨1, by norm_num, 0, LinearIsometryEquiv.refl ℝ Plane, ?_⟩
  simp

theorem RightTriangle.vertex_mem (T : RightTriangle) :
    T.vertex ∈ T.carrier := by
  refine ⟨0, 0, by norm_num, by norm_num, by norm_num, ?_⟩
  simp

theorem RightTriangle.first_tip_mem (T : RightTriangle) :
    T.vertex + T.leg₁ ∈ T.carrier := by
  refine ⟨1, 0, by norm_num, by norm_num, by norm_num, ?_⟩
  simp

theorem RightTriangle.second_tip_mem (T : RightTriangle) :
    T.vertex + T.leg₂ ∈ T.carrier := by
  refine ⟨0, 1, by norm_num, by norm_num, by norm_num, ?_⟩
  simp

theorem RightTriangle.nonempty (T : RightTriangle) : T.carrier.Nonempty :=
  ⟨T.vertex, T.vertex_mem⟩

/-- The closed two-simplex of barycentric leg coefficients. -/
def parameterSimplex : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

theorem parameterSimplex_closed : IsClosed parameterSimplex := by
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const))

theorem parameterSimplex_compact : IsCompact parameterSimplex := by
  apply (isCompact_Icc : IsCompact (Icc ((0 : ℝ), (0 : ℝ)) (1, 1))).of_isClosed_subset
    parameterSimplex_closed
  intro p hp
  change 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1 at hp
  exact ⟨⟨hp.1, hp.2.1⟩, ⟨by linarith [hp.2.2], by linarith [hp.2.2]⟩⟩

theorem RightTriangle.carrier_eq_simplex_image (T : RightTriangle) :
    T.carrier =
      (fun p : ℝ × ℝ => T.vertex + p.1 • T.leg₁ + p.2 • T.leg₂) ''
        parameterSimplex := by
  ext x
  constructor
  · rintro ⟨a, b, ha, hb, hab, hx⟩
    exact ⟨(a, b), ⟨ha, hb, hab⟩, hx.symm⟩
  · rintro ⟨p, hp, hx⟩
    exact ⟨p.1, p.2, hp.1, hp.2.1, hp.2.2, hx.symm⟩

theorem RightTriangle.compact (T : RightTriangle) : IsCompact T.carrier := by
  rw [T.carrier_eq_simplex_image]
  apply parameterSimplex_compact.image
  exact (continuous_const.add (continuous_fst.smul continuous_const)).add
    (continuous_snd.smul continuous_const)

theorem RightTriangle.volume_ne_top (T : RightTriangle) :
    volume T.carrier ≠ ∞ :=
  T.compact.measure_ne_top

theorem RightTriangle.area_nonneg (T : RightTriangle) : 0 ≤ T.area :=
  planarArea_nonneg T.carrier

theorem area_le_of_contains (K : ConvexBody) (T : RightTriangle)
    (h : T.Contains K.carrier) : K.area ≤ T.area := by
  exact ENNReal.toReal_mono T.volume_ne_top (measure_mono h)

theorem RightTriangle.area_pos_of_contains (T : RightTriangle) (K : ConvexBody)
    (h : T.Contains K.carrier) : 0 < T.area :=
  K.area_pos.trans_le (area_le_of_contains K T h)

/-- A concrete isosceles right triangle containing the coordinate square
[-r,r]². Its right-angle vertex is (-r,-r) and each leg has length 4r. -/
def axisTriangle (r : ℝ) (hr : 0 < r) : RightTriangle where
  vertex := !₂[-r, -r]
  leg₁ := !₂[4 * r, 0]
  leg₂ := !₂[0, 4 * r]
  leg₁_ne_zero := by
    intro h
    have h₀ := congrArg (fun x : Plane => x 0) h
    simp at h₀
    linarith
  leg₂_ne_zero := by
    intro h
    have h₁ := congrArg (fun x : Plane => x 1) h
    simp at h₁
    linarith
  orthogonal := by
    simp [PiLp.inner_apply, Fin.sum_univ_two]

theorem axisTriangle_isosceles (r : ℝ) (hr : 0 < r) :
    (axisTriangle r hr).Isosceles := by
  simp [RightTriangle.Isosceles, axisTriangle, EuclideanSpace.norm_eq,
    Fin.sum_univ_two]

theorem mem_axisTriangle (r : ℝ) (hr : 0 < r) (x : Plane)
    (hx₀ : |x 0| ≤ r) (hx₁ : |x 1| ≤ r) :
    x ∈ (axisTriangle r hr).carrier := by
  obtain ⟨hx₀l, hx₀u⟩ := abs_le.mp hx₀
  obtain ⟨hx₁l, hx₁u⟩ := abs_le.mp hx₁
  have hd : 0 < 4 * r := by positivity
  refine ⟨(x 0 + r) / (4 * r), (x 1 + r) / (4 * r),
    div_nonneg (by linarith) hd.le,
    div_nonneg (by linarith) hd.le, ?_, ?_⟩
  · rw [← add_div]
    apply (div_le_iff₀ hd).2
    linarith
  · ext i
    fin_cases i <;> simp [axisTriangle] <;> field_simp [ne_of_gt hr] <;> ring

theorem axisTriangle_contains_of_bounds (s : Set Plane) (r : ℝ) (hr : 0 < r)
    (hb : ∀ x ∈ s, |x 0| ≤ r ∧ |x 1| ≤ r) :
    (axisTriangle r hr).Contains s := by
  intro x hx
  exact mem_axisTriangle r hr x (hb x hx).1 (hb x hx).2

theorem reuleauxHeptagon_closed : IsClosed reuleauxHeptagon := by
  exact isClosed_iInter fun _ => isClosed_closedBall

theorem reuleauxHeptagon_compact : IsCompact reuleauxHeptagon := by
  apply (isCompact_closedBall (heptagonVertex (0 : Fin 7)) 1).of_isClosed_subset
    reuleauxHeptagon_closed
  exact iInter_subset (fun i : Fin 7 => closedBall (heptagonVertex i) 1) 0

theorem reuleauxHeptagon_convex : Convex ℝ reuleauxHeptagon := by
  exact convex_iInter fun i => convex_closedBall (heptagonVertex i) 1

theorem heptagon_cos_gt_half : (1 / 2 : ℝ) < Real.cos heptagonL := by
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi
    (x := heptagonL) (y := Real.pi / 3)
    (by dsimp [heptagonL]; positivity)
    (by linarith [Real.pi_pos])
    (by dsimp [heptagonL]; linarith [Real.pi_pos])
  simpa only [Real.cos_pi_div_three] using h

theorem heptagonCircumradius_pos : 0 < heptagonCircumradius := by
  unfold heptagonCircumradius
  apply div_pos zero_lt_one
  linarith [heptagon_cos_gt_half]

theorem heptagonCircumradius_lt_one : heptagonCircumradius < 1 := by
  unfold heptagonCircumradius
  apply (div_lt_iff₀ (show 0 < 2 * Real.cos heptagonL by
    linarith [heptagon_cos_gt_half])).2
  linarith [heptagon_cos_gt_half]

theorem heptagonVertex_norm (i : Fin 7) :
    ‖heptagonVertex i‖ = heptagonCircumradius := by
  simp [heptagonVertex, norm_smul, normal_norm, Real.norm_eq_abs,
    abs_of_pos heptagonCircumradius_pos]

theorem heptagon_contains_central_ball :
    ball (0 : Plane) (1 - heptagonCircumradius) ⊆ reuleauxHeptagon := by
  intro x hx
  have hxnorm : ‖x‖ < 1 - heptagonCircumradius := by simpa using hx
  apply mem_iInter.mpr
  intro i
  apply mem_closedBall.mpr
  rw [dist_eq_norm]
  calc
    ‖x - heptagonVertex i‖ ≤ ‖x‖ + ‖heptagonVertex i‖ := norm_sub_le _ _
    _ ≤ 1 := by rw [heptagonVertex_norm]; linarith

theorem reuleauxHeptagon_interior_nonempty :
    (interior reuleauxHeptagon).Nonempty := by
  refine ⟨0, (interior_maximal heptagon_contains_central_ball isOpen_ball) ?_⟩
  exact mem_ball_self (sub_pos.mpr heptagonCircumradius_lt_one)

/-- A genuine convex body obtained from the explicit seven-disk construction.
The width and exact area identities still require the missing analytic bridge. -/
def heptagonBody : ConvexBody where
  carrier := reuleauxHeptagon
  compact := reuleauxHeptagon_compact
  convex := reuleauxHeptagon_convex
  interior_nonempty := reuleauxHeptagon_interior_nonempty

theorem heptagonBody_similar : SimilarToHeptagon heptagonBody :=
  SimilarSets.refl reuleauxHeptagon

theorem RootSpecification.pos {z : ℝ} (hz : RootSpecification z) : 0 < z := by
  rcases hz with ⟨hz, _, _⟩
  linarith

theorem aspect_denominator_pos (z : ℝ) : 0 < Real.sqrt (1 + z ^ 2) := by
  apply Real.sqrt_pos.2
  nlinarith [sq_nonneg z]

theorem UniversalIsoscelesBound.right {c : ℝ}
    (h : UniversalIsoscelesBound c) : UniversalRightBound c := by
  intro K hK
  obtain ⟨T, _, hcontains, harea⟩ := h K hK
  exact ⟨T, hcontains, harea⟩

theorem UniversalRightBound.mono {c d : ℝ}
    (h : UniversalRightBound c) (hcd : c ≤ d) : UniversalRightBound d := by
  intro K hK
  obtain ⟨T, hcontains, harea⟩ := h K hK
  exact ⟨T, hcontains,
    harea.trans (mul_le_mul_of_nonneg_right hcd K.area_nonneg)⟩

theorem UniversalIsoscelesBound.mono {c d : ℝ}
    (h : UniversalIsoscelesBound c) (hcd : c ≤ d) :
    UniversalIsoscelesBound d := by
  intro K hK
  obtain ⟨T, hiso, hcontains, harea⟩ := h K hK
  exact ⟨T, hiso, hcontains,
    harea.trans (mul_le_mul_of_nonneg_right hcd K.area_nonneg)⟩

theorem RightExtremal.isosceles {K : ConvexBody} {c : ℝ}
    (h : RightExtremal K c) : IsoscelesExtremal K c := by
  intro T _ hcontains
  exact h T hcontains

/-- The universal bound and extremal lower bound together imply an actual
equality triangle. No attainment of an infimum is assumed. -/
theorem right_equality_attained {K : ConvexBody} {c : ℝ}
    (hK : PositiveConstantWidth K)
    (hu : UniversalRightBound c) (he : RightExtremal K c) :
    ∃ T : RightTriangle, T.Contains K.carrier ∧ T.area = c * K.area := by
  obtain ⟨T, hcontains, hupper⟩ := hu K hK
  exact ⟨T, hcontains, le_antisymm hupper (he T hcontains)⟩

theorem isosceles_equality_attained {K : ConvexBody} {c : ℝ}
    (hK : PositiveConstantWidth K)
    (hu : UniversalIsoscelesBound c) (he : IsoscelesExtremal K c) :
    ∃ T : RightTriangle,
      T.Isosceles ∧ T.Contains K.carrier ∧ T.area = c * K.area := by
  obtain ⟨T, hiso, hcontains, hupper⟩ := hu K hK
  exact ⟨T, hiso, hcontains, le_antisymm hupper (he T hiso hcontains)⟩

/-- One genuine extremal body suffices to establish best-constant sharpness. -/
theorem right_best_of_extremal {K : ConvexBody} {c : ℝ}
    (hK : PositiveConstantWidth K) (he : RightExtremal K c) :
    RightBestConstant c := by
  intro d hdc hd
  obtain ⟨T, hcontains, hupper⟩ := hd K hK
  have hlower := he T hcontains
  have hstrict := mul_lt_mul_of_pos_right hdc K.area_pos
  linarith

theorem isosceles_best_of_extremal {K : ConvexBody} {c : ℝ}
    (hK : PositiveConstantWidth K) (he : IsoscelesExtremal K c) :
    IsoscelesBestConstant c := by
  intro d hdc hd
  obtain ⟨T, hiso, hcontains, hupper⟩ := hd K hK
  have hlower := he T hiso hcontains
  have hstrict := mul_lt_mul_of_pos_right hdc K.area_pos
  linarith

end Linderholm
