/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.SupportContinuity
public import Linderholm.TriangleArea

/-!
# Similarities of actual bodies and triangles

Positive scaling, arbitrary orthogonal isometries, and translations act on the
geometric objects in Definitions.  Area scaling uses Lebesgue measure, not a
replacement area functional.  The normalization lemmas reduce the entire
positive-width class to width one.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped Pointwise ENNReal

namespace Linderholm

structure BodySimilarity where
  scale : ℝ
  scale_pos : 0 < scale
  offset : Plane
  isometry : Plane ≃ₗᵢ[ℝ] Plane

namespace BodySimilarity

def apply (S : BodySimilarity) (x : Plane) : Plane :=
  S.offset + S.scale • S.isometry x

instance : CoeFun BodySimilarity (fun _ => Plane → Plane) := ⟨apply⟩

def symm (S : BodySimilarity) : BodySimilarity where
  scale := S.scale⁻¹
  scale_pos := inv_pos.mpr S.scale_pos
  offset := -(S.scale⁻¹ • S.isometry.symm S.offset)
  isometry := S.isometry.symm

@[simp]
theorem symm_apply_apply (S : BodySimilarity) (x : Plane) : S.symm (S x) = x := by
  simp [apply, symm, map_add, map_smul, smul_add, smul_smul,
    ne_of_gt S.scale_pos]

@[simp]
theorem apply_symm_apply (S : BodySimilarity) (x : Plane) : S (S.symm x) = x := by
  simp [apply, symm, map_add, map_smul, smul_add, smul_smul,
    ne_of_gt S.scale_pos]

theorem continuous (S : BodySimilarity) : Continuous S := by
  change Continuous (fun x : Plane => S.offset + S.scale • S.isometry x)
  fun_prop

def toHomeomorph (S : BodySimilarity) : Plane ≃ₜ Plane where
  toFun := S
  invFun := S.symm
  left_inv := S.symm_apply_apply
  right_inv := S.apply_symm_apply
  continuous_toFun := S.continuous
  continuous_invFun := S.symm.continuous

theorem injective (S : BodySimilarity) : Function.Injective S :=
  S.toHomeomorph.injective

theorem affine_combination (S : BodySimilarity) (x y : Plane) {a b : ℝ}
    (hab : a + b = 1) : S (a • x + b • y) = a • S x + b • S y := by
  simp only [apply, map_add, map_smul]
  have ho : a • S.offset + b • S.offset = S.offset := by
    rw [← add_smul, hab, one_smul]
  calc
    S.offset + S.scale • (a • S.isometry x + b • S.isometry y) =
        (a • S.offset + b • S.offset) +
          S.scale • (a • S.isometry x + b • S.isometry y) := by rw [ho]
    _ = a • (S.offset + S.scale • S.isometry x) +
        b • (S.offset + S.scale • S.isometry y) := by module

def body (S : BodySimilarity) (K : ConvexBody) : ConvexBody where
  carrier := S '' K.carrier
  compact := K.compact.image S.continuous
  convex := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    exact ⟨a • x + b • y, K.convex hx hy ha hb hab,
      S.affine_combination x y hab⟩
  interior_nonempty := by
    change (interior (S.toHomeomorph '' K.carrier)).Nonempty
    rw [← S.toHomeomorph.image_interior]
    exact K.interior_nonempty.image S.toHomeomorph

@[simp]
theorem body_carrier (S : BodySimilarity) (K : ConvexBody) :
    (S.body K).carrier = S '' K.carrier := rfl

theorem body_similar (S : BodySimilarity) (K : ConvexBody) :
    SimilarSets K.carrier (S.body K).carrier :=
  ⟨S.scale, S.scale_pos, S.offset, S.isometry, rfl⟩

theorem image_symm_image (S : BodySimilarity) (s : Set Plane) :
    S.symm '' (S '' s) = s := by
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨S x, ⟨x, hx, rfl⟩, S.symm_apply_apply x⟩

theorem image_image_symm (S : BodySimilarity) (s : Set Plane) :
    S '' (S.symm '' s) = s := by
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨S.symm x, ⟨x, hx, rfl⟩, S.apply_symm_apply x⟩

theorem support_body (S : BodySimilarity) (K : ConvexBody) (u : Plane) :
    support (S.body K).carrier u =
      inner ℝ S.offset u + S.scale * support K.carrier (S.isometry.symm u) := by
  have hformula (x : Plane) : inner ℝ (S x) u =
      inner ℝ S.offset u + S.scale * inner ℝ x (S.isometry.symm u) := by
    simp [apply, inner_add_left, inner_smul_left,
      LinearIsometryEquiv.inner_map_eq_flip]
  apply le_antisymm
  · apply (support_le_iff (S.body K) _ _).2
    rintro _ ⟨x, hx, rfl⟩
    rw [hformula]
    exact add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (inner_le_support K _ x hx) S.scale_pos.le)
  · obtain ⟨x, hx, he⟩ := support_attained K (S.isometry.symm u)
    have h := inner_le_support (S.body K) u (S x) ⟨x, hx, rfl⟩
    simpa only [hformula, he] using h

theorem width_body (S : BodySimilarity) (K : ConvexBody) (u : Plane) :
    directionalWidth (S.body K).carrier u =
      S.scale * directionalWidth K.carrier (S.isometry.symm u) := by
  simp only [directionalWidth, S.support_body, map_neg, inner_neg_right]
  ring

theorem hasConstantWidth_body (S : BodySimilarity) (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) :
    HasConstantWidth (S.body K).carrier (S.scale * w) := by
  intro u hu
  rw [S.width_body, hw _ (by simpa using hu)]

theorem positiveConstantWidth_body (S : BodySimilarity) (K : ConvexBody)
    (hw : PositiveConstantWidth K) : PositiveConstantWidth (S.body K) := by
  obtain ⟨w, hp, hw⟩ := hw
  exact ⟨S.scale * w, mul_pos S.scale_pos hp, S.hasConstantWidth_body K hw⟩

private theorem volume_translation (p : Plane) (s : Set Plane) :
    volume ((fun x : Plane => p + x) '' s) = volume s := by
  have h := (measurePreserving_add_left (volume : Measure Plane) p).measure_preimage_emb (measurableEmbedding_addLeft p)
      ((fun x : Plane => p + x) '' s)
  have he : (fun x : Plane => p + x) ⁻¹' ((fun x => p + x) '' s) = s := by
    ext x
    simp only [mem_preimage, mem_image]
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact add_left_cancel hxy ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  rw [he] at h
  exact h.symm

private theorem volume_isometry (U : Plane ≃ₗᵢ[ℝ] Plane) (s : Set Plane) :
    volume (U '' s) = volume s := by
  let e : Plane ≃ᵐ Plane := U.toHomeomorph.toMeasurableEquiv
  have hp : MeasurePreserving e (volume : Measure Plane) volume := U.measurePreserving
  have h := hp.measure_preimage_equiv (e '' s)
  have he : e ⁻¹' (e '' s) = s := e.injective.preimage_image s
  rw [he] at h
  exact h.symm

/-- Similarity scaling for actual planar Lebesgue measure, for arbitrary sets. -/
theorem volume_image (S : BodySimilarity) (s : Set Plane) :
    volume (S '' s) = ENNReal.ofReal (S.scale ^ 2) * volume s := by
  have he : S '' s =
      (fun x : Plane => S.offset + x) '' (S.scale • (S.isometry '' s)) := by
    rw [← Set.image_smul, Set.image_image, Set.image_image]
    rfl
  rw [he, volume_translation, Measure.addHaar_smul_of_nonneg volume S.scale_pos.le,
    volume_isometry]
  simp only [Plane, finrank_euclideanSpace_fin]

theorem planarArea_image (S : BodySimilarity) (s : Set Plane) :
    planarArea (S '' s) = S.scale ^ 2 * planarArea s := by
  unfold planarArea
  rw [S.volume_image, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]

theorem body_area (S : BodySimilarity) (K : ConvexBody) :
    (S.body K).area = S.scale ^ 2 * K.area := S.planarArea_image K.carrier

def triangle (S : BodySimilarity) (T : RightTriangle) : RightTriangle where
  vertex := S T.vertex
  leg₁ := S.scale • S.isometry T.leg₁
  leg₂ := S.scale • S.isometry T.leg₂
  leg₁_ne_zero := smul_ne_zero (ne_of_gt S.scale_pos)
    (by simpa using T.leg₁_ne_zero)
  leg₂_ne_zero := smul_ne_zero (ne_of_gt S.scale_pos)
    (by simpa using T.leg₂_ne_zero)
  orthogonal := by
    simp [inner_smul_left, inner_smul_right, T.orthogonal]

theorem triangle_carrier (S : BodySimilarity) (T : RightTriangle) :
    (S.triangle T).carrier = S '' T.carrier := by
  ext x
  constructor
  · rintro ⟨a, b, ha, hb, hab, hx⟩
    refine ⟨T.vertex + a • T.leg₁ + b • T.leg₂,
      ⟨a, b, ha, hb, hab, rfl⟩, ?_⟩
    rw [hx]
    simp only [triangle, apply, map_add, map_smul]
    module
  · rintro ⟨y, ⟨a, b, ha, hb, hab, hy⟩, rfl⟩
    refine ⟨a, b, ha, hb, hab, ?_⟩
    rw [hy]
    simp only [triangle, apply, map_add, map_smul]
    module

theorem triangle_area (S : BodySimilarity) (T : RightTriangle) :
    (S.triangle T).area = S.scale ^ 2 * T.area := by
  unfold RightTriangle.area
  rw [S.triangle_carrier, S.planarArea_image]

theorem triangle_isosceles_iff (S : BodySimilarity) (T : RightTriangle) :
    (S.triangle T).Isosceles ↔ T.Isosceles := by
  simp only [RightTriangle.Isosceles, triangle, norm_smul, S.isometry.norm_map,
    Real.norm_eq_abs, abs_of_pos S.scale_pos]
  constructor
  · intro h
    exact mul_left_cancel₀ (ne_of_gt S.scale_pos) h
  · intro h
    exact congrArg (fun x : ℝ => S.scale * x) h

theorem triangle_contains_image (S : BodySimilarity) (T : RightTriangle)
    {s : Set Plane} (h : T.Contains s) : (S.triangle T).Contains (S '' s) := by
  change S '' s ⊆ (S.triangle T).carrier
  rw [S.triangle_carrier]
  exact Set.image_mono h

theorem pullback_contains (S : BodySimilarity) (K : ConvexBody) (T : RightTriangle)
    (h : T.Contains (S.body K).carrier) : (S.symm.triangle T).Contains K.carrier := by
  have h' := S.symm.triangle_contains_image T h
  change S.symm '' (S '' K.carrier) ⊆ (S.symm.triangle T).carrier at h'
  change K.carrier ⊆ (S.symm.triangle T).carrier
  simpa only [S.image_symm_image] using h'

theorem rightExtremal_body (S : BodySimilarity) {K : ConvexBody} {c : ℝ}
    (he : RightExtremal K c) : RightExtremal (S.body K) c := by
  intro T hT
  have h := he (S.symm.triangle T) (S.pullback_contains K T hT)
  rw [S.symm.triangle_area] at h
  have hm := mul_le_mul_of_nonneg_left h (sq_nonneg S.scale)
  rw [S.body_area]
  have hc : S.scale ^ 2 * (S.symm.scale ^ 2 * T.area) = T.area := by
    dsimp [symm]
    field_simp [ne_of_gt S.scale_pos]
  rw [hc] at hm
  nlinarith [hm]

theorem isoscelesExtremal_body (S : BodySimilarity) {K : ConvexBody} {c : ℝ}
    (he : IsoscelesExtremal K c) : IsoscelesExtremal (S.body K) c := by
  intro T hiso hT
  have h := he (S.symm.triangle T)
    ((S.symm.triangle_isosceles_iff T).2 hiso) (S.pullback_contains K T hT)
  rw [S.symm.triangle_area] at h
  have hm := mul_le_mul_of_nonneg_left h (sq_nonneg S.scale)
  rw [S.body_area]
  have hc : S.scale ^ 2 * (S.symm.scale ^ 2 * T.area) = T.area := by
    dsimp [symm]
    field_simp [ne_of_gt S.scale_pos]
  rw [hc] at hm
  nlinarith [hm]

end BodySimilarity

/-- The similarity used to normalize a body of width w to width one. -/
def widthNormalization (w : ℝ) (hw : 0 < w) : BodySimilarity where
  scale := w⁻¹
  scale_pos := inv_pos.mpr hw
  offset := 0
  isometry := LinearIsometryEquiv.refl ℝ Plane

theorem normalizedBody_widthOne (K : ConvexBody) {w : ℝ} (hw : 0 < w)
    (hwidth : HasConstantWidth K.carrier w) :
    HasConstantWidth ((widthNormalization w hw).body K).carrier 1 := by
  have h := (widthNormalization w hw).hasConstantWidth_body K hwidth
  simpa [widthNormalization, ne_of_gt hw] using h

/-- A proof for all width-one bodies gives the unchanged universal statement
for every positive width.  This lemma includes the actual area scaling and
the transport of a containing triangle. -/
theorem universalRightBound_of_widthOne {c : ℝ}
    (h : ∀ K : ConvexBody, HasConstantWidth K.carrier 1 →
      ∃ T : RightTriangle, T.Contains K.carrier ∧ T.area ≤ c * K.area) :
    UniversalRightBound c := by
  intro K hK
  obtain ⟨w, hw, hwidth⟩ := hK
  let S := widthNormalization w hw
  obtain ⟨T, hT, harea⟩ := h (S.body K) (normalizedBody_widthOne K hw hwidth)
  refine ⟨S.symm.triangle T, ?_, ?_⟩
  · have hc := S.symm.triangle_contains_image T hT
    simpa only [BodySimilarity.body_carrier, S.image_symm_image] using hc
  · rw [S.symm.triangle_area]
    rw [S.body_area] at harea
    have hm := mul_le_mul_of_nonneg_left harea (sq_nonneg S.symm.scale)
    have hcancel : S.symm.scale ^ 2 * S.scale ^ 2 = 1 := by
      dsimp [BodySimilarity.symm]
      field_simp [ne_of_gt S.scale_pos]
    calc
      S.symm.scale ^ 2 * T.area ≤ S.symm.scale ^ 2 * (c * (S.scale ^ 2 * K.area)) := hm
      _ = (S.symm.scale ^ 2 * S.scale ^ 2) * (c * K.area) := by ring
      _ = c * K.area := by rw [hcancel, one_mul]

theorem universalIsoscelesBound_of_widthOne {c : ℝ}
    (h : ∀ K : ConvexBody, HasConstantWidth K.carrier 1 →
      ∃ T : RightTriangle, T.Isosceles ∧ T.Contains K.carrier ∧ T.area ≤ c * K.area) :
    UniversalIsoscelesBound c := by
  intro K hK
  obtain ⟨w, hw, hwidth⟩ := hK
  let S := widthNormalization w hw
  obtain ⟨T, hiso, hT, harea⟩ := h (S.body K) (normalizedBody_widthOne K hw hwidth)
  refine ⟨S.symm.triangle T, (S.symm.triangle_isosceles_iff T).2 hiso, ?_, ?_⟩
  · have hc := S.symm.triangle_contains_image T hT
    simpa only [BodySimilarity.body_carrier, S.image_symm_image] using hc
  · rw [S.symm.triangle_area]
    rw [S.body_area] at harea
    have hm := mul_le_mul_of_nonneg_left harea (sq_nonneg S.symm.scale)
    have hcancel : S.symm.scale ^ 2 * S.scale ^ 2 = 1 := by
      dsimp [BodySimilarity.symm]
      field_simp [ne_of_gt S.scale_pos]
    calc
      S.symm.scale ^ 2 * T.area ≤ S.symm.scale ^ 2 * (c * (S.scale ^ 2 * K.area)) := hm
      _ = (S.symm.scale ^ 2 * S.scale ^ 2) * (c * K.area) := by ring
      _ = c * K.area := by rw [hcancel, one_mul]

end Linderholm
