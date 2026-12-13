/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.SupportExhaustion
public import Linderholm.Similarity

/-!
# Unrestricted right-triangle enclosures: geometric certificate transfer

These statements concern arbitrary planar convex bodies, without a
constant-width hypothesis.  The point-product inequality is the elementary
geometric certificate in John W. G. Seamons, *A Pentagonal Counterexample to
the Linderholm Conjecture*, 10 November 2026, DOI 10.5281/zenodo.24095174.

The sandwich theorem transfers any actual geometric lower bound to every
body between a smaller similar copy and the original body.  It does not
assume the missing conclusion of the unrestricted conjecture.

Uncompiled source draft. No Lean, Lake, build, kernel check, or CI was run.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace Linderholm.Unrestricted

/-- The original unrestricted bound: no constant-width premise. -/
def UniversalRightBound (c : ℝ) : Prop :=
  ∀ K : ConvexBody, ∃ T : RightTriangle,
    T.Contains K.carrier ∧ T.area ≤ c * K.area

/-- Linderholm's factor-two assertion, independently of a proposed proof. -/
def LinderholmConjecture : Prop := UniversalRightBound 2

/-- The two inward coordinates in an oriented orthonormal frame. -/
def firstCoordinate (r z : Plane) (θ : ℝ) : ℝ :=
  inner ℝ (z - r) (normal θ)

def secondCoordinate (r z : Plane) (θ : ℝ) : ℝ :=
  inner ℝ (z - r) (SupportTriangles.tangent θ)

theorem coordinates_of_mem (T : RightTriangle) (θ : ℝ)
    (h₁ : T.leg₁ = ‖T.leg₁‖ • normal θ)
    (h₂ : T.leg₂ = ‖T.leg₂‖ • SupportTriangles.tangent θ)
    {z : Plane} (hz : z ∈ T.carrier) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 ∧
      firstCoordinate T.vertex z θ = a * ‖T.leg₁‖ ∧
      secondCoordinate T.vertex z θ = b * ‖T.leg₂‖ := by
  have h₁n : inner ℝ T.leg₁ (normal θ) = ‖T.leg₁‖ := by
    conv_lhs => rw [h₁]
    simp [inner_smul_left, SupportTriangles.normal_inner_self]
  have h₂n : inner ℝ T.leg₂ (normal θ) = 0 := by
    rw [h₂]
    simp [inner_smul_left, SupportTriangles.tangent_inner_normal]
  have h₁t : inner ℝ T.leg₁ (SupportTriangles.tangent θ) = 0 := by
    rw [h₁]
    simp [inner_smul_left, SupportTriangles.normal_inner_tangent]
  have h₂t : inner ℝ T.leg₂ (SupportTriangles.tangent θ) = ‖T.leg₂‖ := by
    conv_lhs => rw [h₂]
    simp [inner_smul_left, SupportTriangles.tangent_inner_self]
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  refine ⟨a, b, ha, hb, hab, ?_, ?_⟩
  · simp [firstCoordinate, inner_sub_left, inner_add_left,
      inner_smul_left, h₁n, h₂n]
  · simp [secondCoordinate, inner_sub_left, inner_add_left,
      inner_smul_left, h₁t, h₂t]

theorem coordinates_nonneg (T : RightTriangle) (θ : ℝ)
    (h₁ : T.leg₁ = ‖T.leg₁‖ • normal θ)
    (h₂ : T.leg₂ = ‖T.leg₂‖ • SupportTriangles.tangent θ)
    {z : Plane} (hz : z ∈ T.carrier) :
    0 ≤ firstCoordinate T.vertex z θ ∧
      0 ≤ secondCoordinate T.vertex z θ := by
  obtain ⟨a, b, ha, hb, _, hx, hy⟩ := coordinates_of_mem T θ h₁ h₂ hz
  rw [hx, hy]
  exact ⟨mul_nonneg ha (norm_nonneg _), mul_nonneg hb (norm_nonneg _)⟩

/-- One point gives a lower bound for the actual Lebesgue area of a right
triangle. Its legs may have arbitrary positive lengths. -/
theorem point_product_lower_bound (T : RightTriangle) (θ : ℝ)
    (h₁ : T.leg₁ = ‖T.leg₁‖ • normal θ)
    (h₂ : T.leg₂ = ‖T.leg₂‖ • SupportTriangles.tangent θ)
    {z : Plane} (hz : z ∈ T.carrier) :
    2 * firstCoordinate T.vertex z θ *
      secondCoordinate T.vertex z θ ≤ T.area := by
  obtain ⟨a, b, ha, hb, hab, hx, hy⟩ := coordinates_of_mem T θ h₁ h₂ hz
  have hsq : (a + b) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - (a + b) by linarith)
      (show 0 ≤ 1 + (a + b) by linarith)]
  have hab' : 2 * a * b ≤ (1 / 2 : ℝ) := by
    nlinarith [sq_nonneg (a - b)]
  have hm := mul_le_mul_of_nonneg_right hab'
    (mul_nonneg (norm_nonneg T.leg₁) (norm_nonneg T.leg₂))
  rw [hx, hy, T.area_eq_half_leg_product]
  nlinarith only [hm]

/-- The two named vertices need not be the actual support contacts. -/
theorem vertex_point_product_lower_bound (T : RightTriangle) (θ : ℝ)
    (h₁ : T.leg₁ = ‖T.leg₁‖ • normal θ)
    (h₂ : T.leg₂ = ‖T.leg₂‖ • SupportTriangles.tangent θ)
    {p q z : Plane} (hp : p ∈ T.carrier) (hq : q ∈ T.carrier)
    (hz : z ∈ T.carrier)
    (hx : 0 ≤ firstCoordinate p z θ)
    (hy : 0 ≤ secondCoordinate q z θ) :
    2 * firstCoordinate p z θ * secondCoordinate q z θ ≤ T.area := by
  have hp₀ := (coordinates_nonneg T θ h₁ h₂ hp).1
  have hq₀ := (coordinates_nonneg T θ h₁ h₂ hq).2
  have hz₀ := coordinates_nonneg T θ h₁ h₂ hz
  have hxle : firstCoordinate p z θ ≤ firstCoordinate T.vertex z θ := by
    simp only [firstCoordinate, inner_sub_left] at hp₀ ⊢
    linarith
  have hyle : secondCoordinate q z θ ≤ secondCoordinate T.vertex z θ := by
    simp only [secondCoordinate, inner_sub_left] at hq₀ ⊢
    linarith
  have hprod := mul_le_mul hxle hyle hy hz₀.1
  calc
    2 * firstCoordinate p z θ * secondCoordinate q z θ =
        2 * (firstCoordinate p z θ * secondCoordinate q z θ) := by ring
    _ ≤ 2 * (firstCoordinate T.vertex z θ *
        secondCoordinate T.vertex z θ) :=
      mul_le_mul_of_nonneg_left hprod (by norm_num)
    _ ≤ T.area := by
      simpa only [mul_assoc] using point_product_lower_bound T θ h₁ h₂ hz

/-- A sufficient orientation certificate. This is a geometric proof interface,
not an extra premise inserted into the unrestricted conjecture. -/
def OrientationCertificate (s : Set Plane) (M : ℝ) : Prop :=
  ∀ θ : ℝ, ∃ p ∈ s, ∃ q ∈ s, ∃ z ∈ s,
    0 ≤ firstCoordinate p z θ ∧
    0 ≤ secondCoordinate q z θ ∧
    M ≤ firstCoordinate p z θ * secondCoordinate q z θ

/-- Complete transfer from an all-orientation certificate to all actual
containing triangles, including reflected triangles and unequal legs. -/
theorem lower_bound_of_orientation_certificate {s : Set Plane} {M : ℝ}
    (hcert : OrientationCertificate s M) (T : RightTriangle)
    (hT : T.Contains s) : 2 * M ≤ T.area := by
  obtain ⟨S, θ, hcarrier, harea, _, h₁, h₂⟩ :=
    SupportExhaustion.oriented_frame T
  have hS : S.Contains s := by simpa only [RightTriangle.Contains, hcarrier] using hT
  obtain ⟨p, hp, q, hq, z, hz, hx, hy, hprod⟩ := hcert θ
  have hbound := vertex_point_product_lower_bound S θ h₁ h₂
    (hS hp) (hS hq) (hS hz) hx hy
  rw [harea] at hbound
  nlinarith

theorem area_mono {K L : ConvexBody} (h : K.carrier ⊆ L.carrier) :
    K.area ≤ L.area := by
  exact ENNReal.toReal_mono L.volume_ne_top (measure_mono h)

/-- Similarity and inclusion preserve a quantitative enclosure obstruction. -/
theorem lower_bound_of_similarity_sandwich (K L : ConvexBody)
    (S : BodySimilarity) {c : ℝ} (hc : 0 ≤ c)
    (hK : RightExtremal K c)
    (hin : (S.body K).carrier ⊆ L.carrier)
    (hout : L.carrier ⊆ K.carrier) :
    RightExtremal L (S.scale ^ 2 * c) := by
  intro T hT
  have hsmall := S.rightExtremal_body hK T (hin.trans hT)
  rw [S.body_area] at hsmall
  have hA := area_mono hout
  have hm := mul_le_mul_of_nonneg_left hA (mul_nonneg (sq_nonneg S.scale) hc)
  nlinarith only [hsmall, hm]

/-- A strict lower bound disproves the corresponding unrestricted constant. -/
theorem not_universal_of_strict_lower_bound (K : ConvexBody)
    {c d : ℝ} (hK : RightExtremal K c) (hcd : d < c) :
    ¬ UniversalRightBound d := by
  intro h
  obtain ⟨T, hT, harea⟩ := h K
  have hlow := hK T hT
  have hstrict := mul_lt_mul_of_pos_right hcd K.area_pos
  linarith

theorem not_linderholm_of_similarity_sandwich (K L : ConvexBody)
    (S : BodySimilarity) {c : ℝ} (hc : 0 ≤ c)
    (hK : RightExtremal K c)
    (hin : (S.body K).carrier ⊆ L.carrier)
    (hout : L.carrier ⊆ K.carrier)
    (hgap : 2 < S.scale ^ 2 * c) : ¬ LinderholmConjecture := by
  exact not_universal_of_strict_lower_bound L
    (lower_bound_of_similarity_sandwich K L S hc hK hin hout) hgap

end Linderholm.Unrestricted
