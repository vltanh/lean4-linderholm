/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.TriangleCoordinates

/-!
# Minimum enclosing triangles exist

This gives attainment for actual right triangles and actual isosceles right
triangles enclosing an arbitrary positive-constant-width body.  It does not
assume differentiability of the boundary or any sharp analytic inequality.

The proof bounds both legs below by the width and above by an area sublevel,
then bounds the vertex using one point of the body.  Containment is expressed
by closed polynomial inequalities, so the extreme value theorem applies.

-/

@[expose] public section
noncomputable section

open Set Metric

namespace Linderholm
namespace EnclosureCompactness

abbrev Data := Plane × (Plane × Plane)

def encode (T : RightTriangle) : Data := (T.vertex, T.leg₁, T.leg₂)

def areaExpression (p : Data) : ℝ := ‖p.2.1‖ * ‖p.2.2‖ / 2

def closedContainment (p : Data) (x : Plane) : Prop :=
  0 ≤ inner ℝ (x - p.1) p.2.1 ∧
  0 ≤ inner ℝ (x - p.1) p.2.2 ∧
  inner ℝ (x - p.1) p.2.1 * ‖p.2.2‖ ^ 2 +
      inner ℝ (x - p.1) p.2.2 * ‖p.2.1‖ ^ 2 ≤
    ‖p.2.1‖ ^ 2 * ‖p.2.2‖ ^ 2

def feasible (K : ConvexBody) (w : ℝ) (iso : Bool) : Set Data :=
  {p | w ≤ ‖p.2.1‖ ∧ w ≤ ‖p.2.2‖ ∧
    inner ℝ p.2.1 p.2.2 = 0 ∧
    (∀ x ∈ K.carrier, closedContainment p x) ∧
    (iso = true → ‖p.2.1‖ = ‖p.2.2‖)}

theorem closedContainment_closed (x : Plane) :
    IsClosed {p : Data | closedContainment p x} := by
  have h₁ : Continuous (fun p : Data => inner ℝ (x - p.1) p.2.1) := by fun_prop
  have h₂ : Continuous (fun p : Data => inner ℝ (x - p.1) p.2.2) := by fun_prop
  have ha : Continuous (fun p : Data => ‖p.2.1‖ ^ 2) := by fun_prop
  have hb : Continuous (fun p : Data => ‖p.2.2‖ ^ 2) := by fun_prop
  exact (isClosed_le continuous_const h₁).inter
    ((isClosed_le continuous_const h₂).inter
      (isClosed_le ((h₁.mul hb).add (h₂.mul ha)) (ha.mul hb)))

theorem feasible_closed (K : ConvexBody) (w : ℝ) (iso : Bool) :
    IsClosed (feasible K w iso) := by
  have h₁ : IsClosed {p : Data | w ≤ ‖p.2.1‖} := isClosed_le continuous_const (by fun_prop)
  have h₂ : IsClosed {p : Data | w ≤ ‖p.2.2‖} := isClosed_le continuous_const (by fun_prop)
  have ho : IsClosed {p : Data | inner ℝ p.2.1 p.2.2 = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  have hc : IsClosed {p : Data | ∀ x ∈ K.carrier, closedContainment p x} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _ => closedContainment_closed x
  have hi : IsClosed {p : Data | iso = true → ‖p.2.1‖ = ‖p.2.2‖} := by
    cases iso
    · simp
    · simpa using (isClosed_eq
        (show Continuous (fun p : Data => ‖p.2.1‖) by fun_prop)
        (show Continuous (fun p : Data => ‖p.2.2‖) by fun_prop))
  exact h₁.inter (h₂.inter (ho.inter (hc.inter hi)))

theorem areaExpression_continuous : Continuous areaExpression := by
  unfold areaExpression
  fun_prop

def decode (K : ConvexBody) {w : ℝ} (hw : 0 < w) (iso : Bool)
    (p : Data) (hp : p ∈ feasible K w iso) : RightTriangle where
  vertex := p.1
  leg₁ := p.2.1
  leg₂ := p.2.2
  leg₁_ne_zero := by
    intro h
    have hb := hp.1
    rw [h, norm_zero] at hb
    linarith
  leg₂_ne_zero := by
    intro h
    have hb := hp.2.1
    rw [h, norm_zero] at hb
    linarith
  orthogonal := hp.2.2.1

theorem decode_contains (K : ConvexBody) {w : ℝ} (hw : 0 < w) (iso : Bool)
    (p : Data) (hp : p ∈ feasible K w iso) :
    (decode K hw iso p hp).Contains K.carrier := by
  intro x hx
  apply ((decode K hw iso p hp).mem_carrier_iff x).2
  exact hp.2.2.2.1 x hx

theorem decode_isosceles (K : ConvexBody) {w : ℝ} (hw : 0 < w) (iso : Bool)
    (p : Data) (hp : p ∈ feasible K w iso) (hi : iso = true) :
    (decode K hw iso p hp).Isosceles := hp.2.2.2.2 hi

theorem decode_area (K : ConvexBody) {w : ℝ} (hw : 0 < w) (iso : Bool)
    (p : Data) (hp : p ∈ feasible K w iso) :
    (decode K hw iso p hp).area = areaExpression p := by
  rw [RightTriangle.area_eq_half_leg_product]
  rfl

theorem encode_mem (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (iso : Bool) (T : RightTriangle)
    (hc : T.Contains K.carrier) (hi : iso = true → T.Isosceles) :
    encode T ∈ feasible K w iso := by
  refine ⟨T.width_le_leg₁ K hw hc, T.width_le_leg₂ K hw hc, T.orthogonal, ?_, hi⟩
  intro x hx
  exact (T.mem_carrier_iff x).1 (hc hx)

def boundingSet (R : ℝ) : Set Data :=
  closedBall (0 : Plane) R ×ˢ (closedBall (0 : Plane) R ×ˢ closedBall (0 : Plane) R)

theorem boundingSet_compact (R : ℝ) : IsCompact (boundingSet R) :=
  (isCompact_closedBall (0 : Plane) R).prod
    ((isCompact_closedBall (0 : Plane) R).prod (isCompact_closedBall (0 : Plane) R))

theorem encode_bounded (K : ConvexBody) {w M : ℝ}
    (hwpos : 0 < w) (hw : HasConstantWidth K.carrier w)
    {x : Plane} (hx : x ∈ K.carrier) (hM : 0 < M)
    (T : RightTriangle) (hc : T.Contains K.carrier) (ha : T.area ≤ M) :
    encode T ∈ boundingSet (‖x‖ + 2 * (2 * M / w) + 1) := by
  let B := 2 * M / w
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨h₁, h₂⟩ := T.leg_norms_le_of_area_le K hwpos hw hc ha
  have hv := T.vertex_norm_le (hc hx) hB h₁ h₂
  change T.vertex ∈ closedBall (0 : Plane) (‖x‖ + 2 * B + 1) ∧
    T.leg₁ ∈ closedBall (0 : Plane) (‖x‖ + 2 * B + 1) ∧
    T.leg₂ ∈ closedBall (0 : Plane) (‖x‖ + 2 * B + 1)
  simp only [mem_closedBall, dist_zero_right]
  have hn := norm_nonneg x
  exact ⟨by linarith, by dsimp [B] at *; linarith,
    by dsimp [B] at *; linarith⟩

/-- Compactness on a genuine area sublevel. The optional isosceles constraint
is closed, and the same proof handles both enclosure problems. -/
theorem exists_minimal (K : ConvexBody) {w : ℝ} (hwpos : 0 < w)
    (hw : HasConstantWidth K.carrier w) (iso : Bool)
    (T₀ : RightTriangle) (hc₀ : T₀.Contains K.carrier)
    (hi₀ : iso = true → T₀.Isosceles) :
    ∃ T : RightTriangle, T.Contains K.carrier ∧
      (iso = true → T.Isosceles) ∧
      ∀ S : RightTriangle, S.Contains K.carrier →
        (iso = true → S.Isosceles) → T.area ≤ S.area := by
  obtain ⟨x, hx⟩ := K.nonempty
  let R := ‖x‖ + 2 * (2 * T₀.area / w) + 1
  let C := boundingSet R ∩ feasible K w iso
  have hCcompact : IsCompact C :=
    (boundingSet_compact R).inter_right (feasible_closed K w iso)
  have h₀ : encode T₀ ∈ C :=
    ⟨encode_bounded K hwpos hw hx T₀.area_pos T₀ hc₀ (le_refl _),
      encode_mem K hw iso T₀ hc₀ hi₀⟩
  obtain ⟨p, hp, hmin⟩ := hCcompact.exists_isMinOn ⟨encode T₀, h₀⟩
    areaExpression_continuous.continuousOn
  let T := decode K hwpos iso p hp.2
  have hTa : T.area = areaExpression p := decode_area K hwpos iso p hp.2
  have hT₀ : T.area ≤ T₀.area := by
    have hm : areaExpression p ≤ areaExpression (encode T₀) := hmin h₀
    rwa [hTa, T₀.area_eq_half_leg_product]
  refine ⟨T, decode_contains K hwpos iso p hp.2,
    decode_isosceles K hwpos iso p hp.2, ?_⟩
  intro S hc hi
  by_cases ha : S.area ≤ T₀.area
  · have hS : encode S ∈ C :=
      ⟨encode_bounded K hwpos hw hx T₀.area_pos S hc ha,
        encode_mem K hw iso S hc hi⟩
    have hm : areaExpression p ≤ areaExpression (encode S) := hmin hS
    rwa [hTa, S.area_eq_half_leg_product]
  · exact hT₀.trans (le_of_lt (lt_of_not_ge ha))

end EnclosureCompactness

/-- Every positive-constant-width body has an actual minimum-area containing
right triangle. The quantifier is over all genuine right triangles. -/
theorem exists_minimal_right_triangle (K : ConvexBody) (hw : PositiveConstantWidth K) :
    ∃ T : RightTriangle, T.Contains K.carrier ∧
      ∀ S : RightTriangle, S.Contains K.carrier → T.area ≤ S.area := by
  obtain ⟨T₀, hi₀, hc₀⟩ := SupportTriangles.exists_supporting_isosceles K hw 0
  obtain ⟨w, hwpos, hwidth⟩ := hw
  obtain ⟨T, hc, _, hmin⟩ := EnclosureCompactness.exists_minimal
    K hwpos hwidth false T₀ hc₀ (by simp)
  exact ⟨T, hc, fun S hS => hmin S hS (by simp)⟩

theorem exists_minimal_isosceles_triangle (K : ConvexBody) (hw : PositiveConstantWidth K) :
    ∃ T : RightTriangle, T.Isosceles ∧ T.Contains K.carrier ∧
      ∀ S : RightTriangle, S.Isosceles → S.Contains K.carrier → T.area ≤ S.area := by
  obtain ⟨T₀, hi₀, hc₀⟩ := SupportTriangles.exists_supporting_isosceles K hw 0
  obtain ⟨w, hwpos, hwidth⟩ := hw
  obtain ⟨T, hc, hi, hmin⟩ := EnclosureCompactness.exists_minimal
    K hwpos hwidth true T₀ hc₀ (fun _ => hi₀)
  exact ⟨T, hi rfl, hc, fun S hS hC => hmin S hC (fun _ => hS)⟩

end Linderholm
