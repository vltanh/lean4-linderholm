/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.UnrestrictedCore

/-!
# Two rational slope charts cover all containing right triangles

An arbitrary positively oriented unit frame either lies in a directly checked
slope chart or becomes one after vertical reflection and exchanging its two
directions.  The exchange is essential: opposite right-angle corners are not
identified.  This is the geometric coverage argument used by Seamons's
pentagon certificate, stated for any vertically symmetric set and any bound.

The conclusion is about actual Lebesgue triangle area, not a sampled angular
minimum.  Uncompiled source draft.
-/

@[expose] public section
noncomputable section

open Set

namespace Linderholm.UnrestrictedCharts

open Unrestricted

def rawU (s t : ℝ) : Plane := !₂[s, s * t]
def rawV (s t : ℝ) : Plane := !₂[-s * t, s]
def reflection (z : Plane) : Plane := !₂[-z 0, z 1]

theorem reflection_sub (x y : Plane) :
    reflection (x - y) = reflection x - reflection y := by
  ext i
  fin_cases i <;> simp [reflection] <;> ring

theorem reflection_inner (x y : Plane) :
    inner ℝ (reflection x) (reflection y) = inner ℝ x y := by
  simp [reflection, PiLp.inner_apply, Fin.sum_univ_two]

theorem reflection_linear_combination (a b : ℝ) (x y : Plane) :
    reflection (a • x + b • y) = a • reflection x + b • reflection y := by
  ext i
  fin_cases i <;> simp [reflection] <;> ring

/-- Exact data required on the two checked quarters of the orientation circle. -/
def TwoChartCertificate (K : Set Plane) (M : ℝ) : Prop :=
  ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ t ∈ Icc (-1 : ℝ) 1,
    ∃ p ∈ K, ∃ q ∈ K, ∃ z ∈ K,
      0 ≤ inner ℝ (z - p) (rawU s t) ∧
      0 ≤ inner ℝ (z - q) (rawV s t) ∧
      M * (1 + t ^ 2) ≤
        inner ℝ (z - p) (rawU s t) * inner ℝ (z - q) (rawV s t)

/-- No square root is required to normalize the rational slope parameter. -/
theorem unit_chart {a b : ℝ} (hunit : a ^ 2 + b ^ 2 = 1)
    (hdom : |b| ≤ |a|) :
    ∃ λ s t : ℝ, 0 < λ ∧ (s = 1 ∨ s = -1) ∧
      t ∈ Icc (-1 : ℝ) 1 ∧
      a = λ * s ∧ b = λ * s * t ∧ λ ^ 2 * (1 + t ^ 2) = 1 := by
  have ha₀ : a ≠ 0 := by
    intro ha
    rw [ha, abs_zero] at hdom
    have hb : b = 0 := abs_nonpos_iff.mp hdom
    norm_num [ha, hb] at hunit
  have haabs : 0 < |a| := abs_pos.mpr ha₀
  have htab : |b / a| ≤ 1 := by
    rw [abs_div]
    exact (div_le_one haabs).2 hdom
  have ht : b / a ∈ Icc (-1 : ℝ) 1 := by
    exact abs_le.mp htab
  have he : a ^ 2 * (1 + (b / a) ^ 2) = 1 := by
    calc
      a ^ 2 * (1 + (b / a) ^ 2) = a ^ 2 + b ^ 2 := by
        field_simp [ha₀] <;> ring
      _ = 1 := hunit
  by_cases ha : 0 < a
  · refine ⟨a, 1, b / a, ha, Or.inl rfl, ht, ?_, ?_, he⟩
    · ring
    · field_simp [ha₀] <;> ring
  · have hneg : a < 0 := lt_of_le_of_ne (le_of_not_gt ha) ha₀
    refine ⟨-a, -1, b / a, neg_pos.mpr hneg, Or.inr rfl, ht, ?_, ?_, ?_⟩
    · ring
    · field_simp [ha₀] <;> ring
    · simpa only [neg_sq] using he

theorem scaled_product {λ M X Y t : ℝ}
    (hnorm : λ ^ 2 * (1 + t ^ 2) = 1)
    (hprod : M * (1 + t ^ 2) ≤ X * Y) :
    M ≤ (λ * X) * (λ * Y) := by
  calc
    M = M * (λ ^ 2 * (1 + t ^ 2)) := by rw [hnorm]; ring
    _ = λ ^ 2 * (M * (1 + t ^ 2)) := by ring
    _ ≤ λ ^ 2 * (X * Y) := mul_le_mul_of_nonneg_left hprod (sq_nonneg λ)
    _ = (λ * X) * (λ * Y) := by ring

/-- All orientations, including the two quarters obtained by reflection and
leg exchange, follow from the two exact slope charts. -/
theorem orientation_certificate_of_two_charts {K : Set Plane} {M : ℝ}
    (hreflection : ∀ z ∈ K, reflection z ∈ K)
    (hcharts : TwoChartCertificate K M) : OrientationCertificate K M := by
  intro θ
  have hunit := Real.cos_sq_add_sin_sq θ
  by_cases hdom : |Real.sin θ| ≤ |Real.cos θ|
  · obtain ⟨λ, s, t, hλ, hs, ht, ha, hb, hnorm⟩ := unit_chart hunit hdom
    obtain ⟨p, hp, q, hq, z, hz, hx, hy, hprod⟩ := hcharts s hs t ht
    have hu : normal θ = λ • rawU s t := by
      ext i
      fin_cases i <;> simp [normal, rawU, ha, hb] <;> ring
    have hv : SupportTriangles.tangent θ = λ • rawV s t := by
      ext i
      fin_cases i <;> simp [SupportTriangles.tangent, rawV, ha, hb] <;> ring
    have heX : firstCoordinate p z θ = λ * inner ℝ (z - p) (rawU s t) := by
      rw [firstCoordinate, hu, inner_smul_right]
    have heY : secondCoordinate q z θ = λ * inner ℝ (z - q) (rawV s t) := by
      rw [secondCoordinate, hv, inner_smul_right]
    refine ⟨p, hp, q, hq, z, hz, ?_, ?_, ?_⟩
    · rw [heX]
      exact mul_nonneg hλ.le hx
    · rw [heY]
      exact mul_nonneg hλ.le hy
    · rw [heX, heY]
      exact scaled_product hnorm hprod
  · have hunit' : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := by nlinarith
    have hdom' : |Real.cos θ| ≤ |Real.sin θ| := (lt_of_not_ge hdom).le
    obtain ⟨λ, s, t, hλ, hs, ht, hb, ha, hnorm⟩ := unit_chart hunit' hdom'
    obtain ⟨p, hp, q, hq, z, hz, hx, hy, hprod⟩ := hcharts s hs t ht
    have hu : normal θ = λ • reflection (rawV s t) := by
      ext i
      fin_cases i <;> simp [normal, rawV, reflection, ha, hb] <;> ring
    have hv : SupportTriangles.tangent θ = λ • reflection (rawU s t) := by
      ext i
      fin_cases i <;> simp [SupportTriangles.tangent, rawU, reflection, ha, hb] <;> ring
    have heX : firstCoordinate (reflection q) (reflection z) θ =
        λ * inner ℝ (z - q) (rawV s t) := by
      rw [firstCoordinate, hu, inner_smul_right, ← reflection_sub, reflection_inner]
    have heY : secondCoordinate (reflection p) (reflection z) θ =
        λ * inner ℝ (z - p) (rawU s t) := by
      rw [secondCoordinate, hv, inner_smul_right, ← reflection_sub, reflection_inner]
    refine ⟨reflection q, hreflection q hq, reflection p, hreflection p hp,
      reflection z, hreflection z hz, ?_, ?_, ?_⟩
    · rw [heX]
      exact mul_nonneg hλ.le hy
    · rw [heY]
      exact mul_nonneg hλ.le hx
    · rw [heX, heY, mul_comm (λ * inner ℝ (z - q) (rawV s t))]
      exact scaled_product hnorm hprod

theorem triangle_area_lower_bound {K : Set Plane} {M : ℝ}
    (hreflection : ∀ z ∈ K, reflection z ∈ K)
    (hcharts : TwoChartCertificate K M) (T : RightTriangle)
    (hT : T.Contains K) : 2 * M ≤ T.area :=
  lower_bound_of_orientation_certificate
    (orientation_certificate_of_two_charts hreflection hcharts) T hT

/-- Reflection closure of a finite vertex set passes to its genuine convex hull. -/
theorem convexHull_reflection {n : ℕ} (v : Fin n → Plane)
    (hvertices : ∀ i, ∃ j, reflection (v i) = v j) :
    ∀ z ∈ convexHull ℝ (range v), reflection z ∈ convexHull ℝ (range v) := by
  have hbase : range v ⊆ {z | reflection z ∈ convexHull ℝ (range v)} := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := hvertices i
    rw [hj]
    exact subset_convexHull ℝ (range v) (mem_range_self j)
  have hconvex : Convex ℝ {z | reflection z ∈ convexHull ℝ (range v)} := by
    intro x hx y hy a b ha hb hab
    change reflection (a • x + b • y) ∈ convexHull ℝ (range v)
    rw [reflection_linear_combination]
    exact (convex_convexHull ℝ (range v)) hx hy ha hb hab
  exact convexHull_min hbase hconvex

end Linderholm.UnrestrictedCharts
