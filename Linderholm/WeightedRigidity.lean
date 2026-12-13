module

public import Mathlib

@[expose] public section

/-!
# Zero weighted curvature discrepancy

This uncompiled draft proves the measure-theoretic zero-defect implication.
A nonnegative discrepancy with zero cosine-weighted moment vanishes almost
everywhere. The cosine zeros are shown to form a countable null set, including
for arbitrary phase shifts and nonzero real frequencies. No continuity of
the discrepancy is required.

Recovering a convex body up to translation from equality of its curvature
densities remains a separate support-function uniqueness theorem.
-/

noncomputable section

namespace Linderholm.WeightedRigidity

open MeasureTheory

theorem ae_zero_of_zero_weighted_integral
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (v q : X → ℝ)
    (hv : ∀ᵐ x ∂μ, 0 ≤ v x) (hq : ∀ᵐ x ∂μ, 0 < q x)
    (hi : Integrable (fun x => v x * q x) μ)
    (hzero : ∫ x, v x * q x ∂μ = 0) : v =ᵐ[μ] 0 := by
  have hnonneg : ∀ᵐ x ∂μ, 0 ≤ v x * q x := by
    filter_upwards [hv, hq] with x hx hqx
    exact mul_nonneg hx hqx.le
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnonneg hi).mp hzero
  filter_upwards [hz, hq] with x hx hqx
  change v x * q x = 0 at hx
  exact (mul_eq_zero.mp hx).resolve_right hqx.ne'

/-- A direct proof that the zero set has no hidden positive-measure part. -/
theorem cosine_zero_set_countable (a b : ℝ) (ha : a ≠ 0) :
    Set.Countable {x : ℝ | Real.cos (a * x + b) = 0} := by
  let z : ℤ → ℝ := fun n => ((n : ℝ) * Real.pi - b - Real.pi / 2) / a
  apply (Set.countable_range z).mono
  intro x hx
  have hs : Real.sin (a * x + b + Real.pi / 2) = 0 := by
    rw [Real.sin_add_pi_div_two]
    exact hx
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hs
  refine ⟨n, ?_⟩
  dsimp [z]
  apply (div_eq_iff ha).mpr
  linarith

theorem abs_cosine_pos_ae (a b : ℝ) (ha : a ≠ 0) :
    ∀ᵐ x : ℝ ∂volume, 0 < |Real.cos (a * x + b)| := by
  have hz : volume {x : ℝ | Real.cos (a * x + b) = 0} = 0 :=
    (cosine_zero_set_countable a b ha).measure_zero volume
  have hn : ∀ᵐ x : ℝ ∂volume, Real.cos (a * x + b) ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using hz
  filter_upwards [hn] with x hx
  exact abs_pos.mpr hx

theorem zero_cosine_moment_forces_zero
    (s : Set ℝ) (v : ℝ → ℝ) (a b : ℝ) (ha : a ≠ 0)
    (hv : ∀ᵐ x ∂volume.restrict s, 0 ≤ v x)
    (hi : Integrable (fun x => v x * |Real.cos (a * x + b)|)
      (volume.restrict s))
    (hzero : ∫ x in s, v x * |Real.cos (a * x + b)| = 0) :
    v =ᵐ[volume.restrict s] 0 := by
  exact ae_zero_of_zero_weighted_integral (volume.restrict s)
    v (fun x => |Real.cos (a * x + b)|) hv
    (ae_restrict_of_ae (abs_cosine_pos_ae a b ha)) hi hzero

/-- Equality of the curvature densities follows from zero weighted distance;
this includes the seventh-harmonic discrepancy used by both rigidity proofs. -/
theorem eq_ae_of_zero_cosine_weighted_distance
    (s : Set ℝ) (r r₀ : ℝ → ℝ) (a b : ℝ) (ha : a ≠ 0)
    (hi : Integrable (fun x => |r x - r₀ x| * |Real.cos (a * x + b)|)
      (volume.restrict s))
    (hzero : ∫ x in s, |r x - r₀ x| * |Real.cos (a * x + b)| = 0) :
    r =ᵐ[volume.restrict s] r₀ := by
  have hz := zero_cosine_moment_forces_zero s (fun x => |r x - r₀ x|)
    a b ha (Filter.Eventually.of_forall fun x => abs_nonneg _) hi hzero
  filter_upwards [hz] with x hx
  change |r x - r₀ x| = 0 at hx
  exact sub_eq_zero.mp (abs_eq_zero.mp hx)

/-- A nonzero curvature discrepancy has a strictly positive weighted moment.
The conclusion concerns arbitrary measurable densities, including bang-bang
curvatures at their switching points. -/
theorem cosine_weighted_distance_pos
    (s : Set ℝ) (r r₀ : ℝ → ℝ) (a b : ℝ) (ha : a ≠ 0)
    (hi : Integrable (fun x => |r x - r₀ x| * |Real.cos (a * x + b)|)
      (volume.restrict s))
    (hne : ¬r =ᵐ[volume.restrict s] r₀) :
    0 < ∫ x in s, |r x - r₀ x| * |Real.cos (a * x + b)| := by
  have hnonneg : 0 ≤ ∫ x in s, |r x - r₀ x| * |Real.cos (a * x + b)| :=
    integral_nonneg (fun x => mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hnot : (∫ x in s, |r x - r₀ x| * |Real.cos (a * x + b)|) ≠ 0 := by
    intro hz
    exact hne (eq_ae_of_zero_cosine_weighted_distance s r r₀ a b ha hi hz)
  exact lt_of_le_of_ne hnonneg (Ne.symm hnot)

end Linderholm.WeightedRigidity
