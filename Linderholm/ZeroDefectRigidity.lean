/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.ActualRecovery
public import Linderholm.WeightedRigidity
public import Linderholm.CurvatureRigidity
public import Linderholm.HeptagonAreaIntegral

/-!
# Zero actual seventh defect determines the entire heptagon

The reference step function is identified with the actual curvature of the
seven-disk heptagon. Zero weighted distance gives equality almost everywhere
on one period. Periodicity extends the equality to the real line, and
support uniqueness identifies a translate of the heptagon.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter

namespace Linderholm.ZeroDefect

theorem periodic_ae_eq_of_period {E : Type*} {f g : ℝ → E} {p : ℝ}
    (hp : 0 < p) (hf : Function.Periodic f p) (hg : Function.Periodic g p)
    (heq : f =ᵐ[volume.restrict (Ioc 0 p)] g) : f =ᵐ[volume] g := by
  have hbase : ∀ᵐ t : ℝ, t ∈ Ioc 0 p → f t = g t :=
    (ae_restrict_iff' measurableSet_Ioc).mp heq
  have hshift (n : ℤ) : ∀ᵐ t : ℝ,
      t + (n : ℝ) * p ∈ Ioc 0 p → f (t + (n : ℝ) * p) = g (t + (n : ℝ) * p) :=
    (eventually_add_right_iff volume ((n : ℝ) * p)).2 hbase
  have hall : ∀ᵐ t : ℝ, ∀ n : ℤ,
      t + (n : ℝ) * p ∈ Ioc 0 p → f (t + (n : ℝ) * p) = g (t + (n : ℝ) * p) :=
    ae_all_iff.mpr hshift
  filter_upwards [hall] with t ht
  obtain ⟨n, hn, _⟩ := existsUnique_add_zsmul_mem_Ioc hp t 0
  rw [zsmul_eq_mul, zero_add] at hn
  have h := ht n hn
  rwa [hf.int_mul n t, hg.int_mul n t] at h

theorem cos_seven_vertex_shift (k : ℤ) (t : ℝ) :
    Real.cos (7 * (HeptagonSupport.angle k + t)) = Real.cos (7 * t) := by
  have he : 7 * (HeptagonSupport.angle k + t) = (k : ℝ) * (2 * Real.pi) + 7 * t := by
    unfold HeptagonSupport.angle heptagonP
    ring
  have hs : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
    simpa only [sub_zero, Real.sin_zero, neg_zero] using Real.sin_int_mul_two_pi_sub 0 k
  rw [he, Real.cos_add, Real.cos_int_mul_two_pi, hs]
  ring

theorem cos_seven_switch (t : ℝ)
    (ht : t = -heptagonL ∨ t = heptagonL ∨ t = 3 * heptagonL) :
    Real.cos (7 * t) = 0 := by
  rcases ht with rfl | rfl | rfl
  · rw [show 7 * -heptagonL = -(Real.pi / 2) by unfold heptagonL; ring]
    simp
  · rw [show 7 * heptagonL = Real.pi / 2 by unfold heptagonL; ring]
    simp
  · rw [show 7 * (3 * heptagonL) = Real.pi / 2 + Real.pi by unfold heptagonL; ring]
    simp

theorem heptagon_reference_away_from_switches {t : ℝ} (hc : Real.cos (7 * t) ≠ 0) :
    centeredCurvature heptagonBody 1 t = ActualRecovery.referenceStep t := by
  obtain ⟨k, u, ht, hu₀, hu₁⟩ := HeptagonSupport.angle_cell t
  have hcu : Real.cos (7 * u) ≠ 0 := by simpa only [ht, cos_seven_vertex_shift] using hc
  have hulo : -heptagonL < u := lt_of_le_of_ne hu₀ (by
    intro h
    exact hcu (cos_seven_switch u (Or.inl h.symm)))
  have huhi : u < 3 * heptagonL := lt_of_le_of_ne hu₁ (by
    intro h
    exact hcu (cos_seven_switch u (Or.inr (Or.inr h))))
  rw [ht]
  by_cases hmid : u ≤ heptagonL
  · have humid : u < heptagonL := lt_of_le_of_ne hmid (by
      intro h
      exact hcu (cos_seven_switch u (Or.inr (Or.inl h))))
    have hpos : 0 < Real.cos (7 * u) := Real.cos_pos_of_mem_Ioo (by
      unfold heptagonL at hulo humid
      constructor <;> linarith)
    simp only [centeredCurvature,
      HeptagonSupport.curvature_vertex_cell k hulo humid,
      ActualRecovery.referenceStep, cos_seven_vertex_shift, if_pos hpos.le]
    norm_num
  · have humid : heptagonL < u := lt_of_not_ge hmid
    have hneg : Real.cos (7 * u) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt
      (by unfold heptagonL at humid; linarith)
      (by unfold heptagonL at huhi; linarith)
    simp only [centeredCurvature,
      HeptagonSupport.curvature_arc_cell k humid huhi,
      ActualRecovery.referenceStep, cos_seven_vertex_shift, if_neg (not_le_of_gt hneg)]
    norm_num

/-- Exceptional switch directions form a null set; they are not removed
from the body or from the original definition of curvature. -/
theorem heptagon_reference_ae :
    centeredCurvature heptagonBody 1 =ᵐ[volume] ActualRecovery.referenceStep := by
  have h := WeightedRigidity.abs_cosine_pos_ae 7 0 (by norm_num)
  filter_upwards [h] with t ht
  apply heptagon_reference_away_from_switches
  simpa only [add_zero, abs_pos] using ht

theorem reference_ae_of_zero (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hzero : ActualRecovery.seventhDefect K = 0) :
    centeredCurvature K 1 =ᵐ[volume] ActualRecovery.referenceStep := by
  have hp : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hi := ActualRecovery.weighted_deviation_intervalIntegrable K hw
  have hi' : Integrable
      (fun t => |centeredCurvature K 1 t - ActualRecovery.referenceStep t| *
        |Real.cos (7 * t + 0)|) (volume.restrict (Ioc 0 (2 * Real.pi))) := by
    change IntegrableOn _ (Ioc 0 (2 * Real.pi)) volume
    simpa only [ActualRecovery.deviation, add_zero,
      intervalIntegrable_iff_integrableOn_Ioc_of_le hp] using hi
  have hz : (∫ t in (0 : ℝ)..2 * Real.pi,
      |ActualRecovery.deviation K t| * |Real.cos (7 * t)|) = 0 := by
    unfold ActualRecovery.seventhDefect at hzero
    exact (div_eq_zero_iff.mp hzero).resolve_right Real.pi_ne_zero
  have hz' : (∫ t in Ioc (0 : ℝ) (2 * Real.pi),
      |centeredCurvature K 1 t - ActualRecovery.referenceStep t| *
        |Real.cos (7 * t + 0)|) = 0 := by
    simpa only [intervalIntegral.integral_of_le hp, ActualRecovery.deviation, add_zero] using hz
  have he := WeightedRigidity.eq_ae_of_zero_cosine_weighted_distance
    (Ioc 0 (2 * Real.pi)) (centeredCurvature K 1) ActualRecovery.referenceStep
    7 0 (by norm_num) hi' hz'
  exact periodic_ae_eq_of_period (by positivity)
    (centeredCurvature_periodic K 1) ActualRecovery.referenceStep_full_periodic he

theorem curvature_eq_of_zero (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hzero : ActualRecovery.seventhDefect K = 0) :
    curvatureDensity K =ᵐ[volume] curvatureDensity heptagonBody := by
  have hK := reference_ae_of_zero K hw hzero
  filter_upwards [hK, heptagon_reference_ae] with t ht h7
  unfold centeredCurvature at ht h7
  linarith

/-- Rigidity for the actual carrier, with no symmetry assumption on K. -/
theorem similar_to_heptagon_of_zero (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hzero : ActualRecovery.seventhDefect K = 0) : SimilarToHeptagon K := by
  exact similar_of_curvature_eq_ae K heptagonBody hw reuleauxHeptagon_constantWidth
    (curvature_eq_of_zero K hw hzero)

end Linderholm.ZeroDefect
