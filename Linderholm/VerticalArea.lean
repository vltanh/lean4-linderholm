/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.TriangleArea

/-!
# Cavalieri area and substitution along Lipschitz boundary coordinates

The area of the closed region between two continuous graphs is derived from
Tonelli and actual Euclidean Lebesgue measure. Substitution along a Lipschitz
real parametrization is proved by a primitive and the absolutely continuous
fundamental theorem of calculus; constant portions of a boundary curve are
allowed.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace Linderholm

def verticalRegion (l r : ℝ) (lower upper : ℝ → ℝ) : Set Plane :=
  {p | p 0 ∈ Icc l r ∧ p 1 ∈ Icc (lower (p 0)) (upper (p 0))}

namespace VerticalArea

def productRegion (l r : ℝ) (lower upper : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc l r ∧ p.2 ∈ Icc (lower p.1) (upper p.1)}

theorem volume_eq_product (l r : ℝ) (lower upper : ℝ → ℝ) :
    volume (verticalRegion l r lower upper) = volume (productRegion l r lower upper) := by
  let e : Plane ≃ᵐ (ℝ × ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans
      (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ))
  have hp : MeasurePreserving e (volume : Measure Plane) volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ))
  have he : verticalRegion l r lower upper = e ⁻¹' productRegion l r lower upper := by
    ext x
    simp [verticalRegion, productRegion, e, MeasurableEquiv.piFinTwo_apply]
  rw [he]
  exact hp.measure_preimage_equiv _

theorem product_volume_eq_open (l r : ℝ) (lower upper : ℝ → ℝ)
    (hl : Measurable lower) (hu : Measurable upper) :
    volume (productRegion l r lower upper) =
      volume (regionBetween lower upper (Icc l r)) := by
  change (volume : Measure ℝ).prod volume (productRegion l r lower upper) =
    (volume : Measure ℝ).prod volume (regionBetween lower upper (Icc l r))
  unfold productRegion
  rw [Measure.prod_apply (measurableSet_region_between_cc hl hu measurableSet_Icc),
    Measure.prod_apply (measurableSet_regionBetween hl hu measurableSet_Icc)]
  apply lintegral_congr
  intro x
  change volume {y : ℝ | x ∈ Icc l r ∧ y ∈ Icc (lower x) (upper x)} =
    volume {y : ℝ | x ∈ Icc l r ∧ y ∈ Ioo (lower x) (upper x)}
  by_cases hx : x ∈ Icc l r
  · simp only [hx, true_and, setOf_mem_eq, Real.volume_Icc, Real.volume_Ioo]
  · simp only [hx, false_and, setOf_false, measure_empty]

theorem area_continuous (l r : ℝ) (lower upper : ℝ → ℝ)
    (hl : Continuous lower) (hu : Continuous upper)
    (horder : ∀ x ∈ Icc l r, lower x ≤ upper x) :
    planarArea (verticalRegion l r lower upper) =
      ∫ x in Icc l r, (upper x - lower x) := by
  have hnonneg : 0 ≤ ∫ x in Icc l r, (upper x - lower x) := by
    apply integral_nonneg_of_ae
    exact (ae_restrict_iff' measurableSet_Icc).2
      (Filter.Eventually.of_forall fun x hx => sub_nonneg.mpr (horder x hx))
  unfold planarArea
  rw [volume_eq_product, product_volume_eq_open l r lower upper hl.measurable hu.measurable]
  change ((volume : Measure ℝ).prod volume
    (regionBetween lower upper (Icc l r))).toReal = _
  rw [volume_regionBetween_eq_integral hl.integrableOn_Icc hu.integrableOn_Icc
    measurableSet_Icc horder]
  simpa only [Pi.sub_apply] using ENNReal.toReal_ofReal hnonneg

def clamp (l r x : ℝ) : ℝ := max l (min x r)

theorem clamp_mem {l r : ℝ} (hlr : l ≤ r) (x : ℝ) : clamp l r x ∈ Icc l r :=
  ⟨le_max_left _ _, max_le hlr (min_le_right _ _)⟩

theorem clamp_eq {l r x : ℝ} (hx : x ∈ Icc l r) : clamp l r x = x := by
  rw [clamp, min_eq_left hx.2, max_eq_right hx.1]

theorem clamp_continuous (l r : ℝ) : Continuous (clamp l r) :=
  continuous_const.max (continuous_id.min continuous_const)

def extension (l r : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ := g (clamp l r x)

theorem extension_eq {l r : ℝ} (g : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc l r) :
    extension l r g x = g x := by rw [extension, clamp_eq hx]

theorem extension_continuous {l r : ℝ} (hlr : l ≤ r) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc l r)) : Continuous (extension l r g) :=
  hg.comp_continuous (clamp_continuous l r) (clamp_mem hlr)

theorem extension_bounded {l r : ℝ} (hlr : l ≤ r) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc l r)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |extension l r g x| ≤ C := by
  obtain ⟨x, hx, hmax⟩ := (isCompact_Icc : IsCompact (Icc l r)).exists_isMaxOn
    (nonempty_Icc.mpr hlr) hg.abs
  exact ⟨|g x|, abs_nonneg _, fun y => hmax (clamp_mem hlr y)⟩

end VerticalArea

theorem planarArea_verticalRegion {l r : ℝ} (hlr : l ≤ r) (lower upper : ℝ → ℝ)
    (hl : ContinuousOn lower (Icc l r)) (hu : ContinuousOn upper (Icc l r))
    (horder : ∀ x ∈ Icc l r, lower x ≤ upper x) :
    planarArea (verticalRegion l r lower upper) =
      ∫ x in l..r, (upper x - lower x) := by
  let L := VerticalArea.extension l r lower
  let U := VerticalArea.extension l r upper
  have he : verticalRegion l r lower upper = verticalRegion l r L U := by
    ext p
    constructor
    · rintro ⟨hx, hy⟩
      exact ⟨hx, by simpa only [L, U, VerticalArea.extension_eq lower hx,
        VerticalArea.extension_eq upper hx] using hy⟩
    · rintro ⟨hx, hy⟩
      exact ⟨hx, by simpa only [L, U, VerticalArea.extension_eq lower hx,
        VerticalArea.extension_eq upper hx] using hy⟩
  rw [he, VerticalArea.area_continuous l r L U
    (VerticalArea.extension_continuous hlr hl) (VerticalArea.extension_continuous hlr hu)
    (fun x hx => by simpa only [L, U, VerticalArea.extension_eq lower hx,
      VerticalArea.extension_eq upper hx] using horder x hx)]
  rw [intervalIntegral.integral_of_le hlr, ← integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  simp only [L, U, VerticalArea.extension_eq lower hx, VerticalArea.extension_eq upper hx]

namespace VerticalArea

/-- Substitution for a Lipschitz coordinate and a globally bounded continuous
integrand. It does not require an everywhere derivative or strict monotonicity. -/
theorem integral_comp_mul_deriv_lipschitz {f g : ℝ → ℝ} {k : NNReal}
    (hf : LipschitzWith k f) (hg : Continuous g) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, |g x| ≤ C) (a b : ℝ) :
    (∫ t in a..b, g (f t) * deriv f t) = ∫ x in f a..f b, g x := by
  let F : ℝ → ℝ := fun x => ∫ u in f a..x, g u
  have hdF (x : ℝ) : HasDerivAt F (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hFLip : LipschitzWith (Real.toNNReal C) F := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hdF x).differentiableAt)
    intro x
    apply NNReal.coe_le_coe.mp
    simpa only [coe_nnnorm, (hdF x).deriv, Real.norm_eq_abs,
      Real.coe_toNNReal _ hC] using hbound x
  have hAC : AbsolutelyContinuousOnInterval (F ∘ f) a b :=
    (hFLip.comp hf).lipschitzOnWith.absolutelyContinuousOnInterval
  calc
    (∫ t in a..b, g (f t) * deriv f t) = ∫ t in a..b, deriv (F ∘ f) t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hf.ae_differentiableAt_real] with t ht _
      exact ((hdF (f t)).comp t ht.hasDerivAt).deriv.symm
    _ = F (f b) - F (f a) := hAC.integral_deriv_eq_sub
    _ = ∫ x in f a..f b, g x := by simp [F]

/-- The version needed for boundary graphs: the graph is only continuous on
its compact horizontal range, and the parameter may have constant pieces. -/
theorem integral_comp_mul_deriv_on {f g : ℝ → ℝ} {k : NNReal} {l r a b : ℝ}
    (hf : LipschitzWith k f) (hlr : l ≤ r) (hg : ContinuousOn g (Icc l r))
    (hmap : ∀ t ∈ uIcc a b, f t ∈ Icc l r) :
    (∫ t in a..b, g (f t) * deriv f t) = ∫ x in f a..f b, g x := by
  let G := extension l r g
  have hGc : Continuous G := extension_continuous hlr hg
  obtain ⟨C, hC, hbound⟩ := extension_bounded hlr hg
  have h := integral_comp_mul_deriv_lipschitz hf hGc hC hbound a b
  have hleft : (∫ t in a..b, G (f t) * deriv f t) =
      ∫ t in a..b, g (f t) * deriv f t := by
    apply intervalIntegral.integral_congr
    intro t ht
    change G (f t) * deriv f t = g (f t) * deriv f t
    rw [show G (f t) = g (f t) from extension_eq g (hmap t ht)]
  have hfa := hmap a (by simp)
  have hfb := hmap b (by simp)
  have hright : (∫ x in f a..f b, G x) = ∫ x in f a..f b, g x := by
    apply intervalIntegral.integral_congr
    intro x hx
    apply extension_eq
    exact ⟨(le_min hfa.1 hfb.1).trans hx.1,
      hx.2.trans (max_le hfa.2 hfb.2)⟩
  rwa [hleft, hright] at h

end VerticalArea
end Linderholm
