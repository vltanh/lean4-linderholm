/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.DihedralSupportAverage

/-!
# The seventh defect is the weighted mass of the actual sector density

Finite averaging preserves the full-period integral. Almost-everywhere
antipodality and reflection reduce the integral to a single sector.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped BigOperators

namespace Linderholm.DihedralAverage

open SevenPointConvolution (sampleShift)

theorem orbit_mul_const (f : ℝ → ℝ) (c t : ℝ) :
    orbit (fun u => f u * c) t = orbit f t * c := by
  simp only [orbit, ← Finset.sum_mul]
  ring

theorem orbit_intervalIntegrable {f : ℝ → ℝ}
    (hf : ∀ a b, IntervalIntegrable f volume a b) (a b : ℝ) :
    IntervalIntegrable (orbit f) volume a b := by
  have hj (j : Fin 7) : IntervalIntegrable (fun t => f (t + sampleShift j)) volume a b :=
    (IntervalIntegrable.comp_add_right_iff (c := sampleShift j) (by finiteness)).mpr (hf _ _)
  have hs : IntervalIntegrable (fun t => ∑ j : Fin 7, f (t + sampleShift j)) volume a b := by
    convert IntervalIntegrable.sum Finset.univ (fun j _ => hj j) using 1
    funext t
    rw [Finset.sum_apply]
  convert hs.const_mul (1 / 7 : ℝ) using 1
  funext t
  unfold orbit
  ring

theorem even_intervalIntegrable {f : ℝ → ℝ}
    (hf : ∀ a b, IntervalIntegrable f volume a b) (a b : ℝ) :
    IntervalIntegrable (even f) volume a b := by
  have hm : IntervalIntegrable (fun t => orbit f (-t)) volume a b := by
    simpa only [neg_neg] using
      ((IntervalIntegrable.iff_comp_neg (by finiteness)).mp (orbit_intervalIntegrable hf (-a) (-b)))
  convert ((orbit_intervalIntegrable hf a b).add hm).const_mul (1 / 2 : ℝ) using 1
  funext t
  unfold even
  ring

theorem orbit_full_periodic {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi)) :
    Function.Periodic (orbit f) (2 * Real.pi) := by
  have hp := (orbit_periodic hf).nat_mul 7
  have he : (7 : ℝ) * (2 * heptagonP) = 2 * Real.pi := by unfold heptagonP; ring
  simpa only [Nat.cast_ofNat, he] using hp

theorem orbit_integral {f : ℝ → ℝ} (hp : Function.Periodic f (2 * Real.pi))
    (hi : ∀ a b, IntervalIntegrable f volume a b) :
    (∫ t in (0 : ℝ)..2 * Real.pi, orbit f t) = ∫ t in (0 : ℝ)..2 * Real.pi, f t := by
  unfold orbit
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum]
  · simp_rw [RealFourier.periodic_integral_shift hp]
    simp
  · intro j _
    exact (IntervalIntegrable.comp_add_right_iff (c := sampleShift j) (by finiteness)).mpr (hi _ _)

theorem even_integral {f : ℝ → ℝ} (hp : Function.Periodic f (2 * Real.pi))
    (hi : ∀ a b, IntervalIntegrable f volume a b) :
    (∫ t in (0 : ℝ)..2 * Real.pi, even f t) = ∫ t in (0 : ℝ)..2 * Real.pi, f t := by
  have hneg : (∫ t in (0 : ℝ)..2 * Real.pi, orbit f (-t)) =
      ∫ t in (0 : ℝ)..2 * Real.pi, orbit f t := by
    rw [intervalIntegral.integral_comp_neg, neg_zero]
    have h := (orbit_full_periodic hp).intervalIntegral_add_eq (-(2 * Real.pi)) 0
    simpa only [neg_add_cancel, zero_add] using h
  have hm : IntervalIntegrable (fun t => orbit f (-t)) volume 0 (2 * Real.pi) := by
    simpa using ((IntervalIntegrable.iff_comp_neg (by finiteness)).mp
      (orbit_intervalIntegrable hi 0 (-(2 * Real.pi))))
  unfold even
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add (orbit_intervalIntegrable hi _ _) hm, hneg, orbit_integral hp hi]
  ring

theorem orbit_ae_periodic {f : ℝ → ℝ} {P : ℝ} (hp : ∀ᵐ t : ℝ, f (t + P) = f t) :
    ∀ᵐ t : ℝ, orbit f (t + P) = orbit f t := by
  have hall : ∀ᵐ t : ℝ, ∀ j : Fin 7, f ((t + sampleShift j) + P) = f (t + sampleShift j) :=
    ae_all_iff.mpr fun j => ae_shift hp (sampleShift j)
  filter_upwards [hall] with t ht
  unfold orbit
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [show t + P + sampleShift j = (t + sampleShift j) + P by ring, ht j]

theorem even_ae_periodic {f : ℝ → ℝ} {P : ℝ} (hp : ∀ᵐ t : ℝ, f (t + P) = f t) :
    ∀ᵐ t : ℝ, even f (t + P) = even f t := by
  have h := orbit_ae_periodic hp
  filter_upwards [h, ae_reflected_shift h (-P)] with t ht hm
  have he : -t + -P + P = -t := by ring
  rw [he] at hm
  unfold even
  rw [ht, show -(t + P) = -t + -P by ring, ← hm]

theorem even_ae_half_period {f : ℝ → ℝ}
    (hp : Function.Periodic f (2 * Real.pi))
    (ha : ∀ᵐ t : ℝ, f (t + Real.pi) = f t) :
    ∀ᵐ t : ℝ, even f (t + heptagonP) = even f t := by
  filter_upwards [even_ae_periodic ha] with t ht
  have h := (even_periodic hp).nat_mul 3 (t + heptagonP)
  have he : t + heptagonP + (3 : ℝ) * (2 * heptagonP) = t + Real.pi := by
    unfold heptagonP
    ring
  rw [Nat.cast_ofNat, he, ht] at h
  exact h.symm

theorem ae_periodic_nat_mul {f : ℝ → ℝ} {P : ℝ}
    (hp : ∀ᵐ t : ℝ, f (t + P) = f t) (n : ℕ) :
    ∀ᵐ t : ℝ, f (t + (n : ℝ) * P) = f t := by
  induction n with
  | zero => simp
  | succ n ih =>
    filter_upwards [ih, ae_shift hp ((n : ℝ) * P)] with t ht hs
    have he : t + ((n + 1 : ℕ) : ℝ) * P = (t + (n : ℝ) * P) + P := by push_cast; ring
    rw [he, hs, ht]

theorem ae_periodic_integral_nat_mul {f : ℝ → ℝ} {P : ℝ}
    (hp : ∀ᵐ t : ℝ, f (t + P) = f t)
    (hi : ∀ a b, IntervalIntegrable f volume a b) (n : ℕ) :
    (∫ t in (0 : ℝ)..(n : ℝ) * P, f t) = (n : ℝ) * ∫ t in (0 : ℝ)..P, f t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcell : (∫ t in (n : ℝ) * P..((n + 1 : ℕ) : ℝ) * P, f t) =
        ∫ t in (0 : ℝ)..P, f t := by
      have hc : (∫ t in (0 : ℝ)..P, f (t + (n : ℝ) * P)) =
          ∫ t in (0 : ℝ)..P, f t := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [ae_periodic_nat_mul hp n] with t ht _
        exact ht
      rw [intervalIntegral.integral_comp_add_right, zero_add] at hc
      convert hc using 1 <;> congr 1 <;> push_cast <;> ring
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((n : ℝ) * P))
      (hi ((n : ℝ) * P) (((n + 1 : ℕ) : ℝ) * P)), ih, hcell]
    push_cast
    ring

theorem even_half_integral {f : ℝ → ℝ} {L : ℝ}
    (he : ∀ t, f (-t) = f t)
    (hp : ∀ᵐ t : ℝ, f (t + 2 * L) = f t)
    (hi : ∀ a b, IntervalIntegrable f volume a b) :
    (∫ t in (0 : ℝ)..2 * L, f t) = 2 * ∫ t in (0 : ℝ)..L, f t := by
  have href : ∀ᵐ t : ℝ, f (2 * L - t) = f t := by
    filter_upwards [ae_reflected_shift hp 0] with t ht
    simp only [add_zero, he] at ht
    convert ht using 1 <;> congr 1 <;> ring
  have hcell : (∫ t in L..2 * L, f t) = ∫ t in (0 : ℝ)..L, f t := by
    have h : (∫ t in (0 : ℝ)..L, f (2 * L - t)) = ∫ t in (0 : ℝ)..L, f t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [href] with t ht _
      exact ht
    rw [intervalIntegral.integral_comp_sub_left, sub_zero] at h
    simpa only [show 2 * L - L = L by ring] using h
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 L) (hi L (2 * L)), hcell]
  ring

theorem folded_even_integral {f : ℝ → ℝ}
    (hp : Function.Periodic f (2 * Real.pi))
    (ha : ∀ᵐ t : ℝ, f (t + Real.pi) = f t)
    (hi : ∀ a b, IntervalIntegrable f volume a b) :
    (∫ t in (0 : ℝ)..2 * Real.pi, f t) =
      28 * ∫ t in (0 : ℝ)..heptagonL, even f t := by
  have hper := even_ae_half_period hp ha
  have hfull := ae_periodic_integral_nat_mul hper (even_intervalIntegrable hi) 14
  have hL : 2 * heptagonL = heptagonP := by unfold heptagonL heptagonP; ring
  have hper' : ∀ᵐ t : ℝ, even f (t + 2 * heptagonL) = even f t := hL ▸ hper
  have hhalf := even_half_integral (even_neg f)
    hper'
    (even_intervalIntegrable hi)
  have hP : (14 : ℝ) * heptagonP = 2 * Real.pi := by unfold heptagonP; ring
  rw [Nat.cast_ofNat, hP, even_integral hp hi] at hfull
  rw [hL] at hhalf
  linarith

def defectWeight (K : ConvexBody) (t : ℝ) : ℝ :=
  |ActualRecovery.deviation K t| * |Real.cos (7 * t)|

theorem cosine_seven_shift (t : ℝ) (j : Fin 7) :
    Real.cos (7 * (t + sampleShift j)) = Real.cos (7 * t) := by
  have he : 7 * (t + sampleShift j) = 7 * t + (j.val : ℝ) * (2 * Real.pi) := by
    unfold sampleShift
    ring
  rw [he, Real.cos_add_nat_mul_two_pi]

theorem cosine_seven_reflected_shift (t : ℝ) (j : Fin 7) :
    Real.cos (7 * (-t + sampleShift j)) = Real.cos (7 * t) := by
  rw [cosine_seven_shift, mul_neg, Real.cos_neg]

theorem cosine_seven_antipodal (t : ℝ) :
    Real.cos (7 * (t + Real.pi)) = -Real.cos (7 * t) := by
  rw [show 7 * (t + Real.pi) = (7 * t + Real.pi) + (3 : ℕ) * (2 * Real.pi) by
    push_cast; ring, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi]

theorem cosine_seven_nonneg {u : ℝ} (hu : u ∈ Icc 0 heptagonL) :
    0 ≤ Real.cos (7 * u) := by
  apply Real.cos_nonneg_of_mem_Icc
  constructor <;> unfold heptagonL at hu <;> linarith [hu.1, hu.2, Real.pi_pos]

theorem defectWeight_identity (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (t : ℝ) :
    defectWeight K t = (curvatureDensity K t - 1 / 2) * Real.cos (7 * t) +
      |Real.cos (7 * t)| / 2 := by
  simpa only [defectWeight, centeredCurvature] using ActualRecovery.weighted_deviation_identity K hw t

theorem defectWeight_periodic (K : ConvexBody) :
    Function.Periodic (defectWeight K) (2 * Real.pi) := by
  intro t
  have he : 7 * (t + 2 * Real.pi) = 7 * t + (7 : ℕ) * (2 * Real.pi) := by norm_num; ring
  simp only [defectWeight, ActualRecovery.deviation, centeredCurvature_periodic K 1 t,
    ActualRecovery.referenceStep_full_periodic t, he, Real.cos_add_nat_mul_two_pi]

theorem defectWeight_antipodal_ae (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    ∀ᵐ t : ℝ, defectWeight K (t + Real.pi) = defectWeight K t := by
  filter_upwards [curvatureDensity_antipodal_ae K hw] with t ht
  rw [defectWeight_identity K hw, defectWeight_identity K hw, cosine_seven_antipodal, abs_neg]
  rw [show curvatureDensity K (t + Real.pi) = 1 - curvatureDensity K t by linarith]
  ring

theorem defectWeight_intervalIntegrable (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (a b : ℝ) : IntervalIntegrable (defectWeight K) volume a b := by
  apply RealFourier.bounded_intervalIntegrable (C := 1)
    ((ActualRecovery.deviation_measurable K).abs.mul (by fun_prop))
  intro t
  change |(|ActualRecovery.deviation K t| * |Real.cos (7 * t)|)| ≤ _
  rw [abs_mul, abs_abs, abs_abs]
  exact (mul_le_mul (ActualRecovery.deviation_abs_le K hw t) (Real.abs_cos_le_one _)
    (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

theorem averaged_defectWeight (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {u : ℝ} (hu : u ∈ Icc 0 heptagonL) :
    even (defectWeight K) u = density K u * Real.cos (7 * u) := by
  have hc := cosine_seven_nonneg hu
  have hplus (j : Fin 7) : defectWeight K (u + sampleShift j) =
      curvatureDensity K (u + sampleShift j) * Real.cos (7 * u) := by
    rw [defectWeight_identity K hw, cosine_seven_shift, abs_of_nonneg hc]
    ring
  have hminus (j : Fin 7) : defectWeight K (-u + sampleShift j) =
      curvatureDensity K (-u + sampleShift j) * Real.cos (7 * u) := by
    rw [defectWeight_identity K hw, cosine_seven_reflected_shift, abs_of_nonneg hc]
    ring
  simp only [even, orbit, density, hplus, hminus, ← Finset.sum_mul]
  ring

/-- The exact normalization needed by both active-average slope bounds. -/
theorem seventhDefect_eq_density (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    ActualRecovery.seventhDefect K = (28 / Real.pi) *
      ∫ u in (0 : ℝ)..heptagonL, Real.cos (7 * u) * density K u := by
  have h := folded_even_integral (defectWeight_periodic K)
    (defectWeight_antipodal_ae K hw) (defectWeight_intervalIntegrable K hw)
  have hs : (∫ u in (0 : ℝ)..heptagonL, even (defectWeight K) u) =
      ∫ u in (0 : ℝ)..heptagonL, Real.cos (7 * u) * density K u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le heptagonL_pos.le] at hu
    rw [averaged_defectWeight K hw hu]
    ring
  rw [hs] at h
  unfold ActualRecovery.seventhDefect
  change (∫ u in (0 : ℝ)..2 * Real.pi, defectWeight K u) / Real.pi = _
  rw [h]
  ring

end Linderholm.DihedralAverage
