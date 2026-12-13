/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.MixedGreenRepresentation
public import Linderholm.ActualRecovery
public import Linderholm.HeptagonIsoscelesCalibration

/-!
# The actual dihedral average and its mixed Green representation

The rotational and reflected averages of the support and curvature
satisfy the differential equation and mixed boundary conditions of the
Green representation. The sector density is nonnegative.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped BigOperators

namespace Linderholm.DihedralAverage

open SevenPointConvolution (sampleShift)

def orbit (f : ℝ → ℝ) (t : ℝ) : ℝ := (∑ j : Fin 7, f (t + sampleShift j)) / 7
def even (f : ℝ → ℝ) (t : ℝ) : ℝ := (orbit f t + orbit f (-t)) / 2
def odd (f : ℝ → ℝ) (t : ℝ) : ℝ := (orbit f t - orbit f (-t)) / 2

theorem orbit_add (f g : ℝ → ℝ) (t : ℝ) :
    orbit (fun u => f u + g u) t = orbit f t + orbit g t := by
  simp only [orbit, Finset.sum_add_distrib]
  ring

theorem orbit_sub (f g : ℝ → ℝ) (t : ℝ) :
    orbit (fun u => f u - g u) t = orbit f t - orbit g t := by
  simp only [orbit, Finset.sum_sub_distrib]
  ring

theorem orbit_const (c t : ℝ) : orbit (fun _ => c) t = c := by simp [orbit]

theorem even_sub (f g : ℝ → ℝ) (t : ℝ) :
    even (fun u => f u - g u) t = even f t - even g t := by
  simp only [even, orbit_sub]
  ring

theorem even_const (c t : ℝ) : even (fun _ => c) t = c := by simp [even, orbit_const]

theorem even_neg (f : ℝ → ℝ) (t : ℝ) : even f (-t) = even f t := by
  simp only [even, neg_neg]
  ring

theorem odd_zero (f : ℝ → ℝ) : odd f 0 = 0 := by simp [odd]

theorem orbit_periodic {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi)) :
    Function.Periodic (orbit f) (2 * heptagonP) := by
  intro t
  let F : ℕ → ℝ := fun j => f (t + (j : ℝ) * (2 * heptagonP))
  have hF : F 7 = F 0 := by
    simp only [F, Nat.cast_zero, zero_mul, add_zero]
    have he : (7 : ℝ) * (2 * heptagonP) = 2 * Real.pi := by unfold heptagonP; ring
    simpa only [Nat.cast_ofNat, he] using hf t
  have hshift (j : Fin 7) :
      f (t + 2 * heptagonP + sampleShift j) = F (j.val + 1) := by
    congr 1
    simp only [F, sampleShift, heptagonP]
    push_cast
    ring
  have hbase (j : Fin 7) : f (t + sampleShift j) = F j.val := by
    congr 1
    simp only [F, sampleShift, heptagonP]
    ring
  simp only [orbit, hshift, hbase]
  congr 1
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Nat.zero_add,
    Nat.reduceAdd, Finset.sum_empty, add_zero]
  rw [hF]
  ring

theorem even_periodic {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi)) :
    Function.Periodic (even f) (2 * heptagonP) := by
  intro t
  have hp := orbit_periodic hf
  have hm := hp (-t - 2 * heptagonP)
  rw [sub_add_cancel] at hm
  simp only [even, hp t]
  rw [show -(t + 2 * heptagonP) = -t - 2 * heptagonP by ring, ← hm]

theorem orbit_shift (f : ℝ → ℝ) (t a : ℝ) :
    orbit (fun u => f (u + a)) t = orbit f (t + a) := by
  unfold orbit
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  ring

theorem orbit_antipodal {f : ℝ → ℝ} (hf : ∀ t, f (t + Real.pi) = 1 - f t)
    (t : ℝ) : orbit f (t + Real.pi) = 1 - orbit f t := by
  rw [← orbit_shift]
  simp_rw [hf]
  rw [orbit_sub, orbit_const]

theorem even_antipodal {f : ℝ → ℝ} (hf : ∀ t, f (t + Real.pi) = 1 - f t)
    (t : ℝ) : even f (t + Real.pi) = 1 - even f t := by
  have hp := orbit_antipodal hf t
  have hm := orbit_antipodal hf (-t - Real.pi)
  rw [sub_add_cancel] at hm
  rw [even, hp, show -(t + Real.pi) = -t - Real.pi by ring]
  unfold even
  linarith

theorem even_half_period {f : ℝ → ℝ}
    (hp : Function.Periodic f (2 * Real.pi))
    (ha : ∀ t, f (t + Real.pi) = 1 - f t) (t : ℝ) :
    even f (t + heptagonP) = 1 - even f t := by
  have h := (even_periodic hp).nat_mul 3 (t + heptagonP)
  have he : t + heptagonP + (3 : ℝ) * (2 * heptagonP) = t + Real.pi := by
    unfold heptagonP
    ring
  rw [Nat.cast_ofNat, he, even_antipodal ha] at h
  exact h.symm

theorem even_at_L {f : ℝ → ℝ}
    (hp : Function.Periodic f (2 * Real.pi))
    (ha : ∀ t, f (t + Real.pi) = 1 - f t) : even f heptagonL = 1 / 2 := by
  have h := even_half_period hp ha (-heptagonL)
  rw [show -heptagonL + heptagonP = heptagonL by unfold heptagonP heptagonL; ring,
    even_neg] at h
  linarith

theorem orbit_hasDerivAt {f f' : ℝ → ℝ} {t : ℝ}
    (hf : ∀ j : Fin 7, HasDerivAt f (f' (t + sampleShift j)) (t + sampleShift j)) :
    HasDerivAt (orbit f) (orbit f' t) t := by
  have hs : HasDerivAt (fun u => ∑ j : Fin 7, f (u + sampleShift j))
      (∑ j : Fin 7, f' (t + sampleShift j)) t := by
    apply HasDerivAt.fun_sum
    intro j _
    convert (hf j).comp t ((hasDerivAt_id t).add_const (sampleShift j)) using 1
    · rfl
    · rw [mul_one]
  exact hs.div_const 7

theorem even_hasDerivAt {f f' : ℝ → ℝ} {t : ℝ}
    (hp : ∀ j : Fin 7, HasDerivAt f (f' (t + sampleShift j)) (t + sampleShift j))
    (hm : ∀ j : Fin 7, HasDerivAt f (f' (-t + sampleShift j)) (-t + sampleShift j)) :
    HasDerivAt (even f) (odd f' t) t := by
  have hn := (orbit_hasDerivAt hm).comp t (hasDerivAt_id t).neg
  convert ((orbit_hasDerivAt hp).add hn).div_const 2 using 1 <;>
    first | rfl | simp only [even, odd, mul_neg_one, sub_eq_add_neg]

theorem odd_hasDerivAt {f f' : ℝ → ℝ} {t : ℝ}
    (hp : ∀ j : Fin 7, HasDerivAt f (f' (t + sampleShift j)) (t + sampleShift j))
    (hm : ∀ j : Fin 7, HasDerivAt f (f' (-t + sampleShift j)) (-t + sampleShift j)) :
    HasDerivAt (odd f) (even f' t) t := by
  have hn := (orbit_hasDerivAt hm).comp t (hasDerivAt_id t).neg
  convert ((orbit_hasDerivAt hp).sub hn).div_const 2 using 1 <;>
    first | rfl | simp only [even, odd, mul_neg_one, sub_neg_eq_add]

theorem shifted_lipschitz {f : ℝ → ℝ} {C : NNReal} (hf : LipschitzWith C f) (a : ℝ) :
    LipschitzWith C (fun t => f (t + a)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [Real.dist_eq, add_sub_add_right_eq_sub] using hf.dist_le_mul (x + a) (y + a)

theorem reflected_shift_lipschitz {f : ℝ → ℝ} {C : NNReal} (hf : LipschitzWith C f) (a : ℝ) :
    LipschitzWith C (fun t => f (-t + a)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := hf.dist_le_mul (-x + a) (-y + a)
  simpa only [Real.dist_eq, add_sub_add_right_eq_sub, neg_sub_neg, abs_sub_comm y x] using h

theorem finite_sum_ac {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun t => ∑ i ∈ s, f i t) a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem orbit_ac {f : ℝ → ℝ} {C : NNReal} (hf : LipschitzWith C f) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (orbit f) a b := by
  have hs := finite_sum_ac Finset.univ (fun j _ =>
    (shifted_lipschitz hf (sampleShift j)).lipschitzOnWith.absolutelyContinuousOnInterval
      (a := a) (b := b))
  convert hs.const_mul (1 / 7 : ℝ) using 1
  funext t
  unfold orbit
  ring

theorem orbit_reflected_ac {f : ℝ → ℝ} {C : NNReal} (hf : LipschitzWith C f) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun t => orbit f (-t)) a b := by
  have hs := finite_sum_ac Finset.univ (fun j _ =>
    (reflected_shift_lipschitz hf (sampleShift j)).lipschitzOnWith.absolutelyContinuousOnInterval
      (a := a) (b := b))
  simpa only [orbit, div_eq_mul_inv, one_mul, mul_comm] using hs.const_mul (1 / 7 : ℝ)

theorem even_ac {f : ℝ → ℝ} {C : NNReal} (hf : LipschitzWith C f) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (even f) a b := by
  convert ((orbit_ac hf a b).add (orbit_reflected_ac hf a b)).const_mul (1 / 2 : ℝ) using 1
  funext t
  simp only [even, Pi.add_apply]
  ring

theorem odd_ac {f : ℝ → ℝ} {C : NNReal} (hf : LipschitzWith C f) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (odd f) a b := by
  convert ((orbit_ac hf a b).sub (orbit_reflected_ac hf a b)).const_mul (1 / 2 : ℝ) using 1
  funext t
  simp only [odd, Pi.sub_apply]
  ring

theorem ae_shift {P : ℝ → Prop} (h : ∀ᵐ t : ℝ, P t) (a : ℝ) :
    ∀ᵐ t : ℝ, P (t + a) := (eventually_add_right_iff volume a).2 h

theorem ae_reflected_shift {P : ℝ → Prop} (h : ∀ᵐ t : ℝ, P t) (a : ℝ) :
    ∀ᵐ t : ℝ, P (-t + a) :=
  (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae (ae_shift h a)

def support (K : ConvexBody) : ℝ → ℝ := even (angularSupport K)
def density (K : ConvexBody) : ℝ → ℝ := even (curvatureDensity K)

/-- On the basic sector this is precisely the averaged support minus the
reference heptagon support. The harmonic reference is extended globally so
that its curvature source vanishes everywhere. -/
def perturbation (K : ConvexBody) (t : ℝ) : ℝ :=
  support K t - heptagonCircumradius * Real.cos t

theorem support_hasDerivAt (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (t : ℝ) :
    HasDerivAt (support K) (odd (deriv (angularSupport K)) t) t := by
  apply even_hasDerivAt
  all_goals intro j; exact (angularSupport_hasDerivAt K hw _).differentiableAt.hasDerivAt

theorem support_deriv (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    deriv (support K) = odd (deriv (angularSupport K)) :=
  funext fun t => (support_hasDerivAt K hw t).deriv

theorem support_even (K : ConvexBody) (t : ℝ) : support K (-t) = support K t := even_neg _ _

theorem support_periodic (K : ConvexBody) : Function.Periodic (support K) (2 * heptagonP) :=
  even_periodic (angularSupport_periodic K)

theorem support_half_period (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (t : ℝ) :
    support K (t + heptagonP) = 1 - support K t := by
  apply even_half_period (angularSupport_periodic K)
  intro u
  linarith [angularSupport_antipodal K hw u]

theorem support_at_L (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    support K heptagonL = 1 / 2 := by
  apply even_at_L (angularSupport_periodic K)
  intro u
  linarith [angularSupport_antipodal K hw u]

theorem density_measurable (K : ConvexBody) : Measurable (density K) := by
  have hr := curvatureDensity_measurable K
  unfold density even orbit
  fun_prop

theorem density_bounds (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (t : ℝ) :
    0 ≤ density K t ∧ density K t ≤ 1 := by
  have hsum (u : ℝ) : 0 ≤ ∑ j : Fin 7, curvatureDensity K (u + sampleShift j) ∧
      (∑ j : Fin 7, curvatureDensity K (u + sampleShift j)) ≤ 7 := by
    constructor
    · exact Finset.sum_nonneg fun j _ => (curvatureDensity_bounds K hw _).1
    · calc
        (∑ j : Fin 7, curvatureDensity K (u + sampleShift j)) ≤ ∑ j : Fin 7, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => (curvatureDensity_bounds K hw _).2
        _ = 7 := by norm_num
  unfold density even orbit
  constructor <;> linarith [(hsum t).1, (hsum t).2, (hsum (-t)).1, (hsum (-t)).2]

theorem density_intervalIntegrable (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (a b : ℝ) :
    IntervalIntegrable (density K) volume a b := by
  apply RealFourier.bounded_intervalIntegrable (density_measurable K)
  intro t
  rw [abs_of_nonneg (density_bounds K hw t).1]
  exact (density_bounds K hw t).2

theorem perturbation_hasDerivAt (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (t : ℝ) :
    HasDerivAt (perturbation K)
      (odd (deriv (angularSupport K)) t + heptagonCircumradius * Real.sin t) t := by
  convert (support_hasDerivAt K hw t).sub ((Real.hasDerivAt_cos t).const_mul heptagonCircumradius)
    using 1 <;> first | rfl | ring

theorem perturbation_deriv (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    deriv (perturbation K) = fun t =>
      odd (deriv (angularSupport K)) t + heptagonCircumradius * Real.sin t :=
  funext fun t => (perturbation_hasDerivAt K hw t).deriv

theorem perturbation_ac (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (perturbation K) a b := by
  have hcos : ContDiff ℝ 1 (fun t => heptagonCircumradius * Real.cos t) := by fun_prop
  exact (even_ac (angularSupport_lipschitz K hw) a b).sub
    hcos.contDiffOn.absolutelyContinuousOnInterval

theorem perturbation_deriv_ac (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (deriv (perturbation K)) a b := by
  rw [perturbation_deriv K hw]
  have hsin : ContDiff ℝ 1 (fun t => heptagonCircumradius * Real.sin t) := by fun_prop
  exact (odd_ac (angularSupport_deriv_lipschitz K hw) a b).add
    hsin.contDiffOn.absolutelyContinuousOnInterval

theorem perturbation_ode (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    ∀ᵐ t : ℝ, density K t = perturbation K t + deriv (deriv (perturbation K)) t := by
  have hp : ∀ᵐ t : ℝ, ∀ j : Fin 7,
      DifferentiableAt ℝ (angularSupportPoint K) (t + sampleShift j) :=
    ae_all_iff.mpr fun j => ae_shift (angularSupportPoint_ae_differentiable K hw) (sampleShift j)
  have hm : ∀ᵐ t : ℝ, ∀ j : Fin 7,
      DifferentiableAt ℝ (angularSupportPoint K) (-t + sampleShift j) :=
    ae_all_iff.mpr fun j => ae_reflected_shift (angularSupportPoint_ae_differentiable K hw) (sampleShift j)
  filter_upwards [hp, hm] with t htPlus htMinus
  have hd := odd_hasDerivAt (t := t)
    (f' := fun u => curvatureDensity K u - angularSupport K u)
    (fun j => angularSupport_second_derivative K hw (htPlus j))
    (fun j => angularSupport_second_derivative K hw (htMinus j))
  have hd' := hd.add ((Real.hasDerivAt_sin t).const_mul heptagonCircumradius)
  change HasDerivAt
    (fun u => odd (deriv (angularSupport K)) u + heptagonCircumradius * Real.sin u) _ t at hd'
  rw [← perturbation_deriv K hw] at hd'
  rw [hd'.deriv, even_sub]
  unfold perturbation density support
  ring

theorem perturbation_deriv_zero (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    deriv (perturbation K) 0 = 0 := by
  rw [perturbation_deriv K hw]
  change odd (deriv (angularSupport K)) 0 + heptagonCircumradius * Real.sin 0 = 0
  rw [odd_zero, Real.sin_zero]
  ring

theorem perturbation_at_L (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    perturbation K heptagonL = 0 := by
  rw [perturbation, support_at_L K hw]
  unfold heptagonCircumradius
  field_simp [ne_of_gt heptagon_cos_pos]
  <;> ring

/-- The actual averaged support perturbation is represented by exactly the
kernel used in both proved active calibrations. -/
theorem green_representation (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {x : ℝ} (hx : x ∈ Icc 0 heptagonL) :
    perturbation K x = -(∫ u in (0 : ℝ)..heptagonL,
      HeptagonCalibration.green x u * density K u) :=
  MixedGreen.heptagon_representation hx (perturbation_ac K hw)
    (perturbation_deriv_ac K hw) (perturbation_ode K hw)
    (perturbation_deriv_zero K hw) (perturbation_at_L K hw)

end Linderholm.DihedralAverage
