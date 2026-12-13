module

public import Linderholm.VerticalArea
public import Linderholm.ActualRecovery

@[expose] public section

/-!
# Sharp energy inequalities for measurable curvature ramps

A bounded measurable density is integrated to an actual Lipschitz primitive.
The substitution formula for the primitive gives the two-ramp estimate.
Polynomial identities yield the sharp cubic and mass-linear bounds. The
bounds apply to the discrepancy of a width-one body from the seventh
reference step function.
-/

noncomputable section

namespace Linderholm.PrimitiveRamp

open Set MeasureTheory
open scoped BigOperators

/-- The only hypotheses on a ramp density. -/
def IsDensity (v : ℝ → ℝ) : Prop :=
  Measurable v ∧ ∀ x, 0 ≤ v x ∧ v x ≤ 1

theorem IsDensity.intervalIntegrable {v : ℝ → ℝ} (hv : IsDensity v) (a b : ℝ) :
    IntervalIntegrable v volume a b := by
  apply RealFourier.bounded_intervalIntegrable hv.1
  intro x
  simpa only [abs_of_nonneg (hv.2 x).1] using (hv.2 x).2

def ramp (v : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, v t

@[simp] theorem ramp_zero (v : ℝ → ℝ) : ramp v 0 = 0 := by simp [ramp]

theorem ramp_sub {v : ℝ → ℝ} (hv : IsDensity v) (x y : ℝ) :
    ramp v y - ramp v x = ∫ t in x..y, v t :=
  intervalIntegral.integral_interval_sub_left (hv.intervalIntegrable 0 y)
    (hv.intervalIntegrable 0 x)

theorem ramp_lipschitz {v : ℝ → ℝ} (hv : IsDensity v) :
    LipschitzWith 1 (ramp v) := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  rw [ramp_sub hv y x]
  simpa only [NNReal.coe_one, one_mul, Real.norm_eq_abs] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := y) (b := x) (C := (1 : ℝ)) (f := v) fun t _ => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (hv.2 t).1] using (hv.2 t).2)

theorem ramp_monotone {v : ℝ → ℝ} (hv : IsDensity v) : Monotone (ramp v) := by
  intro x y hxy
  apply sub_nonneg.mp
  rw [ramp_sub hv x y]
  exact intervalIntegral.integral_nonneg hxy (fun t _ => (hv.2 t).1)

theorem ramp_nonneg {v : ℝ → ℝ} (hv : IsDensity v) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ ramp v x := by
  simpa only [ramp_zero] using ramp_monotone hv hx

theorem ramp_range {v : ℝ → ℝ} (hv : IsDensity v) {l x : ℝ} (hl : 0 ≤ l)
    (hx : x ∈ uIcc 0 l) : ramp v x ∈ Icc 0 (ramp v l) := by
  rw [uIcc_of_le hl] at hx
  exact ⟨ramp_nonneg hv hx.1, ramp_monotone hv hx.2⟩

def firstMoment (v : ℝ → ℝ) (l : ℝ) : ℝ := ∫ x in (0 : ℝ)..l, ramp v x

def squareMoment (v : ℝ → ℝ) (l : ℝ) : ℝ := ∫ x in (0 : ℝ)..l, (ramp v x) ^ 2

theorem firstMoment_nonneg {v : ℝ → ℝ} (hv : IsDensity v) {l : ℝ} (hl : 0 ≤ l) :
    0 ≤ firstMoment v l :=
  intervalIntegral.integral_nonneg hl (fun x hx => ramp_nonneg hv hx.1)

theorem squareMoment_nonneg (v : ℝ → ℝ) {l : ℝ} (hl : 0 ≤ l) :
    0 ≤ squareMoment v l :=
  intervalIntegral.integral_nonneg hl (fun x _ => sq_nonneg _)

theorem integral_linear_quadratic (A a b : ℝ) :
    (∫ y in a..b, A * y - y ^ 2) =
      (A * b ^ 2 / 2 - b ^ 3 / 3) - (A * a ^ 2 / 2 - a ^ 3 / 3) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x _
    convert ((((hasDerivAt_id x).pow 2).const_mul A).div_const 2).sub
      (((hasDerivAt_id x).pow 3).div_const 3) using 1
    · funext y
      simp only [id, Pi.pow_apply, Pi.sub_apply] <;> ring
    · simp only [id] <;> ring
  · exact (by fun_prop : Continuous (fun y : ℝ => A * y - y ^ 2)).intervalIntegrable _ _

theorem integral_linear (a b : ℝ) :
    (∫ y in a..b, y) = b ^ 2 / 2 - a ^ 2 / 2 := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x _
    convert ((hasDerivAt_id x).pow 2).div_const 2 using 1
    · funext y
      simp only [id, Pi.pow_apply]
    · norm_num [id]
  · exact continuous_id.intervalIntegrable _ _

/-- A ramp may have flat intervals. Substitution and the a.e. slope bound
still give the sharp cubic correction. -/
theorem squareMoment_le {v : ℝ → ℝ} (hv : IsDensity v) {l A : ℝ}
    (hl : 0 ≤ l) (hA : ramp v l ≤ A) :
    squareMoment v l ≤ A * firstMoment v l - A * (ramp v l) ^ 2 / 2 +
      (ramp v l) ^ 3 / 3 := by
  have hp := ramp_lipschitz hv
  have hc := hp.continuous
  have ha : 0 ≤ A := (ramp_nonneg hv hl).trans hA
  have hmap (x : ℝ) (hx : x ∈ uIcc 0 l) : ramp v x ∈ Icc 0 A := by
    have hx' := ramp_range hv hl hx
    exact ⟨hx'.1, hx'.2.trans hA⟩
  have hder := hp.lipschitzOnWith.absolutelyContinuousOnInterval
    (a := (0 : ℝ)) (b := l) |>.intervalIntegrable_deriv
  have hphi : Continuous (fun x : ℝ => A * ramp v x - (ramp v x) ^ 2) := by fun_prop
  have hsub := VerticalArea.integral_comp_mul_deriv_on hp ha
    (g := fun y : ℝ => A * y - y ^ 2) (by fun_prop) hmap
  have hineq := intervalIntegral.integral_mono_on hl
    (hder.continuousOn_mul hphi.continuousOn) (hphi.intervalIntegrable 0 l)
    (fun x hx => by
      have hr := hmap x (by simpa only [uIcc_of_le hl] using hx)
      have hpos : 0 ≤ A * ramp v x - (ramp v x) ^ 2 := by
        nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr hr.2)]
      have hd : deriv (ramp v) x ≤ 1 :=
        (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, NNReal.coe_one] using
          (norm_deriv_le_of_lipschitz hp (x₀ := x)))
      nlinarith [mul_nonneg hpos (sub_nonneg.mpr hd)])
  rw [hsub, ramp_zero, integral_linear_quadratic] at hineq
  have hsq : IntervalIntegrable (fun x => ramp v x ^ 2) volume 0 l :=
    (hc.pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub ((hc.const_mul A).intervalIntegrable _ _)
    hsq, intervalIntegral.integral_const_mul] at hineq
  change A * (ramp v l) ^ 2 / 2 - (ramp v l) ^ 3 / 3 -
      (A * 0 ^ 2 / 2 - 0 ^ 3 / 3) ≤ A * firstMoment v l - squareMoment v l at hineq
  nlinarith

/-- The density bound controls the mass by its distance moment. -/
theorem endpoint_sq_le_twice_firstMoment {v : ℝ → ℝ} (hv : IsDensity v)
    {l : ℝ} (hl : 0 ≤ l) : (ramp v l) ^ 2 ≤ 2 * firstMoment v l := by
  have hp := ramp_lipschitz hv
  have hc := hp.continuous
  have hder := hp.lipschitzOnWith.absolutelyContinuousOnInterval
    (a := (0 : ℝ)) (b := l) |>.intervalIntegrable_deriv
  have hsub := VerticalArea.integral_comp_mul_deriv_on (a := 0) (b := l) hp (ramp_nonneg hv hl)
    (g := fun y : ℝ => y) continuous_id.continuousOn (fun _ hx => ramp_range hv hl hx)
  have hineq := intervalIntegral.integral_mono_on hl
    (hder.continuousOn_mul hc.continuousOn) (hc.intervalIntegrable 0 l)
    (fun x hx => by
      have hx₀ := ramp_nonneg hv hx.1
      have hd : deriv (ramp v) x ≤ 1 :=
        (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, NNReal.coe_one] using
          (norm_deriv_le_of_lipschitz hp (x₀ := x)))
      nlinarith [mul_nonneg hx₀ (sub_nonneg.mpr hd)])
  rw [hsub, ramp_zero, integral_linear] at hineq
  change (ramp v l) ^ 2 / 2 - 0 ^ 2 / 2 ≤ firstMoment v l at hineq
  nlinarith

/-- Fubini's first-distance-moment identity, proved here by the absolutely
continuous integration-by-parts theorem. -/
theorem firstMoment_eq_distanceMoment {v : ℝ → ℝ} (hv : IsDensity v) (l : ℝ) :
    firstMoment v l = ∫ x in (0 : ℝ)..l, (l - x) * v x := by
  have hp := ramp_lipschitz hv
  have hlin : LipschitzWith 1 (fun x : ℝ => l - x) := by
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro x y
    rw [show l - x - (l - y) = -(x - y) by ring, norm_neg]
    simp
  have habs := hlin.lipschitzOnWith.absolutelyContinuousOnInterval (a := (0 : ℝ)) (b := l)
  have hparts := habs.integral_mul_deriv_eq_deriv_mul
      (hp.lipschitzOnWith.absolutelyContinuousOnInterval (a := (0 : ℝ)) (b := l))
  have hder (x : ℝ) : deriv (fun x : ℝ => l - x) x = -1 :=
    ((hasDerivAt_id x).const_sub l).deriv
  have hprim : (∫ x in (0 : ℝ)..l, (l - x) * deriv (ramp v) x) =
      ∫ x in (0 : ℝ)..l, (l - x) * v x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(hv.intervalIntegrable 0 l).ae_hasDerivAt_integral] with x hx hxI
    rw [show deriv (ramp v) x = v x from
      (hx (uIoc_subset_uIcc hxI) 0 (by simp)).deriv]
  rw [hprim] at hparts
  simp only [sub_self, zero_mul, ramp_zero, mul_zero, sub_zero, hder,
    neg_one_mul, intervalIntegral.integral_neg, zero_sub, neg_neg] at hparts
  exact hparts.symm

def tentMass (v w : ℝ → ℝ) (l : ℝ) : ℝ := ramp v l - ramp w l

def tentMoment (v w : ℝ → ℝ) (l : ℝ) : ℝ := firstMoment v l + firstMoment w l

def tentSquare (v w : ℝ → ℝ) (l : ℝ) : ℝ := squareMoment v l + squareMoment w l

theorem tentMoment_nonneg {v w : ℝ → ℝ} (hv : IsDensity v) (hw : IsDensity w)
    {l : ℝ} (hl : 0 ≤ l) : 0 ≤ tentMoment v w l :=
  add_nonneg (firstMoment_nonneg hv hl) (firstMoment_nonneg hw hl)

theorem tentMass_sq_le {v w : ℝ → ℝ} (hv : IsDensity v) (hw : IsDensity w)
    {l : ℝ} (hl : 0 ≤ l) : (tentMass v w l) ^ 2 ≤ 2 * tentMoment v w l := by
  have hv₀ := ramp_nonneg hv hl
  have hw₀ := ramp_nonneg hw hl
  have hv₂ := endpoint_sq_le_twice_firstMoment hv hl
  have hw₂ := endpoint_sq_le_twice_firstMoment hw hl
  unfold tentMass tentMoment
  nlinarith [mul_nonneg hv₀ hw₀]

/-- Exact one-variable cubic optimization. -/
theorem cubic_max {a X : ℝ} (ha : 0 ≤ a) (hX : 0 ≤ X) :
    a * X - a ^ 3 / 3 ≤ (2 / 3 : ℝ) * X * Real.sqrt X := by
  have hs := Real.sqrt_nonneg X
  have hsq := Real.sq_sqrt hX
  have hsqA := congrArg (fun y : ℝ => a * y) hsq
  have hsqS := congrArg (fun y : ℝ => Real.sqrt X * y) hsq
  have hfac := mul_nonneg (sq_nonneg (a - Real.sqrt X))
    (show 0 ≤ a + 2 * Real.sqrt X by positivity)
  nlinarith

theorem tent_ordered_bound {v w : ℝ → ℝ} (hv : IsDensity v) (hw : IsDensity w)
    {l : ℝ} (hl : 0 ≤ l) (horder : ramp w l ≤ ramp v l) :
    tentSquare v w l ≤ ramp v l * tentMoment v w l - (ramp v l) ^ 3 / 6 -
      ramp v l * (ramp w l) ^ 2 / 2 + (ramp w l) ^ 3 / 3 := by
  have hvU := squareMoment_le hv hl (le_refl (ramp v l))
  have hwU := squareMoment_le hw hl horder
  unfold tentSquare tentMoment
  nlinarith

theorem tent_sharp_ordered {v w : ℝ → ℝ} (hv : IsDensity v) (hw : IsDensity w)
    {l : ℝ} (hl : 0 ≤ l) (horder : ramp w l ≤ ramp v l) :
    tentSquare v w l ≤
      (2 / 3 : ℝ) * (tentMoment v w l + (tentMass v w l) ^ 2 / 2) *
        Real.sqrt (tentMoment v w l + (tentMass v w l) ^ 2 / 2) -
          |tentMass v w l| ^ 3 / 3 := by
  have hbase := tent_ordered_bound hv hw hl horder
  have hX : 0 ≤ tentMoment v w l + (tentMass v w l) ^ 2 / 2 :=
    add_nonneg (tentMoment_nonneg hv hw hl) (by positivity)
  have hc := cubic_max (ramp_nonneg hv hl) hX
  have hm : 0 ≤ tentMass v w l := sub_nonneg.mpr horder
  rw [abs_of_nonneg hm]
  unfold tentMass at hc ⊢
  nlinarith

/-- The sharp mass-sensitive two-ramp inequality (RP3). -/
theorem tent_sharp {v w : ℝ → ℝ} (hv : IsDensity v) (hw : IsDensity w)
    {l : ℝ} (hl : 0 ≤ l) :
    tentSquare v w l ≤
      (2 / 3 : ℝ) * (tentMoment v w l + (tentMass v w l) ^ 2 / 2) *
        Real.sqrt (tentMoment v w l + (tentMass v w l) ^ 2 / 2) -
          |tentMass v w l| ^ 3 / 3 := by
  rcases le_total (ramp w l) (ramp v l) with h | h
  · exact tent_sharp_ordered hv hw hl h
  · have ht := tent_sharp_ordered hw hv hl h
    have hm : tentMass w v l = -tentMass v w l := by unfold tentMass; ring
    simpa only [tentMoment, tentSquare, add_comm, hm, neg_sq, abs_neg] using ht

theorem tent_mass_free_ordered {v w : ℝ → ℝ} (hv : IsDensity v) (hw : IsDensity w)
    {l : ℝ} (hl : 0 ≤ l) (horder : ramp w l ≤ ramp v l) :
    tentSquare v w l ≤ (2 * Real.sqrt 2 / 3) * tentMoment v w l *
      Real.sqrt (tentMoment v w l) := by
  have hbase := tent_ordered_bound hv hw hl horder
  have hT := tentMoment_nonneg hv hw hl
  have hv₀ := ramp_nonneg hv hl
  have hw₀ := ramp_nonneg hw hl
  have hcube : (ramp w l) ^ 3 ≤ ramp v l * (ramp w l) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr horder) (sq_nonneg (ramp w l))]
  have hc := cubic_max hv₀ (show 0 ≤ 2 * tentMoment v w l by positivity)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at hc
  nlinarith [mul_nonneg hv₀ (sq_nonneg (ramp w l))]

/-- The sharp mass-free bound (RP4), with no assumption about a balanced
jump or a strictly increasing ramp. -/
theorem tent_mass_free {v w : ℝ → ℝ} (hv : IsDensity v) (hw : IsDensity w)
    {l : ℝ} (hl : 0 ≤ l) :
    tentSquare v w l ≤ (2 * Real.sqrt 2 / 3) * tentMoment v w l *
      Real.sqrt (tentMoment v w l) := by
  rcases le_total (ramp w l) (ramp v l) with h | h
  · exact tent_mass_free_ordered hv hw hl h
  · simpa only [tentMoment, tentSquare, add_comm] using tent_mass_free_ordered hw hv hl h

theorem tent_mass_linear_ordered {v w : ℝ → ℝ} (hv : IsDensity v) (hw : IsDensity w)
    {l : ℝ} (hl : 0 ≤ l) (horder : ramp w l ≤ ramp v l) :
    tentSquare v w l ≤ (2 / 3 : ℝ) * tentMoment v w l *
      Real.sqrt (tentMoment v w l) + |tentMass v w l| * tentMoment v w l / 2 := by
  let a := ramp v l
  let b := ramp w l
  let m := a - b
  let c := (a + b) / 2
  have ha : 0 ≤ a := ramp_nonneg hv hl
  have hb : 0 ≤ b := ramp_nonneg hw hl
  have hm : 0 ≤ m := sub_nonneg.mpr horder
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hquad : 0 ≤ 4 * c ^ 2 - 2 * c * m + m ^ 2 := by
    nlinarith [sq_nonneg (2 * c - m / 2), sq_nonneg m]
  have hcor := mul_nonneg hm hquad
  have hbase := tent_ordered_bound hv hw hl horder
  have hopt := cubic_max hc (tentMoment_nonneg hv hw hl)
  have hmass : |tentMass v w l| = m := by
    change |a - b| = m
    exact abs_of_nonneg hm
  rw [hmass]
  change tentSquare v w l ≤ a * tentMoment v w l - a ^ 3 / 6 -
    a * b ^ 2 / 2 + b ^ 3 / 3 at hbase
  dsimp [c, m] at hcor hopt ⊢
  nlinarith

/-- The mass-linear estimate (RP5). -/
theorem tent_mass_linear {v w : ℝ → ℝ} (hv : IsDensity v) (hw : IsDensity w)
    {l : ℝ} (hl : 0 ≤ l) :
    tentSquare v w l ≤ (2 / 3 : ℝ) * tentMoment v w l *
      Real.sqrt (tentMoment v w l) + |tentMass v w l| * tentMoment v w l / 2 := by
  rcases le_total (ramp w l) (ramp v l) with h | h
  · exact tent_mass_linear_ordered hv hw hl h
  · have ht := tent_mass_linear_ordered hw hv hl h
    have hm : tentMass w v l = -tentMass v w l := by unfold tentMass; ring
    simpa only [tentMoment, tentSquare, add_comm, hm, abs_neg] using ht

theorem sum_mul_sqrt_le {ι : Type*} (s : Finset ι) (t : ι → ℝ)
    (ht : ∀ i ∈ s, 0 ≤ t i) :
    ∑ i ∈ s, t i * Real.sqrt (t i) ≤
      (∑ i ∈ s, t i) * Real.sqrt (∑ i ∈ s, t i) := by
  calc
    _ ≤ ∑ i ∈ s, t i * Real.sqrt (∑ i ∈ s, t i) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (Finset.single_le_sum ht hi)) (ht i hi)
    _ = _ := by rw [Finset.sum_mul]

/-- Exact antipodal factor for the full-circle convention `T = 2 * Σ t`. -/
theorem paired_sum_mul_sqrt_le {ι : Type*} (s : Finset ι) (t : ι → ℝ)
    (ht : ∀ i ∈ s, 0 ≤ t i) :
    2 * ∑ i ∈ s, t i * Real.sqrt (t i) ≤
      (2 * ∑ i ∈ s, t i) * Real.sqrt (2 * ∑ i ∈ s, t i) / Real.sqrt 2 := by
  have hs := sum_mul_sqrt_le s t ht
  have hsum : 0 ≤ ∑ i ∈ s, t i := Finset.sum_nonneg ht
  have hsq : 0 < Real.sqrt 2 := by positivity
  have he : (2 * ∑ i ∈ s, t i) * Real.sqrt (2 * ∑ i ∈ s, t i) / Real.sqrt 2 =
      2 * ((∑ i ∈ s, t i) * Real.sqrt (∑ i ∈ s, t i)) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [hsq.ne']
    <;> ring
  rw [he]
  linarith

/-- A half-cell density of an actual arbitrary-body discrepancy. -/
def actualLeftDensity (K : ConvexBody) (τ l x : ℝ) : ℝ :=
  |ActualRecovery.deviation K (τ - l + x)|

def actualRightDensity (K : ConvexBody) (τ l x : ℝ) : ℝ :=
  |ActualRecovery.deviation K (τ + l - x)|

theorem actualLeftDensity_isDensity (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) (τ l : ℝ) :
    IsDensity (actualLeftDensity K τ l) := by
  refine ⟨(ActualRecovery.deviation_measurable K).abs.comp (by fun_prop), ?_⟩
  intro x
  exact ⟨abs_nonneg _, ActualRecovery.deviation_abs_le K hw _⟩

theorem actualRightDensity_isDensity (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) (τ l : ℝ) :
    IsDensity (actualRightDensity K τ l) := by
  refine ⟨(ActualRecovery.deviation_measurable K).abs.comp (by fun_prop), ?_⟩
  intro x
  exact ⟨abs_nonneg _, ActualRecovery.deviation_abs_le K hw _⟩

/-- All three sharp estimates apply to the actual cell densities. The only
geometric hypothesis is constant width one. -/
theorem actual_cell_bounds (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (τ : ℝ) {l : ℝ} (hl : 0 ≤ l) :
    let v := actualLeftDensity K τ l
    let w := actualRightDensity K τ l
    (tentMass v w l) ^ 2 ≤ 2 * tentMoment v w l ∧
    tentSquare v w l ≤ (2 * Real.sqrt 2 / 3) * tentMoment v w l *
      Real.sqrt (tentMoment v w l) ∧
    tentSquare v w l ≤ (2 / 3 : ℝ) * tentMoment v w l *
      Real.sqrt (tentMoment v w l) + |tentMass v w l| * tentMoment v w l / 2 := by
  dsimp only
  have hv := actualLeftDensity_isDensity K hw τ l
  have hv' := actualRightDensity_isDensity K hw τ l
  exact ⟨tentMass_sq_le hv hv' hl, tent_mass_free hv hv' hl,
    tent_mass_linear hv hv' hl⟩

end Linderholm.PrimitiveRamp
