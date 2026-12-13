module

public import Linderholm.ActualPrimitive
public import Linderholm.SwitchMassFourier

@[expose] public section

/-!
# The actual switch primitive has the required weak Fourier derivative

Integration by parts is performed on each absolutely continuous half-cell.
The jumps give precisely the actual cell masses.  The resulting identity
identifies the residual Fourier energy with the derivative energy of the
explicit primitive, including the first and seventh modes.

-/

noncomputable section

namespace Linderholm.PrimitiveRamp

open Set MeasureTheory
open scoped BigOperators

theorem ramp_integration_by_parts {v φ : ℝ → ℝ} (hv : IsDensity v)
    {l : ℝ} (hφ : AbsolutelyContinuousOnInterval φ 0 l) :
    (∫ x in (0 : ℝ)..l, v x * φ x) =
      ramp v l * φ l - ∫ x in (0 : ℝ)..l, ramp v x * deriv φ x := by
  have hp := (ramp_lipschitz hv).lipschitzOnWith.absolutelyContinuousOnInterval
    (a := (0 : ℝ)) (b := l)
  have hb := hφ.integral_mul_deriv_eq_deriv_mul hp
  have he : (∫ x in (0 : ℝ)..l, φ x * deriv (ramp v) x) =
      ∫ x in (0 : ℝ)..l, v x * φ x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(hv.intervalIntegrable 0 l).ae_hasDerivAt_integral] with x hx hxI
    rw [show deriv (ramp v) x = v x from
      (hx (uIoc_subset_uIcc hxI) 0 (by simp)).deriv]
    ring
  rw [he, ramp_zero, mul_zero, sub_zero] at hb
  simpa only [mul_comm] using hb

theorem intervalIntegral_re {f : ℝ → ℂ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    (∫ x in a..b, f x).re = ∫ x in a..b, (f x).re :=
  (Complex.reCLM.intervalIntegral_comp_comm hf).symm

theorem intervalIntegral_im {f : ℝ → ℂ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    (∫ x in a..b, f x).im = ∫ x in a..b, (f x).im :=
  (Complex.imCLM.intervalIntegral_comp_comm hf).symm

/-- Complex integration by parts is obtained by applying the real absolute
continuity theorem to both coordinates. -/
theorem ramp_complex_integration_by_parts {v : ℝ → ℝ} (hv : IsDensity v)
    {l : ℝ} {G G' : ℝ → ℂ} (hG : ContDiff ℝ 1 G) (hG' : Continuous G')
    (hd : ∀ x, HasDerivAt G (G' x) x) :
    (∫ x in (0 : ℝ)..l, (v x : ℂ) * G x) =
      (ramp v l : ℂ) * G l - ∫ x in (0 : ℝ)..l, (ramp v x : ℂ) * G' x := by
  have hvC : IntervalIntegrable (fun x => (v x : ℂ)) volume 0 l := by
    apply RealFourier.complexBounded_intervalIntegrable (C := 1)
      (Complex.continuous_ofReal.measurable.comp hv.1)
    intro x
    change ‖(v x : ℂ)‖ ≤ 1
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hv.2 x).1]
      using (hv.2 x).2
  have hi := hvC.mul_continuousOn hG.continuous.continuousOn
  have hp : Continuous (fun x => (ramp v x : ℂ) * G' x) := by
    have hc := (ramp_lipschitz hv).continuous
    fun_prop
  have hre : ContDiff ℝ 1 (fun x => (G x).re) := Complex.reCLM.contDiff.comp hG
  have him : ContDiff ℝ 1 (fun x => (G x).im) := Complex.imCLM.contDiff.comp hG
  have hrd (x : ℝ) : deriv (fun x => (G x).re) x = (G' x).re := by
    exact ((Complex.reCLM.hasFDerivAt).comp_hasDerivAt x (hd x)).deriv
  have hid (x : ℝ) : deriv (fun x => (G x).im) x = (G' x).im := by
    exact ((Complex.imCLM.hasFDerivAt).comp_hasDerivAt x (hd x)).deriv
  apply Complex.ext
  · rw [intervalIntegral_re hi, Complex.sub_re,
      intervalIntegral_re (hp.intervalIntegrable _ _)]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simpa only [hrd] using
      ramp_integration_by_parts hv hre.contDiffOn.absolutelyContinuousOnInterval
  · rw [intervalIntegral_im hi, Complex.sub_im,
      intervalIntegral_im (hp.intervalIntegrable _ _)]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    simpa only [hid] using
      ramp_integration_by_parts hv him.contDiffOn.absolutelyContinuousOnInterval

end Linderholm.PrimitiveRamp

namespace Linderholm.SwitchPrimitive

open Set MeasureTheory
open scoped BigOperators
open PrimitiveRamp
open ResidualTrig (phase)

theorem phase_contDiff : ContDiff ℝ 1 phase := by
  have he : phase = fun x : ℝ => (Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ) := by
    funext x
    apply Complex.ext <;> simp [phase, Complex.mul_re, Complex.mul_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  rw [he]
  have hc : ContDiff ℝ 1 (fun x : ℝ => (Real.cos x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Real.contDiff_cos
  have hs : ContDiff ℝ 1 (fun x : ℝ => (Real.sin x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Real.contDiff_sin
  exact hc.add (contDiff_const.mul hs)

theorem primitive_test_integral (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (G : ℝ → ℂ) (hG : Continuous G) :
    (∫ θ in (0 : ℝ)..2 * Real.pi, (primitive K θ : ℂ) * G θ) =
      ∑ i : Piece, ∫ θ in (pieceIndex i : ℝ) * heptagonL..
        ((pieceIndex i + 1 : ℕ) : ℝ) * heptagonL, (pieceValue K i θ : ℂ) * G θ := by
  have he (θ : ℝ) : (primitive K θ : ℂ) * G θ =
      ∑ i : Piece, (pieceInterval i).indicator
        (fun θ => (pieceValue K i θ : ℂ) * G θ) θ := by
    simp only [primitive, Complex.ofReal_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : θ ∈ pieceInterval i <;> simp [piece, hi]
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_of_le (by positivity),
      MeasureTheory.integral_indicator (show MeasurableSet (pieceInterval i) from measurableSet_Ioc),
      Measure.restrict_restrict_of_subset (pieceInterval_subset i),
      intervalIntegral.integral_of_le (by
        have h : (pieceIndex i : ℝ) ≤ ((pieceIndex i + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_succ _
        exact mul_le_mul_of_nonneg_right h heptagonL_pos.le)]
    rfl
  · intro i _
    have hc : Continuous (fun θ => (pieceValue K i θ : ℂ) * G θ) := by
      have hp := pieceValue_continuous K hw i
      fun_prop
    have hi : Integrable ((pieceInterval i).indicator
        (fun θ => (pieceValue K i θ : ℂ) * G θ)) volume := by
      apply (integrable_indicator_iff measurableSet_Ioc).mpr
      exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    exact hi.intervalIntegrable

def cellPrimitiveTest (K : ConvexBody) (j : ℕ) (G : ℝ → ℂ) : ℂ :=
  (cellSign j : ℂ) *
    ((∫ u in (0 : ℝ)..heptagonL, (ramp (leftDensity K j) u : ℂ) *
      G ((j : ℝ) * heptagonP + u)) +
     ∫ u in (0 : ℝ)..heptagonL, (ramp (rightDensity K j) u : ℂ) *
      G (((j + 1 : ℕ) : ℝ) * heptagonP - u))

theorem primitive_test_sum (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (G : ℝ → ℂ) (hG : Continuous G) :
    (∫ θ in (0 : ℝ)..2 * Real.pi, (primitive K θ : ℂ) * G θ) =
      ∑ j ∈ Finset.range 14, cellPrimitiveTest K j G := by
  rw [primitive_test_integral K hw G hG, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [(left_piece_interval j).1, (left_piece_interval j).2,
    (right_piece_interval j).1, (right_piece_interval j).2]
  have hleft : (∫ θ in (j.val : ℝ) * heptagonP..switch j.val,
      (pieceValue K (j, 0) θ : ℂ) * G θ) = (cellSign j.val : ℂ) *
        ∫ u in (0 : ℝ)..heptagonL, (ramp (leftDensity K j.val) u : ℂ) *
          G ((j.val : ℝ) * heptagonP + u) := by
    have hs := intervalIntegral.integral_comp_add_left
      (fun θ => (pieceValue K (j, 0) θ : ℂ) * G θ) ((j.val : ℝ) * heptagonP)
      (a := (0 : ℝ)) (b := heptagonL)
    rw [add_zero, show (j.val : ℝ) * heptagonP + heptagonL = switch j.val from rfl] at hs
    rw [← hs, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    simp only [pieceValue, ite_true, add_sub_cancel_left, Complex.ofReal_mul]
    ring
  have hright : (∫ θ in switch j.val..((j.val + 1 : ℕ) : ℝ) * heptagonP,
      (pieceValue K (j, 1) θ : ℂ) * G θ) = (cellSign j.val : ℂ) *
        ∫ u in (0 : ℝ)..heptagonL, (ramp (rightDensity K j.val) u : ℂ) *
          G (((j.val + 1 : ℕ) : ℝ) * heptagonP - u) := by
    have hs := intervalIntegral.integral_comp_sub_left
      (fun θ => (pieceValue K (j, 1) θ : ℂ) * G θ) (((j.val + 1 : ℕ) : ℝ) * heptagonP)
      (a := (0 : ℝ)) (b := heptagonL)
    have hend : ((j.val + 1 : ℕ) : ℝ) * heptagonP - heptagonL = switch j.val := by
      unfold switch heptagonP heptagonL
      push_cast
      ring
    rw [hend, sub_zero] at hs
    rw [← hs, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    simp only [pieceValue, show (1 : Fin 2) ≠ 0 by decide, if_false,
      sub_sub_cancel, Complex.ofReal_mul]
    ring
  rw [hleft, hright]
  unfold cellPrimitiveTest
  ring

theorem cell_phase_integral (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (j : ℕ) (n : ℤ) :
    (∫ θ in (j : ℝ) * heptagonP..((j + 1 : ℕ) : ℝ) * heptagonP,
      (ActualRecovery.deviation K θ : ℂ) * phase (-(n : ℝ) * θ)) =
      (mass K j : ℂ) * phase (-(n : ℝ) * switch j) + Complex.I * (n : ℂ) *
        cellPrimitiveTest K j (fun θ => phase (-(n : ℝ) * θ)) := by
  let G : ℝ → ℂ := fun θ => phase (-(n : ℝ) * θ)
  have hGc : ContDiff ℝ 1 G := phase_contDiff.comp (by fun_prop)
  have hi (a b : ℝ) : IntervalIntegrable
      (fun θ => (ActualRecovery.deviation K θ : ℂ) * G θ) volume a b := by
    apply (RealFourier.complexBounded_intervalIntegrable
      (by have hm := ActualRecovery.deviation_measurable K; fun_prop)
      (fun θ => by
        simpa only [Complex.norm_real, Real.norm_eq_abs] using
          ActualRecovery.deviation_abs_le K hw θ) a b).mul_continuousOn hGc.continuous.continuousOn
  have hL := ramp_complex_integration_by_parts (leftDensity_isDensity K hw j)
    (l := heptagonL)
    (G := fun u => G ((j : ℝ) * heptagonP + u))
    (G' := fun u => -Complex.I * (n : ℂ) * G ((j : ℝ) * heptagonP + u))
    (hGc.comp (by fun_prop)) (by fun_prop)
    (fun u => by
      have hu : HasDerivAt (fun y : ℝ => (j : ℝ) * heptagonP + y) 1 u :=
        (hasDerivAt_id u).const_add _
      convert (BlochGreen.phase_scaled_hasDerivAt (n : ℝ)
        ((j : ℝ) * heptagonP + u)).scomp u hu using 1 <;>
        first | rfl | simp [G, smul_eq_mul])
  have hR := ramp_complex_integration_by_parts (rightDensity_isDensity K hw j)
    (l := heptagonL)
    (G := fun u => G (((j + 1 : ℕ) : ℝ) * heptagonP - u))
    (G' := fun u => Complex.I * (n : ℂ) * G (((j + 1 : ℕ) : ℝ) * heptagonP - u))
    (hGc.comp (by fun_prop)) (by fun_prop)
    (fun u => by
      have hu : HasDerivAt (fun y : ℝ => ((j + 1 : ℕ) : ℝ) * heptagonP - y) (-1) u :=
        (hasDerivAt_id u).const_sub _
      convert (BlochGreen.phase_scaled_hasDerivAt (n : ℝ)
        (((j + 1 : ℕ) : ℝ) * heptagonP - u)).scomp u hu using 1
      <;> first | rfl | simp only [G, smul_eq_mul, Complex.real_smul, Complex.ofReal_neg,
        Complex.ofReal_one, Complex.ofReal_intCast, neg_mul, mul_neg, neg_neg, mul_one] <;> ring)
  have hend : ((j + 1 : ℕ) : ℝ) * heptagonP - heptagonL = switch j := by
    unfold switch heptagonP heptagonL
    push_cast
    ring
  have hsplit : (∫ θ in (j : ℝ) * heptagonP..((j + 1 : ℕ) : ℝ) * heptagonP,
      (ActualRecovery.deviation K θ : ℂ) * G θ) = (cellSign j : ℂ) *
      ((∫ u in (0 : ℝ)..heptagonL, (leftDensity K j u : ℂ) * G ((j : ℝ) * heptagonP + u)) -
       ∫ u in (0 : ℝ)..heptagonL, (rightDensity K j u : ℂ) *
        G (((j + 1 : ℕ) : ℝ) * heptagonP - u)) := by
    have hleft := intervalIntegral.integral_comp_add_left
      (fun θ => (ActualRecovery.deviation K θ : ℂ) * G θ) ((j : ℝ) * heptagonP)
      (a := (0 : ℝ)) (b := heptagonL)
    have hright := intervalIntegral.integral_comp_sub_left
      (fun θ => (ActualRecovery.deviation K θ : ℂ) * G θ) (((j + 1 : ℕ) : ℝ) * heptagonP)
      (a := (0 : ℝ)) (b := heptagonL)
    rw [add_zero, show (j : ℝ) * heptagonP + heptagonL = switch j from rfl] at hleft
    rw [hend, sub_zero] at hright
    have hleft' : (∫ θ in (j : ℝ) * heptagonP..switch j,
        (ActualRecovery.deviation K θ : ℂ) * G θ) =
        (cellSign j : ℂ) * ∫ u in (0 : ℝ)..heptagonL,
          (leftDensity K j u : ℂ) * G ((j : ℝ) * heptagonP + u) := by
      rw [← hleft, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr_Ioo_of_le heptagonL_pos.le
      intro u hu
      dsimp only
      rw [deviation_left K hw j hu]
      push_cast
      ring
    have hright' : (∫ θ in switch j..((j + 1 : ℕ) : ℝ) * heptagonP,
        (ActualRecovery.deviation K θ : ℂ) * G θ) =
        -(cellSign j : ℂ) * ∫ u in (0 : ℝ)..heptagonL,
          (rightDensity K j u : ℂ) * G (((j + 1 : ℕ) : ℝ) * heptagonP - u) := by
      rw [← hright, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr_Ioo_of_le heptagonL_pos.le
      intro u hu
      dsimp only
      rw [deviation_right K hw j hu]
      push_cast
      ring
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hi ((j : ℝ) * heptagonP) (switch j))
      (hi (switch j) (((j + 1 : ℕ) : ℝ) * heptagonP)), hleft', hright']
    ring
  rw [show (j : ℝ) * heptagonP + heptagonL = switch j from rfl] at hL
  rw [hend] at hR
  simp_rw [show ∀ u, (ramp (leftDensity K j) u : ℂ) *
      (-Complex.I * (n : ℂ) * G ((j : ℝ) * heptagonP + u)) =
      (-Complex.I * (n : ℂ)) * ((ramp (leftDensity K j) u : ℂ) *
        G ((j : ℝ) * heptagonP + u)) by intro u; ring] at hL
  simp_rw [show ∀ u, (ramp (rightDensity K j) u : ℂ) *
      (Complex.I * (n : ℂ) * G (((j + 1 : ℕ) : ℝ) * heptagonP - u)) =
      (Complex.I * (n : ℂ)) * ((ramp (rightDensity K j) u : ℂ) *
        G (((j + 1 : ℕ) : ℝ) * heptagonP - u)) by intro u; ring] at hR
  rw [intervalIntegral.integral_const_mul] at hL hR
  change (∫ θ in (j : ℝ) * heptagonP..((j + 1 : ℕ) : ℝ) * heptagonP,
      (ActualRecovery.deviation K θ : ℂ) * G θ) = _
  rw [hsplit, hL, hR, mass_eq_signed_tent K hw j]
  unfold cellPrimitiveTest tentMass
  push_cast
  ring

theorem weak_phase_integral (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (n : ℤ) :
    (∫ θ in (0 : ℝ)..2 * Real.pi,
      (ActualRecovery.deviation K θ : ℂ) * phase (-(n : ℝ) * θ)) =
      (∑ j ∈ Finset.range 14, (mass K j : ℂ) * phase (-(n : ℝ) * switch j)) +
      Complex.I * (n : ℂ) * ∫ θ in (0 : ℝ)..2 * Real.pi,
        (primitive K θ : ℂ) * phase (-(n : ℝ) * θ) := by
  have hi (a b : ℝ) : IntervalIntegrable
      (fun θ => (ActualRecovery.deviation K θ : ℂ) * phase (-(n : ℝ) * θ)) volume a b := by
    apply (RealFourier.complexBounded_intervalIntegrable
      (by have hm := ActualRecovery.deviation_measurable K; fun_prop)
      (fun θ => by
        simpa only [Complex.norm_real, Real.norm_eq_abs] using
          ActualRecovery.deviation_abs_le K hw θ) a b).mul_continuousOn
    exact (BlochGreen.phase_continuous.comp (by fun_prop)).continuousOn
  have hs := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun j : ℕ => (j : ℝ) * heptagonP) (n := 14) (fun j _ => hi _ _)
  have hp : (14 : ℝ) * heptagonP = 2 * Real.pi := by unfold heptagonP; ring
  rw [Nat.cast_zero, zero_mul, Nat.cast_ofNat, hp] at hs
  rw [← hs]
  simp_rw [cell_phase_integral K hw]
  have hphase : Continuous (fun θ : ℝ => phase (-(n : ℝ) * θ)) :=
    BlochGreen.phase_continuous.comp (by fun_prop)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    ← primitive_test_sum K hw _ hphase]

theorem phase_odd_pi (n : ℤ) (hn : Odd n) : phase (-(n : ℝ) * Real.pi) = -1 := by
  obtain ⟨k, hk⟩ := hn
  have hn' : n = 2 * k + 1 := by omega
  rw [hn']
  have he : -((2 * k + 1 : ℤ) : ℝ) * Real.pi =
      (-(k : ℝ)) * (2 * Real.pi) - Real.pi := by push_cast; ring
  rw [he, sub_eq_add_neg, ResidualTrig.phase_add]
  have hp := BlochGreen.phase_int_period (-k)
  simp only [Int.cast_neg] at hp
  rw [hp, one_mul]
  apply Complex.ext <;> simp [phase]

theorem switch_atoms_odd (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (n : ℤ) (hn : Odd n) :
    (∑ j ∈ Finset.range 14, (mass K j : ℂ) * phase (-(n : ℝ) * switch j)) =
      2 * ∑ j : Fin 7, (SwitchMass.bodyMasses K j : ℂ) *
        phase (-(n : ℝ) * switch j.val) := by
  have hpair (j : ℕ) : (mass K (j + 7) : ℂ) * phase (-(n : ℝ) * switch (j + 7)) =
      (mass K j : ℂ) * phase (-(n : ℝ) * switch j) := by
    have he : -(n : ℝ) * switch (j + 7) =
        -(n : ℝ) * switch j + -(n : ℝ) * Real.pi := by
      unfold switch heptagonP heptagonL
      push_cast
      ring
    rw [mass_antipodal K hw j, he, ResidualTrig.phase_add, phase_odd_pi n hn]
    push_cast
    ring
  rw [show (14 : ℕ) = 7 + 7 by decide, Finset.sum_range_add]
  have he : (∑ j ∈ Finset.range 7, (mass K (7 + j) : ℂ) *
      phase (-(n : ℝ) * switch (7 + j))) =
      ∑ j ∈ Finset.range 7, (mass K j : ℂ) * phase (-(n : ℝ) * switch j) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.add_comm 7 j, hpair]
  rw [he, ← Fin.sum_univ_eq_sum_range]
  unfold SwitchMass.bodyMasses
  ring

/-- The Fourier coefficients of the genuine curvature discrepancy split
into the atomic switch masses and the derivative of the genuine primitive. -/
theorem actual_harmonic_split (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (n : ℤ) (hn : Odd n) :
    FourierPrimitiveEnergy.harmonic (ActualRecovery.deviation K) n =
      SwitchMass.coefficient (SwitchMass.bodyMasses K) n + Complex.I * (n : ℂ) *
        FourierPrimitiveEnergy.harmonic (primitive K) n := by
  have h := weak_phase_integral K hw n
  rw [switch_atoms_odd K hw n hn] at h
  have he (f : ℝ → ℝ) : (∫ θ in (0 : ℝ)..2 * Real.pi,
      (f θ : ℂ) * phase (-(n : ℝ) * θ)) =
      (Real.pi : ℂ) * FourierPrimitiveEnergy.harmonic f n := by
    have hf : (fun θ => (f θ : ℂ) * phase (-(n : ℝ) * θ)) =
        fun θ => RealFourier.kernel n θ * (f θ : ℂ) := by
      funext θ
      rw [SupportFourier.kernel_eq_phase]
      ring
    rw [hf, SupportFourier.kernel_integral_eq]
    unfold FourierPrimitiveEnergy.harmonic
    ring
  rw [he, he] at h
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  apply mul_left_cancel₀ hπ
  rw [h]
  unfold SwitchMass.coefficient
  field_simp [hπ]
  <;> ring

end Linderholm.SwitchPrimitive
