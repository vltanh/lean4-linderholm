/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.OddGreen
public import Linderholm.SwitchPotentialBounds

/-!
# A global bound for the odd Green potential

The cell derivative is bounded directly, then extended across every seam by
right derivatives and the mean value theorem. In the normalization used for
point masses the exact bound is `Lip(J / π) ≤ 1/4`.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

namespace Linderholm.OddGreen

open ResidualTrig (phase)
open BlochGreen (phase_zero phase_continuous)

theorem cellD_abs_le {x : ℝ} (hx : x ∈ Icc 0 Real.pi) : |cellD x| ≤ Real.pi / 4 := by
  have hsin := Real.sin_nonneg_of_mem_Icc hx
  have hsin' := Real.sin_le_one x
  have habs : |2 * x - Real.pi| ≤ Real.pi := by
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have hpabs : |(2 * x - Real.pi) * Real.cos x| ≤ Real.pi := by
    rw [abs_mul]
    exact (mul_le_mul habs (Real.abs_cos_le_one x) (abs_nonneg _)
      Real.pi_pos.le).trans_eq (mul_one _)
  have hprod : (2 * x - Real.pi) * Real.cos x ≤ 0 := by
    by_cases hxhalf : x ≤ Real.pi / 2
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], hxhalf⟩)
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
        (Real.cos_nonpos_of_pi_div_two_le_of_le (le_of_not_ge hxhalf)
          (by linarith [hx.2, Real.pi_pos]))
  rw [cellD, abs_le]
  constructor <;> nlinarith [(abs_le.mp hpabs).1, Real.pi_gt_three]

theorem complexValue_add_int_pi (x : ℝ) (j : ℤ) :
    complexValue (x + (j : ℝ) * Real.pi) =
      phase ((j : ℝ) * Real.pi) * complexValue x := by
  have hp : Function.Periodic
      (fun y : ℝ => twistedKernel (y : AddCircle Real.pi)) Real.pi := by
    intro y
    change twistedKernel ((y + Real.pi : ℝ) : AddCircle Real.pi) =
      twistedKernel (y : AddCircle Real.pi)
    rw [AddCircle.coe_add_period]
  have hx := hp.int_mul j x
  change twistedKernel ((x + (j : ℝ) * Real.pi : ℝ) : AddCircle Real.pi) =
    twistedKernel (x : AddCircle Real.pi) at hx
  unfold complexValue
  rw [hx, ResidualTrig.phase_add]
  ring

def cellIndex (x : ℝ) : ℤ := ⌊x / Real.pi⌋
def cellCoordinate (x : ℝ) : ℝ := x - (cellIndex x : ℝ) * Real.pi

theorem cellCoordinate_mem (x : ℝ) : cellCoordinate x ∈ Ico 0 Real.pi := by
  have hlo := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le (x / Real.pi))
  have hhi := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one (x / Real.pi))
  unfold cellCoordinate cellIndex
  constructor <;> nlinarith

def rightDerivative (x : ℝ) : ℂ :=
  phase ((cellIndex x : ℝ) * Real.pi) * (cellD (cellCoordinate x) : ℂ)

theorem complexValue_right_derivative (x : ℝ) :
    HasDerivWithinAt complexValue (rightDerivative x) (Ici x) x := by
  let j := cellIndex x
  let r := (j : ℝ) * Real.pi
  have hx := cellCoordinate_mem x
  have hxr : x < r + Real.pi := by dsimp [r, j, cellCoordinate] at *; linarith [hx.2]
  have heq (y : ℝ) (hy : y ∈ Icc x (r + Real.pi)) :
      complexValue y = phase ((j : ℝ) * Real.pi) * (cell (y - r) : ℂ) := by
    have hc : y - r ∈ Icc 0 Real.pi := by
      have hlow : r ≤ x := by
        have hc := hx.1
        change 0 ≤ x - r at hc
        linarith
      constructor <;> linarith [hy.1, hy.2]
    have hs := complexValue_add_int_pi (y - r) j
    have hy' : y - r + (j : ℝ) * Real.pi = y := by dsimp [r]; ring
    rw [hy', complexValue_eq_cell hc] at hs
    exact hs
  have hd := (((cell_hasDerivAt (x - r)).comp x
    ((hasDerivAt_id x).sub_const r)).ofReal_comp).const_mul
      (phase ((j : ℝ) * Real.pi))
  have hh : complexValue =ᶠ[𝓝[Ici x] x]
      (fun y => phase ((j : ℝ) * Real.pi) * (cell (y - r) : ℂ)) := by
    filter_upwards [Icc_mem_nhdsGE hxr] with y hy
    exact heq y hy
  have h := hd.hasDerivWithinAt.congr_of_eventuallyEq hh (heq x ⟨le_rfl, hxr.le⟩)
  simpa only [rightDerivative, cellCoordinate, j, r, mul_one] using h

theorem rightDerivative_bound (x : ℝ) : ‖rightDerivative x‖ ≤ Real.pi / 4 := by
  rw [rightDerivative, norm_mul, SwitchPotential.norm_phase, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  exact cellD_abs_le ⟨(cellCoordinate_mem x).1, (cellCoordinate_mem x).2.le⟩

theorem complexValue_lipschitz :
    LipschitzWith (Real.toNNReal (Real.pi / 4)) complexValue := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  wlog hxy : x ≤ y generalizing x y
  · simpa only [dist_comm] using this y x (le_of_not_ge hxy)
  have h := norm_image_sub_le_of_norm_deriv_right_le_segment
    complexValue_continuous.continuousOn
    (fun t _ => complexValue_right_derivative t) (fun t _ => rightDerivative_bound t)
      y ⟨hxy, le_rfl⟩
  rw [dist_eq_norm, norm_sub_rev (complexValue x) (complexValue y), Real.dist_eq,
    abs_of_nonpos (sub_nonpos.mpr hxy), Real.toNNReal_of_nonneg (by positivity)]
  simpa only [NNReal.coe_mk, neg_sub] using h

/-- The derivative estimate for the genuine full odd Green kernel. -/
theorem kernel_lipschitz : LipschitzWith (1 / 4 : NNReal) kernel := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := complexValue_lipschitz.dist_le_mul x y
  rw [Real.toNNReal_of_nonneg (by positivity), dist_eq_norm] at h
  simp only [NNReal.coe_mk] at h
  have hr := Complex.abs_re_le_norm (complexValue x - complexValue y)
  rw [Complex.sub_re] at hr
  rw [Real.dist_eq, kernel, kernel, ← sub_div, abs_div,
    abs_of_pos Real.pi_pos]
  apply (div_le_iff₀ Real.pi_pos).mpr
  norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  unfold value
  nlinarith only [hr, h]

theorem kernel_continuous : Continuous kernel := kernel_lipschitz.continuous

end Linderholm.OddGreen
