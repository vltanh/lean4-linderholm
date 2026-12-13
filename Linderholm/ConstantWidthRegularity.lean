/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.BodySupport
public import Linderholm.SupportTriangles

/-!
# Regularity derived directly from constant width

The support point in every direction is constructed from compactness. Constant
width then proves uniqueness and a Lipschitz estimate for these actual points.
The argument does not posit a curvature measure, a Fourier representation, or
a smooth boundary. It applies to the ConvexBody of Definitions without a
regularity hypothesis. All source is an uncompiled draft.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace Linderholm

/-- A point attaining a body's actual support value. -/
def ConvexBody.supportPoint (K : ConvexBody) (u : Plane) : Plane :=
  Classical.choose (support_attained K u)

theorem ConvexBody.supportPoint_mem (K : ConvexBody) (u : Plane) :
    K.supportPoint u ∈ K.carrier :=
  (Classical.choose_spec (support_attained K u)).1

theorem ConvexBody.supportPoint_inner (K : ConvexBody) (u : Plane) :
    inner ℝ (K.supportPoint u) u = support K.carrier u :=
  (Classical.choose_spec (support_attained K u)).2

/-- Width bounds every chord, not only chords joining opposite support lines. -/
theorem diameter_le_width (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) {x y : Plane}
    (hx : x ∈ K.carrier) (hy : y ∈ K.carrier) : ‖x - y‖ ≤ w := by
  by_cases hxy : x = y
  · simpa [hxy] using constantWidth_nonneg K hw
  have hn : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  let u : Plane := ‖x - y‖⁻¹ • (x - y)
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), ne_of_gt hn]
  have hp : inner ℝ (x - y) u = ‖x - y‖ := by
    simp only [u, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [ne_of_gt hn]
  have h₁ := inner_le_support K u x hx
  have h₂ := inner_le_support K (-u) y hy
  have hwidth := hw u hu
  simp only [directionalWidth, inner_neg_right] at hwidth h₂
  rw [inner_sub_left] at hp
  linarith

/-- Equality in the unit-direction projection, with the matching norm bound,
forces a vector to be exactly the prescribed radial vector. -/
theorem eq_smul_of_inner_eq_norm_bound {u d : Plane} {w : ℝ}
    (hu : ‖u‖ = 1) (hw : 0 ≤ w) (hd : ‖d‖ ≤ w)
    (hp : inner ℝ d u = w) : d = w • u := by
  have hn : ‖w • u‖ = w := by
    simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw, hu]
  have hs : ‖d - w • u‖ ^ 2 = ‖d‖ ^ 2 - w ^ 2 := by
    rw [norm_sub_sq_real, hn, real_inner_smul_right, hp]
    ring
  have hd₂ : ‖d‖ ^ 2 ≤ w ^ 2 := by nlinarith [norm_nonneg d]
  have hz : ‖d - w • u‖ = 0 := by
    nlinarith [norm_nonneg (d - w • u), sq_nonneg ‖d - w • u‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

/-- Every point of a support face has the same opposite supporting point. -/
theorem sub_opposite_supportPoint (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) {u x : Plane} (hu : ‖u‖ = 1)
    (hx : x ∈ K.carrier) (hxs : inner ℝ x u = support K.carrier u) :
    x - K.supportPoint (-u) = w • u := by
  apply eq_smul_of_inner_eq_norm_bound hu (constantWidth_nonneg K hw)
    (diameter_le_width K hw hx (K.supportPoint_mem (-u)))
  have hy := K.supportPoint_inner (-u)
  have hwidth := hw u hu
  simp only [inner_neg_right] at hy
  simp only [inner_sub_left, directionalWidth] at hwidth ⊢
  linarith

/-- The antipodal support points are separated by exactly the width. -/
theorem supportPoint_antipodal (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) {u : Plane} (hu : ‖u‖ = 1) :
    K.supportPoint u - K.supportPoint (-u) = w • u :=
  sub_opposite_supportPoint K hw hu (K.supportPoint_mem u) (K.supportPoint_inner u)

/-- Every unit-direction support face of a constant-width body is a singleton. -/
theorem supportPoint_unique (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) {u x : Plane} (hu : ‖u‖ = 1)
    (hx : x ∈ K.carrier) (hxs : inner ℝ x u = support K.carrier u) :
    x = K.supportPoint u := by
  have hx' := sub_opposite_supportPoint K hw hu hx hxs
  have hp' := supportPoint_antipodal K hw hu
  have he := congrArg (fun y : Plane => y + K.supportPoint (-u)) (hx'.trans hp'.symm)
  simpa only [sub_add_cancel] using he

/-- Each antipodal support point is the centre of a radius-width containing
disk. This is an actual geometric inclusion. -/
theorem subset_opposite_supportPoint_ball (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (u : Plane) :
    K.carrier ⊆ Metric.closedBall (K.supportPoint (-u)) w := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact diameter_le_width K hw hx (K.supportPoint_mem (-u))

/-- A quantitative monotonicity estimate for the actual support-point map. -/
theorem supportPoint_cocoercive (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) {u v : Plane}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖K.supportPoint u - K.supportPoint v‖ ^ 2 ≤
      w * inner ℝ (K.supportPoint u - K.supportPoint v) (u - v) := by
  let d := K.supportPoint u - K.supportPoint v
  have hw₀ := constantWidth_nonneg K hw
  have hminus := diameter_le_width K hw (K.supportPoint_mem v)
    (K.supportPoint_mem (-u))
  have hplus := diameter_le_width K hw (K.supportPoint_mem u)
    (K.supportPoint_mem (-v))
  have huopp := supportPoint_antipodal K hw hu
  have hvopp := supportPoint_antipodal K hw hv
  have hminus' : ‖d - w • u‖ ≤ w := by
    have heq : d - w • u = -(K.supportPoint v - K.supportPoint (-u)) := by
      rw [← huopp]
      dsimp [d]
      module
    simpa only [heq, norm_neg] using hminus
  have hplus' : ‖d + w • v‖ ≤ w := by
    have heq : d + w • v = K.supportPoint u - K.supportPoint (-v) := by
      rw [← hvopp]
      dsimp [d]
      module
    simpa only [heq] using hplus
  have hminus₂ : ‖d - w • u‖ ^ 2 ≤ w ^ 2 := by
    nlinarith [norm_nonneg (d - w • u)]
  have hplus₂ : ‖d + w • v‖ ^ 2 ≤ w ^ 2 := by
    nlinarith [norm_nonneg (d + w • v)]
  have hnu : ‖w • u‖ = w := by
    simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw₀, hu]
  have hnv : ‖w • v‖ = w := by
    simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw₀, hv]
  rw [norm_sub_sq_real, hnu, real_inner_smul_right] at hminus₂
  rw [norm_add_sq_real, hnv, real_inner_smul_right] at hplus₂
  change ‖d‖ ^ 2 ≤ w * inner ℝ d (u - v)
  rw [inner_sub_right]
  nlinarith

/-- The normal parametrization of the boundary is Lipschitz on the unit
circle, even though the original body need not have a smooth boundary. -/
theorem norm_supportPoint_sub_le (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) {u v : Plane}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖K.supportPoint u - K.supportPoint v‖ ≤ w * ‖u - v‖ := by
  have hc := supportPoint_cocoercive K hw hu hv
  have hcs := real_inner_le_norm (K.supportPoint u - K.supportPoint v) (u - v)
  have hm := mul_le_mul_of_nonneg_left hcs (constantWidth_nonneg K hw)
  by_cases hz : ‖K.supportPoint u - K.supportPoint v‖ = 0
  · rw [hz]
    exact mul_nonneg (constantWidth_nonneg K hw) (norm_nonneg _)
  · have hp : 0 < ‖K.supportPoint u - K.supportPoint v‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    apply le_of_mul_le_mul_right _ hp
    nlinarith

/-- Exact first-order support remainder, with a quadratic upper bound. -/
theorem support_remainder_bounds (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) {u v : Plane}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    0 ≤ support K.carrier v - inner ℝ (K.supportPoint u) v ∧
      support K.carrier v - inner ℝ (K.supportPoint u) v ≤
        w * ‖v - u‖ ^ 2 := by
  have h₁ := inner_le_support K v (K.supportPoint u) (K.supportPoint_mem u)
  have h₂ := inner_le_support K u (K.supportPoint v) (K.supportPoint_mem v)
  have hcs := real_inner_le_norm (K.supportPoint v - K.supportPoint u) (v - u)
  have hlip := norm_supportPoint_sub_le K hw hv hu
  have hmul := mul_le_mul_of_nonneg_right hlip (norm_nonneg (v - u))
  have hpv := K.supportPoint_inner v
  have hpu := K.supportPoint_inner u
  simp only [inner_sub_left, inner_sub_right] at hcs
  constructor
  · linarith
  · nlinarith

open SupportTriangles

theorem normal_hasDerivAt (t : ℝ) : HasDerivAt normal (tangent t) t := by
  have h := ((Real.hasDerivAt_cos t).smul_const (normal 0)).add
    ((Real.hasDerivAt_sin t).smul_const (tangent 0))
  convert h using 1
  · funext s
    ext i
    fin_cases i <;> simp [normal, tangent]
  · ext i
    fin_cases i <;> simp [normal, tangent]

theorem tangent_hasDerivAt (t : ℝ) : HasDerivAt tangent (-normal t) t := by
  have h := (((Real.hasDerivAt_sin t).neg).smul_const (normal 0)).add
    ((Real.hasDerivAt_cos t).smul_const (tangent 0))
  convert h using 1
  · funext s
    ext i
    fin_cases i <;> simp [normal, tangent]
  · ext i
    fin_cases i <;> simp [normal, tangent]

theorem normal_lipschitz : LipschitzWith 1 normal := by
  apply lipschitzWith_of_nnnorm_deriv_le
    (fun t => (normal_hasDerivAt t).differentiableAt)
  intro t
  apply NNReal.coe_le_coe.mp
  simp only [coe_nnnorm, NNReal.coe_one, (normal_hasDerivAt t).deriv, tangent_norm, le_rfl]

theorem tangent_lipschitz : LipschitzWith 1 tangent := by
  apply lipschitzWith_of_nnnorm_deriv_le
    (fun t => (tangent_hasDerivAt t).differentiableAt)
  intro t
  apply NNReal.coe_le_coe.mp
  simp only [coe_nnnorm, NNReal.coe_one, (tangent_hasDerivAt t).deriv,
    norm_neg, normal_norm, le_rfl]

/-- The body's actual boundary point selected by its outward normal angle. -/
def angularSupportPoint (K : ConvexBody) (t : ℝ) : Plane :=
  K.supportPoint (normal t)

theorem angularSupportPoint_inner (K : ConvexBody) (t : ℝ) :
    inner ℝ (angularSupportPoint K t) (normal t) = angularSupport K t :=
  K.supportPoint_inner _

theorem angularSupportPoint_lipschitz (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) :
    LipschitzWith ⟨w, constantWidth_nonneg K hw⟩ (angularSupportPoint K) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [dist_eq_norm, Real.dist_eq]
  calc
    ‖angularSupportPoint K s - angularSupportPoint K t‖ ≤
        w * ‖normal s - normal t‖ :=
      norm_supportPoint_sub_le K hw (normal_norm s) (normal_norm t)
    _ ≤ w * |s - t| := by
      apply mul_le_mul_of_nonneg_left _ (constantWidth_nonneg K hw)
      simpa only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_one, one_mul] using
        normal_lipschitz.dist_le_mul s t

theorem angularSupportPoint_continuous (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) : Continuous (angularSupportPoint K) :=
  (angularSupportPoint_lipschitz K hw).continuous

/-- The support error after freezing the actual contact point is second
order in the angle, with an explicit width-only estimate. -/
theorem angularSupport_remainder_bounds (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (s t : ℝ) :
    0 ≤ angularSupport K s - inner ℝ (angularSupportPoint K t) (normal s) ∧
      angularSupport K s - inner ℝ (angularSupportPoint K t) (normal s) ≤
        w * ‖s - t‖ ^ 2 := by
  have h := support_remainder_bounds K hw (normal_norm t) (normal_norm s)
  refine ⟨h.1, h.2.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (constantWidth_nonneg K hw)
  have hn : ‖normal s - normal t‖ ≤ ‖s - t‖ := by
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
      normal_lipschitz.dist_le_mul s t
  nlinarith [norm_nonneg (normal s - normal t), norm_nonneg (s - t)]

/-- The actual angular support is differentiable in every direction. -/
theorem angularSupport_hasDerivAt (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (t : ℝ) :
    HasDerivAt (angularSupport K)
      (inner ℝ (angularSupportPoint K t) (tangent t)) t := by
  let E : ℝ → ℝ := fun s =>
    angularSupport K s - inner ℝ (angularSupportPoint K t) (normal s)
  have hEt : E t = 0 := by
    simp [E, angularSupportPoint_inner]
  have hE : HasDerivAt E 0 t := by
    apply hasDerivAt_iff_tendsto.mpr
    simp only [hEt, sub_zero, smul_zero]
    apply squeeze_zero (g := fun s : ℝ => w * ‖s - t‖)
    · intro s
      positivity
    · intro s
      have hb := angularSupport_remainder_bounds K hw s t
      have hnorm : ‖E s‖ ≤ w * ‖s - t‖ ^ 2 := by
        rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
        exact hb.2
      by_cases hst : s = t
      · subst s
        simp [hEt]
      · have hne : ‖s - t‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hst)
        calc
          ‖s - t‖⁻¹ * ‖E s‖ ≤ ‖s - t‖⁻¹ * (w * ‖s - t‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr (norm_nonneg _))
          _ = w * ‖s - t‖ := by field_simp
    · have hcont : Continuous (fun s : ℝ => w * ‖s - t‖) := by fun_prop
      simpa only [sub_self, norm_zero, mul_zero] using hcont.tendsto t
  have hf := (hasDerivAt_const t (angularSupportPoint K t)).inner ℝ
    (normal_hasDerivAt t)
  have hsum := hf.add hE
  convert hsum using 1
  · funext s
    dsimp [E]
    ring
  · simp

theorem angularSupport_deriv (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (t : ℝ) :
    deriv (angularSupport K) t =
      inner ℝ (angularSupportPoint K t) (tangent t) :=
  (angularSupport_hasDerivAt K hw t).deriv

theorem angularSupportPoint_reconstruct (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (t : ℝ) :
    angularSupportPoint K t =
      angularSupport K t • normal t + deriv (angularSupport K) t • tangent t := by
  rw [angularSupport_deriv K hw, ← angularSupportPoint_inner]
  exact frame_reconstruct t _

/-- An explicit continuous derivative; this is the C¹ part of the nonsmooth
body reduction and needs no a.e. differentiation or distribution theory. -/
theorem angularSupport_continuous_deriv (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) : Continuous (deriv (angularSupport K)) := by
  have heq : deriv (angularSupport K) = fun t =>
      inner ℝ (angularSupportPoint K t) (tangent t) :=
    funext (angularSupport_deriv K hw)
  rw [heq]
  exact (angularSupportPoint_continuous K hw).inner tangent_lipschitz.continuous

/-- The actual boundary parametrization has a derivative almost everywhere. -/
theorem angularSupportPoint_ae_differentiable (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) :
    ∀ᵐ t : ℝ, DifferentiableAt ℝ (angularSupportPoint K) t :=
  (angularSupportPoint_lipschitz K hw).ae_differentiableAt_real

/-- Boundedness of the actual contact points, with an explicit bound obtained
from one point and the diameter estimate. -/
theorem angularSupportPoint_norm_le (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (t : ℝ) :
    ‖angularSupportPoint K t‖ ≤ w + ‖angularSupportPoint K 0‖ := by
  calc
    ‖angularSupportPoint K t‖ =
        ‖(angularSupportPoint K t - angularSupportPoint K 0) +
          angularSupportPoint K 0‖ := by rw [sub_add_cancel]
    _ ≤
        ‖angularSupportPoint K t - angularSupportPoint K 0‖ +
          ‖angularSupportPoint K 0‖ := norm_add_le _ _
    _ ≤ w + ‖angularSupportPoint K 0‖ := by
      apply add_le_add_left
      exact diameter_le_width K hw (K.supportPoint_mem _) (K.supportPoint_mem _)

theorem angularSupport_deriv_lipschitz (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) :
    LipschitzWith (Real.toNNReal (2 * w + ‖angularSupportPoint K 0‖))
      (deriv (angularSupport K)) := by
  apply LipschitzWith.of_dist_le'
  intro s t
  rw [Real.dist_eq, Real.dist_eq, angularSupport_deriv K hw,
    angularSupport_deriv K hw]
  have hdecomp :
      inner ℝ (angularSupportPoint K s) (tangent s) -
          inner ℝ (angularSupportPoint K t) (tangent t) =
        inner ℝ (angularSupportPoint K s - angularSupportPoint K t) (tangent s) +
          inner ℝ (angularSupportPoint K t) (tangent s - tangent t) := by
    simp only [inner_sub_left, inner_sub_right]
    ring
  have hx : ‖angularSupportPoint K s - angularSupportPoint K t‖ ≤ w * |s - t| := by
    have h := (angularSupportPoint_lipschitz K hw).dist_le_mul s t
    change dist (angularSupportPoint K s) (angularSupportPoint K t) ≤ w * dist s t at h
    simpa only [dist_eq_norm, Real.norm_eq_abs] using h
  have hv : ‖tangent s - tangent t‖ ≤ |s - t| := by
    simpa only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_one, one_mul] using
      tangent_lipschitz.dist_le_mul s t
  have hX₀ := angularSupportPoint_norm_le K hw t
  rw [hdecomp]
  calc
    |inner ℝ (angularSupportPoint K s - angularSupportPoint K t) (tangent s) +
        inner ℝ (angularSupportPoint K t) (tangent s - tangent t)| ≤
        |inner ℝ (angularSupportPoint K s - angularSupportPoint K t) (tangent s)| +
          |inner ℝ (angularSupportPoint K t) (tangent s - tangent t)| := abs_add_le _ _
    _ ≤ ‖angularSupportPoint K s - angularSupportPoint K t‖ * ‖tangent s‖ +
        ‖angularSupportPoint K t‖ * ‖tangent s - tangent t‖ :=
      add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ w * |s - t| + (w + ‖angularSupportPoint K 0‖) * |s - t| := by
      rw [tangent_norm, mul_one]
      exact add_le_add hx (mul_le_mul hX₀ hv (norm_nonneg _) (by
        linarith [constantWidth_nonneg K hw, norm_nonneg (angularSupportPoint K 0)]))
    _ = (2 * w + ‖angularSupportPoint K 0‖) * |s - t| := by ring

/-- The curvature density is extracted from the a.e. velocity of actual
boundary points. The derivative is defined as zero at exceptional points. -/
def curvatureDensity (K : ConvexBody) (t : ℝ) : ℝ :=
  inner ℝ (deriv (angularSupportPoint K) t) (tangent t)

theorem angularSupportPoint_deriv_normal (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) {t : ℝ}
    (ht : DifferentiableAt ℝ (angularSupportPoint K) t) :
    inner ℝ (deriv (angularSupportPoint K) t) (normal t) = 0 := by
  have hprod := ht.hasDerivAt.inner ℝ (normal_hasDerivAt t)
  have hprod' : HasDerivAt (angularSupport K)
      (inner ℝ (angularSupportPoint K t) (tangent t) +
        inner ℝ (deriv (angularSupportPoint K) t) (normal t)) t := by
    simpa only [angularSupportPoint_inner] using hprod
  have heq := hprod'.unique (angularSupport_hasDerivAt K hw t)
  linarith

theorem angularSupportPoint_deriv_eq (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) {t : ℝ}
    (ht : DifferentiableAt ℝ (angularSupportPoint K) t) :
    deriv (angularSupportPoint K) t = curvatureDensity K t • tangent t := by
  have he := frame_reconstruct t (deriv (angularSupportPoint K) t)
  simpa only [angularSupportPoint_deriv_normal K hw ht, zero_smul, zero_add,
    curvatureDensity] using he

/-- Taking difference quotients in the support-point monotonicity inequality
gives the exact quadratic constraint on curvature, rather than a coarse norm
bound. No second derivative of the boundary is used. -/
theorem angularSupportPoint_velocity_bound (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) {t : ℝ}
    (ht : DifferentiableAt ℝ (angularSupportPoint K) t) :
    ‖deriv (angularSupportPoint K) t‖ ^ 2 ≤ w * curvatureDensity K t := by
  have hX := ht.hasDerivAt.tendsto_slope
  have hu := (normal_hasDerivAt t).tendsto_slope
  apply le_of_tendsto_of_tendsto (hX.norm.pow 2)
    (tendsto_const_nhds.mul (hX.inner hu))
  apply Filter.Eventually.of_forall
  intro s
  have h := supportPoint_cocoercive K hw (normal_norm s) (normal_norm t)
  have hm := mul_le_mul_of_nonneg_left h (sq_nonneg ((s - t)⁻¹))
  convert hm using 1 <;>
    simp only [slope, angularSupportPoint, vsub_eq_sub, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, real_inner_smul_left, real_inner_smul_right] <;> ring

/-- The curvature box is a theorem about arbitrary actual constant-width
bodies, including the null exceptional set where the derivative defaults to
zero. -/
theorem curvatureDensity_bounds (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (t : ℝ) :
    0 ≤ curvatureDensity K t ∧ curvatureDensity K t ≤ w := by
  by_cases ht : DifferentiableAt ℝ (angularSupportPoint K) t
  · have hq := angularSupportPoint_velocity_bound K hw ht
    rw [angularSupportPoint_deriv_eq K hw ht, norm_smul, Real.norm_eq_abs,
      tangent_norm, mul_one, sq_abs] at hq
    have hw₀ := constantWidth_nonneg K hw
    have hr₀ : 0 ≤ curvatureDensity K t := by
      by_contra hn
      have hrneg : curvatureDensity K t < 0 := lt_of_not_ge hn
      have hm : w * curvatureDensity K t ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hw₀ hrneg.le
      nlinarith [mul_pos_of_neg_of_neg hrneg hrneg]
    refine ⟨hr₀, ?_⟩
    by_contra hn
    have hgt : w < curvatureDensity K t := lt_of_not_ge hn
    have hrpos : 0 < curvatureDensity K t := hw₀.trans_lt hgt
    have hm := mul_lt_mul_of_pos_right hgt hrpos
    nlinarith
  · simp only [curvatureDensity, deriv_zero_of_not_differentiableAt ht, inner_zero_left]
    exact ⟨le_refl 0, constantWidth_nonneg K hw⟩

/-- The density obtained geometrically is precisely h+h'' a.e. -/
theorem angularSupport_second_derivative (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) {t : ℝ}
    (ht : DifferentiableAt ℝ (angularSupportPoint K) t) :
    HasDerivAt (deriv (angularSupport K))
      (curvatureDensity K t - angularSupport K t) t := by
  have h := ht.hasDerivAt.inner ℝ (tangent_hasDerivAt t)
  have hf : (fun s => inner ℝ (angularSupportPoint K s) (tangent s)) =
      deriv (angularSupport K) := (funext (angularSupport_deriv K hw)).symm
  rw [hf] at h
  simpa only [inner_neg_right, angularSupportPoint_inner, curvatureDensity,
    neg_add_eq_sub] using h

theorem curvatureDensity_eq_support_add_second_deriv_ae (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) :
    ∀ᵐ t : ℝ, curvatureDensity K t =
      angularSupport K t + deriv (deriv (angularSupport K)) t := by
  filter_upwards [angularSupportPoint_ae_differentiable K hw] with t ht
  rw [(angularSupport_second_derivative K hw ht).deriv]
  ring

theorem angularSupportPoint_antipodal (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (t : ℝ) :
    angularSupportPoint K (t + Real.pi) =
      angularSupportPoint K t - w • normal t := by
  have h := supportPoint_antipodal K hw (normal_norm t)
  simp only [angularSupportPoint, normal_add_pi]
  calc
    _ = K.supportPoint (normal t) -
        (K.supportPoint (normal t) - K.supportPoint (-normal t)) := by abel
    _ = _ := by rw [h]

theorem tangent_add_pi (t : ℝ) : tangent (t + Real.pi) = -tangent t := by
  ext i
  fin_cases i <;> simp [tangent, Real.sin_add, Real.cos_add]

theorem angularSupportPoint_hasDerivAt_antipodal (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) {t : ℝ}
    (ht : DifferentiableAt ℝ (angularSupportPoint K) t) :
    HasDerivAt (angularSupportPoint K)
      (deriv (angularSupportPoint K) t - w • tangent t) (t + Real.pi) := by
  have hs : HasDerivAt (fun s : ℝ => s - Real.pi) 1 (t + Real.pi) :=
    (hasDerivAt_id (t + Real.pi)).sub_const Real.pi
  have hx₀ : HasDerivAt (angularSupportPoint K) (deriv (angularSupportPoint K) t)
      ((t + Real.pi) - Real.pi) := by
    simpa only [add_sub_cancel_right] using ht.hasDerivAt
  have hu₀ : HasDerivAt normal (tangent t) ((t + Real.pi) - Real.pi) := by
    simpa only [add_sub_cancel_right] using normal_hasDerivAt t
  have hx := hx₀.scomp (t + Real.pi) hs
  have hu := hu₀.scomp (t + Real.pi) hs
  have hsub := hx.sub (hu.const_smul w)
  convert hsub using 1
  · funext s
    have h := angularSupportPoint_antipodal K hw (s - Real.pi)
    change angularSupportPoint K s =
      angularSupportPoint K (s - Real.pi) - w • normal (s - Real.pi)
    simpa only [sub_add_cancel] using h
  · simp

theorem curvatureDensity_antipodal_ae (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) :
    ∀ᵐ t : ℝ, curvatureDensity K t + curvatureDensity K (t + Real.pi) = w := by
  filter_upwards [angularSupportPoint_ae_differentiable K hw] with t ht
  unfold curvatureDensity
  rw [(angularSupportPoint_hasDerivAt_antipodal K hw ht).deriv, tangent_add_pi,
    inner_neg_right, inner_sub_left, real_inner_smul_left, tangent_inner_self]
  ring

end Linderholm
