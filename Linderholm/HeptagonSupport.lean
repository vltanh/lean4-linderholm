/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.HeptagonRoot
public import Linderholm.SupportContinuity

/-!
# Exact support of the seven-disk body

All membership and support assertions here concern the
actual intersection of seven unit disks from `Definitions`. Integer-indexed
vertices are only a periodic parametrization of its seven named centers.
-/

@[expose] public section
noncomputable section

open Set Metric

namespace Linderholm.HeptagonSupport

def angle (k : ℤ) : ℝ := 2 * heptagonP * k
def vertex (k : ℤ) : Plane := heptagonCircumradius • normal (angle k)

theorem p_pos : 0 < heptagonP := by unfold heptagonP; positivity
theorem p_eq_two_l : heptagonP = 2 * heptagonL := by
  unfold heptagonP heptagonL
  ring

theorem normal_inner (a b : ℝ) :
    inner ℝ (normal a) (normal b) = Real.cos (a - b) := by
  simp [normal, PiLp.inner_apply, Fin.sum_univ_two, Real.cos_sub]
  <;> ring

theorem normal_int_period (t : ℝ) (k : ℤ) :
    normal (t + k * (2 * Real.pi)) = normal t := by
  ext i
  fin_cases i <;> simp [normal, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem vertex_fin (i : Fin 7) : vertex (i.val : ℤ) = heptagonVertex i := by
  unfold vertex angle heptagonVertex heptagonP
  congr 1
  congr 1
  push_cast
  ring

def index (k : ℤ) : Fin 7 :=
  ⟨(k % 7).toNat, by
    have hl := Int.emod_nonneg k (by norm_num : (7 : ℤ) ≠ 0)
    have hu := Int.emod_lt_of_pos k (by norm_num : (0 : ℤ) < 7)
    omega⟩

theorem index_cast (k : ℤ) : ((index k).val : ℤ) = k % 7 := by
  have h := Int.emod_nonneg k (by norm_num : (7 : ℤ) ≠ 0)
  dsimp [index]
  omega

theorem vertex_index (k : ℤ) : vertex k = heptagonVertex (index k) := by
  have hdiv : k = k % 7 + 7 * (k / 7) := by omega
  have hi : ((index k).val : ℝ) = ((k % 7 : ℤ) : ℝ) := by
    exact_mod_cast index_cast k
  have hr : (k : ℝ) = ((k % 7 : ℤ) : ℝ) + 7 * ((k / 7 : ℤ) : ℝ) := by
    exact_mod_cast hdiv
  unfold vertex heptagonVertex
  congr 1
  have ha : angle k =
      2 * Real.pi * ((index k).val : ℝ) / 7 + (k / 7 : ℤ) * (2 * Real.pi) := by
    unfold angle heptagonP
    rw [hi, hr]
    ring
  rw [ha, normal_int_period]

theorem cos_small_step {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 6 * heptagonP) :
    -Real.cos heptagonP ≤ Real.cos t := by
  have hm : 6 * heptagonP ≤ Real.pi := by
    unfold heptagonP
    linarith [Real.pi_pos]
  have h := Real.cos_le_cos_of_nonneg_of_le_pi h₀ hm h₁
  have ha : 6 * heptagonP = Real.pi - heptagonP := by
    unfold heptagonP
    ring
  simpa only [ha, Real.cos_pi_sub] using h

theorem cos_step_nonneg (k : ℤ) (h₀ : 0 ≤ k) (h₆ : k ≤ 6) :
    -Real.cos heptagonP ≤ Real.cos (2 * heptagonP * k) := by
  have hp := p_pos
  by_cases h₃ : k ≤ 3
  · have hkr₀ : (0 : ℝ) ≤ k := by exact_mod_cast h₀
    have hkr₃ : (k : ℝ) ≤ 3 := by exact_mod_cast h₃
    apply cos_small_step
    · positivity
    · have h := mul_nonneg p_pos.le (sub_nonneg.mpr hkr₃)
      nlinarith
  · have hcases : k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases hcases with rfl | rfl | rfl
    · have ha : 2 * heptagonP * (4 : ℤ) = 2 * Real.pi - 6 * heptagonP := by
        unfold heptagonP
        norm_num
        <;> ring
      rw [ha]
      simpa [Real.cos_sub] using
        (cos_small_step (t := 6 * heptagonP) (by positivity) le_rfl)
    · have ha : 2 * heptagonP * (5 : ℤ) = 2 * Real.pi - 4 * heptagonP := by
        unfold heptagonP
        norm_num
        <;> ring
      rw [ha]
      simpa [Real.cos_sub] using
        (cos_small_step (t := 4 * heptagonP) (by positivity) (by nlinarith [p_pos]))
    · have ha : 2 * heptagonP * (6 : ℤ) = 2 * Real.pi - 2 * heptagonP := by
        unfold heptagonP
        norm_num
        <;> ring
      rw [ha]
      simpa [Real.cos_sub] using
        (cos_small_step (t := 2 * heptagonP) (by positivity) (by nlinarith [p_pos]))

theorem cos_step (k : ℤ) (hLower : -6 ≤ k) (hUpper : k ≤ 6) :
    -Real.cos heptagonP ≤ Real.cos (2 * heptagonP * k) := by
  by_cases hk : 0 ≤ k
  · exact cos_step_nonneg k hk hUpper
  · have h := cos_step_nonneg (-k) (by omega) (by omega)
    simpa only [Int.cast_neg, mul_neg, Real.cos_neg] using h

theorem vertex_norm (k : ℤ) : ‖vertex k‖ = heptagonCircumradius := by
  simp [vertex, norm_smul, normal_norm, Real.norm_eq_abs,
    abs_of_pos heptagonCircumradius_pos]

theorem vertex_distance_sq (k j : ℤ) :
    ‖vertex k - vertex j‖ ^ 2 =
      2 * heptagonCircumradius ^ 2 *
        (1 - Real.cos (2 * heptagonP * (k - j : ℤ))) := by
  rw [norm_sub_sq_real, vertex_norm, vertex_norm]
  have hi : inner ℝ (vertex k) (vertex j) =
      heptagonCircumradius ^ 2 * Real.cos (2 * heptagonP * (k - j : ℤ)) := by
    unfold vertex
    rw [real_inner_smul_left, real_inner_smul_right, normal_inner]
    have ha : angle k - angle j = 2 * heptagonP * (k - j : ℤ) := by
      simp [angle, Int.cast_sub, mul_sub]
    rw [ha]
    ring
  rw [hi]
  ring

theorem radius_identity :
    2 * heptagonCircumradius ^ 2 * (1 + Real.cos heptagonP) = 1 := by
  rw [p_eq_two_l, Real.cos_two_mul]
  unfold heptagonCircumradius
  field_simp [ne_of_gt heptagon_cos_pos]
  <;> ring

theorem vertices_distance_le (i j : Fin 7) :
    dist (heptagonVertex i) (heptagonVertex j) ≤ 1 := by
  have hc := cos_step ((i.val : ℤ) - (j.val : ℤ)) (by omega) (by omega)
  have hs : ‖vertex (i.val : ℤ) - vertex (j.val : ℤ)‖ ^ 2 ≤ 1 := by
    rw [vertex_distance_sq]
    calc
      _ ≤ 2 * heptagonCircumradius ^ 2 * (1 + Real.cos heptagonP) := by
        apply mul_le_mul_of_nonneg_left (by linarith)
        positivity
      _ = 1 := radius_identity
  rw [vertex_fin, vertex_fin] at hs
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (heptagonVertex i - heptagonVertex j)]

theorem finite_vertex_mem (i : Fin 7) : heptagonVertex i ∈ reuleauxHeptagon := by
  apply mem_iInter.mpr
  intro j
  exact mem_closedBall.mpr (vertices_distance_le i j)

theorem vertex_mem (k : ℤ) : vertex k ∈ reuleauxHeptagon := by
  rw [vertex_index]
  exact finite_vertex_mem _

theorem mem_iff_integer_disks (x : Plane) :
    x ∈ reuleauxHeptagon ↔ ∀ k : ℤ, ‖x - vertex k‖ ≤ 1 := by
  constructor
  · intro hx k
    have h := mem_iInter.mp hx (index k)
    simpa only [vertex_index, mem_closedBall, dist_eq_norm] using h
  · intro hx
    apply mem_iInter.mpr
    intro i
    simpa only [vertex_fin, mem_closedBall, dist_eq_norm] using hx (i.val : ℤ)

theorem vertex_diff_three (k : ℤ) :
    vertex k - vertex (k + 3) = normal (angle k - heptagonL) := by
  have ha : angle (k + 3) = angle k + (Real.pi - heptagonP) := by
    unfold angle heptagonP
    push_cast
    ring
  unfold vertex
  rw [ha]
  ext i
  fin_cases i <;>
    simp [normal, Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub,
      p_eq_two_l, Real.cos_two_mul, Real.sin_two_mul, heptagonCircumradius] <;>
    field_simp [ne_of_gt heptagon_cos_pos] <;> ring

theorem vertex_diff_four (k : ℤ) :
    vertex k - vertex (k + 4) = normal (angle k + heptagonL) := by
  have ha : angle (k + 4) = angle k + (Real.pi + heptagonP) := by
    unfold angle heptagonP
    push_cast
    ring
  unfold vertex
  rw [ha]
  ext i
  fin_cases i <;>
    simp [normal, Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub,
      p_eq_two_l, Real.cos_two_mul, Real.sin_two_mul, heptagonCircumradius] <;>
    field_simp [ne_of_gt heptagon_cos_pos] <;> ring

/-- Unit directions between two nonopposite normals have positive sine weights. -/
theorem normal_interpolation (a b t : ℝ) (hab : Real.sin (b - a) ≠ 0) :
    normal t =
      (Real.sin (b - t) / Real.sin (b - a)) • normal a +
      (Real.sin (t - a) / Real.sin (b - a)) • normal b := by
  have hd : Real.sin b * Real.cos a - Real.cos b * Real.sin a ≠ 0 := by
    simpa only [Real.sin_sub] using hab
  ext i
  fin_cases i <;> simp [normal, Real.sin_sub] <;>
    field_simp [hd] <;> ring

theorem interpolation_weights {a b t : ℝ}
    (hab : 0 < b - a) (hπ : b - a < Real.pi)
    (hat : a ≤ t) (htb : t ≤ b) :
    0 ≤ Real.sin (b - t) / Real.sin (b - a) ∧
    0 ≤ Real.sin (t - a) / Real.sin (b - a) ∧
    1 ≤ Real.sin (b - t) / Real.sin (b - a) +
      Real.sin (t - a) / Real.sin (b - a) := by
  have hd := Real.sin_pos_of_pos_of_lt_pi hab hπ
  have hsa : 0 ≤ Real.sin (b - t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsb : 0 ≤ Real.sin (t - a) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have ha := div_nonneg hsa hd.le
  have hb := div_nonneg hsb hd.le
  refine ⟨ha, hb, ?_⟩
  have hnorm := norm_add_le
    ((Real.sin (b - t) / Real.sin (b - a)) • normal a)
    ((Real.sin (t - a) / Real.sin (b - a)) • normal b)
  rw [← normal_interpolation a b t (ne_of_gt hd), normal_norm] at hnorm
  simpa only [norm_smul, normal_norm, Real.norm_eq_abs,
    abs_of_nonneg ha, abs_of_nonneg hb, mul_one] using hnorm

/-- The minor unit-circle arc between two points of a unit disk stays in it.
The claim is about an arc centered elsewhere, so ordinary convexity alone
would not establish it. -/
theorem unit_arc_mem_disk {a b t : ℝ} {c q : Plane}
    (hab : 0 < b - a) (hπ : b - a < Real.pi)
    (hat : a ≤ t) (htb : t ≤ b)
    (ha : ‖c + normal a - q‖ ≤ 1) (hb : ‖c + normal b - q‖ ≤ 1) :
    ‖c + normal t - q‖ ≤ 1 := by
  let A := Real.sin (b - t) / Real.sin (b - a)
  let B := Real.sin (t - a) / Real.sin (b - a)
  obtain ⟨hA, hB, hsum⟩ := interpolation_weights hab hπ hat htb
  have hd := Real.sin_pos_of_pos_of_lt_pi hab hπ
  have hnt : normal t = A • normal a + B • normal b :=
    normal_interpolation a b t (ne_of_gt hd)
  let v := q - c
  have haa : ‖normal a - v‖ ≤ 1 := by
    convert ha using 2
    dsimp [v]
    abel
  have hbb : ‖normal b - v‖ ≤ 1 := by
    convert hb using 2
    dsimp [v]
    abel
  have ha₂ : ‖normal a - v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (normal a - v)]
  have hb₂ : ‖normal b - v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (normal b - v)]
  rw [norm_sub_sq_real, normal_norm] at ha₂ hb₂
  have ha' : ‖v‖ ^ 2 ≤ 2 * inner ℝ (normal a) v := by nlinarith
  have hb' : ‖v‖ ^ 2 ≤ 2 * inner ℝ (normal b) v := by nlinarith
  have hpa := mul_le_mul_of_nonneg_left ha' hA
  have hpb := mul_le_mul_of_nonneg_left hb' hB
  have hps := mul_le_mul_of_nonneg_right hsum (sq_nonneg ‖v‖)
  have hit : inner ℝ (normal t) v =
      A * inner ℝ (normal a) v + B * inner ℝ (normal b) v := by
    rw [hnt, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have ht : ‖normal t - v‖ ^ 2 ≤ 1 := by
    rw [norm_sub_sq_real, normal_norm, hit]
    dsimp [A, B] at *
    nlinarith
  have ht' : ‖normal t - v‖ ≤ 1 := by nlinarith [norm_nonneg (normal t - v)]
  convert ht' using 2
  dsimp [v]
  abel

theorem disk_tangent {x p v n : Plane} (hn : ‖n‖ = 1)
    (hv : v - p = n) (hx : ‖x - p‖ ≤ 1) : inner ℝ (x - v) n ≤ 0 := by
  have h := real_inner_le_norm (x - p) n
  rw [hn, mul_one] at h
  have hxv : x - v = (x - p) - n := by rw [← hv]; abel
  rw [hxv, inner_sub_left, real_inner_self_eq_norm_sq, hn]
  nlinarith

theorem vertex_inner (k : ℤ) (t : ℝ) :
    inner ℝ (vertex k) (normal (angle k + t)) =
      heptagonCircumradius * Real.cos t := by
  rw [vertex, real_inner_smul_left, normal_inner]
  congr 1
  have ha : angle k - (angle k + t) = -t := by ring
  rw [ha, Real.cos_neg]

/-- Exact support on each vertex normal cone, including both endpoints. -/
theorem support_vertex_cell (k : ℤ) {t : ℝ}
    (htₗ : -heptagonL ≤ t) (htᵤ : t ≤ heptagonL) :
    support reuleauxHeptagon (normal (angle k + t)) =
      heptagonCircumradius * Real.cos t := by
  let a := angle k - heptagonL
  let b := angle k + heptagonL
  have hab : 0 < b - a := by dsimp [a, b]; linarith [heptagonL_pos]
  have hπ : b - a < Real.pi := by
    dsimp [a, b]
    unfold heptagonL
    linarith [Real.pi_pos]
  have hat : a ≤ angle k + t := by dsimp [a]; linarith
  have htb : angle k + t ≤ b := by dsimp [b]; linarith
  obtain ⟨hA, hB, _⟩ := interpolation_weights hab hπ hat htb
  have hd := Real.sin_pos_of_pos_of_lt_pi hab hπ
  have hdir := normal_interpolation a b (angle k + t) (ne_of_gt hd)
  apply le_antisymm
  · apply (support_le_iff heptagonBody _ _).2
    intro x hx
    have hdisks := (mem_iff_integer_disks x).1 hx
    have hleft : inner ℝ (x - vertex k) (normal a) ≤ 0 := by
      exact disk_tangent (normal_norm a) (vertex_diff_three k) (hdisks (k + 3))
    have hright : inner ℝ (x - vertex k) (normal b) ≤ 0 := by
      exact disk_tangent (normal_norm b) (vertex_diff_four k) (hdisks (k + 4))
    have hinner : inner ℝ (x - vertex k) (normal (angle k + t)) ≤ 0 := by
      rw [hdir, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hA hleft)
        (mul_nonpos_of_nonneg_of_nonpos hB hright)
    rw [inner_sub_left, vertex_inner] at hinner
    linarith
  · have h := inner_le_support heptagonBody (normal (angle k + t))
      (vertex k) (vertex_mem k)
    simpa only [vertex_inner, heptagonBody] using h

theorem arc_left_endpoint (k : ℤ) :
    vertex (k + 4) + normal (angle k + heptagonL) = vertex k := by
  rw [← vertex_diff_four]
  abel

theorem arc_right_endpoint (k : ℤ) :
    vertex (k + 4) + normal (angle k + 3 * heptagonL) = vertex (k + 1) := by
  have h := vertex_diff_three (k + 1)
  have hi : k + 1 + 3 = k + 4 := by ring
  have ha : angle (k + 1) - heptagonL = angle k + 3 * heptagonL := by
    unfold angle
    push_cast
    rw [p_eq_two_l]
    ring
  rw [hi, ha] at h
  rw [← h]
  abel

/-- Every point of every claimed circular boundary arc belongs to all seven disks. -/
theorem arc_mem (k : ℤ) {t : ℝ} (htₗ : heptagonL ≤ t)
    (htᵤ : t ≤ 3 * heptagonL) :
    vertex (k + 4) + normal (angle k + t) ∈ reuleauxHeptagon := by
  apply (mem_iff_integer_disks _).2
  intro j
  apply unit_arc_mem_disk (a := angle k + heptagonL)
    (b := angle k + 3 * heptagonL)
  · linarith [heptagonL_pos]
  · unfold heptagonL
    linarith [Real.pi_pos]
  · linarith
  · linarith
  · rw [arc_left_endpoint]
    exact (mem_iff_integer_disks _).1 (vertex_mem k) j
  · rw [arc_right_endpoint]
    exact (mem_iff_integer_disks _).1 (vertex_mem (k + 1)) j

theorem arc_center_inner (k : ℤ) (t : ℝ) :
    inner ℝ (vertex (k + 4)) (normal (angle k + t)) =
      -heptagonCircumradius * Real.cos (t - heptagonP) := by
  rw [vertex, real_inner_smul_left, normal_inner]
  have ha : angle (k + 4) - (angle k + t) =
      Real.pi - (t - heptagonP) := by
    unfold angle heptagonP
    push_cast
    ring
  rw [ha, Real.cos_pi_sub]
  ring

/-- Exact support on each circular arc, including its two vertex endpoints. -/
theorem support_arc_cell (k : ℤ) {t : ℝ}
    (htₗ : heptagonL ≤ t) (htᵤ : t ≤ 3 * heptagonL) :
    support reuleauxHeptagon (normal (angle k + t)) =
      1 - heptagonCircumradius * Real.cos (t - heptagonP) := by
  apply le_antisymm
  · apply (support_le_iff heptagonBody _ _).2
    intro x hx
    have hdist := (mem_iff_integer_disks x).1 hx (k + 4)
    have hi := real_inner_le_norm (x - vertex (k + 4)) (normal (angle k + t))
    rw [normal_norm, mul_one, inner_sub_left, arc_center_inner] at hi
    linarith
  · have hx := arc_mem k htₗ htᵤ
    have hi := inner_le_support heptagonBody (normal (angle k + t))
      (vertex (k + 4) + normal (angle k + t)) hx
    rw [inner_add_left, arc_center_inner, real_inner_self_eq_norm_sq, normal_norm] at hi
    simpa only [heptagonBody, one_pow, neg_mul, neg_add_eq_sub] using hi

/-- The finitely repeated closed support pieces cover every real angle. -/
theorem angle_cell (θ : ℝ) : ∃ k : ℤ, ∃ t : ℝ,
    θ = angle k + t ∧ -heptagonL ≤ t ∧ t ≤ 3 * heptagonL := by
  let k : ℤ := ⌊(θ + heptagonL) / (2 * heptagonP)⌋
  let t : ℝ := θ - angle k
  have hp : 0 < 2 * heptagonP := mul_pos (by norm_num) p_pos
  have hfloor : (k : ℝ) ≤ (θ + heptagonL) / (2 * heptagonP) :=
    Int.floor_le _
  have hceil : (θ + heptagonL) / (2 * heptagonP) < (k : ℝ) + 1 :=
    Int.lt_floor_add_one _
  have hl := (le_div_iff₀ hp).1 hfloor
  have hu := (div_lt_iff₀ hp).1 hceil
  refine ⟨k, t, ?_, ?_, ?_⟩
  · dsimp [t]
    ring
  · dsimp [t, angle]
    nlinarith
  · dsimp [t, angle]
    rw [p_eq_two_l] at hu ⊢
    nlinarith

theorem support_antipodal (θ : ℝ) :
    support reuleauxHeptagon (normal θ) +
      support reuleauxHeptagon (normal (θ + Real.pi)) = 1 := by
  obtain ⟨k, t, hθ, htₗ, htᵤ⟩ := angle_cell θ
  rw [hθ]
  by_cases ht : t ≤ heptagonL
  · have ha : angle k + t + Real.pi = angle (k + 3) + (t + heptagonP) := by
      unfold angle heptagonP
      push_cast
      ring
    have hleft := support_vertex_cell k htₗ ht
    have hright := support_arc_cell (k + 3)
      (t := t + heptagonP)
      (by rw [p_eq_two_l]; linarith)
      (by rw [p_eq_two_l]; linarith)
    rw [ha, hleft, hright]
    simp
    <;> ring
  · have ha : angle k + t + Real.pi = angle (k + 4) + (t - heptagonP) := by
      unfold angle heptagonP
      push_cast
      ring
    have hleft := support_arc_cell k (le_of_not_ge ht) htᵤ
    have hright := support_vertex_cell (k + 4)
      (t := t - heptagonP)
      (by rw [p_eq_two_l]; linarith)
      (by rw [p_eq_two_l]; linarith)
    rw [ha, hleft, hright]
    ring

theorem support_half_period (θ : ℝ) :
    angularSupport heptagonBody (θ + heptagonP) =
      1 - angularSupport heptagonBody θ := by
  obtain ⟨k, t, hθ, htₗ, htᵤ⟩ := angle_cell θ
  change support reuleauxHeptagon (normal (θ + heptagonP)) =
    1 - support reuleauxHeptagon (normal θ)
  rw [hθ]
  by_cases ht : t ≤ heptagonL
  · rw [show angle k + t + heptagonP = angle k + (t + heptagonP) by ring,
      support_arc_cell k (t := t + heptagonP)
        (by rw [p_eq_two_l]; linarith) (by rw [p_eq_two_l]; linarith),
      support_vertex_cell k htₗ ht]
    simp
  · have ha : angle k + t + heptagonP = angle (k + 1) + (t - heptagonP) := by
      unfold angle
      push_cast
      ring
    rw [ha, support_vertex_cell (k + 1) (t := t - heptagonP)
        (by rw [p_eq_two_l]; linarith) (by rw [p_eq_two_l]; linarith),
      support_arc_cell k (le_of_not_ge ht) htᵤ]
    ring

theorem support_periodic :
    Function.Periodic (angularSupport heptagonBody) (2 * heptagonP) := by
  intro θ
  rw [show θ + 2 * heptagonP = (θ + heptagonP) + heptagonP by ring,
    support_half_period, support_half_period]
  ring

theorem support_even (θ : ℝ) :
    angularSupport heptagonBody (-θ) = angularSupport heptagonBody θ := by
  obtain ⟨k, t, hθ, htₗ, htᵤ⟩ := angle_cell θ
  change support reuleauxHeptagon (normal (-θ)) =
    support reuleauxHeptagon (normal θ)
  rw [hθ]
  by_cases ht : t ≤ heptagonL
  · have ha : -(angle k + t) = angle (-k) + (-t) := by
      simp [angle, Int.cast_neg]
      <;> ring
    rw [ha, support_vertex_cell (-k) (t := -t) (by linarith) (by linarith),
      support_vertex_cell k htₗ ht, Real.cos_neg]
  · have ha : -(angle k + t) = angle (-k - 1) + (2 * heptagonP - t) := by
      unfold angle
      push_cast
      ring
    rw [ha, support_arc_cell (-k - 1) (t := 2 * heptagonP - t)
        (by rw [p_eq_two_l]; linarith) (by rw [p_eq_two_l]; linarith),
      support_arc_cell k (le_of_not_ge ht) htᵤ]
    rw [show 2 * heptagonP - t - heptagonP = -(t - heptagonP) by ring,
      Real.cos_neg]

end Linderholm.HeptagonSupport

namespace Linderholm

/-- The concrete intersection of seven unit disks really has width one. -/
theorem reuleauxHeptagon_constantWidth : HasConstantWidth reuleauxHeptagon 1 := by
  intro u hu
  obtain ⟨θ, rfl⟩ := exists_normal_eq hu
  unfold directionalWidth
  rw [← normal_add_pi]
  exact HeptagonSupport.support_antipodal θ

theorem heptagonBody_positiveConstantWidth : PositiveConstantWidth heptagonBody :=
  ⟨1, by norm_num, reuleauxHeptagon_constantWidth⟩

end Linderholm
