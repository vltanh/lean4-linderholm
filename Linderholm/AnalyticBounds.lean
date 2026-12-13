module

public import Mathlib

/-!
# Scalar analytic lemmas for the constant-width hand proof

This is an uncompiled draft. It contains ordinary proof terms and tactics:
no external numerical oracle is part of these statements.

The Fourier identities, support-function representation, and geometric
comparison-triangle formulas are separate obligations. None of them is an
implicit hypothesis of a theorem advertised as the geometric main result.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace Linderholm.Analytic

/-- Squaring can be cancelled on the right even when the left side is negative. -/
theorem le_of_sq_le_sq_right {x y : ℝ} (hy : 0 ≤ y)
    (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hxy
  have hyx : y < x := lt_of_not_ge hxy
  have hprod : 0 < (x - y) * (x + y) :=
    mul_pos (sub_pos.mpr hyx) (by linarith)
  nlinarith

theorem square_monotone {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x ^ 2 ≤ y ^ 2 := by
  have hy : 0 ≤ y := le_trans hx hxy
  simpa only [pow_two] using mul_le_mul hxy hxy hx hy

/-- The exact tangent identity used to remove the Toeplitz square root. -/
theorem tangent_identity (ε U : ℝ) :
    ((3 / 2 : ℝ) * ε + U / 4) ^ 2 - (2 * ε ^ 2 + ε * U) =
      (U - 2 * ε) ^ 2 / 16 := by
  ring

theorem toeplitz_tangent {ε U y v : ℝ}
    (hε : 0 ≤ ε) (hU : 0 ≤ U)
    (hgram : (y - v) ^ 2 ≤ 2 * ε ^ 2 + ε * U) :
    y ≤ v + (3 / 2 : ℝ) * ε + U / 4 := by
  have hr : 0 ≤ (3 / 2 : ℝ) * ε + U / 4 := by positivity
  have hsq :
      (y - v) ^ 2 ≤ ((3 / 2 : ℝ) * ε + U / 4) ^ 2 := by
    nlinarith [sq_nonneg (U - 2 * ε)]
  have h := le_of_sq_le_sq_right hr hsq
  linarith

/-- Mixed recovery/visible-mode bound, including the exact coefficient 653/400. -/
theorem ninth_mixed_cap {ε Γ k G r₃ r₅ r₉ r₁₁ : ℝ}
    (hε : 0 ≤ ε) (hr₃ : 0 ≤ r₃) (hr₁₁ : 0 ≤ r₁₁)
    (hgram : (r₉ - r₅) ^ 2 ≤ 2 * ε ^ 2 + ε * (r₃ + r₁₁))
    (h₃ : r₃ ≤ ε / 20 + 13 * Γ)
    (h₅ : r₅ ≤ 3 * ε / 25 + 31 * Γ)
    (h₁₁ : r₁₁ ≤ 120 * k * G) :
    r₉ ≤ (653 / 400 : ℝ) * ε + (137 / 4 : ℝ) * Γ + 30 * k * G := by
  have h := toeplitz_tangent hε (add_nonneg hr₃ hr₁₁) hgram
  linarith

theorem ninth_visible_cap {ε k G r₃ r₅ r₉ r₁₁ : ℝ}
    (hε : 0 ≤ ε) (hr₃ : 0 ≤ r₃) (hr₁₁ : 0 ≤ r₁₁)
    (hgram : (r₉ - r₅) ^ 2 ≤ 2 * ε ^ 2 + ε * (r₃ + r₁₁))
    (h₃ : r₃ ≤ 8 * k * G)
    (h₅ : r₅ ≤ 24 * k * G)
    (h₁₁ : r₁₁ ≤ 120 * k * G) :
    r₉ ≤ (3 / 2 : ℝ) * ε + 56 * k * G := by
  have h := toeplitz_tangent hε (add_nonneg hr₃ hr₁₁) hgram
  linarith

/-- The three affine caps can be combined without choosing a numerical branch. -/
theorem min_three_caps {y a b c : ℝ}
    (ha : y ≤ a) (hb : y ≤ b) (hc : y ≤ c) :
    y ≤ min a (min b c) :=
  le_min ha (le_min hb hc)

/-- The square-root tangent used in the farther range, in polynomial form. -/
theorem farther_tangent {ε w s y v : ℝ}
    (hε : 0 ≤ ε) (hw : 0 ≤ w) (hs : 0 ≤ s) (hsq : s ^ 2 = 2)
    (hgram : (y - v) ^ 2 ≤ 2 * ε * (ε + 64 * w))
    (hv : v ≤ 24 * w) :
    y ≤ s * ε + (24 + 32 * s) * w := by
  have hright : 0 ≤ s * ε + 32 * s * w := by positivity
  have hidentity :
      (s * ε + 32 * s * w) ^ 2 - 2 * ε * (ε + 64 * w) =
        2048 * w ^ 2 := by
    calc
      _ = (s ^ 2 - 2) * (ε + 32 * w) ^ 2 + 2048 * w ^ 2 := by ring
      _ = _ := by rw [hsq]; ring
  have hbound :
      (y - v) ^ 2 ≤ (s * ε + 32 * s * w) ^ 2 := by
    nlinarith [sq_nonneg w]
  have h := le_of_sq_le_sq_right hright hbound
  nlinarith

/--
Finite Parseval relaxation. The entire omitted tail is represented by its
mass and its contribution; no finite-support assumption occurs here.
-/
theorem finite_tail_relaxation {ι : Type*} [Fintype ι]
    (q b w : ι → ℝ) (tailMass tailContribution E c : ℝ)
    (hc : 0 ≤ c)
    (hweights : ∀ i, c ≤ w i)
    (hamplitudes : ∀ i, q i ≤ (b i) ^ 2)
    (henergy : (∑ i, q i) + tailMass ≤ E)
    (htail : tailContribution ≤ c * tailMass) :
    (∑ i, w i * q i) + tailContribution ≤
      c * E + ∑ i, (w i - c) * (b i) ^ 2 := by
  have hcap :
      (∑ i, (w i - c) * q i) ≤ ∑ i, (w i - c) * (b i) ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (hamplitudes i) (sub_nonneg.mpr (hweights i))
  calc
    (∑ i, w i * q i) + tailContribution
        ≤ (∑ i, w i * q i) + c * tailMass := add_le_add le_rfl htail
    _ = c * ((∑ i, q i) + tailMass) + ∑ i, (w i - c) * q i := by
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    _ ≤ c * E + ∑ i, (w i - c) * (b i) ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left henergy hc) hcap

def requiredDeficit (δ₇ lam μ κ ε Γ : ℝ) : ℝ :=
  δ₇ + lam * (Γ - κ * ε) - μ * (Γ - κ * ε) ^ 2

theorem requiredDeficit_difference (δ₇ lam μ κ ε u v : ℝ) :
    requiredDeficit δ₇ lam μ κ ε v - requiredDeficit δ₇ lam μ κ ε u =
      (v - u) * (lam - μ * (u + v - 2 * κ * ε)) := by
  unfold requiredDeficit
  ring

/-- A secant form of the derivative comparison, avoiding differentiation APIs. -/
theorem requiredDeficit_secant_lower {δ₇ lam μ κ ε u v U c : ℝ}
    (hμ : 0 ≤ μ) (huv : u ≤ v) (hvU : v ≤ U)
    (hslope : c ≤ lam - 2 * μ * (U - κ * ε)) :
    c * (v - u) ≤
      requiredDeficit δ₇ lam μ κ ε v - requiredDeficit δ₇ lam μ κ ε u := by
  rw [requiredDeficit_difference]
  have hcoefficient : c ≤ lam - μ * (u + v - 2 * κ * ε) := by
    have hprod : 0 ≤ μ * (2 * U - u - v) :=
      mul_nonneg hμ (by linarith)
    nlinarith
  have h := mul_le_mul_of_nonneg_left hcoefficient (sub_nonneg.mpr huv)
  nlinarith

/--
The balance-point reduction. The hypotheses are monotonicity facts about the
actual scalar envelopes, not a hypothesis asserting the desired conclusion.
-/
theorem balance_gap_upper {D I : ℝ → ℝ} {R l u b x : ℝ}
    (hb : b ∈ Set.Icc l u) (hx : x ∈ Set.Icc l u)
    (hD : MonotoneOn D (Set.Icc l u))
    (hDI : AntitoneOn (fun z => D z - I z) (Set.Icc l u))
    (hbalance : I b = R) :
    D x - max (I x) R ≤ D b - R := by
  by_cases hxb : x ≤ b
  · have hd := hD hx hb hxb
    have hm : R ≤ max (I x) R := le_max_right _ _
    linarith
  · have hbx : b ≤ x := le_of_not_ge hxb
    have hd := hDI hb hx hbx
    have hm : I x ≤ max (I x) R := le_max_left _ _
    change D x - I x ≤ D b - I b at hd
    rw [hbalance] at hd
    linarith

theorem balance_gap_at_balance {D I : ℝ → ℝ} {R b : ℝ}
    (hbalance : I b = R) :
    D b - max (I b) R = D b - R := by
  rw [hbalance, max_self]

/-- Exact cancellation underlying the explicitly affine balance line. -/
theorem balance_square_identity {a S : ℝ} (ha : a ^ 2 * S = 2)
    (β B M : ℝ) :
    (β - (β - a * (B - M))) ^ 2 * S = 2 * (B - M) ^ 2 := by
  calc
    _ = (a ^ 2 * S) * (B - M) ^ 2 := by ring
    _ = _ := by rw [ha]

theorem square_chord (x y t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t) * x + t * y) ^ 2 ≤ (1 - t) * x ^ 2 + t * y ^ 2 := by
  have h : 0 ≤ t * (1 - t) * (x - y) ^ 2 :=
    mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (sq_nonneg _)
  nlinarith

/-- Squaring a nonnegative function preserves an already proved chord bound. -/
theorem square_of_chord {z x y t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hz : 0 ≤ z)
    (hchord : z ≤ (1 - t) * x + t * y) :
    z ^ 2 ≤ (1 - t) * x ^ 2 + t * y ^ 2 :=
  (square_monotone hz hchord).trans (square_chord x y t ht0 ht1)

/-- Finite Jensen inequality for a square, proved by the variance identity. -/
theorem weighted_square_le {ι : Type*} [Fintype ι]
    (w x : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    (∑ i, w i * x i) ^ 2 ≤ ∑ i, w i * (x i) ^ 2 := by
  let m := ∑ i, w i * x i
  have hvariance : 0 ≤ ∑ i, w i * (x i - m) ^ 2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  have hidentity :
      (∑ i, w i * (x i - m) ^ 2) =
        (∑ i, w i * (x i) ^ 2) -
          2 * m * (∑ i, w i * x i) + m ^ 2 * (∑ i, w i) := by
    calc
      _ = ∑ i, (w i * (x i) ^ 2 - 2 * m * (w i * x i) + m ^ 2 * w i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hsum] at hidentity
  dsimp [m] at hidentity hvariance
  nlinarith

/-- A convex combination of strictly negative vertex values is negative. -/
theorem weighted_sum_neg {ι : Type*} [Fintype ι]
    (w f : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (hf : ∀ i, f i < 0) :
    ∑ i, w i * f i < 0 := by
  have hex : ∃ i, 0 < w i := by
    by_contra h
    have hz : ∀ i, w i = 0 := by
      intro i
      have hnot : ¬ 0 < w i := by
        intro hi
        exact h ⟨i, hi⟩
      exact le_antisymm (le_of_not_gt hnot) (hw i)
    simp only [hz, Finset.sum_const_zero] at hsum
    norm_num at hsum
  obtain ⟨j, hj⟩ := hex
  have hnegative : w j * f j < 0 := mul_neg_of_pos_of_neg hj (hf j)
  have hnonpositive : ∀ i, w i * f i ≤ 0 := by
    intro i
    exact mul_nonpos_of_nonneg_of_nonpos (hw i) (le_of_lt (hf i))
  have hsumle : (∑ i, w i * f i) ≤ w j * f j := by
    classical
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    exact add_le_of_nonpos_left (Finset.sum_nonpos fun i _ => hnonpositive i)
  exact lt_of_le_of_lt hsumle hnegative

end Linderholm.Analytic
