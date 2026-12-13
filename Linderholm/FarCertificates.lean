module

public import Mathlib
public import Linderholm.AnalyticBounds

/-!
# Exact far-range certificate

All constants below are exact rational numbers in ℝ. The two endpoint
inequalities are proved by `norm_num`, not by a floating-point computation.
The transfer lemma exposes rational enclosures for π and √2. These enclosures
are then discharged using Mathlib's pi bounds and exact square comparisons.
Only the geometric reduction to this quartic remains a separate obligation.
-/

@[expose] public section

noncomputable section

namespace Linderholm.Far

open Linderholm.Analytic

def pLo : ℝ := 3141592 / 1000000
def pHi : ℝ := 3141593 / 1000000
def sLo : ℝ := 1414213 / 1000000
def sHi : ℝ := 1414214 / 1000000
def c₀ : ℝ := 937981 / 500000
def bLo : ℝ := (1 + sLo) / 2
def bHi : ℝ := (1 + sHi) / 2
def etaHi : ℝ := pHi * (sHi - 1) / 8
def kHi : ℝ := (80 * sHi - 32) / pLo
def baseHi : ℝ := pHi * ((2 + sHi) / 8) / 448 - pLo / 4 + bHi ^ 2 / c₀
def q₂ : ℝ := 11 * pHi / 1344 + etaHi / 160 - 2 * bLo / (160 * sHi * c₀)
def q₄ : ℝ := 1 / (51200 * c₀)
def qg : ℝ := 9 * pHi / 2240
def xUpper (ε : ℝ) : ℝ := 2 / pLo - ε
def innerUpper (ε : ℝ) : ℝ := sHi * ε + (kHi / 160) * xUpper ε ^ 2

def upper (ε : ℝ) : ℝ :=
  baseHi + q₂ * xUpper ε ^ 2 + q₄ * xUpper ε ^ 4 + qg * innerUpper ε ^ 2

def actualBase (p s : ℝ) : ℝ :=
  p * ((2 + s) / 8) / 448 - p / 4 + ((1 + s) / 2) ^ 2 / c₀

def actualQ₂ (p s : ℝ) : ℝ :=
  11 * p / 1344 + (p * (s - 1) / 8) / 160 -
    2 * ((1 + s) / 2) / (160 * s * c₀)

def actualX (p ε : ℝ) : ℝ := 2 / p - ε

def actualInner (p s ε : ℝ) : ℝ :=
  s * ε + (((80 * s - 32) / p) / 160) * actualX p ε ^ 2

/-- The exact polynomial F of the farther-range argument. -/
def actual (p s ε : ℝ) : ℝ :=
  actualBase p s + actualQ₂ p s * actualX p ε ^ 2 +
    q₄ * actualX p ε ^ 4 + (9 * p / 2240) * actualInner p s ε ^ 2

theorem c₀_pos : 0 < c₀ := by norm_num [c₀]
theorem pLo_pos : 0 < pLo := by norm_num [pLo]
theorem pHi_pos : 0 < pHi := by norm_num [pHi]
theorem q₂_gt : (21 / 1000 : ℝ) < q₂ := by
  norm_num [q₂, pHi, etaHi, sHi, bLo, sLo, c₀]
theorem q₂_pos : 0 < q₂ := lt_trans (by norm_num) q₂_gt
theorem q₄_pos : 0 < q₄ := by norm_num [q₄, c₀]
theorem qg_pos : 0 < qg := by norm_num [qg, pHi]
theorem kHi_pos : 0 < kHi := by norm_num [kHi, sHi, pLo]

/-- The first printed rational endpoint upper bound. -/
theorem endpoint_left : upper (1 / 6) < -(102747 / 1000000000 : ℝ) := by
  norm_num [upper, baseHi, q₂, q₄, qg, xUpper, innerUpper,
    pLo, pHi, sLo, sHi, c₀, bLo, bHi, etaHi, kHi]

/-- The second printed rational endpoint upper bound. -/
theorem endpoint_right : upper (2 / 5) < -(332428 / 1000000000 : ℝ) := by
  norm_num [upper, baseHi, q₂, q₄, qg, xUpper, innerUpper,
    pLo, pHi, sLo, sHi, c₀, bLo, bHi, etaHi, kHi]

/-- Convexity is proved by square identities, without a differentiability theorem. -/
theorem upper_chord (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    upper ((1 - t) * (1 / 6) + t * (2 / 5)) ≤
      (1 - t) * upper (1 / 6) + t * upper (2 / 5) := by
  have hkHi : 0 < kHi := kHi_pos
  let ε := (1 - t) * (1 / 6 : ℝ) + t * (2 / 5)
  have hε : 0 ≤ ε := by dsimp [ε]; nlinarith
  have hx :
      xUpper ε = (1 - t) * xUpper (1 / 6) + t * xUpper (2 / 5) := by
    dsimp [xUpper, ε]
    ring
  have hsquare :
      xUpper ε ^ 2 ≤
        (1 - t) * xUpper (1 / 6) ^ 2 + t * xUpper (2 / 5) ^ 2 := by
    rw [hx]
    exact square_chord _ _ _ ht0 ht1
  have hfourth :
      xUpper ε ^ 4 ≤
        (1 - t) * xUpper (1 / 6) ^ 4 + t * xUpper (2 / 5) ^ 4 := by
    have h := square_of_chord ht0 ht1 (sq_nonneg (xUpper ε)) hsquare
    convert h using 1 <;> ring
  have hinner0 : 0 ≤ innerUpper ε := by
    unfold innerUpper
    have hsHi : 0 ≤ sHi := by norm_num [sHi]
    have hkHi : 0 ≤ kHi := le_of_lt kHi_pos
    positivity
  have hinner :
      innerUpper ε ≤
        (1 - t) * innerUpper (1 / 6) + t * innerUpper (2 / 5) := by
    have hscaled := mul_le_mul_of_nonneg_left hsquare
      (show 0 ≤ kHi / 160 by positivity)
    dsimp only [innerUpper]
    dsimp [ε] at hscaled ⊢
    nlinarith
  have hinnerSq := square_of_chord ht0 ht1 hinner0 hinner
  have h₂ := mul_le_mul_of_nonneg_left hsquare (le_of_lt q₂_pos)
  have h₄ := mul_le_mul_of_nonneg_left hfourth (le_of_lt q₄_pos)
  have hg := mul_le_mul_of_nonneg_left hinnerSq (le_of_lt qg_pos)
  change upper ε ≤ _
  unfold upper
  nlinarith

theorem upper_negative {ε : ℝ} (hε : ε ∈ Set.Icc (1 / 6 : ℝ) (2 / 5)) :
    upper ε < 0 := by
  let t := (30 * ε - 5) / 7
  have ht0 : 0 ≤ t := by dsimp [t]; linarith [hε.1]
  have ht1 : t ≤ 1 := by dsimp [t]; linarith [hε.2]
  have hεeq : (1 - t) * (1 / 6 : ℝ) + t * (2 / 5) = ε := by
    dsimp [t]
    ring
  have hc := upper_chord t ht0 ht1
  rw [hεeq] at hc
  have hl : upper (1 / 6) < 0 := lt_trans endpoint_left (by norm_num)
  have hr : upper (2 / 5) < 0 := lt_trans endpoint_right (by norm_num)
  have hm : max (upper (1 / 6)) (upper (2 / 5)) < 0 := max_lt_iff.mpr ⟨hl, hr⟩
  have h₁ := mul_le_mul_of_nonneg_left
    (le_max_left (upper (1 / 6)) (upper (2 / 5))) (sub_nonneg.mpr ht1)
  have h₂ := mul_le_mul_of_nonneg_left
    (le_max_right (upper (1 / 6)) (upper (2 / 5))) ht0
  nlinarith

/--
Outward rational arithmetic for the quartic. The proof makes no use of
special properties of π or √2 beyond the stated intervals.
-/
theorem actual_le_upper {p s ε : ℝ}
    (hp : p ∈ Set.Icc pLo pHi) (hs : s ∈ Set.Icc sLo sHi)
    (hε : ε ∈ Set.Icc (1 / 6 : ℝ) (2 / 5)) :
    actual p s ε ≤ upper ε := by
  have hc₀ : 0 < c₀ := c₀_pos
  have hkHi : 0 < kHi := kHi_pos
  have hp0 : 0 < p := lt_of_lt_of_le pLo_pos hp.1
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num [sLo]) hs.1
  have hs1 : 1 ≤ s := le_trans (by norm_num [sLo]) hs.1
  have hε0 : 0 ≤ ε := le_trans (by norm_num) hε.1
  have hsHi0 : 0 < sHi := by norm_num [sHi]
  have hb0 : 0 ≤ (1 + s) / 2 := by linarith
  have hbLo : bLo ≤ (1 + s) / 2 := by
    dsimp [bLo]
    linarith [hs.1]
  have hbHi : (1 + s) / 2 ≤ bHi := by
    dsimp [bHi]
    linarith [hs.2]
  have he0 : 0 ≤ (2 + s) / 8 := by linarith
  have heHi : (2 + s) / 8 ≤ (2 + sHi) / 8 := by linarith [hs.2]
  have hpe := mul_le_mul hp.2 heHi he0 (le_of_lt pHi_pos)
  have hbSq := square_monotone hb0 hbHi
  have hbArea :
      ((1 + s) / 2) ^ 2 / c₀ ≤ bHi ^ 2 / c₀ :=
    div_le_div_of_nonneg_right hbSq (le_of_lt c₀_pos)
  have hbase : actualBase p s ≤ baseHi := by
    dsimp [actualBase, baseHi]
    linarith [hp.1]

  have hetaProduct : p * (s - 1) ≤ pHi * (sHi - 1) :=
    mul_le_mul hp.2 (sub_le_sub_right hs.2 1)
      (sub_nonneg.mpr hs1) (le_of_lt pHi_pos)
  have heta : p * (s - 1) / 8 ≤ etaHi := by
    dsimp [etaHi]
    linarith
  have hden : 0 < 160 * s * c₀ := by positivity
  have hdenHi : 0 < 160 * sHi * c₀ := by positivity
  have hdenle : 160 * s * c₀ ≤ 160 * sHi * c₀ := by
    have h := mul_le_mul_of_nonneg_right hs.2
      (show 0 ≤ 160 * c₀ by positivity)
    nlinarith
  have hfrac :
      2 * bLo / (160 * sHi * c₀) ≤
        2 * ((1 + s) / 2) / (160 * s * c₀) := by
    apply (div_le_div_iff₀ hdenHi hden).2
    have h₁ := mul_le_mul_of_nonneg_right
      (show 2 * bLo ≤ 2 * ((1 + s) / 2) by linarith)
      (le_of_lt hden)
    have h₂ := mul_le_mul_of_nonneg_left hdenle
      (show 0 ≤ 2 * ((1 + s) / 2) by positivity)
    exact le_trans h₁ h₂
  have hq₂ : actualQ₂ p s ≤ q₂ := by
    dsimp [actualQ₂, q₂]
    linarith [hp.2]

  have hrecLo : 2 / p ≤ 2 / pLo := by
    apply (div_le_div_iff₀ hp0 pLo_pos).2
    nlinarith [hp.1]
  have hrecHi : 2 / pHi ≤ 2 / p := by
    apply (div_le_div_iff₀ pHi_pos hp0).2
    nlinarith [hp.2]
  have hx0 : 0 ≤ actualX p ε := by
    have hnum : (2 / 5 : ℝ) ≤ 2 / pHi := by norm_num [pHi]
    dsimp [actualX]
    linarith [hε.2]
  have hxle : actualX p ε ≤ xUpper ε := by
    dsimp [actualX, xUpper]
    linarith
  have hxSq := square_monotone hx0 hxle
  have hxFourth : actualX p ε ^ 4 ≤ xUpper ε ^ 4 := by
    have h := square_monotone (sq_nonneg (actualX p ε)) hxSq
    convert h using 1 <;> ring
  have hnum0 : 0 ≤ 80 * s - 32 := by linarith
  have hnumHi0 : 0 ≤ 80 * sHi - 32 := by norm_num [sHi]
  have hk0 : 0 ≤ (80 * s - 32) / p := div_nonneg hnum0 (le_of_lt hp0)
  have hkle : (80 * s - 32) / p ≤ kHi := by
    unfold kHi
    apply (div_le_div_iff₀ hp0 pLo_pos).2
    exact mul_le_mul (by linarith [hs.2]) hp.1
      (le_of_lt pLo_pos) hnumHi0
  have hinner0 : 0 ≤ actualInner p s ε := by
    unfold actualInner
    positivity
  have hinnerle : actualInner p s ε ≤ innerUpper ε := by
    have h₁ := mul_le_mul_of_nonneg_right hs.2 hε0
    have h₂ := mul_le_mul
      (show ((80 * s - 32) / p) / 160 ≤ kHi / 160 by linarith)
      hxSq (sq_nonneg (actualX p ε))
      (show 0 ≤ kHi / 160 by positivity)
    dsimp only [actualInner, innerUpper]
    linarith
  have hinnerSq := square_monotone hinner0 hinnerle
  have hterm₂ : actualQ₂ p s * actualX p ε ^ 2 ≤ q₂ * xUpper ε ^ 2 := by
    exact mul_le_mul hq₂ hxSq (sq_nonneg _) (le_of_lt q₂_pos)
  have hterm₄ := mul_le_mul_of_nonneg_left hxFourth (le_of_lt q₄_pos)
  have htermg :
      (9 * p / 2240) * actualInner p s ε ^ 2 ≤ qg * innerUpper ε ^ 2 := by
    have hqg : 9 * p / 2240 ≤ qg := by
      dsimp [qg]
      linarith [hp.2]
    exact mul_le_mul hqg hinnerSq (sq_nonneg _) (le_of_lt qg_pos)
  unfold actual upper
  linarith

/-- The complete quartic exclusion on the entire farther interval. -/
theorem actual_negative {p s ε : ℝ}
    (hp : p ∈ Set.Icc pLo pHi) (hs : s ∈ Set.Icc sLo sHi)
    (hε : ε ∈ Set.Icc (1 / 6 : ℝ) (2 / 5)) :
    actual p s ε < 0 :=
  lt_of_le_of_lt (actual_le_upper hp hs hε) (upper_negative hε)


theorem pi_enclosure : Real.pi ∈ Set.Icc pLo pHi := by
  constructor
  · dsimp [pLo]
    linarith [Real.pi_gt_d6]
  · dsimp [pHi]
    linarith [Real.pi_lt_d6]

theorem sqrt_two_enclosure : Real.sqrt 2 ∈ Set.Icc sLo sHi := by
  have hsq : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  constructor
  · apply le_of_sq_le_sq_right (Real.sqrt_nonneg 2)
    dsimp [sLo]
    nlinarith
  · apply le_of_sq_le_sq_right (show 0 ≤ sHi by norm_num [sHi])
    dsimp [sHi]
    nlinarith

/-- Unconditional far-range quartic negativity for the actual constants. -/
theorem pi_sqrt_two_negative {ε : ℝ}
    (hε : ε ∈ Set.Icc (1 / 6 : ℝ) (2 / 5)) :
    actual Real.pi (Real.sqrt 2) ε < 0 :=
  actual_negative pi_enclosure sqrt_two_enclosure hε

end Linderholm.Far
