module

public import Mathlib
public import Linderholm.AnalyticBounds
public import Linderholm.RationalChecks

/-!
# Near-range finite-domain mechanics

The positive-square representation below proves separate
convexity and propagates the twelve exact rational endpoint comparisons to
four entire rectangles. Exact cap-switch identities identify the active
Fourier-amplitude branches. No sampled interior parameter values are used.

The final theorem handles the true deficit parameters through explicit
constant enclosures. The geometric/Fourier energy bound and those constant
enclosures remain separate obligations. The rational expression is used as
a deficit majorant only where the sign of its linear term permits it.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace Linderholm.Near

open Linderholm.Analytic

/-- An affine function in each of its variables separately. -/
structure BiAffine where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

namespace BiAffine

def eval (f : BiAffine) (x y : ℝ) : ℝ :=
  f.a + f.b * x + f.c * y + f.d * x * y

theorem left_chord (f : BiAffine) (x₀ x₁ y t : ℝ) :
    f.eval ((1 - t) * x₀ + t * x₁) y =
      (1 - t) * f.eval x₀ y + t * f.eval x₁ y := by
  unfold eval
  ring

theorem right_chord (f : BiAffine) (x y₀ y₁ t : ℝ) :
    f.eval x ((1 - t) * y₀ + t * y₁) =
      (1 - t) * f.eval x y₀ + t * f.eval x y₁ := by
  unfold eval
  ring

end BiAffine

def SeparatelyConvex (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ x₀ x₁ y t, 0 ≤ t → t ≤ 1 →
    f ((1 - t) * x₀ + t * x₁) y ≤ (1 - t) * f x₀ y + t * f x₁ y) ∧
  (∀ x y₀ y₁ t, 0 ≤ t → t ≤ 1 →
    f x ((1 - t) * y₀ + t * y₁) ≤ (1 - t) * f x y₀ + t * f x y₁)

def squareEnvelope {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (A : ι → BiAffine) (L : BiAffine) (x y : ℝ) : ℝ :=
  L.eval x y + ∑ i ∈ s, w i * (A i).eval x y ^ 2

theorem squareEnvelope_separatelyConvex {ι : Type*}
    (s : Finset ι) (w : ι → ℝ) (A : ι → BiAffine) (L : BiAffine)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    SeparatelyConvex (squareEnvelope s w A L) := by
  constructor
  · intro x₀ x₁ y t ht0 ht1
    have hsum :
        (∑ i ∈ s, w i * (A i).eval ((1 - t) * x₀ + t * x₁) y ^ 2) ≤
          ∑ i ∈ s, w i * ((1 - t) * (A i).eval x₀ y ^ 2 +
            t * (A i).eval x₁ y ^ 2) := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (hw i hi)
      rw [BiAffine.left_chord]
      exact square_chord _ _ _ ht0 ht1
    have hexpand :
        (∑ i ∈ s, w i * ((1 - t) * (A i).eval x₀ y ^ 2 +
            t * (A i).eval x₁ y ^ 2)) =
          (1 - t) * (∑ i ∈ s, w i * (A i).eval x₀ y ^ 2) +
            t * (∑ i ∈ s, w i * (A i).eval x₁ y ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hexpand] at hsum
    unfold squareEnvelope
    rw [BiAffine.left_chord]
    nlinarith
  · intro x y₀ y₁ t ht0 ht1
    have hsum :
        (∑ i ∈ s, w i * (A i).eval x ((1 - t) * y₀ + t * y₁) ^ 2) ≤
          ∑ i ∈ s, w i * ((1 - t) * (A i).eval x y₀ ^ 2 +
            t * (A i).eval x y₁ ^ 2) := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (hw i hi)
      rw [BiAffine.right_chord]
      exact square_chord _ _ _ ht0 ht1
    have hexpand :
        (∑ i ∈ s, w i * ((1 - t) * (A i).eval x y₀ ^ 2 +
            t * (A i).eval x y₁ ^ 2)) =
          (1 - t) * (∑ i ∈ s, w i * (A i).eval x y₀ ^ 2) +
            t * (∑ i ∈ s, w i * (A i).eval x y₁ ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hexpand] at hsum
    unfold squareEnvelope
    rw [BiAffine.right_chord]
    nlinarith

theorem interval_max_of_chords {f : ℝ → ℝ} {a b x : ℝ}
    (hx : x ∈ Set.Icc a b)
    (hc : ∀ t, 0 ≤ t → t ≤ 1 →
      f ((1 - t) * a + t * b) ≤ (1 - t) * f a + t * f b) :
    f x ≤ max (f a) (f b) := by
  by_cases hab : a = b
  · have hxa : x = a := by linarith [hx.1, hx.2]
    subst b
    subst x
    simp
  have hablt : a < b := by
    by_contra h
    have hba : b ≤ a := le_of_not_gt h
    exact hab (le_antisymm (le_trans hx.1 hx.2) hba)
  let t := (x - a) / (b - a)
  have hden : 0 < b - a := sub_pos.mpr hablt
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hden.le
  have ht1 : t ≤ 1 := by
    apply (div_le_iff₀ hden).2
    linarith [hx.2]
  have hrep : (1 - t) * a + t * b = x := by
    dsimp [t]
    field_simp [ne_of_gt hden]
    ring
  have h := hc t ht0 ht1
  rw [hrep] at h
  have h₀ := mul_le_mul_of_nonneg_left (le_max_left (f a) (f b))
    (sub_nonneg.mpr ht1)
  have h₁ := mul_le_mul_of_nonneg_left (le_max_right (f a) (f b)) ht0
  nlinarith

/-- The four-corner bound for a separately convex function, including degenerate boxes. -/
theorem rectangle_max {f : ℝ → ℝ → ℝ}
    (hf : SeparatelyConvex f) {a b c d x y : ℝ}
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc c d) :
    f x y ≤ max (max (f a c) (f a d)) (max (f b c) (f b d)) := by
  have hxmax := interval_max_of_chords (f := fun s => f s y) hx
    (fun t ht0 ht1 => hf.1 a b y t ht0 ht1)
  have ha := interval_max_of_chords (f := f a) hy
    (fun t ht0 ht1 => hf.2 a c d t ht0 ht1)
  have hb := interval_max_of_chords (f := f b) hy
    (fun t ht0 ht1 => hf.2 b c d t ht0 ht1)
  exact hxmax.trans (max_le_max ha hb)

theorem rectangle_negative {f : ℝ → ℝ → ℝ}
    (hf : SeparatelyConvex f) {a b c d x y : ℝ}
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc c d)
    (hac : f a c < 0) (had : f a d < 0)
    (hbc : f b c < 0) (hbd : f b d < 0) :
    f x y < 0 := by
  apply lt_of_le_of_lt (rectangle_max hf hx hy)
  exact max_lt_iff.mpr ⟨max_lt_iff.mpr ⟨hac, had⟩,
    max_lt_iff.mpr ⟨hbc, hbd⟩⟩

def t₉ : ℝ := 23 / 6725
def t₁₁ : ℝ := 19 / 4340

theorem switch_order : 0 < t₉ ∧ t₉ < t₁₁ := by
  norm_num [t₉, t₁₁]

theorem ninth_direct {ε t : ℝ} (hε : 0 ≤ ε) (ht : t ≤ t₉) :
    min (3 * ε / 25 + 31 * ε * t + 2 * ε)
      (6 * ε / 5 + 300 * ε * t) = 6 * ε / 5 + 300 * ε * t := by
  apply min_eq_right
  have hc : 269 * t ≤ 23 / 25 := by dsimp [t₉] at ht; linarith
  have hp := mul_le_mul_of_nonneg_left hc hε
  nlinarith

theorem ninth_alias {ε t : ℝ} (hε : 0 ≤ ε) (ht : t₉ ≤ t) :
    min (3 * ε / 25 + 31 * ε * t + 2 * ε)
      (6 * ε / 5 + 300 * ε * t) = 3 * ε / 25 + 31 * ε * t + 2 * ε := by
  apply min_eq_left
  have hc : 23 / 25 ≤ 269 * t := by dsimp [t₉] at ht; linarith
  have hp := mul_le_mul_of_nonneg_left hc hε
  nlinarith

theorem eleventh_direct {ε t : ℝ} (hε : 0 ≤ ε) (ht : t ≤ t₁₁) :
    min (ε / 20 + 13 * ε * t + 2 * ε)
      (11 * ε / 10 + 230 * ε * t) = 11 * ε / 10 + 230 * ε * t := by
  apply min_eq_right
  have hc : 217 * t ≤ 19 / 20 := by dsimp [t₁₁] at ht; linarith
  have hp := mul_le_mul_of_nonneg_left hc hε
  nlinarith

theorem eleventh_alias {ε t : ℝ} (hε : 0 ≤ ε) (ht : t₁₁ ≤ t) :
    min (ε / 20 + 13 * ε * t + 2 * ε)
      (11 * ε / 10 + 230 * ε * t) = ε / 20 + 13 * ε * t + 2 * ε := by
  apply min_eq_left
  have hc : 19 / 20 ≤ 217 * t := by dsimp [t₁₁] at ht; linarith
  have hp := mul_le_mul_of_nonneg_left hc hε
  nlinarith

def piLower : ℝ := Certificate.nearPiLower
def piUpper : ℝ := Certificate.nearPiUpper
def amplitudeUpper : ℝ := Certificate.nearMUpper
def areaUpper : ℝ := Certificate.nearAreaUpper
def numeratorLower : ℝ := Certificate.nearHLower
def kappaUpper : ℝ := Certificate.nearKappaUpper

/-- The two low-slope branches; the ninth cap switches between them. -/
def amplitudeForm (branch : Fin 2) (n : ℕ) : BiAffine :=
  match n with
  | 3 => ⟨0, 1 / 20, 0, 13⟩
  | 5 => ⟨0, 3 / 25, 0, 31⟩
  | 7 => ⟨amplitudeUpper, -1, 0, 0⟩
  | 9 => if branch = 0 then ⟨0, 6 / 5, 0, 300⟩ else ⟨0, 53 / 25, 0, 31⟩
  | 11 => ⟨0, 11 / 10, 0, 230⟩
  | 13 => ⟨0, 2, 0, 0⟩
  | 15 => ⟨0, 2, 0, 0⟩
  | 17 => ⟨0, 41 / 20, 0, 13⟩
  | 19 => ⟨0, 53 / 25, 0, 31⟩
  | 21 => ⟨amplitudeUpper / 3, 1, 0, 0⟩
  | 23 => ⟨0, 103 / 25, 0, 31⟩
  | 25 => ⟨0, 81 / 20, 0, 13⟩
  | 27 => ⟨0, 4, 0, 0⟩
  | 29 => ⟨0, 4, 0, 0⟩
  | 31 => ⟨0, 81 / 20, 0, 13⟩
  | 33 => ⟨0, 103 / 25, 0, 31⟩
  | 35 => ⟨amplitudeUpper / 5, 3, 0, 0⟩
  | _ => ⟨0, 0, 0, 0⟩

def squareWeight (N j : ℕ) : ℝ :=
  if j = 0 then areaUpper / numeratorLower ^ 2 else
    (piUpper / 2) * (1 / ((2 * (j : ℝ) + 1) ^ 2 - 1) - 1 / ((N : ℝ) ^ 2 - 1))

def squareForm (branch : Fin 2) (j : ℕ) : BiAffine :=
  if j = 0 then ⟨0, kappaUpper, 0, -1⟩ else amplitudeForm branch (2 * j + 1)

def affinePart (N : ℕ) : BiAffine :=
  ⟨piUpper / (4 * ((N : ℝ) ^ 2 - 1)) - piLower / 4 + areaUpper,
    (2 * areaUpper / numeratorLower) * kappaUpper, 0, -(2 * areaUpper / numeratorLower)⟩

def branchUpper (N : ℕ) (branch : Fin 2) : ℝ → ℝ → ℝ :=
  squareEnvelope (Finset.range ((N - 3) / 2 + 1))
    (squareWeight N) (squareForm branch) (affinePart N)

theorem squareWeight_nonnegative {N : ℕ} (hN : N = 21 ∨ N = 37)
    (j : ℕ) (hj : j ∈ Finset.range ((N - 3) / 2 + 1)) :
    0 ≤ squareWeight N j := by
  rcases hN with rfl | rfl
  · simp only [Finset.mem_range] at hj
    norm_num at hj
    interval_cases j <;>
      norm_num [squareWeight, piUpper, areaUpper, numeratorLower, Certificate.nearPiUpper,
        Certificate.nearAreaUpper, Certificate.nearHLower]
  · simp only [Finset.mem_range] at hj
    norm_num at hj
    interval_cases j <;>
      norm_num [squareWeight, piUpper, areaUpper, numeratorLower, Certificate.nearPiUpper,
        Certificate.nearAreaUpper, Certificate.nearHLower]

theorem branchUpper_separatelyConvex {N : ℕ} (hN : N = 21 ∨ N = 37)
    (branch : Fin 2) :
    SeparatelyConvex (branchUpper N branch) :=
  squareEnvelope_separatelyConvex _ _ _ _ (squareWeight_nonnegative hN)

def stripEnd (branch side : Fin 2) : ℝ :=
  ![![0, t₉], ![t₉, t₁₁]] branch side

def stripColumn (branch side : Fin 2) : Fin 3 :=
  ⟨branch.val + side.val, by omega⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
/-- Equality with the already certified rational substitutions. -/
theorem branch_endpoint_identity (row : Fin 4) (branch side : Fin 2) :
    branchUpper (Certificate.nearCutoff row) branch
      (Certificate.nearEpsilon row) (stripEnd branch side) =
      (Certificate.nearRationalUpper (Certificate.nearCutoff row)
        (Certificate.nearEpsilon row)
        (Certificate.nearSlope (stripColumn branch side)) : ℝ) := by
  fin_cases row <;> fin_cases branch <;> fin_cases side <;>
    norm_num [branchUpper, squareEnvelope, squareWeight, squareForm,
      affinePart, amplitudeForm, BiAffine.eval, stripEnd, stripColumn,
      t₉, t₁₁, piLower, piUpper, amplitudeUpper, areaUpper, numeratorLower, kappaUpper,
      Certificate.nearCutoff, Certificate.nearEpsilon, Certificate.nearSlope,
      Certificate.nearRationalUpper, Certificate.nearAmplitude,
      Certificate.nearPiLower, Certificate.nearPiUpper, Certificate.nearMUpper,
      Certificate.nearAreaUpper, Certificate.nearHLower, Certificate.nearKappaUpper,
      Finset.sum_range_succ]

theorem branch_endpoint_negative (row : Fin 4) (branch side : Fin 2) :
    branchUpper (Certificate.nearCutoff row) branch
      (Certificate.nearEpsilon row) (stripEnd branch side) < 0 := by
  rw [branch_endpoint_identity]
  exact_mod_cast Certificate.near_rational_exclusions row (stripColumn branch side)

def boxCutoff : Fin 2 → ℕ := ![37, 21]
def boxEnd : Fin 2 → Fin 2 → ℝ := ![![1 / 160, 1 / 20], ![1 / 20, 3 / 40]]

def boxRow (box side : Fin 2) : Fin 4 :=
  ⟨2 * box.val + side.val, by omega⟩

theorem box_endpoint_negative (box branch εside tside : Fin 2) :
    branchUpper (boxCutoff box) branch
      (boxEnd box εside) (stripEnd branch tside) < 0 := by
  have h := branch_endpoint_negative (boxRow box εside) branch tside
  fin_cases box <;> fin_cases εside <;>
    simpa [boxCutoff, boxEnd, boxRow,
      Certificate.nearCutoff, Certificate.nearEpsilon] using h

/-- All four rectangles are covered by the twelve endpoint comparisons. -/
theorem branch_rectangle_negative (box branch : Fin 2) {ε t : ℝ}
    (hε : ε ∈ Set.Icc (boxEnd box 0) (boxEnd box 1))
    (ht : t ∈ Set.Icc (stripEnd branch 0) (stripEnd branch 1)) :
    branchUpper (boxCutoff box) branch ε t < 0 := by
  have hN : boxCutoff box = 21 ∨ boxCutoff box = 37 := by
    fin_cases box <;> norm_num [boxCutoff]
  exact rectangle_negative (branchUpper_separatelyConvex hN branch) hε ht
    (box_endpoint_negative box branch 0 0) (box_endpoint_negative box branch 0 1)
    (box_endpoint_negative box branch 1 0) (box_endpoint_negative box branch 1 1)


/-- Real-variable version of the rational endpoint function. -/
def realAmplitude (n : ℕ) (ε t : ℝ) : ℝ :=
  let b3 := ε / 20 + 13 * ε * t
  let b5 := 3 * ε / 25 + 31 * ε * t
  match n with
  | 3 => b3
  | 5 => b5
  | 7 => amplitudeUpper - ε
  | 9 => min (b5 + 2 * ε) (6 * ε / 5 + 300 * ε * t)
  | 11 => min (b3 + 2 * ε) (11 * ε / 10 + 230 * ε * t)
  | 13 => 2 * ε
  | 15 => 2 * ε
  | 17 => b3 + 2 * ε
  | 19 => b5 + 2 * ε
  | 21 => amplitudeUpper / 3 + ε
  | 23 => b5 + 4 * ε
  | 25 => b3 + 4 * ε
  | 27 => 4 * ε
  | 29 => 4 * ε
  | 31 => b3 + 4 * ε
  | 33 => b5 + 4 * ε
  | 35 => amplitudeUpper / 5 + 3 * ε
  | _ => 0

def realUpper (N : ℕ) (ε t : ℝ) : ℝ :=
  piUpper / (4 * ((N : ℝ) ^ 2 - 1)) +
    (piUpper / 2) *
      (∑ j ∈ Finset.range ((N - 3) / 2),
        (1 / ((2 * (j : ℝ) + 3) ^ 2 - 1) -
          1 / ((N : ℝ) ^ 2 - 1)) *
          realAmplitude (2 * j + 3) ε t ^ 2) -
    piLower / 4 + areaUpper +
    (2 * areaUpper / numeratorLower) * ε * (kappaUpper - t) +
    (areaUpper / numeratorLower ^ 2) * ε ^ 2 * (kappaUpper - t) ^ 2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem branch_matches_realUpper {N : ℕ} (hN : N = 21 ∨ N = 37)
    (branch : Fin 2) {ε t : ℝ} (hε : 0 ≤ ε)
    (ht : t ∈ Set.Icc (stripEnd branch 0) (stripEnd branch 1)) :
    branchUpper N branch ε t = realUpper N ε t := by
  fin_cases branch
  · change t ∈ Set.Icc 0 t₉ at ht
    have h9 := ninth_direct hε ht.2
    have h11 := eleventh_direct hε (le_trans ht.2 switch_order.2.le)
    rcases hN with rfl | rfl <;>
      norm_num [branchUpper, squareEnvelope, squareWeight, squareForm,
        affinePart, amplitudeForm, BiAffine.eval, realUpper, realAmplitude,
        Finset.sum_range_succ, h9, h11] <;> ring
  · change t ∈ Set.Icc t₉ t₁₁ at ht
    have h9 := ninth_alias hε ht.1
    have h11 := eleventh_direct hε ht.2
    rcases hN with rfl | rfl <;>
      norm_num [branchUpper, squareEnvelope, squareWeight, squareForm,
        affinePart, amplitudeForm, BiAffine.eval, realUpper, realAmplitude,
        Finset.sum_range_succ, h9, h11] <;> ring

/-- The original min-cap majorant is negative on either ε band below t₁₁. -/
theorem real_rectangle_negative (box : Fin 2) {ε t : ℝ}
    (hε : ε ∈ Set.Icc (boxEnd box 0) (boxEnd box 1))
    (ht : t ∈ Set.Icc 0 t₁₁) :
    realUpper (boxCutoff box) ε t < 0 := by
  have hN : boxCutoff box = 21 ∨ boxCutoff box = 37 := by
    fin_cases box <;> norm_num [boxCutoff]
  have hε0 : 0 ≤ ε := by
    have hbottom : 0 ≤ boxEnd box 0 := by fin_cases box <;> norm_num [boxEnd]
    exact le_trans hbottom hε.1
  by_cases ht9 : t ≤ t₉
  · have hs : t ∈ Set.Icc (stripEnd 0 0) (stripEnd 0 1) := by
      change 0 ≤ t ∧ t ≤ t₉
      exact ⟨ht.1, ht9⟩
    rw [← branch_matches_realUpper hN 0 hε0 hs]
    exact branch_rectangle_negative box 0 hε hs
  · have hs : t ∈ Set.Icc (stripEnd 1 0) (stripEnd 1 1) := by
      change t₉ ≤ t ∧ t ≤ t₁₁
      exact ⟨le_of_lt (lt_of_not_ge ht9), ht.2⟩
    rw [← branch_matches_realUpper hN 1 hε0 hs]
    exact branch_rectangle_negative box 1 hε hs

def cutoffAt (ε : ℝ) : ℕ := if ε ≤ 1 / 20 then 37 else 21

/-- All real ε and t in the near low-slope domain, not merely rational endpoints. -/
theorem near_low_slope_negative {ε t : ℝ}
    (hε : ε ∈ Set.Icc (1 / 160 : ℝ) (3 / 40))
    (ht : t ∈ Set.Icc 0 t₁₁) :
    realUpper (cutoffAt ε) ε t < 0 := by
  by_cases hsplit : ε ≤ 1 / 20
  · rw [cutoffAt, if_pos hsplit]
    have hbox : ε ∈ Set.Icc (boxEnd 0 0) (boxEnd 0 1) := by
      change 1 / 160 ≤ ε ∧ ε ≤ 1 / 20
      exact ⟨hε.1, hsplit⟩
    simpa [boxCutoff] using real_rectangle_negative 0 hbox ht
  · rw [cutoffAt, if_neg hsplit]
    have hbox : ε ∈ Set.Icc (boxEnd 1 0) (boxEnd 1 1) := by
      change 1 / 20 ≤ ε ∧ ε ≤ 3 / 40
      exact ⟨le_of_lt (lt_of_not_ge hsplit), hε.2⟩
    simpa [boxCutoff] using real_rectangle_negative 1 hbox ht

/-! ## High-Γ secant mechanism -/

/--
For a positive weighted sum of squared affine amplitudes, the slope on a
segment is at most the derivative at the upper amplitude envelope. This is
the algebraic replacement for differentiation in the high-Γ branch.
-/
theorem weighted_square_secant_upper {ι : Type*}
    (s : Finset ι) (w a b : ι → ℝ) {u v U : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hbu : ∀ i ∈ s, 0 ≤ b i)
    (huv : u ≤ v) (hvU : v ≤ U) :
    (∑ i ∈ s, w i * ((a i + b i * v) ^ 2 - (a i + b i * u) ^ 2)) ≤
      (v - u) * (∑ i ∈ s, 2 * w i * b i * (a i + b i * U)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hgap : 0 ≤ U - v + (U - u) := by linarith
  have hp : 0 ≤ w i * (b i) ^ 2 * (v - u) * (U - v + (U - u)) := by
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (hw i hi) (sq_nonneg _)) (sub_nonneg.mpr huv))
      hgap
  nlinarith

/--
Combine an upper secant for the energy with the lower secant for the required
deficit. This closes every point beyond a certified boundary once the two
explicit rational slope bounds are instantiated.
-/
theorem gap_strictly_decreases {D : ℝ → ℝ}
    {δ₇ lam μ κ ε u v U d c : ℝ}
    (hμ : 0 ≤ μ) (huv : u < v) (hvU : v ≤ U)
    (hD : D v - D u ≤ d * (v - u))
    (hL : c ≤ lam - 2 * μ * (U - κ * ε))
    (hdc : d < c) :
    D v - requiredDeficit δ₇ lam μ κ ε v <
      D u - requiredDeficit δ₇ lam μ κ ε u := by
  have hrequired := requiredDeficit_secant_lower (δ₇ := δ₇) hμ huv.le hvU hL
  have hslope : d * (v - u) < c * (v - u) :=
    mul_lt_mul_of_pos_right hdc (sub_pos.mpr huv)
  linarith

theorem high_branch_negative_from_boundary {D : ℝ → ℝ}
    {δ₇ lam μ κ ε u v U d c : ℝ}
    (hμ : 0 ≤ μ) (huv : u ≤ v) (hvU : v ≤ U)
    (hD : D v - D u ≤ d * (v - u))
    (hL : c ≤ lam - 2 * μ * (U - κ * ε))
    (hdc : d < c)
    (hboundary : D u - requiredDeficit δ₇ lam μ κ ε u < 0) :
    D v - requiredDeficit δ₇ lam μ κ ε v < 0 := by
  rcases eq_or_lt_of_le huv with h | h
  · subst v
    exact hboundary
  · exact lt_trans (gap_strictly_decreases hμ h hvU hD hL hdc) hboundary

/-! ## Instantiating the high-Γ branch -/

def highForm (n : ℕ) : BiAffine :=
  if n = 11 then ⟨0, 41 / 20, 13, 0⟩ else
    let f := amplitudeForm 1 n
    ⟨f.a, f.b, f.d, 0⟩

def highIntercept (n : ℕ) (ε : ℝ) : ℝ :=
  (highForm n).a + (highForm n).b * ε

def energyWeight (N j : ℕ) : ℝ := squareWeight N (j + 1)

def highEnergy (N : ℕ) (ε Γ : ℝ) : ℝ :=
  piUpper / (4 * ((N : ℝ) ^ 2 - 1)) +
    ∑ j ∈ Finset.range ((N - 3) / 2),
      energyWeight N j *
        (highIntercept (2 * j + 3) ε + (highForm (2 * j + 3)).c * Γ) ^ 2

def highDerivative (N : ℕ) (ε Γ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range ((N - 3) / 2),
    2 * energyWeight N j * (highForm (2 * j + 3)).c *
      (highIntercept (2 * j + 3) ε + (highForm (2 * j + 3)).c * Γ)

def lambdaRational : ℝ := 2 * areaUpper / numeratorLower
def μᵣ : ℝ := areaUpper / numeratorLower ^ 2
def δᵣ : ℝ := piLower / 4 - areaUpper
def gammaCap (ε : ℝ) : ℝ := 657 / 250000 + kappaUpper * ε

def highGap (N : ℕ) (ε Γ : ℝ) : ℝ :=
  highEnergy N ε Γ - requiredDeficit δᵣ lambdaRational μᵣ kappaUpper ε Γ

theorem energyWeight_nonnegative {N : ℕ} (hN : N = 21 ∨ N = 37)
    (j : ℕ) (hj : j ∈ Finset.range ((N - 3) / 2)) :
    0 ≤ energyWeight N j := by
  apply squareWeight_nonnegative hN
  simp only [Finset.mem_range] at hj ⊢
  omega

theorem high_coefficients_nonnegative {N : ℕ} (hN : N = 21 ∨ N = 37)
    (j : ℕ) (hj : j ∈ Finset.range ((N - 3) / 2)) :
    0 ≤ (highForm (2 * j + 3)).c ∧
      0 ≤ (highForm (2 * j + 3)).c * (highForm (2 * j + 3)).b := by
  rcases hN with rfl | rfl
  · simp only [Finset.mem_range] at hj
    norm_num at hj
    interval_cases j <;> norm_num [highForm, amplitudeForm]
  · simp only [Finset.mem_range] at hj
    norm_num at hj
    interval_cases j <;> norm_num [highForm, amplitudeForm]

theorem highDerivative_mono {N : ℕ} (hN : N = 21 ∨ N = 37)
    {ε E Γ U : ℝ} (hε : ε ≤ E) (hΓ : Γ ≤ U) :
    highDerivative N ε Γ ≤ highDerivative N E U := by
  unfold highDerivative
  apply Finset.sum_le_sum
  intro j hj
  have hw := energyWeight_nonnegative hN j hj
  have hcoeff := (high_coefficients_nonnegative hN j hj).2
  have he := mul_nonneg hcoeff (sub_nonneg.mpr hε)
  have hg := mul_nonneg (sq_nonneg (highForm (2 * j + 3)).c)
    (sub_nonneg.mpr hΓ)
  have hp := mul_nonneg hw (add_nonneg he hg)
  dsimp only [highIntercept]
  nlinarith

theorem gammaCap_monotone : Monotone gammaCap := by
  intro ε E hε
  have hk : 0 ≤ kappaUpper := by
    norm_num [kappaUpper, Certificate.nearKappaUpper, Certificate.nearPiUpper]
  have h := mul_le_mul_of_nonneg_left hε hk
  dsimp [gammaCap]
  linarith

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem high_derivative_endpoint (box : Fin 2) :
    highDerivative (boxCutoff box) (boxEnd box 1) (gammaCap (boxEnd box 1)) <
      (23 / 20 : ℝ) := by
  fin_cases box <;>
    norm_num [boxCutoff, boxEnd, highDerivative, highIntercept, highForm,
      amplitudeForm, energyWeight, squareWeight, gammaCap,
      piUpper, amplitudeUpper, areaUpper, numeratorLower, kappaUpper, Certificate.nearPiUpper, Certificate.nearMUpper,
      Certificate.nearAreaUpper, Certificate.nearHLower, Certificate.nearKappaUpper,
      Finset.sum_range_succ]

theorem highDerivative_bound (box : Fin 2) {ε Γ : ℝ}
    (hε : ε ≤ boxEnd box 1) (hΓ : Γ ≤ gammaCap ε) :
    highDerivative (boxCutoff box) ε Γ ≤ (23 / 20 : ℝ) := by
  have hN : boxCutoff box = 21 ∨ boxCutoff box = 37 := by
    fin_cases box <;> norm_num [boxCutoff]
  exact le_trans (highDerivative_mono hN hε (hΓ.trans (gammaCap_monotone hε)))
    (high_derivative_endpoint box).le

theorem highEnergy_secant {N : ℕ} (hN : N = 21 ∨ N = 37)
    (ε : ℝ) {u v U : ℝ} (huv : u ≤ v) (hvU : v ≤ U) :
    highEnergy N ε v - highEnergy N ε u ≤
      (v - u) * highDerivative N ε U := by
  have h := weighted_square_secant_upper (Finset.range ((N - 3) / 2))
    (energyWeight N) (fun j => highIntercept (2 * j + 3) ε)
    (fun j => (highForm (2 * j + 3)).c)
    (energyWeight_nonnegative hN)
    (fun j hj => (high_coefficients_nonnegative hN j hj).1) huv hvU
  have hidentity :
      highEnergy N ε v - highEnergy N ε u =
        ∑ j ∈ Finset.range ((N - 3) / 2), energyWeight N j *
          ((highIntercept (2 * j + 3) ε + (highForm (2 * j + 3)).c * v) ^ 2 -
            (highIntercept (2 * j + 3) ε + (highForm (2 * j + 3)).c * u) ^ 2) := by
    simp only [highEnergy, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hidentity]
  exact h

theorem rational_required_slope (ε : ℝ) :
    (32 / 25 : ℝ) ≤ lambdaRational - 2 * μᵣ * (gammaCap ε - kappaUpper * ε) := by
  have hcancel : gammaCap ε - kappaUpper * ε = (657 / 250000 : ℝ) := by
    unfold gammaCap
    ring
  rw [hcancel]
  norm_num [lambdaRational, μᵣ, areaUpper, numeratorLower, Certificate.nearAreaUpper, Certificate.nearHLower]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highGap_matches_realUpper {N : ℕ} (hN : N = 21 ∨ N = 37)
    {ε t : ℝ} (hε : 0 ≤ ε) (ht : t₁₁ ≤ t) :
    highGap N ε (ε * t) = realUpper N ε t := by
  have h9 := ninth_alias hε (le_trans switch_order.2.le ht)
  have h11 := eleventh_alias hε ht
  rcases hN with rfl | rfl <;>
    norm_num [highGap, highEnergy, highIntercept, highForm, amplitudeForm,
      energyWeight, squareWeight, requiredDeficit, δᵣ, lambdaRational, μᵣ,
      realUpper, realAmplitude, Finset.sum_range_succ, h9, h11] <;> ring

/-- The alias branch is negative everywhere above the last switch. -/
theorem near_high_slope_negative (box : Fin 2) {ε t : ℝ}
    (hε : ε ∈ Set.Icc (boxEnd box 0) (boxEnd box 1))
    (ht : t₁₁ ≤ t) (hcap : ε * t ≤ gammaCap ε) :
    realUpper (boxCutoff box) ε t < 0 := by
  have hN : boxCutoff box = 21 ∨ boxCutoff box = 37 := by
    fin_cases box <;> norm_num [boxCutoff]
  have hε0 : 0 ≤ ε := by
    have hbottom : 0 ≤ boxEnd box 0 := by fin_cases box <;> norm_num [boxEnd]
    exact le_trans hbottom hε.1
  have hμ : 0 ≤ μᵣ := by
    norm_num [μᵣ, areaUpper, numeratorLower, Certificate.nearAreaUpper, Certificate.nearHLower]
  have huv : ε * t₁₁ ≤ ε * t := mul_le_mul_of_nonneg_left ht hε0
  have hD :
      highEnergy (boxCutoff box) ε (ε * t) -
        highEnergy (boxCutoff box) ε (ε * t₁₁) ≤
          (23 / 20 : ℝ) * (ε * t - ε * t₁₁) := by
    have hsec := highEnergy_secant hN ε huv hcap
    have hderiv := highDerivative_bound box hε.2 (le_refl (gammaCap ε))
    have hscaled := mul_le_mul_of_nonneg_left hderiv (sub_nonneg.mpr huv)
    nlinarith
  have hboundary :
      highEnergy (boxCutoff box) ε (ε * t₁₁) -
        requiredDeficit δᵣ lambdaRational μᵣ kappaUpper ε (ε * t₁₁) < 0 := by
    change highGap (boxCutoff box) ε (ε * t₁₁) < 0
    rw [highGap_matches_realUpper hN hε0 le_rfl]
    exact real_rectangle_negative box hε
      ⟨by norm_num [t₁₁], le_rfl⟩
  rw [← highGap_matches_realUpper hN hε0 ht]
  exact high_branch_negative_from_boundary hμ huv hcap hD
    (rational_required_slope ε) (by norm_num) hboundary

theorem real_all_slopes_rectangle_negative (box : Fin 2) {ε t : ℝ}
    (hε : ε ∈ Set.Icc (boxEnd box 0) (boxEnd box 1))
    (ht : 0 ≤ t) (hcap : ε * t ≤ gammaCap ε) :
    realUpper (boxCutoff box) ε t < 0 := by
  by_cases hlow : t ≤ t₁₁
  · exact real_rectangle_negative box hε ⟨ht, hlow⟩
  · exact near_high_slope_negative box hε (le_of_lt (lt_of_not_ge hlow)) hcap

/--
The auxiliary rational polynomial is negative, including all slopes above
the last cap switch. Its signed-lam substitution is not asserted to be a true
deficit majorant there. The actual-gap theorem below treats that issue separately.
-/
theorem near_all_slopes_negative {ε t : ℝ}
    (hε : ε ∈ Set.Icc (1 / 160 : ℝ) (3 / 40))
    (ht : 0 ≤ t) (hcap : ε * t ≤ gammaCap ε) :
    realUpper (cutoffAt ε) ε t < 0 := by
  by_cases hsplit : ε ≤ 1 / 20
  · rw [cutoffAt, if_pos hsplit]
    have hbox : ε ∈ Set.Icc (boxEnd 0 0) (boxEnd 0 1) := by
      change 1 / 160 ≤ ε ∧ ε ≤ 1 / 20
      exact ⟨hε.1, hsplit⟩
    simpa [boxCutoff] using real_all_slopes_rectangle_negative 0 hbox ht hcap
  · rw [cutoffAt, if_neg hsplit]
    have hbox : ε ∈ Set.Icc (boxEnd 1 0) (boxEnd 1 1) := by
      change 1 / 20 ≤ ε ∧ ε ≤ 3 / 40
      exact ⟨le_of_lt (lt_of_not_ge hsplit), hε.2⟩
    simpa [boxCutoff] using real_all_slopes_rectangle_negative 1 hbox ht hcap


/-! ## Transfer to the actual deficit: respecting the signed linear term -/

def energyUpper (N : ℕ) (ε t : ℝ) : ℝ :=
  piUpper / (4 * ((N : ℝ) ^ 2 - 1)) +
    (piUpper / 2) *
      (∑ j ∈ Finset.range ((N - 3) / 2),
        (1 / ((2 * (j : ℝ) + 3) ^ 2 - 1) -
          1 / ((N : ℝ) ^ 2 - 1)) *
          realAmplitude (2 * j + 3) ε t ^ 2)

theorem realUpper_energy_identity (N : ℕ) (ε t : ℝ) :
    realUpper N ε t =
      energyUpper N ε t - requiredDeficit δᵣ lambdaRational μᵣ kappaUpper ε (ε * t) := by
  unfold realUpper energyUpper requiredDeficit δᵣ lambdaRational μᵣ
  ring

theorem highEnergy_eq_energyUpper {N : ℕ} (hN : N = 21 ∨ N = 37)
    {ε t : ℝ} (hε : 0 ≤ ε) (ht : t₁₁ ≤ t) :
    highEnergy N ε (ε * t) = energyUpper N ε t := by
  have h := highGap_matches_realUpper hN hε ht
  rw [highGap, realUpper_energy_identity] at h
  linarith

/--
The rational upper substitutions are sound when t≤κ. This hypothesis is
essential: the coefficient of lam changes sign beyond κ.
-/
theorem rational_required_lower {δ lam μ κ ε t : ℝ}
    (hε : 0 ≤ ε) (hδ : δᵣ ≤ δ) (hLambda : lam ≤ lambdaRational) (hμ : μ ≤ μᵣ)
    (hκ : κ ≤ kappaUpper) (htκ : t ≤ κ) :
    requiredDeficit δᵣ lambdaRational μᵣ kappaUpper ε (ε * t) ≤
      requiredDeficit δ lam μ κ ε (ε * t) := by
  let z := ε * (κ - t)
  let Z := ε * (kappaUpper - t)
  have hz : 0 ≤ z := mul_nonneg hε (sub_nonneg.mpr htκ)
  have hzZ : z ≤ Z := mul_le_mul_of_nonneg_left (by linarith) hε
  have hLambda0 : 0 ≤ lambdaRational := by
    norm_num [lambdaRational, areaUpper, numeratorLower, Certificate.nearAreaUpper, Certificate.nearHLower]
  have hμ0 : 0 ≤ μᵣ := by
    norm_num [μᵣ, areaUpper, numeratorLower, Certificate.nearAreaUpper, Certificate.nearHLower]
  have hlinear := mul_le_mul hLambda hzZ hz hLambda0
  have hquadratic := mul_le_mul hμ (square_monotone hz hzZ) (sq_nonneg z) hμ0
  dsimp [z, Z] at hlinear hquadratic
  unfold requiredDeficit
  nlinarith

def lambdaLo : ℝ := 2 * (7719441 / 10000000) / (1199633 / 1000000)

/-- The actual-deficit slope uses a lower lam bound and an upper μ bound. -/
theorem actual_required_slope {lam μ κ ε : ℝ}
    (hLambda : lambdaLo ≤ lam) (hμ : μ ≤ μᵣ) :
    (32 / 25 : ℝ) ≤
      lam - 2 * μ * ((657 / 250000 + κ * ε) - κ * ε) := by
  have hconstant :
      (32 / 25 : ℝ) ≤ lambdaLo - 2 * μᵣ * (657 / 250000) := by
    norm_num [lambdaLo, μᵣ, areaUpper, numeratorLower,
      Certificate.nearAreaUpper, Certificate.nearHLower]
  have hp := mul_le_mul_of_nonneg_left hμ
    (show 0 ≤ 2 * (657 / 250000 : ℝ) by norm_num)
  nlinarith

/--
Whole-band exclusion for the actual deficit parameters. The energy is the
explicit rational Fourier-tail envelope; all parameter enclosures are visible.
-/
theorem actual_rectangle_negative (box : Fin 2)
    {δ lam μ κ ε t : ℝ}
    (hε : ε ∈ Set.Icc (boxEnd box 0) (boxEnd box 1))
    (ht : 0 ≤ t)
    (hδ : δᵣ ≤ δ) (hLambdaLo : lambdaLo ≤ lam) (hLambdaHi : lam ≤ lambdaRational)
    (hμ0 : 0 ≤ μ) (hμHi : μ ≤ μᵣ)
    (hκLo : t₁₁ ≤ κ) (hκHi : κ ≤ kappaUpper)
    (hcap : ε * t ≤ 657 / 250000 + κ * ε) :
    energyUpper (boxCutoff box) ε t -
      requiredDeficit δ lam μ κ ε (ε * t) < 0 := by
  have hN : boxCutoff box = 21 ∨ boxCutoff box = 37 := by
    fin_cases box <;> norm_num [boxCutoff]
  have hε0 : 0 ≤ ε := by
    have hbottom : 0 ≤ boxEnd box 0 := by fin_cases box <;> norm_num [boxEnd]
    exact le_trans hbottom hε.1
  by_cases hlow : t ≤ t₁₁
  · have hnegative := real_rectangle_negative box hε ⟨ht, hlow⟩
    have hrequired := rational_required_lower hε0 hδ hLambdaHi hμHi hκHi
      (le_trans hlow hκLo)
    rw [realUpper_energy_identity] at hnegative
    linarith
  · have hlast : t₁₁ ≤ t := le_of_lt (lt_of_not_ge hlow)
    have huv : ε * t₁₁ ≤ ε * t := mul_le_mul_of_nonneg_left hlast hε0
    have hU : 657 / 250000 + κ * ε ≤ gammaCap ε := by
      have hp := mul_le_mul_of_nonneg_right hκHi hε0
      unfold gammaCap
      linarith
    have hD :
        highEnergy (boxCutoff box) ε (ε * t) -
          highEnergy (boxCutoff box) ε (ε * t₁₁) ≤
            (23 / 20 : ℝ) * (ε * t - ε * t₁₁) := by
      have hsec := highEnergy_secant hN ε huv hcap
      have hderiv := highDerivative_bound box hε.2 hU
      have hscaled := mul_le_mul_of_nonneg_left hderiv (sub_nonneg.mpr huv)
      nlinarith
    have hboundary :
        highEnergy (boxCutoff box) ε (ε * t₁₁) -
          requiredDeficit δ lam μ κ ε (ε * t₁₁) < 0 := by
      have hnegative := real_rectangle_negative box hε
        ⟨by norm_num [t₁₁], le_rfl⟩
      have hrequired := rational_required_lower hε0 hδ hLambdaHi hμHi hκHi hκLo
      rw [realUpper_energy_identity] at hnegative
      rw [highEnergy_eq_energyUpper hN hε0 le_rfl]
      linarith
    have hresult := high_branch_negative_from_boundary hμ0 huv hcap hD
      (actual_required_slope hLambdaLo hμHi) (by norm_num) hboundary
    rw [highEnergy_eq_energyUpper hN hε0 hlast] at hresult
    exact hresult

/--
The complete near-range scalar exclusion, with true deficit parameters.
There is no requirement t≤κ and no invalid use of an upper lam bound when
its coefficient changes sign.
-/
theorem near_actual_gap_negative {δ lam μ κ ε t : ℝ}
    (hε : ε ∈ Set.Icc (1 / 160 : ℝ) (3 / 40))
    (ht : 0 ≤ t)
    (hδ : δᵣ ≤ δ) (hLambdaLo : lambdaLo ≤ lam) (hLambdaHi : lam ≤ lambdaRational)
    (hμ0 : 0 ≤ μ) (hμHi : μ ≤ μᵣ)
    (hκLo : t₁₁ ≤ κ) (hκHi : κ ≤ kappaUpper)
    (hcap : ε * t ≤ 657 / 250000 + κ * ε) :
    energyUpper (cutoffAt ε) ε t -
      requiredDeficit δ lam μ κ ε (ε * t) < 0 := by
  by_cases hsplit : ε ≤ 1 / 20
  · rw [cutoffAt, if_pos hsplit]
    have hbox : ε ∈ Set.Icc (boxEnd 0 0) (boxEnd 0 1) := by
      change 1 / 160 ≤ ε ∧ ε ≤ 1 / 20
      exact ⟨hε.1, hsplit⟩
    simpa [boxCutoff] using actual_rectangle_negative 0 hbox ht
      hδ hLambdaLo hLambdaHi hμ0 hμHi hκLo hκHi hcap
  · rw [cutoffAt, if_neg hsplit]
    have hbox : ε ∈ Set.Icc (boxEnd 1 0) (boxEnd 1 1) := by
      change 1 / 20 ≤ ε ∧ ε ≤ 3 / 40
      exact ⟨le_of_lt (lt_of_not_ge hsplit), hε.2⟩
    simpa [boxCutoff] using actual_rectangle_negative 1 hbox ht
      hδ hLambdaLo hLambdaHi hμ0 hμHi hκLo hκHi hcap


end Linderholm.Near
