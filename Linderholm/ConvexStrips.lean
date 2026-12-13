/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.AnalyticBounds

/-!
# Convex interpolation on strips between affine graphs

This elementary two-stage interpolation avoids a separate polytope library:
first interpolate along the two bounding lines, then vertically between
them. Degenerate fibres are included. It will be applied to the exact middle
vertices, never to rounded substitutes.
-/

@[expose] public section
noncomputable section

namespace Linderholm.ConvexStrips

abbrev Point := ℝ × ℝ

def blend (t : ℝ) (p q : Point) : Point :=
  ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2)
def Affine (L : Point → ℝ) : Prop :=
  ∀ p q t, L (blend t p q) = (1 - t) * L p + t * L q
def ChordConvex (F : Point → ℝ) : Prop :=
  ∀ p q t, 0 ≤ t → t ≤ 1 →
    F (blend t p q) ≤ (1 - t) * F p + t * F q
def AffineLine (f : ℝ → ℝ) : Prop :=
  ∀ a b t, f ((1 - t) * a + t * b) = (1 - t) * f a + t * f b

theorem Affine.chordConvex {L : Point → ℝ} (hL : Affine L) : ChordConvex L := by
  intro p q t _ _
  exact le_of_eq (hL p q t)

theorem affine_formula (a b c : ℝ) :
    Affine (fun p => a + b * p.1 + c * p.2) := by
  intro p q t
  dsimp [blend]
  ring

theorem affineLine_formula (a b : ℝ) : AffineLine (fun t => a * t + b) := by
  intro x y t
  ring

theorem ChordConvex.add {F G : Point → ℝ}
    (hF : ChordConvex F) (hG : ChordConvex G) : ChordConvex (fun p => F p + G p) := by
  intro p q t ht0 ht1
  have hf := hF p q t ht0 ht1
  have hg := hG p q t ht0 ht1
  dsimp
  linarith

theorem ChordConvex.mul_nonneg {F : Point → ℝ}
    (hF : ChordConvex F) {c : ℝ} (hc : 0 ≤ c) : ChordConvex (fun p => c * F p) := by
  intro p q t ht0 ht1
  have h := mul_le_mul_of_nonneg_left (hF p q t ht0 ht1) hc
  dsimp
  nlinarith [h]

theorem Affine.square {L : Point → ℝ} (hL : Affine L) :
    ChordConvex (fun p => L p ^ 2) := by
  intro p q t ht0 ht1
  change L (blend t p q) ^ 2 ≤ (1 - t) * L p ^ 2 + t * L q ^ 2
  rw [hL]
  exact Analytic.square_chord (L p) (L q) t ht0 ht1

theorem ChordConvex.negative_blend {F : Point → ℝ}
    (hF : ChordConvex F) {p q : Point} {t : ℝ}
    (hp : F p < 0) (hq : F q < 0) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    F (blend t p q) < 0 := by
  have h := hF p q t ht0 ht1
  have ha := mul_le_mul_of_nonneg_left (le_max_left (F p) (F q)) (by linarith : 0 ≤ 1 - t)
  have hb := mul_le_mul_of_nonneg_left (le_max_right (F p) (F q)) ht0
  have hm : max (F p) (F q) < 0 := max_lt hp hq
  nlinarith

theorem negative_on_line {F : Point → ℝ} {f : ℝ → ℝ}
    (hF : ChordConvex F) (hf : AffineLine f) {l u x : ℝ}
    (hlu : l < u) (hx : l ≤ x ∧ x ≤ u)
    (hl : F (l, f l) < 0) (hu : F (u, f u) < 0) : F (x, f x) < 0 := by
  let t := (x - l) / (u - l)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlu)).2 (by linarith)
  have hx' : (1 - t) * l + t * u = x := by
    dsimp [t]
    field_simp [ne_of_gt (sub_pos.mpr hlu)]
    <;> ring
  have hp : blend t (l, f l) (u, f u) = (x, f x) := by
    apply Prod.ext
    · exact hx'
    · dsimp [blend]
      rw [← hf, hx']
  have hn := hF.negative_blend hl hu ht0 ht1
  rwa [hp] at hn

theorem negative_on_vertical {F : Point → ℝ} (hF : ChordConvex F)
    {x a b y : ℝ} (hy : a ≤ y ∧ y ≤ b)
    (ha : F (x, a) < 0) (hb : F (x, b) < 0) : F (x, y) < 0 := by
  by_cases hab : a = b
  · have hy' : y = a := by linarith
    simpa only [hy'] using ha
  have hab' : a < b := lt_of_le_of_ne (hy.1.trans hy.2) hab
  let t := (y - a) / (b - a)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hab')).2 (by linarith)
  have hp : blend t (x, a) (x, b) = (x, y) := by
    apply Prod.ext
    · dsimp [blend]; ring
    · dsimp [blend, t]
      field_simp [ne_of_gt (sub_pos.mpr hab')]
      <;> ring
  have hn := hF.negative_blend ha hb ht0 ht1
  rwa [hp] at hn

/-- The four endpoint values control a strip. No strict separation of the
two graphs is required: triangular and collapsed end fibres are included. -/
theorem negative_on_strip {F : Point → ℝ} {bottom top : ℝ → ℝ}
    (hF : ChordConvex F) (hb : AffineLine bottom) (ht : AffineLine top)
    {l u x y : ℝ} (hlu : l < u) (hx : l ≤ x ∧ x ≤ u)
    (hy : bottom x ≤ y ∧ y ≤ top x)
    (hbl : F (l, bottom l) < 0) (hbu : F (u, bottom u) < 0)
    (htl : F (l, top l) < 0) (htu : F (u, top u) < 0) : F (x, y) < 0 :=
  negative_on_vertical hF hy
    (negative_on_line hF hb hlu hx hbl hbu)
    (negative_on_line hF ht hlu hx htl htu)

end Linderholm.ConvexStrips
