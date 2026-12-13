module

public import Linderholm.RationalChecks

@[expose] public section

/-!
# Exact interval majorants for the middle-range vertices

This uncompiled draft strengthens the sign-only table in RationalChecks.
A structural soundness proof connects exact rational interval evaluation to
arbitrary real inputs in the printed boxes. The actual expressions D_lo-L_rt
and D_hi-L_rt are checked at all seventeen polygon--vertex incidences, covering
ten distinct vertices.

The remaining inputs are the true transcendental constant enclosures, the
coordinate enclosures for the exact intersections, and the polygon-coverage
argument. This module neither asserts those inputs nor replaces an exact
intersection by its rounded center.
-/

namespace Linderholm.IntervalCertificate

/-- Rational endpoints; nonemptiness is supplied whenever a real value is
shown to belong to the interval. -/
structure Interval where
  lower : ℚ
  upper : ℚ
  deriving DecidableEq

namespace Interval

def Contains (I : Interval) (x : ℝ) : Prop :=
  (I.lower : ℝ) ≤ x ∧ x ≤ (I.upper : ℝ)

def point (q : ℚ) : Interval := ⟨q, q⟩

def add (I J : Interval) : Interval :=
  ⟨I.lower + J.lower, I.upper + J.upper⟩

def neg (I : Interval) : Interval :=
  ⟨-I.upper, -I.lower⟩

def mul (I J : Interval) : Interval :=
  ⟨min (min (I.lower * J.lower) (I.lower * J.upper))
       (min (I.upper * J.lower) (I.upper * J.upper)),
   max (max (I.lower * J.lower) (I.lower * J.upper))
       (max (I.upper * J.lower) (I.upper * J.upper))⟩

/-- Used only after verifying that the lower endpoint is strictly positive. -/
def recip (I : Interval) : Interval :=
  ⟨1 / I.upper, 1 / I.lower⟩

theorem point_contains (q : ℚ) : (point q).Contains (q : ℝ) :=
  ⟨le_rfl, le_rfl⟩

theorem add_contains {I J : Interval} {x y : ℝ}
    (hx : I.Contains x) (hy : J.Contains y) :
    (I.add J).Contains (x + y) := by
  simpa only [Contains, add, Rat.cast_add] using
    (show (I.lower : ℝ) + J.lower ≤ x + y ∧
      x + y ≤ (I.upper : ℝ) + J.upper from
      ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩)

theorem neg_contains {I : Interval} {x : ℝ}
    (hx : I.Contains x) : I.neg.Contains (-x) := by
  simpa only [Contains, neg, Rat.cast_neg] using
    (show -(I.upper : ℝ) ≤ -x ∧ -x ≤ -(I.lower : ℝ) from
      ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩)

private theorem min_mul_endpoints {a b x y : ℝ}
    (hx : a ≤ x ∧ x ≤ b) :
    min (a * y) (b * y) ≤ x * y := by
  by_cases hy : 0 ≤ y
  · exact le_trans (min_le_left _ _)
      (mul_le_mul_of_nonneg_right hx.1 hy)
  · exact le_trans (min_le_right _ _)
      (mul_le_mul_of_nonpos_right hx.2 (lt_of_not_ge hy).le)

private theorem mul_le_max_endpoints {a b x y : ℝ}
    (hx : a ≤ x ∧ x ≤ b) :
    x * y ≤ max (a * y) (b * y) := by
  by_cases hy : 0 ≤ y
  · exact le_trans (mul_le_mul_of_nonneg_right hx.2 hy)
      (le_max_right _ _)
  · exact le_trans (mul_le_mul_of_nonpos_right hx.1 (lt_of_not_ge hy).le)
      (le_max_left _ _)

private theorem mul_rectangle_bounds {a b c d x y : ℝ}
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have hal : min (a * c) (a * d) ≤ a * y := by
    simpa [mul_comm] using (min_mul_endpoints (y := a) hy)
  have hbl : min (b * c) (b * d) ≤ b * y := by
    simpa [mul_comm] using (min_mul_endpoints (y := b) hy)
  have hau : a * y ≤ max (a * c) (a * d) := by
    simpa [mul_comm] using (mul_le_max_endpoints (y := a) hy)
  have hbu : b * y ≤ max (b * c) (b * d) := by
    simpa [mul_comm] using (mul_le_max_endpoints (y := b) hy)
  constructor
  · exact le_trans (min_le_min hal hbl) (min_mul_endpoints hx)
  · exact le_trans (mul_le_max_endpoints hx) (max_le_max hau hbu)

theorem mul_contains {I J : Interval} {x y : ℝ}
    (hx : I.Contains x) (hy : J.Contains y) :
    (I.mul J).Contains (x * y) := by
  have h := mul_rectangle_bounds hx hy
  simpa only [Contains, mul, Rat.cast_min, Rat.cast_max, Rat.cast_mul] using h

theorem recip_contains {I : Interval} {x : ℝ}
    (hx : I.Contains x) (hpos : 0 < I.lower) :
    I.recip.Contains (1 / x) := by
  have hlo : (0 : ℝ) < I.lower := by exact_mod_cast hpos
  have hxp : 0 < x := lt_of_lt_of_le hlo hx.1
  have hl : (1 : ℝ) / I.upper ≤ 1 / x :=
    one_div_le_one_div_of_le hxp hx.2
  have hu : (1 : ℝ) / x ≤ 1 / I.lower :=
    one_div_le_one_div_of_le hlo hx.1
  simpa only [Contains, recip, Rat.cast_div, Rat.cast_one] using And.intro hl hu

end Interval

/-- An arithmetic expression whose variables are π,s,A,H,ε,Γ,G, in that order. -/
inductive Expr where
  | const : ℚ → Expr
  | var : Fin 7 → Expr
  | add : Expr → Expr → Expr
  | neg : Expr → Expr
  | mul : Expr → Expr → Expr
  | recip : Expr → Expr
  deriving DecidableEq

namespace Expr

instance instOfNat (n : ℕ) : OfNat Expr n := ⟨.const n⟩
instance instAdd : Add Expr := ⟨.add⟩
instance instNeg : Neg Expr := ⟨.neg⟩
instance instSub : Sub Expr := ⟨fun a b => .add a (.neg b)⟩
instance instMul : Mul Expr := ⟨.mul⟩
instance instDiv : Div Expr := ⟨fun a b => .mul a (.recip b)⟩

def square (e : Expr) : Expr := e * e

noncomputable def value (v : Fin 7 → ℝ) : Expr → ℝ
  | .const q => q
  | .var i => v i
  | .add a b => value v a + value v b
  | .neg a => -(value v a)
  | .mul a b => value v a * value v b
  | .recip a => 1 / value v a

@[simp] theorem value_nat (v : Fin 7 → ℝ) (n : ℕ) :
    value v (OfNat.ofNat n) = (n : ℝ) := by
  change ((n : ℚ) : ℝ) = (n : ℝ)
  norm_cast

@[simp] theorem value_add (v : Fin 7 → ℝ) (a b : Expr) :
    value v (a + b) = value v a + value v b := rfl

@[simp] theorem value_sub (v : Fin 7 → ℝ) (a b : Expr) :
    value v (a - b) = value v a - value v b := by
  change value v a + (-value v b) = value v a - value v b
  rw [sub_eq_add_neg]

@[simp] theorem value_mul (v : Fin 7 → ℝ) (a b : Expr) :
    value v (a * b) = value v a * value v b := rfl

@[simp] theorem value_div (v : Fin 7 → ℝ) (a b : Expr) :
    value v (a / b) = value v a / value v b := by
  change value v a * (1 / value v b) = value v a / value v b
  rw [one_div, div_eq_mul_inv]

def bounds (v : Fin 7 → Interval) : Expr → Interval
  | .const q => Interval.point q
  | .var i => v i
  | .add a b => (bounds v a).add (bounds v b)
  | .neg a => (bounds v a).neg
  | .mul a b => (bounds v a).mul (bounds v b)
  | .recip a => (bounds v a).recip

/-- Every reciprocal is accompanied by an exact check of a positive lower
denominator bound. This Boolean is only used with a proof that it equals true. -/
def safe (v : Fin 7 → Interval) : Expr → Bool
  | .const _ => true
  | .var _ => true
  | .add a b => safe v a && safe v b
  | .neg a => safe v a
  | .mul a b => safe v a && safe v b
  | .recip a => safe v a && decide (0 < (bounds v a).lower)

/-- Structural soundness: rational endpoints enclose the real expression. -/
theorem bounds_sound (boxes : Fin 7 → Interval) (v : Fin 7 → ℝ)
    (hv : ∀ i, (boxes i).Contains (v i)) (e : Expr) :
    safe boxes e = true → (bounds boxes e).Contains (value v e) := by
  induction e with
  | const q =>
      intro _
      exact Interval.point_contains q
  | var i =>
      intro _
      exact hv i
  | add a b iha ihb =>
      intro hs
      have hab := Bool.and_eq_true_iff.mp hs
      exact Interval.add_contains (iha hab.1) (ihb hab.2)
  | neg a iha =>
      intro hs
      exact Interval.neg_contains (iha hs)
  | mul a b iha ihb =>
      intro hs
      have hab := Bool.and_eq_true_iff.mp hs
      exact Interval.mul_contains (iha hab.1) (ihb hab.2)
  | recip a iha =>
      intro hs
      have ha := Bool.and_eq_true_iff.mp hs
      exact Interval.recip_contains (iha ha.1) (of_decide_eq_true ha.2)

end Expr

/-! ## The printed constant and coordinate boxes -/

def piBox : Interval :=
  ⟨314159265358979 / 100000000000000, 314159265358980 / 100000000000000⟩

def sqrtTwoBox : Interval :=
  ⟨141421356237309 / 100000000000000, 141421356237310 / 100000000000000⟩

def areaBox : Interval :=
  ⟨771944166429 / 1000000000000, 771944166430 / 1000000000000⟩

def hBox : Interval :=
  ⟨1199632892945 / 1000000000000, 1199632892946 / 1000000000000⟩

def scaledBox (lower upper : ℚ) : Interval :=
  ⟨lower / 1000000000000, upper / 1000000000000⟩

/-- Vertex order A₀,B₀,C₀,D₀,E₀,F₀,G₀,H₀,I₀,J₀. -/
def epsilonBox : Fin 10 → Interval :=
  ![Interval.point (3 / 40), Interval.point (1 / 6),
    Interval.point (3 / 40), scaledBox 117137283545 117137283967,
    Interval.point (1 / 6), Interval.point (3 / 40),
    Interval.point (3 / 40), Interval.point (1 / 6),
    Interval.point (3 / 40), Interval.point (1 / 6)]

def gammaBox : Fin 10 → Interval :=
  ![scaledBox 0 0, scaledBox 0 0,
    scaledBox 278813351 278813352, scaledBox 303099193 303099195,
    scaledBox 259408640 259408641, scaledBox 1089552656 1089552659,
    scaledBox 1115520981 1115520985, scaledBox 2781687085 2781687089,
    scaledBox 3991158780 3991158782, scaledBox 5657324883 5657324885]

def balancedGBox : Fin 10 → Interval :=
  ![scaledBox 3327943202 3327943208, scaledBox 964256507 964256513,
    scaledBox 3723478441 3723478447, scaledBox 2671393035 2671393053,
    scaledBox 1332263484 1332263491, scaledBox 4873624098 4873624107,
    scaledBox 4910463753 4910463764, scaledBox 4910463753 4910463764,
    scaledBox 8989953059 8989953067, scaledBox 8989953059 8989953067]

def middleBoxes (vertex : Fin 10) : Fin 7 → Interval :=
  ![piBox, sqrtTwoBox, areaBox, hBox, epsilonBox vertex,
    gammaBox vertex, balancedGBox vertex]

theorem middle_boxes_ordered :
    ∀ vertex : Fin 10, ∀ index : Fin 7,
      (middleBoxes vertex index).lower ≤ (middleBoxes vertex index).upper := by
  decide +kernel

/-! ## Literal arithmetic expressions from equations (9)--(11) and (2) -/

def pExpr : Expr := .var 0
def sExpr : Expr := .var 1
def areaExpr : Expr := .var 2
def hExpr : Expr := .var 3
def epsilonExpr : Expr := .var 4
def gammaExpr : Expr := .var 5
def gExpr : Expr := .var 6

def xExpr : Expr := 2 / pExpr - epsilonExpr
def kExpr : Expr := 4 * (sExpr - 1) / (pExpr * sExpr)
def wExpr : Expr := gammaExpr - 81 * pExpr * epsilonExpr / 14000

/-- Cap indices 0,1,2 denote Y₁,Y₂,Y₃. -/
def capExpr (cap : Fin 3) : Expr :=
  ![(6 / 5) * epsilonExpr + 300 * gammaExpr,
    (653 / 400) * epsilonExpr + (137 / 4) * gammaExpr +
      30 * kExpr * gExpr,
    (3 / 2) * epsilonExpr + 56 * kExpr * gExpr] cap

def envelopeExpr (high : Bool) (cap : Fin 3) : Expr :=
  (if high then pExpr / 1152 else pExpr * (2 + sExpr) / 4608) +
    5 * pExpr * Expr.square xExpr / 576 +
    13 * pExpr * Expr.square (capExpr cap) / 2880 +
    pExpr * Expr.square epsilonExpr / 504 +
    (if high then 9 * pExpr * (2 - sExpr) * Expr.square gExpr
      else pExpr * (sExpr - 1) * gExpr / 8)

def requiredExpr : Expr :=
  pExpr / 4 - areaExpr +
    (2 * areaExpr / hExpr) * wExpr -
    (areaExpr / Expr.square hExpr) * Expr.square wExpr

def middleGapExpr (high : Bool) (cap : Fin 3) : Expr :=
  envelopeExpr high cap - requiredExpr

noncomputable def capValue (cap : Fin 3)
    (p s ε Γ G : ℝ) : ℝ :=
  ![(6 / 5) * ε + 300 * Γ,
    (653 / 400) * ε + (137 / 4) * Γ +
      30 * (4 * (s - 1) / (p * s)) * G,
    (3 / 2) * ε + 56 * (4 * (s - 1) / (p * s)) * G] cap

/-- The actual scalar gap, before interval evaluation or rational rounding. -/
noncomputable def middleGap (high : Bool) (cap : Fin 3)
    (p s A H ε Γ G : ℝ) : ℝ :=
  let x := 2 / p - ε
  let y := capValue cap p s ε Γ G
  let w := Γ - 81 * p * ε / 14000
  (if high then p / 1152 else p * (2 + s) / 4608) +
    5 * p * x ^ 2 / 576 + 13 * p * y ^ 2 / 2880 +
    p * ε ^ 2 / 504 +
    (if high then 9 * p * (2 - s) * G ^ 2 else p * (s - 1) * G / 8) -
    (p / 4 - A + (2 * A / H) * w - (A / H ^ 2) * w ^ 2)

theorem middleGapExpr_value (high : Bool) (cap : Fin 3)
    (p s A H ε Γ G : ℝ) :
    Expr.value ![p, s, A, H, ε, Γ, G] (middleGapExpr high cap) =
      middleGap high cap p s A H ε Γ G := by
  cases high <;> fin_cases cap <;>
    norm_num [middleGapExpr, envelopeExpr, requiredExpr, capExpr,
      xExpr, kExpr, wExpr, pExpr, sExpr, areaExpr, hExpr,
      epsilonExpr, gammaExpr, gExpr, Expr.square, Expr.value,
      middleGap, capValue, pow_two, div_eq_mul_inv] <;> ring

/-! ## Seventeen incidences, not seventeen approximate vertices

The four polygons have vertex lists ABE DC, FCD, EHGFD, and HJIG.
Shared vertices are checked separately for each active cap or envelope.
-/

def incidenceVertex : Fin 17 → Fin 10 :=
  ![0, 1, 4, 3, 2, 5, 2, 3, 4, 7, 6, 5, 3, 7, 9, 8, 6]

def incidenceCap : Fin 17 → Fin 3 :=
  ![0, 0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2]

def incidenceHigh : Fin 17 → Bool :=
  ![false, false, false, false, false, false, false, false, false,
    false, false, false, false, true, true, true, true]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
/-- These exact rational interval evaluations recover the manuscript's
printed ten upper bounds for every incident branch, including both envelopes
at G₀ and H₀. -/
theorem middle_interval_checks :
    ∀ i : Fin 17,
      Expr.safe (middleBoxes (incidenceVertex i))
        (middleGapExpr (incidenceHigh i) (incidenceCap i)) = true ∧
      (Expr.bounds (middleBoxes (incidenceVertex i))
        (middleGapExpr (incidenceHigh i) (incidenceCap i))).upper <
        Linderholm.Certificate.middleGapUpper (incidenceVertex i) := by
  decide +kernel

/-- Soundness plus the exact rational check gives a real strict inequality
for every input in the relevant boxes. -/
theorem middle_expression_margin (i : Fin 17) (v : Fin 7 → ℝ)
    (hv : ∀ j, (middleBoxes (incidenceVertex i) j).Contains (v j)) :
    Expr.value v (middleGapExpr (incidenceHigh i) (incidenceCap i)) <
      -(1 / 25000 : ℝ) := by
  have hc := middle_interval_checks i
  have hb := Expr.bounds_sound (middleBoxes (incidenceVertex i)) v hv
    (middleGapExpr (incidenceHigh i) (incidenceCap i)) hc.1
  have huQ := lt_trans hc.2
    (Linderholm.Certificate.middle_gap_table_margin (incidenceVertex i))
  have huR :
      ((Expr.bounds (middleBoxes (incidenceVertex i))
        (middleGapExpr (incidenceHigh i) (incidenceCap i))).upper : ℝ) <
          -(1 / 25000 : ℝ) := by
    simpa only [Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ).mpr huQ)
  exact lt_of_le_of_lt hb.2 huR

/-- Explicit scalar form: the hypotheses are numerical boxes on the true
constants and true vertex coordinates, not hypotheses that the desired
comparison gap is already negative. -/
theorem middle_vertex_gap_margin (i : Fin 17)
    (p s A H ε Γ G : ℝ)
    (hp : piBox.Contains p) (hs : sqrtTwoBox.Contains s)
    (hA : areaBox.Contains A) (hH : hBox.Contains H)
    (hε : (epsilonBox (incidenceVertex i)).Contains ε)
    (hΓ : (gammaBox (incidenceVertex i)).Contains Γ)
    (hG : (balancedGBox (incidenceVertex i)).Contains G) :
    middleGap (incidenceHigh i) (incidenceCap i) p s A H ε Γ G <
      -(1 / 25000 : ℝ) := by
  have hv : ∀ j, (middleBoxes (incidenceVertex i) j).Contains
      (![p, s, A, H, ε, Γ, G] j) := by
    intro j
    fin_cases j
    · simpa [middleBoxes] using hp
    · simpa [middleBoxes] using hs
    · simpa [middleBoxes] using hA
    · simpa [middleBoxes] using hH
    · simpa [middleBoxes] using hε
    · simpa [middleBoxes] using hΓ
    · simpa [middleBoxes] using hG
  have hm := middle_expression_margin i ![p, s, A, H, ε, Γ, G] hv
  rw [middleGapExpr_value] at hm
  exact hm

theorem middle_vertex_gap_negative (i : Fin 17)
    (p s A H ε Γ G : ℝ)
    (hp : piBox.Contains p) (hs : sqrtTwoBox.Contains s)
    (hA : areaBox.Contains A) (hH : hBox.Contains H)
    (hε : (epsilonBox (incidenceVertex i)).Contains ε)
    (hΓ : (gammaBox (incidenceVertex i)).Contains Γ)
    (hG : (balancedGBox (incidenceVertex i)).Contains G) :
    middleGap (incidenceHigh i) (incidenceCap i) p s A H ε Γ G < 0 :=
  lt_trans (middle_vertex_gap_margin i p s A H ε Γ G hp hs hA hH hε hΓ hG)
    (by norm_num)

end Linderholm.IntervalCertificate
