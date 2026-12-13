module

public import Mathlib
public import Linderholm.FarCertificates

/-!
# Exact coverage and conditional assembly

This module records the logical assembly separately from the still missing
geometric/Fourier instantiations. In particular, `RangeEstimates` is an
explicit interface of obligations; no inhabitant for arbitrary constant-width
bodies is asserted here. The unconditional geometric targets live elsewhere.

Every interval boundary is an exact rational. Boundary overlap is intentional:
it avoids a hidden gap between the local, near, middle, and farther arguments.
-/

@[expose] public section

noncomputable section

namespace Linderholm.Assembly

inductive Range where
  | localRange
  | near37
  | near21
  | middle
  | far
  | tail
  deriving DecidableEq, Repr

def InRange (r : Range) (ε : ℝ) : Prop :=
  match r with
  | .localRange => 0 ≤ ε ∧ ε ≤ 1 / 160
  | .near37 => 1 / 160 ≤ ε ∧ ε ≤ 1 / 20
  | .near21 => 1 / 20 ≤ ε ∧ ε ≤ 3 / 40
  | .middle => 3 / 40 ≤ ε ∧ ε ≤ 1 / 6
  | .far => 1 / 6 ≤ ε ∧ ε ≤ 2 / 5
  | .tail => 2 / 5 ≤ ε

theorem exact_range_cover {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ r, InRange r ε := by
  by_cases h₀ : ε ≤ 1 / 160
  · exact ⟨.localRange, hε, h₀⟩
  have h₀' : 1 / 160 ≤ ε := le_of_lt (lt_of_not_ge h₀)
  by_cases h₁ : ε ≤ 1 / 20
  · exact ⟨.near37, h₀', h₁⟩
  have h₁' : 1 / 20 ≤ ε := le_of_lt (lt_of_not_ge h₁)
  by_cases h₂ : ε ≤ 3 / 40
  · exact ⟨.near21, h₁', h₂⟩
  have h₂' : 3 / 40 ≤ ε := le_of_lt (lt_of_not_ge h₂)
  by_cases h₃ : ε ≤ 1 / 6
  · exact ⟨.middle, h₂', h₃⟩
  have h₃' : 1 / 6 ≤ ε := le_of_lt (lt_of_not_ge h₃)
  by_cases h₄ : ε ≤ 2 / 5
  · exact ⟨.far, h₃', h₄⟩
  · exact ⟨.tail, le_of_lt (lt_of_not_ge h₄)⟩

theorem gap_contradiction {δ D L : ℝ}
    (hupper : δ ≤ D) (hlower : L ≤ δ) (hgap : D - L < 0) : False := by
  linarith

/-- Once the geometric reduction yields a nonnegative F, the far case closes. -/
theorem far_case_contradiction {ε : ℝ}
    (hε : ε ∈ Set.Icc (1 / 6 : ℝ) (2 / 5))
    (hcandidate : 0 ≤ Linderholm.Far.actual Real.pi (Real.sqrt 2) ε) :
    False :=
  not_lt_of_ge hcandidate (Linderholm.Far.pi_sqrt_two_negative hε)

/--
An explicitly conditional interface for the six analytic ranges. Its fields
are mathematical obligations, not axioms and not automatically supplied data.
-/
structure RangeEstimates (X : Type*) (ε ratio : X → ℝ) (C : ℝ) : Prop where
  nonnegative : ∀ x, 0 ≤ ε x
  local_bound : ∀ x, ε x ≤ 1 / 160 → ratio x ≤ C
  near37_strict : ∀ x, 1 / 160 ≤ ε x → ε x ≤ 1 / 20 → ratio x < C
  near21_strict : ∀ x, 1 / 20 ≤ ε x → ε x ≤ 3 / 40 → ratio x < C
  middle_strict : ∀ x, 3 / 40 ≤ ε x → ε x ≤ 1 / 6 → ratio x < C
  far_strict : ∀ x, 1 / 6 ≤ ε x → ε x ≤ 2 / 5 → ratio x < C
  tail_strict : ∀ x, 2 / 5 ≤ ε x → ratio x < C

theorem bound_of_range_estimates {X : Type*} {ε ratio : X → ℝ} {C : ℝ}
    (h : RangeEstimates X ε ratio C) (x : X) :
    ratio x ≤ C := by
  obtain ⟨r, hr⟩ := exact_range_cover (h.nonnegative x)
  cases r with
  | localRange =>
      exact h.local_bound x hr.2
  | near37 =>
      exact le_of_lt (h.near37_strict x hr.1 hr.2)
  | near21 =>
      exact le_of_lt (h.near21_strict x hr.1 hr.2)
  | middle =>
      exact le_of_lt (h.middle_strict x hr.1 hr.2)
  | far =>
      exact le_of_lt (h.far_strict x hr.1 hr.2)
  | tail =>
      exact le_of_lt (h.tail_strict x hr)

/-- Equality cannot occur outside the local rigidity interval. -/
theorem strict_above_local {X : Type*} {ε ratio : X → ℝ} {C : ℝ}
    (h : RangeEstimates X ε ratio C) (x : X) (hx : 1 / 160 < ε x) :
    ratio x < C := by
  by_cases h₁ : ε x ≤ 1 / 20
  · exact h.near37_strict x (le_of_lt hx) h₁
  by_cases h₂ : ε x ≤ 3 / 40
  · exact h.near21_strict x (le_of_lt (lt_of_not_ge h₁)) h₂
  by_cases h₃ : ε x ≤ 1 / 6
  · exact h.middle_strict x (le_of_lt (lt_of_not_ge h₂)) h₃
  by_cases h₄ : ε x ≤ 2 / 5
  · exact h.far_strict x (le_of_lt (lt_of_not_ge h₃)) h₄
  · exact h.tail_strict x (le_of_lt (lt_of_not_ge h₄))

theorem equality_forces_local {X : Type*} {ε ratio : X → ℝ} {C : ℝ}
    (h : RangeEstimates X ε ratio C) (x : X) (heq : ratio x = C) :
    ε x ≤ 1 / 160 := by
  by_contra hx
  have hstrict := strict_above_local h x (lt_of_not_ge hx)
  rw [heq] at hstrict
  exact lt_irrefl C hstrict

/--
Local rigidity plus attained extremizers gives the global equality
classification, once the explicitly stated range obligations are discharged.
-/
theorem equality_iff_of_local_rigidity
    {X : Type*} {ε ratio : X → ℝ} {C : ℝ} {Extremal : X → Prop}
    (h : RangeEstimates X ε ratio C)
    (hlocal : ∀ x, ε x ≤ 1 / 160 → ratio x = C → Extremal x)
    (hattain : ∀ x, Extremal x → ratio x = C) (x : X) :
    ratio x = C ↔ Extremal x := by
  constructor
  · intro heq
    exact hlocal x (equality_forces_local h x heq) heq
  · exact hattain x

end Linderholm.Assembly
