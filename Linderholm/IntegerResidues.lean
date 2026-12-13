/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Infinite sums over the two odd residue pairs modulo eight

An explicit quotient/remainder equivalence justifies regrouping every
integer frequency. The resulting formula is used for both curvature energy
and its weighted area energy.
-/

@[expose] public section
noncomputable section

open scoped BigOperators

namespace Linderholm.IntegerResidues

def eightEquiv : Fin 8 × ℤ ≃ ℤ where
  toFun p := 8 * p.2 + p.1.val
  invFun n := (⟨(n % 8).toNat, by omega⟩, n / 8)
  left_inv := by
    rintro ⟨r, m⟩
    apply Prod.ext
    · apply Fin.ext
      simp only
      omega
    · simp only
      omega
  right_inv := by
    intro n
    simp only
    omega

def reflection : ℤ ≃ ℤ where
  toFun n := -n - 1
  invFun n := -n - 1
  left_inv n := by ring
  right_inv n := by ring

theorem class_summable {a : ℤ → ℝ} (ha : Summable a) (r : ℤ) :
    Summable (fun m : ℤ => a (8 * m + r)) := by
  refine ha.comp_injective (i := fun m : ℤ => 8 * m + r) ?_
  intro m n h
  change 8 * m + r = 8 * n + r at h
  omega

theorem sum_eight_classes {a : ℤ → ℝ} (ha : Summable a) :
    (∑' n : ℤ, a n) = ∑ r : Fin 8, ∑' m : ℤ, a (8 * m + r.val) := by
  rw [← eightEquiv.tsum_eq a, Summable.tsum_prod, tsum_fintype]
  · rfl
  · exact ha.comp_injective eightEquiv.injective

theorem reflected_class_sum (a : ℤ → ℝ) (hneg : ∀ n, a (-n) = a n) (r : ℤ) :
    (∑' m : ℤ, a (8 * m + (8 - r))) = ∑' m : ℤ, a (8 * m + r) := by
  rw [← reflection.tsum_eq (fun m : ℤ => a (8 * m + (8 - r)))]
  apply tsum_congr
  intro m
  change a (8 * (-m - 1) + (8 - r)) = a (8 * m + r)
  rw [show 8 * (-m - 1) + (8 - r) = -(8 * m + r) by ring, hneg]

theorem sum_two_odd_classes {a : ℤ → ℝ} (ha : Summable a)
    (hneg : ∀ n, a (-n) = a n) (heven : ∀ n, a (2 * n) = 0) :
    (∑' n : ℤ, a n) = 2 *
      ((∑' m : ℤ, a (8 * m + 1)) + ∑' m : ℤ, a (8 * m + 3)) := by
  have h0 : (fun m : ℤ => a (8 * m)) = fun _ => 0 := by
    funext m
    rw [show 8 * m = 2 * (4 * m) by ring, heven]
  have h2 : (fun m : ℤ => a (8 * m + 2)) = fun _ => 0 := by
    funext m
    rw [show 8 * m + 2 = 2 * (4 * m + 1) by ring, heven]
  have h4 : (fun m : ℤ => a (8 * m + 4)) = fun _ => 0 := by
    funext m
    rw [show 8 * m + 4 = 2 * (4 * m + 2) by ring, heven]
  have h6 : (fun m : ℤ => a (8 * m + 6)) = fun _ => 0 := by
    funext m
    rw [show 8 * m + 6 = 2 * (4 * m + 3) by ring, heven]
  rw [sum_eight_classes ha]
  norm_num [Fin.sum_univ_succ, h0, h2, h4, h6]
  rw [show (7 : ℤ) = 8 - 1 by norm_num, reflected_class_sum a hneg,
    show (5 : ℤ) = 8 - 3 by norm_num, reflected_class_sum a hneg]
  ring

end Linderholm.IntegerResidues
