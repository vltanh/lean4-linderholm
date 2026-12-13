/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.SharpRight
public import Linderholm.SharpIsosceles

/-!
# Sharp constant-width triangle enclosure theory

Both sharp triangle enclosure ratios, their equality cases, and the width
and area of the regular Reuleaux heptagon.
-/

@[expose] public section
noncomputable section

namespace Linderholm

theorem sharp_constant_width_theory : SharpConstantWidthTheory :=
  ⟨heptagonGeometricFacts, sharp_right_theorem, sharp_isosceles_theorem⟩

end Linderholm
