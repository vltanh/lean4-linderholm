/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.SharpRight
public import Linderholm.SharpIsosceles

/-!
# Sharp constant-width triangle enclosure theory

The joint statement uses the unchanged geometric target: actual convex
bodies, actual Lebesgue area, actual containing triangles, both exact best
constants, and all equality cases. No analytic reduction is a premise of
this declaration. Uncompiled source draft; no kernel acceptance is claimed.
-/

@[expose] public section
noncomputable section

namespace Linderholm

theorem sharp_constant_width_theory : SharpConstantWidthTheory :=
  ⟨heptagonGeometricFacts, sharp_right_theorem, sharp_isosceles_theorem⟩

end Linderholm
