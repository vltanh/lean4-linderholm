/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.UnrestrictedCore
public import Linderholm.UnrestrictedCharts
public import Linderholm.UnrestrictedPentagonCertificates
public import Linderholm.UnrestrictedRefinedCertificates
public import Linderholm.UnrestrictedRefinedGeometry
public import Linderholm.UnrestrictedGeometryReduction
public import Linderholm.UnrestrictedGeometrySmoothing
public import Linderholm.UnrestrictedFlatAlgebra
public import Linderholm.UnrestrictedContinuumAlgebra
public import Linderholm.UnrestrictedCapAlgebra

/-!
# Unrestricted enclosure research: uncompiled supporting formalization

The written research proves a refined polygonal obstruction and explicit
analytic strictly convex counterexamples. The Lean source supplies the exact
certificates, complete orientation-to-triangle transfer, actual upper triangle,
and smoothing inclusions. A separate scalar module supports the new
prescribed-side and thin-body hand proofs; the continuum algebra module
supplies rational endpoint and interval inequalities. The continuum geometry
and new global theorems remain written proofs. The cap algebra module supplies
supporting scalar identities and inequalities for the written universal 12/5
upper bound; it does not assert that body-level theorem.
The polygon's shoelace-to-Lebesgue-area identification
and analytic-boundary regularity remain explicit formalization obligations.
No complete formal ratio theorem or kernel verification is claimed here.
-/
