/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.UnrestrictedPentagonCertificates

set_option maxRecDepth 10000

/-!
# Exact certificates for a refined 64-vertex roof

Uncompiled source draft. The vertices and 311 rational edge witnesses are
embedded below. Every arithmetic theorem recomputes its affine coordinates
from those vertices. Saved polynomial coefficients and saved row minima are
not assumptions and are not imported.

The search refined the roof geometry of Seamons's credited 32-gon (preprint
DOI 10.5281/zenodo.24095174); this is a new finite witness, not a new claim to
the factor-two counterexample. Its source data are recorded in
research/unrestricted/refined_roof_64_certificate.json.

The certified product target is one integer unit larger than the target for
the stated ratio. This supplies a uniform positive gap, so strictness does
not depend on taking an infimum of merely pointwise strict inequalities.

This file proves the scalar certificates, chart coverage, reflection of the
vertex set, and shoelace arithmetic. The actual-body area and arbitrary
right-triangle transfer are separate geometric obligations.
-/

@[expose] public section
noncomputable section

open scoped BigOperators

namespace Linderholm.UnrestrictedRefinedCertificates

abbrev Point := UnrestrictedPentagonCertificates.Point

def vertex (i : Fin 64) : Point :=
  ![(-1091968785000, 1469472656000),
    (-1000000000000, 0),
    (1000000000000, 0),
    (1091968785000, 1469472656000),
    (349869742000, 1513802973000),
    (328918963000, 1514981454000),
    (305114055000, 1516208895000),
    (281551473000, 1517313391000),
    (258227939000, 1518297352000),
    (245278210000, 1518782967000),
    (224508512750, 1519550298402),
    (213133330481, 1519953314773),
    (205292069284, 1520213101431),
    (198425543321, 1520438409281),
    (185632398943, 1520833054781),
    (177360742500, 1521069465683),
    (170492488875, 1521262635443),
    (158131411691, 1521588072918),
    (149247330506, 1521802067507),
    (142376841122, 1521963094474),
    (130630374403, 1522219863355),
    (120975412861, 1522409506152),
    (114102449026, 1522538374187),
    (103129293887, 1522729687044),
    (92570793947, 1522890556653),
    (85696836470, 1522987221777),
    (75628177974, 1523118568703),
    (64063904287, 1523244166305),
    (57189730595, 1523308611642),
    (48127035362, 1523387294344),
    (35487354245, 1523469549184),
    (28614036572, 1523501767869),
    (20625875426, 1523536409361),
    (6875292018, 1523566217182),
    (-6875292018, 1523566217182),
    (-20625875426, 1523536409361),
    (-28614036572, 1523501767869),
    (-35487354245, 1523469549184),
    (-48127035362, 1523387294344),
    (-57189730595, 1523308611642),
    (-64063904287, 1523244166305),
    (-75628177974, 1523118568703),
    (-85696836470, 1522987221777),
    (-92570793947, 1522890556653),
    (-103129293887, 1522729687044),
    (-114102449026, 1522538374187),
    (-120975412861, 1522409506152),
    (-130630374403, 1522219863355),
    (-142376841122, 1521963094474),
    (-149247330506, 1521802067507),
    (-158131411691, 1521588072918),
    (-170492488875, 1521262635443),
    (-177360742500, 1521069465683),
    (-185632398943, 1520833054781),
    (-198425543321, 1520438409281),
    (-205292069284, 1520213101431),
    (-213133330481, 1519953314773),
    (-224508512750, 1519550298402),
    (-245278210000, 1518782967000),
    (-258227939000, 1518297352000),
    (-281551473000, 1517313391000),
    (-305114055000, 1516208895000),
    (-328918963000, 1514981454000),
    (-349869742000, 1513802973000)] i

def polygonArea : ℝ := 3142575332998384317298978

def lowerRatio : ℝ := (633277 / 312500)

def targetProduct : ℝ := (995060339577608912653072445453 / 312500)

/-- One extra product unit gives a uniform strict gap above `lowerRatio`. -/
def certifiedProduct : ℝ := targetProduct + 1

structure Witness where
  lo : ℝ
  hi : ℝ
  i : Fin 64
  j : Fin 64
  k : Fin 64
  tau : ℝ

def edgePoint (w : Witness) : Point :=
  ((1 - w.tau) * (vertex w.k).1 + w.tau * (vertex (w.k + 1)).1,
   (1 - w.tau) * (vertex w.k).2 + w.tau * (vertex (w.k + 1)).2)

def x₀ (s : ℝ) (w : Witness) : ℝ := s * ((edgePoint w).1 - (vertex w.i).1)
def x₁ (s : ℝ) (w : Witness) : ℝ := s * ((edgePoint w).2 - (vertex w.i).2)
def y₀ (s : ℝ) (w : Witness) : ℝ := s * ((edgePoint w).2 - (vertex w.j).2)
def y₁ (s : ℝ) (w : Witness) : ℝ := -s * ((edgePoint w).1 - (vertex w.j).1)

def X (s : ℝ) (w : Witness) (t : ℝ) : ℝ := x₀ s w + x₁ s w * t
def Y (s : ℝ) (w : Witness) (t : ℝ) : ℝ := y₀ s w + y₁ s w * t
def Q (s : ℝ) (w : Witness) (t : ℝ) : ℝ :=
  X s w t * Y s w t - certifiedProduct * (1 + t ^ 2)

def RowChecked (s : ℝ) (w : Witness) : Prop :=
  w.lo < w.hi ∧ 0 ≤ w.tau ∧ w.tau ≤ 1 ∧
  0 ≤ X s w w.lo ∧ 0 ≤ X s w w.hi ∧
  0 ≤ Y s w w.lo ∧ 0 ≤ Y s w w.hi ∧
  x₁ s w * y₁ s w - certifiedProduct ≤ 0 ∧
  0 ≤ Q s w w.lo ∧ 0 ≤ Q s w w.hi

theorem checked_row_sound {s : ℝ} {w : Witness} (hw : RowChecked s w)
    {t : ℝ} (ht : w.lo ≤ t ∧ t ≤ w.hi) :
    0 ≤ X s w t ∧ 0 ≤ Y s w t ∧
      certifiedProduct * (1 + t ^ 2) ≤ X s w t * Y s w t := by
  rcases hw with ⟨hlh, _, _, hxl, hxh, hyl, hyh, ha, hql, hqh⟩
  have hql' : certifiedProduct * (1 + w.lo ^ 2) ≤ X s w w.lo * Y s w w.lo :=
    sub_nonneg.mp hql
  have hqh' : certifiedProduct * (1 + w.hi ^ 2) ≤ X s w w.hi * Y s w w.hi :=
    sub_nonneg.mp hqh
  exact UnrestrictedPentagonCertificates.affine_product_certificate
    hlh ht hxl hxh hyl hyh ha hql' hqh'

/-! ## Individual exact arithmetic proofs

Each theorem is an independent rational normalization of one literal row.
Keeping them separate prevents one monolithic 311-row tactic invocation.
-/

def row000 : Witness :=
  ⟨-1, 0, 0, 1, 2, 1⟩

theorem row000_checked : RowChecked (1) row000 := by
  norm_num [RowChecked, row000, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row001 : Witness :=
  ⟨0, (1 / 16), 0, 2, 3, 0⟩

theorem row001_checked : RowChecked (1) row001 := by
  norm_num [RowChecked, row001, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row002 : Witness :=
  ⟨(1 / 16), (1025 / 16384), 0, 2, 3, 0⟩

theorem row002_checked : RowChecked (1) row002 := by
  norm_num [RowChecked, row002, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row003 : Witness :=
  ⟨(1025 / 16384), (4101 / 65536), 0, 2, 3, 0⟩

theorem row003_checked : RowChecked (1) row003 := by
  norm_num [RowChecked, row003, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row004 : Witness :=
  ⟨(4101 / 65536), (8203 / 131072), 0, 2, 3, 0⟩

theorem row004_checked : RowChecked (1) row004 := by
  norm_num [RowChecked, row004, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row005 : Witness :=
  ⟨(8203 / 131072), (32813 / 524288), 0, 2, 3, 0⟩

theorem row005_checked : RowChecked (1) row005 := by
  norm_num [RowChecked, row005, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row006 : Witness :=
  ⟨(32813 / 524288), (131253 / 2097152), 0, 2, 3, 0⟩

theorem row006_checked : RowChecked (1) row006 := by
  norm_num [RowChecked, row006, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row007 : Witness :=
  ⟨(131253 / 2097152), (65627 / 1048576), 1, 2, 3, 0⟩

theorem row007_checked : RowChecked (1) row007 := by
  norm_num [RowChecked, row007, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row008 : Witness :=
  ⟨(65627 / 1048576), (16407 / 262144), 1, 2, 3, 0⟩

theorem row008_checked : RowChecked (1) row008 := by
  norm_num [RowChecked, row008, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row009 : Witness :=
  ⟨(16407 / 262144), (2051 / 32768), 1, 2, 3, 0⟩

theorem row009_checked : RowChecked (1) row009 := by
  norm_num [RowChecked, row009, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row010 : Witness :=
  ⟨(2051 / 32768), (513 / 8192), 1, 2, 3, 0⟩

theorem row010_checked : RowChecked (1) row010 := by
  norm_num [RowChecked, row010, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row011 : Witness :=
  ⟨(513 / 8192), (257 / 4096), 1, 2, 3, 0⟩

theorem row011_checked : RowChecked (1) row011 := by
  norm_num [RowChecked, row011, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row012 : Witness :=
  ⟨(257 / 4096), (129 / 2048), 1, 2, 3, 0⟩

theorem row012_checked : RowChecked (1) row012 := by
  norm_num [RowChecked, row012, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row013 : Witness :=
  ⟨(129 / 2048), (65 / 1024), 1, 2, 3, 0⟩

theorem row013_checked : RowChecked (1) row013 := by
  norm_num [RowChecked, row013, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row014 : Witness :=
  ⟨(65 / 1024), (33 / 512), 1, 2, 3, 0⟩

theorem row014_checked : RowChecked (1) row014 := by
  norm_num [RowChecked, row014, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row015 : Witness :=
  ⟨(33 / 512), (17 / 256), 1, 2, 3, 0⟩

theorem row015_checked : RowChecked (1) row015 := by
  norm_num [RowChecked, row015, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row016 : Witness :=
  ⟨(17 / 256), (9 / 128), 1, 2, 3, 0⟩

theorem row016_checked : RowChecked (1) row016 := by
  norm_num [RowChecked, row016, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row017 : Witness :=
  ⟨(9 / 128), (5 / 64), 1, 2, 3, 0⟩

theorem row017_checked : RowChecked (1) row017 := by
  norm_num [RowChecked, row017, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row018 : Witness :=
  ⟨(5 / 64), (3 / 32), 1, 2, 3, 0⟩

theorem row018_checked : RowChecked (1) row018 := by
  norm_num [RowChecked, row018, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row019 : Witness :=
  ⟨(3 / 32), (1 / 8), 1, 2, 3, 0⟩

theorem row019_checked : RowChecked (1) row019 := by
  norm_num [RowChecked, row019, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row020 : Witness :=
  ⟨(1 / 8), (1 / 4), 1, 2, 3, 0⟩

theorem row020_checked : RowChecked (1) row020 := by
  norm_num [RowChecked, row020, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row021 : Witness :=
  ⟨(1 / 4), (1 / 2), 1, 2, 3, 0⟩

theorem row021_checked : RowChecked (1) row021 := by
  norm_num [RowChecked, row021, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row022 : Witness :=
  ⟨(1 / 2), (9 / 16), 1, 2, 3, (315421 / 831560)⟩

theorem row022_checked : RowChecked (1) row022 := by
  norm_num [RowChecked, row022, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row023 : Witness :=
  ⟨(9 / 16), (5 / 8), 1, 2, 3, (557020 / 910117)⟩

theorem row023_checked : RowChecked (1) row023 := by
  norm_num [RowChecked, row023, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row024 : Witness :=
  ⟨(5 / 8), (21 / 32), 1, 2, 3, (208559 / 271526)⟩

theorem row024_checked : RowChecked (1) row024 := by
  norm_num [RowChecked, row024, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row025 : Witness :=
  ⟨(21 / 32), (11 / 16), 1, 2, 3, (234425 / 270988)⟩

theorem row025_checked : RowChecked (1) row025 := by
  norm_num [RowChecked, row025, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row026 : Witness :=
  ⟨(11 / 16), (45 / 64), 1, 2, 3, (559414 / 598555)⟩

theorem row026_checked : RowChecked (1) row026 := by
  norm_num [RowChecked, row026, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row027 : Witness :=
  ⟨(45 / 64), (23 / 32), 1, 2, 3, (352388 / 359733)⟩

theorem row027_checked : RowChecked (1) row027 := by
  norm_num [RowChecked, row027, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row028 : Witness :=
  ⟨(23 / 32), (47 / 64), 1, 2, 4, (260444 / 645259)⟩

theorem row028_checked : RowChecked (1) row028 := by
  norm_num [RowChecked, row028, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row029 : Witness :=
  ⟨(47 / 64), (3 / 4), 1, 2, 5, (217062 / 697499)⟩

theorem row029_checked : RowChecked (1) row029 := by
  norm_num [RowChecked, row029, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row030 : Witness :=
  ⟨(3 / 4), (49 / 64), 1, 2, 6, (15595 / 125088)⟩

theorem row030_checked : RowChecked (1) row030 := by
  norm_num [RowChecked, row030, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row031 : Witness :=
  ⟨(49 / 64), (25 / 32), 1, 2, 6, 1⟩

theorem row031_checked : RowChecked (1) row031 := by
  norm_num [RowChecked, row031, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row032 : Witness :=
  ⟨(25 / 32), (51 / 64), 1, 2, 7, 1⟩

theorem row032_checked : RowChecked (1) row032 := by
  norm_num [RowChecked, row032, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row033 : Witness :=
  ⟨(51 / 64), (205 / 256), 1, 2, 8, (188099 / 207728)⟩

theorem row033_checked : RowChecked (1) row033 := by
  norm_num [RowChecked, row033, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row034 : Witness :=
  ⟨(205 / 256), (103 / 128), 1, 2, 9, (196516 / 859427)⟩

theorem row034_checked : RowChecked (1) row034 := by
  norm_num [RowChecked, row034, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row035 : Witness :=
  ⟨(103 / 128), (413 / 512), 1, 2, 9, (184824 / 373759)⟩

theorem row035_checked : RowChecked (1) row035 := by
  norm_num [RowChecked, row035, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row036 : Witness :=
  ⟨(413 / 512), (827 / 1024), 1, 2, 9, (512779 / 817772)⟩

theorem row036_checked : RowChecked (1) row036 := by
  norm_num [RowChecked, row036, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row037 : Witness :=
  ⟨(827 / 1024), (1655 / 2048), 1, 2, 9, (661991 / 954948)⟩

theorem row037_checked : RowChecked (1) row037 := by
  norm_num [RowChecked, row037, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row038 : Witness :=
  ⟨(1655 / 2048), (207 / 256), 1, 2, 9, (268507 / 364173)⟩

theorem row038_checked : RowChecked (1) row038 := by
  norm_num [RowChecked, row038, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row039 : Witness :=
  ⟨(207 / 256), (1657 / 2048), 1, 2, 9, (776344 / 993577)⟩

theorem row039_checked : RowChecked (1) row039 := by
  norm_num [RowChecked, row039, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row040 : Witness :=
  ⟨(1657 / 2048), (829 / 1024), 1, 2, 9, (511846 / 620125)⟩

theorem row040_checked : RowChecked (1) row040 := by
  norm_num [RowChecked, row040, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row041 : Witness :=
  ⟨(829 / 1024), (1659 / 2048), 1, 2, 9, (787791 / 906139)⟩

theorem row041_checked : RowChecked (1) row041 := by
  norm_num [RowChecked, row041, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row042 : Witness :=
  ⟨(1659 / 2048), (415 / 512), 1, 2, 9, (598587 / 655363)⟩

theorem row042_checked : RowChecked (1) row042 := by
  norm_num [RowChecked, row042, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row043 : Witness :=
  ⟨(415 / 512), (13 / 16), 1, 2, 9, 1⟩

theorem row043_checked : RowChecked (1) row043 := by
  norm_num [RowChecked, row043, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row044 : Witness :=
  ⟨(13 / 16), (833 / 1024), 1, 2, 9, 1⟩

theorem row044_checked : RowChecked (1) row044 := by
  norm_num [RowChecked, row044, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row045 : Witness :=
  ⟨(833 / 1024), (417 / 512), 1, 2, 10, (16634 / 162217)⟩

theorem row045_checked : RowChecked (1) row045 := by
  norm_num [RowChecked, row045, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row046 : Witness :=
  ⟨(417 / 512), (1669 / 2048), 1, 2, 10, (141988 / 638391)⟩

theorem row046_checked : RowChecked (1) row046 := by
  norm_num [RowChecked, row046, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row047 : Witness :=
  ⟨(1669 / 2048), (835 / 1024), 1, 2, 10, (228767 / 756832)⟩

theorem row047_checked : RowChecked (1) row047 := by
  norm_num [RowChecked, row047, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row048 : Witness :=
  ⟨(835 / 1024), (1671 / 2048), 1, 2, 10, (342457 / 896312)⟩

theorem row048_checked : RowChecked (1) row048 := by
  norm_num [RowChecked, row048, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row049 : Witness :=
  ⟨(1671 / 2048), (209 / 256), 1, 2, 10, (418342 / 905839)⟩

theorem row049_checked : RowChecked (1) row049 := by
  norm_num [RowChecked, row049, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row050 : Witness :=
  ⟨(209 / 256), (1673 / 2048), 1, 2, 10, (429721 / 793526)⟩

theorem row050_checked : RowChecked (1) row050 := by
  norm_num [RowChecked, row050, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row051 : Witness :=
  ⟨(1673 / 2048), (837 / 1024), 1, 2, 10, (599463 / 965024)⟩

theorem row051_checked : RowChecked (1) row051 := by
  norm_num [RowChecked, row051, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row052 : Witness :=
  ⟨(837 / 1024), (419 / 512), 1, 2, 10, (681741 / 920548)⟩

theorem row052_checked : RowChecked (1) row052 := by
  norm_num [RowChecked, row052, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row053 : Witness :=
  ⟨(419 / 512), (105 / 128), 1, 2, 10, (824825 / 842488)⟩

theorem row053_checked : RowChecked (1) row053 := by
  norm_num [RowChecked, row053, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row054 : Witness :=
  ⟨(105 / 128), (421 / 512), 1, 2, 10, 1⟩

theorem row054_checked : RowChecked (1) row054 := by
  norm_num [RowChecked, row054, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row055 : Witness :=
  ⟨(421 / 512), (211 / 256), 1, 2, 11, (137197 / 966678)⟩

theorem row055_checked : RowChecked (1) row055 := by
  norm_num [RowChecked, row055, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row056 : Witness :=
  ⟨(211 / 256), (845 / 1024), 1, 2, 11, (372681 / 767005)⟩

theorem row056_checked : RowChecked (1) row056 := by
  norm_num [RowChecked, row056, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row057 : Witness :=
  ⟨(845 / 1024), (1691 / 2048), 1, 2, 11, (633440 / 963207)⟩

theorem row057_checked : RowChecked (1) row057 := by
  norm_num [RowChecked, row057, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row058 : Witness :=
  ⟨(1691 / 2048), (423 / 512), 1, 2, 11, (430383 / 557458)⟩

theorem row058_checked : RowChecked (1) row058 := by
  norm_num [RowChecked, row058, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row059 : Witness :=
  ⟨(423 / 512), (1693 / 2048), 1, 2, 11, (678743 / 765743)⟩

theorem row059_checked : RowChecked (1) row059 := by
  norm_num [RowChecked, row059, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row060 : Witness :=
  ⟨(1693 / 2048), (847 / 1024), 1, 2, 11, 1⟩

theorem row060_checked : RowChecked (1) row060 := by
  norm_num [RowChecked, row060, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row061 : Witness :=
  ⟨(847 / 1024), (1695 / 2048), 1, 2, 12, (1279 / 97826)⟩

theorem row061_checked : RowChecked (1) row061 := by
  norm_num [RowChecked, row061, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row062 : Witness :=
  ⟨(1695 / 2048), (53 / 64), 1, 2, 12, (4007 / 27938)⟩

theorem row062_checked : RowChecked (1) row062 := by
  norm_num [RowChecked, row062, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row063 : Witness :=
  ⟨(53 / 64), (1697 / 2048), 1, 2, 12, (136442 / 498517)⟩

theorem row063_checked : RowChecked (1) row063 := by
  norm_num [RowChecked, row063, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row064 : Witness :=
  ⟨(1697 / 2048), (849 / 1024), 1, 2, 12, (179984 / 445629)⟩

theorem row064_checked : RowChecked (1) row064 := by
  norm_num [RowChecked, row064, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row065 : Witness :=
  ⟨(849 / 1024), (425 / 512), 1, 2, 12, (304435 / 508216)⟩

theorem row065_checked : RowChecked (1) row065 := by
  norm_num [RowChecked, row065, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row066 : Witness :=
  ⟨(425 / 512), (213 / 256), 1, 2, 12, (593589 / 600329)⟩

theorem row066_checked : RowChecked (1) row066 := by
  norm_num [RowChecked, row066, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row067 : Witness :=
  ⟨(213 / 256), (427 / 512), 1, 2, 12, 1⟩

theorem row067_checked : RowChecked (1) row067 := by
  norm_num [RowChecked, row067, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row068 : Witness :=
  ⟨(427 / 512), (855 / 1024), 1, 2, 13, (54277 / 604073)⟩

theorem row068_checked : RowChecked (1) row068 := by
  norm_num [RowChecked, row068, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row069 : Witness :=
  ⟨(855 / 1024), (107 / 128), 1, 2, 13, (110939 / 485227)⟩

theorem row069_checked : RowChecked (1) row069 := by
  norm_num [RowChecked, row069, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row070 : Witness :=
  ⟨(107 / 128), (1713 / 2048), 1, 2, 13, (291847 / 877447)⟩

theorem row070_checked : RowChecked (1) row070 := by
  norm_num [RowChecked, row070, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row071 : Witness :=
  ⟨(1713 / 2048), (857 / 1024), 1, 2, 13, (386485 / 961706)⟩

theorem row071_checked : RowChecked (1) row071 := by
  norm_num [RowChecked, row071, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row072 : Witness :=
  ⟨(857 / 1024), (1715 / 2048), 1, 2, 13, (375431 / 796928)⟩

theorem row072_checked : RowChecked (1) row072 := by
  norm_num [RowChecked, row072, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row073 : Witness :=
  ⟨(1715 / 2048), (429 / 512), 1, 2, 13, (12642 / 23399)⟩

theorem row073_checked : RowChecked (1) row073 := by
  norm_num [RowChecked, row073, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row074 : Witness :=
  ⟨(429 / 512), (859 / 1024), 1, 2, 13, (585245 / 908802)⟩

theorem row074_checked : RowChecked (1) row074 := by
  norm_num [RowChecked, row074, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row075 : Witness :=
  ⟨(859 / 1024), (215 / 256), 1, 2, 13, (772167 / 987314)⟩

theorem row075_checked : RowChecked (1) row075 := by
  norm_num [RowChecked, row075, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row076 : Witness :=
  ⟨(215 / 256), (27 / 32), 1, 2, 13, 1⟩

theorem row076_checked : RowChecked (1) row076 := by
  norm_num [RowChecked, row076, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row077 : Witness :=
  ⟨(27 / 32), (433 / 512), 1, 2, 14, (10411 / 76288)⟩

theorem row077_checked : RowChecked (1) row077 := by
  norm_num [RowChecked, row077, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row078 : Witness :=
  ⟨(433 / 512), (867 / 1024), 1, 2, 14, (34035 / 74866)⟩

theorem row078_checked : RowChecked (1) row078 := by
  norm_num [RowChecked, row078, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row079 : Witness :=
  ⟨(867 / 1024), (1735 / 2048), 1, 2, 14, (420683 / 685743)⟩

theorem row079_checked : RowChecked (1) row079 := by
  norm_num [RowChecked, row079, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row080 : Witness :=
  ⟨(1735 / 2048), (217 / 256), 1, 2, 14, (659599 / 917005)⟩

theorem row080_checked : RowChecked (1) row080 := by
  norm_num [RowChecked, row080, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row081 : Witness :=
  ⟨(217 / 256), (1737 / 2048), 1, 2, 14, (370006 / 448459)⟩

theorem row081_checked : RowChecked (1) row081 := by
  norm_num [RowChecked, row081, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row082 : Witness :=
  ⟨(1737 / 2048), (869 / 1024), 1, 2, 14, (57025 / 61267)⟩

theorem row082_checked : RowChecked (1) row082 := by
  norm_num [RowChecked, row082, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row083 : Witness :=
  ⟨(869 / 1024), (435 / 512), 1, 2, 14, 1⟩

theorem row083_checked : RowChecked (1) row083 := by
  norm_num [RowChecked, row083, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row084 : Witness :=
  ⟨(435 / 512), (1741 / 2048), 1, 2, 15, (95657 / 739262)⟩

theorem row084_checked : RowChecked (1) row084 := by
  norm_num [RowChecked, row084, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row085 : Witness :=
  ⟨(1741 / 2048), (871 / 1024), 1, 2, 15, (8582 / 33469)⟩

theorem row085_checked : RowChecked (1) row085 := by
  norm_num [RowChecked, row085, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row086 : Witness :=
  ⟨(871 / 1024), (1743 / 2048), 1, 2, 15, (274195 / 715237)⟩

theorem row086_checked : RowChecked (1) row086 := by
  norm_num [RowChecked, row086, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row087 : Witness :=
  ⟨(1743 / 2048), (109 / 128), 1, 2, 15, (478845 / 938482)⟩

theorem row087_checked : RowChecked (1) row087 := by
  norm_num [RowChecked, row087, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row088 : Witness :=
  ⟨(109 / 128), (873 / 1024), 1, 2, 15, (572792 / 817807)⟩

theorem row088_checked : RowChecked (1) row088 := by
  norm_num [RowChecked, row088, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row089 : Witness :=
  ⟨(873 / 1024), (437 / 512), 1, 2, 15, (758883 / 795730)⟩

theorem row089_checked : RowChecked (1) row089 := by
  norm_num [RowChecked, row089, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row090 : Witness :=
  ⟨(437 / 512), (219 / 256), 1, 2, 15, 1⟩

theorem row090_checked : RowChecked (1) row090 := by
  norm_num [RowChecked, row090, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row091 : Witness :=
  ⟨(219 / 256), (877 / 1024), 1, 2, 16, (14437 / 550757)⟩

theorem row091_checked : RowChecked (1) row091 := by
  norm_num [RowChecked, row091, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row092 : Witness :=
  ⟨(877 / 1024), (439 / 512), 1, 2, 16, (112005 / 673154)⟩

theorem row092_checked : RowChecked (1) row092 := by
  norm_num [RowChecked, row092, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row093 : Witness :=
  ⟨(439 / 512), (1757 / 2048), 1, 2, 16, (154286 / 568457)⟩

theorem row093_checked : RowChecked (1) row093 := by
  norm_num [RowChecked, row093, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row094 : Witness :=
  ⟨(1757 / 2048), (879 / 1024), 1, 2, 16, (285040 / 834973)⟩

theorem row094_checked : RowChecked (1) row094 := by
  norm_num [RowChecked, row094, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row095 : Witness :=
  ⟨(879 / 1024), (1759 / 2048), 1, 2, 16, (207154 / 503657)⟩

theorem row095_checked : RowChecked (1) row095 := by
  norm_num [RowChecked, row095, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row096 : Witness :=
  ⟨(1759 / 2048), (55 / 64), 1, 2, 16, (32347 / 67224)⟩

theorem row096_checked : RowChecked (1) row096 := by
  norm_num [RowChecked, row096, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row097 : Witness :=
  ⟨(55 / 64), (1761 / 2048), 1, 2, 16, (439904 / 798339)⟩

theorem row097_checked : RowChecked (1) row097 := by
  norm_num [RowChecked, row097, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row098 : Witness :=
  ⟨(1761 / 2048), (881 / 1024), 1, 2, 16, (615463 / 991363)⟩

theorem row098_checked : RowChecked (1) row098 := by
  norm_num [RowChecked, row098, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row099 : Witness :=
  ⟨(881 / 1024), (441 / 512), 1, 2, 16, (569353 / 784827)⟩

theorem row099_checked : RowChecked (1) row099 := by
  norm_num [RowChecked, row099, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row100 : Witness :=
  ⟨(441 / 512), (221 / 256), 1, 2, 16, (159403 / 170589)⟩

theorem row100_checked : RowChecked (1) row100 := by
  norm_num [RowChecked, row100, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row101 : Witness :=
  ⟨(221 / 256), (111 / 128), 1, 2, 16, 1⟩

theorem row101_checked : RowChecked (1) row101 := by
  norm_num [RowChecked, row101, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row102 : Witness :=
  ⟨(111 / 128), (889 / 1024), 1, 2, 17, (311166 / 939895)⟩

theorem row102_checked : RowChecked (1) row102 := by
  norm_num [RowChecked, row102, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row103 : Witness :=
  ⟨(889 / 1024), (445 / 512), 1, 2, 17, (415261 / 793165)⟩

theorem row103_checked : RowChecked (1) row103 := by
  norm_num [RowChecked, row103, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row104 : Witness :=
  ⟨(445 / 512), (1781 / 2048), 1, 2, 17, (655253 / 981260)⟩

theorem row104_checked : RowChecked (1) row104 := by
  norm_num [RowChecked, row104, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row105 : Witness :=
  ⟨(1781 / 2048), (891 / 1024), 1, 2, 17, (64602 / 84575)⟩

theorem row105_checked : RowChecked (1) row105 := by
  norm_num [RowChecked, row105, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row106 : Witness :=
  ⟨(891 / 1024), (1783 / 2048), 1, 2, 17, (621289 / 722544)⟩

theorem row106_checked : RowChecked (1) row106 := by
  norm_num [RowChecked, row106, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row107 : Witness :=
  ⟨(1783 / 2048), (223 / 256), 1, 2, 17, (183001 / 191458)⟩

theorem row107_checked : RowChecked (1) row107 := by
  norm_num [RowChecked, row107, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row108 : Witness :=
  ⟨(223 / 256), (893 / 1024), 1, 2, 17, 1⟩

theorem row108_checked : RowChecked (1) row108 := by
  norm_num [RowChecked, row108, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row109 : Witness :=
  ⟨(893 / 1024), (1787 / 2048), 1, 2, 18, (42286 / 565281)⟩

theorem row109_checked : RowChecked (1) row109 := by
  norm_num [RowChecked, row109, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row110 : Witness :=
  ⟨(1787 / 2048), (447 / 512), 1, 2, 18, (60522 / 304685)⟩

theorem row110_checked : RowChecked (1) row110 := by
  norm_num [RowChecked, row110, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row111 : Witness :=
  ⟨(447 / 512), (1789 / 2048), 1, 2, 18, (214318 / 664759)⟩

theorem row111_checked : RowChecked (1) row111 := by
  norm_num [RowChecked, row111, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row112 : Witness :=
  ⟨(1789 / 2048), (895 / 1024), 1, 2, 18, (4638 / 10397)⟩

theorem row112_checked : RowChecked (1) row112 := by
  norm_num [RowChecked, row112, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row113 : Witness :=
  ⟨(895 / 1024), (7 / 8), 1, 2, 18, (36165 / 57269)⟩

theorem row113_checked : RowChecked (1) row113 := by
  norm_num [RowChecked, row113, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row114 : Witness :=
  ⟨(7 / 8), (225 / 256), 1, 2, 18, 1⟩

theorem row114_checked : RowChecked (1) row114 := by
  norm_num [RowChecked, row114, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row115 : Witness :=
  ⟨(225 / 256), (901 / 1024), 1, 2, 19, (162490 / 987511)⟩

theorem row115_checked : RowChecked (1) row115 := by
  norm_num [RowChecked, row115, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row116 : Witness :=
  ⟨(901 / 1024), (1803 / 2048), 1, 2, 19, (102126 / 375005)⟩

theorem row116_checked : RowChecked (1) row116 := by
  norm_num [RowChecked, row116, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row117 : Witness :=
  ⟨(1803 / 2048), (451 / 512), 1, 2, 19, (339303 / 985946)⟩

theorem row117_checked : RowChecked (1) row117 := by
  norm_num [RowChecked, row117, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row118 : Witness :=
  ⟨(451 / 512), (1805 / 2048), 1, 2, 19, (256908 / 617707)⟩

theorem row118_checked : RowChecked (1) row118 := by
  norm_num [RowChecked, row118, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row119 : Witness :=
  ⟨(1805 / 2048), (903 / 1024), 1, 2, 19, (235489 / 482924)⟩

theorem row119_checked : RowChecked (1) row119 := by
  norm_num [RowChecked, row119, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row120 : Witness :=
  ⟨(903 / 1024), (113 / 128), 1, 2, 19, (575303 / 966662)⟩

theorem row120_checked : RowChecked (1) row120 := by
  norm_num [RowChecked, row120, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row121 : Witness :=
  ⟨(113 / 128), (905 / 1024), 1, 2, 19, (726437 / 983863)⟩

theorem row121_checked : RowChecked (1) row121 := by
  norm_num [RowChecked, row121, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row122 : Witness :=
  ⟨(905 / 1024), (453 / 512), 1, 2, 19, (839432 / 952387)⟩

theorem row122_checked : RowChecked (1) row122 := by
  norm_num [RowChecked, row122, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row123 : Witness :=
  ⟨(453 / 512), (227 / 256), 1, 2, 19, 1⟩

theorem row123_checked : RowChecked (1) row123 := by
  norm_num [RowChecked, row123, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row124 : Witness :=
  ⟨(227 / 256), (455 / 512), 1, 2, 19, 1⟩

theorem row124_checked : RowChecked (1) row124 := by
  norm_num [RowChecked, row124, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row125 : Witness :=
  ⟨(455 / 512), (57 / 64), 1, 2, 20, (177094 / 777091)⟩

theorem row125_checked : RowChecked (1) row125 := by
  norm_num [RowChecked, row125, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row126 : Witness :=
  ⟨(57 / 64), (913 / 1024), 1, 2, 20, (419539 / 861236)⟩

theorem row126_checked : RowChecked (1) row126 := by
  norm_num [RowChecked, row126, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row127 : Witness :=
  ⟨(913 / 1024), (1827 / 2048), 1, 2, 20, (580891 / 942097)⟩

theorem row127_checked : RowChecked (1) row127 := by
  norm_num [RowChecked, row127, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row128 : Witness :=
  ⟨(1827 / 2048), (457 / 512), 1, 2, 20, (367692 / 523153)⟩

theorem row128_checked : RowChecked (1) row128 := by
  norm_num [RowChecked, row128, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row129 : Witness :=
  ⟨(457 / 512), (1829 / 2048), 1, 2, 20, (372991 / 472718)⟩

theorem row129_checked : RowChecked (1) row129 := by
  norm_num [RowChecked, row129, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row130 : Witness :=
  ⟨(1829 / 2048), (915 / 1024), 1, 2, 20, (714995 / 816966)⟩

theorem row130_checked : RowChecked (1) row130 := by
  norm_num [RowChecked, row130, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row131 : Witness :=
  ⟨(915 / 1024), (229 / 256), 1, 2, 20, 1⟩

theorem row131_checked : RowChecked (1) row131 := by
  norm_num [RowChecked, row131, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row132 : Witness :=
  ⟨(229 / 256), (917 / 1024), 1, 2, 20, 1⟩

theorem row132_checked : RowChecked (1) row132 := by
  norm_num [RowChecked, row132, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row133 : Witness :=
  ⟨(917 / 1024), (1835 / 2048), 1, 2, 21, (47303 / 472237)⟩

theorem row133_checked : RowChecked (1) row133 := by
  norm_num [RowChecked, row133, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row134 : Witness :=
  ⟨(1835 / 2048), (459 / 512), 1, 2, 21, (99318 / 449785)⟩

theorem row134_checked : RowChecked (1) row134 := by
  norm_num [RowChecked, row134, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row135 : Witness :=
  ⟨(459 / 512), (1837 / 2048), 1, 2, 21, (339259 / 993760)⟩

theorem row135_checked : RowChecked (1) row135 := by
  norm_num [RowChecked, row135, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row136 : Witness :=
  ⟨(1837 / 2048), (919 / 1024), 1, 2, 21, (275183 / 595764)⟩

theorem row136_checked : RowChecked (1) row136 := by
  norm_num [RowChecked, row136, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row137 : Witness :=
  ⟨(919 / 1024), (1839 / 2048), 1, 2, 21, (455195 / 781662)⟩

theorem row137_checked : RowChecked (1) row137 := by
  norm_num [RowChecked, row137, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row138 : Witness :=
  ⟨(1839 / 2048), (115 / 128), 1, 2, 21, (632123 / 899539)⟩

theorem row138_checked : RowChecked (1) row138 := by
  norm_num [RowChecked, row138, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row139 : Witness :=
  ⟨(115 / 128), (921 / 1024), 1, 2, 21, (130945 / 148269)⟩

theorem row139_checked : RowChecked (1) row139 := by
  norm_num [RowChecked, row139, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row140 : Witness :=
  ⟨(921 / 1024), (461 / 512), 1, 2, 21, 1⟩

theorem row140_checked : RowChecked (1) row140 := by
  norm_num [RowChecked, row140, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row141 : Witness :=
  ⟨(461 / 512), (923 / 1024), 1, 2, 21, 1⟩

theorem row141_checked : RowChecked (1) row141 := by
  norm_num [RowChecked, row141, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row142 : Witness :=
  ⟨(923 / 1024), (231 / 256), 1, 2, 22, (173 / 2319)⟩

theorem row142_checked : RowChecked (1) row142 := by
  norm_num [RowChecked, row142, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row143 : Witness :=
  ⟨(231 / 256), (1849 / 2048), 1, 2, 22, (20379 / 108869)⟩

theorem row143_checked : RowChecked (1) row143 := by
  norm_num [RowChecked, row143, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row144 : Witness :=
  ⟨(1849 / 2048), (925 / 1024), 1, 2, 22, (234801 / 895522)⟩

theorem row144_checked : RowChecked (1) row144 := by
  norm_num [RowChecked, row144, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row145 : Witness :=
  ⟨(925 / 1024), (1851 / 2048), 1, 2, 22, (235779 / 699310)⟩

theorem row145_checked : RowChecked (1) row145 := by
  norm_num [RowChecked, row145, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row146 : Witness :=
  ⟨(1851 / 2048), (463 / 512), 1, 2, 22, (319371 / 775016)⟩

theorem row146_checked : RowChecked (1) row146 := by
  norm_num [RowChecked, row146, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row147 : Witness :=
  ⟨(463 / 512), (1853 / 2048), 1, 2, 22, (136942 / 281215)⟩

theorem row147_checked : RowChecked (1) row147 := by
  norm_num [RowChecked, row147, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row148 : Witness :=
  ⟨(1853 / 2048), (927 / 1024), 1, 2, 22, (406234 / 723085)⟩

theorem row148_checked : RowChecked (1) row148 := by
  norm_num [RowChecked, row148, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row149 : Witness :=
  ⟨(927 / 1024), (29 / 32), 1, 2, 22, (529975 / 786323)⟩

theorem row149_checked : RowChecked (1) row149 := by
  norm_num [RowChecked, row149, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row150 : Witness :=
  ⟨(29 / 32), (465 / 512), 1, 2, 22, (866189 / 964485)⟩

theorem row150_checked : RowChecked (1) row150 := by
  norm_num [RowChecked, row150, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row151 : Witness :=
  ⟨(465 / 512), (233 / 256), 1, 2, 22, 1⟩

theorem row151_checked : RowChecked (1) row151 := by
  norm_num [RowChecked, row151, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row152 : Witness :=
  ⟨(233 / 256), (467 / 512), 1, 2, 22, 1⟩

theorem row152_checked : RowChecked (1) row152 := by
  norm_num [RowChecked, row152, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row153 : Witness :=
  ⟨(467 / 512), (935 / 1024), 1, 2, 23, (80309 / 368017)⟩

theorem row153_checked : RowChecked (1) row153 := by
  norm_num [RowChecked, row153, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row154 : Witness :=
  ⟨(935 / 1024), (117 / 128), 1, 2, 23, (109889 / 295067)⟩

theorem row154_checked : RowChecked (1) row154 := by
  norm_num [RowChecked, row154, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row155 : Witness :=
  ⟨(117 / 128), (1873 / 2048), 1, 2, 23, (483461 / 990780)⟩

theorem row155_checked : RowChecked (1) row155 := by
  norm_num [RowChecked, row155, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row156 : Witness :=
  ⟨(1873 / 2048), (937 / 1024), 1, 2, 23, (558357 / 988358)⟩

theorem row156_checked : RowChecked (1) row156 := by
  norm_num [RowChecked, row156, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row157 : Witness :=
  ⟨(937 / 1024), (1875 / 2048), 1, 2, 23, (474289 / 738922)⟩

theorem row157_checked : RowChecked (1) row157 := by
  norm_num [RowChecked, row157, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row158 : Witness :=
  ⟨(1875 / 2048), (469 / 512), 1, 2, 23, (703419 / 978661)⟩

theorem row158_checked : RowChecked (1) row158 := by
  norm_num [RowChecked, row158, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row159 : Witness :=
  ⟨(469 / 512), (1877 / 2048), 1, 2, 23, (508099 / 638632)⟩

theorem row159_checked : RowChecked (1) row159 := by
  norm_num [RowChecked, row159, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row160 : Witness :=
  ⟨(1877 / 2048), (939 / 1024), 1, 2, 23, (872053 / 999588)⟩

theorem row160_checked : RowChecked (1) row160 := by
  norm_num [RowChecked, row160, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row161 : Witness :=
  ⟨(939 / 1024), (235 / 256), 1, 2, 23, (57803 / 58532)⟩

theorem row161_checked : RowChecked (1) row161 := by
  norm_num [RowChecked, row161, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row162 : Witness :=
  ⟨(235 / 256), (471 / 512), 1, 2, 23, 1⟩

theorem row162_checked : RowChecked (1) row162 := by
  norm_num [RowChecked, row162, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row163 : Witness :=
  ⟨(471 / 512), (1885 / 2048), 1, 2, 24, (192373 / 979022)⟩

theorem row163_checked : RowChecked (1) row163 := by
  norm_num [RowChecked, row163, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row164 : Witness :=
  ⟨(1885 / 2048), (943 / 1024), 1, 2, 24, (286222 / 911559)⟩

theorem row164_checked : RowChecked (1) row164 := by
  norm_num [RowChecked, row164, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row165 : Witness :=
  ⟨(943 / 1024), (1887 / 2048), 1, 2, 24, (275005 / 637434)⟩

theorem row165_checked : RowChecked (1) row165 := by
  norm_num [RowChecked, row165, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row166 : Witness :=
  ⟨(1887 / 2048), (59 / 64), 1, 2, 24, (155112 / 282641)⟩

theorem row166_checked : RowChecked (1) row166 := by
  norm_num [RowChecked, row166, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row167 : Witness :=
  ⟨(59 / 64), (1889 / 2048), 1, 2, 24, (123079 / 184775)⟩

theorem row167_checked : RowChecked (1) row167 := by
  norm_num [RowChecked, row167, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row168 : Witness :=
  ⟨(1889 / 2048), (945 / 1024), 1, 2, 24, (549203 / 701099)⟩

theorem row168_checked : RowChecked (1) row168 := by
  norm_num [RowChecked, row168, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row169 : Witness :=
  ⟨(945 / 1024), (473 / 512), 1, 2, 24, (674426 / 703191)⟩

theorem row169_checked : RowChecked (1) row169 := by
  norm_num [RowChecked, row169, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row170 : Witness :=
  ⟨(473 / 512), (237 / 256), 1, 2, 24, 1⟩

theorem row170_checked : RowChecked (1) row170 := by
  norm_num [RowChecked, row170, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row171 : Witness :=
  ⟨(237 / 256), (1897 / 2048), 1, 2, 25, (88131 / 565615)⟩

theorem row171_checked : RowChecked (1) row171 := by
  norm_num [RowChecked, row171, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row172 : Witness :=
  ⟨(1897 / 2048), (949 / 1024), 1, 2, 25, (84727 / 359728)⟩

theorem row172_checked : RowChecked (1) row172 := by
  norm_num [RowChecked, row172, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row173 : Witness :=
  ⟨(949 / 1024), (1899 / 2048), 1, 2, 25, (242557 / 769523)⟩

theorem row173_checked : RowChecked (1) row173 := by
  norm_num [RowChecked, row173, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row174 : Witness :=
  ⟨(1899 / 2048), (475 / 512), 1, 2, 25, (291413 / 738062)⟩

theorem row174_checked : RowChecked (1) row174 := by
  norm_num [RowChecked, row174, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row175 : Witness :=
  ⟨(475 / 512), (951 / 1024), 1, 2, 25, (106155 / 206446)⟩

theorem row175_checked : RowChecked (1) row175 := by
  norm_num [RowChecked, row175, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row176 : Witness :=
  ⟨(951 / 1024), (119 / 128), 1, 2, 25, (409193 / 607824)⟩

theorem row176_checked : RowChecked (1) row176 := by
  norm_num [RowChecked, row176, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row177 : Witness :=
  ⟨(119 / 128), (477 / 512), 1, 2, 25, (13075 / 14346)⟩

theorem row177_checked : RowChecked (1) row177 := by
  norm_num [RowChecked, row177, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row178 : Witness :=
  ⟨(477 / 512), (239 / 256), 1, 2, 25, 1⟩

theorem row178_checked : RowChecked (1) row178 := by
  norm_num [RowChecked, row178, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row179 : Witness :=
  ⟨(239 / 256), (479 / 512), 1, 2, 25, 1⟩

theorem row179_checked : RowChecked (1) row179 := by
  norm_num [RowChecked, row179, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row180 : Witness :=
  ⟨(479 / 512), (959 / 1024), 1, 2, 26, (142772 / 702153)⟩

theorem row180_checked : RowChecked (1) row180 := by
  norm_num [RowChecked, row180, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row181 : Witness :=
  ⟨(959 / 1024), (15 / 16), 1, 2, 26, (271683 / 797524)⟩

theorem row181_checked : RowChecked (1) row181 := by
  norm_num [RowChecked, row181, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row182 : Witness :=
  ⟨(15 / 16), (1921 / 2048), 1, 2, 26, (235889 / 531814)⟩

theorem row182_checked : RowChecked (1) row182 := by
  norm_num [RowChecked, row182, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row183 : Witness :=
  ⟨(1921 / 2048), (961 / 1024), 1, 2, 26, (143100 / 279433)⟩

theorem row183_checked : RowChecked (1) row183 := by
  norm_num [RowChecked, row183, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row184 : Witness :=
  ⟨(961 / 1024), (1923 / 2048), 1, 2, 26, (252842 / 435465)⟩

theorem row184_checked : RowChecked (1) row184 := by
  norm_num [RowChecked, row184, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row185 : Witness :=
  ⟨(1923 / 2048), (481 / 512), 1, 2, 26, (37469 / 57724)⟩

theorem row185_checked : RowChecked (1) row185 := by
  norm_num [RowChecked, row185, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row186 : Witness :=
  ⟨(481 / 512), (1925 / 2048), 1, 2, 26, (59053 / 82298)⟩

theorem row186_checked : RowChecked (1) row186 := by
  norm_num [RowChecked, row186, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row187 : Witness :=
  ⟨(1925 / 2048), (963 / 1024), 1, 2, 26, (748423 / 952241)⟩

theorem row187_checked : RowChecked (1) row187 := by
  norm_num [RowChecked, row187, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row188 : Witness :=
  ⟨(963 / 1024), (241 / 256), 1, 2, 26, (678302 / 763419)⟩

theorem row188_checked : RowChecked (1) row188 := by
  norm_num [RowChecked, row188, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row189 : Witness :=
  ⟨(241 / 256), (483 / 512), 1, 2, 26, 1⟩

theorem row189_checked : RowChecked (1) row189 := by
  norm_num [RowChecked, row189, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row190 : Witness :=
  ⟨(483 / 512), (967 / 1024), 1, 2, 26, 1⟩

theorem row190_checked : RowChecked (1) row190 := by
  norm_num [RowChecked, row190, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row191 : Witness :=
  ⟨(967 / 1024), (121 / 128), 1, 2, 27, (6062 / 32889)⟩

theorem row191_checked : RowChecked (1) row191 := by
  norm_num [RowChecked, row191, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row192 : Witness :=
  ⟨(121 / 128), (1937 / 2048), 1, 2, 27, (336041 / 943914)⟩

theorem row192_checked : RowChecked (1) row192 := by
  norm_num [RowChecked, row192, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row193 : Witness :=
  ⟨(1937 / 2048), (969 / 1024), 1, 2, 27, (360915 / 767261)⟩

theorem row193_checked : RowChecked (1) row193 := by
  norm_num [RowChecked, row193, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row194 : Witness :=
  ⟨(969 / 1024), (1939 / 2048), 1, 2, 27, (80347 / 137411)⟩

theorem row194_checked : RowChecked (1) row194 := by
  norm_num [RowChecked, row194, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row195 : Witness :=
  ⟨(1939 / 2048), (485 / 512), 1, 2, 27, (565839 / 809513)⟩

theorem row195_checked : RowChecked (1) row195 := by
  norm_num [RowChecked, row195, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row196 : Witness :=
  ⟨(485 / 512), (1941 / 2048), 1, 2, 27, (792299 / 974305)⟩

theorem row196_checked : RowChecked (1) row196 := by
  norm_num [RowChecked, row196, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row197 : Witness :=
  ⟨(1941 / 2048), (971 / 1024), 1, 2, 27, (756083 / 815323)⟩

theorem row197_checked : RowChecked (1) row197 := by
  norm_num [RowChecked, row197, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row198 : Witness :=
  ⟨(971 / 1024), (243 / 256), 1, 2, 27, 1⟩

theorem row198_checked : RowChecked (1) row198 := by
  norm_num [RowChecked, row198, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row199 : Witness :=
  ⟨(243 / 256), (1945 / 2048), 1, 2, 28, (10499 / 931589)⟩

theorem row199_checked : RowChecked (1) row199 := by
  norm_num [RowChecked, row199, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row200 : Witness :=
  ⟨(1945 / 2048), (973 / 1024), 1, 2, 28, (97580 / 998973)⟩

theorem row200_checked : RowChecked (1) row200 := by
  norm_num [RowChecked, row200, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row201 : Witness :=
  ⟨(973 / 1024), (1947 / 2048), 1, 2, 28, (95503 / 518909)⟩

theorem row201_checked : RowChecked (1) row201 := by
  norm_num [RowChecked, row201, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row202 : Witness :=
  ⟨(1947 / 2048), (487 / 512), 1, 2, 28, (247933 / 917026)⟩

theorem row202_checked : RowChecked (1) row202 := by
  norm_num [RowChecked, row202, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row203 : Witness :=
  ⟨(487 / 512), (1949 / 2048), 1, 2, 28, (201311 / 564462)⟩

theorem row203_checked : RowChecked (1) row203 := by
  norm_num [RowChecked, row203, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row204 : Witness :=
  ⟨(1949 / 2048), (975 / 1024), 1, 2, 28, (298382 / 673741)⟩

theorem row204_checked : RowChecked (1) row204 := by
  norm_num [RowChecked, row204, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row205 : Witness :=
  ⟨(975 / 1024), (61 / 64), 1, 2, 28, (255229 / 446098)⟩

theorem row205_checked : RowChecked (1) row205 := by
  norm_num [RowChecked, row205, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row206 : Witness :=
  ⟨(61 / 64), (489 / 512), 1, 2, 28, (124297 / 149690)⟩

theorem row206_checked : RowChecked (1) row206 := by
  norm_num [RowChecked, row206, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row207 : Witness :=
  ⟨(489 / 512), (245 / 256), 1, 2, 28, 1⟩

theorem row207_checked : RowChecked (1) row207 := by
  norm_num [RowChecked, row207, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row208 : Witness :=
  ⟨(245 / 256), (491 / 512), 1, 2, 28, 1⟩

theorem row208_checked : RowChecked (1) row208 := by
  norm_num [RowChecked, row208, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row209 : Witness :=
  ⟨(491 / 512), (123 / 128), 1, 2, 29, (142295 / 782498)⟩

theorem row209_checked : RowChecked (1) row209 := by
  norm_num [RowChecked, row209, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row210 : Witness :=
  ⟨(123 / 128), (985 / 1024), 1, 2, 29, (171232 / 468339)⟩

theorem row210_checked : RowChecked (1) row210 := by
  norm_num [RowChecked, row210, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row211 : Witness :=
  ⟨(985 / 1024), (1971 / 2048), 1, 2, 29, (359286 / 785507)⟩

theorem row211_checked : RowChecked (1) row211 := by
  norm_num [RowChecked, row211, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row212 : Witness :=
  ⟨(1971 / 2048), (493 / 512), 1, 2, 29, (89737 / 173057)⟩

theorem row212_checked : RowChecked (1) row212 := by
  norm_num [RowChecked, row212, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row213 : Witness :=
  ⟨(493 / 512), (1973 / 2048), 1, 2, 29, (490575 / 846322)⟩

theorem row213_checked : RowChecked (1) row213 := by
  norm_num [RowChecked, row213, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row214 : Witness :=
  ⟨(1973 / 2048), (987 / 1024), 1, 2, 29, (428033 / 668030)⟩

theorem row214_checked : RowChecked (1) row214 := by
  norm_num [RowChecked, row214, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row215 : Witness :=
  ⟨(987 / 1024), (247 / 256), 1, 2, 29, (698603 / 953976)⟩

theorem row215_checked : RowChecked (1) row215 := by
  norm_num [RowChecked, row215, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row216 : Witness :=
  ⟨(247 / 256), (495 / 512), 1, 2, 29, (894783 / 977657)⟩

theorem row216_checked : RowChecked (1) row216 := by
  norm_num [RowChecked, row216, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row217 : Witness :=
  ⟨(495 / 512), (31 / 32), 1, 2, 29, 1⟩

theorem row217_checked : RowChecked (1) row217 := by
  norm_num [RowChecked, row217, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row218 : Witness :=
  ⟨(31 / 32), (497 / 512), 1, 2, 30, (31361 / 446511)⟩

theorem row218_checked : RowChecked (1) row218 := by
  norm_num [RowChecked, row218, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row219 : Witness :=
  ⟨(497 / 512), (995 / 1024), 1, 2, 30, (391499 / 967139)⟩

theorem row219_checked : RowChecked (1) row219 := by
  norm_num [RowChecked, row219, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row220 : Witness :=
  ⟨(995 / 1024), (1991 / 2048), 1, 2, 30, (566088 / 989849)⟩

theorem row220_checked : RowChecked (1) row220 := by
  norm_num [RowChecked, row220, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row221 : Witness :=
  ⟨(1991 / 2048), (249 / 256), 1, 2, 30, (606797 / 888146)⟩

theorem row221_checked : RowChecked (1) row221 := by
  norm_num [RowChecked, row221, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row222 : Witness :=
  ⟨(249 / 256), (1993 / 2048), 1, 2, 30, (505138 / 635805)⟩

theorem row222_checked : RowChecked (1) row222 := by
  norm_num [RowChecked, row222, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row223 : Witness :=
  ⟨(1993 / 2048), (997 / 1024), 1, 2, 30, (842624 / 930359)⟩

theorem row223_checked : RowChecked (1) row223 := by
  norm_num [RowChecked, row223, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row224 : Witness :=
  ⟨(997 / 1024), (499 / 512), 1, 2, 30, 1⟩

theorem row224_checked : RowChecked (1) row224 := by
  norm_num [RowChecked, row224, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row225 : Witness :=
  ⟨(499 / 512), (1997 / 2048), 1, 2, 31, (5697 / 60113)⟩

theorem row225_checked : RowChecked (1) row225 := by
  norm_num [RowChecked, row225, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row226 : Witness :=
  ⟨(1997 / 2048), (999 / 1024), 1, 2, 31, (24273 / 127570)⟩

theorem row226_checked : RowChecked (1) row226 := by
  norm_num [RowChecked, row226, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row227 : Witness :=
  ⟨(999 / 1024), (1999 / 2048), 1, 2, 31, (84121 / 294413)⟩

theorem row227_checked : RowChecked (1) row227 := by
  norm_num [RowChecked, row227, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row228 : Witness :=
  ⟨(1999 / 2048), (125 / 128), 1, 2, 31, (178501 / 468348)⟩

theorem row228_checked : RowChecked (1) row228 := by
  norm_num [RowChecked, row228, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row229 : Witness :=
  ⟨(125 / 128), (1001 / 1024), 1, 2, 31, (421329 / 803839)⟩

theorem row229_checked : RowChecked (1) row229 := by
  norm_num [RowChecked, row229, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row230 : Witness :=
  ⟨(1001 / 1024), (501 / 512), 1, 2, 31, (68869 / 96365)⟩

theorem row230_checked : RowChecked (1) row230 := by
  norm_num [RowChecked, row230, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row231 : Witness :=
  ⟨(501 / 512), (251 / 256), 1, 2, 31, 1⟩

theorem row231_checked : RowChecked (1) row231 := by
  norm_num [RowChecked, row231, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row232 : Witness :=
  ⟨(251 / 256), (63 / 64), 1, 2, 31, 1⟩

theorem row232_checked : RowChecked (1) row232 := by
  norm_num [RowChecked, row232, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row233 : Witness :=
  ⟨(63 / 64), (1009 / 1024), 1, 2, 32, (164051 / 789163)⟩

theorem row233_checked : RowChecked (1) row233 := by
  norm_num [RowChecked, row233, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row234 : Witness :=
  ⟨(1009 / 1024), (505 / 512), 1, 2, 32, (157672 / 496307)⟩

theorem row234_checked : RowChecked (1) row234 := by
  norm_num [RowChecked, row234, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row235 : Witness :=
  ⟨(505 / 512), (2021 / 2048), 1, 2, 32, (120879 / 302215)⟩

theorem row235_checked : RowChecked (1) row235 := by
  norm_num [RowChecked, row235, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row236 : Witness :=
  ⟨(2021 / 2048), (1011 / 1024), 1, 2, 32, (52388 / 115189)⟩

theorem row236_checked : RowChecked (1) row236 := by
  norm_num [RowChecked, row236, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row237 : Witness :=
  ⟨(1011 / 1024), (2023 / 2048), 1, 2, 32, (381824 / 749267)⟩

theorem row237_checked : RowChecked (1) row237 := by
  norm_num [RowChecked, row237, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row238 : Witness :=
  ⟨(2023 / 2048), (253 / 256), 1, 2, 32, (167659 / 297075)⟩

theorem row238_checked : RowChecked (1) row238 := by
  norm_num [RowChecked, row238, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row239 : Witness :=
  ⟨(253 / 256), (1013 / 1024), 1, 2, 32, (295989 / 457855)⟩

theorem row239_checked : RowChecked (1) row239 := by
  norm_num [RowChecked, row239, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row240 : Witness :=
  ⟨(1013 / 1024), (507 / 512), 1, 2, 32, (438876 / 580643)⟩

theorem row240_checked : RowChecked (1) row240 := by
  norm_num [RowChecked, row240, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row241 : Witness :=
  ⟨(507 / 512), (127 / 128), 1, 2, 32, (794941 / 864342)⟩

theorem row241_checked : RowChecked (1) row241 := by
  norm_num [RowChecked, row241, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row242 : Witness :=
  ⟨(127 / 128), (255 / 256), 1, 2, 32, 1⟩

theorem row242_checked : RowChecked (1) row242 := by
  norm_num [RowChecked, row242, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row243 : Witness :=
  ⟨(255 / 256), (511 / 512), 1, 2, 33, (100843 / 576531)⟩

theorem row243_checked : RowChecked (1) row243 := by
  norm_num [RowChecked, row243, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row244 : Witness :=
  ⟨(511 / 512), (1023 / 1024), 1, 2, 33, (164514 / 487339)⟩

theorem row244_checked : RowChecked (1) row244 := by
  norm_num [RowChecked, row244, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row245 : Witness :=
  ⟨(1023 / 1024), (2047 / 2048), 1, 2, 33, (150222 / 358681)⟩

theorem row245_checked : RowChecked (1) row245 := by
  norm_num [RowChecked, row245, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row246 : Witness :=
  ⟨(2047 / 2048), 1, 1, 2, 33, (353729 / 747927)⟩

theorem row246_checked : RowChecked (1) row246 := by
  norm_num [RowChecked, row246, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row247 : Witness :=
  ⟨-1, (-1 / 2), 2, 3, 0, (505667 / 671810)⟩

theorem row247_checked : RowChecked (-1) row247 := by
  norm_num [RowChecked, row247, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row248 : Witness :=
  ⟨(-1 / 2), (-1 / 4), 2, 3, 0, 1⟩

theorem row248_checked : RowChecked (-1) row248 := by
  norm_num [RowChecked, row248, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row249 : Witness :=
  ⟨(-1 / 4), (-1 / 8), 2, 3, 0, 1⟩

theorem row249_checked : RowChecked (-1) row249 := by
  norm_num [RowChecked, row249, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row250 : Witness :=
  ⟨(-1 / 8), (-1 / 16), 2, 3, 0, 1⟩

theorem row250_checked : RowChecked (-1) row250 := by
  norm_num [RowChecked, row250, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row251 : Witness :=
  ⟨(-1 / 16), (-31 / 512), 3, 3, 0, 1⟩

theorem row251_checked : RowChecked (-1) row251 := by
  norm_num [RowChecked, row251, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row252 : Witness :=
  ⟨(-31 / 512), (-123 / 2048), 3, 3, 0, 1⟩

theorem row252_checked : RowChecked (-1) row252 := by
  norm_num [RowChecked, row252, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row253 : Witness :=
  ⟨(-123 / 2048), (-245 / 4096), 3, 3, 0, 1⟩

theorem row253_checked : RowChecked (-1) row253 := by
  norm_num [RowChecked, row253, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row254 : Witness :=
  ⟨(-245 / 4096), (-979 / 16384), 3, 3, 0, 1⟩

theorem row254_checked : RowChecked (-1) row254 := by
  norm_num [RowChecked, row254, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row255 : Witness :=
  ⟨(-979 / 16384), (-3915 / 65536), 3, 3, 0, 1⟩

theorem row255_checked : RowChecked (-1) row255 := by
  norm_num [RowChecked, row255, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row256 : Witness :=
  ⟨(-3915 / 65536), (-1957 / 32768), 3, 4, 0, 1⟩

theorem row256_checked : RowChecked (-1) row256 := by
  norm_num [RowChecked, row256, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row257 : Witness :=
  ⟨(-1957 / 32768), (-489 / 8192), 3, 4, 0, 1⟩

theorem row257_checked : RowChecked (-1) row257 := by
  norm_num [RowChecked, row257, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row258 : Witness :=
  ⟨(-489 / 8192), (-61 / 1024), 3, 4, 0, 1⟩

theorem row258_checked : RowChecked (-1) row258 := by
  norm_num [RowChecked, row258, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row259 : Witness :=
  ⟨(-61 / 1024), (-15 / 256), 3, 4, 0, 1⟩

theorem row259_checked : RowChecked (-1) row259 := by
  norm_num [RowChecked, row259, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row260 : Witness :=
  ⟨(-15 / 256), (-29 / 512), 3, 4, 0, 1⟩

theorem row260_checked : RowChecked (-1) row260 := by
  norm_num [RowChecked, row260, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row261 : Witness :=
  ⟨(-29 / 512), (-231 / 4096), 3, 4, 0, 1⟩

theorem row261_checked : RowChecked (-1) row261 := by
  norm_num [RowChecked, row261, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row262 : Witness :=
  ⟨(-231 / 4096), (-461 / 8192), 3, 4, 0, 1⟩

theorem row262_checked : RowChecked (-1) row262 := by
  norm_num [RowChecked, row262, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row263 : Witness :=
  ⟨(-461 / 8192), (-1843 / 32768), 3, 4, 0, 1⟩

theorem row263_checked : RowChecked (-1) row263 := by
  norm_num [RowChecked, row263, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row264 : Witness :=
  ⟨(-1843 / 32768), (-921 / 16384), 3, 5, 0, 1⟩

theorem row264_checked : RowChecked (-1) row264 := by
  norm_num [RowChecked, row264, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row265 : Witness :=
  ⟨(-921 / 16384), (-115 / 2048), 3, 5, 0, 1⟩

theorem row265_checked : RowChecked (-1) row265 := by
  norm_num [RowChecked, row265, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row266 : Witness :=
  ⟨(-115 / 2048), (-57 / 1024), 3, 5, 0, 1⟩

theorem row266_checked : RowChecked (-1) row266 := by
  norm_num [RowChecked, row266, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row267 : Witness :=
  ⟨(-57 / 1024), (-7 / 128), 3, 5, 0, 1⟩

theorem row267_checked : RowChecked (-1) row267 := by
  norm_num [RowChecked, row267, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row268 : Witness :=
  ⟨(-7 / 128), (-27 / 512), 3, 5, 0, 1⟩

theorem row268_checked : RowChecked (-1) row268 := by
  norm_num [RowChecked, row268, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row269 : Witness :=
  ⟨(-27 / 512), (-53 / 1024), 3, 5, 0, 1⟩

theorem row269_checked : RowChecked (-1) row269 := by
  norm_num [RowChecked, row269, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row270 : Witness :=
  ⟨(-53 / 1024), (-423 / 8192), 3, 5, 0, 1⟩

theorem row270_checked : RowChecked (-1) row270 := by
  norm_num [RowChecked, row270, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row271 : Witness :=
  ⟨(-423 / 8192), (-845 / 16384), 3, 5, 0, 1⟩

theorem row271_checked : RowChecked (-1) row271 := by
  norm_num [RowChecked, row271, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row272 : Witness :=
  ⟨(-845 / 16384), (-3379 / 65536), 3, 5, 0, 1⟩

theorem row272_checked : RowChecked (-1) row272 := by
  norm_num [RowChecked, row272, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row273 : Witness :=
  ⟨(-3379 / 65536), (-1689 / 32768), 3, 6, 0, 1⟩

theorem row273_checked : RowChecked (-1) row273 := by
  norm_num [RowChecked, row273, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row274 : Witness :=
  ⟨(-1689 / 32768), (-211 / 4096), 3, 6, 0, 1⟩

theorem row274_checked : RowChecked (-1) row274 := by
  norm_num [RowChecked, row274, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row275 : Witness :=
  ⟨(-211 / 4096), (-105 / 2048), 3, 6, 0, 1⟩

theorem row275_checked : RowChecked (-1) row275 := by
  norm_num [RowChecked, row275, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row276 : Witness :=
  ⟨(-105 / 2048), (-13 / 256), 3, 6, 0, 1⟩

theorem row276_checked : RowChecked (-1) row276 := by
  norm_num [RowChecked, row276, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row277 : Witness :=
  ⟨(-13 / 256), (-3 / 64), 3, 6, 0, 1⟩

theorem row277_checked : RowChecked (-1) row277 := by
  norm_num [RowChecked, row277, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row278 : Witness :=
  ⟨(-3 / 64), (-11 / 256), 3, 7, 0, 1⟩

theorem row278_checked : RowChecked (-1) row278 := by
  norm_num [RowChecked, row278, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row279 : Witness :=
  ⟨(-11 / 256), (-87 / 2048), 3, 7, 0, 1⟩

theorem row279_checked : RowChecked (-1) row279 := by
  norm_num [RowChecked, row279, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row280 : Witness :=
  ⟨(-87 / 2048), (-173 / 4096), 3, 7, 0, 1⟩

theorem row280_checked : RowChecked (-1) row280 := by
  norm_num [RowChecked, row280, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row281 : Witness :=
  ⟨(-173 / 4096), (-1383 / 32768), 3, 7, 0, 1⟩

theorem row281_checked : RowChecked (-1) row281 := by
  norm_num [RowChecked, row281, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row282 : Witness :=
  ⟨(-1383 / 32768), (-2765 / 65536), 3, 7, 0, 1⟩

theorem row282_checked : RowChecked (-1) row282 := by
  norm_num [RowChecked, row282, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row283 : Witness :=
  ⟨(-2765 / 65536), (-691 / 16384), 3, 8, 0, 1⟩

theorem row283_checked : RowChecked (-1) row283 := by
  norm_num [RowChecked, row283, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row284 : Witness :=
  ⟨(-691 / 16384), (-345 / 8192), 3, 8, 0, 1⟩

theorem row284_checked : RowChecked (-1) row284 := by
  norm_num [RowChecked, row284, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row285 : Witness :=
  ⟨(-345 / 8192), (-43 / 1024), 3, 8, 0, 1⟩

theorem row285_checked : RowChecked (-1) row285 := by
  norm_num [RowChecked, row285, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row286 : Witness :=
  ⟨(-43 / 1024), (-21 / 512), 3, 8, 0, 1⟩

theorem row286_checked : RowChecked (-1) row286 := by
  norm_num [RowChecked, row286, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row287 : Witness :=
  ⟨(-21 / 512), (-5 / 128), 3, 8, 0, 1⟩

theorem row287_checked : RowChecked (-1) row287 := by
  norm_num [RowChecked, row287, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row288 : Witness :=
  ⟨(-5 / 128), (-39 / 1024), 3, 8, 0, 1⟩

theorem row288_checked : RowChecked (-1) row288 := by
  norm_num [RowChecked, row288, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row289 : Witness :=
  ⟨(-39 / 1024), (-77 / 2048), 3, 8, 0, 1⟩

theorem row289_checked : RowChecked (-1) row289 := by
  norm_num [RowChecked, row289, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row290 : Witness :=
  ⟨(-77 / 2048), (-615 / 16384), 3, 8, 0, 1⟩

theorem row290_checked : RowChecked (-1) row290 := by
  norm_num [RowChecked, row290, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row291 : Witness :=
  ⟨(-615 / 16384), (-1229 / 32768), 3, 8, 0, 1⟩

theorem row291_checked : RowChecked (-1) row291 := by
  norm_num [RowChecked, row291, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row292 : Witness :=
  ⟨(-1229 / 32768), (-307 / 8192), 3, 9, 0, 1⟩

theorem row292_checked : RowChecked (-1) row292 := by
  norm_num [RowChecked, row292, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row293 : Witness :=
  ⟨(-307 / 8192), (-153 / 4096), 3, 9, 0, 1⟩

theorem row293_checked : RowChecked (-1) row293 := by
  norm_num [RowChecked, row293, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row294 : Witness :=
  ⟨(-153 / 4096), (-19 / 512), 3, 9, 0, 1⟩

theorem row294_checked : RowChecked (-1) row294 := by
  norm_num [RowChecked, row294, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row295 : Witness :=
  ⟨(-19 / 512), (-303 / 8192), 3, 9, 0, 1⟩

theorem row295_checked : RowChecked (-1) row295 := by
  norm_num [RowChecked, row295, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row296 : Witness :=
  ⟨(-303 / 8192), (-605 / 16384), 3, 9, 0, 1⟩

theorem row296_checked : RowChecked (-1) row296 := by
  norm_num [RowChecked, row296, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row297 : Witness :=
  ⟨(-605 / 16384), (-151 / 4096), 3, 10, 0, 1⟩

theorem row297_checked : RowChecked (-1) row297 := by
  norm_num [RowChecked, row297, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row298 : Witness :=
  ⟨(-151 / 4096), (-75 / 2048), 3, 10, 0, 1⟩

theorem row298_checked : RowChecked (-1) row298 := by
  norm_num [RowChecked, row298, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row299 : Witness :=
  ⟨(-75 / 2048), (-37 / 1024), 3, 10, 0, 1⟩

theorem row299_checked : RowChecked (-1) row299 := by
  norm_num [RowChecked, row299, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row300 : Witness :=
  ⟨(-37 / 1024), (-9 / 256), 3, 10, 0, 1⟩

theorem row300_checked : RowChecked (-1) row300 := by
  norm_num [RowChecked, row300, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row301 : Witness :=
  ⟨(-9 / 256), (-1 / 32), 3, 11, 0, 1⟩

theorem row301_checked : RowChecked (-1) row301 := by
  norm_num [RowChecked, row301, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row302 : Witness :=
  ⟨(-1 / 32), (-3 / 128), 3, 16, 0, 1⟩

theorem row302_checked : RowChecked (-1) row302 := by
  norm_num [RowChecked, row302, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row303 : Witness :=
  ⟨(-3 / 128), (-1 / 64), 3, 21, 0, 1⟩

theorem row303_checked : RowChecked (-1) row303 := by
  norm_num [RowChecked, row303, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row304 : Witness :=
  ⟨(-1 / 64), 0, 3, 29, 0, 1⟩

theorem row304_checked : RowChecked (-1) row304 := by
  norm_num [RowChecked, row304, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row305 : Witness :=
  ⟨0, (1 / 32), 3, 44, 0, 1⟩

theorem row305_checked : RowChecked (-1) row305 := by
  norm_num [RowChecked, row305, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row306 : Witness :=
  ⟨(1 / 32), (1 / 16), 3, 61, 0, 1⟩

theorem row306_checked : RowChecked (-1) row306 := by
  norm_num [RowChecked, row306, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row307 : Witness :=
  ⟨(1 / 16), (1 / 8), 3, 0, 1, 0⟩

theorem row307_checked : RowChecked (-1) row307 := by
  norm_num [RowChecked, row307, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row308 : Witness :=
  ⟨(1 / 8), (1 / 4), 3, 0, 1, 0⟩

theorem row308_checked : RowChecked (-1) row308 := by
  norm_num [RowChecked, row308, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row309 : Witness :=
  ⟨(1 / 4), (1 / 2), 3, 0, 1, 0⟩

theorem row309_checked : RowChecked (-1) row309 := by
  norm_num [RowChecked, row309, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def row310 : Witness :=
  ⟨(1 / 2), 1, 3, 0, 1, (214269 / 749974)⟩

theorem row310_checked : RowChecked (-1) row310 := by
  norm_num [RowChecked, row310, X, Y, Q, x₀, x₁, y₀, y₁,
    edgePoint, vertex, certifiedProduct, targetProduct]

def positiveRow (r : Fin 247) : Witness :=
  ![row000,
    row001,
    row002,
    row003,
    row004,
    row005,
    row006,
    row007,
    row008,
    row009,
    row010,
    row011,
    row012,
    row013,
    row014,
    row015,
    row016,
    row017,
    row018,
    row019,
    row020,
    row021,
    row022,
    row023,
    row024,
    row025,
    row026,
    row027,
    row028,
    row029,
    row030,
    row031,
    row032,
    row033,
    row034,
    row035,
    row036,
    row037,
    row038,
    row039,
    row040,
    row041,
    row042,
    row043,
    row044,
    row045,
    row046,
    row047,
    row048,
    row049,
    row050,
    row051,
    row052,
    row053,
    row054,
    row055,
    row056,
    row057,
    row058,
    row059,
    row060,
    row061,
    row062,
    row063,
    row064,
    row065,
    row066,
    row067,
    row068,
    row069,
    row070,
    row071,
    row072,
    row073,
    row074,
    row075,
    row076,
    row077,
    row078,
    row079,
    row080,
    row081,
    row082,
    row083,
    row084,
    row085,
    row086,
    row087,
    row088,
    row089,
    row090,
    row091,
    row092,
    row093,
    row094,
    row095,
    row096,
    row097,
    row098,
    row099,
    row100,
    row101,
    row102,
    row103,
    row104,
    row105,
    row106,
    row107,
    row108,
    row109,
    row110,
    row111,
    row112,
    row113,
    row114,
    row115,
    row116,
    row117,
    row118,
    row119,
    row120,
    row121,
    row122,
    row123,
    row124,
    row125,
    row126,
    row127,
    row128,
    row129,
    row130,
    row131,
    row132,
    row133,
    row134,
    row135,
    row136,
    row137,
    row138,
    row139,
    row140,
    row141,
    row142,
    row143,
    row144,
    row145,
    row146,
    row147,
    row148,
    row149,
    row150,
    row151,
    row152,
    row153,
    row154,
    row155,
    row156,
    row157,
    row158,
    row159,
    row160,
    row161,
    row162,
    row163,
    row164,
    row165,
    row166,
    row167,
    row168,
    row169,
    row170,
    row171,
    row172,
    row173,
    row174,
    row175,
    row176,
    row177,
    row178,
    row179,
    row180,
    row181,
    row182,
    row183,
    row184,
    row185,
    row186,
    row187,
    row188,
    row189,
    row190,
    row191,
    row192,
    row193,
    row194,
    row195,
    row196,
    row197,
    row198,
    row199,
    row200,
    row201,
    row202,
    row203,
    row204,
    row205,
    row206,
    row207,
    row208,
    row209,
    row210,
    row211,
    row212,
    row213,
    row214,
    row215,
    row216,
    row217,
    row218,
    row219,
    row220,
    row221,
    row222,
    row223,
    row224,
    row225,
    row226,
    row227,
    row228,
    row229,
    row230,
    row231,
    row232,
    row233,
    row234,
    row235,
    row236,
    row237,
    row238,
    row239,
    row240,
    row241,
    row242,
    row243,
    row244,
    row245,
    row246] r

theorem positive_rows_checked (r : Fin 247) :
    RowChecked (1) (positiveRow r) := by
  fin_cases r
  · exact row000_checked
  · exact row001_checked
  · exact row002_checked
  · exact row003_checked
  · exact row004_checked
  · exact row005_checked
  · exact row006_checked
  · exact row007_checked
  · exact row008_checked
  · exact row009_checked
  · exact row010_checked
  · exact row011_checked
  · exact row012_checked
  · exact row013_checked
  · exact row014_checked
  · exact row015_checked
  · exact row016_checked
  · exact row017_checked
  · exact row018_checked
  · exact row019_checked
  · exact row020_checked
  · exact row021_checked
  · exact row022_checked
  · exact row023_checked
  · exact row024_checked
  · exact row025_checked
  · exact row026_checked
  · exact row027_checked
  · exact row028_checked
  · exact row029_checked
  · exact row030_checked
  · exact row031_checked
  · exact row032_checked
  · exact row033_checked
  · exact row034_checked
  · exact row035_checked
  · exact row036_checked
  · exact row037_checked
  · exact row038_checked
  · exact row039_checked
  · exact row040_checked
  · exact row041_checked
  · exact row042_checked
  · exact row043_checked
  · exact row044_checked
  · exact row045_checked
  · exact row046_checked
  · exact row047_checked
  · exact row048_checked
  · exact row049_checked
  · exact row050_checked
  · exact row051_checked
  · exact row052_checked
  · exact row053_checked
  · exact row054_checked
  · exact row055_checked
  · exact row056_checked
  · exact row057_checked
  · exact row058_checked
  · exact row059_checked
  · exact row060_checked
  · exact row061_checked
  · exact row062_checked
  · exact row063_checked
  · exact row064_checked
  · exact row065_checked
  · exact row066_checked
  · exact row067_checked
  · exact row068_checked
  · exact row069_checked
  · exact row070_checked
  · exact row071_checked
  · exact row072_checked
  · exact row073_checked
  · exact row074_checked
  · exact row075_checked
  · exact row076_checked
  · exact row077_checked
  · exact row078_checked
  · exact row079_checked
  · exact row080_checked
  · exact row081_checked
  · exact row082_checked
  · exact row083_checked
  · exact row084_checked
  · exact row085_checked
  · exact row086_checked
  · exact row087_checked
  · exact row088_checked
  · exact row089_checked
  · exact row090_checked
  · exact row091_checked
  · exact row092_checked
  · exact row093_checked
  · exact row094_checked
  · exact row095_checked
  · exact row096_checked
  · exact row097_checked
  · exact row098_checked
  · exact row099_checked
  · exact row100_checked
  · exact row101_checked
  · exact row102_checked
  · exact row103_checked
  · exact row104_checked
  · exact row105_checked
  · exact row106_checked
  · exact row107_checked
  · exact row108_checked
  · exact row109_checked
  · exact row110_checked
  · exact row111_checked
  · exact row112_checked
  · exact row113_checked
  · exact row114_checked
  · exact row115_checked
  · exact row116_checked
  · exact row117_checked
  · exact row118_checked
  · exact row119_checked
  · exact row120_checked
  · exact row121_checked
  · exact row122_checked
  · exact row123_checked
  · exact row124_checked
  · exact row125_checked
  · exact row126_checked
  · exact row127_checked
  · exact row128_checked
  · exact row129_checked
  · exact row130_checked
  · exact row131_checked
  · exact row132_checked
  · exact row133_checked
  · exact row134_checked
  · exact row135_checked
  · exact row136_checked
  · exact row137_checked
  · exact row138_checked
  · exact row139_checked
  · exact row140_checked
  · exact row141_checked
  · exact row142_checked
  · exact row143_checked
  · exact row144_checked
  · exact row145_checked
  · exact row146_checked
  · exact row147_checked
  · exact row148_checked
  · exact row149_checked
  · exact row150_checked
  · exact row151_checked
  · exact row152_checked
  · exact row153_checked
  · exact row154_checked
  · exact row155_checked
  · exact row156_checked
  · exact row157_checked
  · exact row158_checked
  · exact row159_checked
  · exact row160_checked
  · exact row161_checked
  · exact row162_checked
  · exact row163_checked
  · exact row164_checked
  · exact row165_checked
  · exact row166_checked
  · exact row167_checked
  · exact row168_checked
  · exact row169_checked
  · exact row170_checked
  · exact row171_checked
  · exact row172_checked
  · exact row173_checked
  · exact row174_checked
  · exact row175_checked
  · exact row176_checked
  · exact row177_checked
  · exact row178_checked
  · exact row179_checked
  · exact row180_checked
  · exact row181_checked
  · exact row182_checked
  · exact row183_checked
  · exact row184_checked
  · exact row185_checked
  · exact row186_checked
  · exact row187_checked
  · exact row188_checked
  · exact row189_checked
  · exact row190_checked
  · exact row191_checked
  · exact row192_checked
  · exact row193_checked
  · exact row194_checked
  · exact row195_checked
  · exact row196_checked
  · exact row197_checked
  · exact row198_checked
  · exact row199_checked
  · exact row200_checked
  · exact row201_checked
  · exact row202_checked
  · exact row203_checked
  · exact row204_checked
  · exact row205_checked
  · exact row206_checked
  · exact row207_checked
  · exact row208_checked
  · exact row209_checked
  · exact row210_checked
  · exact row211_checked
  · exact row212_checked
  · exact row213_checked
  · exact row214_checked
  · exact row215_checked
  · exact row216_checked
  · exact row217_checked
  · exact row218_checked
  · exact row219_checked
  · exact row220_checked
  · exact row221_checked
  · exact row222_checked
  · exact row223_checked
  · exact row224_checked
  · exact row225_checked
  · exact row226_checked
  · exact row227_checked
  · exact row228_checked
  · exact row229_checked
  · exact row230_checked
  · exact row231_checked
  · exact row232_checked
  · exact row233_checked
  · exact row234_checked
  · exact row235_checked
  · exact row236_checked
  · exact row237_checked
  · exact row238_checked
  · exact row239_checked
  · exact row240_checked
  · exact row241_checked
  · exact row242_checked
  · exact row243_checked
  · exact row244_checked
  · exact row245_checked
  · exact row246_checked

def negativeRow (r : Fin 64) : Witness :=
  ![row247,
    row248,
    row249,
    row250,
    row251,
    row252,
    row253,
    row254,
    row255,
    row256,
    row257,
    row258,
    row259,
    row260,
    row261,
    row262,
    row263,
    row264,
    row265,
    row266,
    row267,
    row268,
    row269,
    row270,
    row271,
    row272,
    row273,
    row274,
    row275,
    row276,
    row277,
    row278,
    row279,
    row280,
    row281,
    row282,
    row283,
    row284,
    row285,
    row286,
    row287,
    row288,
    row289,
    row290,
    row291,
    row292,
    row293,
    row294,
    row295,
    row296,
    row297,
    row298,
    row299,
    row300,
    row301,
    row302,
    row303,
    row304,
    row305,
    row306,
    row307,
    row308,
    row309,
    row310] r

theorem negative_rows_checked (r : Fin 64) :
    RowChecked (-1) (negativeRow r) := by
  fin_cases r
  · exact row247_checked
  · exact row248_checked
  · exact row249_checked
  · exact row250_checked
  · exact row251_checked
  · exact row252_checked
  · exact row253_checked
  · exact row254_checked
  · exact row255_checked
  · exact row256_checked
  · exact row257_checked
  · exact row258_checked
  · exact row259_checked
  · exact row260_checked
  · exact row261_checked
  · exact row262_checked
  · exact row263_checked
  · exact row264_checked
  · exact row265_checked
  · exact row266_checked
  · exact row267_checked
  · exact row268_checked
  · exact row269_checked
  · exact row270_checked
  · exact row271_checked
  · exact row272_checked
  · exact row273_checked
  · exact row274_checked
  · exact row275_checked
  · exact row276_checked
  · exact row277_checked
  · exact row278_checked
  · exact row279_checked
  · exact row280_checked
  · exact row281_checked
  · exact row282_checked
  · exact row283_checked
  · exact row284_checked
  · exact row285_checked
  · exact row286_checked
  · exact row287_checked
  · exact row288_checked
  · exact row289_checked
  · exact row290_checked
  · exact row291_checked
  · exact row292_checked
  · exact row293_checked
  · exact row294_checked
  · exact row295_checked
  · exact row296_checked
  · exact row297_checked
  · exact row298_checked
  · exact row299_checked
  · exact row300_checked
  · exact row301_checked
  · exact row302_checked
  · exact row303_checked
  · exact row304_checked
  · exact row305_checked
  · exact row306_checked
  · exact row307_checked
  · exact row308_checked
  · exact row309_checked
  · exact row310_checked

/-! ## Complete interval coverage

Successive exact endpoints agree. The last interval ends at one. Each case
uses the previous failed comparison as the next lower bound, so there is no
mesh approximation or gap between the certified intervals.
-/

theorem positive_chart_covered {t : ℝ} (hl : -1 ≤ t) (hh : t ≤ 1) :
    ∃ r : Fin 247, (positiveRow r).lo ≤ t ∧ t ≤ (positiveRow r).hi := by
  by_cases h0 : t ≤ 0
  · exact ⟨0, hl, h0⟩
  by_cases h1 : t ≤ (1 / 16)
  · exact ⟨1, le_of_lt (lt_of_not_ge h0), h1⟩
  by_cases h2 : t ≤ (1025 / 16384)
  · exact ⟨2, le_of_lt (lt_of_not_ge h1), h2⟩
  by_cases h3 : t ≤ (4101 / 65536)
  · exact ⟨3, le_of_lt (lt_of_not_ge h2), h3⟩
  by_cases h4 : t ≤ (8203 / 131072)
  · exact ⟨4, le_of_lt (lt_of_not_ge h3), h4⟩
  by_cases h5 : t ≤ (32813 / 524288)
  · exact ⟨5, le_of_lt (lt_of_not_ge h4), h5⟩
  by_cases h6 : t ≤ (131253 / 2097152)
  · exact ⟨6, le_of_lt (lt_of_not_ge h5), h6⟩
  by_cases h7 : t ≤ (65627 / 1048576)
  · exact ⟨7, le_of_lt (lt_of_not_ge h6), h7⟩
  by_cases h8 : t ≤ (16407 / 262144)
  · exact ⟨8, le_of_lt (lt_of_not_ge h7), h8⟩
  by_cases h9 : t ≤ (2051 / 32768)
  · exact ⟨9, le_of_lt (lt_of_not_ge h8), h9⟩
  by_cases h10 : t ≤ (513 / 8192)
  · exact ⟨10, le_of_lt (lt_of_not_ge h9), h10⟩
  by_cases h11 : t ≤ (257 / 4096)
  · exact ⟨11, le_of_lt (lt_of_not_ge h10), h11⟩
  by_cases h12 : t ≤ (129 / 2048)
  · exact ⟨12, le_of_lt (lt_of_not_ge h11), h12⟩
  by_cases h13 : t ≤ (65 / 1024)
  · exact ⟨13, le_of_lt (lt_of_not_ge h12), h13⟩
  by_cases h14 : t ≤ (33 / 512)
  · exact ⟨14, le_of_lt (lt_of_not_ge h13), h14⟩
  by_cases h15 : t ≤ (17 / 256)
  · exact ⟨15, le_of_lt (lt_of_not_ge h14), h15⟩
  by_cases h16 : t ≤ (9 / 128)
  · exact ⟨16, le_of_lt (lt_of_not_ge h15), h16⟩
  by_cases h17 : t ≤ (5 / 64)
  · exact ⟨17, le_of_lt (lt_of_not_ge h16), h17⟩
  by_cases h18 : t ≤ (3 / 32)
  · exact ⟨18, le_of_lt (lt_of_not_ge h17), h18⟩
  by_cases h19 : t ≤ (1 / 8)
  · exact ⟨19, le_of_lt (lt_of_not_ge h18), h19⟩
  by_cases h20 : t ≤ (1 / 4)
  · exact ⟨20, le_of_lt (lt_of_not_ge h19), h20⟩
  by_cases h21 : t ≤ (1 / 2)
  · exact ⟨21, le_of_lt (lt_of_not_ge h20), h21⟩
  by_cases h22 : t ≤ (9 / 16)
  · exact ⟨22, le_of_lt (lt_of_not_ge h21), h22⟩
  by_cases h23 : t ≤ (5 / 8)
  · exact ⟨23, le_of_lt (lt_of_not_ge h22), h23⟩
  by_cases h24 : t ≤ (21 / 32)
  · exact ⟨24, le_of_lt (lt_of_not_ge h23), h24⟩
  by_cases h25 : t ≤ (11 / 16)
  · exact ⟨25, le_of_lt (lt_of_not_ge h24), h25⟩
  by_cases h26 : t ≤ (45 / 64)
  · exact ⟨26, le_of_lt (lt_of_not_ge h25), h26⟩
  by_cases h27 : t ≤ (23 / 32)
  · exact ⟨27, le_of_lt (lt_of_not_ge h26), h27⟩
  by_cases h28 : t ≤ (47 / 64)
  · exact ⟨28, le_of_lt (lt_of_not_ge h27), h28⟩
  by_cases h29 : t ≤ (3 / 4)
  · exact ⟨29, le_of_lt (lt_of_not_ge h28), h29⟩
  by_cases h30 : t ≤ (49 / 64)
  · exact ⟨30, le_of_lt (lt_of_not_ge h29), h30⟩
  by_cases h31 : t ≤ (25 / 32)
  · exact ⟨31, le_of_lt (lt_of_not_ge h30), h31⟩
  by_cases h32 : t ≤ (51 / 64)
  · exact ⟨32, le_of_lt (lt_of_not_ge h31), h32⟩
  by_cases h33 : t ≤ (205 / 256)
  · exact ⟨33, le_of_lt (lt_of_not_ge h32), h33⟩
  by_cases h34 : t ≤ (103 / 128)
  · exact ⟨34, le_of_lt (lt_of_not_ge h33), h34⟩
  by_cases h35 : t ≤ (413 / 512)
  · exact ⟨35, le_of_lt (lt_of_not_ge h34), h35⟩
  by_cases h36 : t ≤ (827 / 1024)
  · exact ⟨36, le_of_lt (lt_of_not_ge h35), h36⟩
  by_cases h37 : t ≤ (1655 / 2048)
  · exact ⟨37, le_of_lt (lt_of_not_ge h36), h37⟩
  by_cases h38 : t ≤ (207 / 256)
  · exact ⟨38, le_of_lt (lt_of_not_ge h37), h38⟩
  by_cases h39 : t ≤ (1657 / 2048)
  · exact ⟨39, le_of_lt (lt_of_not_ge h38), h39⟩
  by_cases h40 : t ≤ (829 / 1024)
  · exact ⟨40, le_of_lt (lt_of_not_ge h39), h40⟩
  by_cases h41 : t ≤ (1659 / 2048)
  · exact ⟨41, le_of_lt (lt_of_not_ge h40), h41⟩
  by_cases h42 : t ≤ (415 / 512)
  · exact ⟨42, le_of_lt (lt_of_not_ge h41), h42⟩
  by_cases h43 : t ≤ (13 / 16)
  · exact ⟨43, le_of_lt (lt_of_not_ge h42), h43⟩
  by_cases h44 : t ≤ (833 / 1024)
  · exact ⟨44, le_of_lt (lt_of_not_ge h43), h44⟩
  by_cases h45 : t ≤ (417 / 512)
  · exact ⟨45, le_of_lt (lt_of_not_ge h44), h45⟩
  by_cases h46 : t ≤ (1669 / 2048)
  · exact ⟨46, le_of_lt (lt_of_not_ge h45), h46⟩
  by_cases h47 : t ≤ (835 / 1024)
  · exact ⟨47, le_of_lt (lt_of_not_ge h46), h47⟩
  by_cases h48 : t ≤ (1671 / 2048)
  · exact ⟨48, le_of_lt (lt_of_not_ge h47), h48⟩
  by_cases h49 : t ≤ (209 / 256)
  · exact ⟨49, le_of_lt (lt_of_not_ge h48), h49⟩
  by_cases h50 : t ≤ (1673 / 2048)
  · exact ⟨50, le_of_lt (lt_of_not_ge h49), h50⟩
  by_cases h51 : t ≤ (837 / 1024)
  · exact ⟨51, le_of_lt (lt_of_not_ge h50), h51⟩
  by_cases h52 : t ≤ (419 / 512)
  · exact ⟨52, le_of_lt (lt_of_not_ge h51), h52⟩
  by_cases h53 : t ≤ (105 / 128)
  · exact ⟨53, le_of_lt (lt_of_not_ge h52), h53⟩
  by_cases h54 : t ≤ (421 / 512)
  · exact ⟨54, le_of_lt (lt_of_not_ge h53), h54⟩
  by_cases h55 : t ≤ (211 / 256)
  · exact ⟨55, le_of_lt (lt_of_not_ge h54), h55⟩
  by_cases h56 : t ≤ (845 / 1024)
  · exact ⟨56, le_of_lt (lt_of_not_ge h55), h56⟩
  by_cases h57 : t ≤ (1691 / 2048)
  · exact ⟨57, le_of_lt (lt_of_not_ge h56), h57⟩
  by_cases h58 : t ≤ (423 / 512)
  · exact ⟨58, le_of_lt (lt_of_not_ge h57), h58⟩
  by_cases h59 : t ≤ (1693 / 2048)
  · exact ⟨59, le_of_lt (lt_of_not_ge h58), h59⟩
  by_cases h60 : t ≤ (847 / 1024)
  · exact ⟨60, le_of_lt (lt_of_not_ge h59), h60⟩
  by_cases h61 : t ≤ (1695 / 2048)
  · exact ⟨61, le_of_lt (lt_of_not_ge h60), h61⟩
  by_cases h62 : t ≤ (53 / 64)
  · exact ⟨62, le_of_lt (lt_of_not_ge h61), h62⟩
  by_cases h63 : t ≤ (1697 / 2048)
  · exact ⟨63, le_of_lt (lt_of_not_ge h62), h63⟩
  by_cases h64 : t ≤ (849 / 1024)
  · exact ⟨64, le_of_lt (lt_of_not_ge h63), h64⟩
  by_cases h65 : t ≤ (425 / 512)
  · exact ⟨65, le_of_lt (lt_of_not_ge h64), h65⟩
  by_cases h66 : t ≤ (213 / 256)
  · exact ⟨66, le_of_lt (lt_of_not_ge h65), h66⟩
  by_cases h67 : t ≤ (427 / 512)
  · exact ⟨67, le_of_lt (lt_of_not_ge h66), h67⟩
  by_cases h68 : t ≤ (855 / 1024)
  · exact ⟨68, le_of_lt (lt_of_not_ge h67), h68⟩
  by_cases h69 : t ≤ (107 / 128)
  · exact ⟨69, le_of_lt (lt_of_not_ge h68), h69⟩
  by_cases h70 : t ≤ (1713 / 2048)
  · exact ⟨70, le_of_lt (lt_of_not_ge h69), h70⟩
  by_cases h71 : t ≤ (857 / 1024)
  · exact ⟨71, le_of_lt (lt_of_not_ge h70), h71⟩
  by_cases h72 : t ≤ (1715 / 2048)
  · exact ⟨72, le_of_lt (lt_of_not_ge h71), h72⟩
  by_cases h73 : t ≤ (429 / 512)
  · exact ⟨73, le_of_lt (lt_of_not_ge h72), h73⟩
  by_cases h74 : t ≤ (859 / 1024)
  · exact ⟨74, le_of_lt (lt_of_not_ge h73), h74⟩
  by_cases h75 : t ≤ (215 / 256)
  · exact ⟨75, le_of_lt (lt_of_not_ge h74), h75⟩
  by_cases h76 : t ≤ (27 / 32)
  · exact ⟨76, le_of_lt (lt_of_not_ge h75), h76⟩
  by_cases h77 : t ≤ (433 / 512)
  · exact ⟨77, le_of_lt (lt_of_not_ge h76), h77⟩
  by_cases h78 : t ≤ (867 / 1024)
  · exact ⟨78, le_of_lt (lt_of_not_ge h77), h78⟩
  by_cases h79 : t ≤ (1735 / 2048)
  · exact ⟨79, le_of_lt (lt_of_not_ge h78), h79⟩
  by_cases h80 : t ≤ (217 / 256)
  · exact ⟨80, le_of_lt (lt_of_not_ge h79), h80⟩
  by_cases h81 : t ≤ (1737 / 2048)
  · exact ⟨81, le_of_lt (lt_of_not_ge h80), h81⟩
  by_cases h82 : t ≤ (869 / 1024)
  · exact ⟨82, le_of_lt (lt_of_not_ge h81), h82⟩
  by_cases h83 : t ≤ (435 / 512)
  · exact ⟨83, le_of_lt (lt_of_not_ge h82), h83⟩
  by_cases h84 : t ≤ (1741 / 2048)
  · exact ⟨84, le_of_lt (lt_of_not_ge h83), h84⟩
  by_cases h85 : t ≤ (871 / 1024)
  · exact ⟨85, le_of_lt (lt_of_not_ge h84), h85⟩
  by_cases h86 : t ≤ (1743 / 2048)
  · exact ⟨86, le_of_lt (lt_of_not_ge h85), h86⟩
  by_cases h87 : t ≤ (109 / 128)
  · exact ⟨87, le_of_lt (lt_of_not_ge h86), h87⟩
  by_cases h88 : t ≤ (873 / 1024)
  · exact ⟨88, le_of_lt (lt_of_not_ge h87), h88⟩
  by_cases h89 : t ≤ (437 / 512)
  · exact ⟨89, le_of_lt (lt_of_not_ge h88), h89⟩
  by_cases h90 : t ≤ (219 / 256)
  · exact ⟨90, le_of_lt (lt_of_not_ge h89), h90⟩
  by_cases h91 : t ≤ (877 / 1024)
  · exact ⟨91, le_of_lt (lt_of_not_ge h90), h91⟩
  by_cases h92 : t ≤ (439 / 512)
  · exact ⟨92, le_of_lt (lt_of_not_ge h91), h92⟩
  by_cases h93 : t ≤ (1757 / 2048)
  · exact ⟨93, le_of_lt (lt_of_not_ge h92), h93⟩
  by_cases h94 : t ≤ (879 / 1024)
  · exact ⟨94, le_of_lt (lt_of_not_ge h93), h94⟩
  by_cases h95 : t ≤ (1759 / 2048)
  · exact ⟨95, le_of_lt (lt_of_not_ge h94), h95⟩
  by_cases h96 : t ≤ (55 / 64)
  · exact ⟨96, le_of_lt (lt_of_not_ge h95), h96⟩
  by_cases h97 : t ≤ (1761 / 2048)
  · exact ⟨97, le_of_lt (lt_of_not_ge h96), h97⟩
  by_cases h98 : t ≤ (881 / 1024)
  · exact ⟨98, le_of_lt (lt_of_not_ge h97), h98⟩
  by_cases h99 : t ≤ (441 / 512)
  · exact ⟨99, le_of_lt (lt_of_not_ge h98), h99⟩
  by_cases h100 : t ≤ (221 / 256)
  · exact ⟨100, le_of_lt (lt_of_not_ge h99), h100⟩
  by_cases h101 : t ≤ (111 / 128)
  · exact ⟨101, le_of_lt (lt_of_not_ge h100), h101⟩
  by_cases h102 : t ≤ (889 / 1024)
  · exact ⟨102, le_of_lt (lt_of_not_ge h101), h102⟩
  by_cases h103 : t ≤ (445 / 512)
  · exact ⟨103, le_of_lt (lt_of_not_ge h102), h103⟩
  by_cases h104 : t ≤ (1781 / 2048)
  · exact ⟨104, le_of_lt (lt_of_not_ge h103), h104⟩
  by_cases h105 : t ≤ (891 / 1024)
  · exact ⟨105, le_of_lt (lt_of_not_ge h104), h105⟩
  by_cases h106 : t ≤ (1783 / 2048)
  · exact ⟨106, le_of_lt (lt_of_not_ge h105), h106⟩
  by_cases h107 : t ≤ (223 / 256)
  · exact ⟨107, le_of_lt (lt_of_not_ge h106), h107⟩
  by_cases h108 : t ≤ (893 / 1024)
  · exact ⟨108, le_of_lt (lt_of_not_ge h107), h108⟩
  by_cases h109 : t ≤ (1787 / 2048)
  · exact ⟨109, le_of_lt (lt_of_not_ge h108), h109⟩
  by_cases h110 : t ≤ (447 / 512)
  · exact ⟨110, le_of_lt (lt_of_not_ge h109), h110⟩
  by_cases h111 : t ≤ (1789 / 2048)
  · exact ⟨111, le_of_lt (lt_of_not_ge h110), h111⟩
  by_cases h112 : t ≤ (895 / 1024)
  · exact ⟨112, le_of_lt (lt_of_not_ge h111), h112⟩
  by_cases h113 : t ≤ (7 / 8)
  · exact ⟨113, le_of_lt (lt_of_not_ge h112), h113⟩
  by_cases h114 : t ≤ (225 / 256)
  · exact ⟨114, le_of_lt (lt_of_not_ge h113), h114⟩
  by_cases h115 : t ≤ (901 / 1024)
  · exact ⟨115, le_of_lt (lt_of_not_ge h114), h115⟩
  by_cases h116 : t ≤ (1803 / 2048)
  · exact ⟨116, le_of_lt (lt_of_not_ge h115), h116⟩
  by_cases h117 : t ≤ (451 / 512)
  · exact ⟨117, le_of_lt (lt_of_not_ge h116), h117⟩
  by_cases h118 : t ≤ (1805 / 2048)
  · exact ⟨118, le_of_lt (lt_of_not_ge h117), h118⟩
  by_cases h119 : t ≤ (903 / 1024)
  · exact ⟨119, le_of_lt (lt_of_not_ge h118), h119⟩
  by_cases h120 : t ≤ (113 / 128)
  · exact ⟨120, le_of_lt (lt_of_not_ge h119), h120⟩
  by_cases h121 : t ≤ (905 / 1024)
  · exact ⟨121, le_of_lt (lt_of_not_ge h120), h121⟩
  by_cases h122 : t ≤ (453 / 512)
  · exact ⟨122, le_of_lt (lt_of_not_ge h121), h122⟩
  by_cases h123 : t ≤ (227 / 256)
  · exact ⟨123, le_of_lt (lt_of_not_ge h122), h123⟩
  by_cases h124 : t ≤ (455 / 512)
  · exact ⟨124, le_of_lt (lt_of_not_ge h123), h124⟩
  by_cases h125 : t ≤ (57 / 64)
  · exact ⟨125, le_of_lt (lt_of_not_ge h124), h125⟩
  by_cases h126 : t ≤ (913 / 1024)
  · exact ⟨126, le_of_lt (lt_of_not_ge h125), h126⟩
  by_cases h127 : t ≤ (1827 / 2048)
  · exact ⟨127, le_of_lt (lt_of_not_ge h126), h127⟩
  by_cases h128 : t ≤ (457 / 512)
  · exact ⟨128, le_of_lt (lt_of_not_ge h127), h128⟩
  by_cases h129 : t ≤ (1829 / 2048)
  · exact ⟨129, le_of_lt (lt_of_not_ge h128), h129⟩
  by_cases h130 : t ≤ (915 / 1024)
  · exact ⟨130, le_of_lt (lt_of_not_ge h129), h130⟩
  by_cases h131 : t ≤ (229 / 256)
  · exact ⟨131, le_of_lt (lt_of_not_ge h130), h131⟩
  by_cases h132 : t ≤ (917 / 1024)
  · exact ⟨132, le_of_lt (lt_of_not_ge h131), h132⟩
  by_cases h133 : t ≤ (1835 / 2048)
  · exact ⟨133, le_of_lt (lt_of_not_ge h132), h133⟩
  by_cases h134 : t ≤ (459 / 512)
  · exact ⟨134, le_of_lt (lt_of_not_ge h133), h134⟩
  by_cases h135 : t ≤ (1837 / 2048)
  · exact ⟨135, le_of_lt (lt_of_not_ge h134), h135⟩
  by_cases h136 : t ≤ (919 / 1024)
  · exact ⟨136, le_of_lt (lt_of_not_ge h135), h136⟩
  by_cases h137 : t ≤ (1839 / 2048)
  · exact ⟨137, le_of_lt (lt_of_not_ge h136), h137⟩
  by_cases h138 : t ≤ (115 / 128)
  · exact ⟨138, le_of_lt (lt_of_not_ge h137), h138⟩
  by_cases h139 : t ≤ (921 / 1024)
  · exact ⟨139, le_of_lt (lt_of_not_ge h138), h139⟩
  by_cases h140 : t ≤ (461 / 512)
  · exact ⟨140, le_of_lt (lt_of_not_ge h139), h140⟩
  by_cases h141 : t ≤ (923 / 1024)
  · exact ⟨141, le_of_lt (lt_of_not_ge h140), h141⟩
  by_cases h142 : t ≤ (231 / 256)
  · exact ⟨142, le_of_lt (lt_of_not_ge h141), h142⟩
  by_cases h143 : t ≤ (1849 / 2048)
  · exact ⟨143, le_of_lt (lt_of_not_ge h142), h143⟩
  by_cases h144 : t ≤ (925 / 1024)
  · exact ⟨144, le_of_lt (lt_of_not_ge h143), h144⟩
  by_cases h145 : t ≤ (1851 / 2048)
  · exact ⟨145, le_of_lt (lt_of_not_ge h144), h145⟩
  by_cases h146 : t ≤ (463 / 512)
  · exact ⟨146, le_of_lt (lt_of_not_ge h145), h146⟩
  by_cases h147 : t ≤ (1853 / 2048)
  · exact ⟨147, le_of_lt (lt_of_not_ge h146), h147⟩
  by_cases h148 : t ≤ (927 / 1024)
  · exact ⟨148, le_of_lt (lt_of_not_ge h147), h148⟩
  by_cases h149 : t ≤ (29 / 32)
  · exact ⟨149, le_of_lt (lt_of_not_ge h148), h149⟩
  by_cases h150 : t ≤ (465 / 512)
  · exact ⟨150, le_of_lt (lt_of_not_ge h149), h150⟩
  by_cases h151 : t ≤ (233 / 256)
  · exact ⟨151, le_of_lt (lt_of_not_ge h150), h151⟩
  by_cases h152 : t ≤ (467 / 512)
  · exact ⟨152, le_of_lt (lt_of_not_ge h151), h152⟩
  by_cases h153 : t ≤ (935 / 1024)
  · exact ⟨153, le_of_lt (lt_of_not_ge h152), h153⟩
  by_cases h154 : t ≤ (117 / 128)
  · exact ⟨154, le_of_lt (lt_of_not_ge h153), h154⟩
  by_cases h155 : t ≤ (1873 / 2048)
  · exact ⟨155, le_of_lt (lt_of_not_ge h154), h155⟩
  by_cases h156 : t ≤ (937 / 1024)
  · exact ⟨156, le_of_lt (lt_of_not_ge h155), h156⟩
  by_cases h157 : t ≤ (1875 / 2048)
  · exact ⟨157, le_of_lt (lt_of_not_ge h156), h157⟩
  by_cases h158 : t ≤ (469 / 512)
  · exact ⟨158, le_of_lt (lt_of_not_ge h157), h158⟩
  by_cases h159 : t ≤ (1877 / 2048)
  · exact ⟨159, le_of_lt (lt_of_not_ge h158), h159⟩
  by_cases h160 : t ≤ (939 / 1024)
  · exact ⟨160, le_of_lt (lt_of_not_ge h159), h160⟩
  by_cases h161 : t ≤ (235 / 256)
  · exact ⟨161, le_of_lt (lt_of_not_ge h160), h161⟩
  by_cases h162 : t ≤ (471 / 512)
  · exact ⟨162, le_of_lt (lt_of_not_ge h161), h162⟩
  by_cases h163 : t ≤ (1885 / 2048)
  · exact ⟨163, le_of_lt (lt_of_not_ge h162), h163⟩
  by_cases h164 : t ≤ (943 / 1024)
  · exact ⟨164, le_of_lt (lt_of_not_ge h163), h164⟩
  by_cases h165 : t ≤ (1887 / 2048)
  · exact ⟨165, le_of_lt (lt_of_not_ge h164), h165⟩
  by_cases h166 : t ≤ (59 / 64)
  · exact ⟨166, le_of_lt (lt_of_not_ge h165), h166⟩
  by_cases h167 : t ≤ (1889 / 2048)
  · exact ⟨167, le_of_lt (lt_of_not_ge h166), h167⟩
  by_cases h168 : t ≤ (945 / 1024)
  · exact ⟨168, le_of_lt (lt_of_not_ge h167), h168⟩
  by_cases h169 : t ≤ (473 / 512)
  · exact ⟨169, le_of_lt (lt_of_not_ge h168), h169⟩
  by_cases h170 : t ≤ (237 / 256)
  · exact ⟨170, le_of_lt (lt_of_not_ge h169), h170⟩
  by_cases h171 : t ≤ (1897 / 2048)
  · exact ⟨171, le_of_lt (lt_of_not_ge h170), h171⟩
  by_cases h172 : t ≤ (949 / 1024)
  · exact ⟨172, le_of_lt (lt_of_not_ge h171), h172⟩
  by_cases h173 : t ≤ (1899 / 2048)
  · exact ⟨173, le_of_lt (lt_of_not_ge h172), h173⟩
  by_cases h174 : t ≤ (475 / 512)
  · exact ⟨174, le_of_lt (lt_of_not_ge h173), h174⟩
  by_cases h175 : t ≤ (951 / 1024)
  · exact ⟨175, le_of_lt (lt_of_not_ge h174), h175⟩
  by_cases h176 : t ≤ (119 / 128)
  · exact ⟨176, le_of_lt (lt_of_not_ge h175), h176⟩
  by_cases h177 : t ≤ (477 / 512)
  · exact ⟨177, le_of_lt (lt_of_not_ge h176), h177⟩
  by_cases h178 : t ≤ (239 / 256)
  · exact ⟨178, le_of_lt (lt_of_not_ge h177), h178⟩
  by_cases h179 : t ≤ (479 / 512)
  · exact ⟨179, le_of_lt (lt_of_not_ge h178), h179⟩
  by_cases h180 : t ≤ (959 / 1024)
  · exact ⟨180, le_of_lt (lt_of_not_ge h179), h180⟩
  by_cases h181 : t ≤ (15 / 16)
  · exact ⟨181, le_of_lt (lt_of_not_ge h180), h181⟩
  by_cases h182 : t ≤ (1921 / 2048)
  · exact ⟨182, le_of_lt (lt_of_not_ge h181), h182⟩
  by_cases h183 : t ≤ (961 / 1024)
  · exact ⟨183, le_of_lt (lt_of_not_ge h182), h183⟩
  by_cases h184 : t ≤ (1923 / 2048)
  · exact ⟨184, le_of_lt (lt_of_not_ge h183), h184⟩
  by_cases h185 : t ≤ (481 / 512)
  · exact ⟨185, le_of_lt (lt_of_not_ge h184), h185⟩
  by_cases h186 : t ≤ (1925 / 2048)
  · exact ⟨186, le_of_lt (lt_of_not_ge h185), h186⟩
  by_cases h187 : t ≤ (963 / 1024)
  · exact ⟨187, le_of_lt (lt_of_not_ge h186), h187⟩
  by_cases h188 : t ≤ (241 / 256)
  · exact ⟨188, le_of_lt (lt_of_not_ge h187), h188⟩
  by_cases h189 : t ≤ (483 / 512)
  · exact ⟨189, le_of_lt (lt_of_not_ge h188), h189⟩
  by_cases h190 : t ≤ (967 / 1024)
  · exact ⟨190, le_of_lt (lt_of_not_ge h189), h190⟩
  by_cases h191 : t ≤ (121 / 128)
  · exact ⟨191, le_of_lt (lt_of_not_ge h190), h191⟩
  by_cases h192 : t ≤ (1937 / 2048)
  · exact ⟨192, le_of_lt (lt_of_not_ge h191), h192⟩
  by_cases h193 : t ≤ (969 / 1024)
  · exact ⟨193, le_of_lt (lt_of_not_ge h192), h193⟩
  by_cases h194 : t ≤ (1939 / 2048)
  · exact ⟨194, le_of_lt (lt_of_not_ge h193), h194⟩
  by_cases h195 : t ≤ (485 / 512)
  · exact ⟨195, le_of_lt (lt_of_not_ge h194), h195⟩
  by_cases h196 : t ≤ (1941 / 2048)
  · exact ⟨196, le_of_lt (lt_of_not_ge h195), h196⟩
  by_cases h197 : t ≤ (971 / 1024)
  · exact ⟨197, le_of_lt (lt_of_not_ge h196), h197⟩
  by_cases h198 : t ≤ (243 / 256)
  · exact ⟨198, le_of_lt (lt_of_not_ge h197), h198⟩
  by_cases h199 : t ≤ (1945 / 2048)
  · exact ⟨199, le_of_lt (lt_of_not_ge h198), h199⟩
  by_cases h200 : t ≤ (973 / 1024)
  · exact ⟨200, le_of_lt (lt_of_not_ge h199), h200⟩
  by_cases h201 : t ≤ (1947 / 2048)
  · exact ⟨201, le_of_lt (lt_of_not_ge h200), h201⟩
  by_cases h202 : t ≤ (487 / 512)
  · exact ⟨202, le_of_lt (lt_of_not_ge h201), h202⟩
  by_cases h203 : t ≤ (1949 / 2048)
  · exact ⟨203, le_of_lt (lt_of_not_ge h202), h203⟩
  by_cases h204 : t ≤ (975 / 1024)
  · exact ⟨204, le_of_lt (lt_of_not_ge h203), h204⟩
  by_cases h205 : t ≤ (61 / 64)
  · exact ⟨205, le_of_lt (lt_of_not_ge h204), h205⟩
  by_cases h206 : t ≤ (489 / 512)
  · exact ⟨206, le_of_lt (lt_of_not_ge h205), h206⟩
  by_cases h207 : t ≤ (245 / 256)
  · exact ⟨207, le_of_lt (lt_of_not_ge h206), h207⟩
  by_cases h208 : t ≤ (491 / 512)
  · exact ⟨208, le_of_lt (lt_of_not_ge h207), h208⟩
  by_cases h209 : t ≤ (123 / 128)
  · exact ⟨209, le_of_lt (lt_of_not_ge h208), h209⟩
  by_cases h210 : t ≤ (985 / 1024)
  · exact ⟨210, le_of_lt (lt_of_not_ge h209), h210⟩
  by_cases h211 : t ≤ (1971 / 2048)
  · exact ⟨211, le_of_lt (lt_of_not_ge h210), h211⟩
  by_cases h212 : t ≤ (493 / 512)
  · exact ⟨212, le_of_lt (lt_of_not_ge h211), h212⟩
  by_cases h213 : t ≤ (1973 / 2048)
  · exact ⟨213, le_of_lt (lt_of_not_ge h212), h213⟩
  by_cases h214 : t ≤ (987 / 1024)
  · exact ⟨214, le_of_lt (lt_of_not_ge h213), h214⟩
  by_cases h215 : t ≤ (247 / 256)
  · exact ⟨215, le_of_lt (lt_of_not_ge h214), h215⟩
  by_cases h216 : t ≤ (495 / 512)
  · exact ⟨216, le_of_lt (lt_of_not_ge h215), h216⟩
  by_cases h217 : t ≤ (31 / 32)
  · exact ⟨217, le_of_lt (lt_of_not_ge h216), h217⟩
  by_cases h218 : t ≤ (497 / 512)
  · exact ⟨218, le_of_lt (lt_of_not_ge h217), h218⟩
  by_cases h219 : t ≤ (995 / 1024)
  · exact ⟨219, le_of_lt (lt_of_not_ge h218), h219⟩
  by_cases h220 : t ≤ (1991 / 2048)
  · exact ⟨220, le_of_lt (lt_of_not_ge h219), h220⟩
  by_cases h221 : t ≤ (249 / 256)
  · exact ⟨221, le_of_lt (lt_of_not_ge h220), h221⟩
  by_cases h222 : t ≤ (1993 / 2048)
  · exact ⟨222, le_of_lt (lt_of_not_ge h221), h222⟩
  by_cases h223 : t ≤ (997 / 1024)
  · exact ⟨223, le_of_lt (lt_of_not_ge h222), h223⟩
  by_cases h224 : t ≤ (499 / 512)
  · exact ⟨224, le_of_lt (lt_of_not_ge h223), h224⟩
  by_cases h225 : t ≤ (1997 / 2048)
  · exact ⟨225, le_of_lt (lt_of_not_ge h224), h225⟩
  by_cases h226 : t ≤ (999 / 1024)
  · exact ⟨226, le_of_lt (lt_of_not_ge h225), h226⟩
  by_cases h227 : t ≤ (1999 / 2048)
  · exact ⟨227, le_of_lt (lt_of_not_ge h226), h227⟩
  by_cases h228 : t ≤ (125 / 128)
  · exact ⟨228, le_of_lt (lt_of_not_ge h227), h228⟩
  by_cases h229 : t ≤ (1001 / 1024)
  · exact ⟨229, le_of_lt (lt_of_not_ge h228), h229⟩
  by_cases h230 : t ≤ (501 / 512)
  · exact ⟨230, le_of_lt (lt_of_not_ge h229), h230⟩
  by_cases h231 : t ≤ (251 / 256)
  · exact ⟨231, le_of_lt (lt_of_not_ge h230), h231⟩
  by_cases h232 : t ≤ (63 / 64)
  · exact ⟨232, le_of_lt (lt_of_not_ge h231), h232⟩
  by_cases h233 : t ≤ (1009 / 1024)
  · exact ⟨233, le_of_lt (lt_of_not_ge h232), h233⟩
  by_cases h234 : t ≤ (505 / 512)
  · exact ⟨234, le_of_lt (lt_of_not_ge h233), h234⟩
  by_cases h235 : t ≤ (2021 / 2048)
  · exact ⟨235, le_of_lt (lt_of_not_ge h234), h235⟩
  by_cases h236 : t ≤ (1011 / 1024)
  · exact ⟨236, le_of_lt (lt_of_not_ge h235), h236⟩
  by_cases h237 : t ≤ (2023 / 2048)
  · exact ⟨237, le_of_lt (lt_of_not_ge h236), h237⟩
  by_cases h238 : t ≤ (253 / 256)
  · exact ⟨238, le_of_lt (lt_of_not_ge h237), h238⟩
  by_cases h239 : t ≤ (1013 / 1024)
  · exact ⟨239, le_of_lt (lt_of_not_ge h238), h239⟩
  by_cases h240 : t ≤ (507 / 512)
  · exact ⟨240, le_of_lt (lt_of_not_ge h239), h240⟩
  by_cases h241 : t ≤ (127 / 128)
  · exact ⟨241, le_of_lt (lt_of_not_ge h240), h241⟩
  by_cases h242 : t ≤ (255 / 256)
  · exact ⟨242, le_of_lt (lt_of_not_ge h241), h242⟩
  by_cases h243 : t ≤ (511 / 512)
  · exact ⟨243, le_of_lt (lt_of_not_ge h242), h243⟩
  by_cases h244 : t ≤ (1023 / 1024)
  · exact ⟨244, le_of_lt (lt_of_not_ge h243), h244⟩
  by_cases h245 : t ≤ (2047 / 2048)
  · exact ⟨245, le_of_lt (lt_of_not_ge h244), h245⟩
  exact ⟨246, le_of_lt (lt_of_not_ge h245), hh⟩

theorem negative_chart_covered {t : ℝ} (hl : -1 ≤ t) (hh : t ≤ 1) :
    ∃ r : Fin 64, (negativeRow r).lo ≤ t ∧ t ≤ (negativeRow r).hi := by
  by_cases h0 : t ≤ (-1 / 2)
  · exact ⟨0, hl, h0⟩
  by_cases h1 : t ≤ (-1 / 4)
  · exact ⟨1, le_of_lt (lt_of_not_ge h0), h1⟩
  by_cases h2 : t ≤ (-1 / 8)
  · exact ⟨2, le_of_lt (lt_of_not_ge h1), h2⟩
  by_cases h3 : t ≤ (-1 / 16)
  · exact ⟨3, le_of_lt (lt_of_not_ge h2), h3⟩
  by_cases h4 : t ≤ (-31 / 512)
  · exact ⟨4, le_of_lt (lt_of_not_ge h3), h4⟩
  by_cases h5 : t ≤ (-123 / 2048)
  · exact ⟨5, le_of_lt (lt_of_not_ge h4), h5⟩
  by_cases h6 : t ≤ (-245 / 4096)
  · exact ⟨6, le_of_lt (lt_of_not_ge h5), h6⟩
  by_cases h7 : t ≤ (-979 / 16384)
  · exact ⟨7, le_of_lt (lt_of_not_ge h6), h7⟩
  by_cases h8 : t ≤ (-3915 / 65536)
  · exact ⟨8, le_of_lt (lt_of_not_ge h7), h8⟩
  by_cases h9 : t ≤ (-1957 / 32768)
  · exact ⟨9, le_of_lt (lt_of_not_ge h8), h9⟩
  by_cases h10 : t ≤ (-489 / 8192)
  · exact ⟨10, le_of_lt (lt_of_not_ge h9), h10⟩
  by_cases h11 : t ≤ (-61 / 1024)
  · exact ⟨11, le_of_lt (lt_of_not_ge h10), h11⟩
  by_cases h12 : t ≤ (-15 / 256)
  · exact ⟨12, le_of_lt (lt_of_not_ge h11), h12⟩
  by_cases h13 : t ≤ (-29 / 512)
  · exact ⟨13, le_of_lt (lt_of_not_ge h12), h13⟩
  by_cases h14 : t ≤ (-231 / 4096)
  · exact ⟨14, le_of_lt (lt_of_not_ge h13), h14⟩
  by_cases h15 : t ≤ (-461 / 8192)
  · exact ⟨15, le_of_lt (lt_of_not_ge h14), h15⟩
  by_cases h16 : t ≤ (-1843 / 32768)
  · exact ⟨16, le_of_lt (lt_of_not_ge h15), h16⟩
  by_cases h17 : t ≤ (-921 / 16384)
  · exact ⟨17, le_of_lt (lt_of_not_ge h16), h17⟩
  by_cases h18 : t ≤ (-115 / 2048)
  · exact ⟨18, le_of_lt (lt_of_not_ge h17), h18⟩
  by_cases h19 : t ≤ (-57 / 1024)
  · exact ⟨19, le_of_lt (lt_of_not_ge h18), h19⟩
  by_cases h20 : t ≤ (-7 / 128)
  · exact ⟨20, le_of_lt (lt_of_not_ge h19), h20⟩
  by_cases h21 : t ≤ (-27 / 512)
  · exact ⟨21, le_of_lt (lt_of_not_ge h20), h21⟩
  by_cases h22 : t ≤ (-53 / 1024)
  · exact ⟨22, le_of_lt (lt_of_not_ge h21), h22⟩
  by_cases h23 : t ≤ (-423 / 8192)
  · exact ⟨23, le_of_lt (lt_of_not_ge h22), h23⟩
  by_cases h24 : t ≤ (-845 / 16384)
  · exact ⟨24, le_of_lt (lt_of_not_ge h23), h24⟩
  by_cases h25 : t ≤ (-3379 / 65536)
  · exact ⟨25, le_of_lt (lt_of_not_ge h24), h25⟩
  by_cases h26 : t ≤ (-1689 / 32768)
  · exact ⟨26, le_of_lt (lt_of_not_ge h25), h26⟩
  by_cases h27 : t ≤ (-211 / 4096)
  · exact ⟨27, le_of_lt (lt_of_not_ge h26), h27⟩
  by_cases h28 : t ≤ (-105 / 2048)
  · exact ⟨28, le_of_lt (lt_of_not_ge h27), h28⟩
  by_cases h29 : t ≤ (-13 / 256)
  · exact ⟨29, le_of_lt (lt_of_not_ge h28), h29⟩
  by_cases h30 : t ≤ (-3 / 64)
  · exact ⟨30, le_of_lt (lt_of_not_ge h29), h30⟩
  by_cases h31 : t ≤ (-11 / 256)
  · exact ⟨31, le_of_lt (lt_of_not_ge h30), h31⟩
  by_cases h32 : t ≤ (-87 / 2048)
  · exact ⟨32, le_of_lt (lt_of_not_ge h31), h32⟩
  by_cases h33 : t ≤ (-173 / 4096)
  · exact ⟨33, le_of_lt (lt_of_not_ge h32), h33⟩
  by_cases h34 : t ≤ (-1383 / 32768)
  · exact ⟨34, le_of_lt (lt_of_not_ge h33), h34⟩
  by_cases h35 : t ≤ (-2765 / 65536)
  · exact ⟨35, le_of_lt (lt_of_not_ge h34), h35⟩
  by_cases h36 : t ≤ (-691 / 16384)
  · exact ⟨36, le_of_lt (lt_of_not_ge h35), h36⟩
  by_cases h37 : t ≤ (-345 / 8192)
  · exact ⟨37, le_of_lt (lt_of_not_ge h36), h37⟩
  by_cases h38 : t ≤ (-43 / 1024)
  · exact ⟨38, le_of_lt (lt_of_not_ge h37), h38⟩
  by_cases h39 : t ≤ (-21 / 512)
  · exact ⟨39, le_of_lt (lt_of_not_ge h38), h39⟩
  by_cases h40 : t ≤ (-5 / 128)
  · exact ⟨40, le_of_lt (lt_of_not_ge h39), h40⟩
  by_cases h41 : t ≤ (-39 / 1024)
  · exact ⟨41, le_of_lt (lt_of_not_ge h40), h41⟩
  by_cases h42 : t ≤ (-77 / 2048)
  · exact ⟨42, le_of_lt (lt_of_not_ge h41), h42⟩
  by_cases h43 : t ≤ (-615 / 16384)
  · exact ⟨43, le_of_lt (lt_of_not_ge h42), h43⟩
  by_cases h44 : t ≤ (-1229 / 32768)
  · exact ⟨44, le_of_lt (lt_of_not_ge h43), h44⟩
  by_cases h45 : t ≤ (-307 / 8192)
  · exact ⟨45, le_of_lt (lt_of_not_ge h44), h45⟩
  by_cases h46 : t ≤ (-153 / 4096)
  · exact ⟨46, le_of_lt (lt_of_not_ge h45), h46⟩
  by_cases h47 : t ≤ (-19 / 512)
  · exact ⟨47, le_of_lt (lt_of_not_ge h46), h47⟩
  by_cases h48 : t ≤ (-303 / 8192)
  · exact ⟨48, le_of_lt (lt_of_not_ge h47), h48⟩
  by_cases h49 : t ≤ (-605 / 16384)
  · exact ⟨49, le_of_lt (lt_of_not_ge h48), h49⟩
  by_cases h50 : t ≤ (-151 / 4096)
  · exact ⟨50, le_of_lt (lt_of_not_ge h49), h50⟩
  by_cases h51 : t ≤ (-75 / 2048)
  · exact ⟨51, le_of_lt (lt_of_not_ge h50), h51⟩
  by_cases h52 : t ≤ (-37 / 1024)
  · exact ⟨52, le_of_lt (lt_of_not_ge h51), h52⟩
  by_cases h53 : t ≤ (-9 / 256)
  · exact ⟨53, le_of_lt (lt_of_not_ge h52), h53⟩
  by_cases h54 : t ≤ (-1 / 32)
  · exact ⟨54, le_of_lt (lt_of_not_ge h53), h54⟩
  by_cases h55 : t ≤ (-3 / 128)
  · exact ⟨55, le_of_lt (lt_of_not_ge h54), h55⟩
  by_cases h56 : t ≤ (-1 / 64)
  · exact ⟨56, le_of_lt (lt_of_not_ge h55), h56⟩
  by_cases h57 : t ≤ 0
  · exact ⟨57, le_of_lt (lt_of_not_ge h56), h57⟩
  by_cases h58 : t ≤ (1 / 32)
  · exact ⟨58, le_of_lt (lt_of_not_ge h57), h58⟩
  by_cases h59 : t ≤ (1 / 16)
  · exact ⟨59, le_of_lt (lt_of_not_ge h58), h59⟩
  by_cases h60 : t ≤ (1 / 8)
  · exact ⟨60, le_of_lt (lt_of_not_ge h59), h60⟩
  by_cases h61 : t ≤ (1 / 4)
  · exact ⟨61, le_of_lt (lt_of_not_ge h60), h61⟩
  by_cases h62 : t ≤ (1 / 2)
  · exact ⟨62, le_of_lt (lt_of_not_ge h61), h62⟩
  exact ⟨63, le_of_lt (lt_of_not_ge h62), hh⟩

theorem chart_certificate {s t : ℝ} (hs : s = 1 ∨ s = -1)
    (hl : -1 ≤ t) (hh : t ≤ 1) :
    ∃ w : Witness, (0 ≤ w.tau ∧ w.tau ≤ 1) ∧
      0 ≤ X s w t ∧ 0 ≤ Y s w t ∧
      certifiedProduct * (1 + t ^ 2) ≤ X s w t * Y s w t := by
  rcases hs with rfl | rfl
  · obtain ⟨r, hrl, hrh⟩ := positive_chart_covered hl hh
    have hc := positive_rows_checked r
    have htau : 0 ≤ (positiveRow r).tau ∧ (positiveRow r).tau ≤ 1 :=
      ⟨hc.2.1, hc.2.2.1⟩
    exact ⟨positiveRow r, htau, checked_row_sound hc ⟨hrl, hrh⟩⟩
  · obtain ⟨r, hrl, hrh⟩ := negative_chart_covered hl hh
    have hc := negative_rows_checked r
    have htau : 0 ≤ (negativeRow r).tau ∧ (negativeRow r).tau ≤ 1 :=
      ⟨hc.2.1, hc.2.2.1⟩
    exact ⟨negativeRow r, htau, checked_row_sound hc ⟨hrl, hrh⟩⟩

/-! ## Normalization and geometric data interfaces -/

theorem normalized_dot_X (s : ℝ) (w : Witness) (t : ℝ) :
    UnrestrictedPentagonCertificates.dot
      (UnrestrictedPentagonCertificates.displacement (edgePoint w) (vertex w.i))
      (UnrestrictedPentagonCertificates.normalizedU s t) =
      X s w t / Real.sqrt (1 + t ^ 2) := by
  dsimp [UnrestrictedPentagonCertificates.dot,
    UnrestrictedPentagonCertificates.displacement,
    UnrestrictedPentagonCertificates.normalizedU, X, x₀, x₁]
  ring

theorem normalized_dot_Y (s : ℝ) (w : Witness) (t : ℝ) :
    UnrestrictedPentagonCertificates.dot
      (UnrestrictedPentagonCertificates.displacement (edgePoint w) (vertex w.j))
      (UnrestrictedPentagonCertificates.normalizedV s t) =
      Y s w t / Real.sqrt (1 + t ^ 2) := by
  dsimp [UnrestrictedPentagonCertificates.dot,
    UnrestrictedPentagonCertificates.displacement,
    UnrestrictedPentagonCertificates.normalizedV, Y, y₀, y₁]
  ring

theorem normalized_product_of_certificate {s t : ℝ} {w : Witness}
    (hbound : certifiedProduct * (1 + t ^ 2) ≤ X s w t * Y s w t) :
    certifiedProduct ≤
      UnrestrictedPentagonCertificates.dot
        (UnrestrictedPentagonCertificates.displacement (edgePoint w) (vertex w.i))
        (UnrestrictedPentagonCertificates.normalizedU s t) *
      UnrestrictedPentagonCertificates.dot
        (UnrestrictedPentagonCertificates.displacement (edgePoint w) (vertex w.j))
        (UnrestrictedPentagonCertificates.normalizedV s t) := by
  have hp := UnrestrictedPentagonCertificates.normalization_denominator_pos t
  have hsq := Real.sq_sqrt (le_of_lt hp)
  rw [normalized_dot_X, normalized_dot_Y, div_mul_div_comm, ← pow_two, hsq]
  exact (le_div_iff₀ hp).2 hbound

/-- Reflection in the vertical axis permutes the exact vertices. -/
def reflectionIndex (i : Fin 64) : Fin 64 := 3 - i

theorem vertex_reflection (i : Fin 64) :
    vertex (reflectionIndex i) = (-(vertex i).1, (vertex i).2) := by
  fin_cases i <;> norm_num [reflectionIndex, vertex]

/-- Algebraic shoelace value; its identification with Lebesgue area is separate. -/
theorem shoelace_value :
    (∑ i : Fin 64, ((vertex i).1 * (vertex (i + 1)).2 -
      (vertex i).2 * (vertex (i + 1)).1)) / 2 = polygonArea := by
  norm_num [Fin.sum_univ_succ, vertex, polygonArea]

theorem polygonArea_pos : 0 < polygonArea := by norm_num [polygonArea]

theorem target_ratio : 2 * targetProduct / polygonArea = lowerRatio := by
  norm_num [targetProduct, polygonArea, lowerRatio]

theorem uniform_product_gap : targetProduct < certifiedProduct := by
  dsimp [certifiedProduct]
  linarith

theorem certified_ratio_gt_lower : lowerRatio < 2 * certifiedProduct / polygonArea := by
  norm_num [lowerRatio, certifiedProduct, targetProduct, polygonArea]

/-- The new certified threshold exceeds the published 32-gon upper bound. -/
theorem lowerRatio_gt_published_upper : (2026486 : ℝ) / 1000000 < lowerRatio := by
  norm_num [lowerRatio]

/-! ## Exact upper-triangle coordinate data -/

def baseHalfWidth : ℝ := 1000000000000
def roofHeight : ℝ := 1523566217182
def upperLegCoordinate : ℝ := baseHalfWidth + roofHeight

def upperTriangleVertex (i : Fin 3) : Point :=
  ![(0, -baseHalfWidth), (upperLegCoordinate, roofHeight),
    (-upperLegCoordinate, roofHeight)] i

/-- These two inequalities place every vertex in the indicated right triangle. -/
theorem upper_vertex_bounds (i : Fin 64) :
    |(vertex i).1| ≤ (vertex i).2 + baseHalfWidth ∧
    (vertex i).2 ≤ roofHeight := by
  fin_cases i <;> norm_num [vertex, baseHalfWidth, roofHeight]

theorem upper_triangle_perpendicular :
    UnrestrictedPentagonCertificates.dot
      (UnrestrictedPentagonCertificates.displacement
        (upperTriangleVertex 1) (upperTriangleVertex 0))
      (UnrestrictedPentagonCertificates.displacement
        (upperTriangleVertex 2) (upperTriangleVertex 0)) = 0 := by
  norm_num [UnrestrictedPentagonCertificates.dot,
    UnrestrictedPentagonCertificates.displacement, upperTriangleVertex,
    upperLegCoordinate, baseHalfWidth, roofHeight]

/-- Coordinate area computation; no identification with measure is presumed. -/
theorem upper_triangle_area_value :
    upperLegCoordinate ^ 2 = (6368386452502269192021124 : ℝ) := by
  norm_num [upperLegCoordinate, baseHalfWidth, roofHeight]

theorem upper_ratio_lt_decimal :
    upperLegCoordinate ^ 2 / polygonArea < (20264865 : ℝ) / 10000000 := by
  norm_num [upperLegCoordinate, baseHalfWidth, roofHeight, polygonArea]

end Linderholm.UnrestrictedRefinedCertificates
