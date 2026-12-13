/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.Similarity
public import Linderholm.HeptagonRightMinimum
public import Linderholm.HeptagonIsosceles
public import Linderholm.ZeroDefectRigidity
public import Linderholm.RotationNormalization

/-!
# Similarity transport of the actual equality cases

Both exact reference optima are transported to every actual similar body.
Normalized zero-defect rigidity then refers to the original body.

-/

@[expose] public section
noncomputable section

namespace Linderholm

theorem ConvexBody.eq_of_carrier_eq {K J : ConvexBody} (h : K.carrier = J.carrier) : K = J := by
  cases K
  cases J
  cases h
  rfl

namespace BodySimilarity

def comp (S T : BodySimilarity) : BodySimilarity where
  scale := S.scale * T.scale
  scale_pos := mul_pos S.scale_pos T.scale_pos
  offset := S.offset + S.scale • S.isometry T.offset
  isometry := T.isometry.trans S.isometry

theorem comp_apply (S T : BodySimilarity) (x : Plane) : S.comp T x = S (T x) := by
  simp only [comp, apply, LinearIsometryEquiv.trans_apply, map_add, map_smul,
    smul_add, smul_smul]
  module

theorem similar_image_iff (S : BodySimilarity) (s t : Set Plane) :
    SimilarSets s (S '' t) ↔ SimilarSets s t := by
  constructor
  · rintro ⟨r, hr, p, U, he⟩
    let T : BodySimilarity := ⟨r, hr, p, U⟩
    have he' : S '' t = T '' s := he
    refine ⟨(S.symm.comp T).scale, (S.symm.comp T).scale_pos,
      (S.symm.comp T).offset, (S.symm.comp T).isometry, ?_⟩
    change t = (S.symm.comp T) '' s
    rw [show (S.symm.comp T : Plane → Plane) = (fun x => S.symm (T x)) from
      funext (S.symm.comp_apply T), ← Set.image_image S.symm T s, ← he', S.image_symm_image]
  · rintro ⟨r, hr, p, U, he⟩
    let T : BodySimilarity := ⟨r, hr, p, U⟩
    have he' : t = T '' s := he
    refine ⟨(S.comp T).scale, (S.comp T).scale_pos,
      (S.comp T).offset, (S.comp T).isometry, ?_⟩
    change S '' t = (S.comp T) '' s
    rw [he', Set.image_image]
    congr 1
    exact (funext (S.comp_apply T)).symm

theorem similarToHeptagon_body_iff (S : BodySimilarity) (K : ConvexBody) :
    SimilarToHeptagon (S.body K) ↔ SimilarToHeptagon K :=
  S.similar_image_iff reuleauxHeptagon K.carrier

end BodySimilarity

theorem similarSets_refl (s : Set Plane) : SimilarSets s s := by
  refine ⟨1, by norm_num, 0, LinearIsometryEquiv.refl ℝ Plane, ?_⟩
  simp

theorem similarSets_symm {s t : Set Plane} (h : SimilarSets s t) : SimilarSets t s := by
  obtain ⟨r, hr, p, U, he⟩ := h
  let S : BodySimilarity := ⟨r, hr, p, U⟩
  have he' : t = S '' s := he
  refine ⟨S.symm.scale, S.symm.scale_pos, S.symm.offset, S.symm.isometry, ?_⟩
  change s = S.symm '' t
  rw [he', S.image_symm_image]

theorem similarSets_trans {s t u : Set Plane} (hst : SimilarSets s t) (htu : SimilarSets t u) :
    SimilarSets s u := by
  obtain ⟨r, hr, p, U, he⟩ := htu
  let S : BodySimilarity := ⟨r, hr, p, U⟩
  have he' : u = S '' t := he
  rw [he']
  exact (S.similar_image_iff s t).2 hst

theorem rightExtremal_of_similarToHeptagon {K : ConvexBody} {z : ℝ}
    (hz : RootSpecification z) (hK : SimilarToHeptagon K) : RightExtremal K (rightConstantAt z) := by
  obtain ⟨r, hr, p, U, hcarrier⟩ := hK
  let S : BodySimilarity := ⟨r, hr, p, U⟩
  have he : K = S.body heptagonBody := ConvexBody.eq_of_carrier_eq hcarrier
  rw [he]
  exact S.rightExtremal_body (heptagon_right_exact hz).1

theorem isoscelesExtremal_of_similarToHeptagon {K : ConvexBody}
    (hK : SimilarToHeptagon K) : IsoscelesExtremal K isoscelesConstant := by
  obtain ⟨r, hr, p, U, hcarrier⟩ := hK
  let S : BodySimilarity := ⟨r, hr, p, U⟩
  have he : K = S.body heptagonBody := ConvexBody.eq_of_carrier_eq hcarrier
  rw [he]
  exact S.isoscelesExtremal_body heptagon_isosceles_exact.1

theorem similarToHeptagon_of_aligned_zero (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hzero : ActualRecovery.seventhDefect (RotationNormalization.alignedBody K) = 0) :
    SimilarToHeptagon K := by
  have h := ZeroDefect.similar_to_heptagon_of_zero (RotationNormalization.alignedBody K)
    (RotationNormalization.aligned_width K hw) hzero
  exact ((RotationNormalization.similarity (RotationNormalization.alignmentAngle K)).similarToHeptagon_body_iff K).mp h

end Linderholm
