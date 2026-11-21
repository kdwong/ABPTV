import LanglandsLean.AlgebraicGroups.ReductiveGroups.SplitMaximalTorus

/-!
# Maximal tori in closed intermediate subgroups

A geometrically maximal torus remains geometrically maximal in every
closed subgroup scheme containing it.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Langlands.AlgebraicGeometry Langlands.Tori

universe u

namespace Langlands.ReductiveGroups

set_option backward.isDefEq.respectTransparency false in
private theorem pullbackMap_closedImmersion {S T : Scheme.{u}} (b : T ⟶ S)
    {A B : Grp (Over S)} (i : A ⟶ B) (hi : IsClosedImmersion i.hom.hom.left) :
    IsClosedImmersion (((Over.pullback b).mapGrp).map i).hom.hom.left := by
  let p := ((Over.pullback b).map i.hom.hom).left
  change IsClosedImmersion p
  have hs : p ≫ pullback.snd B.X.hom b = pullback.snd A.X.hom b := by
    simp [p, Over.pullback_map_left]
  have hf : p ≫ pullback.fst B.X.hom b =
      pullback.fst A.X.hom b ≫ i.hom.hom.left := by
    simp [p, Over.pullback_map_left]
  have h := IsPullback.of_right (h₁₁ := p) (h₂₁ := i.hom.hom.left) (by
    rw [hs, Over.w i.hom.hom]
    exact (IsPullback.of_hasPullback A.X.hom b).flip) hf
      (IsPullback.of_hasPullback B.X.hom b).flip
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) h.flip hi

set_option backward.isDefEq.respectTransparency false in
private theorem pullbackMap_mono {S T : Scheme.{u}} (b : T ⟶ S)
    {A B : Grp (Over S)} (i : A ⟶ B) [Mono i] :
    Mono (((Over.pullback b).mapGrp).map i) := by
  apply (Grp.forget (Over T)).mono_of_mono_map
  change Mono ((Over.pullback b).map i.hom.hom)
  let : Mono i.hom.hom := inferInstanceAs (Mono ((Grp.forget (Over S)).map i))
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem isSplitTorusSubgroup_map_iff {k : Type u} [Field k]
    {A B : Grp (Over (Spec (CommRingCat.of k)))} (i : A ⟶ B) [Mono i]
    (hi : IsClosedImmersion i.hom.hom.left) (Q : Subobject A) :
    IsSplitTorusSubgroup k B ((Subobject.map i).obj Q) ↔ IsSplitTorusSubgroup k A Q := by
  let S := Spec (CommRingCat.of k)
  have hQ : (Subobject.map i).obj Q = Subobject.mk (Q.arrow ≫ i) := by
    conv_lhs => rw [← Subobject.mk_arrow Q]
    exact Subobject.map_mk Q.arrow i
  let e := Subobject.isoOfEqMk ((Subobject.map i).obj Q) (Q.arrow ≫ i) hQ
  have hcomm : e.hom ≫ Q.arrow ≫ i = ((Subobject.map i).obj Q).arrow :=
    Subobject.ofLEMk_comp hQ.le
  have hleft := congrArg (fun f ↦ f.hom.hom.left) hcomm
  simp only [Grp.comp_hom_hom, Over.comp_left] at hleft
  let : IsIso e.hom.hom.hom.left := inferInstanceAs
    (IsIso (((Grp.forget (Over S)) ⋙ Over.forget S).map e.hom))
  let : IsClosedImmersion i.hom.hom.left := hi
  have hclosed : IsClosedSubgroupScheme B ((Subobject.map i).obj Q) ↔
      IsClosedSubgroupScheme A Q := by
    unfold IsClosedSubgroupScheme
    rw [← hleft, MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)]
    constructor
    · intro h
      let : IsClosedImmersion (Q.arrow.hom.hom.left ≫ i.hom.hom.left) := h
      exact IsClosedImmersion.of_comp_isClosedImmersion Q.arrow.hom.hom.left i.hom.hom.left
    · intro h
      let : IsClosedImmersion Q.arrow.hom.hom.left := h
      infer_instance
  exact and_congr hclosed ⟨IsSplitTorus.of_iso k e.symm, IsSplitTorus.of_iso k e⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
/-- A geometrically maximal torus remains maximal in a closed subgroup
scheme containing it.

Blueprint: reductive_groups.split_maximal_torus_definition
-/
theorem IsGeometricMaximalTorus.restrict {k K : Type u} [Field k] [Field K]
    [Algebra k K] [IsAlgClosure k K] {G : Grp (Over (Spec (CommRingCat.of k)))}
    {P L : Subobject G} (hP : IsGeometricMaximalTorus k K G P)
    (hL : IsClosedSubgroupScheme G L) (h : P ≤ L) :
    IsGeometricMaximalTorus k K (L : Grp (Over (Spec (CommRingCat.of k))))
      (Subobject.mk (Subobject.ofLE P L h)) := by
  let j := Subobject.ofLE P L h
  let R := Subobject.mk j
  let e := Subobject.underlyingIso j
  have hj := congrArg (fun f ↦ f.hom.hom.left) (Subobject.ofLE_arrow h)
  simp only [Grp.comp_hom_hom, Over.comp_left] at hj
  let : IsClosedImmersion L.arrow.hom.hom.left := hL
  let : IsClosedImmersion (j.hom.hom.left ≫ L.arrow.hom.hom.left) := hj.symm ▸ hP.1
  let : IsClosedImmersion j.hom.hom.left :=
    IsClosedImmersion.of_comp_isClosedImmersion j.hom.hom.left L.arrow.hom.hom.left
  let : IsIso e.hom.hom.hom.left := inferInstanceAs
    (IsIso (((Grp.forget _) ⋙ Over.forget _).map e.hom))
  have hR : IsClosedSubgroupScheme (L : Grp (Over (Spec (CommRingCat.of k)))) R := by
    have he := congrArg (fun f ↦ f.hom.hom.left) (Subobject.underlyingIso_hom_comp_eq_mk j)
    simp only [Grp.comp_hom_hom, Over.comp_left] at he
    unfold IsClosedSubgroupScheme
    rw [← he]
    infer_instance
  let b := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let F := (Over.pullback b).mapGrp
  let i := F.map L.arrow
  let R' := baseChangeSubgroup b (L : Grp (Over (Spec (CommRingCat.of k)))) R
  let P' := baseChangeSubgroup b G P
  let : Mono i := pullbackMap_mono b L.arrow
  let : Mono (F.map j) := pullbackMap_mono b j
  let : Mono (F.map R.arrow) := pullbackMap_mono b R.arrow
  let : Mono (F.map P.arrow) := pullbackMap_mono b P.arrow
  have hR' : R' = Subobject.mk (F.map j) := by
    change Subobject.mk (F.map R.arrow) = _
    apply Subobject.mk_eq_mk_of_comm (F.map R.arrow) (F.map j) (F.mapIso e)
    exact (F.map_comp e.hom j).symm.trans
      (congrArg F.map (Subobject.underlyingIso_hom_comp_eq_mk j))
  have hmap : (Subobject.map i).obj R' = P' := by
    rw [hR', Subobject.map_mk]
    change Subobject.mk (F.map j ≫ F.map L.arrow) = Subobject.mk (F.map P.arrow)
    have hc : F.map j ≫ F.map L.arrow = F.map P.arrow := by
      rw [← F.map_comp]
      exact congrArg F.map (Subobject.ofLE_arrow h)
    apply Subobject.mk_eq_mk_of_comm _ _ (Iso.refl _)
    simpa only [Iso.refl_hom, Category.id_comp] using hc.symm
  have hi := pullbackMap_closedImmersion b L.arrow hL
  have hT : IsSplitTorusSubgroup K (F.obj G) ((Subobject.map i).obj R') := by
    rw [hmap]
    exact hP.2.1
  refine ⟨hR, ⟨(isSplitTorusSubgroup_map_iff i hi R').mp hT, ?_⟩⟩
  intro Q hQ hRQ
  have hle : P' ≤ (Subobject.map i).obj Q :=
    hmap ▸ (Subobject.map i).monotone hRQ
  have heq : P' = (Subobject.map i).obj Q :=
    IsGeometricMaximalTorus.baseChange_eq_of_le k K hP
      ((isSplitTorusSubgroup_map_iff i hi Q).mpr hQ) hle
  exact (Subobject.map_obj_injective i (heq.symm.trans hmap.symm)).le

end Langlands.ReductiveGroups
