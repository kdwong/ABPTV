import LanglandsLean.AlgebraicGroups.ReductiveGroups.GeometricSubgroups
import Mathlib.CategoryTheory.Subobject.Limits

/-!
# Geometric Borels under algebraic automorphisms

The subobject order isomorphism induced by an ambient automorphism transports
closed, smooth, connected solvable subgroups and their maximality. This
transport commutes with the base change used to define a geometric Borel.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.ReductiveGroups

open Langlands.AlgebraicGeometry

section OverField

variable {K : Type u} [Field K] [IsAlgClosed K]
local notation "S" => Spec (CommRingCat.of K)

set_option backward.isDefEq.respectTransparency false in
private theorem solvableSubgroup_mapIso {A : Grp (Over S)}
    (e : A ≅ A) (P : Subobject A) (hP : IsSmoothConnectedSolvableSubgroup A P) :
    IsSmoothConnectedSolvableSubgroup A ((Subobject.map e.hom).obj P) := by
  have h : (Subobject.map e.hom).obj P = Subobject.mk (P.arrow ≫ e.hom) := by
    conv_lhs => rw [← Subobject.mk_arrow P]
    exact Subobject.map_mk P.arrow e.hom
  rw [h]
  let Q := Subobject.mk (P.arrow ≫ e.hom)
  let i := Subobject.underlyingIso (P.arrow ≫ e.hom)
  have hi : i.hom ≫ P.arrow ≫ e.hom = Q.arrow :=
    Subobject.underlyingIso_hom_comp_eq_mk _
  have hleft := congrArg (fun f ↦ f.hom.hom.left) hi
  simp only [Grp.comp_hom_hom, Over.comp_left] at hleft
  let : IsIso i.hom.hom.hom.left := inferInstanceAs
    (IsIso (((Grp.forget (Over S)) ⋙ Over.forget S).map i.hom))
  let : IsIso e.hom.hom.hom.left := inferInstanceAs
    (IsIso (((Grp.forget (Over S)) ⋙ Over.forget S).map e.hom))
  let : IsClosedImmersion P.arrow.hom.hom.left := hP.1.1
  let : Smooth (P : Grp (Over S)).X.hom := hP.1.2.1
  let : IsAffineHom (P : Grp (Over S)).X.hom := hP.1.2.2.1
  let : LocallyOfFiniteType (P : Grp (Over S)).X.hom := hP.1.2.2.2.1
  let : GeometricallyConnected (P : Grp (Over S)).X.hom := hP.1.2.2.2.2
  have hclosed : IsClosedSubgroupScheme A Q := by
    change IsClosedImmersion Q.arrow.hom.hom.left
    rw [← hleft]
    infer_instance
  have hsm : Smooth (Q : Grp (Over S)).X.hom := by
    rw [← i.hom.hom.hom.w]
    infer_instance
  have haff : IsAffineHom (Q : Grp (Over S)).X.hom := by
    rw [← i.hom.hom.hom.w]
    infer_instance
  have hft : LocallyOfFiniteType (Q : Grp (Over S)).X.hom := by
    rw [← i.hom.hom.hom.w]
    infer_instance
  have hconn : GeometricallyConnected (Q : Grp (Over S)).X.hom := by
    rw [← i.hom.hom.hom.w, MorphismProperty.cancel_left_of_respectsIso
      (P := @GeometricallyConnected) i.hom.hom.hom.left]
    infer_instance
  let p := ((yonedaGrp.mapIso i).app (op (specOver K K))).groupIsoToMulEquiv
  have hsolv : Group.IsSolvable (specOver K K ⟶ (Q : Grp (Over S)).X) :=
    @Group.isSolvable_of_surjective _ _ _ _ p.symm.toMonoidHom p.symm.surjective hP.2
  exact ⟨⟨hclosed, hsm, haff, hft, hconn⟩, hsolv⟩

set_option backward.isDefEq.respectTransparency false in
private theorem borel_mapIso {A : Grp (Over S)} (e : A ≅ A) (P : Subobject A)
    (hP : IsBorelSubgroup A P) : IsBorelSubgroup A ((Subobject.map e.hom).obj P) := by
  let E := Subobject.mapIsoToOrderIso e
  change IsBorelSubgroup A (E P)
  refine ⟨hP.1, solvableSubgroup_mapIso e P hP.2.1, ?_⟩
  intro Q hQ hle
  have hQ' : IsSmoothConnectedSolvableSubgroup A (E.symm Q) :=
    solvableSubgroup_mapIso e.symm Q hQ
  have hPQ : P ≤ E.symm Q := by
    simpa only [OrderIso.symm_apply_apply] using E.symm.monotone hle
  have hQP := E.monotone (hP.2.2 hQ' hPQ)
  simpa only [OrderIso.apply_symm_apply] using hQP

end OverField

set_option backward.isDefEq.respectTransparency false in
private theorem baseChangeSubgroup_mapIso {S T : Scheme.{u}} (f : T ⟶ S)
    {A : Grp (Over S)} (e : A ≅ A) (P : Subobject A) :
    baseChangeSubgroup f A ((Subobject.map e.hom).obj P) =
      (Subobject.map (((Over.pullback f).mapGrp).map e.hom)).obj (baseChangeSubgroup f A P) := by
  let F := (Over.pullback f).mapGrp
  have h : (Subobject.map e.hom).obj P = Subobject.mk (P.arrow ≫ e.hom) := by
    conv_lhs => rw [← Subobject.mk_arrow P]
    exact Subobject.map_mk P.arrow e.hom
  have hmono (Q : Subobject A) : Mono (F.map Q.arrow) := by
    apply (Grp.forget (Over T)).mono_of_mono_map
    change Mono ((Over.pullback f).map Q.arrow.hom.hom)
    have : Mono Q.arrow.hom.hom := inferInstanceAs (Mono ((Grp.forget _).map Q.arrow))
    infer_instance
  have : Mono (F.map P.arrow) := hmono P
  have : Mono (F.map (Subobject.mk (P.arrow ≫ e.hom)).arrow) := hmono _
  rw [h]
  unfold baseChangeSubgroup
  rw [Subobject.map_mk]
  let i := Subobject.underlyingIso (P.arrow ≫ e.hom)
  apply Subobject.mk_eq_mk_of_comm _ _ (F.mapIso i)
  change F.map i.hom ≫ F.map P.arrow ≫ F.map e.hom =
    F.map (Subobject.mk (P.arrow ≫ e.hom)).arrow
  rw [← F.map_comp P.arrow e.hom]
  exact (F.map_comp _ _).symm.trans
    (congrArg F.map (Subobject.underlyingIso_hom_comp_eq_mk _))

set_option backward.isDefEq.respectTransparency false in
/-- A group scheme automorphism carries a geometric Borel subgroup to a geometric Borel. -/
theorem IsGeometricBorelSubgroup.mapIso {k K : Type u} [Field k] [Field K]
    [Algebra k K] [IsAlgClosure k K] {A : Grp (Over (Spec (CommRingCat.of.{u} k)))}
    {P : Subobject A} (hP : IsGeometricBorelSubgroup k K A P) (e : A ≅ A) :
    IsGeometricBorelSubgroup k K A ((Subobject.map e.hom).obj P) := by
  let : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  let f := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let F := (Over.pullback f).mapGrp
  change IsBorelSubgroup (F.obj A) (baseChangeSubgroup f A ((Subobject.map e.hom).obj P))
  rw [baseChangeSubgroup_mapIso]
  exact borel_mapIso (F.mapIso e) _ hP

set_option backward.isDefEq.respectTransparency false in
/-- The inverse image of a geometric Borel under an algebraic involution is a geometric Borel.

Blueprint: unitary_shimura.borel_cartan_comparison
-/
theorem IsGeometricBorelSubgroup.pullback_involution {k K : Type u} [Field k] [Field K]
    [Algebra k K] [IsAlgClosure k K] {A : Grp (Over (Spec (CommRingCat.of.{u} k)))}
    {P : Subobject A} (hP : IsGeometricBorelSubgroup k K A P) (f : A ⟶ A)
    (hf : f ≫ f = 𝟙 A) : IsGeometricBorelSubgroup k K A ((Subobject.pullback f).obj P) := by
  let e : A ≅ A := ⟨f, f, hf, hf⟩
  let : IsIso f := e.isIso_hom
  have he : (Subobject.map f).obj ((Subobject.map f).obj P) = P := by
    let E := Subobject.mapIsoToOrderIso e
    change E (E.symm P) = P
    exact E.apply_symm_apply P
  have h := Subobject.pullback_map_self f ((Subobject.map f).obj P)
  rw [he] at h
  rw [h]
  exact hP.mapIso e

end Langlands.ReductiveGroups
