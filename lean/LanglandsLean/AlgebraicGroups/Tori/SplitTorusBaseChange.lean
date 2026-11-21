import LanglandsLean.AlgebraicGroups.Tori.SplitTorusCharacters
import LanglandsLean.AlgebraicGeometry.AlgebraicSubgroup
import Mathlib.CategoryTheory.Comma.Over.Pullback

/-! # Scalar extension of split tori

The diagonalizable group of a lattice represents the characters of that lattice
with values in the units of the test scheme's ring of global sections. This
description commutes with scalar extension.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Opposite
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.AlgHomPointsPresheaf
open scoped CategoryTheory.MonObj CategoryTheory.Obj TensorProduct

namespace Langlands.Tori

universe u

local instance diagBaseChangePointGroup (R : CommRingCat.{u}) (M : Type u)
    [AddCommGroup M] (X : Over (Spec R)) : Group (X ⟶ diagGroupOver R M) :=
  ((yonedaGrp.obj ({ X := diagGroupOver R M, grp := diagGroupOver.instGrpObj R M } :
    Grp (Over (Spec R)))).obj (op X)).str

private theorem diagGroupPointsEquiv_apply_val (R : CommRingCat.{u}) (M : Type u)
    [AddCommGroup M] (X : Over (Spec R)) (p : X ⟶ diagGroupOver R M) (m : Multiplicative M) :
    ((diagGroupPointsEquiv R M X p m : Γ(X.left, ⊤)ˣ) : Γ(X.left, ⊤)) =
      homOverToAlgHom R (AddMonoidAlgebra R M) X p (AddMonoidAlgebra.single m.toAdd 1) := rfl

set_option backward.isDefEq.respectTransparency false in
private def diagGroupPointsMulEquiv (R : CommRingCat.{u}) (M : Type u)
    [AddCommGroup M] (X : Over (Spec R)) :
    (X ⟶ diagGroupOver R M) ≃* (Multiplicative M →* Γ(X.left, ⊤)ˣ) where
  toEquiv := diagGroupPointsEquiv R M X
  map_mul' p q := by
    apply MonoidHom.ext
    intro m
    apply Units.ext
    simp only [MonoidHom.mul_apply, Units.val_mul]
    let := gammaAlgebra R X
    let H := AddMonoidAlgebra R M
    let e := yonedaGrpObjIsoOfRepresentableBy (specObjOver R H)
      (pointsPresheaf R H) (specRepresentability R H)
    let v := homOverToAlgHom R H X
    have h : v (p * q) = HopfConvolution.convAlg (v p) (v q) :=
      (e.hom.app (op X)).hom.map_mul p q
    let z : H := AddMonoidAlgebra.single m.toAdd 1
    change v (p * q) z = v p z * v q z
    rw [h]
    have hc : CoalgebraStruct.comul (R := R) z = z ⊗ₜ[R] z :=
      (AddMonoidAlgebra.isGroupLikeElem_single_one
        (R := R) (A := R) m.toAdd).comul_eq_tmul_self
    change Algebra.TensorProduct.lmul' R (Algebra.TensorProduct.map (v p) (v q)
      (CoalgebraStruct.comul (R := R) z)) = _
    rw [hc, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul]

set_option backward.isDefEq.respectTransparency false in
private theorem diagGroupPointsMulEquiv_comp_val (R : CommRingCat.{u}) (M : Type u)
    [AddCommGroup M] {X Y : Over (Spec R)} (f : X ⟶ Y) (p : Y ⟶ diagGroupOver R M)
    (m : Multiplicative M) :
    ((diagGroupPointsMulEquiv R M X (f ≫ p) m : Γ(X.left, ⊤)ˣ) : Γ(X.left, ⊤)) =
      f.left.appTop ((diagGroupPointsMulEquiv R M Y p m : Γ(Y.left, ⊤)ˣ) : Γ(Y.left, ⊤)) := by
  change ((diagGroupPointsEquiv R M X (f ≫ p) m : Γ(X.left, ⊤)ˣ) : Γ(X.left, ⊤)) =
    f.left.appTop ((diagGroupPointsEquiv R M Y p m : Γ(Y.left, ⊤)ˣ) : Γ(Y.left, ⊤))
  simp only [diagGroupPointsEquiv_apply_val]
  let z := (Scheme.ΓSpecIso (.of (AddMonoidAlgebra R M))).inv
    (AddMonoidAlgebra.single m.toAdd 1)
  change (f ≫ p).left.appTop z = f.left.appTop (p.left.appTop z)
  rw [Over.comp_left, Scheme.Hom.comp_appTop]
  rfl

set_option backward.isDefEq.respectTransparency false in
private def pullbackDiagGroupIso {R E : CommRingCat.{u}} (f : R ⟶ E)
    (M : Type u) [AddCommGroup M] :
    ({ X := diagGroupOver E M, grp := diagGroupOver.instGrpObj E M } : Grp (Over (Spec E))) ≅
      ((Over.pullback (Spec.map f)).mapGrp).obj
        { X := diagGroupOver R M, grp := diagGroupOver.instGrpObj R M } := by
  let b := Spec.map f
  let F := Over.pullback b
  let L := Over.map b
  let a := Over.mapPullbackAdj b
  let D : Grp (Over (Spec R)) := { X := diagGroupOver R M, grp := diagGroupOver.instGrpObj R M }
  let D' : Grp (Over (Spec E)) := { X := diagGroupOver E M, grp := diagGroupOver.instGrpObj E M }
  let FD := F.mapGrp.obj D
  let : GrpObj D.X := D.grp
  let : GrpObj FD.X := FD.grp
  let u (Y : Over (Spec E)) : (L.obj Y ⟶ D.X) ≃* (Y ⟶ FD.X) := {
    toEquiv := a.homEquiv Y D.X
    map_mul' := by
      intro p q
      let e : (L.obj Y ⟶ D.X) ≃ (Y ⟶ FD.X) := a.homEquiv Y D.X
      let m : (L.obj Y ⟶ D.X) →* (F.obj (L.obj Y) ⟶ FD.X) := F.homMonoidHom
      change e (p * q) = e p * e q
      have he (z : L.obj Y ⟶ D.X) : e z = a.unit.app Y ≫ m z :=
        a.homEquiv_apply Y D.X z
      simp only [he, map_mul, MonObj.comp_mul] }
  let v (Y : Over (Spec E)) : (Y ⟶ D'.X) ≃* (L.obj Y ⟶ D.X) :=
    (diagGroupPointsMulEquiv E M Y).trans (diagGroupPointsMulEquiv R M (L.obj Y)).symm
  have hv (Y : Over (Spec E)) (p : Y ⟶ D'.X) :
      diagGroupPointsMulEquiv R M (L.obj Y) (v Y p) = diagGroupPointsMulEquiv E M Y p :=
    (diagGroupPointsMulEquiv R M (L.obj Y)).apply_symm_apply _
  let e : yonedaGrp.obj D' ≅ yonedaGrp.obj FD :=
    NatIso.ofComponents (fun Y ↦ MulEquiv.toGrpIso ((v Y.unop).trans (u Y.unop)))
      (by
        intro Y Z g
        apply GrpCat.hom_ext
        apply MonoidHom.ext
        intro p
        let h := g.unop
        change u Z.unop (v Z.unop (h ≫ p)) = h ≫ u Y.unop (v Y.unop p)
        have hu : h ≫ u Y.unop (v Y.unop p) =
            u Z.unop (L.map h ≫ v Y.unop p) := (a.homEquiv_naturality_left h _).symm
        rw [hu]
        apply congrArg (u Z.unop)
        apply (diagGroupPointsMulEquiv R M (L.obj Z.unop)).injective
        rw [hv]
        apply MonoidHom.ext
        intro m
        apply Units.ext
        let p' : Y.unop ⟶ diagGroupOver E M := p
        let q' : L.obj Y.unop ⟶ diagGroupOver R M := v Y.unop p
        have hleft := diagGroupPointsMulEquiv_comp_val E M h p' m
        have hright := diagGroupPointsMulEquiv_comp_val R M (L.map h) q' m
        have heval := congrArg
          (fun (r : Multiplicative M →* Γ(Y.unop.left, ⊤)ˣ) ↦
            h.left.appTop ((r m : Γ(Y.unop.left, ⊤)ˣ) : Γ(Y.unop.left, ⊤))) (hv Y.unop p)
        exact hleft.trans (heval.symm.trans hright.symm))
  exact yonedaGrpFullyFaithful.preimageIso e

set_option backward.isDefEq.respectTransparency false in
/-- The scalar extension of a split torus is the split torus of the same lattice.

Blueprint: tori.split_torus_scheme
-/
theorem IsSplitTorus.baseChange {k E : Type u} [Field k] [Field E] [Algebra k E]
    {A : Grp (Over (Spec (CommRingCat.of k)))} (hA : IsSplitTorus k A) :
    IsSplitTorus E
      (((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E)))).mapGrp).obj A) := by
  obtain ⟨M, hM, ⟨e⟩⟩ := hA
  let := hM
  let f := CommRingCat.ofHom (algebraMap k E)
  let F := (Over.pullback (Spec.map f)).mapGrp
  exact IsSplitTorus.of_iso E ((F.mapIso e).trans (pullbackDiagGroupIso f M).symm)
    (isSplitTorus_splitTorus E M)

end Langlands.Tori
