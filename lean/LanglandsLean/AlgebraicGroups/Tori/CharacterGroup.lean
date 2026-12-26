import LanglandsLean.AlgebraicGeometry.DiagGroup
import LanglandsLean.AlgebraicGeometry.Gm
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-! # Characters and cocharacters of group schemes

A character of G is a morphism from G to the multiplicative group. A
cocharacter is a morphism in the opposite direction. For a diagonalizable
group, evaluation of a monomial character recovers its lattice monomial.
-/

open WithConv
open AlgebraicGeometry CategoryTheory Opposite
open Langlands.AlgebraicGeometry
open Langlands.AlgebraicGeometry.AlgHomPointsPresheaf

namespace Langlands.Tori

universe u

variable (R : CommRingCat.{u})

/-- A character is a homomorphism into the multiplicative group.

Blueprint: tori.character_and_cocharacter_lattices
-/
noncomputable def CharacterGroup
    (G : Grp (Over (Scheme.Spec.obj (op R)))) :=
  G ⟶ 𝔾ₘ R

/-- A cocharacter is a homomorphism from the multiplicative group.

Blueprint: tori.character_and_cocharacter_lattices
-/
noncomputable def CocharacterGroup
    (G : Grp (Over (Scheme.Spec.obj (op R)))) :=
  𝔾ₘ R ⟶ G

set_option backward.isDefEq.respectTransparency false in
private noncomputable def pointsPrecomp {B C : Type u} [CommRing B] [CommRing C]
    [HopfAlgebra R B] [HopfAlgebra R C] (f : B →ₐc[R] C) :
    pointsPresheaf R C ⟶ pointsPresheaf R B where
  app Z := by
    let : Algebra R Γ(Z.unop.left, ⊤) := gammaAlgebra R Z.unop
    exact GrpCat.ofHom
      { toFun := fun p ↦ p.comp f.toAlgHom
        map_one' := by
          change (AlgHomGroup.convOneAlg (A := C)).comp f.toAlgHom =
            AlgHomGroup.convOneAlg (A := B)
          unfold AlgHomGroup.convOneAlg
          rw [AlgHom.comp_assoc, BialgHom.counitAlgHom_comp]
        map_mul' := fun p q ↦ by
          exact AlgHom.convMul_comp_bialgHom_distrib (toConv p) (toConv q) f }
  naturality := by
    intro Z Z' g
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro p
    rfl

private noncomputable def specGrpIso (B : Type u) [CommRing B] [HopfAlgebra R B] :
    yonedaGrp.obj (Grp.mk (specObjOver R B)) ≅ pointsPresheaf R B :=
  yonedaGrpObjIsoOfRepresentableBy (specObjOver R B) (pointsPresheaf R B)
    (specRepresentability R B)

private noncomputable def bialgSpecMap {B C : Type u} [CommRing B] [CommRing C]
    [HopfAlgebra R B] [HopfAlgebra R C] (f : B →ₐc[R] C) :
    Grp.mk (specObjOver R C) ⟶ Grp.mk (specObjOver R B) :=
  yonedaGrpFullyFaithful.preimage
    ((specGrpIso R C).hom ≫ pointsPrecomp R f ≫ (specGrpIso R B).inv)

set_option backward.isDefEq.respectTransparency false in
private theorem homOverToAlgHom_bialgSpecMap {B C : Type u} [CommRing B] [CommRing C]
    [HopfAlgebra R B] [HopfAlgebra R C] (f : B →ₐc[R] C)
    {Z : Over (Spec R)} (p : Z ⟶ specObjOver R C) :
    let : Algebra R Γ(Z.left, ⊤) := gammaAlgebra R Z
    homOverToAlgHom R B Z (p ≫ (bialgSpecMap R f).hom.hom) =
      (homOverToAlgHom R C Z p).comp f.toAlgHom := by
  let : Algebra R Γ(Z.left, ⊤) := gammaAlgebra R Z
  let e := ((specGrpIso R B).app (op Z)).groupIsoToMulEquiv
  have h := yonedaGrpFullyFaithful.map_preimage
    ((specGrpIso R C).hom ≫ pointsPrecomp R f ≫ (specGrpIso R B).inv)
  have hp := congrArg (fun α ↦ (α.app (op Z)).hom p) h
  change p ≫ (bialgSpecMap R f).hom.hom =
    e.symm ((homOverToAlgHom R C Z p).comp f.toAlgHom) at hp
  exact (congrArg e hp).trans (e.apply_symm_apply _)

/-- The regular function obtained by pulling back the invertible coordinate
of the multiplicative group along an algebraic character. -/
noncomputable def characterCoordinate {G : Grp (Over (Spec R))} (χ : CharacterGroup R G) :
    Γ(G.X.left, ⊤) :=
  χ.hom.hom.left.appTop ((Scheme.ΓSpecIso (.of (LaurentPolynomial R))).inv (LaurentPolynomial.T 1))

/-- The algebraic character of the diagonalizable group associated with a lattice element. -/
noncomputable def diagonalMonomialCharacter (M : Type u) [AddCommGroup M] (m : M) :
    CharacterGroup R (Grp.mk (diagGroupOver R M)) :=
  bialgSpecMap R (AddMonoidAlgebra.mapDomainBialgHom R (zmultiplesHom M m))

set_option backward.isDefEq.respectTransparency false in
/-- The invertible coordinate of the character indexed by `m` pulls back to the
Laurent monomial indexed by `m`. -/
theorem characterCoordinate_diagonalMonomialCharacter (M : Type u) [AddCommGroup M] (m : M) :
    characterCoordinate R (diagonalMonomialCharacter R M m) =
      (Scheme.ΓSpecIso (.of (AddMonoidAlgebra R M))).inv (AddMonoidAlgebra.single m 1) := by
  let f : LaurentPolynomial R →ₐc[R] AddMonoidAlgebra R M :=
    AddMonoidAlgebra.mapDomainBialgHom R (zmultiplesHom M m)
  have hf : f (LaurentPolynomial.T 1) = AddMonoidAlgebra.single m 1 := by
    change (AddMonoidAlgebra.mapDomainBialgHom R (zmultiplesHom M m))
      (AddMonoidAlgebra.single 1 1) = _
    rw [AddMonoidAlgebra.mapDomainBialgHom_single, zmultiplesHom_apply, one_zsmul]
  let D := specObjOver R (AddMonoidAlgebra R M)
  let : Algebra R Γ(D.left, ⊤) := gammaAlgebra R D
  have h := DFunLike.congr_fun (homOverToAlgHom_bialgSpecMap R f (𝟙 D))
    (LaurentPolynomial.T 1)
  rw [Category.id_comp, AlgHom.comp_apply, show f.toAlgHom (LaurentPolynomial.T 1) = _ from hf] at h
  change characterCoordinate R (diagonalMonomialCharacter R M m) =
    (Over.Hom.left (𝟙 D)).appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra R M))).inv (AddMonoidAlgebra.single m 1)) at h
  simpa only [Over.id_left, Scheme.Hom.id_appTop, CommRingCat.id_apply] using h

end Langlands.Tori
