import LanglandsLean.AlgebraicGroups.Tori.SplitTorus
import LanglandsLean.AlgebraicGroups.Tori.Torus
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.AlgebraicGeometry.Group.Affine

/-!
# Split tori as group schemes

A split torus is a group scheme isomorphic to `D(M)` for a finite free
integer lattice `M`. The target is the project's existing `splitTorusOver`,
with precisely its existing group-object structure. The lattice is an
existing `FGModuleCat` object, together with the freeness property.

A torus split by a field extension is a group scheme whose actual
categorical base change is a split torus. The coordinate-algebra result
below proves that the existing `IsSplitTorusAlgebra` condition gives a
split torus on the existing Hopf spectrum; it does not assume an
identification between distinct spectrum constructions.

## Knowledge base

The home node is `tori.split_torus_scheme`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open Langlands.AlgebraicGeometry

universe u

namespace Langlands.Tori

variable (k : Type u) [Field k]

/-- A split torus is a group scheme isomorphic to the existing `D(M)` for
a finite free integer lattice `M`, with its existing group law.

Blueprint: tori.split_torus_scheme
-/
def IsSplitTorus (A : Grp (Over (Spec (CommRingCat.of.{u} k)))) : Prop :=
  ∃ M : FGModuleCat.{u} ℤ, ∃ hfree : Module.Free ℤ M,
    letI := hfree
    Nonempty (A ≅ {
      X := splitTorusOver (.of k) M
      grp := diagGroupOver.instGrpObj (.of k) M })

/-- The existing split torus of a lattice is a split torus in the
group-scheme sense.

Blueprint: tori.split_torus_scheme
-/
theorem isSplitTorus_splitTorus (M : FGModuleCat.{u} ℤ) [Module.Free ℤ M] :
    IsSplitTorus k {
      X := splitTorusOver (.of k) M
      grp := diagGroupOver.instGrpObj (.of k) M } := by
  exact ⟨M, inferInstance, ⟨Iso.refl _⟩⟩

/-- Splitness is preserved by an actual isomorphism of group schemes.

Blueprint: tori.split_torus_scheme
-/
theorem IsSplitTorus.of_iso {A B : Grp (Over (Spec (CommRingCat.of.{u} k)))}
    (e : A ≅ B) (hB : IsSplitTorus k B) : IsSplitTorus k A := by
  obtain ⟨M, hf, ⟨f⟩⟩ := hB
  exact ⟨M, hf, ⟨e.trans f⟩⟩

/-- Isomorphic group schemes have equivalent split-torus conditions.

Blueprint: tori.split_torus_scheme
-/
theorem isSplitTorus_iff_of_iso {A B : Grp (Over (Spec (CommRingCat.of.{u} k)))}
    (e : A ≅ B) : IsSplitTorus k A ↔ IsSplitTorus k B :=
  ⟨IsSplitTorus.of_iso k e.symm, IsSplitTorus.of_iso k e⟩

variable (E : Type u) [Field E] [Algebra k E]

/-- A torus split by `E` is a group scheme whose actual base change to `E`
is a split torus.

Blueprint: tori.split_torus_scheme
-/
def IsTorusSplitBy (A : Grp (Over (Spec (CommRingCat.of.{u} k)))) : Prop :=
  IsSplitTorus E
    (((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E)))).mapGrp).obj A)

/-- The splitting condition after field extension is invariant under
isomorphisms of the original group schemes.

Blueprint: tori.split_torus_scheme
-/
theorem IsTorusSplitBy.of_iso {A B : Grp (Over (Spec (CommRingCat.of.{u} k)))}
    (e : A ≅ B) (hB : IsTorusSplitBy k E B) : IsTorusSplitBy k E A :=
  IsSplitTorus.of_iso E
    (((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E)))).mapGrp).mapIso e) hB

/-- The field-extension splitting condition agrees on isomorphic group schemes.

Blueprint: tori.split_torus_scheme
-/
theorem isTorusSplitBy_iff_of_iso {A B : Grp (Over (Spec (CommRingCat.of.{u} k)))}
    (e : A ≅ B) : IsTorusSplitBy k E A ↔ IsTorusSplitBy k E B :=
  ⟨IsTorusSplitBy.of_iso k E e.symm, IsTorusSplitBy.of_iso k E e⟩

open Langlands.ReductiveGroups

/-- The canonical character evaluation presents a split torus algebra as
the group algebra of its existing character lattice.

Blueprint: tori.split_torus_scheme
-/
def splitTorusPresentation (A : Type*) [CommRing A] [HopfAlgebra k A]
    [IsSplitTorusAlgebra k A] : AddMonoidAlgebra k (CharLattice k A) ≃ₐc[k] A :=
  (MonoidAlgebra.toAdditiveBialgEquiv k k (GroupLike k A)).symm.trans
    (BialgEquiv.ofBijective (charLift k A) IsDiagonalizableAlgebra.bijective_charLift)

open AlgHomPointsPresheaf
open scoped CategoryTheory.MonObj

private def hopfPointsIso {R : CommRingCat.{u}} {A B : Type u}
    [CommRing A] [HopfAlgebra R A] [CommRing B] [HopfAlgebra R B]
    (e : A ≃ₐc[R] B) : pointsPresheaf R B ≅ pointsPresheaf R A :=
  NatIso.ofComponents (fun T ↦ by
    letI : Algebra R Γ(T.unop.left, ⊤) := gammaAlgebra R T.unop
    letI : Group (A →ₐ[R] Γ(T.unop.left, ⊤)) :=
      Langlands.AlgebraicGeometry.AlgHomGroup.instGroup
    letI : Group (B →ₐ[R] Γ(T.unop.left, ⊤)) :=
      Langlands.AlgebraicGeometry.AlgHomGroup.instGroup
    exact MulEquiv.toGrpIso {
      toFun := fun f ↦ f.comp e.toAlgEquiv.toAlgHom
      invFun := fun f ↦ f.comp e.symm.toAlgEquiv.toAlgHom
      left_inv := by
        intro f
        apply AlgHom.ext
        intro x
        exact AlgHom.congr_arg f (e.apply_symm_apply x)
      right_inv := by
        intro f
        apply AlgHom.ext
        intro x
        exact AlgHom.congr_arg f (e.symm_apply_apply x)
      map_mul' := by
        intro f g
        exact AlgHom.convMul_comp_bialgHom_distrib (WithConv.toConv f) (WithConv.toConv g)
          (e : A →ₐc[R] B) }) (by
    intro T U f
    ext g
    rfl)

private def hopfSpectrumIso {R : CommRingCat.{u}} {A B : Type u}
    [CommRing A] [HopfAlgebra R A] [CommRing B] [HopfAlgebra R B]
    (e : A ≃ₐc[R] B) :
    ({ X := specObjOver R B, grp := hopfSpecGrpObj R B } : Grp (Over (Spec R))) ≅
    ({ X := specObjOver R A, grp := hopfSpecGrpObj R A } : Grp (Over (Spec R))) := by
  letI : GrpObj (specObjOver R A) := hopfSpecGrpObj R A
  letI : GrpObj (specObjOver R B) := hopfSpecGrpObj R B
  exact yonedaGrpFullyFaithful.preimageIso
    ((yonedaGrpObjIsoOfRepresentableBy (specObjOver R B) (pointsPresheaf R B)
      (specRepresentability R B)).trans ((hopfPointsIso e).trans
      (yonedaGrpObjIsoOfRepresentableBy (specObjOver R A) (pointsPresheaf R A)
        (specRepresentability R A)).symm))

/-- A split torus algebra defines a split torus on the existing Hopf spectrum.
The isomorphism respects the existing Yoneda-transferred group law.

Blueprint: tori.split_torus_scheme
-/
theorem isSplitTorus_spec (A : Type u) [CommRing A] [HopfAlgebra k A]
    [IsSplitTorusAlgebra k A] :
    IsSplitTorus k
      { X := specObjOver (.of k) A, grp := hopfSpecGrpObj (.of k) A } := by
  let := IsSplitTorusAlgebra.free (k := k) (A := A)
  let := IsSplitTorusAlgebra.finite (k := k) (A := A)
  refine ⟨FGModuleCat.of ℤ (CharLattice k A), inferInstance, ?_⟩
  exact ⟨hopfSpectrumIso (splitTorusPresentation k A)⟩

end Langlands.Tori
