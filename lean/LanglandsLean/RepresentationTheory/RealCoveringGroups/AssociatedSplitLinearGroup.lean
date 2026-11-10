import LanglandsLean.AlgebraicGroups.Tori.SplitTorusSmooth
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AssociatedRootDatum
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicRootReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitRealGroup

/-!
# The associated split linear group

The home entry is `unitary_shimura.associated_linear_group`. The split real
algebraic group is specified by its actual maximal torus, its characters and
cocharacters, and its algebraic roots and coroots. The real group consists of
the real points of this scheme, and its complex algebraic group is its base
change to `ℂ`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite Module
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj Manifold

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R
local notation "Torus" T:arg => Subobject.underlying.obj T

local instance associatedSplitLinearGroupIsAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

local instance groupOver (G : Grp (Over S)) : G.X.left.Over S := ⟨G.X.hom⟩
local instance groupObject (G : Grp (Over S)) : GrpObj (G.X.left.asOver S) := G.grp
local instance realPointTopology (G : Grp (Over S)) :
    TopologicalSpace (points ℝ G.X.left ℝ) := realPointsTopology G.X.left

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

set_option backward.isDefEq.respectTransparency false in
/-- A realization of a root datum by a split real almost-simple algebraic group
and a maximal torus. The character and cocharacter identifications preserve
the composition pairing, the nontrivial adjoint weights, and the coroots.

Blueprint: unitary_shimura.associated_linear_group
-/
structure SplitRealRootDatum (D : RootDatum I X Y) (G : Grp (Over S))
    (T : Subobject G) where
  algebraic : IsSmoothConnectedAlgebraicGroup G
  almostSimple : IsGeometricallyAlmostSimple ℝ ℂ G
  maximal : IsGeometricMaximalTorus ℝ ℂ G T
  split : IsSplitTorus ℝ (Torus T)
  character : X ≃ CharacterGroup R (Torus T)
  cocharacter : Y ≃ CocharacterGroup R (Torus T)
  pairing (x : X) (y : Y) :
    (cocharacter y).hom.hom ≫ (character x).hom.hom =
      (𝟙 (multiplicativeGroup R)) ^ D.toLinearMap x y
  roots :
    let : IsAffineHom G.X.hom := algebraic.2.1
    let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    let : Smooth (G.X.left ↘ S) := algebraic.1
    let : IsClosedImmersion T.arrow.hom.hom.left := maximal.1
    let : IsAffine (Torus T).X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    let := realPointsChartedSpace G.X.left
    let : Scheme.Hom.IsOver T.arrow.hom.hom.left S := ⟨Over.w T.arrow.hom.hom⟩
    Set.range (character ∘ D.root) =
      {χ | χ ≠ (0 : Torus T ⟶ 𝔾ₘ R) ∧
        ∃ v : GroupLieAlgebra 𝓘(ℝ, Fin (realPointsDimension G.X.left) → ℝ)
          (points ℝ G.X.left ℝ), v ≠ 0 ∧
          IsAlgebraicAdjointWeight G.X.left (Torus T).X.left T.arrow.hom.hom.left χ v}
  coroot (i : I) :
    let : IsAffineHom G.X.hom := algebraic.2.1
    let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    let : IsClosedImmersion T.arrow.hom.hom.left := maximal.1
    let : IsAffine (Torus T).X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    let : Smooth (Torus T).X.hom := IsSplitTorus.smooth split
    IsAlgebraicCoroot T.arrow (character (D.root i)) (cocharacter (D.coroot i))

section TorusMap

variable {κ X' Y' : Type*} [AddCommGroup X'] [AddCommGroup Y']
  {D : RootDatum I X Y} {D' : RootDatum κ X' Y'}
  {G G' : Grp (Over S)} {T : Subobject G} {T' : Subobject G'}

set_option backward.isDefEq.respectTransparency false in
/-- A homomorphism of cocharacter lattices induces a homomorphism between the
actual split tori. On each algebraic cocharacter, composition with this
homomorphism is the cocharacter prescribed by the lattice map.

Blueprint: unitary_shimura.associated_linear_group
-/
theorem SplitRealRootDatum.exists_torusHom [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (d : SplitRealRootDatum D G T) (d' : SplitRealRootDatum D' G' T') (ψ : Y →ₗ[ℤ] Y') :
    ∃ f : Torus T ⟶ Torus T', ∀ y, d.cocharacter y ≫ f = d'.cocharacter (ψ y) := by
  classical
  let b := Module.Free.chooseBasis ℤ Y
  let := Fintype.ofFinite (Module.Free.ChooseBasisIndex ℤ Y)
  let : IsCommMonObj (multiplicativeGroup R) :=
    (isSplitTorus_splitTorus ℝ (FGModuleCat.of ℤ ℤ)).isCommMonObj
  let : IsCommMonObj (Torus T').X := d'.split.isCommMonObj
  let χ j := d.character (D.toPerfPair.symm (b.coord j))
  let f j := χ j ≫ d'.cocharacter (ψ (b j))
  refine ⟨∏ j, f j, fun y ↦ ?_⟩
  apply Grp.hom_ext
  apply d'.split.hom_ext_of_characters
  intro a
  obtain ⟨x, rfl⟩ := d'.character.surjective a
  let a := d'.character x
  let evaluate : (Torus T ⟶ Torus T') →* (multiplicativeGroup R ⟶ multiplicativeGroup R) := {
    toFun := fun g ↦ ((d.cocharacter y).hom.hom ≫ g.hom.hom) ≫ a.hom.hom
    map_one' := by
      change ((d.cocharacter y).hom.hom ≫ 1) ≫ a.hom.hom = 1
      rw [MonObj.comp_one, MonObj.one_comp]
    map_mul' := fun g h ↦ by
      change (((d.cocharacter y).hom.hom ≫ (g.hom.hom * h.hom.hom)) ≫ a.hom.hom) = _
      rw [MonObj.comp_mul, MonObj.mul_comp] }
  change evaluate (∏ j, f j) = (d'.cocharacter (ψ y)).hom.hom ≫ a.hom.hom
  rw [map_prod, d'.pairing]
  have hterm (j : Module.Free.ChooseBasisIndex ℤ Y) :
      evaluate (f j) = (𝟙 (multiplicativeGroup R)) ^
        (b.coord j y * D'.toLinearMap x (ψ (b j))) := by
    change ((d.cocharacter y).hom.hom ≫ ((χ j).hom.hom ≫
      (d'.cocharacter (ψ (b j))).hom.hom)) ≫ a.hom.hom = _
    rw [← Category.assoc (d.cocharacter y).hom.hom (χ j).hom.hom, d.pairing]
    have hcoord : D.toLinearMap (D.toPerfPair.symm (b.coord j)) = b.coord j :=
      D.toPerfPair.apply_symm_apply _
    rw [hcoord, Category.assoc, d'.pairing, GrpObj.comp_zpow]
    exact (congrArg (fun v : multiplicativeGroup R ⟶ multiplicativeGroup R ↦
      v ^ D'.toLinearMap x (ψ (b j)))
      (Category.comp_id ((𝟙 (multiplicativeGroup R)) ^ b.coord j y))).trans
        (zpow_mul _ _ _).symm
  simp_rw [hterm]
  have hpow (s : Finset (Module.Free.ChooseBasisIndex ℤ Y)) (n : _ → ℤ) :
      (∏ j ∈ s, (𝟙 (multiplicativeGroup R)) ^ n j) =
        (𝟙 (multiplicativeGroup R)) ^ (∑ j ∈ s, n j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj hs => rw [Finset.prod_insert hj, Finset.sum_insert hj, hs, zpow_add]
  rw [hpow]
  congr 1
  let l := (D'.toLinearMap x).comp ψ
  change ∑ j, b.coord j y * l (b j) = l y
  calc
    _ = l (∑ j, b.coord j y • b j) := by simp only [map_sum, map_smul, smul_eq_mul]
    _ = l y := by rw [show (∑ j, b.coord j y • b j) = y from b.sum_repr y]

end TorusMap

section Associated

variable [Module ℚ X] [Module ℚ Y]
variable (P : RootPairing I ℚ X Y) [Fintype I] [P.IsRootSystem]
  [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]

/-- The associated split linear group is a split real form of a complex
almost-simple algebraic group with root system `Δ♯` and cocharacter lattice `L`.
The datum is the retained datum for simply laced systems and type `G₂`, and
the dual datum for the other systems.

Blueprint: unitary_shimura.associated_linear_group
-/
def IsAssociatedSplitLinearGroup (long : I)
    (hmax : ∀ i, P.RootForm (P.root i) (P.root i) ≤ P.RootForm (P.root long) (P.root long))
    (G : Grp (Over S)) (T : Subobject G) : Prop := by
  classical
  exact if h : (∀ i, relativeRootLength P long i = 1) ∨ P.IsG2 then
    Nonempty (SplitRealRootDatum (associatedRootDatum P) G T)
  else
    letI := P.not_isG2_iff_isNotG2.mp (fun hG₂ ↦ h (Or.inr hG₂))
    Nonempty (SplitRealRootDatum (associatedDualRootDatum P long hmax) G T)

/-- In the retained case, the prescribed algebraic root datum is the one
on the original root system with its associated cocharacter lattice.

Blueprint: unitary_shimura.associated_linear_group
-/
theorem isAssociatedSplitLinearGroup_iff_of_retained (long : I)
    (hmax : ∀ i, P.RootForm (P.root i) (P.root i) ≤ P.RootForm (P.root long) (P.root long))
    (h : (∀ i, relativeRootLength P long i = 1) ∨ P.IsG2)
    (G : Grp (Over S)) (T : Subobject G) :
    IsAssociatedSplitLinearGroup P long hmax G T ↔
      Nonempty (SplitRealRootDatum (associatedRootDatum P) G T) := by
  simp [IsAssociatedSplitLinearGroup, h]

/-- In the dual case, the prescribed algebraic root datum is the one on the
dual root system with its associated cocharacter lattice.

Blueprint: unitary_shimura.associated_linear_group
-/
theorem isAssociatedSplitLinearGroup_iff_of_dual (long : I)
    (hmax : ∀ i, P.RootForm (P.root i) (P.root i) ≤ P.RootForm (P.root long) (P.root long))
    (h : ¬ ∀ i, relativeRootLength P long i = 1) (hG₂ : ¬ P.IsG2)
    (G : Grp (Over S)) (T : Subobject G) :
    let := P.not_isG2_iff_isNotG2.mp hG₂
    IsAssociatedSplitLinearGroup P long hmax G T ↔
      Nonempty (SplitRealRootDatum (associatedDualRootDatum P long hmax) G T) := by
  simp [IsAssociatedSplitLinearGroup, h, hG₂]

variable {long : I}
  {hmax : ∀ i, P.RootForm (P.root i) (P.root i) ≤ P.RootForm (P.root long) (P.root long)}

/-- Given the existence of a split real group with the associated datum,
fix such an algebraic group together with its split maximal torus.

Blueprint: unitary_shimura.associated_linear_group
-/
def associatedSplitLinearGroup
    (h : ∃ (G : Grp (Over S)) (T : Subobject G), IsAssociatedSplitLinearGroup P long hmax G T) :
    Grp (Over S) := h.choose

/-- The split maximal torus fixed in the associated split real group.

Blueprint: unitary_shimura.associated_linear_group
-/
def associatedSplitMaximalTorus
    (h : ∃ (G : Grp (Over S)) (T : Subobject G), IsAssociatedSplitLinearGroup P long hmax G T) :
    Subobject (associatedSplitLinearGroup P h) := h.choose_spec.choose

/-- The chosen group and torus have the associated root datum.

Blueprint: unitary_shimura.associated_linear_group
-/
theorem isAssociatedSplitLinearGroup_associatedSplitLinearGroup
    (h : ∃ (G : Grp (Over S)) (T : Subobject G), IsAssociatedSplitLinearGroup P long hmax G T) :
    IsAssociatedSplitLinearGroup P long hmax (associatedSplitLinearGroup P h)
      (associatedSplitMaximalTorus P h) := h.choose_spec.choose_spec

section TorusComparison

local instance latticeFree {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L : Submodule ℤ V) [Module.Finite ℤ L] : Module.Free ℤ L := by
  let : IsAddTorsionFree V := IsAddTorsionFree.of_module_rat V
  exact Module.free_of_finite_type_torsion_free'

variable {G G' : Grp (Over S)} {T : Subobject G} {T' : Subobject G'}

omit [P.IsReduced] [P.IsIrreducible] in
/-- When the root system is retained, the associated torus homomorphism
induces multiplication by two on the prescribed cocharacters.

Blueprint: unitary_shimura.associated_linear_group
-/
theorem exists_associatedTorusHom_of_retained
    (original : SplitRealRootDatum
      (rootDatumOnCoweightLattice P (P.corootSpan ℤ) (corootSpan_le_integralCoweightLattice P) le_rfl) G T)
    (sharp : SplitRealRootDatum (associatedRootDatum P) G' T') :
    ∃ f : Torus T' ⟶ Torus T, ∀ y,
      sharp.cocharacter y ≫ f = original.cocharacter
        (associatedLatticeMap P (associatedScaling : Y ≃ₗ[ℚ] Y).toLinearMap (P.corootSpan ℤ) y) :=
  sharp.exists_torusHom original _

omit [P.IsReduced] [P.IsIrreducible] in
/-- When the dual root system is used, the associated torus homomorphism
induces twice the normalized weight-to-coweight isomorphism on the prescribed
cocharacters.

Blueprint: unitary_shimura.associated_linear_group
-/
theorem exists_associatedTorusHom_of_dual (h : P.IsNotG2)
    (original : SplitRealRootDatum
      (rootDatumOnCoweightLattice P (P.corootSpan ℤ) (corootSpan_le_integralCoweightLattice P) le_rfl) G T)
    (sharp : let := h; SplitRealRootDatum (associatedDualRootDatum P long hmax) G' T') :
    ∃ f : Torus T' ⟶ Torus T, ∀ y,
      sharp.cocharacter y ≫ f = original.cocharacter
        (associatedLatticeMap P.flip (associatedDualScaling P long).toLinearMap (P.corootSpan ℤ) y) :=
  sharp.exists_torusHom original _

end TorusComparison

end Associated

end Langlands.RealCoveringGroups
