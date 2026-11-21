import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteLiftedPlanes
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteCartanCenter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACofactorNormalizedRotations

/-! # Integrated normalized rotations on the actual special linear double cover -/

noncomputable section

open Matrix LieAlgebra
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

open scoped SpecialLinearCofactor SpecialOrthogonalCayley

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} {E : Type*}
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [ConnectedSpace E]

local notation "J" => Fin (n + 1)
local notation "G" => Matrix.SpecialLinearGroup J ℝ
local notation "Mat" => Matrix J J ℝ
local notation "K" => specialLinearOrthogonalSubgroup J
local notation "S" => specialLinearCofactorSpace
local notation "Iₗ" j => 𝓘(ℝ, ↥(S j))
local notation "𝔤" j => GroupLieAlgebra (Iₗ j) G
local notation "Sₒ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₒ" => 𝓘(ℝ, ↥Sₒ)
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ × ℝ)
local notation "U" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J
local notation "θ" => typeAInverseTranspose («J» := J)

variable (C : RealCoveringGroup.AlgebraicDoubleCover (Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ) E)
  (hp : IsCoveringMap (C.proj : E → (Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ)))

local notation "Co" => typeACompactOrthogonalCover C
local notation "hpo" => typeACompactOrthogonalCover_isCoveringMap C hp
local notation "Kc" => C.preimage K
local notation "πK" => C.proj.comp (C.preimage K).subtype
local notation "A" => specialLinearDiagonalCartan J
local notation "grot" => typeACoveredCompactPlaneRotation Co hpo

local instance typeAPetiteNormalizedBaseCompact : CompactSpace K := compactSpace_typeACompactCayley
local instance typeAPetiteNormalizedBaseRegularity (j : J) : LieGroup (Iₗ j) (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)
local instance typeAPetiteNormalizedTangentFinite (j : J) : FiniteDimensional ℝ (𝔤 j) :=
  inferInstanceAs (FiniteDimensional ℝ ↥(S j))
set_option backward.isDefEq.respectTransparency false in
local instance typeAPetiteNormalizedLinearComplete (j : J) : CompleteSpace ↥(S j) :=
  FiniteDimensional.complete ℝ _
set_option backward.isDefEq.respectTransparency false in
local instance typeAPetiteNormalizedOrthogonalComplete : CompleteSpace ↥Sₒ :=
  FiniteDimensional.complete ℝ _
local instance typeAPetiteNormalizedCartan {j : J} (D : (𝔤 j) ≃ₗ⁅ℝ⁆ SpecialLinear.sl J ℝ) :
    (typeADiagonalCartanIn D).IsCartanSubalgebra := typeADiagonalCartanIn_isCartan D

set_option backward.isDefEq.respectTransparency false in
/-- For the original covered compact group, the prescribed oriented
plane gives a smooth normalized rotation with the actual covering
involution and the actual integrated rank-one block inclusion. -/
theorem exists_typeACovered_normalizedRootHom_on_plane (j : J)
    (D : (𝔤 j) ≃ₗ⁅ℝ⁆ SpecialLinear.sl J ℝ)
    (hD : ∀ X : 𝔤 j, (D X : Mat) =
      ((show S j from X) : Mat) - ((show S j from X) : Mat).trace • Matrix.single j j 1)
    (α : (typeADiagonalCartanIn D).root) (e : U)
    (hα : ∀ X : typeADiagonalCartanIn D, α.1 X =
      (D X.val : Mat) (e (.inl 0)) (e (.inl 0)) - (D X.val : Mat) (e (.inl 1)) (e (.inl 1)))
    (hfull : grot e (2 * Real.pi) = (Co).z) :
    letI : ChartedSpace ↥Sₒ Kc := typeACoveredCompactChartedSpace Co hpo
    letI : LieGroup Iₒ ∞ Kc := typeACoveredCompactLieGroup Co hpo
    letI : CompactSpace Kc := preimage_compactSpace C K hp
    ∃ φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤 j,
      IsNormalizedRootHom (IG := Iₗ j) (IC := Iₒ) (typeADiagonalCartanIn D) πK θ
        (contMDiff_typeAInverseTranspose j) (contMDiff_typeAInverseTranspose_symm j) α φ ∧
      IsNormalizedRootRotation (IG := Iₗ j) (IK := Iₒ) πK φ (grot e) ∧
      (grot e (2 * Real.pi) : Kc) = (preimageCover C K).z ∧
      ((grot e Real.pi : Kc) : E) ∈ C.preimage (A ⊓ K) ∧
      ∀ X : GroupLieAlgebra I₂ (RealCoveringGroup.RealSL 2),
        mfderiv I₂ (Iₗ j) (typeASpecialLinearPlaneInclusion e) 1 X = φ (sl2TangentLieEquiv X) := by
  letI : ChartedSpace ↥Sₒ Kc := typeACoveredCompactChartedSpace Co hpo
  letI : LieGroup Iₒ ∞ Kc := typeACoveredCompactLieGroup Co hpo
  letI : CompactSpace Kc := preimage_compactSpace C K hp
  letI : ChartedSpace ↥Sₒ (Matrix.specialOrthogonalGroup J ℝ) := specialOrthogonalCayleyChartedSpace
  obtain ⟨φ, hφ, hr, hd⟩ :=
    exists_typeACofactor_normalizedRootHom_on_plane j D hD α e hα
  let q := specialOrthogonalToSpecialLinear J
  have hq : q.comp (Co).proj = πK := by
    exact MonoidHom.ext (typeACompactOrthogonalCover_project_in_ambient C)
  have hloc : IsLocalDiffeomorph Iₒ Iₒ ∞ ((Co).proj : Kc → Matrix.specialOrthogonalGroup J ℝ) :=
    localHomeomorphPullback_isLocalDiffeomorph (hpo).isLocalHomeomorph
  have hi : ContMDiff Iₒ (Iₗ j) ∞ πK := by
    rw [← hq]
    exact (contMDiff_specialOrthogonalToSpecialLinear_cofactor j).comp hloc.contMDiff
  have hproj (t : ℝ) : πK (grot e t) = q (typeACompactPlaneRotation e t) := by
    rw [← hq, MonoidHom.comp_apply, typeACoveredCompactPlaneRotation_proj Co hpo e t]
  have hγ : IsNormalizedRootRotation (IG := Iₗ j) (IK := Iₒ) πK φ (grot e) :=
    ⟨contMDiff_typeACoveredCompactPlaneRotation Co hpo e,
      typeACoveredCompactPlaneRotation_zero Co hpo e,
      typeACoveredCompactPlaneRotation_add Co hpo e,
      by rw [funext hproj]; exact hr.2.2.2⟩
  have hφ' : IsNormalizedRootHom (IG := Iₗ j) (IC := Iₒ) (typeADiagonalCartanIn D) πK θ
      (contMDiff_typeAInverseTranspose j) (contMDiff_typeAInverseTranspose_symm j) α φ :=
    ⟨hi, hφ.2.1, hφ.2.2.1, hφ.2.2.2.1,
      ⟨rootCompactGenerator (I := Iₒ) (grot e) hγ.2.1,
        hγ.mfderiv_rootCompactGenerator hi⟩, hφ.2.2.2.2.2⟩
  refine ⟨φ, hφ', hγ, hfull, ?_, hd⟩
  change πK (grot e Real.pi) ∈ A ⊓ K
  refine ⟨?_, (grot e Real.pi).property⟩
  rw [hproj]
  change typeACompactPlaneRotation e Real.pi ∈ (A).comap q
  rw [typeA_diagonalCartan_comap_specialOrthogonal]
  exact typeA_planeRotation_half_mem_diagonalSigns e

end Langlands.RealCoveringGroups
