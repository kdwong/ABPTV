import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalIrreducibleMatrixFamily
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCentralCommonKernel

/-!
# Central finiteness from the two original Hermitian representations

Every irreducible matrix family, actual differential trace factorization
and determinant identity is derived from the original ambient actions.
The subgroup and both ambient representations retain their original values.
Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped MonoidAlgebra ContDiff Manifold Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance centralOriginalRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance (priority := 100) centralOriginalRealModule (W : Type*) [AddCommGroup W] [Module ℂ W] :
    Module ℝ W := Module.restrictScalars ℝ ℂ W
local instance (priority := 100) centralOriginalRealTower (W : Type*) [AddCommGroup W] [Module ℂ W] :
    IsScalarTower ℝ ℂ W := IsScalarTower.restrictScalars ℝ ℂ W

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
/-- The original smooth adjoint-stable Hermitian actions imply finiteness
of a central subgroup killed by the first action and separated by the
second; all irreducible and matrix hypotheses are derived.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem finite_central_subgroup_of_original_hermitian_representations
    {E H G V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [T2Space G] [ConnectedSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]
    (hV : Module.Finite ℂ V) (hW : Module.Finite ℂ W)
    (ρ : Representation ℂ G V) (τ : Representation ℂ G W)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hτ : IsSmoothFiniteRepresentation (I := I) hW τ)
    (hadjρ : ∀ g : G, ∃ h : G, (ρ g).adjoint = ρ h)
    (hadjτ : ∀ g : G, ∃ h : G, (τ g).adjoint = τ h)
    (hfaithρ : Function.Injective (finiteRepresentationDifferential hV ρ hρ))
    (hfaithτ : Function.Injective (finiteRepresentationDifferential hW τ hτ))
    (hsymρ : ∀ Z ∈ LieAlgebra.center ℝ (GroupLieAlgebra I G),
      (finiteRepresentationDifferential hV ρ hρ Z).IsSymmetric)
    (hsymτ : ∀ Z ∈ LieAlgebra.center ℝ (GroupLieAlgebra I G),
      (finiteRepresentationDifferential hW τ hτ Z).IsSymmetric)
    (hsum : (LieAlgebra.center ℝ (GroupLieAlgebra I G)).toSubmodule ⊔
      (LieAlgebra.derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule = ⊤)
    (S : Subgroup G) (hS : S ≤ Subgroup.center G)
    (hkill : ∀ x : S, ρ (x : G) = 1)
    (hjoint : Function.Injective (fun x : S ↦ τ (x : G))) : Finite S := by
  obtain ⟨s₁, hF₁, R₁, hR₁, htop₁, hn₁, hirr₁, hπ₁, hgroup₁, hD₁, hZ₁⟩ :=
    exists_original_irreducible_matrix_family I hV ρ hρ hadjρ hfaithρ hsymρ
  obtain ⟨s₂, hF₂, R₂, hR₂, htop₂, hn₂, hirr₂, hπ₂, hgroup₂, hD₂, hZ₂⟩ :=
    exists_original_irreducible_matrix_family I hW τ hτ hadjτ hfaithτ hsymτ
  let n₁ (P : s₁) := Module.finrank ℂ P.val
  let n₂ (P : s₂) := Module.finrank ℂ P.val
  let e₁ (P : s₁) := letI := hF₁ P; (Module.finBasis ℂ P.val).equivFun
  let e₂ (P : s₂) := letI := hF₂ P; (Module.finBasis ℂ P.val).equivFun
  let π₁ (P : s₁) := ((e₁ P).conjAlgEquiv ℂ).toMonoidHom.comp
    (Representation.ofModule' (k := ℂ) (G := G) P.val)
  let π₂ (P : s₂) := ((e₂ P).conjAlgEquiv ℂ).toMonoidHom.comp
    (Representation.ofModule' (k := ℂ) (G := G) P.val)
  letI (P : s₂) : Representation.IsIrreducible (π₂ P) := hirr₂ P
  have hkillR (x : S) (P : s₁) : R₁ P (x : G) = 1 := by
    have hrestricted : Representation.ofModule' (k := ℂ) (G := G) P.val (x : G) = 1 := by
      apply LinearMap.ext
      intro w
      apply Subtype.ext
      apply ρ.asModuleEquiv.injective
      change ρ.asModuleEquiv ((MonoidAlgebra.of ℂ G (x : G)) •
        (w : ρ.asModule)) = ρ.asModuleEquiv (w : ρ.asModule)
      rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]
      change ρ (x : G) (ρ.asModuleEquiv (w : ρ.asModule)) = _
      rw [hkill x, Module.End.one_apply]
    apply Units.ext
    apply (Matrix.toLinAlgEquiv' : Matrix (Fin (n₁ P)) (Fin (n₁ P)) ℂ ≃ₐ[ℂ]
      Module.End ℂ (Fin (n₁ P) → ℂ)).injective
    change Matrix.toLinAlgEquiv' (R₁ P (x : G) : Matrix (Fin (n₁ P)) (Fin (n₁ P)) ℂ) =
      Matrix.toLinAlgEquiv' (1 : Matrix (Fin (n₁ P)) (Fin (n₁ P)) ℂ)
    rw [map_one]
    apply LinearMap.ext
    intro v
    change (R₁ P (x : G) : Matrix (Fin (n₁ P)) (Fin (n₁ P)) ℂ) *ᵥ v = v
    rw [← hπ₁ P (x : G) v]
    change e₁ P (Representation.ofModule' (k := ℂ) (G := G) P.val
      (x : G) ((e₁ P).symm v)) = v
    rw [hrestricted, Module.End.one_apply, LinearEquiv.apply_symm_apply]
  have hjointR : Function.Injective (fun x : S ↦ fun P : s₂ ↦ R₂ P (x : G)) := by
    intro x y hxy
    apply hjoint
    exact hgroup₂ (x : G) (y : G) (fun P ↦ congrFun hxy P)
  exact finite_central_common_kernel_of_real_infinitesimal_scalars I n₁ n₂
    hn₁ hn₂ R₁ hR₁ R₂ hR₂ π₂ hπ₂ hsum hD₁ hZ₁ hZ₂ S hS hkillR hjointR

end Langlands.RealCoveringGroups
