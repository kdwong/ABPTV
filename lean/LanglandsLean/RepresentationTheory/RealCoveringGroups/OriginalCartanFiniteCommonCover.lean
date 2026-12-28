import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalIrreducibleMatrixFamily
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCentralCommonKernel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ConnectedGraphCoverings
import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.OriginalHermitianPullback
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringLieEquivalence
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.OpenSubgroupLieEquivalence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCartanComplexRepresentation
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.AmbientRootNormalization

/-!
# The finite common cover of the original identity components

The original real matrix realizations and original Cartan involutions
construct all Hermitian representation hypotheses. The actual two
identity-component inclusion differentials conjugate the prescribed
original Lie equivalence. The graph projections have finite central
kernels as proved conclusions, with the full centre retained.
Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

/-!
## Central finiteness from the two original Hermitian representations

Every irreducible matrix family, actual differential trace factorization
and determinant identity is derived from the original ambient actions.
The subgroup and both ambient representations retain their original values.
-/

section

open scoped MonoidAlgebra ContDiff Manifold Matrix Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing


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

end

/-!
## Finite central graph coverings from the original Hermitian actions

The original graph integration and both actual projections are retained.
Every kernel finiteness assertion is derived from the two pulled-back
original representations and the actual projection differentials.
The complete original centre is preserved.
-/

section

open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- The connected graph integration has two finite central covering
projections under the original faithful Hermitian representation
hypotheses. No kernel finiteness or matrix trace identity is assumed.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_finite_connected_graph_central_coverings
    {E F HE HF G H V W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace HE] [TopologicalSpace HF]
    (I : ModelWithCorners ℝ E HE) (J : ModelWithCorners ℝ F HF)
    [I.Boundaryless] [J.Boundaryless]
    [Group G] [TopologicalSpace G] [ChartedSpace HE G] [LieGroup I ∞ G]
    [T2Space G] [ConnectedSpace G]
    [Group H] [TopologicalSpace H] [ChartedSpace HF H] [LieGroup J ∞ H]
    [T2Space H] [ConnectedSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]
    (hV : Module.Finite ℂ V) (hW : Module.Finite ℂ W)
    (ρ : Representation ℂ G V) (τ : Representation ℂ H W)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hτ : IsSmoothFiniteRepresentation (I := J) hW τ)
    (hinjρ : Function.Injective ρ) (hinjτ : Function.Injective τ)
    (hadjρ : ∀ g : G, ∃ h : G, (ρ g).adjoint = ρ h)
    (hadjτ : ∀ g : H, ∃ h : H, (τ g).adjoint = τ h)
    (hfaithρ : Function.Injective (finiteRepresentationDifferential hV ρ hρ))
    (hfaithτ : Function.Injective (finiteRepresentationDifferential hW τ hτ))
    (hsymρ : ∀ Z ∈ LieAlgebra.center ℝ (GroupLieAlgebra I G),
      (finiteRepresentationDifferential hV ρ hρ Z).IsSymmetric)
    (hsymτ : ∀ Z ∈ LieAlgebra.center ℝ (GroupLieAlgebra J H),
      (finiteRepresentationDifferential hW τ hτ Z).IsSymmetric)
    (hsum : (LieAlgebra.center ℝ (GroupLieAlgebra I G)).toSubmodule ⊔
      (LieAlgebra.derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule = ⊤)
    (L : GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ GroupLieAlgebra J H) :
    ∃ A : LieGroups.LieHomomorphismGraphIntegration L.toLieHom,
      let IA := 𝓘(ℝ, LieGroups.lieSubalgebraModelSubmodule
        (LieGroups.lieHomomorphismGraph L.toLieHom))
      IsLocalDiffeomorph IA I ∞ A.sourceHom ∧
      IsLocalDiffeomorph IA J ∞ A.targetHom ∧
      Function.Surjective A.sourceHom ∧ Function.Surjective A.targetHom ∧
      IsCoveringMap (A.sourceHom : A.Carrier → G) ∧
      IsCoveringMap (A.targetHom : A.Carrier → H) ∧
      A.sourceHom.ker ≤ Subgroup.center A.Carrier ∧
      A.targetHom.ker ≤ Subgroup.center A.Carrier ∧
      Finite A.sourceHom.ker ∧ Finite A.targetHom.ker ∧
      Function.Injective (fun x : A.Carrier ↦ (A.sourceHom x, A.targetHom x)) ∧
      Function.Bijective (LieGroups.homLieDifferential (I := IA) (J := I) A.sourceHom) ∧
      Function.Bijective (LieGroups.homLieDifferential (I := IA) (J := J) A.targetHom) ∧
      ∀ X, LieGroups.homLieDifferential (I := IA) (J := J) A.targetHom X =
        L (LieGroups.homLieDifferential (I := IA) (J := I) A.sourceHom X) := by
  letI := hV
  letI := hW
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  obtain ⟨A, hloc₁, hloc₂, hs₁, hs₂, hc₁, hc₂, hz₁, hz₂, hpair, hd₁, hd₂, hrel⟩ :=
    exists_connected_graph_central_coverings I J L
  let IA := 𝓘(ℝ, LieGroups.lieSubalgebraModelSubmodule
    (LieGroups.lieHomomorphismGraph L.toLieHom))
  let : CompleteSpace (LieGroups.lieSubalgebraModelSubmodule
      (LieGroups.lieHomomorphismGraph L.toLieHom)) := FiniteDimensional.complete ℝ _
  obtain ⟨r₁, _, hr₁, _, _⟩ :=
    exists_real_complex_lieEquiv_of_localDiffeomorph IA I A.sourceHom hloc₁
  obtain ⟨r₂, _, hr₂, _, _⟩ :=
    exists_real_complex_lieEquiv_of_localDiffeomorph IA J A.targetHom hloc₂
  let ρhat := ρ.comp A.sourceHom
  let τhat := τ.comp A.targetHom
  have hρhat := hρ.comp A.sourceHom A.contMDiff_sourceHom
  have hτhat := hτ.comp A.targetHom A.contMDiff_targetHom
  obtain ⟨hfaithρhat, hsymρhat, hAdjρhat⟩ := original_finite_pullback_differential_properties
    I IA hV ρ hρ A.sourceHom A.contMDiff_sourceHom r₁ hr₁ hfaithρ hsymρ
  obtain ⟨hfaithτhat, hsymτhat, hAdjτhat⟩ := original_finite_pullback_differential_properties
    J IA hW τ hτ A.targetHom A.contMDiff_targetHom r₂ hr₂ hfaithτ hsymτ
  have hadjρhat := hAdjρhat hs₁ hadjρ
  have hadjτhat := hAdjτhat hs₂ hadjτ
  have hsumHat := center_sup_derived_toSubmodule_eq_top_of_lieEquiv r₁ hsum
  have hfin₁ : Finite A.sourceHom.ker := by
    apply finite_central_subgroup_of_original_hermitian_representations IA hV hW
      ρhat τhat hρhat hτhat hadjρhat hadjτhat hfaithρhat hfaithτhat
      hsymρhat hsymτhat hsumHat A.sourceHom.ker hz₁
    · intro x
      change ρ (A.sourceHom (x : A.Carrier)) = 1
      rw [show A.sourceHom (x : A.Carrier) = 1 from x.property, map_one]
    · intro x y hxy
      apply Subtype.ext
      apply hpair
      apply Prod.ext
      · exact x.property.trans y.property.symm
      · exact hinjτ hxy
  have hfin₂ : Finite A.targetHom.ker := by
    apply finite_central_subgroup_of_original_hermitian_representations IA hW hV
      τhat ρhat hτhat hρhat hadjτhat hadjρhat hfaithτhat hfaithρhat
      hsymτhat hsymρhat hsumHat A.targetHom.ker hz₂
    · intro x
      change τ (A.targetHom (x : A.Carrier)) = 1
      rw [show A.targetHom (x : A.Carrier) = 1 from x.property, map_one]
    · intro x y hxy
      apply Subtype.ext
      apply hpair
      apply Prod.ext
      · exact hinjρ hxy
      · exact x.property.trans y.property.symm
  exact ⟨A, hloc₁, hloc₂, hs₁, hs₂, hc₁, hc₂, hz₁, hz₂, hfin₁, hfin₂,
    hpair, hd₁, hd₂, hrel⟩

end

/-!
## The original Hermitian representation on the actual identity component

The action is the literal original restriction. Its actual inclusion
differential gives the Lie equivalence; the original continuous Cartan
automorphism gives adjoint stability within that identity component.
The full centre is retained.
-/

section

open Topology
open scoped ContDiff Manifold

attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- Literal restriction to the original identity component retains group
and actual differential faithfulness, adjoint stability and symmetry of
the full centre, through the actual open-subgroup inclusion differential.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem original_hermitian_identityComponent_properties
    {E G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [T2Space G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ G V)
    (hρ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, E)) hV ρ)
    (hinj : Function.Injective ρ)
    (hfaith : Function.Injective (finiteRepresentationDifferential hV ρ hρ))
    (θ : MulAut G) (hθ : Continuous θ)
    (hadj : ∀ g : G, (ρ g).adjoint = ρ (θ g⁻¹))
    (hsym : ∀ Z ∈ LieAlgebra.center ℝ (GroupLieAlgebra 𝓘(ℝ, E) G),
      (finiteRepresentationDifferential hV ρ hρ Z).IsSymmetric)
    (hsum : (LieAlgebra.center ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)).toSubmodule ⊔
      (LieAlgebra.derivedSeries ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) 1).toSubmodule = ⊤) :
    let I := 𝓘(ℝ, E)
    let S := Subgroup.connectedComponentOfOne G
    let : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace E G
    let : Fact (IsOpen (S : Set G)) := ⟨isOpen_connectedComponent⟩
    ∃ (r : GroupLieAlgebra I S ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G)
      (hρ₀ : IsSmoothFiniteRepresentation (I := I) hV (ρ.comp S.subtype)),
      (∀ X, r X = LieGroups.homLieDifferential (I := I) (J := I) S.subtype X) ∧
      Function.Injective (ρ.comp S.subtype) ∧
      Function.Injective (finiteRepresentationDifferential hV (ρ.comp S.subtype) hρ₀) ∧
      (∀ g : S, ∃ h : S, ((ρ.comp S.subtype) g).adjoint = (ρ.comp S.subtype) h) ∧
      (∀ Z ∈ LieAlgebra.center ℝ (GroupLieAlgebra I S),
        (finiteRepresentationDifferential hV (ρ.comp S.subtype) hρ₀ Z).IsSymmetric) ∧
      (LieAlgebra.center ℝ (GroupLieAlgebra I S)).toSubmodule ⊔
        (LieAlgebra.derivedSeries ℝ (GroupLieAlgebra I S) 1).toSubmodule = ⊤ := by
  dsimp only
  let I := 𝓘(ℝ, E)
  let S := Subgroup.connectedComponentOfOne G
  let : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace E G
  let : Fact (IsOpen (S : Set G)) := ⟨isOpen_connectedComponent⟩
  let O : TopologicalSpace.Opens G := ⟨(S : Set G), isOpen_connectedComponent⟩
  have hsub : ContMDiff I I ∞ (S.subtype : S → G) := contMDiff_subtype_val (U := O)
  obtain ⟨r, _, hr, _, _⟩ := exists_real_complex_lieEquiv_openSubgroup I S
  have hρ₀ := hρ.comp S.subtype hsub
  obtain ⟨hfaith₀, hsym₀, _⟩ := original_finite_pullback_differential_properties
    I I hV ρ hρ S.subtype hsub r hr hfaith hsym
  refine ⟨r, hρ₀, hr, hinj.comp Subtype.val_injective, hfaith₀, ?_, hsym₀,
    center_sup_derived_toSubmodule_eq_top_of_lieEquiv r hsum⟩
  intro g
  have hy : θ ((g : G)⁻¹) ∈ S := by
    change θ ((g : G)⁻¹) ∈ connectedComponent (1 : G)
    have h := hθ.mapsTo_connectedComponent (1 : G) (S.inv_mem g.property)
    simpa only [map_one] using h
  exact ⟨⟨θ ((g : G)⁻¹), hy⟩, hadj (g : G)⟩

end

open LieAlgebra Topology
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4500000 in
/-- Construct the finite common central graph cover of the actual
identity components from the original faithful real Cartan realizations.
The full original Lie equivalence is retained through the actual
identity-component inclusion differentials.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_cartan_identityComponents_finite_common_cover
    {E F G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [T2Space G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [ChartedSpace F H] [LieGroup 𝓘(ℝ, F) ∞ H] [T2Space H]
    [HasCentralRadical ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)]
    [HasCentralRadical ℝ (GroupLieAlgebra 𝓘(ℝ, F) H)]
    (n m : ℕ) (θ : MulAut G) (ϑ : MulAut H)
    (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ)
    (hϑ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ ϑ)
    (R : G →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (Q : H →* (Matrix (Fin m) (Fin m) ℝ)ˣ)
    (hR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ R)
    (hQ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, Matrix (Fin m) (Fin m) ℝ) ∞ Q)
    (hRi : Function.Injective R) (hQi : Function.Injective Q)
    (hRθ : ∀ g, (R (θ g) : Matrix (Fin n) (Fin n) ℝ) =
      (↑((R g)⁻¹) : Matrix (Fin n) (Fin n) ℝ)ᵀ)
    (hQϑ : ∀ h, (Q (ϑ h) : Matrix (Fin m) (Fin m) ℝ) =
      (↑((Q h)⁻¹) : Matrix (Fin m) (Fin m) ℝ)ᵀ)
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) [a.IsCartanSubalgebra]
    (b : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, F) H)) [b.IsCartanSubalgebra]
    (ha : ∀ X : a, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) θ 1
      (X : GroupLieAlgebra 𝓘(ℝ, E) G) = -(X : GroupLieAlgebra 𝓘(ℝ, E) G))
    (hb : ∀ X : b, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) ϑ 1
      (X : GroupLieAlgebra 𝓘(ℝ, F) H) = -(X : GroupLieAlgebra 𝓘(ℝ, F) H))
    (L : GroupLieAlgebra 𝓘(ℝ, E) G ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, F) H) :
    let I := 𝓘(ℝ, E)
    let J := 𝓘(ℝ, F)
    let G₀ := Subgroup.connectedComponentOfOne G
    let H₀ := Subgroup.connectedComponentOfOne H
    let : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace E G
    let : LocallyConnectedSpace H := ChartedSpace.locallyConnectedSpace F H
    let : Fact (IsOpen (G₀ : Set G)) := ⟨isOpen_connectedComponent⟩
    let : Fact (IsOpen (H₀ : Set H)) := ⟨isOpen_connectedComponent⟩
    ∃ (rG : GroupLieAlgebra I G₀ ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G)
      (rH : GroupLieAlgebra J H₀ ≃ₗ⁅ℝ⁆ GroupLieAlgebra J H),
      (∀ X, rG X = LieGroups.homLieDifferential (I := I) (J := I) G₀.subtype X) ∧
      (∀ X, rH X = LieGroups.homLieDifferential (I := J) (J := J) H₀.subtype X) ∧
      let L₀ := rG.trans (L.trans rH.symm)
      ∃ A : LieGroups.LieHomomorphismGraphIntegration L₀.toLieHom,
        let IA := 𝓘(ℝ, LieGroups.lieSubalgebraModelSubmodule
          (LieGroups.lieHomomorphismGraph L₀.toLieHom))
        IsLocalDiffeomorph IA I ∞ A.sourceHom ∧
        IsLocalDiffeomorph IA J ∞ A.targetHom ∧
        Function.Surjective A.sourceHom ∧ Function.Surjective A.targetHom ∧
        IsCoveringMap (A.sourceHom : A.Carrier → G₀) ∧
        IsCoveringMap (A.targetHom : A.Carrier → H₀) ∧
        A.sourceHom.ker ≤ Subgroup.center A.Carrier ∧
        A.targetHom.ker ≤ Subgroup.center A.Carrier ∧
        Finite A.sourceHom.ker ∧ Finite A.targetHom.ker ∧
        Function.Injective (fun x : A.Carrier ↦ (A.sourceHom x, A.targetHom x)) ∧
        ∀ X, rH (LieGroups.homLieDifferential (I := IA) (J := J) A.targetHom X) =
          L (rG (LieGroups.homLieDifferential (I := IA) (J := I) A.sourceHom X)) := by
  let I := 𝓘(ℝ, E)
  let J := 𝓘(ℝ, F)
  let G₀ := Subgroup.connectedComponentOfOne G
  let H₀ := Subgroup.connectedComponentOfOne H
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  let : FiniteDimensional ℝ (GroupLieAlgebra I G) :=
    inferInstanceAs (FiniteDimensional ℝ E)
  let : FiniteDimensional ℝ (GroupLieAlgebra J H) :=
    inferInstanceAs (FiniteDimensional ℝ F)
  let : ConnectedSpace G₀ := by
    change ConnectedSpace (connectedComponent (1 : G))
    exact isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let : ConnectedSpace H₀ := by
    change ConnectedSpace (connectedComponent (1 : H))
    exact isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace E G
  let : LocallyConnectedSpace H := ChartedSpace.locallyConnectedSpace F H
  let : Fact (IsOpen (G₀ : Set G)) := ⟨isOpen_connectedComponent⟩
  let : Fact (IsOpen (H₀ : Set H)) := ⟨isOpen_connectedComponent⟩
  let VG := EuclideanSpace ℂ (Fin n)
  let VH := EuclideanSpace ℂ (Fin m)
  let hVG : Module.Finite ℂ VG := inferInstance
  let hVH : Module.Finite ℂ VH := inferInstance
  obtain ⟨ρ, hρ, hiρ, hdρ, haρ, hzρ⟩ :=
    exists_original_faithful_cartan_complex_representation n θ hθ R hR hRi hRθ a ha
  obtain ⟨τ, hτ, hiτ, hdτ, haτ, hzτ⟩ :=
    exists_original_faithful_cartan_complex_representation m ϑ hϑ Q hQ hQi hQϑ b hb
  have hsumG : (LieAlgebra.center ℝ (GroupLieAlgebra I G)).toSubmodule ⊔
      (LieAlgebra.derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule = ⊤ :=
    center_sup_derived_toSubmodule
  have hsumH : (LieAlgebra.center ℝ (GroupLieAlgebra J H)).toSubmodule ⊔
      (LieAlgebra.derivedSeries ℝ (GroupLieAlgebra J H) 1).toSubmodule = ⊤ :=
    center_sup_derived_toSubmodule
  obtain ⟨rG, hρ₀, hrG, hiρ₀, hdρ₀, haρ₀, hzρ₀, hsumG₀⟩ :=
    original_hermitian_identityComponent_properties hVG ρ hρ hiρ hdρ
      θ hθ.continuous haρ hzρ hsumG
  obtain ⟨rH, hτ₀, hrH, hiτ₀, hdτ₀, haτ₀, hzτ₀, hsumH₀⟩ :=
    original_hermitian_identityComponent_properties hVH τ hτ hiτ hdτ
      ϑ hϑ.continuous haτ hzτ hsumH
  let L₀ := rG.trans (L.trans rH.symm)
  obtain ⟨A, hloc₁, hloc₂, hs₁, hs₂, hc₁, hc₂, hz₁, hz₂,
      hfin₁, hfin₂, hpair, _, _, hrel⟩ :=
    exists_finite_connected_graph_central_coverings I J hVG hVH
      (ρ.comp G₀.subtype) (τ.comp H₀.subtype) hρ₀ hτ₀ hiρ₀ hiτ₀
      haρ₀ haτ₀ hdρ₀ hdτ₀ hzρ₀ hzτ₀ hsumG₀ L₀
  refine ⟨rG, rH, hrG, hrH, A, hloc₁, hloc₂, hs₁, hs₂,
    hc₁, hc₂, hz₁, hz₂, hfin₁, hfin₂, hpair, ?_⟩
  intro X
  have h := congrArg rH (hrel X)
  change rH _ = rH (rH.symm (L (rG _))) at h
  exact h.trans (rH.apply_symm_apply _)

end Langlands.RealCoveringGroups
