import LanglandsLean.RepresentationTheory.RealCoveringGroups.ConnectedGraphCoverings
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCentralOriginalRepresentations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalHermitianPullback
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringLieEquivalence

/-!
# Finite central graph coverings from the original Hermitian actions

The original graph integration and both actual projections are retained.
Every kernel finiteness assertion is derived from the two pulled-back
original representations and the actual projection differentials.
The complete original centre is preserved.
Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance finiteGraphCoverRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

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

end Langlands.RealCoveringGroups
