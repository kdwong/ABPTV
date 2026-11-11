import LieGroups.GraphIntegrationLocalDiffeomorph
import LieGroups.CoveringGroup

/-!
# Common connected central coverings

The graph of the prescribed real Lie algebra equivalence is integrated
as the existing connected immersed subgroup of the product. Both actual
projections are central covering homomorphisms, and their pair is injective.
Finiteness of their kernels requires additional hypotheses.

This file belongs to the node `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped Topology ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance graphCoverRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- The connected integration of the graph gives two actual central
covering projections with the prescribed differential relation.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_connected_graph_central_coverings
    {E F HE HF G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace HE] [TopologicalSpace HF]
    (I : ModelWithCorners ℝ E HE) (J : ModelWithCorners ℝ F HF)
    [I.Boundaryless] [J.Boundaryless]
    [Group G] [TopologicalSpace G] [ChartedSpace HE G] [LieGroup I ∞ G]
    [T2Space G] [ConnectedSpace G]
    [Group H] [TopologicalSpace H] [ChartedSpace HF H] [LieGroup J ∞ H]
    [T2Space H] [ConnectedSpace H]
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
      Function.Injective (fun x : A.Carrier ↦ (A.sourceHom x, A.targetHom x)) ∧
      Function.Bijective (LieGroups.homLieDifferential (I := IA) (J := I) A.sourceHom) ∧
      Function.Bijective (LieGroups.homLieDifferential (I := IA) (J := J) A.targetHom) ∧
      ∀ X, LieGroups.homLieDifferential (I := IA) (J := J) A.targetHom X =
        L (LieGroups.homLieDifferential (I := IA) (J := I) A.sourceHom X) := by
  obtain ⟨A⟩ := LieGroups.nonempty_lieHomomorphismGraphIntegration L.toLieHom
  let IA := 𝓘(ℝ, LieGroups.lieSubalgebraModelSubmodule
    (LieGroups.lieHomomorphismGraph L.toLieHom))
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let : IsTopologicalGroup H := topologicalGroup_of_lieGroup J ∞
  let : IsTopologicalGroup A.Carrier := topologicalGroup_of_lieGroup IA ∞
  have hd₁ := A.sourceDifferential_bijective
  have hd₂ : Function.Bijective
      (LieGroups.homLieDifferential (I := IA) (J := J) A.targetHom) := by
    have heq : LieGroups.homLieDifferential (I := IA) (J := J) A.targetHom =
        fun X ↦ L (LieGroups.homLieDifferential (I := IA) (J := I) A.sourceHom X) := by
      funext X
      exact A.differential_relation X
    rw [heq]
    exact L.bijective.comp hd₁
  have hloc₁ : IsLocalDiffeomorph IA I ∞ A.sourceHom :=
    A.isLocalDiffeomorph_sourceHom
  have hloc₂ : IsLocalDiffeomorph IA J ∞ A.targetHom :=
    LieGroups.isLocalDiffeomorph_hom_of_bijective_differential A.targetHom
      A.contMDiff_targetHom hd₂
  have hs₁ := LieGroups.surjective_hom_of_isLocalHomeomorph
    A.sourceHom hloc₁.isLocalHomeomorph
  have hs₂ := LieGroups.surjective_hom_of_isLocalHomeomorph
    A.targetHom hloc₂.isLocalHomeomorph
  have hc₁ := LieGroups.isCoveringMap_hom_of_isLocalHomeomorph
    A.sourceHom hloc₁.isLocalHomeomorph hs₁
  have hc₂ := LieGroups.isCoveringMap_hom_of_isLocalHomeomorph
    A.targetHom hloc₂.isLocalHomeomorph hs₂
  refine ⟨A, hloc₁, hloc₂, hs₁, hs₂, hc₁, hc₂,
    LieGroups.ker_le_center_of_isCoveringMap A.sourceHom hc₁,
    LieGroups.ker_le_center_of_isCoveringMap A.targetHom hc₂,
    ?_, hd₁, hd₂, fun X ↦ A.differential_relation X⟩
  intro x y hxy
  apply A.presentation.injective
  exact hxy

end Langlands.RealCoveringGroups
