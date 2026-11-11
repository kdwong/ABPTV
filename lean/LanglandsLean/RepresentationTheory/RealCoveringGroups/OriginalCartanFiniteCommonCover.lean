import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCartanComplexRepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalIdentityComponentHermitian
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteConnectedGraphCoverings
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AmbientRootNormalization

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

open LieAlgebra Topology
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup

local instance originalCartanFiniteRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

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
