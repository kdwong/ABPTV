import LanglandsLean.RepresentationTheory.RealCoveringGroups.JointDistinguishedSubquotientEquivalence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviInducingData

/-! # Comparison of the distinguished Levi quotients in the finite Cartan coordinates -/

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- A parameter comparison using the finite Cartan of the Levi gives the
same comparison for the series with the restricted ambient inducing maps.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem jointCompactTypeSubquotientsEquivalent_restrict_via_finiteCartan
    {E ED EK G B M N A V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup ED] [NormedSpace ℝ ED]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [Group B] [Group M] [Group N] [TopologicalSpace N] [DiscreteTopology N]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (D K : Subgroup G) [ChartedSpace ED D] [ChartedSpace EK K]
    [LieGroup 𝓘(ℝ, EK) ∞ K] [T2Space K] [CompactSpace K]
    (qB : D →* B) (qM : N ≃* M)
    (m : B →* M) (logA : B →* Multiplicative A) (δ : Representation ℂ M V)
    (roots : Finset (A →ₗ[ℝ] ℝ)) (μ : Representation ℂ K V)
    [Representation.IsIrreducible (μ.comp (D.comap K.subtype).subtype)]
    (hi : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, E) ∞ K.subtype)
    (b : G → D) (k : G → K) (hBK : ∀ x, (b x : G) * (k x : G) = x)
    (hb : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ED) ∞ b)
    (hk : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EK) ∞ k)
    (hμ : ∀ v : V, ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, V) ∞ (fun u : K ↦ μ u v)) :
    let mJ := qM.symm.toMonoidHom.comp (m.comp qB)
    let logJ := logA.comp qB
    let δJ := δ.comp qM.toMonoidHom
    let I := 𝓘(ℝ, E)
    let P := fun ξ : A →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeries I D K mJ logJ δJ roots ξ
    let Q := fun ξ : A →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeries I D K (m.comp qB) logJ δ roots ξ
    let dP := fun ξ : A →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeriesLieAction I D K mJ logJ δJ roots ξ
    let dQ := fun ξ : A →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeriesLieAction I D K (m.comp qB) logJ δ roots ξ
    Continuous mJ →
    ContMDiff 𝓘(ℝ, ED) 𝓘(ℝ, A) ∞ (fun y : D ↦ (logJ y).toAdd) →
    logJ.comp (K.subtype.subgroupComap D) = 1 →
    δJ.comp (mJ.comp (K.subtype.subgroupComap D)) = μ.comp (D.comap K.subtype).subtype →
    ∀ ξ η, JointCompactTypeSubquotientsEquivalent
      (g := ℂ ⊗[ℝ] GroupLieAlgebra I G)
      (W₁ := (P ξ).toSubmodule) (W₂ := (P η).toSubmodule) μ
      (P ξ).toRepresentation (dP ξ) (P η).toRepresentation (dP η) →
      JointCompactTypeSubquotientsEquivalent
        (g := ℂ ⊗[ℝ] GroupLieAlgebra I G)
        (W₁ := (Q ξ).toSubmodule) (W₂ := (Q η).toSubmodule) μ
        (Q ξ).toRepresentation (dQ ξ) (Q η).toRepresentation (dQ η) := by
  intro mJ logJ δJ I P Q dP dQ hm hlog hlogK hres ξ η h
  have hD (ζ : A →ₗ[ℝ] ℂ) : HasDistinguishedJointTypeSubquotient
      (g := ℂ ⊗[ℝ] GroupLieAlgebra I G) (W := (P ζ).toSubmodule) μ
      (P ζ).toRepresentation (dP ζ) :=
    exists_distinguished_normalizedPrincipalSeries I D K 𝓘(ℝ, ED) 𝓘(ℝ, EK)
      mJ logJ δJ roots ζ hi b k hBK hb hk
      (fun v ↦ contMDiff_normalizedInducingRepresentation 𝓘(ℝ, ED)
        mJ logJ δJ roots ζ hm hlog v) μ hμ hlogK hres
  obtain ⟨eξ, _, heξ⟩ := exists_equiv_principalSeries_restrict_via_finiteCartan (E := E)
    D K qB qM m logA δ roots ξ
  obtain ⟨eη, _, heη⟩ := exists_equiv_principalSeries_restrict_via_finiteCartan (E := E)
    D K qB qM m logA δ roots η
  exact h.of_intertwining_equivs (hD ξ) (hD η) eξ heξ eη heη

end Langlands.RealCoveringGroups
