import LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraCenter

/-! # The infinitesimal character of an irreducible Harish-Chandra module

The finite central-character theorem for an admissible finitely generated
module applies to the original irreducible module itself. This removes
the need to assume an infinitesimal character when applying the
distinguished-constituent characterization. Identification of this
character with a normalized Cartan parameter is a further assertion.

The tensor product is the complexification of the real Lie algebra.
The module over the joint action algebra is its existing action on the
given representation space. No representation space is replaced.
The lemma is deliberately unmarked and does not witness Theorem 1.5.
-/

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {EG HG EK HK G K V : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G] [T2Space G]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [CompleteSpace EK]
  [FiniteDimensional ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK} [IK.Boundaryless]
  [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K]
  [T2Space K] [CompactSpace K] [ConnectedSpace K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

private local instance irreducibleHarishChandraRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every irreducible Harish-Chandra module for the given connected
compact group has an infinitesimal character. -/
theorem exists_infinitesimalCharacter_of_simple_harishChandra
    (i : K →* G) (ρ : Representation ℂ K V)
    (d : (ℂ ⊗[ℝ] GroupLieAlgebra IG G) →ₗ⁅ℂ⁆ Module.End ℂ V)
    [IsSimpleModule (jointActionAlgebra ρ d) V]
    (h : IsHarishChandraModule (IG := IG) (IK := IK) i ρ d) :
    ∃ χ : Subalgebra.center ℂ
        (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra IG G)) →ₐ[ℂ] ℂ,
      HasInfinitesimalCharacter d χ := by
  let j : GroupLieAlgebra IK K → ℂ ⊗[ℝ] GroupLieAlgebra IG G :=
    fun X ↦ 1 ⊗ₜ[ℝ] (mfderiv IK IG i 1 X)
  obtain ⟨s, hs⟩ := exists_finset_infinitesimalCharacters_of_isAdmissible
    ρ h.isSmoothLocallyFinite h.isAdmissible d h.2.2.2.2.2.2 j h.2.2.2.2.2.1
  obtain ⟨χ, _, hχ⟩ := hs V
  refine ⟨χ, ?_⟩
  have hd : jointActionModuleLieHom ρ d V = d := by
    ext X v
    rfl
  simpa only [hd] using hχ

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.exists_infinitesimalCharacter_of_simple_harishChandra
