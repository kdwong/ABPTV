import LanglandsLean.RepresentationTheory.RealCoveringGroups.DefiniteSpinVectorCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCoveringSubgroups
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRealLieSimplicity
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SpinCliffordClosure

/-! # The definite spin double cover on the original Clifford group -/

noncomputable section

open AlgebraicGeometry CategoryTheory Langlands.ClassicalAndExceptionalGroups Matrix Module RealCoveringGroup Scheme
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold Langlands.RealCoveringGroups.SpecialOrthogonalCayley

namespace Langlands.RealCoveringGroups

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup
  originalRealLieSimplicityT2 originalRealLieSimplicityRegularity originalRealLieSimplicityAlgClosure

variable {J : Type} [Fintype J] [DecidableEq J]
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ
variable (s : ℝ)
local notation "Q" => QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ s)
variable
  [TopologicalSpace (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ s)))]
  [IsModuleTopology ℝ (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ s)))]

private local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

/-- In definite dimension at least two, the actual Clifford group is a
connected compact double cover of the special orthogonal group. -/
theorem exists_definiteSpin_actualCover (hs : s = 1 ∨ s = -1) (hn : 1 < Fintype.card J) :
    ∃ C : AlgebraicDoubleCover SO (spinGroup Q),
      IsCoveringMap (C.proj : spinGroup Q → SO) ∧
      (C.z : CliffordAlgebra Q) = -1 ∧
      (∀ g, (C.proj g).val = LinearMap.toMatrixAlgEquiv'
        (spinVectorAction Q g : Module.End ℝ (J → ℝ))) ∧
      CompactSpace (spinGroup Q) ∧ T2Space (spinGroup Q) ∧ LocallyPathConnectedSpace (spinGroup Q) := by
  letI : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.mp hn
  letI : FiniteDimensional ℝ (CliffordAlgebra Q) := finiteDimensional_cliffordAlgebra Q
  letI : IsTopologicalGroup (spinGroup Q) := isTopologicalGroup_spinGroup Q
  let b := Module.finBasis ℝ (CliffordAlgebra Q)
  let G := spinCliffordClosure Q b
  let Gℝ := specOver ℝ ℝ ⟶ G.X
  letI : Smooth G.X.hom := smooth_spinCliffordClosure Q b
  let V := Fin (realPointsDimension G.X.left) → ℝ
  let I := 𝓘(ℝ, V)
  letI : IsTopologicalGroup Gℝ := topologicalGroup_of_lieGroup I ∞
  have hsq : s ≠ 0 := by rcases hs with H | H <;> norm_num [H]
  obtain ⟨e⟩ := nonempty_spinCliffordClosure_realPointMulHomeomorph Q b
    (nondegenerate_definiteWeightedSumSquares s hsq)
  obtain ⟨C₀, _, hC₀, hz, hF⟩ := exists_definiteSpin_vectorCover I s hs hn e
  let C : AlgebraicDoubleCover SO (spinGroup Q) :=
    { proj := C₀.proj.comp e.symm.toMulEquiv.toMonoidHom
      z := e C₀.z
      z_ne_one := fun h ↦ C₀.z_ne_one (e.injective (h.trans (map_one e).symm))
      z_mul_z := by rw [← map_mul, C₀.z_mul_z, map_one]
      z_central x := by
        obtain ⟨g, rfl⟩ := e.surjective x
        simp only [← map_mul, C₀.z_central g]
      surjective := C₀.surjective.comp e.symm.surjective
      kernel_iff := fun g ↦ by
        obtain ⟨x, rfl⟩ := e.surjective g
        change C₀.proj (e.symm (e x)) = 1 ↔ e x = 1 ∨ e x = e C₀.z
        rw [e.symm_apply_apply, C₀.kernel_iff, ← map_one e, e.injective.eq_iff, e.injective.eq_iff] }
  have hC : IsCoveringMap (C.proj : spinGroup Q → SO) := hC₀.comp_homeomorph e.symm.toHomeomorph
  letI : Finite C.proj.ker := by
    refine Finite.of_injective (fun g : C.proj.ker ↦ (⟨g.val, (C.kernel_iff _).mp g.property⟩ :
      ({1,C.z} : Set (spinGroup Q)))) ?_
    intro x y h
    exact Subtype.ext (congrArg (fun g : ({1,C.z} : Set (spinGroup Q)) ↦ g.val) h)
  have hcompact : CompactSpace (spinGroup Q) := by
    apply isCompact_univ_iff.mp
    have h := (isProperMap_of_covering_finite_ker C.proj C.surjective hC).isCompact_preimage
      (isCompact_univ : IsCompact (Set.univ : Set SO))
    simpa using h
  letI : LocallyPathConnectedSpace Gℝ := ChartedSpace.locallyPathConnectedSpace V Gℝ
  refine ⟨C, hC, hz, fun g ↦ ?_, hcompact,
    e.toHomeomorph.t2Space, e.symm.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace⟩
  exact (hF (e.symm g)).trans (by rw [e.apply_symm_apply])

end Langlands.RealCoveringGroups
