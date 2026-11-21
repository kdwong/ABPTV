import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralDoubleCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedPrincipalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRealLieSimplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelClosedness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCoverConnectedness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraCenter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraNoetherian
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitRealGroup
import Mathlib.RingTheory.FiniteLength

/-!
# Finiteness for the actual original principal series

Finite generation of the actual differentiated induced module and finite
length of an actual original Harish-Chandra module are separate theorem
obligations. Neither is a hypothesis of the principal Definition 5.5 draft.
No infinitesimal-character classification or Langlands quotient is used to
replace these assertions. All group, compact and inducing subgroups are
original inverse images under the same original smooth double cover.

`ℂ ⊗[ℝ] GroupLieAlgebra` is the ordinary complexification of the actual
real tangent Lie algebra. The existing universal-enveloping lift in
`IsFinitelyGeneratedLieAction` gives the module action for finite generation.
The existing joint-action algebra gives precisely the simultaneous compact
and Lie invariant subspaces for the finite-length statement.
`Multiplicative A` writes the additive original split logarithm as a group
homomorphism; its additive value enters the normalized exponential.

Home node: `unitary_shimura.distinguished_factor`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite Topology
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

universe u

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup
  originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityAlgClosure
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)

variable (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected G.X.hom]

local instance originalFinitenessConnected : GeometricallyConnected (G.X.left ↘ S) :=
  ‹GeometricallyConnected G.X.hom›

local instance originalFinitenessAlgebraicGroup : IsAlgebraicGroup G.X.left S where
  toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
  toLocallyOfFiniteType := inferInstance

variable (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
  (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
  (θ : MulAut (pt ⟶ G.X)) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
  (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
    {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
  {Ehat Ghat : Type*} [NormedAddCommGroup Ehat] [NormedSpace ℝ Ehat]
  [CompleteSpace Ehat] [FiniteDimensional ℝ Ehat]
  [Group Ghat] [TopologicalSpace Ghat] [T2Space Ghat] [ConnectedSpace Ghat]
  [ChartedSpace Ehat Ghat] [LieGroup 𝓘(ℝ, Ehat) ∞ Ghat]
  (C : RealCoveringGroup.AlgebraicDoubleCover (pt ⟶ G.X) Ghat)
  (hC : IsLieGroupDoubleCover (IE := 𝓘(ℝ, Ehat)) (IG := Chart G) C)

local notation "Khat" => C.preimage (cartanFixedSubgroup θ)

section Induction

variable (B : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B)

local notation "Qhat" => C.preimage (subgroupSchemePoints G B pt)
local notation "Mhat" => C.preimage (compactCartanIntersection θ (subgroupSchemePoints G B pt))

include hG ϑ hϑ hreal hc hC hB in
/-- The actual normalized principal series for the original covering Borel
has finitely generated differentiated Lie action at every complex parameter.
Its inducing action is the existing finite-Cartan action multiplied by the
exponential of the actual split logarithm and original half-sum.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem isFinitelyGeneratedLieAction_original_normalizedPrincipalSeries
    {nB nK : ℕ} [ChartedSpace (Fin nB → ℝ) Qhat]
    [LieGroup 𝓘(ℝ, Fin nB → ℝ) ∞ Qhat]
    [ChartedSpace (Fin nK → ℝ) Khat] [LieGroup 𝓘(ℝ, Fin nK → ℝ) ∞ Khat]
    [Finite Mhat] {A W : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
    (m : Qhat →* Mhat) (logA : Qhat →* Multiplicative A)
    (δ : Representation ℂ Mhat W) (positiveRoots : Finset (A →ₗ[ℝ] ℝ))
    (ν : A →ₗ[ℝ] ℂ) (hm : Continuous m)
    (hlog : ContMDiff 𝓘(ℝ, Fin nB → ℝ) 𝓘(ℝ, A) ∞
      (fun b : Qhat ↦ (logA b).toAdd)) :
    let P := normalizedPrincipalSeries 𝓘(ℝ, Ehat) Qhat Khat m logA δ positiveRoots ν
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    IsFinitelyGeneratedLieAction
      (normalizedPrincipalSeriesLieAction 𝓘(ℝ, Ehat) Qhat Khat m logA δ positiveRoots ν) := by
  let : DiscreteTopology Mhat := Finite.instDiscreteTopology
  have hσ (v : W) : ContMDiff 𝓘(ℝ, Fin nB → ℝ) 𝓘(ℝ, W) ∞
      (fun b : Qhat ↦ normalizedInducingRepresentation m logA δ positiveRoots ν b v) :=
    contMDiff_normalizedInducingRepresentation 𝓘(ℝ, Fin nB → ℝ)
      m logA δ positiveRoots ν hm hlog v
  -- STATEMENT-FIRST MILESTONE DC-FG: prove Harish-Chandra finite generation
  -- for this actual normalized original Borel induction. Finite-dimensionality
  -- of each compact multiplicity alone does not prove this conclusion.
  -- The principal caller constructs m, logA and the original positive roots;
  -- no finite-generation hypothesis is added to that original declaration.
  sorry

end Induction

include hG ϑ hϑ hreal hc hC in
/-- For a Harish-Chandra module for the original covered group, the
infinitesimal characters of all simple subquotients belong to one finite
set, relative to the original complexified Lie algebra.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_finset_infinitesimalCharacters_original_harishChandraModule
    {nK : ℕ} [ChartedSpace (Fin nK → ℝ) Khat]
    [LieGroup 𝓘(ℝ, Fin nK → ℝ) ∞ Khat] (hcompact : CompactSpace Khat) :
    let := hcompact
    let g := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat
    ∀ (V : Type*) [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
      (ρ : Representation ℂ Khat V) (d : g →ₗ⁅ℂ⁆ Module.End ℂ V),
      IsHarishChandraModule (IG := 𝓘(ℝ, Ehat)) (IK := 𝓘(ℝ, Fin nK → ℝ))
        (Khat).subtype ρ d →
      ∃ s : Finset (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g) →ₐ[ℂ] ℂ),
        ∀ (W : Type u) [AddCommGroup W] [Module ℂ W] [Module (jointActionAlgebra ρ d) W]
          [IsScalarTower ℂ (jointActionAlgebra ρ d) W] [IsSimpleModule (jointActionAlgebra ρ d) W],
          ∃ χ ∈ s, HasInfinitesimalCharacter (jointActionModuleLieHom ρ d W) χ := by
  intro _ g V _ _ _ _ ρ d hV
  let : Smooth (G.X.left ↘ S) := inferInstanceAs (Smooth G.X.hom)
  let : GeometricallyConnected (G.X.left ↘ S) :=
    inferInstanceAs (GeometricallyConnected G.X.hom)
  let : IsTopologicalGroup Ghat := topologicalGroup_of_lieGroup 𝓘(ℝ, Ehat) ∞
  let : ConnectedSpace Khat :=
    connectedSpace_preimage_cartanFixedSubgroup_of_compact_realForm G ϑ hϑ θ hreal hc C hC.1
  exact exists_finset_infinitesimalCharacters_of_isAdmissible ρ hV.isSmoothLocallyFinite
    hV.isAdmissible d hV.2.2.2.2.2.2
    (fun X ↦ 1 ⊗ₜ[ℝ] (mfderiv 𝓘(ℝ, Fin nK → ℝ) 𝓘(ℝ, Ehat) (Khat).subtype 1 X))
    hV.2.2.2.2.2.1

include hG ϑ hϑ hreal hc hC in
/-- A Harish-Chandra module for the actual original covered group and
compact subgroup has finite length for their simultaneous compact and
Lie action. The hypotheses are the full existing Harish-Chandra-module
conditions; finite generation is not replaced by admissibility alone.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem isFiniteLength_original_harishChandraModule
    {nK : ℕ} [ChartedSpace (Fin nK → ℝ) Khat]
    [LieGroup 𝓘(ℝ, Fin nK → ℝ) ∞ Khat] (hcompact : CompactSpace Khat) :
    let := hcompact
    ∀ (V : Type*) [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
      (ρ : Representation ℂ Khat V)
      (d : (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat) →ₗ⁅ℂ⁆ Module.End ℂ V),
      IsHarishChandraModule (IG := 𝓘(ℝ, Ehat)) (IK := 𝓘(ℝ, Fin nK → ℝ))
        (Khat).subtype ρ d → IsFiniteLength (jointActionAlgebra ρ d) V := by
  intro instCompact V instAdd instComplex instReal instTower ρ d hV
  let : FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat) :=
    inferInstanceAs (FiniteDimensional ℝ Ehat)
  have hNoetherian : _root_.IsNoetherian (jointActionAlgebra ρ d) V :=
    isNoetherian_jointActionAlgebra_of_isFinitelyGeneratedLieAction ρ d hV.2.2.2.2.2.2
  refine isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨hNoetherian, ?_⟩
  -- The remaining assertion is the descending chain condition for the
  -- simultaneous compact and Lie invariant subspaces.
  sorry

end Langlands.RealCoveringGroups
