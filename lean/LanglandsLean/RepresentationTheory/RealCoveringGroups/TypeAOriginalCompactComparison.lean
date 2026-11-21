import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactComparisonCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRealLieSimplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecialLinearCofactorChart
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactCayleyAtlas

/-! # Compact local diffeomorphisms for the original type A comparison -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Topology Matrix
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley SpecialLinearCofactor
attribute [local instance] LieRing.ofAssociativeRing

set_option quotPrecheck false in
local notation "Vₘ" J => ↥(LieAlgebra.Orthogonal.so J ℝ).toSubmodule
local notation "Iₘ" J => 𝓘(ℝ, Vₘ J)

section MatrixSubgroup

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The defining matrix entries are smooth in the compact Cayley atlas.

Blueprint: unitary_shimura.type_a_original_cartan
-/
theorem contMDiff_typeACompactCayley_entry (i j : J) :
    let := typeACompactCayleyChartedSpace (J := J)
    ContMDiff (Iₘ J) 𝓘(ℝ, ℝ) ∞
      (fun g : specialLinearOrthogonalSubgroup J ↦ g.val.val i j) := by
  let := typeACompactCayleyChartedSpace (J := J)
  let e : (Matrix.specialOrthogonalGroup J ℝ : Type _) ≃* specialLinearOrthogonalSubgroup J :=
    specialOrthogonalEquivSpecialLinearOrthogonalSubgroup
  refine ((contMDiff_specialOrthogonalCayley_entry i j).comp
    (contMDiff_typeACompactCayley_to_specialOrthogonal (J := J))).congr ?_
  intro g
  exact congrArg (fun h : specialLinearOrthogonalSubgroup J ↦ h.val.val i j)
    (e.apply_symm_apply g).symm

/-- The compact subgroup inclusion from the Cayley atlas to the
special linear cofactor atlas is smooth.

Blueprint: unitary_shimura.type_a_original_cartan
-/
theorem contMDiff_typeACompactCayley_subtype (j : J) :
    let := typeACompactCayleyChartedSpace (J := J)
    ContMDiff (Iₘ J) 𝓘(ℝ, ↥(specialLinearCofactorSpace j)) ∞
      (specialLinearOrthogonalSubgroup J).subtype := by
  let := typeACompactCayleyChartedSpace (J := J)
  apply contMDiff_into_specialLinearCofactor_of_entries j
  intro i k
  exact contMDiff_typeACompactCayley_entry i k

end MatrixSubgroup

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup originalRealLieSimplicityT2

local notation "R" => CommRingCat.of ℝ
local notation "Sℝ" => specOver ℝ ℝ
local notation "E" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Iₐ" G:arg => 𝓘(ℝ, E G)

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]

local instance typeACompactComparisonTopologicalGroup : IsTopologicalGroup (Sℝ ⟶ G.X) :=
  topologicalGroup_of_lieGroup (Iₐ G) ∞

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- The two projections of the common compact cover are local
diffeomorphisms in the restricted original atlas and the matrix Cayley atlas.

Blueprint: unitary_shimura.type_a_original_cartan
-/
theorem exists_typeAOriginalCompactComparison_lieStructure
    (θ : MulAut (Sℝ ⟶ G.X)) (A : Subgroup (Sℝ ⟶ G.X)) (r : ℕ)
    [Finite ↥(A ⊓ cartanFixedSubgroup θ)] [CompactSpace (cartanFixedSubgroup θ)]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (cartanFixedSubgroup θ)] [LieGroup 𝓘(ℝ, V) ∞ (cartanFixedSubgroup θ)]
    {D : Type*} [Group D] [TopologicalSpace D] [T2Space D] [IsTopologicalGroup D] :
    let C := Subgroup.connectedComponentOfOne (Sℝ ⟶ G.X)
    ∀ (p : D →* C), IsCoveringMap p → Function.Surjective p → ∀ [Finite p.ker],
    ∀ (F : D →* Matrix.SpecialLinearGroup (Fin r) ℝ), Continuous F →
      (specialLinearDiagonalCartan (Fin r)).comap F = A.comap (C.subtype.comp p) →
      F '' {x | θ (p x).val = (p x).val} = (specialLinearOrthogonalSubgroup (Fin r) : Set _) →
      let K₀ := (cartanFixedSubgroup θ).comap C.subtype
      let L := K₀.comap p
      let Kₘ := specialLinearOrthogonalSubgroup (Fin r)
      let := typeACompactCayleyChartedSpace (J := Fin r)
      CompactSpace K₀ ∧ CompactSpace L ∧
        ∃ (c₀ : ChartedSpace V K₀) (c : ChartedSpace V L) (q : L →* Kₘ),
          let := c₀
          let := c
          LieGroup 𝓘(ℝ, V) ∞ K₀ ∧ LieGroup 𝓘(ℝ, V) ∞ L ∧
            (∀ x : L, (q x).val = F x.val) ∧
            IsLocalDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (p.subgroupComap K₀) ∧
            IsLocalDiffeomorph 𝓘(ℝ, V) (Iₘ (Fin r)) ∞ q := by
  intro C p hp hps _ F hF hA hK K₀ L Kₘ _
  let K := cartanFixedSubgroup θ
  let : LocallyConnectedSpace (Sℝ ⟶ G.X) := ChartedSpace.locallyConnectedSpace (E G) _
  have hC : IsClopen (C : Set (Sℝ ⟶ G.X)) := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  obtain ⟨hComp₀, c₀, hLie₀⟩ := exists_compactLieStructure_comap_subtype_of_clopen
    (V := V) K C hC
  let := hComp₀
  let := c₀
  let := hLie₀
  let := typeACompactCayleyLieGroup (J := Fin r)
  let A₀ := A.comap C.subtype
  let i (x : ↥(A₀ ⊓ K₀)) : ↥(A ⊓ K) := ⟨x.val.val, x.property⟩
  let : Finite ↥(A₀ ⊓ K₀) := Finite.of_injective i fun x y h ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : ↥(A ⊓ K) ↦ z.val) h))
  have hImage : L.map F = Kₘ := SetLike.coe_injective hK
  let q : L →* Kₘ := (F.comp L.subtype).codRestrict Kₘ
    (fun x ↦ hImage ▸ (show F x.val ∈ L.map F from ⟨x.val, x.property, rfl⟩))
  obtain ⟨hCompL, c, hLie, hloc₀, hloc⟩ := exists_compactComparison_lieStructure_of_image_eq
    (V := V) (W := Vₘ (Fin r)) p hp hps F hF A₀ K₀ (specialLinearDiagonalCartan (Fin r))
    Kₘ hA.symm hImage q (fun _ ↦ rfl)
  exact ⟨hComp₀, hCompL, c₀, c, q, hLie₀, hLie, fun _ ↦ rfl, hloc₀, hloc⟩

end Langlands.RealCoveringGroups
