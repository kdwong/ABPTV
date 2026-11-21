import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactComparisonCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticCompactLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCompactNormalizer

/-! # Compact local diffeomorphisms for the original symplectic comparison

Home node: unitary_shimura.spherical_central_quotient.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Topology
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup originalRealLieSimplicityT2

local notation "RR" => CommRingCat.of ℝ
local notation "Sℝ" => specOver ℝ ℝ
local notation "E" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Iₐ" G:arg => 𝓘(ℝ, E G)

variable (G : Grp (Over (Spec RR))) [IsAffine G.X.left] [Smooth G.X.hom]

local instance typeCCompactComparisonTopologicalGroup : IsTopologicalGroup (Sℝ ⟶ G.X) :=
  topologicalGroup_of_lieGroup (Iₐ G) ∞

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- For the original type C comparison, the given finite projection and
the given symplectic projection restrict to compact local diffeomorphisms
in the original fixed-group charts and the standard matrix subgroup charts.

Blueprint: unitary_shimura.spherical_central_quotient
-/
theorem exists_typeCOriginalCompactComparison_lieStructure
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (Sℝ ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    [CompactSpace (cartanFixedSubgroup θ)] (A : Subgroup (Sℝ ⟶ G.X))
    [Finite ↥(A ⊓ cartanFixedSubgroup θ)] (r : ℕ)
    {D : Type*} [Group D] [TopologicalSpace D] [T2Space D] [IsTopologicalGroup D] :
    let C := Subgroup.connectedComponentOfOne (Sℝ ⟶ G.X)
    ∀ (p : D →* C), IsCoveringMap p → Function.Surjective p → ∀ [Finite p.ker],
    ∀ (F : D →* Matrix.symplecticGroup (Fin r) ℝ), Continuous F →
      (symplecticDiagonalMatrixSubgroup (Fin r)).comap F = A.comap (C.subtype.comp p) →
      F '' {x | θ (p x).val = (p x).val} = (symplecticOrthogonalSubgroup (Fin r) : Set _) →
      let K₀ := (cartanFixedSubgroup θ).comap C.subtype
      let L := K₀.comap p
      let K' := L.map F
      CompactSpace K₀ ∧ CompactSpace L ∧ CompactSpace K' ∧
        ∃ (n m : ℕ) (c₀ : ChartedSpace (Fin n → ℝ) K₀) (c : ChartedSpace (Fin n → ℝ) L)
          (c' : ChartedSpace (Fin m → ℝ) K'),
          let := c₀
          let := c
          let := c'
          let I := 𝓘(ℝ, Fin n → ℝ)
          let J := 𝓘(ℝ, Fin m → ℝ)
          LieGroup I ∞ K₀ ∧ LieGroup I ∞ L ∧ LieGroup J ∞ K' ∧
            IsLocalDiffeomorph I I ∞ (p.subgroupComap K₀) ∧
            IsLocalDiffeomorph I J ∞ (F.subgroupMap L) := by
  intro C p hp hps _ F hF hA hK K₀ L K'
  let K := cartanFixedSubgroup θ
  let : LocallyConnectedSpace (Sℝ ⟶ G.X) := ChartedSpace.locallyConnectedSpace (E G) _
  have hC : IsClopen (C : Set (Sℝ ⟶ G.X)) := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  obtain ⟨n, cK, hLieK, _, _⟩ := exists_lieGroup_cartanFixedSubgroup G ϑ hϑ θ hθ
  let := cK
  let := hLieK
  obtain ⟨hCompK₀, c₀, hLie₀⟩ := exists_compactLieStructure_comap_subtype_of_clopen
    (V := Fin n → ℝ) K C hC
  let := hCompK₀
  let := c₀
  let := hLie₀
  let A₀ := A.comap C.subtype
  let i (x : ↥(A₀ ⊓ K₀)) : ↥(A ⊓ K) := ⟨x.val.val, x.property⟩
  let : Finite ↥(A₀ ⊓ K₀) := Finite.of_injective i fun x y h ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : ↥(A ⊓ K) ↦ z.val) h))
  have hEqK : K' = symplecticOrthogonalSubgroup (Fin r) := SetLike.coe_injective hK
  have hCharts : ∃ (m : ℕ) (c' : ChartedSpace (Fin m → ℝ) K'),
        let := c'
        LieGroup 𝓘(ℝ, Fin m → ℝ) ∞ K' := by
    rw [hEqK]
    exact exists_symplecticOrthogonalSubgroup_lieStructure r
  obtain ⟨m, c', hLie'⟩ := hCharts
  let := c'
  let := hLie'
  have hAB : A₀.comap p = (symplecticDiagonalMatrixSubgroup (Fin r)).comap F := hA.symm
  obtain ⟨hCompL, c, hLie, hloc₀, hloc⟩ := exists_compactComparison_lieStructure
    (V := Fin n → ℝ) (W := Fin m → ℝ) p hp hps F hF A₀ K₀
    (symplecticDiagonalMatrixSubgroup (Fin r)) hAB
  have hComp' : CompactSpace K' := by
    apply isCompact_iff_compactSpace.mp
    exact (isCompact_iff_compactSpace.mpr hCompL).image hF
  exact ⟨hCompK₀, hCompL, hComp', n, m, c₀, c, c', hLie₀, hLie, hLie', hloc₀, hloc⟩

end Langlands.RealCoveringGroups
