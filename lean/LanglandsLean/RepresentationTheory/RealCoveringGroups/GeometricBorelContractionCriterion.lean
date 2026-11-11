import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalMatrixContractionCriterion
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelFiltration

/-!
# The original geometric Borel filtration and its contraction criterion

The same original algebraic matrix immersion, original filtration
weights, original real exponential weights and original point-subgroup
identity supply every hypothesis of the original contraction theorem.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite TauCeti Topology
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator NNReal

namespace Langlands.RealCoveringGroups

attribute [local instance] kernelOver kernelGrpObj kernelTopology kernelSmooth kernelCharts
  kernelLieGroup kernelT2 kernelMinSmoothness kernelFiniteDimensional

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The retained original geometric filtration witnesses derive the
original Borel contraction criterion. Its original closed algebraic
matrix immersion supplies the required closed embedding on real points.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem geometricBorel_contraction_criterion_of_original_filtration
    {G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    (B : Subobject G) {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n)
    [IsClosedImmersion f.hom.hom.left]
    (m : Fin n → ℤ) (w : Fin n → ℝ) (H : Tangent G)
    (horder : ∀ i j, m i < m j ↔ w i < w j)
    (hexp : ∀ t : ℝ, (generalLinearRealPointHom G.X.left n f
      (show pt ⟶ G.X from lieGroupExp (I := Chart G) (t • H)) : Matrix (Fin n) (Fin n) ℝ) =
        Matrix.diagonal (fun i ↦ Real.exp (t * w i)))
    (hpoints : subgroupSchemePoints G B pt = cocharacterFiltrationAlgebraPoints f m ℝ) :
    ∀ g : pt ⟶ G.X, g ∈ subgroupSchemePoints G B pt ↔
      IsCompact (closure (Set.range (fun t : ℝ≥0 ↦
        lieGroupExp (I := Chart G) (-((t : ℝ) • H)) * g *
          lieGroupExp (I := Chart G) ((t : ℝ) • H)))) := by
  let : CompleteSpace (Model G) := FiniteDimensional.complete ℝ (Model G)
  let R : (pt ⟶ G.X) →* (Matrix (Fin n) (Fin n) ℝ)ˣ :=
    generalLinearRealPointHom G.X.left n f
  have hclosed : IsClosedEmbedding (R : (pt ⟶ G.X) →
      (Matrix (Fin n) (Fin n) ℝ)ˣ) :=
    isClosedEmbedding_generalLinearRealPointHom G.X.left n f
  have hB (g : pt ⟶ G.X) : g ∈ subgroupSchemePoints G B pt ↔
      ∀ i j, w i < w j → (R g : Matrix (Fin n) (Fin n) ℝ) i j = 0 := by
    rw [hpoints]
    change (R g : Matrix (Fin n) (Fin n) ℝ).BlockTriangular (fun i ↦ -m i) ↔ _
    constructor
    · intro h i j hij
      exact h (neg_lt_neg ((horder i j).mpr hij))
    · intro h i j hij
      exact h i j ((horder i j).mp (neg_lt_neg_iff.mp hij))
  exact subgroup_contraction_criterion_of_original_matrix_filtration
    (Chart G) R hclosed H w hexp (subgroupSchemePoints G B pt) hB

end Langlands.RealCoveringGroups
