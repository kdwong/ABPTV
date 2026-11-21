import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicRootIndexComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicCorootUniqueness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicRootPairingComparison

/-!
# The realized root datum and the original Lie roots

Home entry: `unitary_shimura.associated_root_datum_and_cartan_image`.
The root indices, coroots and integral pairings are identified from the
original adjoint-weight and tangent comparisons. No indexing equivalence,
coroot equality, or Cartan integer equality is assumed in the conclusion.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold
namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "Torus" T:arg => Subobject.underlying.obj T

local instance rootDatumComparisonOver (G : Grp (Over (Spec R))) : G.X.left.Over (Spec R) :=
  ⟨G.X.hom⟩
local instance rootDatumComparisonGrp (G : Grp (Over (Spec R))) : GrpObj (G.X.left.asOver (Spec R)) :=
  G.grp
local instance rootDatumComparisonSmooth (G : Grp (Over (Spec R))) [h : Smooth G.X.hom] :
    Smooth (G.X.left ↘ Spec R) := h
local instance rootDatumComparisonTopology (G : Grp (Over (Spec R))) : TopologicalSpace (S ⟶ G.X) :=
  realPointsTopology G.X.left
local instance rootDatumComparisonCharts (G : Grp (Over (Spec R))) [IsAffine G.X.left]
    [Smooth G.X.hom] : ChartedSpace (Fin (realPointsDimension G.X.left) → ℝ) (S ⟶ G.X) :=
  realPointsChartedSpace G.X.left
local notation "Chart" G:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (S ⟶ Grp.X G)
local instance rootDatumComparisonLie (G : Grp (Over (Spec R))) [IsAffine G.X.left]
    [Smooth G.X.hom] : LieGroup (Chart G) ∞ (S ⟶ G.X) := realPoints_lieGroup G.X.left
local instance rootDatumComparisonFinite (G : Grp (Over (Spec R))) [IsAffine G.X.left]
    [Smooth G.X.hom] : FiniteDimensional ℝ (Tangent G) := by
  change FiniteDimensional ℝ (Fin (realPointsDimension G.X.left) → ℝ)
  infer_instance

local instance rootDatumComparisonMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {D : RootDatum I X Y} {G : Grp (Over (Spec R))} {T : Subobject G}
  [IsAffine G.X.left] [Smooth G.X.hom]
  [IsAffine (Torus T).X.left] [Smooth (Torus T).X.hom]

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The root datum's algebraic characters and coroots match the original Lie
roots, and its integer pairings equal the actual Cartan integers. All three
comparisons are derived from the given original geometric and tangent data. -/
theorem SplitRealRootDatum.exists_original_root_comparison
    [GeometricallyConnected (G.X.left ↘ Spec R)]
    (d : SplitRealRootDatum D G T)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (S ⟶ G.X))
    (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom) (B : Subgroup (S ⟶ G.X))
    (hA : borelThetaIntersection θ B = subgroupSchemePoints G T S)
    (hcompact : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    [IsKilling ℝ (Tangent G)] [IsTriangularizable ℝ a (Tangent G)]
    (eA : Tangent (Torus T) ≃ₗ[ℝ] a)
    (χ : a.root → CharacterGroup R (Torus T))
    (c : a.root → CocharacterGroup R (Torus T))
    (hχ : letI : T.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w T.arrow.hom.hom⟩
      ∀ α, χ α ≠ (0 : Torus T ⟶ 𝔾ₘ R) ∧
        ∃ v : Tangent G, v ≠ 0 ∧
          IsAlgebraicAdjointWeight G.X.left (Torus T).X.left T.arrow.hom.hom.left (χ α) v)
    (hχall : letI : T.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w T.arrow.hom.hom⟩
      ∀ ξ : CharacterGroup R (Torus T), ξ ≠ (0 : Torus T ⟶ 𝔾ₘ R) →
        (∃ v : Tangent G, v ≠ 0 ∧
          IsAlgebraicAdjointWeight G.X.left (Torus T).X.left T.arrow.hom.hom.left ξ v) →
        ∃ α, χ α = ξ)
    (hc : ∀ α, IsAlgebraicCoroot T.arrow (χ α) (c α))
    (hχd : ∀ α v, characterTangentFunctional (Torus T) (χ α) v = α.1 (eA v))
    (hcd : ∀ α, eA (mfderiv 𝓘(ℝ, ℝ) (Chart (Torus T)) (cocharacterRealMap (c α))
      (1 : ℝˣ) (1 : ℝ)) = IsKilling.coroot α.1) :
    ∃ r : I ≃ a.root,
      (∀ i, χ (r i) = d.character (D.root i)) ∧
      (∀ i, d.cocharacter (D.coroot i) = c (r i)) ∧
      ∀ i j, D.toLinearMap (D.root i) (D.coroot j) =
        (IsKilling.rootSystem a).pairingIn ℤ (r i) (r j) := by
  classical
  obtain ⟨r, hr⟩ := d.exists_rootIndexEquiv a eA χ hχ hχall hχd
  have hcor (i : I) : d.cocharacter (D.coroot i) = c (r i) := by
    have hci : IsAlgebraicCoroot T.arrow (χ (r i)) (d.cocharacter (D.coroot i)) := by
      rw [hr]
      exact d.coroot i
    exact algebraicCoroot_eq_of_geometricMaximality G T d.maximal d.split
      ϑ hϑ θ hθ B hA hcompact (χ (r i)) (hχ (r i)) _ _ hci (hc (r i))
  refine ⟨r, hr, hcor, fun i j ↦ ?_⟩
  apply algebraic_pairing_eq_pairingIn_of_tangent_comparisons (Torus T)
    (IsKilling.rootSystem a) eA.toLinearMap (r i) (r j) (χ (r i)) (c (r j))
  · exact hχd (r i)
  · exact hcd (r j)
  · rw [hr, ← hcor]
    exact d.pairing (D.root i) (D.coroot j)

end Langlands.RealCoveringGroups

