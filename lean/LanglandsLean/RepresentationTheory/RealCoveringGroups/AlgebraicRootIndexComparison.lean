import LanglandsLean.RepresentationTheory.RealCoveringGroups.AssociatedSplitLinearGroup
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexNormalizerRootLinearAction

/-!
# Algebraic and Lie root indices

Home entry: `unitary_shimura.associated_root_datum_and_cartan_image`.
The index comparison is derived from equality of the actual algebraic
adjoint-character sets. Injectivity of the original Lie-root characters
follows from their differential comparison, not from an assumed root-system
isomorphism. Coroot and pairing comparisons are separate assertions.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold
namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "Torus" T:arg => Subobject.underlying.obj T

local instance indexComparisonOver (G : Grp (Over (Spec R))) : G.X.left.Over (Spec R) :=
  ⟨G.X.hom⟩
local instance indexComparisonGrp (G : Grp (Over (Spec R))) : GrpObj (G.X.left.asOver (Spec R)) :=
  G.grp
local instance indexComparisonSmooth (G : Grp (Over (Spec R))) [h : Smooth G.X.hom] :
    Smooth (G.X.left ↘ Spec R) := h
local instance indexComparisonTopology (G : Grp (Over (Spec R))) : TopologicalSpace (S ⟶ G.X) :=
  realPointsTopology G.X.left
local instance indexComparisonCharts (G : Grp (Over (Spec R))) [IsAffine G.X.left]
    [Smooth G.X.hom] : ChartedSpace (Fin (realPointsDimension G.X.left) → ℝ) (S ⟶ G.X) :=
  realPointsChartedSpace G.X.left
local notation "Chart" G:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (S ⟶ Grp.X G)
local instance indexComparisonLie (G : Grp (Over (Spec R))) [IsAffine G.X.left]
    [Smooth G.X.hom] : LieGroup (Chart G) ∞ (S ⟶ G.X) := realPoints_lieGroup G.X.left
local instance indexComparisonFinite (G : Grp (Over (Spec R))) [IsAffine G.X.left]
    [Smooth G.X.hom] : FiniteDimensional ℝ (Tangent G) := by
  change FiniteDimensional ℝ (Fin (realPointsDimension G.X.left) → ℝ)
  infer_instance

local instance indexComparisonMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {D : RootDatum I X Y} {G : Grp (Over (Spec R))} {T : Subobject G}
  [IsAffine G.X.left] [Smooth G.X.hom]
  [IsAffine (Torus T).X.left] [Smooth (Torus T).X.hom]

/-- Distinct Lie roots have distinct original algebraic characters, since
their differentials agree with the corresponding root functionals. -/
theorem injective_algebraicRootCharacters_of_differential
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    (eA : Tangent (Torus T) ≃ₗ[ℝ] a)
    (χ : a.root → CharacterGroup R (Torus T))
    (hχd : ∀ α v, characterTangentFunctional (Torus T) (χ α) v = α.1 (eA v)) :
    Function.Injective χ := by
  intro α β h
  apply Subtype.ext
  apply Weight.ext
  intro v
  obtain ⟨w, rfl⟩ := eA.surjective v
  rw [← hχd α, ← hχd β, h]

set_option backward.isDefEq.respectTransparency false in
/-- The root indices of the realized root datum match the original Lie-root
indices by their actual algebraic characters. The match is constructed from
the two exhaustive adjoint-weight descriptions and differential injectivity. -/
theorem SplitRealRootDatum.exists_rootIndexEquiv
    (d : SplitRealRootDatum D G T)
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    (eA : Tangent (Torus T) ≃ₗ[ℝ] a)
    (χ : a.root → CharacterGroup R (Torus T))
    (hχ : letI : T.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w T.arrow.hom.hom⟩
      ∀ α, χ α ≠ (0 : Torus T ⟶ 𝔾ₘ R) ∧
        ∃ v : Tangent G, v ≠ 0 ∧
          IsAlgebraicAdjointWeight G.X.left (Torus T).X.left T.arrow.hom.hom.left (χ α) v)
    (hχall : letI : T.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w T.arrow.hom.hom⟩
      ∀ ξ : CharacterGroup R (Torus T), ξ ≠ (0 : Torus T ⟶ 𝔾ₘ R) →
        (∃ v : Tangent G, v ≠ 0 ∧
          IsAlgebraicAdjointWeight G.X.left (Torus T).X.left T.arrow.hom.hom.left ξ v) →
        ∃ α, χ α = ξ)
    (hχd : ∀ α v, characterTangentFunctional (Torus T) (χ α) v = α.1 (eA v)) :
    ∃ r : I ≃ a.root, ∀ i, χ (r i) = d.character (D.root i) := by
  classical
  let : T.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w T.arrow.hom.hom⟩
  have hr := d.roots
  have hi := injective_algebraicRootCharacters_of_differential a eA χ hχd
  have hex (i : I) : ∃ α, χ α = d.character (D.root i) := by
    have hmem : d.character (D.root i) ∈ Set.range (d.character ∘ D.root) := ⟨i, rfl⟩
    rw [hr] at hmem
    exact hχall _ hmem.1 hmem.2
  choose f hf using hex
  have hfi : Function.Injective f := by
    intro i j hij
    apply D.root.injective
    apply d.character.injective
    rw [← hf i, ← hf j, hij]
  have hfs : Function.Surjective f := by
    intro α
    have hmem : χ α ∈ Set.range (d.character ∘ D.root) := by
      rw [hr]
      exact hχ α
    obtain ⟨i, hi'⟩ := hmem
    refine ⟨i, hi ?_⟩
    exact (hf i).trans hi'
  exact ⟨Equiv.ofBijective f ⟨hfi, hfs⟩, hf⟩

/-- Under the constructed character match, the original differential
comparison identifies the rationally indexed character with the actual
Lie-root functional, on the same torus tangent coordinates. -/
theorem SplitRealRootDatum.root_character_differential_of_index_match
    (d : SplitRealRootDatum D G T)
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    (eA : Tangent (Torus T) ≃ₗ[ℝ] a)
    (χ : a.root → CharacterGroup R (Torus T))
    (hχd : ∀ α v, characterTangentFunctional (Torus T) (χ α) v = α.1 (eA v))
    (r : I → a.root) (hr : ∀ i, χ (r i) = d.character (D.root i)) (i : I)
    (v : Tangent (Torus T)) :
    characterTangentFunctional (Torus T) (d.character (D.root i)) v = (r i).1 (eA v) := by
  rw [← hr i, hχd]

end Langlands.RealCoveringGroups



