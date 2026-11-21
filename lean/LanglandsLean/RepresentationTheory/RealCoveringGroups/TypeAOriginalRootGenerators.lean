import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootHomomorphisms
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SemisimpleRootNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeADiagonalRootCoordinates

/-! # The prescribed compact generators in type A coordinates -/

noncomputable section

open Matrix LieAlgebra LieModule
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {J : Type*} [Fintype J] [DecidableEq J]
  {E H G V B K : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace B] {Iₖ : ModelWithCorners ℝ V B}
  [Group K] [TopologicalSpace K] [ChartedSpace B K] [LieGroup Iₖ ∞ K] [CompactSpace K]

local notation "𝔤" => GroupLieAlgebra I G
local notation "Mat" => Matrix J J ℝ
local notation "𝔰𝔩" => SpecialLinear.sl J ℝ

local instance typeAOriginalRootGeneratorRegularity : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance typeAOriginalRootGeneratorFiniteDimensional : FiniteDimensional ℝ 𝔤 := by
  change FiniteDimensional ℝ E
  infer_instance

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- For a prescribed type A root with the specified ordered coordinates,
its compact generator is the coordinate generator up to sign.

Blueprint: unitary_shimura.type_a_original_cartan
-/
theorem typeANormalizedRootGenerator_eq_signed_pair
    (b : K →* G) (d : 𝔤 ≃ₗ⁅ℝ⁆ 𝔰𝔩)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra]
    (hdiag : ∀ X : 𝔤, X ∈ a ↔ (d X : Mat).IsDiag)
    (θ : MulAut G) (hs : ContMDiff I I ∞ θ) (hi : ContMDiff I I ∞ θ.symm)
    (hθd : ∀ X, (d (mulAutDifferential θ hs hi X) : Mat) = -(d X : Mat)ᵀ)
    (α : a.root) (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : IsNormalizedRootHom (IG := I) (IC := Iₖ) a b θ hs hi α φ)
    (p q : J) (hpq : p ≠ q)
    (hcoords : ∀ X : a, α.1 X = (d X.val : Mat) p p - (d X.val : Mat) q q) :
    ∃ c : ℝ, (c = 1 ∨ c = -1) ∧
      (d (normalizedRootGenerator φ) : Mat) =
        c • (Matrix.single p q 1 - Matrix.single q p 1) := by
  have ha : a = typeADiagonalCartanIn d := by
    ext X
    exact hdiag X
  subst a
  let A := (d (φ sl2E) : Mat)
  let B := (d (φ sl2F) : Mat)
  let C := (d (φ sl2H) : Mat)
  have htriple := sl2Hom_imageTriple φ hφ.2.1
  have hne : A ≠ 0 := by
    intro hz
    apply htriple.e_ne_zero
    apply d.injective
    rw [map_zero]
    apply Subtype.ext
    change A = 0
    exact hz
  have hB : B = Aᵀ := by
    have h := congrArg (fun X : 𝔤 ↦ (d X : Mat)) (hφ.2.2.2.2.2 sl2E)
    rw [sl2NegativeTranspose_E, map_neg, map_neg, hθd] at h
    exact neg_injective h
  have hroot : let v : J → ℝ := Pi.single p 1 - Pi.single q 1
      diagonal v * A - A * diagonal v = (2 : ℝ) • A := by
    let H₀ := typeADiagonalRootDirection d p q
    have hX : φ sl2E ∈ weightSpace 𝔤 (α.1 : (typeADiagonalCartanIn d) → ℝ) := hφ.2.2.2.1
    have h := (mem_weightSpace _ _).mp hX H₀
    change ⁅H₀.val, φ sl2E⁆ = α.1 H₀ • φ sl2E at h
    have hm := congrArg (fun X : 𝔤 ↦ (d X : Mat)) h
    rw [d.map_lie, map_smul, hcoords H₀, typeADiagonalRootDirection_difference d p q hpq] at hm
    change (d H₀.val : Mat) * A - A * (d H₀.val : Mat) = (2 : ℝ) • A at hm
    rw [typeADiagonalRootDirection_matrix] at hm
    exact hm
  have hAB : C = A * B - B * A := by
    have h := congrArg (fun X : 𝔤 ↦ (d X : Mat)) htriple.lie_e_f
    rw [d.map_lie] at h
    exact h.symm
  have hCA : C * A - A * C = (2 : ℝ) • A := by
    have h := congrArg (fun X : 𝔤 ↦ (d X : Mat)) (htriple.lie_h_e_smul ℝ)
    rw [d.map_lie, map_smul] at h
    exact h
  obtain ⟨c, hc, hgen⟩ := typeA_normalizedMatrixTriple_compactGenerator_sign p q hpq A B C
    hne hB hroot hAB hCA
  exact ⟨c, hc, by rw [normalizedRootGenerator_eq, map_sub]; exact hgen⟩

set_option backward.isDefEq.respectTransparency false in
/-- In diagonal coordinates every prescribed type A root has an ordered
coordinate pair and its compact generator has one of the two orientations.

Blueprint: unitary_shimura.type_a_original_cartan
-/
theorem exists_typeANormalizedRootGenerator_eq_signed_pair
    (b : K →* G) (d : 𝔤 ≃ₗ⁅ℝ⁆ 𝔰𝔩)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra]
    (hdiag : ∀ X : 𝔤, X ∈ a ↔ (d X : Mat).IsDiag)
    (θ : MulAut G) (hs : ContMDiff I I ∞ θ) (hi : ContMDiff I I ∞ θ.symm)
    (hθd : ∀ X, (d (mulAutDifferential θ hs hi X) : Mat) = -(d X : Mat)ᵀ)
    (α : a.root) (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : IsNormalizedRootHom (IG := I) (IC := Iₖ) a b θ hs hi α φ) :
    ∃ (p q : J) (c : ℝ), p ≠ q ∧
      (∀ X : a, α.1 X = (d X.val : Mat) p p - (d X.val : Mat) q q) ∧
      (c = 1 ∨ c = -1) ∧
      (d (normalizedRootGenerator φ) : Mat) =
        c • (Matrix.single p q 1 - Matrix.single q p 1) := by
  have ha : a = typeADiagonalCartanIn d := by
    ext X
    exact hdiag X
  subst a
  obtain ⟨p, q, hpq, hcoords⟩ := typeADiagonalCartanIn_root_coordinates d α
  obtain ⟨c, hc, hgen⟩ := typeANormalizedRootGenerator_eq_signed_pair b d _ hdiag θ hs hi hθd
    α φ hφ p q hpq hcoords
  exact ⟨p, q, c, hpq, hcoords, hc, hgen⟩

end Langlands.RealCoveringGroups
