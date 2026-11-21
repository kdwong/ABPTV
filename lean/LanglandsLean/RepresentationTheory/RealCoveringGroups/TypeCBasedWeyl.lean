import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCoordinateReflections
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCPrescribedWeylReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedMatrixQuarterReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCPrescribedRankTwo
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ClassicalSignedWeyl
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixRootSystem
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCWeylCoordinateClassification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TrivialSphericalPetiteType
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCPrescribedPhaseWeights

/-! # The Weyl classes of prescribed type C quarter rotations -/

noncomputable section

open Matrix LieAlgebra LieModule Module RootPairing
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff

namespace Langlands.RealCoveringGroups

variable {EG HG G EK HK K : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [CompleteSpace EG] [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK}
  [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K] [CompactSpace K]

private local instance : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local notation "𝔤" => GroupLieAlgebra IG G

private local instance : FiniteDimensional ℝ 𝔤 := by
  change FiniteDimensional ℝ EG
  infer_instance

variable {n : ℕ}
local notation "J" => Fin (n + 1)
local notation "R" => Matrix (J ⊕ J) (J ⊕ J) ℝ
local notation "Sp" => (Matrix.symplecticGroup J ℝ : Type _)
local notation "𝔰𝔭" => LieAlgebra.Symplectic.sp J ℝ
local notation "KC" => symplecticOrthogonalSubgroup J
local notation "A" => symplecticDiagonalMatrixSubgroup J
local notation "N" => (KC ⊓ Subgroup.normalizer (A : Set Sp) : Subgroup Sp)
local notation "W" => ↥N ⧸ Subgroup.subgroupOf A N
local notation "iN" => Subgroup.inclusion (inf_le_left : N ≤ KC)

attribute [local instance] LieRing.ofAssociativeRing

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The type C identification for the prescribed quarter turns also
identifies the simple reflections of the coordinate base. -/
theorem exists_typeC_based_weyl_of_prescribedQuarter
    (b : K →* G) (d : 𝔤 ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsKilling ℝ 𝔤]
    [IsTriangularizable ℝ a 𝔤]
    (hdiag : ∀ X : 𝔤, X ∈ a ↔ (d X : R).IsDiag)
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : 𝔤) = -(H : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : ∀ α, IsNormalizedRootHom (IG := IG) (IC := IK) a b θ hθ hθi α (φ α))
    (η : a.root → ℝ → KC) (hη : ∀ α t,
      (η α t).val.val = NormedSpace.exp (t • (d (normalizedRootGenerator (φ α)) : R))) :
    let Q := IsKilling.rootSystem a
    ∃ (Δ : Q.Base) (s : Δ.support ≃ J) (q : SignedPermutation J ≃* Q.weylGroup) (v : a.root → N),
      IsEmpty Q.EmbeddedG2 ∧
      (∀ i j, Δ.cartanMatrix i j = CartanMatrix.C (n + 1) (s i) (s j)) ∧
      (∀ i : Δ.support, q (typeBStandardSimpleReflection n (s i)) = weylGroup.ofIdx Q i) ∧
      (∀ α, iN (v α) = η α (Real.pi / 2)) ∧
      (∀ α, q (typeCCompactWeylEquiv (QuotientGroup.mk (v α))) = weylGroup.ofIdx Q α) := by
  let Q := IsKilling.rootSystem a
  obtain ⟨hG₂, Δ, s, hcart, hcoord⟩ := exists_based_typeC_coordinates_of_symplecticLieEquiv a d hdiag
  obtain ⟨u, hroots, v, hu, hv, hw⟩ :=
    exists_typeC_prescribedQuarter_weylEquiv_of_matrix_exponential b d a hdiag θ hθ hθi hneg φ hφ η hη
  let q := signedPermutationWeylEquiv_of_rootSetC Q u hroots
  have hroot (i : Δ.support) : Q.root i =
      if ((s i : J) : ℕ) + 1 < n + 1 then u (s i) - u (Order.succ (s i))
      else u (s i) + u (s i) := by
    apply LinearMap.ext
    intro X
    split_ifs with hi
    · simpa only [Q, if_pos hi, LinearMap.sub_apply, hu, IsKilling.rootSystem_root_apply,
        Weight.toLinear_apply] using hcoord i X
    · simpa only [Q, if_neg hi, LinearMap.add_apply, hu, IsKilling.rootSystem_root_apply,
        Weight.toLinear_apply] using hcoord i X
  exact ⟨Δ, s, q, v, hG₂, hcart,
    typeC_signedCoordinates_preserve_simple_reflections Q u hroots Δ s hroot, hv, hw⟩

end Langlands.RealCoveringGroups
