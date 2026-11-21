import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCPrescribedRootRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCompactRootDeterminant

/-! Determinants of prescribed type C root rotations in diagonal coordinates. -/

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

local instance typeCDeterminantCoordinatesRegularity : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local notation "𝔤" => GroupLieAlgebra IG G

local instance typeCDeterminantCoordinatesFinite : FiniteDimensional ℝ 𝔤 := by
  change FiniteDimensional ℝ EG
  infer_instance

variable {n : ℕ}
local notation "J" => Fin (n + 1)
local notation "R" => Matrix (J ⊕ J) (J ⊕ J) ℝ
local notation "Sp" => (Matrix.symplecticGroup J ℝ : Type _)
local notation "𝔰𝔭" => LieAlgebra.Symplectic.sp J ℝ
local notation "KC" => symplecticOrthogonalSubgroup J
attribute [local instance] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- In the stated symplectic coordinates the compact determinant has
rotation exponent zero or one of the two signs. -/
theorem exists_typeC_rotation_determinantWeights_of_coordinates
    (b : K →* G) (d : 𝔤 ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsKilling ℝ 𝔤]
    [IsTriangularizable ℝ a 𝔤]
    (hdiag : ∀ X ∈ a, (d X : R).IsDiag)
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : 𝔤) = -(H : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : ∀ α, IsNormalizedRootHom (IG := IG) (IC := IK) a b θ hθ hθi α (φ α))
    (η : a.root → ℝ → KC) (hη : ∀ α t,
      (η α t).val.val = NormedSpace.exp (t • (d (normalizedRootGenerator (φ α)) : R))) :
    ∃ w : a.root → ℤ, (∀ α, w α = 0 ∨ w α = 1 ∨ w α = -1) ∧
      ∀ α t, (symplecticCompactDeterminant J (η α t) : ℂ) =
        Complex.exp (-(w α : ℂ) * Complex.I * (t : ℂ)) := by
  classical
  choose l r k hlr hk hJ using fun α ↦
    typeCNormalizedRootGenerator_eq_root_pair b d a hdiag θ hθ hθi hneg α (φ α) (hφ α)
  have hroot (α : a.root) (t : ℝ) : (η α t).val.val = NormedSpace.exp (t •
      (k α • symplecticMatrixRootVector (l α) (r α) -
        (k α)⁻¹ • symplecticMatrixRootVector (r α) (l α))) := by
    rw [hη, hJ]
  choose w hw hdet using fun α ↦ symplecticCompactDeterminant_of_normalizedRootRotation
    (l α) (r α) (hlr α) (η α) (k α) (hk α) (hroot α)
  refine ⟨w, ?_, hdet⟩
  intro α
  by_cases h : (l α).elim id id = (r α).elim id id
  · exact Or.inr (by simpa only [if_pos h] using hw α)
  · exact Or.inl (by simpa only [if_neg h] using hw α)

end Langlands.RealCoveringGroups
