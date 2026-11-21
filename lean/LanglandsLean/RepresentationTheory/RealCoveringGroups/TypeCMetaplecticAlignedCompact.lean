import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCOriginalCompactImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticFamilyDifferential

/-!
Home node: unitary_shimura.metaplectic_determinant_twists.

# The compact subgroup under an aligned symplectic isomorphism
-/

noncomputable section

open Matrix
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

variable {J V H G : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G]

local notation "M" => Matrix (J ⊕ J) (J ⊕ J) ℝ
local notation "𝔤" => GroupLieAlgebra I G
local notation "𝔰𝔭" => LieAlgebra.Symplectic.sp J ℝ

local instance metaplecticAlignedCompactRegularity : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1900000 in
/-- A symplectic group isomorphism whose Lie differential intertwines
the prescribed Cartan involution and negative transpose takes the
prescribed fixed group onto the compact orthogonal symplectic group. -/
theorem symplectic_equiv_image_cartanFixed
    (e : G ≃ₜ* Matrix.symplecticGroup J ℝ) (d : 𝔤 ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (hExp : ∀ (X : 𝔤) (t : ℝ), (e (lieGroupExp (I := I) (t • X)) : M) =
      NormedSpace.exp (t • (d X : M)))
    (θ : MulAut G) (hs : ContMDiff I I ∞ θ) (hi : ContMDiff I I ∞ θ.symm)
    (hθ : ∀ X, (d (mulAutDifferential θ hs hi X) : M) = -(d X : M)ᵀ) :
    (cartanFixedSubgroup θ).map e.toMonoidHom = symplecticOrthogonalSubgroup J := by
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  let q : G →* M := (Matrix.symplecticGroup J ℝ).subtype.comp e.toMonoidHom
  let ρ : G →* Mˣ := q.toHomUnits
  have hq : Continuous q := continuous_subtype_val.comp e.continuous
  have hρc : Continuous ρ :=
    Units.continuous_iff.mpr ⟨hq, hq.comp (contMDiff_inv I ∞).continuous⟩
  have hρ : ContMDiff I 𝓘(ℝ, M) ∞ ρ :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom ρ hρc
  have hD (X : 𝔤) : matrixGroupLieDifferential ρ hρ X = (d X : M) := by
    have he (t : ℝ) : NormedSpace.exp (t • matrixGroupLieDifferential ρ hρ X) =
        NormedSpace.exp (t • (d X : M)) := by
      rw [← hExp]
      change _ = (ρ (lieGroupExp (I := I) (t • X)) : M)
      rw [lieGroupExp_naturality ρ hρ, units_val_lieGroupExp]
      change _ = NormedSpace.exp (matrixGroupLieDifferential ρ hρ (t • X))
      rw [map_smul]
    have h₁ := hasDerivAt_exp_smul_const (matrixGroupLieDifferential ρ hρ X) (0 : ℝ)
    have h₂ := hasDerivAt_exp_smul_const (d X : M) (0 : ℝ)
    simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h₁ h₂
    rw [funext he] at h₁
    exact h₁.unique h₂
  apply SetLike.coe_injective
  change e '' {x | θ x = x} = (symplecticOrthogonalSubgroup J : Set _)
  let p := MonoidHom.id G
  have hp : Function.Surjective (LieGroups.homLieDifferential (I := I) (J := I) p) := by
    dsimp only [p]
    rw [LieGroups.homLieDifferential_id]
    exact Function.surjective_id
  have hD' (X : 𝔤) : matrixGroupLieDifferential ρ hρ X =
      (d (LieGroups.homLieDifferential (I := I) (J := I) p X) : M) := by
    dsimp only [p]
    rw [LieGroups.homLieDifferential_id]
    exact hD X
  exact symplecticGraph_image_fixed_eq_compact (Classical.choice ‹Nonempty J›)
    p contMDiff_id hp ρ hρ e.toMonoidHom (fun _ ↦ rfl) d hD' θ hs hi hθ
    (fun X ↦ ⟨lieGroupExp (I := I) X, rfl, by
      change (e (lieGroupExp (I := I) X) : M) = _
      simpa only [one_smul] using hExp X 1⟩)

end Langlands.RealCoveringGroups
