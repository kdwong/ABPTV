import LanglandsLean.RepresentationTheory.RealCoveringGroups.LinearRankOneIntegration
import LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.LieGroupAdjointCubic
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.ImaginaryParameterPositiveRoots

/-!
# Adjoint determinants along split Cartan exponentials

The home entry is `unitary_shimura.cocharacter_conjugation`.
-/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {E H G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

local notation "𝔤" => GroupLieAlgebra I G
local notation "IA" => 𝓘(ℝ, A)

set_option backward.isDefEq.respectTransparency false in
/-- Conjugation by the exponential acts on an eigenvector of the
infinitesimal adjoint action by the exponential of its eigenvalue.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem lieAdjoint_lieGroupExp_eq_exp_smul_of_lie_eq_smul
    (ρ : G →* Aˣ) (hρ : ContMDiff I IA ∞ ρ)
    (hρi : Function.Injective (LieGroups.homLieDifferential (I := I) (J := IA) ρ))
    (Y X : 𝔤) (c : ℝ) (h : ⁅Y, X⁆ = c • X) :
    LieGroups.lieAdjoint (I := I) (lieGroupExp (I := I) Y) X = Real.exp c • X := by
  let D := (LieGroups.unitsLieAlgebraEquiv (A := A)).toLieHom.comp (LieGroups.homLieHom ρ hρ)
  have hD : Function.Injective D := (LieGroups.unitsLieAlgebraEquiv (A := A)).injective.comp hρi
  have hb : D Y * D X - D X * D Y = c • D X := by
    have he : D (⁅Y, X⁆ : 𝔤) = D Y * D X - D X * D Y := D.map_lie Y X
    rw [h, map_smul] at he
    exact he.symm
  have hscale (r : ℝ) (Z : A) : Z * algebraMap ℝ A r = r • Z :=
    (Algebra.commutes r Z).symm.trans (Algebra.smul_def r Z).symm
  have hs : SemiconjBy (D X) (D Y + algebraMap ℝ A c) (D Y) := by
    change D X * (D Y + algebraMap ℝ A c) = D Y * D X
    rw [mul_add, hscale, add_comm]
    exact (sub_eq_iff_eq_add.mp hb).symm
  let g := lieGroupExp (I := I) Y
  have hρg : (ρ g : A) = NormedSpace.exp (D Y) := by
    change (ρ (lieGroupExp (I := I) Y) : A) = _
    rw [lieGroupExp_naturality ρ hρ, units_val_lieGroupExp]
    rfl
  have hp : (ρ g : A) * D X = Real.exp c • (D X * (ρ g : A)) := by
    let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
    have he := hs.exp_right.eq.symm
    rw [NormedSpace.exp_add_of_commute (Algebra.commutes c (D Y)).symm,
      ← NormedSpace.algebraMap_exp_comm, hscale, mul_smul_comm] at he
    rw [hρg]
    simpa only [Real.exp_eq_exp_ℝ] using he
  apply hD
  have ha : D (LieGroups.lieAdjoint (I := I) g X) =
      (ρ g : A) * D X * (↑((ρ g)⁻¹) : A) := by
    change LieGroups.unitsLieAlgebraEquiv
      (LieGroups.homLieDifferential (I := I) (J := IA) ρ
        (LieGroups.lieAdjoint (I := I) g X)) = _
    rw [LieGroups.homLieDifferential_adjoint ρ hρ, unitsLieAlgebraEquiv_lieAdjoint]
    rfl
  change D (LieGroups.lieAdjoint (I := I) g X) = D (Real.exp c • X)
  rw [ha, hp, smul_mul_assoc, mul_assoc, Units.mul_inv, mul_one, map_smul]

open LieAlgebra LieModule

attribute [local instance] finiteDimensionalGroupLieAlgebra

end Langlands.RealCoveringGroups
