import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedCompactWeyl
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraModules

/-! # Covariance of Harish–Chandra modules under compact Weyl representatives -/

noncomputable section

open LieAlgebra LieModule
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E H G F J K V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace H G] [LieGroup I ∞ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
  [TopologicalSpace J] {IK : ModelWithCorners ℝ F J}
  [Group K] [TopologicalSpace K] [T2Space K] [CompactSpace K]
  [ChartedSpace J K] [LieGroup IK ∞ K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

local instance compactWeylCovarianceRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local notation "𝔩" => GroupLieAlgebra I G
local notation "𝔤" => ℂ ⊗[ℝ] GroupLieAlgebra I G

local instance compactWeylCovarianceTangentFinite : FiniteDimensional ℝ 𝔩 :=
  inferInstanceAs (FiniteDimensional ℝ E)

set_option backward.isDefEq.respectTransparency false in
/-- Each compact Weyl representative implements the complexified Weyl
action on the Cartan by an intertwining automorphism of the module.

Blueprint: unitary_shimura.enveloping_hermitian_adjoint
-/
theorem exists_covariant_compact_weyl_automorphism
    [IsKilling ℝ 𝔩] (j : K →* G) (a : LieSubalgebra ℝ 𝔩)
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔩]
    (hR : ∀ α : a.root, ∃ k : K, ∀ X : a,
      LieGroups.lieAdjoint (I := I) (j k) (X : 𝔩) =
        (X : 𝔩) - α.1 X • (IsKilling.coroot α.1 : 𝔩))
    (ρ : Representation ℂ K V) (d : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hHC : IsHarishChandraModule (IG := I) (IK := IK) j ρ d) :
    let h := complexifiedLieSubalgebra a
    let : h.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
    let : IsKilling ℂ 𝔤 := isKilling_complexification
    let P := IsKilling.rootSystem h
    ∀ w : P.weylGroup, ∃ (f : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤) (T : V ≃ₗ[ℂ] V),
      (∀ X : h, f (X : 𝔤) = (RootPairing.Equiv.coweightEquiv P P w.1 X : 𝔤)) ∧
      (∀ X v, T (d X v) = d (f X) (T v)) := by
  intro h hCartan hKilling P w
  obtain ⟨t, ht⟩ := exists_compact_representative_of_complexified_weylGroup j a hR w
  let T : V ≃ₗ[ℂ] V :=
    { ρ t with
      invFun := ρ t⁻¹
      left_inv := fun v ↦ by
        change (ρ t⁻¹ * ρ t) v = v
        rw [← map_mul, inv_mul_cancel, map_one]
        rfl
      right_inv := fun v ↦ by
        change (ρ t * ρ t⁻¹) v = v
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl }
  let f := complexifiedGroupAdjointLieEquiv (I := I) j t
  exact ⟨f, T, fun X ↦ (ht X).symm, hHC.2.2.2.2.1 t⟩

end Langlands.RealCoveringGroups
