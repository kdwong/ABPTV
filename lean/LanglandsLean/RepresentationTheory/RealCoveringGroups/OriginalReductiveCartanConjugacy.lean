import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCartanInvolutionConjugacy
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AmbientRootNormalization

/-!
# Inner conjugacy on the original reductive Lie algebra

The actual ambient exponential constructed from the original derived
ideal fixes the entire original centre. The derived intertwining
identity therefore extends to the original centre-plus-derived sum.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology LieAlgebra
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] originalCartanConjugacyFiniteDimension

local instance originalReductiveCartanConjugacyRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4500000 in
/-- Cartan involutions on the original reductive Lie algebra that negate
its full centre are intertwined by the actual adjoint action of an
original ambient exponential from the original derived ideal.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_inner_conjugates_reductive_cartanInvolutions
    {E H G A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [BoundarylessManifold I G] [T2Space G]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (ρ : G →* Aˣ) (hρ : ContMDiff I 𝓘(ℝ, A) ∞ ρ)
    (hρd : Function.Injective (LieGroups.homLieDifferential (I := I) (J := 𝓘(ℝ, A)) ρ))
    [IsKilling ℝ (derivedSeries ℝ (GroupLieAlgebra I G) 1)]
    (θ₁ θ₂ : GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G)
    (hθ₁ : IsCartanInvolution (derivedLieEquiv θ₁))
    (hθ₂ : IsCartanInvolution (derivedLieEquiv θ₂))
    (hZ₁ : ∀ Z ∈ center ℝ (GroupLieAlgebra I G), θ₁ Z = -Z)
    (hZ₂ : ∀ Z ∈ center ℝ (GroupLieAlgebra I G), θ₂ Z = -Z)
    (hsum : (center ℝ (GroupLieAlgebra I G)).toSubmodule ⊔
      (derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule = ⊤) :
    let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    ∃ Y : derivedSeries ℝ (GroupLieAlgebra I G) 1,
      lieGroupExp (I := I) (Y : GroupLieAlgebra I G) ∈
        Subgroup.connectedComponentOfOne G ∧
      ∀ Z : GroupLieAlgebra I G,
        LieGroups.lieAdjoint (I := I)
            (lieGroupExp (I := I) (Y : GroupLieAlgebra I G)) (θ₂ Z) =
          θ₁ (LieGroups.lieAdjoint (I := I)
            (lieGroupExp (I := I) (Y : GroupLieAlgebra I G)) Z) := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  dsimp only
  let L := GroupLieAlgebra I G
  let : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
  let Q := derivedSeries ℝ L 1
  obtain ⟨Y, S, hg, hS, hintertwine⟩ :=
    exists_original_inner_conjugates_cartanInvolutions_on_ideal I ρ hρ hρd Q
      (derivedLieEquiv θ₁) (derivedLieEquiv θ₂) hθ₁ hθ₂
  let C := LieGroups.lieAdjointEquiv (I := I) (lieGroupExp (I := I) (Y : L))
  have hCZ (Z : L) (hZ : Z ∈ center ℝ L) : C Z = Z := by
    have hbr : ⁅(Y : L), Z⁆ = (0 : ℝ) • Z := by
      rw [zero_smul]
      exact (LieModule.mem_maxTrivSubmodule ℝ L L Z).mp hZ (Y : L)
    have he := lieAdjoint_lieGroupExp_eq_exp_smul_of_lie_eq_smul
      ρ hρ hρd (Y : L) Z 0 hbr
    change LieGroups.lieAdjoint (I := I) (lieGroupExp (I := I) (Y : L)) Z = Z
    simpa only [Real.exp_zero, one_smul] using he
  let F : L →ₗ[ℝ] L :=
    C.toLinearMap.comp θ₂.toLinearMap - θ₁.toLinearMap.comp C.toLinearMap
  have hcenter : (center ℝ L).toSubmodule ≤ F.ker := by
    intro Z hZ
    change C (θ₂ Z) - θ₁ (C Z) = 0
    rw [hZ₂ Z hZ, map_neg, hCZ Z hZ, hZ₁ Z hZ, sub_self]
  have hderived : Q.toSubmodule ≤ F.ker := by
    intro Z hZ
    let W : Q := ⟨Z, hZ⟩
    have hleft : C (θ₂ Z) = (S (derivedLieEquiv θ₂ W) : L) :=
      (hS (derivedLieEquiv θ₂ W)).symm
    have hright : (derivedLieEquiv θ₁ (S W) : L) = θ₁ (C Z) := by
      change θ₁ (S W : L) = θ₁ (C Z)
      rw [hS W]
      rfl
    change C (θ₂ Z) - θ₁ (C Z) = 0
    exact sub_eq_zero.mpr
      (hleft.trans ((congrArg (fun X : Q ↦ (X : L)) (hintertwine W)).trans hright))
  have htop : (⊤ : Submodule ℝ L) ≤ F.ker := by
    rw [← hsum]
    exact sup_le hcenter hderived
  refine ⟨Y, hg, ?_⟩
  intro Z
  exact sub_eq_zero.mp (show F Z = 0 from htop (Submodule.mem_top : Z ∈ (⊤ : Submodule ℝ L)))

end Langlands.RealCoveringGroups
