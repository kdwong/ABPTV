import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalFixedCartanConjugacy
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AmbientRootNormalization

/-!
# Full reductive conjugacy fixing the common negative space

The same original ambient exponential fixes the full centre. Its derived
restriction fixes the product fixed space. Together these properties
make it fix every vector negated by both original full involutions.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology LieAlgebra
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] originalCartanConjugacyFiniteDimension

local instance originalFixedReductiveCartanConjugacyRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4500000 in
/-- The actual original conjugating exponential can also be chosen to
fix every original full Lie vector negated by both original involutions.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_inner_conjugates_reductive_cartanInvolutions_fixing_common_negative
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
      (∀ Z : GroupLieAlgebra I G,
        LieGroups.lieAdjoint (I := I)
            (lieGroupExp (I := I) (Y : GroupLieAlgebra I G)) (θ₂ Z) =
          θ₁ (LieGroups.lieAdjoint (I := I)
            (lieGroupExp (I := I) (Y : GroupLieAlgebra I G)) Z)) ∧
      ∀ Z : GroupLieAlgebra I G, θ₁ Z = -Z → θ₂ Z = -Z →
        LieGroups.lieAdjoint (I := I)
          (lieGroupExp (I := I) (Y : GroupLieAlgebra I G)) Z = Z := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  dsimp only
  let L := GroupLieAlgebra I G
  let : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
  let Q := derivedSeries ℝ L 1
  obtain ⟨Y, S, hg, hS, hintertwine, hfixed⟩ :=
    exists_original_inner_conjugates_cartanInvolutions_fixing_product I ρ hρ hρd Q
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
  refine ⟨Y, hg, ?_, ?_⟩
  · intro Z
    exact sub_eq_zero.mp
      (show F Z = 0 from htop (Submodule.mem_top : Z ∈ (⊤ : Submodule ℝ L)))
  · intro X hX₁ hX₂
    have hXmem : X ∈ (center ℝ L).toSubmodule ⊔ Q.toSubmodule := by
      rw [hsum]
      exact Submodule.mem_top
    obtain ⟨Z, hZ, W, hW, hZW⟩ := Submodule.mem_sup.mp hXmem
    let W' : Q := ⟨W, hW⟩
    have hTX : θ₁ (θ₂ X) = X := by
      rw [hX₂, map_neg, hX₁, neg_neg]
    have hTZ : θ₁ (θ₂ Z) = Z := by
      rw [hZ₂ Z hZ, map_neg, hZ₁ Z hZ, neg_neg]
    have hTW : derivedLieEquiv θ₁ (derivedLieEquiv θ₂ W') = W' := by
      apply Subtype.ext
      apply add_left_cancel (a := Z)
      change Z + θ₁ (θ₂ W) = Z + W
      calc
        Z + θ₁ (θ₂ W) = θ₁ (θ₂ (Z + W)) := by
          rw [map_add, map_add, hTZ]
        _ = Z + W := by rw [hZW, hTX]
    have hCW : C W = W :=
      (hS W').symm.trans (congrArg (fun U : Q ↦ (U : L)) (hfixed W' hTW))
    change C X = X
    calc
      C X = C (Z + W) := congrArg C hZW.symm
      _ = C Z + C W := C.map_add Z W
      _ = Z + W := by rw [hCZ Z hZ, hCW]
      _ = X := hZW

end Langlands.RealCoveringGroups
