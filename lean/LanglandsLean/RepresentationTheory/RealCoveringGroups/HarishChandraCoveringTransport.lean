import LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraModules
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFiniteDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedGroupAdjoint
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexCartanRootSpaces

/-! # The Harish-Chandra actions in the base Lie algebra -/

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

variable {E F P G₀ G₁ K W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] [FiniteDimensional ℝ P]
  [Group G₀] [TopologicalSpace G₀] [T2Space G₀] [ChartedSpace E G₀] [LieGroup 𝓘(ℝ, E) ∞ G₀]
  [Group G₁] [TopologicalSpace G₁] [ChartedSpace F G₁] [LieGroup 𝓘(ℝ, F) ∞ G₁]
  [Group K] [TopologicalSpace K] [T2Space K] [CompactSpace K]
  [ChartedSpace P K] [LieGroup 𝓘(ℝ, P) ∞ K]
  [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]

local notation "I₀" => 𝓘(ℝ, E)
local notation "I₁" => 𝓘(ℝ, F)
local notation "Iₖ" => 𝓘(ℝ, P)
local notation "L₀" => GroupLieAlgebra I₀ G₀
local notation "L₁" => GroupLieAlgebra I₁ G₁

local instance transportMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- A Harish-Chandra action transported along the differential of
a covering satisfies the adjoint and compact differential identities
for the composite homomorphism into the base group.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem harishChandra_covering_transported_actions
    (q : G₀ →* G₁) (hq : ContMDiff I₀ I₁ ∞ q)
    (e : L₀ ≃ₗ⁅ℝ⁆ L₁)
    (he : ∀ X : L₀, e X = LieGroups.homLieDifferential (I := I₀) (J := I₁) q X)
    (i : K →* G₀) (ρ : Representation ℂ K W)
    (d : (ℂ ⊗[ℝ] L₀) →ₗ⁅ℂ⁆ Module.End ℂ W)
    (h : IsHarishChandraModule (IG := I₀) (IK := Iₖ) i ρ d) :
    let r := complexifiedGroupAdjoint (I := I₁) (q.comp i)
    let l := d.comp (complexificationLieEquiv e).symm.toLieHom
    (∀ t X w, ρ t (l X w) = l (r t X) (ρ t w)) ∧
    ∀ X w, smoothLocallyFiniteDifferential h.2.2.1 X w =
      l (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := Iₖ) (J := I₁) (q.comp i) X) w := by
  intro r l
  let c := complexificationLieEquiv e
  let s := complexifiedGroupAdjoint (I := I₀) i
  have hcov (t : K) (X : ℂ ⊗[ℝ] L₀) : c (s t X) = r t (c X) := by
    induction X using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul z x =>
      rw [complexifiedGroupAdjoint_tmul, complexificationLieEquiv_tmul,
        complexificationLieEquiv_tmul, complexifiedGroupAdjoint_tmul, he, he]
      rw [LieGroups.homLieDifferential_adjoint q hq (i t)]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  constructor
  · intro t X w
    obtain ⟨Y, rfl⟩ := c.surjective X
    change ρ t (d (c.symm (c Y)) w) = d (c.symm (r t (c Y))) (ρ t w)
    rw [← hcov, c.symm_apply_apply, c.symm_apply_apply]
    exact h.2.2.2.2.1 t Y w
  · intro X w
    obtain ⟨S, hw, hS, hs⟩ := h.2.2.1 w
    have hs : IsSmoothFiniteRepresentation (I := Iₖ) hS S.toRepresentation :=
      smoothFiniteRepresentation_change_realScalars hS S.toRepresentation hs
    let v : S.toSubmodule := ⟨w, hw⟩
    change smoothLocallyFiniteDifferential h.2.2.1 X (v : W) =
      d (c.symm (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := Iₖ) (J := I₁) (q.comp i) X)) (v : W)
    have hcomp : c (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := Iₖ) (J := I₀) i X) =
        1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := Iₖ) (J := I₁) (q.comp i) X := by
      rw [complexificationLieEquiv_tmul, he, LieGroups.homLieDifferential_comp i q h.1 hq]
      rfl
    rw [smoothLocallyFiniteDifferential_apply_of_mem h.2.2.1 S hS hs X v, ← hcomp, c.symm_apply_apply]
    exact h.2.2.2.2.2.1 S hS hs v X

end Langlands.RealCoveringGroups
