import LanglandsLean.RepresentationTheory.RealCoveringGroups.DifferentiatedInduction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedGroupAdjoint
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFiniteDifferential

/-! # Transport of the differentiated induced action by a compact equivalence -/

noncomputable section

open Representation
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {G EG HG K EK HK B V W : Type*}
  [Group G] [TopologicalSpace G] [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  [FiniteDimensional ℝ EG] [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [ChartedSpace HG G] [LieGroup IG ∞ G]
  [Group K] [TopologicalSpace K] [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK} [ChartedSpace HK K] [Monoid B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [Module.Finite ℂ V] [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]

variable (u : K →* G) (j : B →* G) (σ : Representation ℂ B V)

local notation "F" => smoothFiniteCoinducedSubrepresentation IG u j σ
local notation "𝔤ℂ" => ℂ ⊗[ℝ] GroupLieAlgebra IG G
local notation "dG" => differentiatedInducedAction (I := IG) u j σ

local instance : AddCommGroup (F).toSubmodule :=
  Submodule.addCommGroup (R := ℂ) (M := coindV j σ) (F).toSubmodule

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Transport of the ambient Lie action along a compact intertwining
equivalence preserves covariance and the compact differential.

Blueprint: unitary_shimura.normalized_induction_stages
-/
theorem exists_differentiatedInducedAction_transport
    (hu : ContMDiff IK IG ∞ u) (ρ : Representation ℂ K W)
    (hρ : IsSmoothLocallyFinite (I := IK) ρ) (e : Representation.Equiv ρ (F).toRepresentation) :
    ∃ A : 𝔤ℂ →ₗ⁅ℂ⁆ Module.End ℂ W,
      (∀ (X : 𝔤ℂ) (v : W), e (A X v) = dG X (e v)) ∧
      (∀ (k : K) (X : 𝔤ℂ) (v : W),
        ρ k (A X v) = A (complexifiedGroupAdjoint (I := IG) u k X) (ρ k v)) ∧
      ∀ Z : GroupLieAlgebra IK K,
        A (1 ⊗ₜ[ℝ] mfderiv IK IG u 1 Z) = smoothLocallyFiniteDifferential hρ Z := by
  let A : 𝔤ℂ →ₗ⁅ℂ⁆ Module.End ℂ W :=
    (e.symm.toLinearEquiv.conjAlgEquiv ℂ).toAlgHom.toLieHom.comp dG
  have hA (X : 𝔤ℂ) (v : W) : e (A X v) = dG X (e v) := by
    change e (e.symm (dG X (e v))) = _
    exact e.apply_symm_apply _
  have hK (k : K) (v : W) : e (ρ k v) = (F).toRepresentation k (e v) :=
    e.toIntertwiningMap.isIntertwining _ _ k v
  refine ⟨A, hA, ?_, ?_⟩
  · intro k X v
    apply e.injective
    change e (ρ k (A X v)) = e (A (complexifiedGroupAdjoint (I := IG) u k X) (ρ k v))
    rw [hK, hA, hA, hK]
    have hα : complexifiedGroupAdjoint (I := IG) u k X =
        TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ)
          (LieGroups.lieAdjoint (I := IG) (u k)).toLinearMap X := by
      induction X using TensorProduct.induction_on with
      | zero => simp
      | tmul z Y => rfl
      | add X Y hX hY => simp only [map_add, hX, hY]
    rw [hα]
    exact differentiatedInducedAction_covariant (I := IG) u j σ k X (e v)
  · intro Z
    let X : 𝔤ℂ := 1 ⊗ₜ[ℝ] mfderiv IK IG u 1 Z
    apply LinearMap.ext
    intro v
    apply e.injective
    change e (A X v) = e (smoothLocallyFiniteDifferential hρ Z v)
    rw [hA]
    obtain ⟨Q, hv, hQ, hsm⟩ := hρ v
    have hsm : IsSmoothFiniteRepresentation (I := IK) hQ Q.toRepresentation :=
      smoothFiniteRepresentation_change_realScalars hQ Q.toRepresentation hsm
    let z : Q.toSubmodule := ⟨v, hv⟩
    let q : Q.toRepresentation.IntertwiningMap (F).toRepresentation :=
      ⟨e.toLinearEquiv.toLinearMap.comp Q.toSubmodule.subtype, fun k ↦ by
        apply LinearMap.ext
        intro w
        exact hK k w.val⟩
    change dG X (q z) =
      e (smoothLocallyFiniteDifferential hρ Z (z : W))
    rw [smoothLocallyFiniteDifferential_apply_of_mem hρ Q hQ hsm]
    exact (differentiatedInducedAction_intertwiningMap_finiteOrbitDerivative
      (I := IG) u j σ hu Q.toRepresentation hQ hsm q z Z).symm

end Langlands.RealCoveringGroups
