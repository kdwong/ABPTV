import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraActionRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraModules
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFiniteSubrepresentations

/-!
# The Harish-Chandra conditions on subquotients

The home node is `unitary_shimura.harish_chandra_modules`, in
`RepresentationTheory.RealCoveringGroups`.
-/

noncomputable section
open scoped Manifold ContDiff TensorProduct

namespace Langlands.RealCoveringGroups

variable {EG HG G EK HK K A : Type*} {V S : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G] [T2Space G]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [CompleteSpace EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK}
  [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K]
  [T2Space K] [CompactSpace K] [FiniteDimensional ℝ EG] [FiniteDimensional ℝ EK]
  [Ring A] [Algebra ℂ A]
  [AddCommGroup V] [Module ℂ V] [Module A V] [IsScalarTower ℂ A V]
  [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [AddCommGroup S] [Module ℂ S] [Module A S] [IsScalarTower ℂ A S]
  [Module ℝ S] [IsScalarTower ℝ ℂ S]

local instance subquotientHarishChandraLieGroupThree : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)
attribute [local instance 100] LieRing.ofAssociativeRing

variable (κ : K →* A)
  (dA : (ℂ ⊗[ℝ] GroupLieAlgebra IG G) →ₗ⁅ℂ⁆ A)

local notation "ρ" W => algebraActionRepresentation κ W
set_option quotPrecheck false in
local notation "d" W =>
  ((Algebra.lsmul ℂ ℂ W : A →ₐ[ℂ] Module.End ℂ W) : A →ₗ⁅ℂ⁆ Module.End ℂ W).comp dA

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The compact differential and adjoint covariance descend to an algebra-module
subquotient. With admissibility, smooth local finiteness, and finite generation
for the induced Lie action, they give the Harish-Chandra conditions.

Blueprint: unitary_shimura.harish_chandra_modules
-/
theorem isHarishChandraModule_algebraAction_of_subquotient.{u}
    {Q : Type u} [AddCommGroup Q] [Module ℂ Q] [Module A Q] [IsScalarTower ℂ A Q]
    [Module ℝ Q] [IsScalarTower ℝ ℂ Q]
    (i : K →* G) (hi : ContMDiff IK IG ∞ i) (hker : Finite i.ker)
    (hρ : IsSmoothLocallyFinite (I := IK) (ρ V)) (hadm : IsAdmissible (I := IK) (ρ V))
    (hcov : ∀ (k : K) (X : ℂ ⊗[ℝ] GroupLieAlgebra IG G),
      κ k * dA X = dA (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ)
        (mfderiv IG IG (fun g : G ↦ i k * g * (i k)⁻¹) 1).toLinearMap X) * κ k)
    (hdiff : ∀ (U : Type u) [AddCommGroup U] [Module ℂ U] [Module ℝ U]
      [IsScalarTower ℝ ℂ U] (τ : Representation ℂ K U) (hU : Module.Finite ℂ U),
      IsSmoothFiniteRepresentation (I := IK) hU τ → ∀ (f : τ.IntertwiningMap (ρ V))
        (v : U) (X : GroupLieAlgebra IK K),
        f (finiteOrbitDerivative (I := IK) hU τ v X) =
          dA (1 ⊗ₜ[ℝ] (mfderiv IK IG i 1 X)) • f v)
    (j : S →ₗ[A] V) (hj : Function.Injective j) (q : S →ₗ[A] Q) (hq : Function.Surjective q)
    (hfinite : IsFinitelyGeneratedLieAction (d Q)) :
    IsHarishChandraModule (IG := IG) (IK := IK) i (ρ Q) (d Q) := by
  let : IsTopologicalGroup K := topologicalGroup_of_lieGroup IK ∞
  let j' := algebraActionIntertwiner κ j
  let q' := algebraActionIntertwiner κ q
  have hl := hρ.of_injective j' hj
  have hQ := hl.of_surjective q' hq
  refine ⟨hi, hker, hQ, (hadm.of_injective j' hj).of_surjective hl q' hq, ?_, ?_, hfinite⟩
  · intro k X v
    let Y := TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ)
      (mfderiv IG IG (fun g : G ↦ i k * g * (i k)⁻¹) 1).toLinearMap X
    change κ k • (dA X • v) = dA Y • (κ k • v)
    rw [← mul_smul, ← mul_smul, hcov k X]
  · intro T hT hTm v X
    let := hT
    let e : T.toRepresentation.IntertwiningMap (ρ Q) :=
      ⟨T.toSubmodule.subtype, fun k ↦ by ext w; rfl⟩
    obtain ⟨f, hf⟩ := exists_intertwining_lift_of_smoothLocallyFinite hTm hl q' hq e
    let a := dA (1 ⊗ₜ[ℝ] (mfderiv IK IG i 1 X))
    have he := hdiff T.toSubmodule T.toRepresentation hT hTm (j'.comp f) v X
    change j (f (finiteOrbitDerivative (I := IK) hT T.toRepresentation v X)) = a • j (f v) at he
    have hS : f (finiteOrbitDerivative (I := IK) hT T.toRepresentation v X) = a • f v :=
      hj (he.trans (j.map_smul a (f v)).symm)
    change e (finiteOrbitDerivative (I := IK) hT T.toRepresentation v X) = a • e v
    rw [← hf, ← hf v]
    change q (f (finiteOrbitDerivative (I := IK) hT T.toRepresentation v X)) = a • q (f v)
    rw [hS, map_smul]

end Langlands.RealCoveringGroups
