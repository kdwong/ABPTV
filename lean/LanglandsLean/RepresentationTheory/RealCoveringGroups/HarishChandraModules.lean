import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFinite
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.UniversalEnveloping

/-!
# Harish-Chandra modules for actual real Lie groups

The home node is `unitary_shimura.harish_chandra_modules`, in
`RepresentationTheory.RealCoveringGroups`.

## Conversion glossary

`ℂ ⊗[ℝ] GroupLieAlgebra I G` is Mathlib's scalar extension of the actual
tangent Lie algebra. The tensor `1 ⊗ₜ X` is its standard real inclusion.
`realLieAction` composes the specified complex action with precisely that
inclusion and restricts the existing linear map to real scalars.
The compact differential and adjoint action are actual manifold derivatives.
`Module.compHom` restricts the existing endomorphism action along the
universal enveloping algebra homomorphism. The vector space is retained.
Finite-subspace orbit derivatives use the auxiliary finite-dimensional norms
from `SmoothLocallyFinite`; no topology is placed on the full module.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

open scoped Manifold ContDiff TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

section Enveloping

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V]

/-- Finite generation over the ordinary universal enveloping algebra acting
through the universal extension of the given Lie algebra action.

Blueprint: unitary_shimura.harish_chandra_modules
-/
def IsFinitelyGeneratedLieAction (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V) : Prop :=
  letI := Module.compHom V (UniversalEnvelopingAlgebra.lift ℂ σ).toRingHom
  Module.Finite (UniversalEnvelopingAlgebra ℂ g) V

/-- The extended enveloping-algebra action agrees with the specified Lie
action on every canonical generator.

Blueprint: unitary_shimura.harish_chandra_modules
-/
theorem envelopingAction_ι_apply (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (X : g) (v : V) :
    (UniversalEnvelopingAlgebra.lift ℂ σ) (UniversalEnvelopingAlgebra.ι ℂ X) v =
      σ X v := by
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]

end Enveloping

section RealAction

variable {g₀ V : Type*} [LieRing g₀] [LieAlgebra ℝ g₀]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

/-- The underlying real Lie action of the complexified Lie algebra acts by
`X ↦ σ (1 ⊗ₜ X)`. It uses the existing tensor inclusion and scalar restriction.

Blueprint: unitary_shimura.harish_chandra_modules
-/
def realLieAction (σ : (ℂ ⊗[ℝ] g₀) →ₗ⁅ℂ⁆ Module.End ℂ V) :
    g₀ →ₗ⁅ℝ⁆ Module.End ℂ V :=
  { (σ.toLinearMap.restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ g₀ 1) with
    map_lie' := fun {X Y} ↦ by
      change σ (1 ⊗ₜ[ℝ] ⁅X, Y⁆) = ⁅σ (1 ⊗ₜ[ℝ] X), σ (1 ⊗ₜ[ℝ] Y)⁆
      rw [← σ.map_lie]
      simp only [LieAlgebra.ExtendScalars.bracket_tmul, one_mul] }

/-- Evaluation of the underlying real action is evaluation on the canonical
real inclusion into the complexification.

Blueprint: unitary_shimura.harish_chandra_modules
-/
@[simp] theorem realLieAction_apply
    (σ : (ℂ ⊗[ℝ] g₀) →ₗ⁅ℂ⁆ Module.End ℂ V) (X : g₀) :
    realLieAction σ X = σ (1 ⊗ₜ[ℝ] X) := rfl

end RealAction

section Groups

variable {EG HG G EK HK K V : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [CompleteSpace EG] [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [Group K] [TopologicalSpace K] [ChartedSpace HK K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

local instance : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact (inferInstance : ENat.LEInfty (3 : ℕ∞ω)).out)
local instance : LieRing (GroupLieAlgebra IG G) := by infer_instance
local instance : LieAlgebra ℝ (GroupLieAlgebra IG G) := by infer_instance

/-- A Harish-Chandra module for a real Lie group and a compact group mapped
smoothly into it with finite kernel. Every condition is retained: smooth local
finiteness, finite compact multiplicities, the actual compact differential,
actual group-conjugation covariance, and enveloping-algebra finite generation.

Blueprint: unitary_shimura.harish_chandra_modules
-/
def IsHarishChandraModule [CompactSpace K] [T2Space G] [T2Space K]
    [FiniteDimensional ℝ EG] [FiniteDimensional ℝ EK]
    [CompleteSpace EK] [LieGroup IK ∞ K]
    (i : K →* G) (ρ : Representation ℂ K V)
    (σ : (ℂ ⊗[ℝ] GroupLieAlgebra IG G) →ₗ⁅ℂ⁆ Module.End ℂ V) : Prop :=
  ContMDiff IK IG ∞ i ∧ Finite i.ker ∧
    IsSmoothLocallyFinite (I := IK) ρ ∧ IsAdmissible (I := IK) ρ ∧
    (∀ (k : K) (X : ℂ ⊗[ℝ] GroupLieAlgebra IG G) (v : V),
      ρ k (σ X v) =
        σ (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ)
          (mfderiv IG IG (fun g : G ↦ i k * g * (i k)⁻¹) 1).toLinearMap X) (ρ k v)) ∧
    (∀ (S : Subrepresentation ρ) (hS : Module.Finite ℂ S.toSubmodule),
      IsSmoothFiniteRepresentation (I := IK) hS S.toRepresentation →
        ∀ (v : S.toSubmodule) (X : GroupLieAlgebra IK K),
          S.toSubmodule.subtype (finiteOrbitDerivative (I := IK) hS S.toRepresentation v X) =
            σ (1 ⊗ₜ[ℝ] (mfderiv IK IG i 1 X)) (v : V)) ∧
    IsFinitelyGeneratedLieAction σ

variable [CompactSpace K] [T2Space G] [T2Space K]
  [FiniteDimensional ℝ EG] [FiniteDimensional ℝ EK]
  [CompleteSpace EK] [LieGroup IK ∞ K]

/-- The compact action underlying a Harish-Chandra module is smooth and
locally finite.

Blueprint: unitary_shimura.harish_chandra_modules
-/
theorem IsHarishChandraModule.isSmoothLocallyFinite
    {i : K →* G} {ρ : Representation ℂ K V}
    {σ : (ℂ ⊗[ℝ] GroupLieAlgebra IG G) →ₗ⁅ℂ⁆ Module.End ℂ V}
    (h : IsHarishChandraModule (IG := IG) (IK := IK) i ρ σ) :
    IsSmoothLocallyFinite (I := IK) ρ := h.2.2.1

/-- The compact action underlying a Harish-Chandra module has finite compact
multiplicities.

Blueprint: unitary_shimura.harish_chandra_modules
-/
theorem IsHarishChandraModule.isAdmissible
    {i : K →* G} {ρ : Representation ℂ K V}
    {σ : (ℂ ⊗[ℝ] GroupLieAlgebra IG G) →ₗ⁅ℂ⁆ Module.End ℂ V}
    (h : IsHarishChandraModule (IG := IG) (IK := IK) i ρ σ) :
    IsAdmissible (I := IK) ρ := h.2.2.2.1

end Groups

end Langlands.RealCoveringGroups
