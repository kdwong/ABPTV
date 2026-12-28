import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.ComplexifiedRootEquiv
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.SplitCartanPullback
import TauCeti.LinearAlgebra.RootSystem.SimpleReflections

/-! # Weyl action on the complex inducing parameters -/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

section ParameterAction

variable {L A : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [IsKilling ℝ L] [AddCommGroup A] [Module ℝ A]
  (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
  (c₀ : a ≃ₗ[ℝ] A)

local notation "P" => IsKilling.rootSystem a

/-- The Weyl group acts on the complex-valued inducing parameters by
precomposition with its action on the Cartan in the given coordinates.

Blueprint: harish_chandra.weyl_parameters, unitary_shimura.pseudospherical_compact_type_coefficients
-/
@[instance_reducible] def originalComplexInducingParameterAction :
    MulAction (RootPairing.weylGroup P) (A →ₗ[ℝ] ℂ) where
  smul w ν := ν.comp (c₀.toLinearMap.comp
    ((RootPairing.Equiv.coweightEquiv P P w.1).toLinearMap.comp c₀.symm.toLinearMap))
  one_smul ν := by
    ext x
    have h := congrArg MulOpposite.unop ((RootPairing.Equiv.coweightHom P).map_one)
    change RootPairing.Equiv.coweightEquiv P P 1 = LinearEquiv.refl ℝ a at h
    change ν (c₀ ((RootPairing.Equiv.coweightEquiv P P 1) (c₀.symm x))) = ν x
    rw [h, LinearEquiv.refl_apply, LinearEquiv.apply_symm_apply]
  mul_smul u v ν := by
    ext x
    have h := congrArg MulOpposite.unop ((RootPairing.Equiv.coweightHom P).map_mul u.1 v.1)
    change RootPairing.Equiv.coweightEquiv P P (u.1 * v.1) =
      (RootPairing.Equiv.coweightEquiv P P v.1) * (RootPairing.Equiv.coweightEquiv P P u.1) at h
    change ν (c₀ ((RootPairing.Equiv.coweightEquiv P P (u.1 * v.1)) (c₀.symm x))) =
      ν (c₀ ((RootPairing.Equiv.coweightEquiv P P v.1)
        (c₀.symm (c₀ ((RootPairing.Equiv.coweightEquiv P P u.1) (c₀.symm x))))))
    rw [h, LinearEquiv.symm_apply_apply, LinearEquiv.mul_apply]

/-- A simple reflection acts in the inducing coordinates by the root and
coroot formula for the transported Cartan.

Blueprint: unitary_shimura.pseudospherical_compact_type_coefficients
-/
theorem originalComplexInducingParameterAction_reflection
    (α : a.root) (ν : A →ₗ[ℝ] ℂ) :
    let : MulAction (RootPairing.weylGroup P) (A →ₗ[ℝ] ℂ) :=
    originalComplexInducingParameterAction a c₀
    RootPairing.weylGroup.ofIdx P α • ν =
      ν - ν (c₀ (IsKilling.coroot α.1)) •
        (Algebra.linearMap ℝ ℂ).comp ((α.1 : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap) := by
  ext x
  change ν (c₀ ((RootPairing.Equiv.reflection P α).coweightEquiv P P (c₀.symm x))) = _
  rw [RootPairing.Equiv.reflection_coweightEquiv, RootPairing.coreflection_apply]
  change ν (c₀ (c₀.symm x - α.1 (c₀.symm x) • IsKilling.coroot α.1)) =
    ν x - ν (c₀ (IsKilling.coroot α.1)) * (α.1 (c₀.symm x) : ℂ)
  rw [map_sub, map_smul, map_sub, map_smul, LinearEquiv.apply_symm_apply, Complex.real_smul]
  ring

end ParameterAction

end Langlands.RealCoveringGroups
