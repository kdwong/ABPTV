import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedSubquotientOrbit
import TauCeti.LinearAlgebra.RootSystem.SimpleReflections
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSimpleRootParameterCoordinates
import Mathlib.LinearAlgebra.RootSystem.WeylGroup

/-!
# Weyl action on the original complex inducing parameters

The action is the transpose of the coweight action in the given Cartan
coordinates. A regular Cartan element selects a base of simple roots,
whose reflections generate the full Weyl group.
-/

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

Blueprint: unitary_shimura.pseudospherical_compact_type_coefficients
-/
@[instance_reducible]
def originalComplexInducingParameterAction :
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

variable {K U g : Type*} [Group K] [AddCommGroup U] [Module ℂ U]
  [LieRing g] [LieAlgebra ℂ g] {μ : Representation ℂ K U}
  (V : (A →ₗ[ℝ] ℂ) → Type*) [∀ q, AddCommGroup (V q)] [∀ q, Module ℂ (V q)]
  (ρ : ∀ q, Representation ℂ K (V q)) (d : ∀ q, g →ₗ⁅ℂ⁆ Module.End ℂ (V q))

/-- The simple reflections in the positive roots specified by a regular
Cartan element suffice for comparison at every Weyl translate.

Blueprint: unitary_shimura.pseudospherical_compact_type_coefficients
-/
theorem jointCompactTypeSubquotientsEquivalent_of_simple_reflections
    (H : a) (hreg : ∀ i : a.root, i.1 H ≠ 0)
    (hJ : ∀ q, HasDistinguishedJointTypeSubquotient μ (ρ q) (d q))
    (hSimple : ∀ i : a.root,
      IsAddIndecomposable (fun j : a.root ↦ (j.1 : a →ₗ[ℝ] ℝ)) {j : a.root | 0 < j.1 H} i →
      ∀ q : A →ₗ[ℝ] ℂ,
        let q' := q - q (c₀ (IsKilling.coroot i.1)) •
          (Algebra.linearMap ℝ ℂ).comp ((i.1 : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap)
        JointCompactTypeSubquotientsEquivalent μ (ρ q) (d q) (ρ q') (d q'))
    (w : RootPairing.weylGroup P) (q : A →ₗ[ℝ] ℂ) :
    let : MulAction (RootPairing.weylGroup P) (A →ₗ[ℝ] ℂ) :=
    originalComplexInducingParameterAction a c₀
    JointCompactTypeSubquotientsEquivalent μ (ρ q) (d q) (ρ (w • q)) (d (w • q)) := by
  classical
  let : MulAction (RootPairing.weylGroup P) (A →ₗ[ℝ] ℂ) :=
    originalComplexInducingParameterAction a c₀
  let f : Module.Dual ℝ (Module.Dual ℝ a) := Module.Dual.eval ℝ a H
  obtain ⟨b, hb, _⟩ := exists_rootBase_of_regular_real_functional P f hreg
  let S := Set.range fun i : b.support ↦ RootPairing.weylGroup.ofIdx P i.1
  have hw : w ∈ Subgroup.closure S := by
    change w ∈ Subgroup.closure (Set.range fun i : b.support ↦ RootPairing.weylGroup.ofIdx P i.1)
    rw [← TauCeti.weylGroup_eq_closure_simple P b]
    exact Subgroup.mem_top w
  apply jointCompactTypeSubquotientsEquivalent_of_mem_closure V ρ d hJ S ?_ hw q
  rintro _ ⟨i, rfl⟩ z
  have hiBase : i.1 ∈ IsAddIndecomposable.baseOf (RootPairing.root P) f.toAddMonoidHom := by
    rw [← hb]
    exact i.2
  have hi : IsAddIndecomposable (fun j : a.root ↦ (j.1 : a →ₗ[ℝ] ℝ))
      {j : a.root | 0 < j.1 H} i.1 := hiBase
  let Cmp (ξ : A →ₗ[ℝ] ℂ) :=
    JointCompactTypeSubquotientsEquivalent μ (ρ z) (d z) (ρ ξ) (d ξ)
  change Cmp (RootPairing.weylGroup.ofIdx P i.1 • z)
  rw [originalComplexInducingParameterAction_reflection]
  exact hSimple i.1 hi z

end ParameterAction

end Langlands.RealCoveringGroups
