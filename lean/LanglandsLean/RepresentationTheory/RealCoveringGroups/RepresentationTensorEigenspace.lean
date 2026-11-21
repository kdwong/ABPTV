import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorIntertwining
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RepresentationTheory.Subrepresentation

/-! Tensor products and invariant eigenspaces. -/

noncomputable section

open Module Representation
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

variable {k G X Y : Type*} [Field k] [Monoid G]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {α : Representation k G X} {β : Representation k G Y}

/-- The inclusion of a subrepresentation is an intertwining map. -/
private def subrepresentationInclusion {Z : Type*} [AddCommMonoid Z] [Module k Z]
    {ρ : Representation k G Z} (S : Subrepresentation ρ) :
    IntertwiningMap S.toRepresentation ρ :=
  ⟨S.toSubmodule.subtype, fun _ ↦ rfl⟩

private theorem exact_submoduleSubtype_of_eq_eigenspace {Z : Type*}
    [AddCommGroup Z] [Module k Z] (S : Submodule k Z) (F : Module.End k Z) (a : k)
    (h : S = F.eigenspace a) :
    Function.Exact S.subtype (F - a • (LinearMap.id : Module.End k Z)) := by
  apply LinearMap.exact_iff.mpr
  ext x
  simp only [Submodule.range_subtype, h, Module.End.mem_eigenspace_iff,
    LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]

private def eigenspaceTensorEquivOfExact {U Z : Type*}
    [AddCommMonoid U] [Module k U] [AddCommGroup Z] [Module k Z]
    {π : Representation k G U} {τ : Representation k G Z}
    (S : Subrepresentation τ) (T : Module.End k Z) (a : k)
    (hS : S.toSubmodule = T.eigenspace a)
    (i : IntertwiningMap π τ) (hi : Function.Injective i)
    (he : Function.Exact i.toLinearMap (T - a • (LinearMap.id : Module.End k Z))) :
    π.Equiv S.toRepresentation := by
  have hm (x : U) : i x ∈ S.toSubmodule := by
    rw [hS, Module.End.mem_eigenspace_iff]
    have hx := (he (i x)).mpr ⟨x, rfl⟩
    simpa only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] using hx
  let j : IntertwiningMap π S.toRepresentation :=
    ⟨i.toLinearMap.codRestrict _ hm,
      fun g ↦ LinearMap.ext fun x ↦ Subtype.ext (i.isIntertwining π τ g x)⟩
  refine j.ofBijective ⟨fun x y h ↦ hi (congrArg Subtype.val h), ?_⟩
  intro y
  set z : Z := y.val
  have hy : z ∈ S.toSubmodule := y.property
  rw [hS, Module.End.mem_eigenspace_iff] at hy
  have hy₀ : (T - a • (LinearMap.id : Module.End k Z)) z = 0 := by
    simpa only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] using hy
  obtain ⟨x, hx⟩ := (he z).mp hy₀
  exact ⟨x, Subtype.ext hx⟩

set_option backward.isDefEq.respectTransparency false in
/-- The eigenspace of the operator on the second tensor factor is
equivariantly the tensor product with the eigenspace on that factor. -/
def representationTensorRightEigenspaceEquiv
    (B : Subrepresentation β) (S : Subrepresentation (α.tprod β))
    (F : Module.End k Y) (a : k) (hB : B.toSubmodule = F.eigenspace a)
    (hS : S.toSubmodule = Module.End.eigenspace
      (TensorProduct.map (LinearMap.id : Module.End k X) F) a) :
    Representation.Equiv (α.tprod B.toRepresentation) S.toRepresentation := by
  let i := (Representation.Equiv.refl α).toIntertwiningMap.tensor (subrepresentationInclusion B)
  let : Module.Free k X := Module.Free.of_divisionRing k X
  have hi : Function.Injective i :=
    Module.Flat.lTensor_preserves_injective_linearMap B.toSubmodule.subtype Subtype.val_injective
  refine eigenspaceTensorEquivOfExact S _ a hS i hi ?_
  change Function.Exact (B.toSubmodule.subtype.lTensor X)
    (F.lTensor X - a • (LinearMap.id : Module.End k (X ⊗[k] Y)))
  have he := Module.Flat.lTensor_exact X (exact_submoduleSubtype_of_eq_eigenspace _ F a hB)
  simpa only [LinearMap.lTensor_sub, LinearMap.lTensor_smul, LinearMap.lTensor_id] using he

set_option backward.isDefEq.respectTransparency false in
/-- The corresponding identification for the operator on the first tensor factor. -/
def representationTensorLeftEigenspaceEquiv
    (A : Subrepresentation α) (S : Subrepresentation (α.tprod β))
    (F : Module.End k X) (a : k) (hA : A.toSubmodule = F.eigenspace a)
    (hS : S.toSubmodule = Module.End.eigenspace
      (TensorProduct.map F (LinearMap.id : Module.End k Y)) a) :
    Representation.Equiv (A.toRepresentation.tprod β) S.toRepresentation := by
  let i := (subrepresentationInclusion A).tensor (Representation.Equiv.refl β).toIntertwiningMap
  let : Module.Free k Y := Module.Free.of_divisionRing k Y
  have hi : Function.Injective i :=
    Module.Flat.rTensor_preserves_injective_linearMap A.toSubmodule.subtype Subtype.val_injective
  refine eigenspaceTensorEquivOfExact S _ a hS i hi ?_
  change Function.Exact (A.toSubmodule.subtype.rTensor Y)
    (F.rTensor Y - a • (LinearMap.id : Module.End k (X ⊗[k] Y)))
  have he := Module.Flat.rTensor_exact Y (exact_submoduleSubtype_of_eq_eigenspace _ F a hA)
  simpa only [LinearMap.rTensor_sub, LinearMap.rTensor_smul, LinearMap.rTensor_id] using he

end Langlands.RealCoveringGroups
