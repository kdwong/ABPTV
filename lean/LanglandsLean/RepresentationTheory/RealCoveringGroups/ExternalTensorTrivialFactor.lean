import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Algebra.Module.Torsion.Free

/-! # Removal of a trivial irreducible factor of a tensor product -/

noncomputable section

open Representation
open scoped MonoidAlgebra TensorProduct

namespace Langlands.RealCoveringGroups

variable {k G G₁ G₂ X Y : Type*} [Field k] [Monoid G] [Monoid G₁] [Monoid G₂]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

set_option backward.isDefEq.respectTransparency false in
/-- An irreducible left factor that acts trivially may be removed
from the external tensor product restricted along two homomorphisms.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem exists_tensorEquiv_comp_of_trivial_left
    (p : G →* G₁) (q : G →* G₂) (ρ : Representation k G₁ X) (σ : Representation k G₂ Y)
    [Representation.IsIrreducible ρ] (hρ : ρ = 1) :
    Nonempty (Representation.Equiv (tprod (ρ.comp p) (σ.comp q)) (σ.comp q)) := by
  let : Nontrivial ρ.asModule := IsSimpleModule.nontrivial k[G₁] ρ.asModule
  obtain ⟨a, ha⟩ := exists_ne (0 : ρ.asModule)
  let x := ρ.asModuleEquiv a
  have hx : x ≠ 0 := fun h ↦ ha (ρ.asModuleEquiv.injective (h.trans (map_zero ρ.asModuleEquiv).symm))
  have hfix (g : G₁) (v : X) : ρ g v = v := by rw [hρ]; rfl
  let F : IntertwiningMap (Representation.trivial k G₁ k) ρ :=
    ⟨(LinearMap.id : k →ₗ[k] k).smulRight x, fun g ↦
      LinearMap.ext (fun a ↦ (hfix g (a • x)).symm)⟩
  have hF : F ≠ 0 := by
    intro h
    have h₁ := congrArg (fun f : IntertwiningMap (Representation.trivial k G₁ k) ρ ↦ f 1) h
    change (1 : k) • x = 0 at h₁
    exact hx (by simpa only [one_smul] using h₁)
  have hFi : Function.Injective F := smul_left_injective k hx
  have hFs : Function.Surjective F := (Representation.IsIrreducible.surjective_or_eq_zero F).resolve_right hF
  let e := (F.ofBijective ⟨hFi, hFs⟩).toLinearEquiv.symm
  let E := (TensorProduct.congr e (LinearEquiv.refl k Y)).trans (TensorProduct.lid k Y)
  have hE (u : X) (v : Y) : E (u ⊗ₜ[k] v) = e u • v := by
    simp only [E, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      TensorProduct.lid_tmul]
  refine ⟨Representation.Equiv.mk E (fun g ↦ ?_)⟩
  apply TensorProduct.ext'
  intro u v
  change E ((tprod (ρ.comp p) (σ.comp q)) g (u ⊗ₜ[k] v)) =
    σ (q g) (E (u ⊗ₜ[k] v))
  rw [Representation.tprod_apply, TensorProduct.map_tmul]
  change E (ρ (p g) u ⊗ₜ[k] σ (q g) v) = σ (q g) (E (u ⊗ₜ[k] v))
  rw [hfix, hE, hE, map_smul]

end Langlands.RealCoveringGroups
