import Mathlib.RepresentationTheory.Intertwining
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Basic

/-! # Tensoring equivariant maps after restriction -/

noncomputable section

open Representation
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

variable {k G G₁ G₂ X Y U V : Type*} [Field k] [Monoid G] [Monoid G₁] [Monoid G₂]
  [AddCommMonoid X] [Module k X] [AddCommMonoid Y] [Module k Y]
  [AddCommMonoid U] [Module k U] [AddCommMonoid V] [Module k V]
  {ρ₁ : Representation k G₁ X} {ρ₂ : Representation k G₂ Y}
  {σ₁ : Representation k G₁ U} {σ₂ : Representation k G₂ V}

/-- Restrict the two intertwiners along the given homomorphisms and
take their tensor product.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
def tensorIntertwiningMapComp (p : G →* G₁) (q : G →* G₂)
    (i : IntertwiningMap ρ₁ σ₁) (j : IntertwiningMap ρ₂ σ₂) :
    IntertwiningMap (tprod (ρ₁.comp p) (ρ₂.comp q)) (tprod (σ₁.comp p) (σ₂.comp q)) :=
  let i' : IntertwiningMap (ρ₁.comp p) (σ₁.comp p) := ⟨i.toLinearMap, fun g ↦ i.isIntertwining' (p g)⟩
  let j' : IntertwiningMap (ρ₂.comp q) (σ₂.comp q) := ⟨j.toLinearMap, fun g ↦ j.isIntertwining' (q g)⟩
  i'.tensor j'

@[simp]
theorem tensorIntertwiningMapComp_tmul (p : G →* G₁) (q : G →* G₂)
    (i : IntertwiningMap ρ₁ σ₁) (j : IntertwiningMap ρ₂ σ₂) (x : X) (y : Y) :
    tensorIntertwiningMapComp p q i j (x ⊗ₜ[k] y) = i x ⊗ₜ[k] j y :=
  TensorProduct.map_tmul i.toLinearMap j.toLinearMap x y

/-- The tensor of two injective intertwiners over a field remains
injective after restriction.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem tensorIntertwiningMapComp_injective (p : G →* G₁) (q : G →* G₂)
    (i : IntertwiningMap ρ₁ σ₁) (j : IntertwiningMap ρ₂ σ₂)
    (hi : Function.Injective i) (hj : Function.Injective j) :
    Function.Injective (tensorIntertwiningMapComp p q i j) := by
  let : AddCommGroup U := Module.addCommMonoidToAddCommGroup k
  let : AddCommGroup Y := Module.addCommMonoidToAddCommGroup k
  let : Module.Free k U := Module.Free.of_divisionRing k U
  let : Module.Free k Y := Module.Free.of_divisionRing k Y
  exact TensorProduct.map_injective_of_flat_flat i.toLinearMap j.toLinearMap hi hj

end Langlands.RealCoveringGroups
