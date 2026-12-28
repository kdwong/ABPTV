import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.PiTensorProductIrreducibility
import Mathlib.LinearAlgebra.PiTensorProduct.Generators

/-! # Separating a factor of the indexed external tensor product -/

noncomputable section

open scoped TensorProduct PiTensorProduct

namespace Langlands.RealCoveringGroups

/-- Separate a chosen factor of a group product. The other factor is
the product on the complement of the chosen index.

Blueprint: harish_chandra.external_tensor_actions, unitary_shimura.tensor_product_irreducibility
-/
def splitFactorProductGroupEquiv {ι : Type*} [DecidableEq ι]
    (G : ι → Type*) [∀ j, Group (G j)] (i : ι) :
    (∀ j, G j) ≃* ((∀ j : ({i}ᶜ : Set ι), G j) × G i) where
  toFun g := (fun j ↦ g j, g i)
  invFun x := Function.subtypeNeLift i x.1 x.2
  left_inv g := Function.subtypeNeLift_restriction g i
  right_inv := by
    rintro ⟨g, x⟩
    refine Prod.ext (funext fun j ↦ ?_) (Function.subtypeNeLift_self i g x)
    exact Function.subtypeNeLift_of_neq i g x j j.property
  map_mul' _ _ := rfl

/-- The indexed tensor action identifies with the external binary action
of any chosen factor and the tensor product on the complementary factors.

Blueprint: harish_chandra.external_tensor_actions, unitary_shimura.tensor_product_irreducibility
-/
def externalPiTensorProduct_splitFactorEquiv
    {ι : Type*} [DecidableEq ι] {G V : ι → Type*} [∀ j, Group (G j)]
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    (δ : ∀ j, Representation ℂ (G j) (V j)) (i : ι) :
    let p := (splitFactorProductGroupEquiv G i).toMonoidHom
    let G₀ := ∀ j : ({i}ᶜ : Set ι), G j
    let δ₀ := externalPiTensorProduct (fun j : ({i}ᶜ : Set ι) ↦ δ j)
    Representation.Equiv (externalPiTensorProduct δ)
      (Representation.tprod (δ₀.comp ((MonoidHom.fst G₀ (G i)).comp p))
        ((δ i).comp ((MonoidHom.snd G₀ (G i)).comp p))) := by
  intro p G₀ δ₀
  let e := PiTensorProduct.equivPiTensorComplSingletonTensor ℂ V i
  refine Representation.Equiv.mk e (fun g ↦ ?_)
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  change e (PiTensorProduct.map (fun j ↦ δ j (g j)) (PiTensorProduct.tprod ℂ x)) =
    (Representation.tprod (δ₀.comp ((MonoidHom.fst G₀ (G i)).comp p))
      ((δ i).comp ((MonoidHom.snd G₀ (G i)).comp p))) g (e (PiTensorProduct.tprod ℂ x))
  simp only [e, PiTensorProduct.map_tprod, PiTensorProduct.equivPiTensorComplSingletonTensor_tprod,
    Representation.tprod_apply, TensorProduct.map_tmul]
  change (PiTensorProduct.tprod ℂ (fun j : ({i}ᶜ : Set ι) ↦ δ j (g j) (x j))) ⊗ₜ[ℂ]
      δ i (g i) (x i) =
    (PiTensorProduct.map (fun j : ({i}ᶜ : Set ι) ↦ δ j (g j))
      (PiTensorProduct.tprod ℂ (fun j : ({i}ᶜ : Set ι) ↦ x j))) ⊗ₜ[ℂ] δ i (g i) (x i)
  rw [PiTensorProduct.map_tprod]

end Langlands.RealCoveringGroups
