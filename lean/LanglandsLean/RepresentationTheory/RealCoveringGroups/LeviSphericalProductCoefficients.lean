import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedInducingPiProduct
import Mathlib.RingTheory.PiTensorProduct

/-! # Scalar coefficients of the spherical Levi product -/

noncomputable section

open scoped PiTensorProduct TensorProduct

namespace Langlands.RealCoveringGroups

/-- Multiplication of the tensor coordinates identifies the tensor of
the trivial scalar representations with the trivial scalar action.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
def externalPiTensorProduct_trivial_scalarEquiv
    {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ i, Group (G i)] :
    Representation.Equiv
      (externalPiTensorProduct (fun i ↦ Representation.trivial ℂ (G i) ℂ))
      (Representation.trivial ℂ (∀ i, G i) ℂ) := by
  let e := (PiTensorProduct.constantBaseRingEquiv ι ℂ).toLinearEquiv
  refine Representation.Equiv.mk e (fun g ↦ ?_)
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  change e (PiTensorProduct.map (fun i ↦ Representation.trivial ℂ (G i) ℂ (g i))
    (PiTensorProduct.tprod ℂ x)) = e (PiTensorProduct.tprod ℂ x)
  rw [PiTensorProduct.map_tprod]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The scalar normalized inducing action of the Levi pulls back to
the tensor of the scalar normalized inducing actions of its factors.
The underlying linear equivalence is multiplication of the tensor
coordinates, as for the compact trivial types.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem exists_sphericalLeviProduct_inducing_scalarEquiv
    {ι B M A : Type*} [Fintype ι] [Group B] [Group M]
    [AddCommGroup A] [Module ℝ A]
    {B' M' A' : ι → Type*} [∀ i, Group (B' i)] [∀ i, Group (M' i)]
    [∀ i, AddCommGroup (A' i)] [∀ i, Module ℝ (A' i)]
    (m : B →* M) (m' : ∀ i, B' i →* M' i)
    (ℓ : B →* Multiplicative A) (ℓ' : ∀ i, B' i →* Multiplicative (A' i))
    (r : Finset (A →ₗ[ℝ] ℝ)) (r' : ∀ i, Finset (A' i →ₗ[ℝ] ℝ))
    (ν : A →ₗ[ℝ] ℂ) (j : (∀ i, B' i) →* B) (q : (∀ i, M' i) →* M)
    (d : ∀ i, A' i →ₗ[ℝ] A)
    (hm : ∀ b, m (j b) = q (fun i ↦ m' i (b i)))
    (hℓ : ∀ b, (ℓ (j b)).toAdd = ∑ i, d i (ℓ' i (b i)).toAdd)
    (hr : ∀ i x, (∑ α ∈ r, α) (d i x) = (∑ α ∈ r' i, α) x) :
    let σ := externalPiTensorProduct (fun i ↦ normalizedInducingRepresentation (m' i) (ℓ' i)
      (Representation.trivial ℂ (M' i) ℂ) (r' i) (ν.comp (d i)))
    let τ := (normalizedInducingRepresentation m ℓ (Representation.trivial ℂ M ℂ) r ν).comp j
    ∃ e : Representation.Equiv σ τ,
      e.toLinearEquiv = (PiTensorProduct.constantBaseRingEquiv ι ℂ).toLinearEquiv := by
  intro σ τ
  let δ := Representation.trivial ℂ M ℂ
  let δ' (i : ι) := Representation.trivial ℂ (M' i) ℂ
  let e : Representation.Equiv (externalPiTensorProduct δ') (δ.comp q) :=
    externalPiTensorProduct_trivial_scalarEquiv
  obtain ⟨u, _, hu, _, _⟩ := exists_normalizedInducingRepresentation_piProduct_split_of_cartan_maps
    m m' ℓ ℓ' δ δ' r r' ν j q d hm hℓ hr e.toIntertwiningMap e.symm.toIntertwiningMap
    e.symm_apply_apply
  refine ⟨Representation.Equiv.mk e.toLinearEquiv (fun b ↦ ?_), rfl⟩
  change e.toIntertwiningMap.toLinearMap.comp (σ b) =
    (τ b).comp e.toIntertwiningMap.toLinearMap
  rw [← hu]
  exact u.isIntertwining' b

end Langlands.RealCoveringGroups
