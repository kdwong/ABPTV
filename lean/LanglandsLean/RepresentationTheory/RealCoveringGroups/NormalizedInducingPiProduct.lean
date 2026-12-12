import LanglandsLean.RepresentationTheory.RealCoveringGroups.PiTensorProductIrreducibility
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedPrincipalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringExponentialFactors
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-! # Normalized inducing actions on a finite family of Levi factors -/

noncomputable section

open scoped TensorProduct PiTensorProduct

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- Split Cartan intertwiners lift to the normalized inducing coefficient
for a finite family of factors. Their underlying linear maps are unchanged.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem exists_normalizedInducingRepresentation_piProduct_split_of_cartan_maps
    {ι B M A V : Type*} [Fintype ι] [Group B] [Group M]
    [AddCommGroup A] [Module ℝ A] [AddCommGroup V] [Module ℂ V]
    {B' M' A' V' : ι → Type*} [∀ i, Group (B' i)] [∀ i, Group (M' i)]
    [∀ i, AddCommGroup (A' i)] [∀ i, Module ℝ (A' i)]
    [∀ i, AddCommGroup (V' i)] [∀ i, Module ℂ (V' i)]
    (m : B →* M) (m' : ∀ i, B' i →* M' i)
    (ℓ : B →* Multiplicative A) (ℓ' : ∀ i, B' i →* Multiplicative (A' i))
    (δ : Representation ℂ M V) (δ' : ∀ i, Representation ℂ (M' i) (V' i))
    (r : Finset (A →ₗ[ℝ] ℝ)) (r' : ∀ i, Finset (A' i →ₗ[ℝ] ℝ))
    (ν : A →ₗ[ℝ] ℂ) (j : (∀ i, B' i) →* B) (q : (∀ i, M' i) →* M)
    (d : ∀ i, A' i →ₗ[ℝ] A)
    (hm : ∀ b, m (j b) = q (fun i ↦ m' i (b i)))
    (hℓ : ∀ b, (ℓ (j b)).toAdd = ∑ i, d i (ℓ' i (b i)).toAdd)
    (hr : ∀ i x, (∑ α ∈ r, α) (d i x) = (∑ α ∈ r' i, α) x)
    (u : (externalPiTensorProduct δ').IntertwiningMap (δ.comp q))
    (v : Representation.IntertwiningMap (δ.comp q) (externalPiTensorProduct δ'))
    (huv : Function.LeftInverse v u) :
    let σ := externalPiTensorProduct
      (fun i ↦ normalizedInducingRepresentation (m' i) (ℓ' i) (δ' i) (r' i) (ν.comp (d i)))
    let τ := (normalizedInducingRepresentation m ℓ δ r ν).comp j
    ∃ (U : σ.IntertwiningMap τ) (R : Representation.IntertwiningMap τ σ),
      U.toLinearMap = u.toLinearMap ∧ R.toLinearMap = v.toLinearMap ∧ Function.LeftInverse R U := by
  intro σ τ
  let ξ := ν + (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ r, α)
  let ξ' i := ν.comp (d i) +
    (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ r' i, α)
  have hξ (i) (x : A' i) : ξ (d i x) = ξ' i x := by
    simp only [ξ, ξ', LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, hr]
  let s (b : ∀ i, B' i) := Complex.exp (ξ (ℓ (j b)).toAdd)
  have hτ (b) (w : V) : τ b w = s b • (δ.comp q) (fun i ↦ m' i (b i)) w := by
    change s b • δ (m (j b)) w = _
    rw [hm]
    rfl
  have hσ (b) (w : ⨂[ℂ] i, V' i) :
      σ b w = s b • (externalPiTensorProduct δ') (fun i ↦ m' i (b i)) w := by
    have hE :
        σ b = s b • (externalPiTensorProduct δ') (fun i ↦ m' i (b i)) := by
      apply PiTensorProduct.ext
      apply MultilinearMap.ext
      intro x
      change PiTensorProduct.map (fun i ↦
        normalizedInducingRepresentation (m' i) (ℓ' i) (δ' i) (r' i) (ν.comp (d i)) (b i))
          (PiTensorProduct.tprod ℂ x) =
        s b • PiTensorProduct.map (fun i ↦ δ' i (m' i (b i))) (PiTensorProduct.tprod ℂ x)
      rw [PiTensorProduct.map_tprod, PiTensorProduct.map_tprod]
      change PiTensorProduct.tprod ℂ (fun i ↦
        Complex.exp (ξ' i (ℓ' i (b i)).toAdd) • δ' i (m' i (b i)) (x i)) =
        s b • PiTensorProduct.tprod ℂ (fun i ↦ δ' i (m' i (b i)) (x i))
      rw [(PiTensorProduct.tprod ℂ).map_smul_univ, ← Complex.exp_sum]
      have he : ξ (ℓ (j b)).toAdd = ∑ i, ξ' i (ℓ' i (b i)).toAdd := by
        rw [hℓ, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ hξ i _
      change _ = Complex.exp (ξ (ℓ (j b)).toAdd) • _
      rw [he]
    exact LinearMap.congr_fun hE _
  let U : σ.IntertwiningMap τ := ⟨u.toLinearMap, fun b ↦ by
    apply LinearMap.ext
    intro x
    change u (σ b x) = τ b (u x)
    rw [hσ, hτ, map_smul, u.isIntertwining]⟩
  let R : Representation.IntertwiningMap τ σ := ⟨v.toLinearMap, fun b ↦ by
    apply LinearMap.ext
    intro x
    change v (τ b x) = σ b (v x)
    rw [hτ, hσ, map_smul, v.isIntertwining]⟩
  exact ⟨U, R, rfl, rfl, huv⟩

end Langlands.RealCoveringGroups
