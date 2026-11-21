import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedInducingProduct
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringExponentialFactors
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-! # Normalized inducing actions on a finite family of Levi factors -/

noncomputable section

open scoped TensorProduct PiTensorProduct

namespace Langlands.RealCoveringGroups

/-- The action of a product of groups on the indexed tensor product is
the tensor of the coordinate actions on pure tensors.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
def externalPiTensorProduct {ι : Type*} {G V : ι → Type*}
    [∀ i, Group (G i)] [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (δ : ∀ i, Representation ℂ (G i) (V i)) :
    Representation ℂ (∀ i, G i) (⨂[ℂ] i, V i) :=
  PiTensorProduct.mapMonoidHom.comp
    { toFun := fun g i ↦ δ i (g i)
      map_one' := funext fun i ↦ (δ i).map_one
      map_mul' := fun g h ↦ funext fun i ↦ (δ i).map_mul (g i) (h i) }

/-- The normalized product coefficient and the compact tensor agree
on the product Cartan when the retractions and restrictions agree
in every factor.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem normalizedInducingPiProduct_comp_cartan
    {ι : Type*} {B M K A V : ι → Type*}
    [∀ i, Group (B i)] [∀ i, Group (M i)] [∀ i, Group (K i)]
    [∀ i, AddCommGroup (A i)] [∀ i, Module ℝ (A i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (j : ∀ i, M i →* B i) (u : ∀ i, M i →* K i)
    (m : ∀ i, B i →* M i) (ℓ : ∀ i, B i →* Multiplicative (A i))
    (δ : ∀ i, Representation ℂ (M i) (V i))
    (μ : ∀ i, Representation ℂ (K i) (V i))
    (roots : ∀ i, Finset (A i →ₗ[ℝ] ℝ)) (ν : ∀ i, A i →ₗ[ℝ] ℂ)
    (hm : ∀ i, (m i).comp (j i) = MonoidHom.id (M i))
    (hℓ : ∀ i, (ℓ i).comp (j i) = 1)
    (hμ : ∀ i, (μ i).comp (u i) = δ i) :
    (externalPiTensorProduct (fun i ↦
      normalizedInducingRepresentation (m i) (ℓ i) (δ i) (roots i) (ν i))).comp
      (MonoidHom.piMap j) =
      (externalPiTensorProduct μ).comp (MonoidHom.piMap u) := by
  change externalPiTensorProduct (fun i ↦
    (normalizedInducingRepresentation (m i) (ℓ i) (δ i) (roots i) (ν i)).comp (j i)) =
      externalPiTensorProduct (fun i ↦ (μ i).comp (u i))
  congr 1
  funext i
  rw [normalizedInducingRepresentation_comp _ _ _ _ _ _ (hℓ i),
    hm i, MonoidHom.comp_id, hμ i]

/-- Injective commuting factor maps with independent ranges spanning the
target give a linear equivalence preserving the coordinatewise bracket.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem exists_factorLieLinearEquiv_of_independent_ranges
    {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℝ L]
    {L' : ι → Type*} [∀ i, LieRing (L' i)] [∀ i, LieAlgebra ℝ (L' i)]
    (f : ∀ i, L' i →ₗ⁅ℝ⁆ L) (hf : ∀ i, Function.Injective (f i))
    (hc : Pairwise fun i j ↦ ∀ X Y, ⁅f i X, f j Y⁆ = 0)
    (hind : iSupIndep fun i ↦ (f i).toLinearMap.range)
    (hsup : (⨆ i, (f i).toLinearMap.range) = ⊤) :
    ∃ e : (∀ i, L' i) ≃ₗ[ℝ] L,
      (∀ X, e X = ∑ i, f i (X i)) ∧
        ∀ X Y, ⁅e X, e Y⁆ = e (fun i ↦ ⁅X i, Y i⁆) := by
  classical
  let a : (∀ i, L' i) →ₗ[ℝ] L := ∑ i, (f i).toLinearMap.comp (LinearMap.proj i)
  have ha (X : ∀ i, L' i) : a X = ∑ i, f i (X i) := by
    simp only [a, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rfl
  have hb : Function.Bijective a :=
    (funext ha : (a : (∀ i, L' i) → L) = _).symm ▸
      bijective_sum_of_independent_ranges (fun i ↦ (f i).toLinearMap) hf hind hsup
  refine ⟨LinearEquiv.ofBijective a hb, ha, ?_⟩
  intro X Y
  change ⁅a X, a Y⁆ = a _
  rw [ha, ha, ha, lie_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_lie, Finset.sum_eq_single i]
  · exact ((f i).map_lie (X i) (Y i)).symm
  · intro j _ hji
    exact hc hji (X j) (Y i)
  · simp

/-- The adjoint trace on a Lie algebra is the sum of the adjoint traces
on a finite family of factors mapped onto it by a Lie algebra isomorphism.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem trace_ad_lieEquiv_pi
    {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℝ L]
    {L' : ι → Type*} [∀ i, LieRing (L' i)] [∀ i, LieAlgebra ℝ (L' i)]
    [∀ i, FiniteDimensional ℝ (L' i)]
    (e : (∀ i, L' i) ≃ₗ[ℝ] L)
    (hLie : ∀ X Y, ⁅e X, e Y⁆ = e (fun i ↦ ⁅X i, Y i⁆)) (X : ∀ i, L' i) :
    LinearMap.trace ℝ L (LieAlgebra.ad ℝ L (e X)) =
      ∑ i, LinearMap.trace ℝ (L' i) (LieAlgebra.ad ℝ (L' i) (X i)) := by
  classical
  let ad (i : ι) := LieAlgebra.ad ℝ (L' i) (X i)
  let D (i : ι) := (LinearMap.single ℝ L' i).comp ((ad i).comp (LinearMap.proj i))
  have hD (Y : ∀ i, L' i) : (∑ i, D i) Y = fun i ↦ ad i (Y i) := by
    simpa only [LinearMap.sum_apply, D, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearMap.single_apply] using Finset.univ_sum_single (fun i ↦ ad i (Y i))
  have hE : e.conj (∑ i, D i) = LieAlgebra.ad ℝ L (e X) := by
    apply LinearMap.ext
    intro Y
    obtain ⟨Z, rfl⟩ := e.surjective Y
    change e ((∑ i, D i) (e.symm (e Z))) = ⁅e X, e Z⁆
    rw [e.symm_apply_apply, hD, hLie]
    rfl
  rw [← hE, LinearMap.trace_conj', map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change LinearMap.trace ℝ (∀ i, L' i)
      ((LinearMap.single ℝ L' i).comp ((ad i).comp (LinearMap.proj i))) = _
  rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc, LinearMap.proj_comp_single_same,
    LinearMap.comp_id]

/-- The trace formula for a finite Borel product identifies the restriction
of the original positive-root sum to each of the factor Cartans.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem positiveRootSum_restrict_of_pi_logarithmic_traces
    {ι L A : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℝ L]
    [AddCommGroup A] [Module ℝ A]
    {L' A' : ι → Type*} [∀ i, LieRing (L' i)] [∀ i, LieAlgebra ℝ (L' i)]
    [∀ i, FiniteDimensional ℝ (L' i)]
    [∀ i, AddCommGroup (A' i)] [∀ i, Module ℝ (A' i)]
    (e : (∀ i, L' i) ≃ₗ[ℝ] L)
    (hLie : ∀ X Y, ⁅e X, e Y⁆ = e (fun i ↦ ⁅X i, Y i⁆))
    (l₀ : L →ₗ[ℝ] A) (l' : ∀ i, L' i →ₗ[ℝ] A' i)
    (d : ∀ i, A' i →ₗ[ℝ] A)
    (r : Finset (A →ₗ[ℝ] ℝ)) (r' : ∀ i, Finset (A' i →ₗ[ℝ] ℝ))
    (hlog : ∀ X, l₀ (e X) = ∑ i, d i (l' i (X i)))
    (hs : ∀ i, Function.Surjective (l' i))
    (htrace : ∀ X, (∑ α ∈ r, α) (l₀ X) = LinearMap.trace ℝ L (LieAlgebra.ad ℝ L X))
    (htrace' : ∀ i X, (∑ α ∈ r' i, α) (l' i X) =
      LinearMap.trace ℝ (L' i) (LieAlgebra.ad ℝ (L' i) X)) :
    ∀ i x, (∑ α ∈ r, α) (d i x) = (∑ α ∈ r' i, α) x := by
  classical
  intro i x
  obtain ⟨X, rfl⟩ := hs i x
  let Y : ∀ j, L' j := Pi.single i X
  have hY : l₀ (e Y) = d i (l' i X) := by
    rw [hlog, Finset.sum_eq_single i]
    · rw [show Y i = X from Pi.single_eq_same _ _]
    · intro j _ hji
      rw [show Y j = 0 from Pi.single_eq_of_ne hji _, map_zero, map_zero]
    · simp
  rw [← hY, htrace, trace_ad_lieEquiv_pi e hLie, htrace', Finset.sum_eq_single i]
  · rw [show Y i = X from Pi.single_eq_same _ _]
  · intro j _ hji
    rw [show Y j = 0 from Pi.single_eq_of_ne hji _, map_zero, map_zero]
  · simp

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
