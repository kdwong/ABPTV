import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedPrincipalSeries
import Mathlib.Algebra.Lie.Prod
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.LinearAlgebra.Trace
import LieGroups.LieHomomorphismGraph

/-! # Normalized inducing actions on a product of inducing subgroups -/

noncomputable section

open scoped TensorProduct ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance normalizedInducingProductRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local notation:70 ρ " ⊠ " π => Representation.tprod
  (MonoidHom.comp ρ (MonoidHom.fst _ _)) (MonoidHom.comp π (MonoidHom.snd _ _))

section Product

variable {B B₁ B₂ M M₁ M₂ A A₁ A₂ V V₁ V₂ : Type*}
  [Group B] [Group B₁] [Group B₂] [Group M] [Group M₁] [Group M₂]
  [AddCommGroup A] [Module ℝ A] [AddCommGroup A₁] [Module ℝ A₁]
  [AddCommGroup A₂] [Module ℝ A₂]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂]

/-- A finite Cartan intertwiner remains an intertwiner after normalization
when the split logarithms add and the normalized parameters restrict to
those of the two factors.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem normalizedInducingRepresentation_product_intertwines
    (m : B →* M) (m₁ : B₁ →* M₁) (m₂ : B₂ →* M₂)
    (ℓ : B →* Multiplicative A) (ℓ₁ : B₁ →* Multiplicative A₁)
    (ℓ₂ : B₂ →* Multiplicative A₂)
    (δ : Representation ℂ M V) (δ₁ : Representation ℂ M₁ V₁) (δ₂ : Representation ℂ M₂ V₂)
    (r : Finset (A →ₗ[ℝ] ℝ)) (r₁ : Finset (A₁ →ₗ[ℝ] ℝ)) (r₂ : Finset (A₂ →ₗ[ℝ] ℝ))
    (ν : A →ₗ[ℝ] ℂ) (ν₁ : A₁ →ₗ[ℝ] ℂ) (ν₂ : A₂ →ₗ[ℝ] ℂ)
    (j : B₁ × B₂ →* B) (d₁ : A₁ →ₗ[ℝ] A) (d₂ : A₂ →ₗ[ℝ] A)
    (hℓ : ∀ b, (ℓ (j b)).toAdd = d₁ (ℓ₁ b.1).toAdd + d₂ (ℓ₂ b.2).toAdd)
    (T : ((δ₁.comp m₁) ⊠ (δ₂.comp m₂)).IntertwiningMap (δ.comp (m.comp j))) :
    let ξ₀ := ν + (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ r, α)
    let ξ₁ := ν₁ + (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ r₁, α)
    let ξ₂ := ν₂ + (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ r₂, α)
    ξ₀.comp d₁ = ξ₁ → ξ₀.comp d₂ = ξ₂ →
    ∀ b v, T (((normalizedInducingRepresentation m₁ ℓ₁ δ₁ r₁ ν₁) ⊠
      (normalizedInducingRepresentation m₂ ℓ₂ δ₂ r₂ ν₂)) b v) =
        normalizedInducingRepresentation m ℓ δ r ν (j b) (T v) := by
  intro ξ₀ ξ₁ ξ₂ h₁ h₂ b
  have he : ξ₀ (ℓ (j b)).toAdd = ξ₁ (ℓ₁ b.1).toAdd + ξ₂ (ℓ₂ b.2).toAdd := by
    rw [hℓ, map_add]
    exact congrArg₂ (· + ·) (LinearMap.congr_fun h₁ _) (LinearMap.congr_fun h₂ _)
  intro v
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw]
  | tmul v w =>
    have hT := T.isIntertwining _ _ b (v ⊗ₜ[ℂ] w)
    change T (δ₁ (m₁ b.1) v ⊗ₜ[ℂ] δ₂ (m₂ b.2) w) = δ (m (j b)) (T (v ⊗ₜ[ℂ] w)) at hT
    change T ((Complex.exp (ξ₁ (ℓ₁ b.1).toAdd) • δ₁ (m₁ b.1) v) ⊗ₜ[ℂ]
      (Complex.exp (ξ₂ (ℓ₂ b.2).toAdd) • δ₂ (m₂ b.2) w)) =
      Complex.exp (ξ₀ (ℓ (j b)).toAdd) • δ (m (j b)) (T (v ⊗ₜ[ℂ] w))
    rw [TensorProduct.smul_tmul_smul, map_smul, hT, he, Complex.exp_add]

/-- Under a Lie algebra isomorphism from a product, the adjoint trace
is the sum of the respective adjoint traces.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem trace_ad_lieEquiv_prod
    {L L₁ L₂ : Type*} [LieRing L] [LieAlgebra ℝ L]
    [LieRing L₁] [LieAlgebra ℝ L₁] [LieRing L₂] [LieAlgebra ℝ L₂]
    [FiniteDimensional ℝ L₁] [FiniteDimensional ℝ L₂]
    (e : (L₁ × L₂) ≃ₗ⁅ℝ⁆ L) (X : L₁ × L₂) :
    LinearMap.trace ℝ L (LieAlgebra.ad ℝ L (e X)) =
      LinearMap.trace ℝ L₁ (LieAlgebra.ad ℝ L₁ X.1) +
        LinearMap.trace ℝ L₂ (LieAlgebra.ad ℝ L₂ X.2) := by
  let D := LinearMap.prodMap (LieAlgebra.ad ℝ L₁ X.1) (LieAlgebra.ad ℝ L₂ X.2)
  have hD : e.toLinearEquiv.conj D = LieAlgebra.ad ℝ L (e X) := by
    ext y
    obtain ⟨z, rfl⟩ := e.surjective y
    change e (D (e.symm (e z))) = ⁅e X, e z⁆
    rw [e.symm_apply_apply, ← e.map_lie]
    rfl
  rw [← hD, LinearMap.trace_conj']
  exact LinearMap.trace_prodMap' _ _

/-- The Borel adjoint trace identities give the two normalization
identities for a product of factor inducing representations.
The logarithm differential on each factor is surjective onto its Cartan.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem normalizedInducingRepresentation_product_intertwines_of_logarithmic_traces
    {L L₁ L₂ : Type*} [LieRing L] [LieAlgebra ℝ L]
    [LieRing L₁] [LieAlgebra ℝ L₁] [LieRing L₂] [LieAlgebra ℝ L₂]
    [FiniteDimensional ℝ L₁] [FiniteDimensional ℝ L₂]
    (m : B →* M) (m₁ : B₁ →* M₁) (m₂ : B₂ →* M₂)
    (ℓ : B →* Multiplicative A) (ℓ₁ : B₁ →* Multiplicative A₁)
    (ℓ₂ : B₂ →* Multiplicative A₂)
    (δ : Representation ℂ M V) (δ₁ : Representation ℂ M₁ V₁) (δ₂ : Representation ℂ M₂ V₂)
    (r : Finset (A →ₗ[ℝ] ℝ)) (r₁ : Finset (A₁ →ₗ[ℝ] ℝ)) (r₂ : Finset (A₂ →ₗ[ℝ] ℝ))
    (ν : A →ₗ[ℝ] ℂ) (j : B₁ × B₂ →* B)
    (d₁ : A₁ →ₗ[ℝ] A) (d₂ : A₂ →ₗ[ℝ] A)
    (D : L →ₗ[ℝ] A) (D₁ : L₁ →ₗ[ℝ] A₁) (D₂ : L₂ →ₗ[ℝ] A₂)
    (e : (L₁ × L₂) ≃ₗ⁅ℝ⁆ L)
    (he : ∀ X : L₁ × L₂, D (e X) = d₁ (D₁ X.1) + d₂ (D₂ X.2))
    (hD₁ : Function.Surjective D₁) (hD₂ : Function.Surjective D₂)
    (htrace : ∀ X, (∑ α ∈ r, α) (D X) = LinearMap.trace ℝ L (LieAlgebra.ad ℝ L X))
    (htrace₁ : ∀ X, (∑ α ∈ r₁, α) (D₁ X) = LinearMap.trace ℝ L₁ (LieAlgebra.ad ℝ L₁ X))
    (htrace₂ : ∀ X, (∑ α ∈ r₂, α) (D₂ X) = LinearMap.trace ℝ L₂ (LieAlgebra.ad ℝ L₂ X))
    (hℓ : ∀ b, (ℓ (j b)).toAdd = d₁ (ℓ₁ b.1).toAdd + d₂ (ℓ₂ b.2).toAdd)
    (T : ((δ₁.comp m₁) ⊠ (δ₂.comp m₂)).IntertwiningMap (δ.comp (m.comp j))) :
    ∀ b v, T (((normalizedInducingRepresentation m₁ ℓ₁ δ₁ r₁ (ν.comp d₁)) ⊠
      (normalizedInducingRepresentation m₂ ℓ₂ δ₂ r₂ (ν.comp d₂))) b v) =
        normalizedInducingRepresentation m ℓ δ r ν (j b) (T v) := by
  have hs (X : L₁ × L₂) :
      (∑ α ∈ r, α) (d₁ (D₁ X.1) + d₂ (D₂ X.2)) =
        (∑ α ∈ r₁, α) (D₁ X.1) + (∑ α ∈ r₂, α) (D₂ X.2) := by
    rw [← he, htrace, trace_ad_lieEquiv_prod, ← htrace₁, ← htrace₂]
  have h₁ (Y : A₁) : (∑ α ∈ r, α) (d₁ Y) = (∑ α ∈ r₁, α) Y := by
    obtain ⟨X, rfl⟩ := hD₁ Y
    simpa only [map_zero, add_zero] using hs (X, 0)
  have h₂ (Y : A₂) : (∑ α ∈ r, α) (d₂ Y) = (∑ α ∈ r₂, α) Y := by
    obtain ⟨X, rfl⟩ := hD₂ Y
    simpa only [map_zero, zero_add] using hs (0, X)
  apply normalizedInducingRepresentation_product_intertwines m m₁ m₂ ℓ ℓ₁ ℓ₂
    δ δ₁ δ₂ r r₁ r₂ ν (ν.comp d₁) (ν.comp d₂) j d₁ d₂ hℓ T
  · ext Y
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, h₁]
  · ext Y
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, h₂]

end Product

set_option backward.isDefEq.respectTransparency false in
/-- Split maps of the finite Cartan action give split maps of the
normalized product inducing action in the prescribed coordinates.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem exists_normalizedInducingRepresentation_product_split_of_cartan_maps
    {B B₁ B₂ M M₁ M₂ A A₁ A₂ V V₁ V₂ : Type*}
    [Group B] [Group B₁] [Group B₂] [Group M] [Group M₁] [Group M₂]
    [AddCommGroup A] [Module ℝ A] [AddCommGroup A₁] [Module ℝ A₁]
    [AddCommGroup A₂] [Module ℝ A₂]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂]
    (m : B →* M) (m₁ : B₁ →* M₁) (m₂ : B₂ →* M₂)
    (ℓ : B →* Multiplicative A) (ℓ₁ : B₁ →* Multiplicative A₁) (ℓ₂ : B₂ →* Multiplicative A₂)
    (δ : Representation ℂ M V) (δ₁ : Representation ℂ M₁ V₁) (δ₂ : Representation ℂ M₂ V₂)
    (r : Finset (A →ₗ[ℝ] ℝ)) (r₁ : Finset (A₁ →ₗ[ℝ] ℝ)) (r₂ : Finset (A₂ →ₗ[ℝ] ℝ))
    (ν : A →ₗ[ℝ] ℂ) (j : B₁ × B₂ →* B) (q : M₁ × M₂ →* M)
    (d₁ : A₁ →ₗ[ℝ] A) (d₂ : A₂ →ₗ[ℝ] A)
    (hm : m.comp j = q.comp (m₁.prodMap m₂))
    (hℓ : ∀ b, (ℓ (j b)).toAdd = d₁ (ℓ₁ b.1).toAdd + d₂ (ℓ₂ b.2).toAdd)
    (hr₁ : ∀ x, (∑ α ∈ r, α) (d₁ x) = (∑ α ∈ r₁, α) x)
    (hr₂ : ∀ x, (∑ α ∈ r, α) (d₂ x) = (∑ α ∈ r₂, α) x)
    (u : (δ₁ ⊠ δ₂).IntertwiningMap (δ.comp q))
    (v : Representation.IntertwiningMap (δ.comp q) (δ₁ ⊠ δ₂))
    (huv : Function.LeftInverse v u) :
    let σ := (normalizedInducingRepresentation m₁ ℓ₁ δ₁ r₁ (ν.comp d₁)) ⊠
      (normalizedInducingRepresentation m₂ ℓ₂ δ₂ r₂ (ν.comp d₂))
    let τ : Representation ℂ (B₁ × B₂) V := (normalizedInducingRepresentation m ℓ δ r ν).comp j
    ∃ (U : σ.IntertwiningMap τ) (V' : τ.IntertwiningMap σ),
      U.toLinearMap = u.toLinearMap ∧ V'.toLinearMap = v.toLinearMap ∧ Function.LeftInverse V' U := by
  intro σ τ
  let ξ := ν + (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ r, α)
  let ξ₁ := ν.comp d₁ + (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ r₁, α)
  let ξ₂ := ν.comp d₂ + (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ r₂, α)
  have h₁ (x : A₁) : ξ (d₁ x) = ξ₁ x := by
    simp only [ξ, ξ₁, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, hr₁]
  have h₂ (x : A₂) : ξ (d₂ x) = ξ₂ x := by
    simp only [ξ, ξ₂, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, hr₂]
  let s (b : B₁ × B₂) := Complex.exp (ξ (ℓ (j b)).toAdd)
  have hτ (b : B₁ × B₂) (x : V) :
      τ b x = s b • (δ.comp q) (m₁ b.1, m₂ b.2) x := by
    change s b • δ (m (j b)) x = _
    rw [show m (j b) = q (m₁ b.1, m₂ b.2) from DFunLike.congr_fun hm b]
    rfl
  have hσ (b : B₁ × B₂) (x : V₁ ⊗[ℂ] V₂) :
      σ b x = s b • (δ₁ ⊠ δ₂) (m₁ b.1, m₂ b.2) x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, smul_add]
    | tmul x y =>
      change (Complex.exp (ξ₁ (ℓ₁ b.1).toAdd) • δ₁ (m₁ b.1) x) ⊗ₜ[ℂ]
          (Complex.exp (ξ₂ (ℓ₂ b.2).toAdd) • δ₂ (m₂ b.2) y) =
        s b • (δ₁ (m₁ b.1) x ⊗ₜ[ℂ] δ₂ (m₂ b.2) y)
      rw [TensorProduct.smul_tmul_smul, ← Complex.exp_add]
      have he : ξ (ℓ (j b)).toAdd = ξ₁ (ℓ₁ b.1).toAdd + ξ₂ (ℓ₂ b.2).toAdd := by
        rw [hℓ, map_add, h₁, h₂]
      change _ = Complex.exp (ξ (ℓ (j b)).toAdd) • _
      rw [he]
  let U : σ.IntertwiningMap τ := ⟨u.toLinearMap, fun b ↦ by
    apply LinearMap.ext
    intro x
    change u (σ b x) = τ b (u x)
    rw [hσ, hτ, map_smul, u.isIntertwining]⟩
  let V' : τ.IntertwiningMap σ := ⟨v.toLinearMap, fun b ↦ by
    apply LinearMap.ext
    intro x
    change v (τ b x) = σ b (v x)
    rw [hτ, hσ, map_smul, v.isIntertwining]⟩
  exact ⟨U, V', rfl, rfl, huv⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Multiplication with bijective differential identifies the normalized
inducing action with the tensor of the two factor actions under the
logarithm, adjoint trace, and finite Cartan comparisons.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem normalizedInducingRepresentation_noncommCoprod_intertwines_of_logarithmic_traces
    {B B₁ B₂ M M₁ M₂ A A₁ A₂ V V₁ V₂ E E₁ E₂ : Type*}
    [Group B] [Group B₁] [Group B₂] [Group M] [Group M₁] [Group M₂]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [TopologicalSpace B] [ChartedSpace E B] [LieGroup 𝓘(ℝ, E) ∞ B]
    [TopologicalSpace B₁] [ChartedSpace E₁ B₁] [LieGroup 𝓘(ℝ, E₁) ∞ B₁]
    [TopologicalSpace B₂] [ChartedSpace E₂ B₂] [LieGroup 𝓘(ℝ, E₂) ∞ B₂]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup A₁] [NormedSpace ℝ A₁]
    [NormedAddCommGroup A₂] [NormedSpace ℝ A₂]
    (p₁ : B₁ →* B) (p₂ : B₂ →* B) (hc : ∀ x y, Commute (p₁ x) (p₂ y))
    (hp₁ : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E) ∞ p₁)
    (hp₂ : ContMDiff 𝓘(ℝ, E₂) 𝓘(ℝ, E) ∞ p₂)
    (m : B →* M) (m₁ : B₁ →* M₁) (m₂ : B₂ →* M₂)
    (ℓ : B →* Multiplicative A) (ℓ₁ : B₁ →* Multiplicative A₁)
    (ℓ₂ : B₂ →* Multiplicative A₂)
    (hℓ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, A) ∞ (fun b ↦ (ℓ b).toAdd))
    (hℓ₁ : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, A₁) ∞ (fun b ↦ (ℓ₁ b).toAdd))
    (hℓ₂ : ContMDiff 𝓘(ℝ, E₂) 𝓘(ℝ, A₂) ∞ (fun b ↦ (ℓ₂ b).toAdd))
    (d₁ : A₁ →L[ℝ] A) (d₂ : A₂ →L[ℝ] A)
    (hlog₁ : ∀ b, (ℓ (p₁ b)).toAdd = d₁ (ℓ₁ b).toAdd)
    (hlog₂ : ∀ b, (ℓ (p₂ b)).toAdd = d₂ (ℓ₂ b).toAdd)
    (δ : Representation ℂ M V) (δ₁ : Representation ℂ M₁ V₁) (δ₂ : Representation ℂ M₂ V₂)
    (r : Finset (A →ₗ[ℝ] ℝ)) (r₁ : Finset (A₁ →ₗ[ℝ] ℝ)) (r₂ : Finset (A₂ →ₗ[ℝ] ℝ))
    (ν : A →ₗ[ℝ] ℂ) :
    let I := 𝓘(ℝ, E)
    let I₁ := 𝓘(ℝ, E₁)
    let I₂ := 𝓘(ℝ, E₂)
    let L := GroupLieAlgebra I B
    let L₁ := GroupLieAlgebra I₁ B₁
    let L₂ := GroupLieAlgebra I₂ B₂
    let j := p₁.noncommCoprod p₂ hc
    let D := mfderiv I 𝓘(ℝ, A) (fun b ↦ (ℓ b).toAdd) 1
    let D₁ := mfderiv I₁ 𝓘(ℝ, A₁) (fun b ↦ (ℓ₁ b).toAdd) 1
    let D₂ := mfderiv I₂ 𝓘(ℝ, A₂) (fun b ↦ (ℓ₂ b).toAdd) 1
    Function.Bijective (LieGroups.homLieDifferential (I := I₁.prod I₂) (J := I) j) →
    Function.Surjective D₁ → Function.Surjective D₂ →
    (∀ X : L, (∑ α ∈ r, α) (D X) = LinearMap.trace ℝ L (LieAlgebra.ad ℝ L X)) →
    (∀ X : L₁, (∑ α ∈ r₁, α) (D₁ X) = LinearMap.trace ℝ L₁ (LieAlgebra.ad ℝ L₁ X)) →
    (∀ X : L₂, (∑ α ∈ r₂, α) (D₂ X) = LinearMap.trace ℝ L₂ (LieAlgebra.ad ℝ L₂ X)) →
    ∀ (T : ((δ₁.comp m₁) ⊠ (δ₂.comp m₂)).IntertwiningMap (δ.comp (m.comp j))) b v,
      T (((normalizedInducingRepresentation m₁ ℓ₁ δ₁ r₁ (ν.comp d₁.toLinearMap)) ⊠
        (normalizedInducingRepresentation m₂ ℓ₂ δ₂ r₂ (ν.comp d₂.toLinearMap))) b v) =
          normalizedInducingRepresentation m ℓ δ r ν (j b) (T v) := by
  intro I I₁ I₂ L L₁ L₂ j D D₁ D₂ hj hD₁ hD₂ htrace htrace₁ htrace₂ T b v
  have hs : ContMDiff (I₁.prod I₂) I ∞ j :=
    (hp₁.comp contMDiff_fst).mul (hp₂.comp contMDiff_snd)
  let q := (LieGroups.productSourceLieHom (I := I₁) (J := I₂) (G := B₁) (H := B₂)).prod
    (LieGroups.productTargetLieHom (I := I₁) (J := I₂) (G := B₁) (H := B₂))
  have hq (x : GroupLieAlgebra (I₁.prod I₂) (B₁ × B₂)) : q x = x := by
    change (LieGroups.productSourceLieHom x, LieGroups.productTargetLieHom x) = x
    rw [LieGroups.productSourceLieHom_apply, LieGroups.productTargetLieHom_apply]
    exact Prod.eta _
  let p := LieEquiv.ofBijective q (by
    have h : (q : E₁ × E₂ → E₁ × E₂) = id := funext hq
    rw [h]
    exact Function.bijective_id)
  let e := p.symm.trans (LieEquiv.ofBijective (LieGroups.homLieHom j hs) hj)
  have hlog (z : B₁ × B₂) : (ℓ (j z)).toAdd =
      d₁ (ℓ₁ z.1).toAdd + d₂ (ℓ₂ z.2).toAdd := by
    change (ℓ (p₁ z.1 * p₂ z.2)).toAdd = _
    rw [map_mul, toAdd_mul, hlog₁, hlog₂]
  have he (X : L₁ × L₂) : D (e X) = d₁ (D₁ X.1) + d₂ (D₂ X.2) := by
    let z := p.symm X
    have hz : q z = X := p.apply_symm_apply X
    have hzx : z = X := (hq z).symm.trans hz
    have h₁ := (d₁.hasFDerivAt.hasMFDerivAt.comp (1 : B₁)
      (hℓ₁.mdifferentiableAt (by simp)).hasMFDerivAt).comp
        (1 : B₁ × B₂) (hasMFDerivAt_fst (I := I₁) (I' := I₂) (1 : B₁ × B₂))
    have h₂ := (d₂.hasFDerivAt.hasMFDerivAt.comp (1 : B₂)
      (hℓ₂.mdifferentiableAt (by simp)).hasMFDerivAt).comp
        (1 : B₁ × B₂) (hasMFDerivAt_snd (I := I₁) (I' := I₂) (1 : B₁ × B₂))
    have hleft :
        mfderiv (I₁.prod I₂) 𝓘(ℝ, A) (fun b ↦ (ℓ (j b)).toAdd) 1 z = D (e X) :=
      mfderiv_comp_apply_of_eq _ (hℓ.mdifferentiableAt (by simp))
        (hs.mdifferentiableAt (by simp)) j.map_one z
    have hright :
        mfderiv (I₁.prod I₂) 𝓘(ℝ, A)
          (fun b : B₁ × B₂ ↦ d₁ (ℓ₁ b.1).toAdd + d₂ (ℓ₂ b.2).toAdd) 1 z =
            d₁ (D₁ z.1) + d₂ (D₂ z.2) :=
      congrArg (fun D' : E₁ × E₂ →L[ℝ] A ↦ D' z) (h₁.add h₂).mfderiv
    have hdiff := congrArg (fun F : E₁ × E₂ →L[ℝ] A ↦ F z)
      (mfderiv_congr (I := I₁.prod I₂) (I' := 𝓘(ℝ, A)) (x := (1 : B₁ × B₂)) (funext hlog))
    exact hleft.symm.trans (hdiff.trans (hright.trans
      (congrArg (fun y : E₁ × E₂ ↦ d₁ (D₁ y.1) + d₂ (D₂ y.2)) hzx)))
  let : FiniteDimensional ℝ L₁ := inferInstanceAs (FiniteDimensional ℝ E₁)
  let : FiniteDimensional ℝ L₂ := inferInstanceAs (FiniteDimensional ℝ E₂)
  exact normalizedInducingRepresentation_product_intertwines_of_logarithmic_traces
    (L := L) (L₁ := L₁) (L₂ := L₂)
    m m₁ m₂ ℓ ℓ₁ ℓ₂ δ δ₁ δ₂ r r₁ r₂ ν j d₁.toLinearMap d₂.toLinearMap
    D.toLinearMap D₁.toLinearMap D₂.toLinearMap e he hD₁ hD₂ htrace htrace₁ htrace₂ hlog T b v

end Langlands.RealCoveringGroups
