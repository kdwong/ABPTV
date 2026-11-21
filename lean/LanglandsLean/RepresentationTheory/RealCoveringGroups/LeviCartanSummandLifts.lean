import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviPiProductCompactType
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCartanPiFactorOccurrence

/-! # The inducing and compact lifts of a selected Levi Cartan summand -/

noncomputable section

open Representation
open scoped ContDiff Manifold TensorProduct PiTensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] complexModuleReal complexModuleScalarTower

private theorem equal_coordinate_transports
    {X Y W V : Type*}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
    (u : X →ₗ[ℂ] V) (b : Y →ₗ[ℂ] V) (c : Y ≃ₗ[ℂ] X)
    (a : X ≃ₗ[ℂ] W) (e : Y ≃ₗ[ℂ] W)
    (hb : b = u.comp c.toLinearMap) (he : e = c.trans a) :
    u.comp a.symm.toLinearMap = b.comp e.symm.toLinearMap := by
  subst b e
  apply LinearMap.ext
  intro w
  change u (a.symm w) = u (c (c.symm (a.symm w)))
  rw [c.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3300000 in
set_option synthInstance.maxHeartbeats 110000 in
/-- Normalization and the compact rotation criterion lift the same
Cartan inclusion. In common coefficient coordinates the inducing
inclusion and the compact lift have the same linear map.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem exists_compatible_normalizedPiProduct_lifts_of_cartan_summand
    {ι B M K E H EB FB EK FK V W L J : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace FB]
    (IB : ModelWithCorners ℝ EB FB)
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace FK]
    (IK : ModelWithCorners ℝ EK FK)
    [Group K] [TopologicalSpace K] [ChartedSpace H K]
    [Group B] [Group M] [AddCommGroup L] [Module ℝ L]
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    {Eᵦ Fᵦ Eₖ Fₖ B' K' M' L' V' U' A : ι → Type*}
    [∀ i, NormedAddCommGroup (Eᵦ i)] [∀ i, NormedSpace ℝ (Eᵦ i)]
    [∀ i, TopologicalSpace (Fᵦ i)] (Iᵦ : ∀ i, ModelWithCorners ℝ (Eᵦ i) (Fᵦ i))
    [∀ i, NormedAddCommGroup (Eₖ i)] [∀ i, NormedSpace ℝ (Eₖ i)]
    [∀ i, TopologicalSpace (Fₖ i)] (Iₖ : ∀ i, ModelWithCorners ℝ (Eₖ i) (Fₖ i))
    [∀ i, Group (B' i)] [∀ i, TopologicalSpace (B' i)] [∀ i, ChartedSpace (Fᵦ i) (B' i)]
    [∀ i, Group (K' i)] [∀ i, TopologicalSpace (K' i)] [∀ i, ChartedSpace (Fₖ i) (K' i)]
    [∀ i, Group (M' i)] [ChartedSpace FB (∀ i, B' i)] [ChartedSpace FK (∀ i, K' i)]
    [∀ i, AddCommGroup (L' i)] [∀ i, Module ℝ (L' i)]
    [∀ i, AddCommGroup (V' i)] [∀ i, Module ℂ (V' i)] [∀ i, Module.Finite ℂ (V' i)]
    [∀ i, AddCommGroup (U' i)] [∀ i, Module ℂ (U' i)] [∀ i, Module.Finite ℂ (U' i)]
    (i : M →* K) (i' : ∀ a, M' a →* K' a) (j' : ∀ a, M' a →* B' a)
    (hB : ∀ a, ContMDiff IB (Iᵦ a) ∞ (Pi.evalMonoidHom B' a))
    (hK : ∀ a, ContMDiff IK (Iₖ a) ∞ (Pi.evalMonoidHom K' a))
    (hinc : ∀ a, ContMDiff (Iₖ a) IK ∞ (MonoidHom.mulSingle K' a))
    (p : (∀ a, K' a) →* K) (hp : ContMDiff IK I ∞ p)
    (q : (∀ a, M' a) →* M) (hc : p.comp (MonoidHom.piMap i') = i.comp q)
    (j : (∀ a, B' a) →* B)
    (m : B →* M) (m' : ∀ a, B' a →* M' a)
    (ℓ : B →* Multiplicative L) (ℓ' : ∀ a, B' a →* Multiplicative (L' a))
    (κ : Representation ℂ K V) (hκ : IsSmoothFiniteRepresentation (I := I) inferInstance κ)
    (δ' : ∀ a, Representation ℂ (M' a) (V' a))
    (r : Finset (L →ₗ[ℝ] ℝ)) (r' : ∀ a, Finset (L' a →ₗ[ℝ] ℝ))
    (ν : L →ₗ[ℝ] ℂ) (d : ∀ a, L' a →ₗ[ℝ] L)
    (hm : ∀ b, m (j b) = q (fun a ↦ m' a (b a)))
    (hℓ : ∀ b, (ℓ (j b)).toAdd = ∑ a, d a (ℓ' a (b a)).toAdd)
    (hr : ∀ a x, (∑ α ∈ r, α) (d a x) = (∑ α ∈ r' a, α) x)
    (hm' : ∀ a, (m' a).comp (j' a) = MonoidHom.id (M' a))
    (hℓ' : ∀ a, (ℓ' a).comp (j' a) = 1)
    (u : (externalPiTensorProduct δ').IntertwiningMap ((κ.comp i).comp q))
    (v : IntertwiningMap ((κ.comp i).comp q) (externalPiTensorProduct δ'))
    (huv : Function.LeftInverse v u)
    (hδ : IsIrreducible (externalPiTensorProduct δ'))
    (μ : ∀ a, Representation ℂ (K' a) (U' a))
    (hμ : ∀ a, IsSmoothFiniteRepresentation (I := Iₖ a) inferInstance (μ a))
    (c : ∀ a, Representation.Equiv ((μ a).comp (i' a)) (δ' a))
    (T : (⨂[ℂ] a, V' a) ≃ₗ[ℂ] W)
    (γ : ∀ a, A a → ℝ → K' a) (ξ : J → ℝ → K) (s : (Σ a, A a) → J)
    (hsγ : ∀ a x, ContMDiff 𝓘(ℝ, ℝ) (Iₖ a) ∞ (γ a x))
    (hsξ : ∀ k, ContMDiff 𝓘(ℝ, ℝ) I ∞ (ξ k))
    (hγ₀ : ∀ a x, γ a x 0 = 1) (hξ₀ : ∀ k, ξ k 0 = 1)
    (hγmul : ∀ a x t z, γ a x (t + z) = γ a x t * γ a x z)
    (hγperiod : ∀ a x, γ a x (4 * Real.pi) = 1)
    (hγgen : ∀ a, Subgroup.closure (Set.range fun z : A a × ℝ ↦ γ a z.1 z.2) = ⊤)
    (hγend : ∀ a x, γ a x Real.pi ∈ (i' a).range)
    (hκlevel : HasRepresentationLevelAtMost inferInstance κ hκ
      (fun k ↦ rootCompactGenerator (I := I) (ξ k) (hξ₀ k)) (1 / 2))
    (hμlevel : ∀ a, HasRepresentationLevelAtMost inferInstance (μ a) (hμ a)
      (fun x ↦ rootCompactGenerator (I := Iₖ a) (γ a x) (hγ₀ a x)) (1 / 2)) :
    let σ₀ a := normalizedInducingRepresentation
      (m' a) (ℓ' a) (δ' a) (r' a) (ν.comp (d a))
    let τ : Representation ℂ (∀ a, B' a) V :=
      (normalizedInducingRepresentation m ℓ (κ.comp i) r ν).comp j
    let rot (a : Σ a, A a) (t : ℝ) := MonoidHom.mulSingle K' a.1 (γ a.1 a.2 t)
    (∀ a, (∀ t, p (rot a t) = ξ (s a) t) ∨ (∀ t, p (rot a t) = ξ (s a) (-t))) →
    (∀ a, IsSmoothFiniteRepresentation (I := Iᵦ a) inferInstance (σ₀ a)) →
    ∃ (σ : Representation ℂ (∀ a, B' a) W) (π : Representation ℂ (∀ a, K' a) W)
      (F : σ.IntertwiningMap τ) (R : IntertwiningMap τ σ) (b : π.IntertwiningMap (κ.comp p)),
      Nonempty (Representation.Equiv (externalPiTensorProduct σ₀) σ) ∧
      Nonempty (Representation.Equiv (externalPiTensorProduct μ) π) ∧
      IsSmoothFiniteRepresentation (I := IB) inferInstance σ ∧
      IsSmoothFiniteRepresentation (I := IK) inferInstance π ∧
      IsIrreducible (π.comp (MonoidHom.piMap i')) ∧
      σ.comp (MonoidHom.piMap j') = π.comp (MonoidHom.piMap i') ∧
      Function.LeftInverse R F ∧ Function.Injective b ∧ F.toLinearMap = b.toLinearMap := by
  intro σ₀ τ rot hrot hσ₀
  obtain ⟨U, R₀, hU, _, hR₀U⟩ :=
    exists_normalizedInducingRepresentation_piProduct_split_of_cartan_maps
      m m' ℓ ℓ' (κ.comp i) δ' r r' ν j q d hm hℓ hr u v huv
  obtain ⟨hπ, a, a', ha, hamap⟩ :=
    exists_splitPiCompactCartan_of_factor_equivs i' q (κ.comp i) δ' μ c hδ u v huv
  obtain ⟨b₀, _, _, hb₀map, hb₀, _⟩ :=
    exists_compactEmbedding_of_piCartan_summand I IK Iₖ hK hinc i i' q p hp hc
      κ hκ μ hμ γ ξ s hsγ hsξ hγ₀ hξ₀ hγmul hγperiod hγgen hγend hκlevel hμlevel
      hrot hπ a ha.injective
  have hCartan (a : ι) : (σ₀ a).comp (j' a) = δ' a := by
    change (normalizedInducingRepresentation (m' a) (ℓ' a) (δ' a) (r' a)
      (ν.comp (d a))).comp (j' a) = δ' a
    rw [normalizedInducingRepresentation_comp _ _ _ _ _ _ (hℓ' a),
      hm' a, MonoidHom.comp_id]
  let c₀ (a : ι) : Representation.Equiv ((μ a).comp (i' a)) ((σ₀ a).comp (j' a)) :=
    Representation.Equiv.mk (c a).toLinearEquiv (fun x ↦ by
      rw [hCartan a]
      exact (c a).toIntertwiningMap.isIntertwining' x)
  obtain ⟨σ, π, eσ, eπ, hTσ, hTπ, hC, hσ, hπs⟩ :=
    exists_smoothPiTensorProducts_with_common_cartan IB IK Iᵦ Iₖ j' i' hB hK
      σ₀ μ hσ₀ hμ c₀ T
  let eπC : Representation.Equiv ((externalPiTensorProduct μ).comp (MonoidHom.piMap i'))
      (π.comp (MonoidHom.piMap i')) :=
    Representation.Equiv.mk eπ.toLinearEquiv
      (fun x ↦ eπ.toIntertwiningMap.isIntertwining' (MonoidHom.piMap i' x))
  let : IsIrreducible ((externalPiTensorProduct μ).comp (MonoidHom.piMap i')) := hπ
  have hπC : IsIrreducible (π.comp (MonoidHom.piMap i')) :=
    irreducible_of_representationEquiv eπC.symm
  let F : σ.IntertwiningMap τ := U.comp eσ.symm.toIntertwiningMap
  let R : IntertwiningMap τ σ := eσ.toIntertwiningMap.comp R₀
  let b : π.IntertwiningMap (κ.comp p) := b₀.comp eπ.symm.toIntertwiningMap
  refine ⟨σ, π, F, R, b, ⟨eσ⟩, ⟨eπ⟩, hσ, hπs, hπC, hC, ?_,
    hb₀.comp eπ.symm.injective, ?_⟩
  · intro w
    change eσ (R₀ (U (eσ.symm w))) = w
    rw [hR₀U, eσ.apply_symm_apply]
  · let C := (externalPiTensorProductCongr c).toLinearEquiv
    have hb : b₀.toLinearMap = U.toLinearMap.comp C.toLinearMap := by
      rw [hb₀map, hU]
      exact LinearMap.ext hamap
    have he : eπ.toLinearEquiv = C.trans eσ.toLinearEquiv := by
      rw [hTπ, hTσ]
      rfl
    exact equal_coordinate_transports U.toLinearMap b₀.toLinearMap C
      eσ.toLinearEquiv eπ.toLinearEquiv hb he

end Langlands.RealCoveringGroups
