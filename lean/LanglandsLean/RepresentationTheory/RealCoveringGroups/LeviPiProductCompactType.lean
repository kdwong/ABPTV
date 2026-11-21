import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductCompactType
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviPiProductCompactSpectrum
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothCompactRestrictionAlong

/-! # Compact occurrence for a finite Levi product -/

noncomputable section

open Representation
open scoped ContDiff Manifold TensorProduct PiTensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] complexModuleReal complexModuleScalarTower

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- Under the usual rotation bounds, the selected Cartan embedding
intertwines the compact product and determines the compatible
multiplicity-one orbit lifts.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem exists_compactEmbedding_of_piCartan_summand
    {ι E H E₀ H₀ K M V J : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
    (I : ModelWithCorners ℝ E H) (I₀ : ModelWithCorners ℝ E₀ H₀)
    [Group K] [TopologicalSpace K] [ChartedSpace H K] [Group M]
    {E' H' K' M' V' A : ι → Type*}
    [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)]
    [∀ i, TopologicalSpace (H' i)] (I' : ∀ i, ModelWithCorners ℝ (E' i) (H' i))
    [∀ i, Group (K' i)] [∀ i, TopologicalSpace (K' i)] [∀ i, ChartedSpace (H' i) (K' i)]
    [ChartedSpace H₀ (∀ i, K' i)] [∀ i, Group (M' i)]
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [∀ i, AddCommGroup (V' i)] [∀ i, Module ℂ (V' i)] [∀ i, Module.Finite ℂ (V' i)]
    (hproj : ∀ i, ContMDiff I₀ (I' i) ∞ (Pi.evalMonoidHom K' i))
    (hinc : ∀ i, ContMDiff (I' i) I₀ ∞ (MonoidHom.mulSingle K' i))
    (u : M →* K) (u' : ∀ i, M' i →* K' i) (q : (∀ i, M' i) →* M)
    (p : (∀ i, K' i) →* K) (hp : ContMDiff I₀ I ∞ p)
    (hc : p.comp (MonoidHom.piMap u') = u.comp q)
    (κ : Representation ℂ K V) (hκ : IsSmoothFiniteRepresentation (I := I) inferInstance κ)
    (μ : ∀ i, Representation ℂ (K' i) (V' i))
    (hμ : ∀ i, IsSmoothFiniteRepresentation (I := I' i) inferInstance (μ i))
    (γ : ∀ i, A i → ℝ → K' i) (ξ : J → ℝ → K) (r : (Σ i, A i) → J)
    (hsγ : ∀ i a, ContMDiff 𝓘(ℝ, ℝ) (I' i) ∞ (γ i a))
    (hsξ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (ξ j))
    (hγ₀ : ∀ i a, γ i a 0 = 1) (hξ₀ : ∀ j, ξ j 0 = 1)
    (hγmul : ∀ i a s t, γ i a (s + t) = γ i a s * γ i a t)
    (hγperiod : ∀ i a, γ i a (4 * Real.pi) = 1)
    (hγgen : ∀ i, Subgroup.closure (Set.range fun z : A i × ℝ ↦ γ i z.1 z.2) = ⊤)
    (hγend : ∀ i a, γ i a Real.pi ∈ (u' i).range)
    (hκlevel : HasRepresentationLevelAtMost inferInstance κ hκ
      (fun j ↦ rootCompactGenerator (I := I) (ξ j) (hξ₀ j)) (1 / 2))
    (hμlevel : ∀ i, HasRepresentationLevelAtMost inferInstance (μ i) (hμ i)
      (fun a ↦ rootCompactGenerator (I := I' i) (γ i a) (hγ₀ i a)) (1 / 2)) :
    let rot (j : Σ i, A i) (t : ℝ) := MonoidHom.mulSingle K' j.1 (γ j.1 j.2 t)
    let π := externalPiTensorProduct μ
    let u₀ := MonoidHom.piMap u'
    (∀ j, (∀ t, p (rot j t) = ξ (r j) t) ∨ (∀ t, p (rot j t) = ξ (r j) (-t))) →
    IsIrreducible (π.comp u₀) →
    ∀ a : IntertwiningMap (π.comp u₀) ((κ.comp u).comp q), Function.Injective a →
    let P := smoothLocallyFinitePart I (coind u (κ.comp u))
    let P' := smoothLocallyFinitePart I₀ (coind u₀ (π.comp u₀))
    ∃ (b : IntertwiningMap π (κ.comp p))
      (F : IntertwiningMap κ P.toRepresentation) (F' : IntertwiningMap π P'.toRepresentation),
      b.toLinearMap = a.toLinearMap ∧
      Function.Injective b ∧ Function.Injective F ∧ Function.Injective F' ∧
      (∀ v k, (F v).val.val k = κ k v) ∧
      (∀ w k', (F' w).val.val k' = π k' w) ∧
      (∀ w k', (F (b w)).val.val (p k') = a ((F' w).val.val k')) ∧
      Module.finrank ℂ (IntertwiningMap π P'.toRepresentation) = 1 := by
  intro rot π u₀ hrot hirr a ha
  let : IsIrreducible (π.comp u₀) := hirr
  let h₀ (j : Σ i, A i) : rot j 0 = 1 :=
    (congrArg (MonoidHom.mulSingle K' j.1) (hγ₀ j.1 j.2)).trans (map_one _)
  have hrotS (j : Σ i, A i) : ContMDiff 𝓘(ℝ, ℝ) I₀ ∞ (rot j) :=
    (hinc j.1).comp (hsγ j.1 j.2)
  have hmul (j : Σ i, A i) (s t : ℝ) : rot j (s + t) = rot j s * rot j t := by
    change MonoidHom.mulSingle K' j.1 (γ j.1 j.2 (s + t)) =
      MonoidHom.mulSingle K' j.1 (γ j.1 j.2 s) * MonoidHom.mulSingle K' j.1 (γ j.1 j.2 t)
    rw [hγmul, map_mul]
  have hperiod (j : Σ i, A i) : rot j (4 * Real.pi) = 1 :=
    (congrArg (MonoidHom.mulSingle K' j.1) (hγperiod j.1 j.2)).trans (map_one _)
  have hend (j : Σ i, A i) : rot j Real.pi ∈ u₀.range := by
    obtain ⟨m, hm⟩ := hγend j.1 j.2
    refine ⟨Pi.mulSingle j.1 m, ?_⟩
    funext i
    change u' i (Pi.mulSingle j.1 m i) = Pi.mulSingle j.1 (γ j.1 j.2 Real.pi) i
    by_cases hi : i = j.1
    · subst i
      simpa only [Pi.mulSingle_eq_same] using hm
    · rw [Pi.mulSingle_eq_of_ne hi, Pi.mulSingle_eq_of_ne hi, map_one]
  have hπ : IsSmoothFiniteRepresentation (I := I₀) inferInstance π :=
    isSmoothFiniteRepresentation_externalPiTensorProduct I₀ I' hproj μ hμ
  have hπlevel (j : Σ i, A i) (z : ℂ)
      (hz : (imaginaryFiniteRepresentationDifferential inferInstance π hπ
        (rootCompactGenerator (I := I₀) (rot j) (h₀ j))).HasEigenvalue z) : ‖z‖ ≤ 1 / 2 :=
    (hμlevel j.1).2 j.2 z
      (hasEigenvalue_externalPiTensorProduct_factor_rotation
        I₀ I' μ hπ j.1 (hμ j.1) (hinc j.1) (γ j.1 j.2) (hsγ j.1 j.2) (hγ₀ j.1 j.2) hz)
  have hκ' := hasRepresentationLevelAtMost_comp_of_restricted_or_reversed_rotations
    inferInstance κ hκ p hp r ξ rot hsξ hrotS hξ₀ h₀ hrot (1 / 2) hκlevel
  exact exists_compactEmbedding_and_multiplicity_one_of_cartan_summand u u₀ q p hp hc κ hκ
    π hπ rot hrotS h₀ hmul hperiod (closure_piCompactRotations_eq_top γ hγgen)
    hend hκ'.2 hπlevel a ha

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The product compact type has its orbit lift in the normalized
product induction. At the identity, composing with the inducing
inclusion gives the underlying compact lift whenever the two linear
maps agree.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem exists_normalizedPiProduct_orbit_with_evaluation
    {ι G E H E₀ H₀ U W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
    (IK : ModelWithCorners ℝ E₀ H₀)
    {B K M A V : ι → Type*} [∀ i, Group (B i)] [∀ i, Group (K i)] [∀ i, Group (M i)]
    [TopologicalSpace (∀ i, K i)] [ChartedSpace H₀ (∀ i, K i)]
    [∀ i, AddCommGroup (A i)] [∀ i, Module ℝ (A i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
    [AddCommGroup U] [Module ℂ U]
    (b : (∀ i, B i) →* G) (k : (∀ i, K i) →* G)
    (j : ∀ i, M i →* B i) (u : ∀ i, M i →* K i)
    (m : ∀ i, B i →* M i) (ℓ : ∀ i, B i →* Multiplicative (A i))
    (δ : ∀ i, Representation ℂ (M i) (V i))
    (μ : ∀ i, Representation ℂ (K i) (V i))
    (T : (⨂[ℂ] i, V i) ≃ₗ[ℂ] W)
    (roots : ∀ i, Finset (A i →ₗ[ℝ] ℝ)) (ν : ∀ i, A i →ₗ[ℝ] ℂ)
    (hm : ∀ i, (m i).comp (j i) = MonoidHom.id (M i))
    (hℓ : ∀ i, (ℓ i).comp (j i) = 1)
    (hμ : ∀ i, (μ i).comp (u i) = δ i) :
    let C := (T.conjAlgEquiv ℂ).toMonoidHom
    let σ : Representation ℂ (∀ i, B i) W := C.comp (externalPiTensorProduct (fun i ↦
      normalizedInducingRepresentation (m i) (ℓ i) (δ i) (roots i) (ν i)))
    let π : Representation ℂ (∀ i, K i) W := C.comp (externalPiTensorProduct μ)
    let F := smoothFiniteCoinducedSubrepresentation I k b σ
    let Q := smoothLocallyFinitePart IK (coind (MonoidHom.piMap u) (σ.comp (MonoidHom.piMap j)))
    ∀ (_hπ : IsSmoothFiniteRepresentation (I := IK) inferInstance π)
      (e : Representation.Equiv F.toRepresentation Q.toRepresentation),
      (∀ f k', (e f).val.val k' = f.val.val (k k')) →
      ∀ (τ : Representation ℂ (∀ i, B i) U)
        (f : σ.IntertwiningMap τ) (a : W →ₗ[ℂ] U),
        f.toLinearMap = a →
        ∃ F' : π.IntertwiningMap F.toRepresentation,
          (∀ v k', (F' v).val.val (k k') = π k' v) ∧
          (∀ v, f ((F' v).val.val 1) = a v) := by
  intro C σ π F Q hπ e he τ f a hfa
  have hC : σ.comp (MonoidHom.piMap j) = π.comp (MonoidHom.piMap u) :=
    congrArg (fun h ↦ C.comp h)
      (normalizedInducingPiProduct_comp_cartan j u m ℓ δ μ roots ν hm hℓ hμ)
  let c : IntertwiningMap (π.comp (MonoidHom.piMap u)) (σ.comp (MonoidHom.piMap j)) :=
    ⟨LinearMap.id, fun x ↦ by rw [hC, LinearMap.id_comp, LinearMap.comp_id]⟩
  obtain ⟨F', horbit, h₁⟩ := exists_inducedCompactOrbit_of_restriction_equiv
    (IG := I) (IK := IK) b k (MonoidHom.piMap u) (MonoidHom.piMap j) σ π hπ c e he
  refine ⟨F', horbit, fun v ↦ ?_⟩
  rw [h₁]
  exact LinearMap.congr_fun hfa v

end Langlands.RealCoveringGroups
