import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationLevelRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductCompactOccurrence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductCompactSpectrum

/-!
# Compact occurrence for two Levi factors

Home entry: `unitary_shimura.tensor_product_irreducibility`.
-/

noncomputable section

open Representation
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] complexModuleReal complexModuleScalarTower

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1900000 in
/-- A chosen product Cartan summand gives a compact embedding with the
prescribed orbit functions once the factor rotations generate and their
images agree with ambient rotations up to orientation.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem exists_compactEmbedding_of_productCartan_summand
    {E H E₁ H₁ E₂ H₂ K K₁ K₂ M M₁ M₂ V V₁ V₂ A B J : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {I : ModelWithCorners ℝ E H} {I₁ : ModelWithCorners ℝ E₁ H₁}
    {I₂ : ModelWithCorners ℝ E₂ H₂}
    [Group K] [TopologicalSpace K] [ChartedSpace H K]
    [Group K₁] [TopologicalSpace K₁] [ChartedSpace H₁ K₁]
    [Group K₂] [TopologicalSpace K₂] [ChartedSpace H₂ K₂]
    [Group M] [Group M₁] [Group M₂]
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [AddCommGroup V₁] [Module ℂ V₁] [Module.Finite ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [Module.Finite ℂ V₂]
    (i : M →* K) (i₁ : M₁ →* K₁) (i₂ : M₂ →* K₂) (q : M₁ × M₂ →* M)
    (p : K₁ × K₂ →* K) (hp : ContMDiff (I₁.prod I₂) I ∞ p)
    (hc : p.comp (i₁.prodMap i₂) = i.comp q)
    (κ : Representation ℂ K V) (hκ : IsSmoothFiniteRepresentation (I := I) inferInstance κ)
    (μ₁ : Representation ℂ K₁ V₁) (hμ₁ : IsSmoothFiniteRepresentation (I := I₁) inferInstance μ₁)
    (μ₂ : Representation ℂ K₂ V₂) (hμ₂ : IsSmoothFiniteRepresentation (I := I₂) inferInstance μ₂)
    (γ : A → ℝ → K₁) (η : B → ℝ → K₂) (ξ : J → ℝ → K)
    (hsγ : ∀ a, ContMDiff 𝓘(ℝ, ℝ) I₁ ∞ (γ a))
    (hsη : ∀ b, ContMDiff 𝓘(ℝ, ℝ) I₂ ∞ (η b))
    (hsξ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (ξ j))
    (hγ₀ : ∀ a, γ a 0 = 1) (hη₀ : ∀ b, η b 0 = 1) (hξ₀ : ∀ j, ξ j 0 = 1)
    (hγmul : ∀ a s t, γ a (s + t) = γ a s * γ a t)
    (hηmul : ∀ b s t, η b (s + t) = η b s * η b t)
    (hγperiod : ∀ a, γ a (4 * Real.pi) = 1) (hηperiod : ∀ b, η b (4 * Real.pi) = 1)
    (hγgen : Subgroup.closure (Set.range fun u : A × ℝ ↦ γ u.1 u.2) = ⊤)
    (hηgen : Subgroup.closure (Set.range fun u : B × ℝ ↦ η u.1 u.2) = ⊤)
    (hγend : ∀ a, γ a Real.pi ∈ i₁.range) (hηend : ∀ b, η b Real.pi ∈ i₂.range)
    (r : A ⊕ B → J)
    (hκlevel : HasRepresentationLevelAtMost inferInstance κ hκ
      (fun j ↦ rootCompactGenerator (I := I) (ξ j) (hξ₀ j)) (1 / 2))
    (hμ₁level : HasRepresentationLevelAtMost inferInstance μ₁ hμ₁
      (fun a ↦ rootCompactGenerator (I := I₁) (γ a) (hγ₀ a)) (1 / 2))
    (hμ₂level : HasRepresentationLevelAtMost inferInstance μ₂ hμ₂
      (fun b ↦ rootCompactGenerator (I := I₂) (η b) (hη₀ b)) (1 / 2)) :
    let rot : A ⊕ B → ℝ → K₁ × K₂ :=
      Sum.elim (fun a t ↦ (γ a t, 1)) (fun b t ↦ (1, η b t))
    let μ := Representation.tprod (μ₁.comp (MonoidHom.fst K₁ K₂))
      (μ₂.comp (MonoidHom.snd K₁ K₂))
    let i' := i₁.prodMap i₂
    (∀ j, (∀ t, p (rot j t) = ξ (r j) t) ∨ (∀ t, p (rot j t) = ξ (r j) (-t))) →
    IsIrreducible (μ.comp i') →
    ∀ a : IntertwiningMap (μ.comp i') ((κ.comp i).comp q), Function.Injective a →
    let P := smoothLocallyFinitePart I (coind i (κ.comp i))
    let P' := smoothLocallyFinitePart (I₁.prod I₂) (coind i' (μ.comp i'))
    ∃ (b : μ.IntertwiningMap (κ.comp p))
      (F : κ.IntertwiningMap P.toRepresentation) (F' : μ.IntertwiningMap P'.toRepresentation),
      b.toLinearMap = a.toLinearMap ∧
      Function.Injective b ∧ Function.Injective F ∧ Function.Injective F' ∧
      (∀ v k, (F v).val.val k = κ k v) ∧
      (∀ u k', (F' u).val.val k' = μ k' u) ∧
      (∀ u k', (F (b u)).val.val (p k') = a ((F' u).val.val k')) ∧
      Module.finrank ℂ (μ.IntertwiningMap P'.toRepresentation) = 1 := by
  intro rot μ i' hrot hirr a ha
  let : IsIrreducible (μ.comp i') := hirr
  let h₀ : ∀ j, rot j 0 = 1 := Sum.rec
    (fun a ↦ Prod.ext (hγ₀ a) rfl) (fun b ↦ Prod.ext rfl (hη₀ b))
  have hrotS (j : A ⊕ B) : ContMDiff 𝓘(ℝ, ℝ) (I₁.prod I₂) ∞ (rot j) := by
    cases j with
    | inl a => exact (hsγ a).prodMk contMDiff_const
    | inr b => exact contMDiff_const.prodMk (hsη b)
  have hmul (j : A ⊕ B) (s t : ℝ) : rot j (s + t) = rot j s * rot j t := by
    cases j with
    | inl a => exact Prod.ext (hγmul a s t) (one_mul (1 : K₂)).symm
    | inr b => exact Prod.ext (one_mul (1 : K₁)).symm (hηmul b s t)
  have hperiod (j : A ⊕ B) : rot j (4 * Real.pi) = 1 := by
    cases j with
    | inl a => exact Prod.ext (hγperiod a) rfl
    | inr b => exact Prod.ext rfl (hηperiod b)
  have hend (j : A ⊕ B) : rot j Real.pi ∈ i'.range := by
    cases j with
    | inl a =>
      obtain ⟨m, hm⟩ := hγend a
      exact ⟨(m, 1), Prod.ext hm (map_one i₂)⟩
    | inr b =>
      obtain ⟨m, hm⟩ := hηend b
      exact ⟨(1, m), Prod.ext (map_one i₁) hm⟩
  obtain ⟨hμ, hμlevel⟩ := exists_smooth_externalTensorProduct_rotation_bound μ₁ μ₂ hμ₁ hμ₂
    γ η hsγ hsη hγ₀ hη₀ (1 / 2) hμ₁level.2 hμ₂level.2
  have hκ' := hasRepresentationLevelAtMost_comp_of_restricted_or_reversed_rotations
    inferInstance κ hκ p hp r ξ rot hsξ hrotS hξ₀ h₀ hrot (1 / 2) hκlevel
  exact exists_compactEmbedding_and_multiplicity_one_of_cartan_summand i i' q p hp hc κ hκ
    μ hμ rot hrotS h₀ hmul hperiod (closure_productCompactRotations_eq_top γ η hγgen hηgen)
    hend hκ'.2 hμlevel a ha

end Langlands.RealCoveringGroups
