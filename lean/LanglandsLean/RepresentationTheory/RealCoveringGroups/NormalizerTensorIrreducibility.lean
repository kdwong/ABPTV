import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerTensorUnit
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerMultiplicityMap
import LanglandsLean.RepresentationTheory.RealCoveringGroups.IsotypicContainment
import LanglandsLean.RepresentationTheory.RealCoveringGroups.QuotientRepresentationIrreducibility
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerMultiplicity
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-! # Irreducibility and the normalizer tensor construction
Supporting invariant-subspace arguments for ABPTV Lemma 10.2.
-/

noncomputable section
namespace Langlands.RealCoveringGroups
open Representation
open scoped TensorProduct MonoidAlgebra

variable {k G E F : Type*} [Field k] [Group G]
  [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F]

/-- Tensoring a subrepresentation inclusion with the identity is equivariant.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
def subrepresentationTensorInclusion (ρ : Representation k G E)
    (μ : Representation k G F) (S : Subrepresentation ρ) :
    IntertwiningMap (S.toRepresentation.tprod μ) (ρ.tprod μ) where
  toLinearMap := TensorProduct.map S.toSubmodule.subtype LinearMap.id
  isIntertwining' g := by ext s f; rfl

/-- An irreducible tensor representation has an irreducible left factor.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
theorem irreducible_left_of_tensor (ρ : Representation k G E)
    (μ : Representation k G F)
    [IsIrreducible (ρ.tprod μ)] : IsIrreducible ρ := by
  classical
  have : Nontrivial (ρ.tprod μ).asModule :=
    IsSimpleModule.nontrivial k[G] (ρ.tprod μ).asModule
  have : Nontrivial (E ⊗[k] F) := (ρ.tprod μ).asModuleEquiv.symm.toEquiv.nontrivial
  have : Nontrivial E := by
    by_contra h
    have : Subsingleton E := not_nontrivial_iff_subsingleton.mp h
    exact false_of_nontrivial_of_subsingleton (E ⊗[k] F)
  have : Nontrivial F := by
    by_contra h
    have : Subsingleton F := not_nontrivial_iff_subsingleton.mp h
    exact false_of_nontrivial_of_subsingleton (E ⊗[k] F)
  have hbot : (⊥ : Subrepresentation ρ) ≠ ⊤ := by
    intro h
    obtain ⟨e, he⟩ := exists_ne (0 : E)
    have hm : e ∈ (⊥ : Subrepresentation ρ) := h ▸ Set.mem_univ e
    exact he hm
  have : Nontrivial (Subrepresentation ρ) := ⟨⟨⊥, ⊤, hbot⟩⟩
  apply IsSimpleOrder.of_forall_eq_top
  intro S hS
  have hsbot : S.toSubmodule ≠ ⊥ := by
    intro h
    apply hS
    exact Subrepresentation.toSubmodule_injective h
  obtain ⟨e, heS, he⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hsbot
  obtain ⟨f, hf⟩ := exists_ne (0 : F)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one k hf
  let p : (E ⊗[k] F) →ₗ[k] E :=
    (TensorProduct.rid k E).toLinearMap.comp (TensorProduct.map LinearMap.id l)
  have hp (e : E) : p (e ⊗ₜ[k] f) = e := by simp [p, hl]
  have hn : subrepresentationTensorInclusion ρ μ S ≠ 0 := by
    intro h
    have hh := congrArg (fun t => p (t (⟨e, heS⟩ ⊗ₜ[k] f))) h
    exact he (by simpa [subrepresentationTensorInclusion, p, hl] using hh)
  have hs : Function.Surjective (subrepresentationTensorInclusion ρ μ S) :=
    (IsIrreducible.surjective_or_eq_zero (ρ := ρ.tprod μ)
      (σ := S.toRepresentation.tprod μ) (subrepresentationTensorInclusion ρ μ S)).resolve_right hn
  apply top_unique
  intro x hxTop
  clear hxTop
  change x ∈ S.toSubmodule
  obtain ⟨y, hy⟩ := hs (x ⊗ₜ[k] f)
  have hm : p (subrepresentationTensorInclusion ρ μ S y) ∈ S.toSubmodule := by
    clear hy
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul s v =>
      change (l v) • (s : E) ∈ S.toSubmodule
      exact S.toSubmodule.smul_mem _ s.property
    | add a b ha hb => simpa only [map_add] using S.toSubmodule.add_mem ha hb
  simpa only [hy, hp] using hm

/-- Tensoring an irreducible quotient representation with an extending irreducible
subgroup type is irreducible. This is the forward irreducibility assertion in Lemma 10.2.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
theorem normalizerTensorRepresentation_irreducible
    (H : Subgroup G) [H.Normal] [Finite H]
    [Module ℂ E] [Module ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (μ : Representation ℂ G F) (σ : Representation ℂ (G ⧸ H) E)
    [IsIrreducible (μ.comp H.subtype)] [IsIrreducible σ] :
    IsIrreducible (normalizerTensorRepresentation H μ σ) := by
  classical
  let δ : Representation ℂ H F := μ.comp H.subtype
  let τ := normalizerTensorRepresentation H μ σ
  have : Nontrivial δ.asModule := IsSimpleModule.nontrivial ℂ[H] δ.asModule
  have : Nontrivial F := δ.asModuleEquiv.symm.toEquiv.nontrivial
  have : Nontrivial σ.asModule := IsSimpleModule.nontrivial ℂ[G ⧸ H] σ.asModule
  have : Nontrivial E := σ.asModuleEquiv.symm.toEquiv.nontrivial
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : E)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : F)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℂ hv₀
  have ht : e₀ ⊗ₜ[ℂ] v₀ ≠ 0 := by
    intro hz
    have hc := congrArg (fun x : E ⊗[ℂ] F =>
      TensorProduct.rid ℂ E (TensorProduct.map LinearMap.id l x)) hz
    exact he₀ (by simpa [hl] using hc)
  have hbot : (⊥ : Subrepresentation τ) ≠ ⊤ := by
    intro hh
    have hm : e₀ ⊗ₜ[ℂ] v₀ ∈ (⊥ : Subrepresentation τ) := hh ▸ Set.mem_univ _
    exact ht hm
  have : Nontrivial (Subrepresentation τ) := ⟨⟨⊥, ⊤, hbot⟩⟩
  apply IsSimpleOrder.of_forall_eq_top
  intro S hS
  have hsbot : S.toSubmodule ≠ ⊥ := fun hh => hS (Subrepresentation.toSubmodule_injective hh)
  have : Nontrivial S.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr hsbot
  let ρ := S.toRepresentation
  let a : IntertwiningMap ρ τ := ⟨S.toSubmodule.subtype, fun _ => rfl⟩
  let aH : IntertwiningMap (ρ.comp H.subtype) (τ.comp H.subtype) :=
    ⟨a.toLinearMap, fun h => a.isIntertwining' h⟩
  have hiτ : IsIsotypicOfType ℂ[H] (Representation.asModule (τ.comp H.subtype)) δ.asModule := by
    dsimp only [τ]
    rw [normalizerTensorRepresentation_restrict]
    exact isotypic_of_multiplicityEvaluation_surjective δ _
      (multiplicityEvaluation_tensor_surjective (E := E) δ)
  have hiρ : IsIsotypicOfType ℂ[H] (Representation.asModule (ρ.comp H.subtype)) δ.asModule :=
    hiτ.of_injective (IntertwiningMap.equivLinearMapAsModule _ _ aH) Subtype.val_injective
  obtain ⟨f, hf⟩ := exists_injective_intertwiner_of_isotypic δ (ρ.comp H.subtype) hiρ
  let f₀ := (normalizerMultiplicityEquivHom H μ ρ).symm f
  have hf₀ : f₀ ≠ 0 := by
    intro hz
    have he := congrArg (fun z : NormalizerMultiplicity H μ ρ => z.val v₀) hz
    have hfz : f v₀ = 0 := he
    exact hv₀ (hf (hfz.trans (map_zero f).symm))
  let u := normalizerTensorUnitEquiv H μ σ
  let b : IntertwiningMap (normalizerMultiplicityRepresentation H μ ρ) σ :=
    u.symm.toIntertwiningMap.comp (normalizerMultiplicityMap H μ a)
  have hb : Function.Injective b :=
    u.symm.injective.comp (normalizerMultiplicityMap_injective H μ a Subtype.val_injective)
  have hbn : b ≠ 0 := by
    intro hz
    apply hf₀
    apply hb
    rw [hz]
    simp
  have hbr : b.range ≠ ⊥ := by
    intro hr
    apply hbn
    ext z
    have hz : b z ∈ b.range := ⟨z, rfl⟩
    rw [hr] at hz
    exact hz
  have hbt : b.range = ⊤ := (eq_bot_or_eq_top b.range).resolve_left hbr
  have hbs : Function.Surjective b := by
    intro e
    have he : e ∈ b.range := hbt ▸ Set.mem_univ e
    exact he
  apply top_unique
  intro x hxTop
  clear hxTop
  change x ∈ S.toSubmodule
  induction x using TensorProduct.induction_on with
  | zero => exact S.toSubmodule.zero_mem
  | tmul e v =>
    obtain ⟨z, hz⟩ := hbs e
    have he : normalizerMultiplicityMap H μ a z = normalizerTensorUnit H μ σ e := by
      apply u.symm.injective
      exact hz.trans (u.symm_apply_apply e).symm
    have hv := congrArg (fun q : NormalizerMultiplicity H μ τ => q.val v) he
    change ((z.val v : S.toSubmodule) : E ⊗[ℂ] F) = e ⊗ₜ[ℂ] v at hv
    exact hv ▸ (z.val v).property
  | add x y hx hy => exact S.toSubmodule.add_mem hx hy
/-- The tensor construction reflects irreducibility of nonzero quotient representations.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
theorem quotient_irreducible_of_normalizerTensor
    (H : Subgroup G) [H.Normal] (μ : Representation k G F)
    (σ : Representation k (G ⧸ H) E)
    [IsIrreducible (normalizerTensorRepresentation H μ σ)] : IsIrreducible σ := by
  have : IsIrreducible (σ.comp (QuotientGroup.mk' H)) :=
    irreducible_left_of_tensor (σ.comp (QuotientGroup.mk' H)) μ
  exact (irreducible_comp_surjective_iff (QuotientGroup.mk' H)
    (QuotientGroup.mk'_surjective H) σ).mp this
/-- The normalizer tensor construction preserves and reflects irreducibility.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
theorem normalizerTensorRepresentation_irreducible_iff
    (H : Subgroup G) [H.Normal] [Finite H]
    [Module ℂ E] [Module ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (μ : Representation ℂ G F) (σ : Representation ℂ (G ⧸ H) E)
    [IsIrreducible (μ.comp H.subtype)] :
    IsIrreducible (normalizerTensorRepresentation H μ σ) ↔ IsIrreducible σ := by
  constructor
  · intro h
    let := h
    exact quotient_irreducible_of_normalizerTensor H μ σ
  · intro h
    let := h
    exact normalizerTensorRepresentation_irreducible H μ σ
end Langlands.RealCoveringGroups