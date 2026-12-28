import LanglandsLean.RepresentationTheory.HarishChandra.Families.PolynomialOperators
import LanglandsLean.RepresentationTheory.HarishChandra.Families.GenericInvariant

/-! # Testing generic simplicity at the reciprocal parameter zero -/

noncomputable section

open Langlands.RealCoveringGroups Representation

namespace Langlands.HarishChandra.operatorsAtInfinity

variable {K V M : Type*} [Group K] [Monoid M] [AddCommGroup V] [Module ℂ V]
  {G : ComplexAffineGroup K} {ρ : Representation ℂ K V}

set_option maxHeartbeats 650000 in
/-- Simplicity at infinity implies simplicity away from countably many parameters.

Blueprint: harish_chandra.simple_at_infinity
-/
theorem generic_simple (hG : G.IsReductive) (h : G.IsRational ρ) (ha : G.FiniteMultiplicities ρ)
    (π : ℂ → Representation ℂ M V) (hk : ∀ z k, ∃ m, ρ k = π z m)
    (hg : ∃ S : Set V, S.Countable ∧ Submodule.span ℂ S = ⊤)
    (hi : (action π 0).IsIrreducible) :
    {z | ¬(π z).IsIrreducible}.Countable := by
  obtain ⟨S,hS,hs⟩ := hg
  let _ := hS.to_subtype
  have hρ (k) : ∃ A, ρ k = action π 0 A := by
    refine ⟨⟨fun _ ↦ ρ k,polynomialOperators.constant _,fun t _ B v hv ↦ ?_⟩,rfl⟩
    obtain ⟨m,hm⟩ := hk t⁻¹ k
    rw [hm]
    exact B.apply_mem_toSubmodule m hv
  have hb := generic_irreducible hG h ha (action π) 0 hρ
    (fun A ↦ polynomialOperators.coefficient A.property.1)
    (Subtype.val : S → V) (by rw [Subtype.range_coe]; exact hs)
    (fun t ↦ π t⁻¹) (fun t ↦ hk t⁻¹) (Set.countable_singleton 0)
    (fun t ht B A ↦ A.property.2 t ht B)
  apply (hb.image (fun t : ℂ ↦ t⁻¹)).mono
  intro z hz
  have hz' : z⁻¹ ∈ {t | ¬ (π t⁻¹).IsIrreducible} := by
    change ¬ (π z⁻¹⁻¹).IsIrreducible
    rwa [inv_inv]
  simpa only [inv_inv] using Set.mem_image_of_mem (fun t : ℂ ↦ t⁻¹) hz'

end Langlands.HarishChandra.operatorsAtInfinity
