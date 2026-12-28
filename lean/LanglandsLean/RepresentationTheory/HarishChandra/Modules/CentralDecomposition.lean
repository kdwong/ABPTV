import LanglandsLean.RepresentationTheory.HarishChandra.Modules.CentralRestriction
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetCharacter

/-! # Restriction and the central character of an arbitrary irreducible module -/

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g g₁ : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [LieRing g₁] [LieAlgebra ℂ g₁]
  {P₁ : HarishChandraPair K g₁} {P : HarishChandraPair K g}
  {r : g₁ →ₗ⁅ℂ⁆ g} {j : g →ₗ⁅ℂ⁆ g₁}

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}
  {σ : g₁ →ₗ⁅ℂ⁆ End ℂ V}

set_option maxHeartbeats 1700000 in
/-- The scalar character and the irreducibility of the restriction are consequences
of irreducibility and admissibility for the larger pair.

Blueprint: harish_chandra.central_decomposition
-/
theorem IsCentralSplitting.decomposition (h : IsCentralSplitting P₁ P r j)
    [(joint ρ σ).IsIrreducible] (hσ : IsGKModule P₁ ρ σ)
    (ha : P₁.group.FiniteMultiplicities ρ) :
    IsGKModule P ρ (σ.comp j) ∧ (joint ρ (σ.comp j)).IsIrreducible ∧
      P.group.FiniteMultiplicities ρ ∧
      ∃ χ : LieCharacter ℂ g₁, (∀ k X, χ (P₁.adjoint k X) = χ X) ∧
        (∀ Y, χ (P₁.embedding Y) = 0) ∧ (∀ X, χ (j X) = 0) ∧
        σ = centralAction r χ (σ.comp j) := by
  have : Nontrivial V := IsSimpleModule.nontrivial
    (MonoidAlgebra ℂ (FreeMonoid (K ⊕ g₁))) (joint ρ σ).asModule
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℂ hv
  obtain ⟨χ,hχ,hχ₀,he⟩ := h.character (f.comp (σ.toLinearMap.flip v))
  have hs (X) : χ (j X) = 0 := by rw [he,h.part_section,map_zero]
  have eq : σ = centralAction r χ (σ.comp j) := by
    ext X w
    obtain ⟨c,hc⟩ := Parabolic.central_scalar (a := centralPart r j X)
      hσ ha (h.fixed _ (h.part_kernel X)) (h.central _ (h.part_kernel X))
    have hχ' : χ X = c := by
      rw [he]
      change f (σ (centralPart r j X) v) = c
      rw [hc,map_smul,hf,smul_eq_mul,mul_one]
    have hw : σ (X - j (r X)) w = c • w := hc w
    rw [map_sub,LinearMap.sub_apply] at hw
    change σ X w = σ (j (r X)) w + χ X • w
    rw [hχ',← hw]
    abel
  have hir : (joint ρ (centralAction r χ (σ.comp j))).IsIrreducible := by
    rw [← eq]
    infer_instance
  refine ⟨h.restrict hσ,central_simple_restrict r χ hir,?_,χ,hχ,hχ₀,hs,eq⟩
  rw [← h.group]
  exact ha

end Langlands.HarishChandra
