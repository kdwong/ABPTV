import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.HermitianHarishChandraModules
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.CentralDecomposition
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.CentralGeneration

/-! # Restriction of unitarizable irreducible modules to a central section -/

noncomputable section

open scoped TensorProduct
open Module LieAlgebra

namespace Langlands.RealCoveringGroups

open HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {C H l₀ l₁ E : Type*} [Group C] [Group H]
  [LieRing l₀] [LieAlgebra ℝ l₀] [LieRing l₁] [LieAlgebra ℝ l₁]
  [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  {Q : HarishChandraPair H (ℂ ⊗[ℝ] l₀)} {Q₁ : HarishChandraPair H (ℂ ⊗[ℝ] l₁)}
  {m : (ℂ ⊗[ℝ] l₁) →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] l₀)} {n : (ℂ ⊗[ℝ] l₀) →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] l₁)}
  {τ : Representation ℂ H E} {d₁ : (ℂ ⊗[ℝ] l₁) →ₗ⁅ℂ⁆ End ℂ E} {r : C →* H}

set_option maxHeartbeats 1800000 in
/-- The section carries real Lie elements to real Lie elements. Hence it
preserves unitarizability for the original positive form.

Blueprint: unitary_shimura.central_unitary_restriction
-/
theorem central_unitary_restriction [(joint τ d₁).IsIrreducible]
    (h : IsCentralSplitting Q₁ Q m n)
    (hn : ∀ X : l₀, ∃ Y : l₁, n ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] Y)
    (hE : IsUnitarizableHarishChandraModule Q₁ r τ d₁) :
    (joint τ (d₁.comp n)).IsIrreducible ∧
    IsUnitarizableHarishChandraModule Q r τ (d₁.comp n) ∧
    ∃ χ : LieCharacter ℂ (ℂ ⊗[ℝ] l₁), (∀ X, χ (n X) = 0) ∧
      d₁ = centralAction m χ (d₁.comp n) := by
  obtain ⟨hτ,hir,ha,χ,_,_,hs,he⟩ := h.decomposition hE.1.1 hE.1.2.1
  have hg := (central_generation_iff h.onto χ (d₁.comp n)).mp (by rw [← he]; exact hE.1.2.2)
  obtain ⟨B,hB,hp⟩ := (isUnitarizableHarishChandraModule_iff Q₁ r τ d₁).mp hE
  refine ⟨hir, (isUnitarizableHarishChandraModule_iff Q r τ _).mpr
    ⟨B,⟨⟨hτ,ha,hg⟩,⟨hB.2.1.1,hB.2.1.2.1,?_⟩,hB.2.2⟩,hp⟩,χ,hs,he⟩
  intro X v w
  obtain ⟨Y,hY⟩ := hn X
  change B (d₁ (n ((1 : ℂ) ⊗ₜ[ℝ] X)) v) w + B v (d₁ (n ((1 : ℂ) ⊗ₜ[ℝ] X)) w) = 0
  rw [hY]
  exact hB.2.1.2.2 Y v w

end Langlands.RealCoveringGroups
