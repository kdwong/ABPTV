import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.StandardSystem
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.IntertwinerTransport

/-! # Transport of normalized values to variable realizations -/

noncomputable section

open Representation

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω]
  {ι K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}
  {g : Type*} [LieRing g] [LieAlgebra ℂ g] {I : Type*} {C : I → Finset ι} {x w : Ω}
  {π : I → Ω → g →ₗ⁅ℂ⁆ Module.End ℂ V} {D : ∀ i j, Hom ρ (π i x) ρ (π j x)}
  {U : I → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
  {τ : ∀ i, Representation ℂ (FreeMonoid (K ⊕ g)) (U i)}

/-- Normalized values on increasing intervals after a change of
realizations at the vertices.

Blueprint: harish_chandra.standard_transport
-/
theorem IsStandardSystem.transfer (h : IsStandardSystem ρ π C w x D)
    (a : ∀ i, (joint ρ (π i x)).Equiv (τ i)) :
    let T := fun i j ↦ transport (a i) (a j) 1 (D i j)
    (∀ i, T i i = IntertwiningMap.id _) ∧
    (∀ i j, C i ⊆ C j → T i j ≠ 0) ∧
    ∀ i j k, C i ⊆ C j → C j ⊆ C k → T i k = (T j k).comp (T i j) := by
  dsimp only
  refine ⟨fun i ↦ ?_,fun i j hij ↦ ?_,fun i j k hij hjk ↦ ?_⟩
  · rw [h.identity, transport_id]
  · intro ht
    apply (h.regular i j hij).1
    refine DFunLike.ext _ _ fun v ↦ (a j).injective ?_
    have he := DFunLike.congr_fun ht (a i v)
    rw [transport_apply,Representation.Equiv.symm_apply_apply,one_smul] at he
    exact he.trans (map_zero (a j)).symm
  · rw [transport_comp, one_mul, ← h.product i j k hij hjk]

end Langlands.HarishChandra
