import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.RegularSections
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactDefect
import LanglandsLean.RepresentationTheory.HarishChandra.Families.CentralTranslate

/-! # Passing the infinitesimal identities to polynomial sections -/

noncomputable section

open Module Langlands.RealCoveringGroups Representation

namespace Langlands.HarishChandra

variable {K V M : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M]
  {ρ : Representation ℂ K V} {g : (ℂ → V) →ₗ[ℂ] M}
  {R : Submodule ℂ M} {T : End ℂ M} {F : Submodule ℂ M}

namespace regularSections

attribute [local instance 100] LieRing.ofAssociativeRing

/-- First order identities on constants suffice on all polynomial sections.

Blueprint: harish_chandra.section_relations
-/
theorem relation (hg : ∀ x : ℂ → V, g (fun t ↦ t • x t) = T (g x))
    (L B : End ℂ V)
    (hh : ∀ v, g (fun _ ↦ L v) + T (g (fun _ ↦ B v)) ∈ (regularSpan T F).map T)
    {x : ℂ → V} (hx : x ∈ polynomialVectors V) :
    g (fun t ↦ L (x t)) + T (g (fun t ↦ B (x t))) ∈ (regularSpan T F).map T := by
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨n,v,rfl⟩ := h
    induction n with
    | zero => simpa only [pow_zero,one_smul] using hh v
    | succ n ih =>
      simp only [pow_succ',mul_smul,map_smul] at ih ⊢
      rw [hg (fun t ↦ t ^ n • L v),hg (fun t ↦ t ^ n • B v),← map_add]
      exact Submodule.mem_map_of_mem (regularSpan.stable ih)
  | zero =>
    have h : (fun _ : ℂ ↦ (0 : V)) = 0 := rfl
    simp only [Pi.zero_apply,map_zero,h,add_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have h (A : End ℂ V) : (fun t ↦ A ((x+y) t)) =
        (fun t ↦ A (x t)) + (fun t ↦ A (y t)) := funext fun _ ↦ map_add _ _ _
    rw [h,h,map_add,map_add,map_add,add_add_add_comm]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have h (A : End ℂ V) : (fun t ↦ A ((c • x) t)) =
        c • (fun t ↦ A (x t)) := funext fun _ ↦ map_smul _ _ _
    rw [h,h,map_smul,map_smul,map_smul,← smul_add]
    exact Submodule.smul_mem _ _ hx

/-- Differentiating compact translates preserves the regularity bound.

Blueprint: harish_chandra.section_relations
-/
theorem compact_differential {l : Type*} [LieRing l] [LieAlgebra ℂ l]
    {P : HarishChandraPair K l} {σ : l →ₗ⁅ℂ⁆ End ℂ V} (h : IsGKModule P ρ σ)
    {x : ℂ → V} (hx : x ∈ regularSections ρ g R) (Z : P.group.Lie) :
    g (fun t ↦ σ (P.embedding Z) (x t)) ∈ R := by
  obtain ⟨U,hU,hu⟩ := polynomialVectors.finite hx.1
  exact central_translate_span (P := σ (P.embedding Z)) (h.1.semisimple P.reductive)
    (fun L ↦ compact_differential_map h h L Z) x U hu (R.comap g) hx.2

end regularSections

end Langlands.HarishChandra
