import LanglandsLean.RepresentationTheory.HarishChandra.Modules.AdmissibleCommutant
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.Hom

/-! # The scalar of two opposite intertwiners at a simple parameter -/

noncomputable section

open Langlands.RealCoveringGroups Representation

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K V g : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  {G : ComplexAffineGroup K} {ρ : Representation ℂ K V}
  (hG : G.IsReductive) (h : G.IsRational ρ) (ha : G.FiniteMultiplicities ρ)

include hG h ha

/-- On the given compact space every injective compact endomorphism
is automatically bijective.

Blueprint: harish_chandra.simple_parameter
-/
theorem bijective_of_injective_compact (A : ρ.IntertwiningMap ρ)
    (hin : Function.Injective A) : Function.Bijective A := by
  refine ⟨hin, fun v ↦ ?_⟩
  obtain ⟨U, hv, hU⟩ := h.1 v
  have hr : G.IsRational U.toRepresentation :=
    h.in_coordinates U (LinearEquiv.refl ℂ U.toSubmodule)
  have := finite_intertwining hG ha hr
  let i : U.toRepresentation.IntertwiningMap ρ := ⟨U.toSubmodule.subtype, fun _ ↦ rfl⟩
  let L := IntertwiningMap.llcomp U.toRepresentation ρ ρ A
  have hl : Function.Injective L := fun _ _ e ↦
    DFunLike.ext _ _ fun x ↦ hin (DFunLike.congr_fun e x)
  obtain ⟨B, hB⟩ := LinearMap.surjective_of_injective hl i
  exact ⟨B ⟨v,hv⟩, DFunLike.congr_fun hB (⟨v,hv⟩ : U.toSubmodule)⟩

variable [LieRing g] [LieAlgebra ℂ g] {σ δ : g →ₗ⁅ℂ⁆ Module.End ℂ V}
  [(joint ρ σ).IsIrreducible]

/-- At a parameter with simple source, a nonzero morphism between
two extensions of the same compact action is an isomorphism.

Blueprint: harish_chandra.simple_parameter
-/
theorem bijective_at_simple (A : Hom ρ σ ρ δ) (hn : A ≠ 0) : Function.Bijective A :=
  bijective_of_injective_compact hG h ha (Hom.group A)
    ((IsIrreducible.injective_or_eq_zero A).resolve_right hn)

/-- Schur's lemma for an admissible pair module, with no dimension
bound on the underlying vector space.

Blueprint: harish_chandra.simple_parameter
-/
theorem scalar_endomorphism (T : Hom ρ σ ρ σ) : ∃ a : ℂ, ∀ x, T x = a • x := by
  exact scalar_of_admissible hG h ha (π := joint ρ σ)
    (fun k ↦ ⟨FreeMonoid.of (.inl k), rfl⟩) T

/-- Opposite nonzero operators compose in both orders to the same
nonzero scalar at a simple parameter.

Blueprint: harish_chandra.simple_parameter
-/
theorem reverse_scalar (A : Hom ρ σ ρ δ) (B : Hom ρ δ ρ σ) (hA : A ≠ 0) (hB : B ≠ 0) :
    ∃ a : ℂ, a ≠ 0 ∧ (∀ v, B (A v) = a • v) ∧ ∀ w, A (B w) = a • w := by
  have hs := (bijective_at_simple hG h ha A hA).2
  obtain ⟨a, he⟩ := scalar_endomorphism hG h ha (B.comp A)
  change ∀ v, B (A v) = a • v at he
  refine ⟨a, ?_, he, ?_⟩
  · rintro rfl
    apply hB
    refine DFunLike.ext _ _ fun w ↦ ?_
    obtain ⟨v, rfl⟩ := hs w
    exact (he v).trans (zero_smul ℂ _)
  intro w
  obtain ⟨v, rfl⟩ := hs w
  rw [he, map_smul]

end Langlands.HarishChandra
