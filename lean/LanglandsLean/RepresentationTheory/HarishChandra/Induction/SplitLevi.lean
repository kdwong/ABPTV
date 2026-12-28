import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.CompactDifferential
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.PairActions

/-! # Trivial extension across the split component of a minimal Levi -/

noncomputable section

open Langlands.RealCoveringGroups Representation

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {C m E I : Type*} [Group C] [LieRing m] [LieAlgebra ℂ m]
  [AddCommGroup E] [Module ℂ E] {M : HarishChandraPair C m}
  {Y : I → m} {τ : Representation ℂ C E}

/-- The minimal Levi is the direct sum of the compact algebra
and a fixed central split summand.

Blueprint: harish_chandra.split_levi
-/
structure IsSplitLevi (M : HarishChandraPair C m) (Y : I → m) : Prop where
  central : ∀ y (X : m), ⁅Y y,X⁆ = 0
  fixed : ∀ k y, M.adjoint k (Y y) = Y y
  sum : ∀ X, ∃ Z y, X = M.embedding Z + Y y
  projection : ∃ p : m →ₗ[ℂ] M.group.Lie, (∀ Z, p (M.embedding Z) = Z) ∧ ∀ y, p (Y y) = 0

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 910000 in
/-- A simple compact representation extends with zero split action.

Blueprint: harish_chandra.split_extension
-/
theorem IsSplitLevi.trivial_extension (h : IsSplitLevi M Y)
    [Module.Finite ℂ E] (hτ : M.group.IsRational τ) [τ.IsIrreducible] :
    M.group.FiniteMultiplicities τ ∧ ∃ d : m →ₗ⁅ℂ⁆ Module.End ℂ E,
      IsGKModule M τ d ∧ (joint τ d).IsIrreducible ∧ ∀ y, d (Y y) = 0 := by
  constructor
  · intro F _ _ _ π _ _
    exact Module.Finite.of_injective (IntertwiningMap.toLinearMapl π τ)
      (fun f g hf ↦ DFunLike.ext _ _ (LinearMap.congr_fun hf))
  obtain ⟨p,hp,hy⟩ := h.projection
  let L := (compactDifferential hτ).comp p
  have hk (Z) : L (M.embedding Z) = compactDifferential hτ Z := by
    rw [LinearMap.comp_apply,hp]
  have hz (y) : L (Y y) = 0 := by rw [LinearMap.comp_apply,hy,map_zero]
  have hc (k X v) : τ k (L X v) = L (M.adjoint k X) (τ k v) := by
    obtain ⟨Z,y,rfl⟩ := h.sum X
    obtain ⟨W,hw,hw'⟩ := M.equivariant k Z
    rw [map_add,map_add,h.fixed,← hw',map_add,hz,add_zero,add_zero,hk,hk]
    exact (compactDifferential_conjugate hτ k Z W hw v).symm
  have hl (X B : m) : L ⁅X,B⁆ = ⁅L X,L B⁆ := by
    obtain ⟨Z,y,rfl⟩ := h.sum X
    rw [add_lie,h.central,add_zero,map_add,hz,add_zero,hk,LieRing.of_associative_ring_bracket]
    apply LinearMap.ext
    intro v
    exact (eq_sub_of_add_eq (differentiate_covariance (P := M) hτ L hc Z B v).symm)
  let d : m →ₗ⁅ℂ⁆ Module.End ℂ E := ⟨L,fun {X B} ↦ hl X B⟩
  refine ⟨d,⟨hτ,hc,?_⟩,?_,hz⟩
  · intro Z
    change M.group.HasDifferential τ Z (L (M.embedding Z))
    rw [hk]
    exact compactDifferential_spec hτ Z
  have : Nontrivial (Subrepresentation (joint τ d)) :=
    ⟨⟨⊥,⊤,fun he ↦ (bot_ne_top : (⊥ : Subrepresentation τ) ≠ ⊤)
      (by have h' := congrArg Subrepresentation.toSubmodule he; exact Subrepresentation.toSubmodule_injective h')⟩⟩
  constructor
  intro S
  let T : Subrepresentation τ := ⟨S.toSubmodule,
    fun k _ hv ↦ S.apply_mem_toSubmodule (FreeMonoid.of (.inl k)) hv⟩
  rcases eq_bot_or_eq_top T with he | he
  · exact Or.inl (by have h' := congrArg Subrepresentation.toSubmodule he; exact Subrepresentation.toSubmodule_injective h')
  exact Or.inr (by have h' := congrArg Subrepresentation.toSubmodule he; exact Subrepresentation.toSubmodule_injective h')

end Langlands.HarishChandra
