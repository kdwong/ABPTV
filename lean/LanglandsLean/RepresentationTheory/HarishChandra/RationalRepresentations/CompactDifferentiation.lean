import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.CompactDifferential

/-! # The compact differential on finite submodules -/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Casimir

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V}

variable {G : ComplexAffineGroup K}

/-- Finite-dimensional compact submodules are rational.

Blueprint: harish_chandra.compact_differentiation
-/
theorem finite_rational (h : G.IsRational ρ) (U : Subrepresentation ρ)
    [Module.Finite ℂ U.toSubmodule] : G.IsRational U.toRepresentation := by
  refine ⟨fun _ ↦ ⟨⊤,trivial,inferInstance⟩,fun v l ↦ ?_⟩
  obtain ⟨L,hL⟩ := l.exists_extend
  obtain ⟨a,ha⟩ := h.2 v.val L
  exact ⟨a,fun k ↦ (ha k).trans (LinearMap.congr_fun hL (U.toRepresentation k v))⟩

/-- The inclusion differentiates to the inclusion.

Blueprint: harish_chandra.compact_differentiation
-/
theorem differential_submodule (h : G.IsRational ρ) (U : Subrepresentation ρ)
    [Module.Finite ℂ U.toSubmodule] (z : G.Lie) (v : U.toSubmodule) :
    (compactDifferential (finite_rational h U) z v).val = compactDifferential h z v.val := by
  apply sub_eq_zero.mp
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun l ↦ ?_
  obtain ⟨a,ha,he⟩ := compactDifferential_spec (finite_rational h U) z v
    (l.comp U.toSubmodule.subtype)
  obtain ⟨b,hb,hf⟩ := compactDifferential_spec h z v.val l
  have hab : a = b := G.separates fun k ↦ (ha k).trans (hb k).symm
  rw [map_sub,← hf,← hab,he]
  exact sub_self _

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {P : HarishChandraPair K g}
  {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- The same action is induced by the image in the ambient Lie algebra.

Blueprint: harish_chandra.compact_differentiation
-/
theorem restricted_differential (h : IsGKModule P ρ σ) (U : Subrepresentation ρ)
    [Module.Finite ℂ U.toSubmodule] (z : P.group.Lie) (v : U.toSubmodule) :
    (compactDifferential (finite_rational h.1 U) z v).val = σ (P.embedding z) v.val := by
  rw [differential_submodule h.1, P.group.differential_unique
    (compactDifferential_spec h.1 z) (h.2.2 z)]

end Langlands.HarishChandra.Casimir
