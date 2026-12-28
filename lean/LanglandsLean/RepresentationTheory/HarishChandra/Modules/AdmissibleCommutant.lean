import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.FiniteMultiplicity
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # Schur's lemma for monoid actions containing the compact action -/

noncomputable section

open Langlands.RealCoveringGroups Representation

namespace Langlands.HarishChandra

variable {K V M : Type*} [Group K] [Monoid M] [AddCommGroup V] [Module ℂ V]
  {G : ComplexAffineGroup K} {ρ : Representation ℂ K V}
  (hG : G.IsReductive) (h : G.IsRational ρ) (ha : G.FiniteMultiplicities ρ)

include hG h ha

/-- Admissibility suffices for Schur's lemma for any simple extension.

Blueprint: harish_chandra.admissible_commutant
-/
theorem scalar_of_admissible {π : Representation ℂ M V} [π.IsIrreducible]
    (hk : ∀ k, ∃ m, ρ k = π m) (T : π.IntertwiningMap π) : ∃ a : ℂ, ∀ x, T x = a • x := by
  let A : ρ.IntertwiningMap ρ :=
    ⟨T.toLinearMap,fun k ↦ by
      obtain ⟨m,he⟩ := hk k
      rw [he]
      exact T.isIntertwining' m⟩
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨0, fun x ↦ Subsingleton.elim _ _⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨U, hu, hU⟩ := h.1 v
  have hr : G.IsRational U.toRepresentation :=
    h.in_coordinates U (LinearEquiv.refl ℂ U.toSubmodule)
  have := finite_intertwining hG ha hr
  let i : U.toRepresentation.IntertwiningMap ρ := ⟨U.toSubmodule.subtype, fun _ ↦ rfl⟩
  have : Nontrivial (U.toRepresentation.IntertwiningMap ρ) :=
    ⟨⟨i, 0, fun e ↦ hv (DFunLike.congr_fun e (⟨v, hu⟩ : U.toSubmodule))⟩⟩
  let L := IntertwiningMap.llcomp U.toRepresentation ρ ρ A
  obtain ⟨a, he⟩ := Module.End.exists_eigenvalue L
  obtain ⟨B, hb⟩ := he.exists_hasEigenvector
  let D := T - a • IntertwiningMap.id π
  rcases IsIrreducible.injective_or_eq_zero D with hD | hD
  · apply False.elim
    refine hb.2 (DFunLike.ext _ _ fun x ↦ hD ?_)
    change D (B x) = D 0
    rw [map_zero]
    exact sub_eq_zero.mpr (DFunLike.congr_fun hb.apply_eq_smul x)
  · exact ⟨a, fun x ↦ sub_eq_zero.mp (DFunLike.congr_fun hD x)⟩

end Langlands.HarishChandra
