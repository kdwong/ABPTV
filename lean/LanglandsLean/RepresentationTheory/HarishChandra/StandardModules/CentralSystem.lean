import LanglandsLean.RepresentationTheory.HarishChandra.Modules.CentralAction
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.StandardSystem

/-! # Standard operators and scalar extension -/

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g g₁ V W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] [LieRing g₁] [LieAlgebra ℂ g₁]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ K V} {τ : Representation ℂ K W}
  {σ : g →ₗ⁅ℂ⁆ End ℂ V} {δ : g →ₗ⁅ℂ⁆ End ℂ W}
  {r : g₁ →ₗ⁅ℂ⁆ g}

/-- Scalar uniqueness descends and ascends with the underlying map.

Blueprint: harish_chandra.central_system
-/
theorem central_line (hr : Function.Surjective r) {c : LieCharacter ℂ g₁}
    (T : Hom ρ σ τ δ) (U : Hom ρ (centralAction r c σ) τ (centralAction r c δ))
    (h : ∃! z : ℂ, descendHom hr U = z • T) :
    ∃! z : ℂ, U = z • centralHom r c T := by
  obtain ⟨z,hz,hu⟩ := h
  exact ⟨z,DFunLike.ext _ _ (fun v ↦ DFunLike.congr_fun hz v),
    fun t ht ↦ hu t (DFunLike.ext _ _ (fun v ↦ DFunLike.congr_fun ht v))⟩

variable {Ω J ι : Type*} [AddCommGroup Ω] [Module ℂ Ω]
  {C : J → Finset ι} {x w : Ω}
  {π : J → Ω → g →ₗ⁅ℂ⁆ End ℂ V}
  {D : ∀ i j, Hom ρ (π i x) ρ (π j x)}

set_option maxHeartbeats 1200000 in
/-- The equations on the generic set and each regular value are unchanged.

Blueprint: harish_chandra.central_system
-/
theorem IsStandardSystem.central (h : IsStandardSystem ρ π C w x D)
    (hr : Function.Surjective r) (c : Ω → LieCharacter ℂ g₁) :
    IsStandardSystem ρ (fun i z ↦ centralAction r (c z) (π i z)) C w x
      (fun i j ↦ centralHom r (c x) (D i j)) := by
  constructor
  · intro i j hij
    obtain ⟨hn,⟨S,hS,A,hA,hv⟩,hu⟩ := h.regular i j hij
    refine ⟨fun he ↦ hn (DFunLike.ext _ _ (fun v ↦ DFunLike.congr_fun he v)),
      ⟨S,hS,A,?_,hv⟩,?_⟩
    · exact fun z hz ↦ central_lie r (c z) (T := (A z).toLinearMap) (hA z hz)
    rintro U ⟨R,hR,B,hB,hb⟩
    refine central_line hr (D i j) U (hu _ ⟨R,hR,B,?_,hb⟩)
    exact fun z hz ↦ descend_lie hr (c := c z) (T := (B z).toLinearMap) (hB z hz)
  · intro i
    exact DFunLike.ext _ _ fun v ↦ DFunLike.congr_fun (h.identity i) v
  · intro i j k hij hjk
    exact DFunLike.ext _ _ fun v ↦ DFunLike.congr_fun (h.product i j k hij hjk) v
  obtain ⟨S,A,hd,hrat,hval⟩ := h.cocycle
  exact ⟨S,A,hd,⟨hrat.rational,fun i j z hz ↦
    central_lie r (c z) (T := (A i j z).toLinearMap) (hrat.lie i j z hz),
    hrat.identity,hrat.comp⟩,hval⟩

end Langlands.HarishChandra
