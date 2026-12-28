import LanglandsLean.RepresentationTheory.HarishChandra.Families.GradingLine

/-! # Parallel lines in the parameter space of a compact family -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p p' l g : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing p'] [LieAlgebra ℂ p']
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {A : Splitting e p} {B : Splitting e p'}
  {Ω : Type*} {ν : Ω → LieCharacter ℂ l} {a : l}



/-- Translating a line leaves the slope unchanged.

Blueprint: harish_chandra.parallel_lines
-/
theorem IsGradingLine.translate [AddCommGroup Ω] [Module ℂ Ω] {u : Ω}
    (h : IsGradingLine e a (fun t : ℂ ↦ ν (t • u)))
    (hν : ∀ Y, ∃ b : Dual ℂ Ω, ∀ z, ν z Y - ν 0 Y = b z) (y : Ω) :
    IsGradingLine e a (fun t : ℂ ↦ ν (y + t • u)) := by
  have hd (Y) (t : ℂ) : ν (y + t • u) Y - ν (y + (0 : ℂ) • u) Y =
      ν (t • u) Y - ν ((0 : ℂ) • u) Y := by
    obtain ⟨b,hb⟩ := hν Y
    simp only [zero_smul,add_zero]
    rw [← sub_sub_sub_cancel_right _ _ (ν 0 Y), hb, hb, hb, map_add,add_sub_cancel_left]
  refine ⟨fun Y ↦ ?_,fun Y ↦ (h.slope Y).trans (hd Y 1).symm,h.compact,h.stabilizer,h.symmetric⟩
  obtain ⟨b,hb⟩ := h.affine Y
  exact ⟨b,fun t ↦ (hd Y t).trans (hb t)⟩

/-- Restriction along an arbitrary map of parameter spaces.

Blueprint: harish_chandra.parallel_lines
-/
theorem IsCompactFamily.pullback {E V Ω' : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V} {τ : Representation ℂ H E}
    {d : Ω → l →ₗ⁅ℂ⁆ End ℂ E} {q : Representation.IntertwiningMap (ρ.comp e.i) τ}
    {σ : Ω → g →ₗ⁅ℂ⁆ End ℂ V}
    (h : IsCompactFamily P A.j A.r ν d σ q) (f : Ω' → Ω) :
    IsCompactFamily P A.j A.r (ν ∘ f) (d ∘ f) (σ ∘ f) q :=
  ⟨fun t ↦ h.compatible (f t),fun t ↦ h.parabolic (f t),h.separates,h.full⟩

end Langlands.HarishChandra.Parabolic
