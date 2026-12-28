import LanglandsLean.RepresentationTheory.HarishChandra.Families.InducedWallFamily

/-! # The equivalence induced by an injective morphism of Levi modules -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {Ω H K p l g V E : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {A : Splitting e p} {ν : Ω → LieCharacter ℂ l}
  {ρ : Representation ℂ K V} {η : Representation ℂ H E}
  {d b : Ω → l →ₗ⁅ℂ⁆ End ℂ E} {σ δ : Ω → g →ₗ⁅ℂ⁆ End ℂ V}
  {r q : IntertwiningMap (ρ.comp e.i) η}
  (h : IsCompactFamily P A.j A.r ν d σ r)
  (k : IsCompactFamily P A.j A.r ν b δ q)

include h k

/-- Induction of an injection is bijective when the outer compact
realization is common to both representations and admissible.

Blueprint: harish_chandra.outer_equivalence
-/
theorem outer_equivalence (ha : P.group.FiniteMultiplicities ρ) (x : Ω)
    (F : Hom η (d x) η (b x)) (hi : Function.Injective F) :
    Nonempty (Representation.Equiv (joint ρ (σ x)) (joint ρ (δ x))) := by
  let T := Hom.group F
  have hr := (h.compatible x).1
  obtain ⟨B,hB⟩ := lift_of_sections e.i q k.separates k.full hr (T.comp r)
  have he (v) : q (B v) = T (r v) := hB v
  have hl := compact_induced_lie h k x T B he (Hom.lie F)
  let U : Hom ρ (σ x) ρ (δ x) := mkHom B.toLinearMap (B.isIntertwining _ _) hl
  have hb : Function.Bijective B := by
    apply bijective_of_injective_compact P.reductive hr ha
    intro v u hu
    apply sub_eq_zero.mp
    refine h.separates _ fun a ↦ hi ?_
    change T (r (ρ a (v-u))) = T 0
    rw [← he,B.isIntertwining,map_sub,hu,sub_self,map_zero,map_zero,map_zero]
  exact ⟨U.ofBijective hb⟩

end Langlands.HarishChandra.Parabolic
