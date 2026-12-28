import LanglandsLean.RepresentationTheory.HarishChandra.Families.InducedWallFamily

/-! # Exact induction of the normalized wall value -/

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
  {d b : ℂ → l →ₗ⁅ℂ⁆ End ℂ E} {σ δ : Ω → g →ₗ⁅ℂ⁆ End ℂ V}
  {r q : IntertwiningMap (ρ.comp e.i) η}

  [AddCommGroup Ω] [Module ℂ Ω] {ι : Type*} {α : ι → Dual ℂ Ω} {w x : Ω}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1700000 in
/-- The normalization of an adjacent value selects a unique regular operator in
the inducing Levi. Outer evaluation is the ordinary induction of that operator.

Blueprint: harish_chandra.induced_line_value
-/
theorem induced_line_value (i : ι) (hw : ∀ j, α j w = 1)
    (h : IsCompactFamily P A.j A.r ν (d ∘ α i) σ r)
    (k : IsCompactFamily P A.j A.r ν (b ∘ α i) δ q)
    (ha : P.group.FiniteMultiplicities ρ) (hd : IsGKModule Q η (d (α i x)))
    (hs : {z | ¬(joint η (d z)).IsIrreducible}.Countable)
    {T : Hom η (d (α i x)) η (b (α i x))} (hn : T ≠ 0)
    (ht : IsLineSpecialization (α i x) d b T)
    {U : Hom ρ (σ x) ρ (δ x)}
    (hu : ∀ V : Hom ρ (σ x) ρ (δ x), IsRegularAlong w x σ δ V → ∃! c : ℂ, V = c • U) :
    ∃! S : Hom η (d (α i x)) η (b (α i x)),
      S ≠ 0 ∧ IsLineSpecialization (α i x) d b S ∧ ∀ v, q (U v) = S (r v) := by
  obtain ⟨V,hV,hreg,he⟩ := induced_wall_family_at i (hw i) h k ha hd hs hn ht
  obtain ⟨c,hc,_⟩ := hu V (hreg.regular P.reductive (h.compatible x).1 ha hw)
  have hc₀ : c ≠ 0 := fun hz ↦ hV (by rw [hc,hz,zero_smul])
  have hf (v) : q (U v) = (c⁻¹ • T) (r v) := by
    have hg : c • q (U v) = T (r v) := by
      rw [← map_smul]
      exact (congrArg q (DFunLike.congr_fun hc.symm v)).trans (he v)
    change q (U v) = c⁻¹ • T (r v)
    rw [← hg,inv_smul_smul₀ hc₀]
  refine ⟨c⁻¹ • T,⟨?_,ht.smul _,hf⟩,?_⟩
  · intro h₀
    apply hn
    rw [← smul_inv_smul₀ hc₀ T,h₀,smul_zero]
  · rintro S ⟨_,_,hS⟩
    refine DFunLike.ext _ _ fun u ↦ ?_
    obtain ⟨v,rfl⟩ := compact_induced_onto h x hd u
    exact (hS v).symm.trans (hf v)

end Langlands.HarishChandra.Parabolic
