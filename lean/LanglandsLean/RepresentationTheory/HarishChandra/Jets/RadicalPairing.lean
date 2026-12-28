import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RegularDirection
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.OppositeDecomposition

/-! # The first derivative form in the opposite radical -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p p' l g : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing p'] [LieAlgebra ℂ p']
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  (A : Splitting e p) (B : Splitting e p')
  (ν : ℂ → LieCharacter ℂ l) (η : Dual ℂ g)

variable {A B η ν} {a : l}

set_option maxHeartbeats 920000 in
/-- The mixed derivative on the opposite radical is independent of
the choice of compact part and is nondegenerate.

Blueprint: harish_chandra.radical_pairing
-/
theorem IsRegularDirection.pairing (h : IsRegularDirection A B ν η)
    (ho : Opposite A B a) :
    ∃ C : B.r.ker →ₗ[ℂ] Dual ℂ B.r.ker, Function.Injective C ∧
      ∀ Y X : B.r.ker, ∀ U Z, B.radicalMap Y = A.j U + P.embedding Z →
        C Y X = η ⁅P.embedding Z,B.radicalMap X⁆ := by
  obtain ⟨c,hc⟩ := A.compact_part
  let C : B.r.ker →ₗ[ℂ] Dual ℂ B.r.ker :=
    { toFun := fun Y ↦ (η.comp (ad ℂ g (P.embedding (c (B.radicalMap Y))))).comp
        B.radicalMap.toLinearMap
      map_add' := fun X Y ↦ LinearMap.ext fun Z ↦ by
        simp only [map_add,LinearMap.comp_apply,LinearMap.add_apply]
      map_smul' := fun b X ↦ LinearMap.ext fun Y ↦ by
        simp only [map_smul,LinearMap.comp_apply,LinearMap.smul_apply,RingHom.id_apply] }
  have he (Y X : B.r.ker) (U : p) (Z : P.group.Lie)
      (hz : B.radicalMap Y = A.j U + P.embedding Z) :
      C Y X = η ⁅P.embedding Z,B.radicalMap X⁆ := by
    obtain ⟨V,hv⟩ := hc (B.radicalMap Y)
    have hh : A.j (U-V) = P.embedding (c (B.radicalMap Y)-Z) := by
      rw [map_sub,map_sub,sub_eq_sub_iff_add_eq_add]
      exact (hz.symm.trans hv).trans (add_comm _ _)
    obtain ⟨T,_,ht⟩ := A.intersection _ _ hh
    have hu := h.bracket.2 (B.t (Q.embedding T)) X.val
    rw [B.jt,← e.compatible,ht,map_sub,sub_lie,map_sub,sub_eq_zero] at hu
    exact hu
  refine ⟨C,LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr ?_),he⟩
  intro Y hY
  have hz : C Y = 0 := hY
  obtain ⟨U,Z,hz'⟩ := A.sum (B.radicalMap Y)
  have hx (X : B.r.ker) : η ⁅A.j U,B.radicalMap X⁆ = 0 := by
    have hi : η ⁅B.radicalMap Y,B.radicalMap X⁆ = 0 := h.bracket.2 _ _
    rw [hz',add_lie,map_add,← he Y X U Z hz',hz,LinearMap.zero_apply,add_zero] at hi
    exact hi
  obtain ⟨T,hT⟩ := h.regular (A.j U) (by
    intro X
    obtain ⟨f,hf⟩ := ho.symm.decomposition
    obtain ⟨⟨V,W⟩,rfl⟩ := f.surjective X
    rw [hf,lie_add,map_add,h.bracket.1,zero_add]
    exact hx W)
  have hs : B.j (Y.val - B.t T) = P.embedding Z := by
    rw [map_sub,B.jt]
    change B.radicalMap Y - e.b T = _
    rw [hz',hT,add_sub_cancel_left]
  obtain ⟨s,hs',_⟩ := B.intersection _ _ hs
  have hy : Y.val = B.t (Q.embedding s + T) := by
    rw [map_add,hs',sub_add_cancel]
  have ht := LieHom.mem_ker.mp Y.property
  rw [hy,B.rt] at ht
  exact Subtype.ext (hy.trans (by rw [ht,map_zero]; rfl))

end Langlands.HarishChandra.Parabolic
