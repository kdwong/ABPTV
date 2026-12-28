import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RegularDirection
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactSymbols
import LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetScalars

/-! # First derivatives on the compact realization -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p p' l g : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing p'] [LieAlgebra ℂ p']
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {A : Splitting e p} {B : Splitting e p'}
  {ν : ℂ → LieCharacter ℂ l} {η : Dual ℂ g}

  {E V : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ End ℂ E}
  {q : Representation.IntertwiningMap (ρ.comp e.i) τ}
  {σ : ℂ → g →ₗ⁅ℂ⁆ End ℂ V}
  (h : IsCompactFamily P A.j A.r ν (fun _ ↦ d) σ q)
  (hη : IsRegularDirection A B ν η)

set_option quotPrecheck false
local notation "M" => ((σ 1).toLinearMap - (σ 0).toLinearMap)

include h

private theorem same_compact (Z : P.group.Lie) :
    σ 1 (P.embedding Z) = σ 0 (P.embedding Z) :=
  P.group.differential_unique ((h.compatible 1).2.2 Z) ((h.compatible 0).2.2 Z)

/-- The compact derivative is independent of the parameter.

Blueprint: harish_chandra.radical_multipliers
-/
theorem IsCompactFamily.linear_compact (Z : P.group.Lie) (X : g) :
    ⁅σ 0 (P.embedding Z),M X⁆ = M ⁅P.embedding Z,X⁆ := by
  change ⁅σ 0 (P.embedding Z),σ 1 X - σ 0 X⁆ = σ 1 _ - σ 0 _
  rw [lie_sub,LieHom.map_lie,LieHom.map_lie,same_compact h]

include hη

/-- Evaluation reads off the direction of the character.

Blueprint: harish_chandra.radical_multipliers
-/
theorem IsCompactFamily.linear_evaluation (X : g) (v : V) :
    q (M X v) = η X • q v := by
  obtain ⟨Y,Z,rfl⟩ := A.sum X
  change q (σ 1 _ v - σ 0 _ v) = _
  rw [map_add (σ 1),map_add (σ 0),same_compact h,LinearMap.add_apply,
    LinearMap.add_apply,add_sub_add_right_eq_sub,map_sub,h.parabolic,h.parabolic,
    map_add,hη.source,hη.compact,add_zero]
  change d (A.r Y) (q v) + (ν 1 (A.r Y) + halfTrace A.r Y) • q v -
    (d (A.r Y) (q v) + (ν 0 (A.r Y) + halfTrace A.r Y) • q v) = _
  rw [add_sub_add_left_eq_sub,← sub_smul,add_sub_add_right_eq_sub]

/-- The linear part is scalar at evaluation after arbitrary compact derivatives.

Blueprint: harish_chandra.radical_multipliers
-/
theorem IsCompactFamily.linear_jet (X : g) :
    M X ∈ Jet.multipliers (σ 0) P.embedding q.toLinearMap :=
  Jet.linear_symbol M (fun Y ↦ ⟨η Y,h.linear_evaluation hη Y⟩) h.linear_compact X

private theorem at_compact (X : g) (v : V) (k : K) :
    q (ρ k (M X v)) = η (P.adjoint k X) • q (ρ k v) := by
  change q (ρ k (σ 1 X v - σ 0 X v)) = _
  rw [map_sub (ρ k),(h.compatible 1).2.1,(h.compatible 0).2.1]
  exact h.linear_evaluation hη _ _

/-- The multipliers commute at all compact translates of evaluation.

Blueprint: harish_chandra.radical_multipliers
-/
theorem IsCompactFamily.linear_commute (X Y : g) (v : V) :
    M X (M Y v) = M Y (M X v) := by
  apply sub_eq_zero.mp
  refine h.separates _ fun k ↦ ?_
  rw [map_sub,map_sub,at_compact h hη,at_compact h hη,at_compact h hη,at_compact h hη,
    smul_comm,sub_self]

/-- Evaluation of a derivative applied to a radical multiplier.

Blueprint: harish_chandra.radical_multipliers
-/
theorem IsCompactFamily.linear_slope (Y X : B.r.ker) (U : p) (Z : P.group.Lie)
    (he : B.radicalMap Y = A.j U + P.embedding Z) (v : V) :
    q (σ 0 (B.radicalMap Y) (M (B.radicalMap X) v)) =
      η ⁅P.embedding Z,B.radicalMap X⁆ • q v := by
  have hz (w : V) : q (M (B.radicalMap X) w) = 0 := by
    rw [h.linear_evaluation hη,hη.radical,zero_smul]
  have hm : σ 0 (P.embedding Z) (M (B.radicalMap X) v) =
      M ⁅P.embedding Z,B.radicalMap X⁆ v + M (B.radicalMap X) (σ 0 (P.embedding Z) v) :=
    sub_eq_iff_eq_add.mp (LinearMap.congr_fun (h.linear_compact Z (B.radicalMap X)) v)
  rw [he,map_add,LinearMap.add_apply,map_add,h.parabolic,hz,map_zero,zero_add,
    hm,map_add,hz,add_zero,h.linear_evaluation hη]

end Langlands.HarishChandra.Parabolic
