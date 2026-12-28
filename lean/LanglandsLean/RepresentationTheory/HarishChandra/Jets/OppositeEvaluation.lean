import LanglandsLean.RepresentationTheory.HarishChandra.Jets.RadicalCompact
import LanglandsLean.RepresentationTheory.HarishChandra.Jets.RadicalLevi
import LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetFrame
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.FormalHom

/-! # Formal evaluation for the opposite parabolic -/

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

local notation "D₀" => ((σ 0).comp B.radicalMap)
local notation "D₁" => ((σ 1).comp B.radicalMap)
local notation "S" => ((Jet.precomposition E).comp (D₀).toLinearMap)
local notation "T" => ((Jet.precomposition E).comp ((D₁).toLinearMap - (D₀).toLinearMap))
local notation "R" => (Jet.multipliers (σ 0) P.embedding q.toLinearMap)

variable {a : l}

include h hη

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The nilradical and Levi equations give a solution at the opposite
parabolic, with initial coefficient the given evaluation.

Blueprint: harish_chandra.opposite_evaluation
-/
theorem IsCompactFamily.opposite_evaluation [HasCentralRadical ℂ g] [HasCentralRadical ℂ l]
    (ho : Opposite A B a) (hn : q.toLinearMap ≠ 0) :
    ∃ F : ℕ → Representation.IntertwiningMap (ρ.comp e.i) τ, F 0 = q ∧
      IsFormalHom (fun t ↦ (σ t).comp B.j) (fun t ↦ action B.r (ν t) d) F := by
  have := B.radical_finite
  obtain ⟨C,hi,hc⟩ := hη.pairing ho
  let f := finBasis ℂ B.r.ker
  obtain ⟨z,b⟩ := Jet.exists_dual_pair hi f
  have ha := h.radical_action hη hc
  let u := Jet.coefficient S T f z q.toLinearMap
  let F (n : ℕ) : Representation.IntertwiningMap (ρ.comp e.i) τ :=
    ⟨u n,fun k ↦ LinearMap.ext (h.radical_compact hn ha b n k)⟩
  have h₀ : F 0 = q := DFunLike.ext _ _ fun _ ↦ rfl
  let π := fun t : ℂ ↦ action B.r (ν t) d
  refine ⟨F,h₀,?_,?_⟩
  · intro X v
    rw [h₀]
    change q (M (B.j X) v) = _
    rw [h.linear_evaluation hη]
    exact ((hη.action_difference d).2 X (q v)).symm
  · intro n X v
    have hrad (Z : B.r.ker) :
        u n (σ 0 (B.j Z.val) v) + u (n+1) ((σ 1 (B.j Z.val) - σ 0 (B.j Z.val)) v) =
        π 0 Z.val (u n v) + (π 1 Z.val - π 0 Z.val) (u (n+1) v) := by
      have he : u (n+1) ((σ 1 (B.j Z.val) - σ 0 (B.j Z.val)) v) =
          -u n (σ 0 (B.j Z.val) v) := LinearMap.congr_fun (ha.coefficient_eq b n Z) v
      rw [he,add_neg_cancel]
      simp only [π,LinearMap.sub_apply,ho.radical_zero,sub_zero,add_zero]
    let Z : B.r.ker := ⟨X - B.t (B.r X),LieHom.mem_ker.mpr (by rw [map_sub,B.rt,sub_self])⟩
    have hx : X = Z.val + B.t (B.r X) := (sub_add_cancel _ _).symm
    have hl := h.radical_levi hη ho ha b n (B.r X) v
    change u n (σ 0 (B.j X) v) + u (n+1) ((σ 1 (B.j X) - σ 0 (B.j X)) v) =
      π 0 X (u n v) + (π 1 X - π 0 X) (u (n+1) v)
    rw [hx]
    simp only [map_add,add_sub_add_comm,LinearMap.add_apply]
    rw [add_add_add_comm,hrad,hl]
    exact add_add_add_comm _ _ _ _

end Langlands.HarishChandra.Parabolic
