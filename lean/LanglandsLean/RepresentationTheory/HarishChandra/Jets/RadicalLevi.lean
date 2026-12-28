import LanglandsLean.RepresentationTheory.HarishChandra.Jets.RadicalAction
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.OppositeAction
import LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetLevi

/-! # The Levi equations on the opposite side -/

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

variable {ι : Type*} [Fintype ι] {C : B.r.ker →ₗ[ℂ] Dual ℂ B.r.ker}
  {f z : ι → B.r.ker} {a : l}

local notation "J" => (Jet.coefficient S T f z q.toLinearMap)
local notation "N" => (fun t : ℂ ↦ action B.r (ν t) d)

include h hη

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Levi equation in every order with the normalized opposite action.

Blueprint: harish_chandra.radical_levi
-/
theorem IsCompactFamily.radical_levi [HasCentralRadical ℂ g] [HasCentralRadical ℂ l]
    (ho : Opposite A B a) (ha : Jet.IsAffineAction S T q.toLinearMap C)
    (b : Jet.IsDualPair C f z) (n : ℕ) (Y : l) (v : V) :
    J n (σ 0 (B.j (B.t Y)) v) + J (n+1) ((σ 1 (B.j (B.t Y)) - σ 0 (B.j (B.t Y))) v) =
      N 0 (B.t Y) (J n v) + (N 1 (B.t Y) - N 0 (B.t Y)) (J (n+1) v) := by
  have := B.radical_finite
  let y := LieModule.toEnd ℂ p' B.r.ker (B.t Y)
  obtain ⟨ht,hr,hd⟩ := h.jet_space hη
  obtain ⟨hc,hy⟩ := B.radical_derivation Y
  have he (t : ℂ) (X : B.r.ker) :
      ⁅σ t (B.j (B.t Y)),σ t (B.radicalMap X)⁆ = σ t (B.radicalMap (y X)) := by
    rw [B.jt,← (σ t).map_lie,hc]
  have hq (t : ℂ) (w : V) :
      q (σ t (B.j (B.t Y)) w) = action A.r (ν t) d (A.t Y) (q w) := by
    rw [B.jt,← A.jt,h.parabolic]
  have hu := Jet.evaluation_trace (D := D₀) (D' := D₁) ha b R ht hr hd ho.radical_trace y hy
    _ _ _ _ (hq 0) (hq 1) (he 0) (he 1) n v
  rw [hu,ho.action_shift,(hη.action_difference d).1,(hη.action_difference d).2,A.jt,B.jt]

end Langlands.HarishChandra.Parabolic
