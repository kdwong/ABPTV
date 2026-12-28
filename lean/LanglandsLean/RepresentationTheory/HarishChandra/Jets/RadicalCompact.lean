import LanglandsLean.RepresentationTheory.HarishChandra.Jets.RadicalAction
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RadicalAdjoint
import LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetCompact

/-! # The compact Levi action on the formal evaluations -/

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

include h

/-- Full compact Levi equivariance, including all components.

Blueprint: harish_chandra.radical_compact
-/
theorem IsCompactFamily.radical_compact (hn : q.toLinearMap ≠ 0)
    (ha : Jet.IsAffineAction S T q.toLinearMap C) (b : Jet.IsDualPair C f z)
    (n : ℕ) (u : H) (v : V) : J n (ρ (e.i u) v) = τ u (J n v) := by
  obtain ⟨α,hs,he⟩ := B.radical_adjoint u
  have hd (t : ℂ) (X : B.r.ker) (w : V) : ρ (e.i u)⁻¹ (σ t (B.radicalMap (α X)) w) =
      σ t (B.radicalMap X) (ρ (e.i u)⁻¹ w) := by
    rw [(h.compatible t).2.1,he,
      ← End.mul_apply (P.adjoint (e.i u)⁻¹) (P.adjoint (e.i u)),← map_mul,
      inv_mul_cancel,map_one,End.one_apply]
  have hk (w : V) : ρ (e.i u)⁻¹ (ρ (e.i u) w) = w := by
    rw [← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply]
  have hq (w : V) : τ u (q (ρ (e.i u)⁻¹ w)) = q w := by
    rw [← q.isIntertwining _ _]
    change q (ρ (e.i u) (ρ (e.i u)⁻¹ w)) = q w
    rw [← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply]
  exact Jet.evaluation_equivariant (D := D₀) (D' := D₁) ha b hn α hs
    (ρ (e.i u)) (ρ (e.i u)⁻¹) (τ u) hk hq (hd 0) (hd 1) n v

end Langlands.HarishChandra.Parabolic
