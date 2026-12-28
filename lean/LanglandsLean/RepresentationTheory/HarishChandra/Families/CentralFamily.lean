import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ParabolicProjection
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.PairProjection

/-! # Central characters on normalized parabolic induction -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p p₁ l l₁ g g₁ : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing p₁] [LieAlgebra ℂ p₁]
  [LieRing l] [LieAlgebra ℂ l] [LieRing l₁] [LieAlgebra ℂ l₁]
  [LieRing g] [LieAlgebra ℂ g] [LieRing g₁] [LieAlgebra ℂ g₁]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {P₁ : HarishChandraPair K g₁} {Q₁ : HarishChandraPair H l₁} {e₁ : PairEmbedding Q₁ P₁}
  {A : Splitting e p} {B : Splitting e₁ p₁}
  {r : g₁ →ₗ⁅ℂ⁆ g} {s : l₁ →ₗ⁅ℂ⁆ l}

variable {Ω V E : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  {ρ : Representation ℂ K V} {τ : Representation ℂ H E}
  {σ : Ω → g →ₗ⁅ℂ⁆ End ℂ V} {d : l →ₗ⁅ℂ⁆ End ℂ E}
  {ν : Ω → LieCharacter ℂ l} {ev : IntertwiningMap (ρ.comp e.i) τ}

set_option maxHeartbeats 1200000 in
/-- Projection of parabolics, with the same compact sections.

Blueprint: harish_chandra.central_family
-/
theorem IsCompactFamily.central (h : IsCompactFamily P A.j A.r ν (fun _ ↦ d) σ ev)
    (hr : IsPairProjection P₁ P r) (hi : e₁.i = e.i)
    (L : ParabolicProjection r s B A)
    (χ : LieCharacter ℂ l₁) (ν₁ : Ω → LieCharacter ℂ l₁)
    (c : Ω → LieCharacter ℂ g₁)
    (hc : ∀ z k X, c z (P₁.adjoint k X) = c z X)
    (h₀ : ∀ z Y, c z (P₁.embedding Y) = 0)
    (ht : ∀ z Y, c z (B.j Y) = χ (B.r Y) + ν₁ z (B.r Y) - ν z (s (B.r Y))) :
    ∃ q : IntertwiningMap (ρ.comp e₁.i) τ, (∀ v, q v = ev v) ∧
      IsCompactFamily P₁ B.j B.r ν₁ (fun _ ↦ centralAction s χ d)
        (fun z ↦ centralAction r (c z) (σ z)) q := by
  let q : IntertwiningMap (ρ.comp e₁.i) τ :=
    ⟨ev.toLinearMap,by rw [hi]; exact ev.isIntertwining'⟩
  refine ⟨q,fun v ↦ rfl,fun z ↦ hr.compatible (h.compatible z) (c z) (hc z) (h₀ z),
    ?_,h.separates,?_⟩
  · intro z Y v
    change ev (σ z (r (B.j Y)) v + c z (B.j Y) • v) =
      d (s (B.r Y)) (ev v) + χ (B.r Y) • ev v +
        (ν₁ z (B.r Y) + halfTrace B.r Y) • ev v
    rw [L.inclusion,map_add,map_smul,h.parabolic,ht]
    change d (A.r (L.u Y)) (ev v) +
      (ν z (A.r (L.u Y)) + halfTrace A.r (L.u Y)) • ev v + _ = _
    rw [L.levi,L.trace]
    simp only [sub_smul,add_smul]
    abel
  · intro f hf
    rw [hr.group,hi] at hf
    exact h.full f hf

end Langlands.HarishChandra.Parabolic
