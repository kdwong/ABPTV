import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.CountableSections
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.CountableSpan
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.StandardFiniteness
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.IsCompactFamily

/-! # Countable dimension of any compact realization of induction -/

noncomputable section

open Langlands.RealCoveringGroups Module LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K l g E V : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l}
  {ρ : Representation ℂ K V} {τ : Representation ℂ H E}
  {d : l →ₗ⁅ℂ⁆ End ℂ E} {σ : g →ₗ⁅ℂ⁆ End ℂ V}
  {i : H →* K} {q : IntertwiningMap (ρ.comp i) τ}

/-- Countability requires no finite generation theorem for parabolic
induction. Irreducibility on the Levi and separation by compact translates suffice.

Blueprint: harish_chandra.countable_induction
-/
theorem countable_of_evaluation (h : IsGKModule P ρ σ)
    (hτ : IsGKModule Q τ d) [(joint τ d).IsIrreducible]
    (hs : ∀ v, (∀ k, q (ρ k v) = 0) → v = 0) :
    ∃ S : Set V, S.Countable ∧ Submodule.span ℂ S = ⊤ := by
  have := Q.finite
  have hg := finite_generation_of_greatest hτ ⊥
    ⟨bot_ne_top,fun C hc ↦ ((eq_bot_or_eq_top C).resolve_right hc).le⟩
  obtain ⟨T,hT,ht⟩ := countable_sections P.group (countable_span hg)
  let a : V →ₗ[ℂ] (K → E) := LinearMap.pi fun k ↦ q.toLinearMap.comp (ρ k)
  obtain ⟨b,hb⟩ := a.exists_leftInverse_of_injective (by
    refine bot_unique fun v hv ↦ hs v fun k ↦ ?_
    exact congrFun (LinearMap.mem_ker.mp hv) k)
  refine ⟨b '' T,hT.image _,top_unique fun v _ ↦ ?_⟩
  rw [← Submodule.map_span]
  have hx := compact_section h i τ q.toLinearMap (q.isIntertwining _ _) v
  exact ⟨a v,ht (a v) hx.finite hx.regular,LinearMap.congr_fun hb v⟩

/-- In particular the common compact space has a countable spanning
set independently of any parameter.

Blueprint: harish_chandra.countable_induction
-/
theorem IsCompactFamily.countable {p Ω : Type*} [LieRing p] [LieAlgebra ℂ p]
    {j : p →ₗ⁅ℂ⁆ g} {r : p →ₗ⁅ℂ⁆ l}
    {ν : Ω → LieCharacter ℂ l} {δ : Ω → g →ₗ⁅ℂ⁆ End ℂ V}
    (hc : IsCompactFamily P j r ν (fun _ ↦ d) δ q)
    (hτ : IsGKModule Q τ d) [(joint τ d).IsIrreducible] (x : Ω) :
    ∃ S : Set V, S.Countable ∧ Submodule.span ℂ S = ⊤ :=
  countable_of_evaluation (q := q) (hc.compatible x) hτ hc.separates

end Langlands.HarishChandra.Parabolic
