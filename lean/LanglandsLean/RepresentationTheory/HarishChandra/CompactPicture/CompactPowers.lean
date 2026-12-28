import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.PreimagePowers
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.EvaluationCoinvariants
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.IsCompactFamily

/-! # Inverse images of Levi powers in the compact realization -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p l g E V : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {τ : Representation ℂ H E}
  (P : HarishChandraPair K g) (η : Module.Dual ℂ g)
  (σ : ℂ → g →ₗ⁅ℂ⁆ Module.End ℂ V)

variable {P σ η} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {A : Splitting e p} {ν : ℂ → LieCharacter ℂ l} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}
  {q : IntertwiningMap (ρ.comp e.i) τ}
  (h : IsCompactFamily P A.j A.r ν (fun _ ↦ d) σ q)

open Jacquet

variable {J : Set l} (hJ : ∀ Y ∈ J, ∃ (Z : l) (c : ℂ), c ≠ 0 ∧ ⁅Z,Y⁆ = c • Y)
  {a : l} {u : Type*} [LieRing u] [LieAlgebra ℂ u] {i : u →ₗ⁅ℂ⁆ g}
  (hi : Submodule.span ℂ (Set.range i) =
    Submodule.span ℂ (A.positiveDirections a ∪ e.b '' J))
  (ho : Function.Surjective q)

include h

/-- Evaluation kills every direction in the positive radical.

Blueprint: harish_chandra.compact_powers
-/
theorem IsCompactFamily.radical_zero (z) :
    ∀ X ∈ A.positiveDirections a, ∀ v, q (σ z X v) = 0 := by
  rintro _ ⟨Y,⟨hy,c,hc,he⟩,rfl⟩ v
  have ht := contracting_action A.r (ν z) d (-(A.t a)) Y hy (neg_neg_of_pos hc)
    (by rw [neg_lie,he,Complex.ofReal_neg,neg_smul])
  rw [h.parabolic,ht,LinearMap.zero_apply]

include hJ

/-- There is no scalar shift in a Levi root direction.

Blueprint: harish_chandra.compact_powers
-/
theorem IsCompactFamily.levi_root (z) :
    ∀ Y ∈ J, ∀ v, q (σ z (e.b Y) v) = d Y (q v) := by
  intro Y hY v
  rw [← A.jt,h.parabolic,A.action_root (ν z) d (hJ Y hY)]

include ho

include hi in
set_option maxHeartbeats 650000 in
/-- The sum of the evaluation kernel and each moving power is fixed.

Blueprint: harish_chandra.compact_powers
-/
theorem IsCompactFamily.ordinary_powers (z : ℂ) (j : ℕ) :
    (power (d '' J) j).comap q.toLinearMap =
      LinearMap.ker q.toLinearMap ⊔ power (Set.range ((σ z).comp i)) j := by
  have hpow : power (Set.range ((σ z).comp i)) =
      power (σ z '' (A.positiveDirections a ∪ e.b '' J)) := by
    apply power_eq_of_span
    have he := congrArg (Submodule.map (σ z).toLinearMap) hi
    rw [Submodule.map_span,Submodule.map_span,← Set.range_comp] at he
    exact he
  rw [hpow]
  apply power_preimage (q := q.toLinearMap) ho
  · rintro _ ⟨Y,hY,rfl⟩
    rcases hY with hy | ⟨Z,hZ,rfl⟩
    · exact Or.inl (h.radical_zero z Y hy)
    exact Or.inr ⟨_,Set.mem_image_of_mem d hZ,h.levi_root hJ z Z hZ⟩
  rintro _ ⟨Y,hY,rfl⟩
  exact ⟨_,Set.mem_image_of_mem (σ z) (Or.inr (Set.mem_image_of_mem e.b hY)),
    h.levi_root hJ z Y hY⟩

/-- Root operators at the special point generate the next inverse image modulo the kernel.

Blueprint: harish_chandra.compact_powers
-/
theorem IsCompactFamily.power_generators (j : ℕ) {B : Submodule ℂ V}
    (hk : LinearMap.ker q.toLinearMap ≤ B)
    (hs : ∀ Y ∈ J, ∀ v ∈ (power (d '' J) j).comap q.toLinearMap, σ 0 (e.b Y) v ∈ B) :
    (power (d '' J) (j+1)).comap q.toLinearMap ≤ B := by
  apply power_preimage_succ (q := q.toLinearMap) ho j hk
  rintro _ ⟨Y,hY,rfl⟩
  exact ⟨_,h.levi_root hJ 0 Y hY,hs Y hY⟩

end Langlands.HarishChandra.Parabolic
