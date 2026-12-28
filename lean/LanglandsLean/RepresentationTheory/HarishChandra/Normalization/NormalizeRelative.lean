import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactPowers
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.RelativeRelations

/-! # Normalization of relative forms on fixed inverse images -/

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


include hi

/-- Inclusions following from the description by root spaces.

Blueprint: harish_chandra.normalize_relative
-/
theorem Splitting.minimal_directions :
    (∀ X, ∃ W, A.j W = i X) ∧ ∀ Y ∈ J, ∃ X, i X = e.b Y := by
  have hle : Submodule.span ℂ (A.positiveDirections a ∪ e.b '' J) ≤
      LinearMap.range A.j.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro X (⟨X,_,rfl⟩ | ⟨X,_,rfl⟩)
    · exact ⟨X,rfl⟩
    exact ⟨_,A.jt X⟩
  have hle' : Submodule.span ℂ (Set.range i) ≤ LinearMap.range i.toLinearMap :=
    Submodule.span_le.mpr fun _ hx ↦ hx
  exact ⟨fun X ↦ hle (hi.le (Submodule.subset_span (Set.mem_range_self X))),
    fun Y hY ↦ hle' (hi.ge (Submodule.subset_span (Or.inr (Set.mem_image_of_mem e.b hY))))⟩

include h

/-- Stability of the evaluation kernel under the minimal nilpotent Lie algebra.

Blueprint: harish_chandra.normalize_relative
-/
theorem IsCompactFamily.minimal_kernel (z : ℂ) (X : u) :
    LinearMap.ker q.toLinearMap ≤ (LinearMap.ker q.toLinearMap).comap (σ z (i X)) := by
  obtain ⟨W,hW⟩ := (Splitting.minimal_directions hi).1 X
  intro v hv
  change q v = 0 at hv
  change q (σ z (i X) v) = 0
  rw [← hW,h.parabolic,hv,map_zero]

variable {b : Set g} {c : g → ℂ} {z : ℂ} {f : Module.Dual ℂ V}
  {j : ℕ} {S : Submodule ℂ V}

include hJ ho

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- An extension with eigenvalue equations on fixed inverse images.

Blueprint: harish_chandra.normalize_relative
-/
theorem IsCompactFamily.normalize_relative
    (hb : ∀ Y ∈ b, ∀ X, ∃ Z, i Z = ⁅Y,i X⁆) (hP : ∀ Y ∈ b, ∃ W, A.j W = Y)
    (hf : ∃ v, q v = 0 ∧ f v ≠ 0)
    (he : ∀ Y ∈ b, ∀ v, q v = 0 → f (σ z Y v) = c Y • f v)
    (hn : ∀ X, ∀ v, q v = 0 → f (σ z (i X) v) = 0)
    (hrad : ∀ W ∈ A.r.ker, ∀ v, f (σ z (A.j W) v) = 0)
    (hqrad : ∀ W ∈ A.r.ker, ∀ v, q (σ z (A.j W) v) = 0)
    (hoj : ∀ v, q v = 0 → v ∈ power (Set.range ((σ z).comp i)) (j+1) → f v = 0)
    (hS : IsCompl ((power (d '' J) (j+1)).comap q.toLinearMap) S) :
    ∃ g : Module.Dual ℂ V, g ≠ 0 ∧ (∀ v ∈ S, g v = 0) ∧
      (∀ Y ∈ b, ∀ v ∈ (power (d '' J) (j+1)).comap q.toLinearMap,
        g (σ z Y v) = c Y • g v) ∧
      (∀ X ∈ J, ∀ v ∈ (power (d '' J) j).comap q.toLinearMap, g (σ z (e.b X) v) = 0) ∧
      ∀ W ∈ A.r.ker, ∀ v, g (σ z (A.j W) v) = 0 := by
  have hp := h.ordinary_powers hJ hi ho z
  rw [hp] at hS
  obtain ⟨g,hg,hgL,hgS⟩ := extend_normalized hS.disjoint f hoj
  refine ⟨g,?_,hgS,?_,?_,fun W hW ↦ relative_radical hg (hqrad W hW) (hrad W hW)⟩
  · obtain ⟨x,hx,hf⟩ := hf
    intro heq
    exact hf ((hg x hx).symm.trans (by rw [heq,LinearMap.zero_apply]))
  · intro Y hY
    rw [hp]
    refine relative_relation hg hgL ?_ (Jacquet.stable _ ?_ _) (he Y hY)
    · obtain ⟨W,hW⟩ := hP Y hY
      intro v hv
      change q v = 0 at hv
      change q (σ z Y v) = 0
      rw [← hW,h.parabolic,hv,map_zero]
    · rintro _ ⟨X,rfl⟩
      obtain ⟨Z,hZ⟩ := hb Y hY X
      change σ z Y * σ z (i X) - σ z (i X) * σ z Y ∈ _
      rw [← LieRing.of_associative_ring_bracket,← (σ z).map_lie,← hZ]
      exact Submodule.subset_span ⟨Z,rfl⟩
  · intro Y hY
    obtain ⟨X,hX⟩ := (Splitting.minimal_directions hi).2 Y hY
    rw [hp,← hX]
    exact relative_next hg (show σ z (i X) ∈ Set.range ((σ z).comp i) from ⟨X,rfl⟩)
      hgL (h.minimal_kernel hi z X) (hn X)

end Langlands.HarishChandra.Parabolic
