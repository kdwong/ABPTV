import LanglandsLean.RepresentationTheory.HarishChandra.Modules.PairEmbedding
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualSeparation
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactCompatibility

/-! # A projection with kernel stable under the compact Levi algebra -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra

namespace Langlands.HarishChandra.PairEmbedding

variable {H K l g : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {Q : HarishChandraPair H l} {P : HarishChandraPair K g}
  (e : PairEmbedding Q P)

set_option maxHeartbeats 550000 in
/-- The Lie algebra of the smaller compact group admits a retraction
from the ambient Lie algebra with infinitesimally invariant kernel.

Blueprint: harish_chandra.compact_projection
-/
theorem compact_projection :
    ∃ R : g →ₗ[ℂ] Q.group.Lie, (∀ Y, R (P.embedding (e.di Y)) = Y) ∧
      ∀ X, R X = 0 → ∀ Y, R ⁅X,P.embedding (e.di Y)⁆ = 0 := by
  let ρ := P.adjoint.comp e.i
  let j := P.embedding.toLinearMap.comp e.di.toLinearMap
  have hj : Function.Injective j := P.injective.comp e.differential_injective
  let U : Subrepresentation ρ := ⟨LinearMap.range j, fun k X hx ↦ by
    obtain ⟨Y,rfl⟩ := hx
    obtain ⟨Z, _, hz⟩ := Q.equivariant k Y
    refine ⟨Z, ?_⟩
    change P.embedding (e.di Z) = P.adjoint (e.i k) (P.embedding (e.di Y))
    rw [e.compatible, e.compatible, e.equivariant, hz]⟩
  have := P.finite
  have hr : Q.group.IsRational ρ :=
    ⟨fun v ↦ ⟨⊤, trivial, inferInstance⟩, fun v f ↦
      Parabolic.regular_restriction e.i e.pull e.point _ (P.rational.2 v f)⟩
  obtain ⟨p, hp⟩ := equivariant_retraction (hr.semisimple Q.reductive) U
  obtain ⟨s, hs⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  let R := s.comp (U.toSubmodule.subtype.comp p.toLinearMap)
  have hR (X : g) : j (R X) = (p X).val := by
    change j (s (p X).val) = (p X).val
    obtain ⟨Y, he⟩ := (show (p X).val ∈ LinearMap.range j from (p X).property)
    rw [← he, show s (j Y) = Y from LinearMap.congr_fun hs Y]
  refine ⟨R, fun Y ↦ ?_, fun X hx Y ↦ ?_⟩
  · exact hj ((hR (j Y)).trans
      (congrArg Subtype.val (hp (⟨j Y, Y, rfl⟩ : U.toSubmodule))))
  have h0 : p X = 0 := Subtype.ext ((hR X).symm.trans (by rw [hx, map_zero]; rfl))
  have hin (k : H) : R (P.adjoint (e.i k) X) = 0 := by
    change s (p (ρ k X)).val = 0
    rw [p.isIntertwining, h0, map_zero]
    exact map_zero s
  rw [← lie_skew X, map_neg, neg_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun f ↦ ?_
  obtain ⟨a, ha, ht⟩ := P.differential (e.di Y) X (f.comp R)
  have hz : e.pull a = 0 := Q.group.separates fun k ↦ by
    rw [e.point, ha, LinearMap.comp_apply, hin, map_zero, map_zero]
  rw [← e.tangent, hz, map_zero] at ht
  exact ht.symm

end Langlands.HarishChandra.PairEmbedding
