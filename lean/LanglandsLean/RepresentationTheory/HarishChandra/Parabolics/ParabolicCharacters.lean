import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.IwasawaSplitting
import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.Unimodular
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ParabolicTraces

/-! # The normalizing character on the compact Levi -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra

namespace Langlands.HarishChandra.Parabolic

variable {H K l g : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {Q : HarishChandraPair H l} {P : HarishChandraPair K g}
  {e : PairEmbedding Q P} {p q : Type*} [LieRing p] [LieAlgebra ℂ p]
  [LieRing q] [LieAlgebra ℂ q] {A : Splitting e p} {B : Splitting e q} {a : l}

attribute [local instance 100] LieRing.ofAssociativeRing

variable [HasCentralRadical ℂ l]

set_option maxHeartbeats 450000 in
/-- Conjugation by each point of the compact Levi preserves the
normalizing character, including for disconnected compact groups.

Blueprint: harish_chandra.parabolic_characters
-/
theorem Splitting.halfTrace_invariant (A : Splitting e p) (k : H) (Y W : p)
    (he : A.j W = P.adjoint (e.i k) (A.j Y)) : halfTrace A.r W = halfTrace A.r Y := by
  have := P.finite
  have := Q.finite
  have : Module.Finite ℂ p := Module.Finite.of_injective A.j.toLinearMap A.injective
  obtain ⟨u, hu⟩ := A.j.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr A.injective)
  let T := fun h ↦ u.comp ((P.adjoint (e.i h)).comp A.j.toLinearMap)
  have ht (h) (X : p) : A.j (T h X) = P.adjoint (e.i h) (A.j X) := by
    obtain ⟨B, hb, _⟩ := A.stable h X
    change A.j (u (P.adjoint (e.i h) (A.j X))) = _
    rw [← hb, show u (A.j B) = B from LinearMap.congr_fun hu B]
  have hi (h : H) (X : p) : T h⁻¹ (T h X) = X := by
    apply A.injective
    rw [ht, ht, ← Module.End.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one,
      Module.End.one_apply]
  have hT (X : p) : T k (T k⁻¹ X) = X := by simpa using hi k⁻¹ X
  have hc : ad ℂ p W = (T k).comp ((ad ℂ p Y).comp (T k⁻¹)) := by
    refine LinearMap.ext fun X ↦ A.injective ?_
    change A.j ⁅W,X⁆ = A.j (T k ⁅Y,T k⁻¹ X⁆)
    rw [ht, A.j.map_lie, A.j.map_lie, P.map_lie, he, ← ht k (T k⁻¹ X), hT]
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  rw [← trace_parabolic A.r A.t A.rt trace_ad_zero, ← trace_parabolic A.r A.t A.rt trace_ad_zero,
    hc, LinearMap.trace_comp_comm' _ (T k), LinearMap.comp_assoc,
    show (T k⁻¹).comp (T k) = LinearMap.id from LinearMap.ext (hi k), LinearMap.comp_id]

variable [HasCentralRadical ℂ g] [HasCentralRadical ℂ P.group.Lie]
  [HasCentralRadical ℂ Q.group.Lie]

set_option maxHeartbeats 650000 in
/-- The normalizing character vanishes on the compact intersection.

Blueprint: harish_chandra.parabolic_characters
-/
theorem Splitting.halfTrace_compact (A : Splitting e p) (Y : Q.group.Lie) :
    halfTrace A.r (A.t (Q.embedding Y)) = 0 := by
  have := P.finite
  have := Q.finite
  have : Module.Finite ℂ P.group.Lie := Module.Finite.of_injective P.embedding.toLinearMap P.injective
  have : Module.Finite ℂ Q.group.Lie := Module.Finite.of_injective Q.embedding.toLinearMap Q.injective
  obtain ⟨u, s, R, hs, hu, hr, hd, hc⟩ := A.iwasawa
  have he := trace_compact A.r A.t P A.j u s A.rt hs hu hc trace_ad_zero trace_ad_zero
    trace_ad_zero (A.j (A.t (Q.embedding Y)))
  let D := ad ℂ P.group.Lie (e.di Y)
  have ht : s.comp ((ad ℂ g (A.j (A.t (Q.embedding Y)))).comp P.embedding.toLinearMap) =
      D - e.di.toLinearMap.comp (R.comp D) := by
    refine LinearMap.ext fun Z ↦ ?_
    change s ⁅A.j (A.t (Q.embedding Y)),P.embedding Z⁆ = _
    rw [A.jt, ← e.compatible, ← P.embedding.map_lie, hd]
    rfl
  have hv : (R.comp D).comp e.di.toLinearMap = ad ℂ Q.group.Lie Y := by
    refine LinearMap.ext fun Z ↦ ?_
    change R ⁅e.di Y,e.di Z⁆ = _
    rw [← e.di.map_lie, hr]
    rfl
  rw [hu, ht, map_sub, LinearMap.trace_comp_comm' (R.comp D) e.di.toLinearMap,
    hv, trace_ad_zero, trace_ad_zero, sub_zero] at he
  exact (mul_eq_zero.mp (neg_eq_zero.mp he.symm)).resolve_left (by norm_num)

end Langlands.HarishChandra.Parabolic
