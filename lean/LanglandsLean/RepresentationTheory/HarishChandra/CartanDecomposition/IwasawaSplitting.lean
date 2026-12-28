import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ParabolicSplitting
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactProjection
import Mathlib.Tactic.Abel

/-! # The infinitesimal Iwasawa decomposition with invariant compact complement -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra

namespace Langlands.HarishChandra.Parabolic

variable {H K l g : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {Q : HarishChandraPair H l} {P : HarishChandraPair K g}
  {e : PairEmbedding Q P} {p q : Type*} [LieRing p] [LieAlgebra ℂ p]
  [LieRing q] [LieAlgebra ℂ q] {A : Splitting e p} {B : Splitting e q} {a : l}

set_option maxHeartbeats 600000 in
/-- Choose the compact summand with image stable under the Lie algebra
of the compact Levi, and identify the projection on the compact algebra.

Blueprint: harish_chandra.iwasawa_splitting
-/
theorem Splitting.iwasawa (A : Splitting e p) :
    ∃ (u : g →ₗ[ℂ] p) (s : g →ₗ[ℂ] P.group.Lie) (R : P.group.Lie →ₗ[ℂ] Q.group.Lie),
      (∀ X, X = A.j (u X) + P.embedding (s X)) ∧ (∀ Y, u (A.j Y) = Y) ∧
      (∀ Y, R (e.di Y) = Y) ∧ (∀ Z, s (P.embedding Z) = Z - e.di (R Z)) ∧
      ∀ X Z, s (P.embedding Z) = 0 → s (P.embedding ⁅s X,Z⁆) = ⁅s X,Z⁆ := by
  obtain ⟨r, hr, hker⟩ := e.compact_projection
  let R := r.comp P.embedding.toLinearMap
  have hR (Y) : R (e.di Y) = Y := hr Y
  let f := A.j.toLinearMap.coprod P.embedding.toLinearMap
  have hf : Function.Surjective f := by
    intro X
    obtain ⟨Y, Z, hX⟩ := A.sum X
    exact ⟨(Y,Z), hX.symm⟩
  obtain ⟨w, hw⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  let b := (LinearMap.fst ℂ p P.group.Lie).comp w
  let c := (LinearMap.snd ℂ p P.group.Lie).comp w
  let u := b + A.t.toLinearMap.comp (Q.embedding.toLinearMap.comp (R.comp c))
  let s := c - e.di.toLinearMap.comp (R.comp c)
  have hs (X : g) : X = A.j (u X) + P.embedding (s X) := by
    have he : A.j (b X) + P.embedding (c X) = X := LinearMap.congr_fun hw X
    change X = A.j (b X + A.t (Q.embedding (R (c X)))) + P.embedding (c X - e.di (R (c X)))
    rw [map_add, A.jt, map_sub, e.compatible]
    exact he.symm.trans (by abel)
  have h0 (X : g) : R (s X) = 0 := by
    change R (c X - e.di (R (c X))) = 0
    rw [map_sub, hR, sub_self]
  have hi (Y : p) (Z : P.group.Lie) (h : A.j Y = P.embedding Z) : Z = e.di (R Z) := by
    obtain ⟨U, _, rfl⟩ := A.intersection Y Z h
    rw [hR]
  have hu (Y : p) : u (A.j Y) = Y := by
    have he := hs (A.j Y)
    have hz : s (A.j Y) = 0 := by
      have h := hi (Y - u (A.j Y)) (s (A.j Y))
        (by rw [map_sub, sub_eq_iff_eq_add']; exact he)
      rwa [h0, map_zero] at h
    rw [hz, map_zero, add_zero] at he
    exact A.injective he.symm
  have hd (Z : P.group.Lie) : s (P.embedding Z) = Z - e.di (R Z) := by
    have he := hi (u (P.embedding Z)) (Z - s (P.embedding Z))
      (by rw [map_sub, eq_sub_iff_add_eq]; exact (hs _).symm)
    rw [map_sub, h0, sub_zero] at he
    exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (sub_eq_iff_eq_add.mp he).symm))
  refine ⟨u, s, R, hs, hu, hR, hd, fun X Z hz ↦ ?_⟩
  have he : Z = e.di (R Z) := sub_eq_zero.mp ((hd Z).symm.trans hz)
  have hk : R ⁅s X,Z⁆ = 0 := by
    rw [he]
    change r (P.embedding ⁅s X,e.di (R Z)⁆) = 0
    rw [P.embedding.map_lie]
    exact hker _ (h0 X) _
  rw [hd, hk, map_zero, sub_zero]

end Langlands.HarishChandra.Parabolic
