import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.CompactDifferential
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The first derivative of a compact section at the identity -/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p g E V : Type*} [Group H] [Group K] [LieRing p] [LieAlgebra ℂ p]
  [LieRing g] [LieAlgebra ℂ g] [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V} (h : P.group.IsRational ρ)
  (j : p →ₗ⁅ℂ⁆ g) (hs : ∀ X, ∃ Y Z, X = j Y + P.embedding Z)
  (d : p →ₗ⁅ℂ⁆ Module.End ℂ E) (q : V →ₗ[ℂ] E)

include hs

/-- The derivative prescribed on the parabolic and the compact Lie algebra
is well defined as soon as the prescriptions agree on their intersection.

Blueprint: harish_chandra.first_derivative
-/
theorem first_derivative
    (ha : ∀ Y Z, j Y = P.embedding Z → ∀ v, d Y (q v) = q (compactDifferential h Z v)) :
    ∃! D : g →ₗ[ℂ] V →ₗ[ℂ] E, ∀ Y Z v,
      D (j Y + P.embedding Z) v = d Y (q v) + q (compactDifferential h Z v) := by
  let s := j.toLinearMap.coprod P.embedding.toLinearMap
  let b := (((LinearMap.llcomp ℂ V E E).flip q).comp d.toLinearMap).coprod
    (((LinearMap.llcomp ℂ V V E) q).comp (compactDifferential h))
  have hb (x : p × P.group.Lie) (hx : s x = 0) : b x = 0 := by
    obtain ⟨Y, Z⟩ := x
    change j Y + P.embedding Z = 0 at hx
    have he : j Y = P.embedding (-Z) := by rw [map_neg]; exact eq_neg_of_add_eq_zero_left hx
    refine LinearMap.ext fun v ↦ ?_
    change d Y (q v) + q (compactDifferential h Z v) = 0
    rw [ha _ _ he, map_neg, LinearMap.neg_apply, map_neg, neg_add_cancel]
  have hsur : Function.Surjective s := by
    intro X
    obtain ⟨Y, Z, hx⟩ := hs X
    exact ⟨(Y, Z), hx.symm⟩
  obtain ⟨t, ht⟩ := s.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsur)
  have he (x : p × P.group.Lie) : b (t (s x)) = b x := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact hb _ (by rw [map_sub, sub_eq_zero]; exact LinearMap.congr_fun ht (s x))
  refine ⟨b.comp t, fun Y Z v ↦ LinearMap.congr_fun (he (Y,Z)) v, ?_⟩
  intro D hD
  refine LinearMap.ext fun X ↦ LinearMap.ext fun v ↦ ?_
  obtain ⟨Y, Z, rfl⟩ := hs X
  exact (hD Y Z v).trans (LinearMap.congr_fun (he (Y,Z)) v).symm

/-- The first derivative is equivariant for the compact Levi group.

Blueprint: harish_chandra.first_derivative
-/
theorem first_derivative_covariant (i : H →* K) (τ : Representation ℂ H E)
    (hq : ∀ k v, q (ρ (i k) v) = τ k (q v))
    (hc : ∀ k Y, ∃ W, j W = P.adjoint (i k) (j Y) ∧ ∀ x, d W (τ k x) = τ k (d Y x))
    (D : g →ₗ[ℂ] V →ₗ[ℂ] E) (hD : ∀ Y Z v,
      D (j Y + P.embedding Z) v = d Y (q v) + q (compactDifferential h Z v))
    (k : H) (A : g) (v : V) :
    D (P.adjoint (i k) A) (ρ (i k) v) = τ k (D A v) := by
  obtain ⟨Y, Z, rfl⟩ := hs A
  obtain ⟨W, hw, he⟩ := hc k Y
  obtain ⟨U, hu, he'⟩ := P.equivariant (i k) Z
  rw [map_add, ← hw, ← he', hD, hD, hq, he, compactDifferential_conjugate h (i k) Z U hu,
    hq, map_add]

end Langlands.HarishChandra
