import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.CompactConjugateDifferential
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactFormRestriction

/-! # Real parabolic evaluation determines the infinitesimal action -/

noncomputable section

open Langlands.RealCoveringGroups Module

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K V W F g J : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] [Fintype J]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup F] [Module ℂ F]
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}
  {τ : Representation ℂ K W} {d : g →ₗ⁅ℂ⁆ End ℂ W}
  {P : HarishChandraPair K g} {Z : J → P.group.Lie}

set_option maxHeartbeats 1900000 in
/-- On a real parabolic sum, evaluation and compact equivariance suffice
to recover the whole real infinitesimal action.

Blueprint: harish_chandra.conjugate_infinitesimal
-/
theorem CompactRealForm.conjugate_infinitesimal (M : CompactRealForm P.group Z)
    (hv : IsGKModule P ρ σ) (hw : IsGKModule P τ d)
    (T : V →ₗ⋆[ℂ] W) (ht : ∀ k v, T (ρ (M.a k) v) = τ (M.a k) (T v))
    (q : W →ₗ[ℂ] F) (hsep : ∀ w, (∀ k, q (τ k w) = 0) → w = 0)
    {U Y : Set g}
    (hs : ∀ k, ∀ X ∈ U, ∃ A ∈ Y, ∃ c : J → ℝ,
      P.adjoint (M.a k) X = A + ∑ j, (c j : ℂ) • P.embedding (Z j))
    (he : ∀ A ∈ Y, ∀ v, q (T (σ A v)) = q (d A (T v))) :
    ∀ X ∈ U, ∀ v, T (σ X v) = d X (T v) := by
  have hc (c : J → ℝ) (v) :
      T (σ (∑ j, (c j : ℂ) • P.embedding (Z j)) v) =
        d (∑ j, (c j : ℂ) • P.embedding (Z j)) (T v) := by
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
      map_smulₛₗ,Complex.conj_ofReal,M.conjugate_differential hv hw T ht]
  intro X hX v
  apply sub_eq_zero.mp
  let w := T (σ X v) - d X (T v)
  refine hsep w (M.dense_points.ext_vector (f := fun k ↦ q (τ k w)) (g := fun _ ↦ 0)
    (fun l ↦ hw.1.2 w (l.comp q)) (fun l ↦ P.group.regular_const (l 0)) ?_)
  intro k
  obtain ⟨A,hA,c,hc'⟩ := hs k X hX
  unfold w
  rw [map_sub,map_sub,← ht,hw.2.1,hv.2.1,← ht,hc',map_add σ,map_add d,
    LinearMap.add_apply,LinearMap.add_apply,map_add T,hc,map_add,map_add,he A hA,sub_self]

end Langlands.HarishChandra.Jacquet
