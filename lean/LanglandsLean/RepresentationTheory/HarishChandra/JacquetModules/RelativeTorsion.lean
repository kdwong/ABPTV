import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.RegularForms
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.VanishingReduction
import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.CoordinateKernel
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.FiniteRegularSpan

/-! # Polynomial torsion at the evaluation slope -/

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
  (hν : ∀ Y, ∃ a : Module.Dual ℂ ℂ, ∀ z, ν z Y - ν 0 Y = a z)
  (hp : ∀ Y, η (A.j Y) = ν 1 (A.r Y) - ν 0 (A.r Y)) (hk : ∀ Z, η (P.embedding Z) = 0)

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
  {Φ : (ℂ → V) →ₗ[ℂ] M} {T : Module.End ℂ M}
  {φ : V →ₗ[ℂ] M} {b : Set g} {U S : Submodule ℂ V}


include h hν hp hk

set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The relative equations and normalization on a finite complement imply
that each scalar value lies in a finite invariant space.

Blueprint: harish_chandra.relative_torsion
-/
theorem IsCompactFamily.relative_torsion [Nontrivial V] [Module.Finite ℂ S]
    [(joint τ d).IsIrreducible] (ha : Q.group.FiniteMultiplicities τ)
    (hm : ∀ f, P.group.Regular f → (∀ a k, f (e.i a * k) = f k) →
      f ∈ Algebra.adjoin ℂ (Set.range (orbitCoordinate P η)))
    (hl : let F := orbitCoordinate P η
          ∀ Y, F (e.b Y) ∈ Submodule.span ℂ
            {g | ∃ X Z, ∃ a ∈ Algebra.adjoin ℂ (Set.range F), g = F X * (F Z * a)})
    (hg : ∀ x : ℂ → V, Φ (fun t ↦ t • x t) = T (Φ x)) (ht : Function.Injective T)
    (hf : ∀ v, Φ (fun _ ↦ v) = φ v)
    (hb : ∀ X : g, ∃ Y ∈ b, ∃ Z, X = Y + P.embedding Z)
    (hS : U ⊔ S = ⊤) (hφ : ∀ v ∈ S, φ v = 0)
    (hL : ∀ Y ∈ b, ∀ v, φ (affineSymbol η σ Y v) ∈ (LinearMap.range φ).map T)
    (he : ∀ Y ∈ b, ∃ c : ℂ, ∀ v ∈ U,
      φ (affineSymbol η σ Y v) + T (φ ((σ 0 Y - c • 1) v)) = 0)
    (hon : Function.Surjective q)
    (hU : LinearMap.ker q.toLinearMap ≤ U)
    (hP : ∀ Y ∈ b, ∃ W, A.j W = Y)
    {J : Set l} {U' : Submodule ℂ V}
    (hj : ∀ X ∈ J, ∀ v ∈ U',
      φ (affineSymbol η σ (e.b X) v) + T (φ (σ 0 (e.b X) v)) = 0)
    (hs : ∀ B : Submodule ℂ V, LinearMap.ker q.toLinearMap ≤ B →
      (∀ X ∈ J, ∀ v ∈ U', σ 0 (e.b X) v ∈ B) → S ≤ B → B = ⊤) (v : V) :
    ∃ W : Submodule ℂ M, Module.Finite ℂ W ∧ φ v ∈ W ∧ W.map T ≤ W := by
  obtain ⟨F,hF,hF',hr,h₁⟩ := h.regular_forms hν hp hk ha hm hl hg ht hf hb hS hφ hL he
  have hi := regular_restriction e.i e.pull e.point
  have hh := ((regularFunctions.rational_restriction e.i hi
    (h.compatible 0).1).semisimple Q.reductive)
  have hx (X) : orbitCoordinate P η X 1 = 0 := by
    rw [orbitCoordinate,map_one,Module.End.one_apply,sub_self]
  have hy (X k v) : q (ρ k (affineSymbol η σ X v)) = orbitCoordinate P η X k • q (ρ k v) :=
    (h.symbol_lift hν hp hk X).value k v
  have hb' (X) : ∃ Y ∈ b, affineSymbol η σ X = affineSymbol η σ Y := by
    obtain ⟨Y,hY,Z,rfl⟩ := hb X
    have hd : σ 1 (P.embedding Z) = σ 0 (P.embedding Z) :=
      P.group.differential_unique ((h.compatible 1).2.2 Z) ((h.compatible 0).2.2 Z)
    refine ⟨Y,hY,?_⟩
    simp only [affineSymbol,map_add,hd,add_sub_add_right_eq_sub,hk,add_zero]
  have hD (Y) (hY : Y ∈ b) : LinearMap.ker q.toLinearMap ≤
      (LinearMap.ker q.toLinearMap).comap (σ 0 Y) := by
    obtain ⟨Z,rfl⟩ := hP Y hY
    intro u hu
    change q u = 0 at hu
    change q (σ 0 (A.j Z) u) = 0
    rw [h.parabolic,hu,map_zero]
  have h₂ : LinearMap.range φ ≤ (regularSpan T F).map T := by
    refine vanishing_reduction (J := e.b '' J) (A := U') hb' ht
      (coordinate_kernel (h.compatible 0).1 q h.separates hh hon hx hy hm)
      hD hr h₁ ?_ ?_ ?_ ?_
    · intro Y hY
      obtain ⟨c,hc⟩ := he Y hY
      exact ⟨c,fun w hw ↦ hc w (hU hw)⟩
    · rintro B hB _ ⟨X,_,rfl⟩ w
      exact quadratic_kernel (Q := q.toLinearMap) hx hy h.separates B hB _ (hl X) w
    · rintro _ ⟨X,hX,rfl⟩
      exact hj X hX
    intro B hB hB' hker
    exact hs B hB (fun X hX ↦ hB' _ (Set.mem_image_of_mem e.b hX))
      (fun w hw ↦ hker (LinearMap.mem_ker.mpr (hφ w hw)))
  exact regularSpan.reduction_value (hF'.trans h₂) (hr v)

end Langlands.HarishChandra.Parabolic
