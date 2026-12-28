import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.IwasawaSymbol
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.FiniteDefect

/-! # Uniform regularity of scalar forms in the compact realization -/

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


/-- The centered multiplication operators depend linearly on the Lie element.

Blueprint: harish_chandra.regular_forms
-/
theorem affineSymbol_linear (η : Module.Dual ℂ g)
    (σ : ℂ → g →ₗ⁅ℂ⁆ Module.End ℂ V) :
    ∃ L : g →ₗ[ℂ] Module.End ℂ V, ∀ X, L X = affineSymbol η σ X :=
  ⟨(σ 1).toLinearMap - (σ 0).toLinearMap - η.smulRight 1,fun _ ↦ rfl⟩

include h hν hp hk

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Finite errors suffice for regularity of every scalar value.

Blueprint: harish_chandra.regular_forms
-/
theorem IsCompactFamily.regular_forms [Nontrivial V] [Module.Finite ℂ S]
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
      φ (affineSymbol η σ Y v) + T (φ ((σ 0 Y - c • 1) v)) = 0) :
    ∃ F : Submodule ℂ M, Module.Finite ℂ F ∧ F ≤ LinearMap.range φ ∧
      (∀ v, φ v ∈ regularSpan T F) ∧ ∀ Y ∈ b, ∃ c : ℂ, ∀ v,
        φ (affineSymbol η σ Y v) + T (φ ((σ 0 Y - c • 1) v)) ∈ (regularSpan T F).map T := by
  have := P.finite
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨L,hL'⟩ := affineSymbol_linear η σ
  obtain ⟨F,hF,hF',h₀,h₁⟩ := finite_defect (b := b) (h.compatible 0).1.1 v L
    (σ 0).toLinearMap ht hS hφ (by simpa only [hL'] using hL) (by simpa only [hL'] using! he)
  have hx : ∀ Y ∈ b, ∃ c : ℂ, ∀ w,
      φ (affineSymbol η σ Y w) + T (φ ((σ 0 Y - c • 1) w)) ∈ (regularSpan T F).map T := by
    intro Y hY
    obtain ⟨c,hc⟩ := h₁ Y hY
    rw [hL'] at hc
    exact ⟨c,fun w ↦ Submodule.map_mono regularSpan.le (hc w)⟩
  refine ⟨F,hF,hF',?_,hx⟩
  have hn : ∃ v ∈ regularSections.values ρ Φ (regularSpan T F), v ≠ 0 := by
    refine ⟨v,regularSections.mem_values.mpr ⟨fun _ ↦ v,⟨polynomialVectors.constant v,?_⟩,
      rfl⟩,hv⟩
    intro k
    rw [hf]
    exact regularSpan.le (h₀ k)
  intro w
  rw [← hf]
  refine h.regular_induction hν hp hk ha hm hl hg ht hn
    (h.iwasawa_symbol hν hp hk hg ?_) w
  intro X
  obtain ⟨Y,hY,Z,heq⟩ := hb X
  obtain ⟨c,hc⟩ := hx Y hY
  refine ⟨Y,Z,c,heq,fun u ↦ ?_⟩
  rw [hf,hf]
  exact hc u

end Langlands.HarishChandra.Parabolic
