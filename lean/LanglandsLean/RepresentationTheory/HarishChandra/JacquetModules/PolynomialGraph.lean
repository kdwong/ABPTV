import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetGraph
import Mathlib.RepresentationTheory.Subrepresentation

/-! # A morphism on a submodule with nonzero kernel is zero -/

noncomputable section

open Module Polynomial Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {D E u Γ : Type*} [AddCommGroup D] [Module ℂ D] [AddCommGroup E] [Module ℂ E]
  [LieRing u] [LieAlgebra ℂ u] [Module.Finite ℂ u] [LieModule.IsNilpotent u u]
  [Monoid Γ] {π : Representation ℂ Γ D} {A : End ℂ D} {q : D →ₗ[ℂ] E}
  {χ : ℂ}

set_option maxHeartbeats 750000 in
/-- The graph of a morphism from a submodule to the ambient module.
A single nonzero kernel vector forces the whole morphism to vanish.

Blueprint: harish_chandra.polynomial_graph
-/
theorem graph_zero_of_polynomials
    (hE : ∀ U : Subrepresentation π, U ≠ ⊥ → ∀ z, ∃ v ∈ U, q v = z)
    (σ : u →ₗ⁅ℂ⁆ End ℂ D) (hg : IsFinitelyGeneratedLieAction σ)
    (hσ : Set.range σ ⊆ Set.range π) (ha : A ∈ Set.range π)
    (hq : ∀ v, q (A v) = χ • q v)
    (hz : (power (Set.range σ) 1).map q ≠ ⊤)
    (b : ℕ → Polynomial ℂ) (hb : ∀ n, (b n).eval χ = 1)
    (hk' : ∀ n v, q v = 0 → aeval A (b n) v ∈ power (Set.range σ) n)
    (R : Submodule ℂ (D × D))
    (hr : ∀ d x y, (x,y) ∈ R → (π d x,π d y) ∈ R)
    (hi : ∀ y, (0,y) ∈ R → y = 0) {v : D} (hv : v ≠ 0) (hv' : (v,0) ∈ R)
    (x y : D) (hxy : (x,y) ∈ R) : y = 0 := by
  let U : Subrepresentation π :=
    ⟨R.comap (LinearMap.inl ℂ D D), fun d w hw ↦ by
      have hh := hr d w 0 hw
      rw [map_zero] at hh
      exact hh⟩
  let W : Subrepresentation π :=
    ⟨R.map (LinearMap.snd ℂ D D), fun d w hw ↦ by
      obtain ⟨⟨s,t⟩,hst,rfl⟩ := hw
      exact ⟨_,hr d s t hst,rfl⟩⟩
  have hu : U ≠ ⊥ := fun he ↦ hv (show v ∈ (⊥ : Subrepresentation π) from
    he ▸ (show v ∈ U from hv'))
  by_contra hy
  have hw : W ≠ ⊥ := fun he ↦ hy (show y ∈ (⊥ : Subrepresentation π) from
    he ▸ (show y ∈ W from ⟨_,hxy,rfl⟩))
  apply hz
  refine top_unique fun z _ ↦ ?_
  obtain ⟨_,⟨⟨s,t⟩,hst,rfl⟩,rfl⟩ := hE W hw z
  obtain ⟨w,hw',he⟩ := hE U hu (q s)
  have hh : (s-w,t) ∈ R := by
    simpa only [Prod.mk_sub_mk, sub_zero] using R.sub_mem hst (show (w,0) ∈ R from hw')
  have hs' (T : End ℂ D) (ht : T ∈ Set.range π) : ∀ a b, (a,b) ∈ R → (T a,T b) ∈ R := by
    obtain ⟨d,rfl⟩ := ht
    exact hr d
  exact graph_weight (Z := (power (Set.range σ) 1).map q) σ hg hq
    (fun X f ↦ ⟨σ X f,apply_mem (Set.mem_range_self X) (show f ∈ power (Set.range σ) 0 from
      Submodule.mem_top),rfl⟩)
    b hb hk' (hs' _ ha) (fun X ↦ hs' _ (hσ (Set.mem_range_self X))) hi hh
    (by rw [map_sub, he, sub_self])

end Langlands.HarishChandra.Jacquet
