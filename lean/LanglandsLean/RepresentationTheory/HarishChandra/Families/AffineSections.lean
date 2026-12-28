import LanglandsLean.RepresentationTheory.HarishChandra.Families.AffineInduction
import LanglandsLean.RepresentationTheory.HarishChandra.Families.PolynomialSections

/-! # The joint operators of induction preserve polynomial sections -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K p l g V E Ω : Type*} [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E] [AddCommGroup Ω] [Module ℂ Ω]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V}
  (j : p →ₗ⁅ℂ⁆ g) (r : p →ₗ⁅ℂ⁆ l) (ν : Ω → LieCharacter ℂ l)
  (d : l →ₗ⁅ℂ⁆ Module.End ℂ E) (σ : Ω → g →ₗ⁅ℂ⁆ Module.End ℂ V)
  (hσ : ∀ z, IsGKModule P ρ (σ z)) (hs : ∀ X, ∃ Y Z, X = j Y + P.embedding Z)
  (q : V →ₗ[ℂ] E) (hi : ∀ v, (∀ k, q (ρ k v) = 0) → v = 0)
  (hq : ∀ z Y v, q (σ z (j Y) v) = action r (ν z) d Y (q v))
  (hν : ∀ Y, ∃ a : Module.Dual ℂ Ω, ∀ z, ν z Y - ν 0 Y = a z)

include hσ hs hi hq hν

/-- A product of compact and Lie operators acts on sections with
polynomial coefficients, even for infinite-dimensional inducing data.

Blueprint: harish_chandra.affine_sections
-/
theorem polynomial_sections [Module.Finite ℂ Ω] (w : FreeMonoid (K ⊕ g)) :
    PreservesSections (Algebra.adjoin ℂ (Set.range (fun a : Module.Dual ℂ Ω ↦ (a : Ω → ℂ))))
      (fun z ↦ joint ρ (σ z) w) := by
  let R := Algebra.adjoin ℂ (Set.range (fun a : Module.Dual ℂ Ω ↦ (a : Ω → ℂ)))
  let b := Module.finBasis ℂ Ω
  have he (X : g) (x : V) (z : Ω) : σ z X x = σ 0 X x +
      ∑ i, b.coord i z • (σ (b i) X x - σ 0 X x) := by
    obtain ⟨L, hL⟩ := affine_induction j r ν d σ hσ hs q hi hq hν X x
    have hh := congrArg L (b.sum_repr z)
    simp only [map_sum, map_smul] at hh
    rw [← sub_eq_iff_eq_add', hL]
    simp only [hL]
    exact hh.symm
  induction w using FreeMonoid.inductionOn with
  | one =>
    simp only [map_one]
    exact PreservesSections.const 1
  | mul a b ha hb =>
    simp only [map_mul]
    exact ha.mul hb
  | of a =>
    cases a with
    | inl k => exact PreservesSections.const (ρ k)
    | inr X =>
      change PreservesSections R (fun z ↦ σ z X)
      intro u hu f
      have eq : (fun z ↦ f (σ z X (u z))) =
          (fun z ↦ f (σ 0 X (u z))) +
          ∑ i, (b.coord i : Ω → ℂ) *
            (fun z ↦ f ((σ (b i) X - σ 0 X) (u z))) := by
        ext1 z
        rw [he X _ z]
        simp only [map_add, map_sum, map_smul, smul_eq_mul, Pi.add_apply,
          Finset.sum_apply, Pi.mul_apply, LinearMap.sub_apply, map_sub]
      rw [eq]
      refine R.add_mem (hu (f.comp (σ 0 X))) (R.sum_mem fun i _ ↦ R.mul_mem ?_ ?_)
      · exact Algebra.subset_adjoin ⟨b.coord i, rfl⟩
      exact hu (f.comp (σ (b i) X - σ 0 X))

end Langlands.HarishChandra.Parabolic
