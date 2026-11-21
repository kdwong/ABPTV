import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.LinearAlgebra.Prod

/-! Uniqueness of the simple module of a simple Artinian algebra. -/

noncomputable section

namespace Langlands.RealCoveringGroups

/-- Any two simple modules over a simple Artinian ring are isomorphic. -/
theorem nonempty_linearEquiv_of_simple_artinian
    (A M N : Type*) [Ring A] [IsSimpleRing A] [IsArtinianRing A]
    [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [AddCommGroup N] [Module A N] [IsSimpleModule A N] :
    Nonempty (M ≃ₗ[A] N) := by
  let P : Submodule A (M × N) := (LinearMap.inl A M N).range
  let Q : Submodule A (M × N) := (LinearMap.inr A M N).range
  let eM : M ≃ₗ[A] P := LinearEquiv.ofInjective (LinearMap.inl A M N)
    (by intro x y h; exact congrArg Prod.fst h)
  let eN : N ≃ₗ[A] Q := LinearEquiv.ofInjective (LinearMap.inr A M N)
    (by intro x y h; exact congrArg Prod.snd h)
  letI : IsSimpleModule A P := IsSimpleModule.congr eM.symm
  letI : IsSimpleModule A Q := IsSimpleModule.congr eN.symm
  obtain ⟨e⟩ := IsSimpleRing.isIsotypic A (M × N) P Q
  exact ⟨eM.trans (e.symm.trans eN.symm)⟩

end Langlands.RealCoveringGroups
