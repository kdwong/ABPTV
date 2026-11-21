import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetitePositivityTransfer

/-!
# Spherical detection from Theorem 13.23

Home entry: `unitary_shimura.spherical_petite_detection_reduction`.

The admitted hypothesis `h13_23` is detection on the full spherical petite
family `P`. Detection on a displayed family `C` is deduced from the form
identifications of Theorem 13.10, naturality of the ordinary operators from
Corollary 13.19, and equality of their irreducible Weyl supports. In particular,
no detection assertion for `C` is an additional hypothesis.

The theorem is pointwise. Its application retains the parameter domain on
which the supplied form and ordinary-operator identities have been proved.
It does not extend a real-parameter identity to complex parameters.
-/

noncomputable section

open Representation

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Apply the admitted Theorem 13.23 on the full petite family after proving
that the ordinary operators have the same irreducible Weyl supports on the
displayed family. The hypotheses `h10C` and `h10P` identify the original
restricted forms, and `h19CC` through `h19PC` are ordinary-operator naturality.
Zero eigenvalues and reducibility parameters are allowed.

Blueprint: unitary_shimura.spherical_petite_detection_reduction
-/
theorem spherical_unitarizable_iff_of_theorem1323
    {K L V Γ : Type*} [Group K] [LieRing L] [LieAlgebra ℝ L]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [Group Γ] [Finite Γ]
    (C P : Set (FDRep ℂ K))
    (π : Representation ℂ K V) (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V)
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (h13_23 : IsUnitarizable π σ ↔ IsNonnegativeOnCompactFamily P π b)
    (E : C → Type) (F : P → Type)
    [∀ μ, AddCommGroup (E μ)] [∀ μ, Module ℂ (E μ)] [∀ μ, Module.Finite ℂ (E μ)]
    [∀ μ, AddCommGroup (F μ)] [∀ μ, Module ℂ (F μ)] [∀ μ, Module.Finite ℂ (F μ)]
    (ρ : ∀ μ, Representation ℂ Γ (E μ)) (υ : ∀ μ, Representation ℂ Γ (F μ))
    (c : ∀ μ, InnerProductSpace.Core ℂ (E μ))
    (d : ∀ μ, InnerProductSpace.Core ℂ (F μ))
    (T : ∀ μ, Module.End ℂ (E μ)) (U : ∀ μ, Module.End ℂ (F μ))
    (h10C : IsNonnegativeOnCompactFamily C π b ↔
      ∀ μ x, 0 ≤ ((c μ).inner x (T μ x)).re)
    (h10P : IsNonnegativeOnCompactFamily P π b ↔
      ∀ μ x, 0 ≤ ((d μ).inner x (U μ x)).re)
    (hTC : ∀ μ x y, (c μ).inner (T μ x) y = (c μ).inner x (T μ y))
    (hUP : ∀ μ x y, (d μ).inner (U μ x) y = (d μ).inner x (U μ y))
    (h19CC : ∀ μ (f : IntertwiningMap (ρ μ) (ρ μ)) x, f (T μ x) = T μ (f x))
    (h19PP : ∀ μ (f : IntertwiningMap (υ μ) (υ μ)) x, f (U μ x) = U μ (f x))
    (h19CP : ∀ μ τ (f : IntertwiningMap (ρ μ) (υ τ)) x, f (T μ x) = U τ (f x))
    (h19PC : ∀ τ μ (f : IntertwiningMap (υ τ) (ρ μ)) x, f (U τ x) = T μ (f x))
    (hconst : ∀ (ξ : FDRep ℂ Γ) (_ : IsIrreducible ξ.ρ),
      (∃ μ, ∃ f : IntertwiningMap ξ.ρ (ρ μ), Function.Injective f) ↔
      (∃ μ, ∃ f : IntertwiningMap ξ.ρ (υ μ), Function.Injective f)) :
    IsUnitarizable π σ ↔ IsNonnegativeOnCompactFamily C π b := by
  have hCP : IsNonnegativeOnCompactFamily C π b ↔
      IsNonnegativeOnCompactFamily P π b :=
    h10C.trans ((ordinary_nonnegative_iff_of_constituents E F ρ υ c d T U
      hTC hUP h19CC h19PP h19CP h19PC hconst).trans h10P.symm)
  exact h13_23.trans hCP.symm

end Langlands.RealCoveringGroups
