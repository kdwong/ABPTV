import LanglandsLean.RepresentationTheory.HarishChandra.Families.AlongCocycle

/-! # A system of normalized intertwining operators -/

noncomputable section

open Langlands.RealCoveringGroups Module Representation

namespace Langlands.HarishChandra

variable {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω]
local notation "𝓟" => Algebra.adjoin ℂ (Set.range (fun b : Dual ℂ Ω ↦ (b : Ω → ℂ)))

variable {ι K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  {G : ComplexAffineGroup K} {ρ : Representation ℂ K V}

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  {J₀ : Type*} {C : J₀ → Finset ι} {x w : Ω}
  {π : J₀ → Ω → g →ₗ⁅ℂ⁆ End ℂ V}

/-- The specialization lines, their multiplicative normalization,
and simultaneous realization by a rational cocycle.

Blueprint: harish_chandra.standard_system
-/
structure IsStandardSystem (ρ : Representation ℂ K V)
    (π : J₀ → Ω → g →ₗ⁅ℂ⁆ End ℂ V) (C : J₀ → Finset ι) (w x : Ω)
    (D : ∀ i j, Hom ρ (π i x) ρ (π j x)) : Prop where
  regular : ∀ i j, C i ⊆ C j → D i j ≠ 0 ∧ IsRegularAlong w x (π i) (π j) (D i j) ∧
    ∀ U : Hom ρ (π i x) ρ (π j x), IsRegularAlong w x (π i) (π j) U →
      ∃! c : ℂ, U = c • D i j
  identity : ∀ i, D i i = IntertwiningMap.id _
  product : ∀ i j k, C i ⊆ C j → C j ⊆ C k → D i k = (D j k).comp (D i j)
  cocycle : ∃ (S : Set Ω) (A : ∀ _ _ : J₀, Ω → ρ.IntertwiningMap ρ),
    (∀ y, ∀ f ∈ 𝓟, (∀ z ∈ S, f z = 0) → f y = 0) ∧
    IsRationalCocycle (ρ := fun _ ↦ ρ) π S A ∧
    ∀ i j, C i ⊆ C j → HasOperatorValue 𝓟 S x (A i j) (Hom.group (D i j))

end Langlands.HarishChandra
