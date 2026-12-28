import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.CovariantMatrix
import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.PolynomialScalar
import LanglandsLean.RepresentationTheory.HarishChandra.Families.PolynomialTrace

/-! # Trace operators on a generically simple line -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Osborne

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g ι : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [Fintype ι] [DecidableEq ι] {P : HarishChandraPair K g} {A : Matrix ι ι g}
  {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}
  {σ : ℂ → g →ₗ⁅ℂ⁆ End ℂ V}

local notation "R" => Algebra.adjoin ℂ (Set.range (fun a : Dual ℂ ℂ ↦ (a : ℂ → ℂ)))

/-- The scalar action of the traces persists at all reducible parameters.

Blueprint: harish_chandra.scalar_trace_family
-/
theorem IsCovariant.scalar_family (hA : IsCovariant P A)
    (h : ∀ z, IsGKModule P ρ (σ z)) (ha : P.group.FiniteMultiplicities ρ)
    (hs : {z | ¬(joint ρ (σ z)).IsIrreducible}.Countable)
    (hp : ∀ (w : FreeMonoid (K ⊕ g)) (v : V) (f : Dual ℂ V),
      (fun z ↦ f (joint ρ (σ z) w v)) ∈ R) (n : ℕ) (x : ℂ) :
    ∃ c : ℂ, ∀ v, (A.map (σ x) ^ n).trace v = c • v :=
  scalar_simple_line P.reductive (h x).1 ha σ hs (fun z ↦ (A.map (σ z) ^ n).trace)
    (fun z k v ↦ LinearMap.congr_fun (compact_trace A (h z) hA.compact n k) v)
    (fun z X v ↦ LinearMap.congr_fun (lie_trace A (σ z) hA.lie n X) v)
    (polynomial_trace ρ σ _ hp A n) x

end Langlands.HarishChandra.Osborne
