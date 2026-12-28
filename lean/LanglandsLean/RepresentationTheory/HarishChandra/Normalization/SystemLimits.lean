import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.CompareLimit
import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.SystemScalars

/-! # Comparison with a prescribed continuous normalization -/

noncomputable section

open Filter Topology
open Langlands.RealCoveringGroups Module Representation

namespace Langlands.HarishChandra.IsStandardSystem

variable {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω]

variable {ι K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  {G : ComplexAffineGroup K} {ρ : Representation ℂ K V}

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  {J₀ : Type*} {C : J₀ → Finset ι} {x w : Ω}
  {π : J₀ → Ω → g →ₗ⁅ℂ⁆ End ℂ V}
  {D : ∀ i j, Hom ρ (π i x) ρ (π j x)}
  (hd : IsStandardSystem ρ π C w x D)
  (s : J₀) (hs : ∀ i, C s ⊆ C i)
  (B : ∀ i j, Hom ρ (π i x) ρ (π j x))
  (hn : ∀ i, B s i ≠ 0)
  (hm : ∀ i j, C i ⊆ C j → B s j = (B i j).comp (B s i))

include hd hs hn hm

/-- Coefficientwise convergence and the products starting at the
initial chamber identify a simultaneous rational normalization.

Blueprint: harish_chandra.system_limits
-/
theorem compare_continuous
    (hG : G.IsReductive) (hr : G.IsRational ρ) (ha : G.FiniteMultiplicities ρ)
    (hπ : ∀ i, IsGenericAlong w {z | (joint ρ (π i z)).IsIrreducible})
    (hl : ∀ i j, C i ⊆ C j → ∃ A : ℂ → ρ.IntertwiningMap ρ,
      (∀ᶠ t in 𝓝 0, ∀ X v, A t (π i (x + t • w) X v) = π j (x + t • w) X (A t v)) ∧
      ∀ v (f : Dual ℂ V), Tendsto (fun t ↦ f (A t v)) (𝓝 0) (𝓝 (f (B i j v)))) :
    IsStandardSystem ρ π C w x B ∧
    ∃ c : J₀ → ℂ, c s = 1 ∧ (∀ i, c i ≠ 0) ∧
      ∀ i j, C i ⊆ C j → B i j = (c j / c i) • D i j := by
  have hb (i j) (hij : C i ⊆ C j) : IsRegularAlong w x (π i) (π j) (B i j) := by
    obtain ⟨A,hA,he⟩ := hl i j hij
    obtain ⟨h₀,hd',_⟩ := hd.regular i j hij
    obtain ⟨c,hc,_⟩ := hd'.compare_limit hG hr ha (hπ i) (hπ j) h₀ A (B i j) hA he
    rw [hc]
    exact hd'.smul c
  exact ⟨hd.prescribe s hs B hn hm hb,hd.scalars s hs B hn hm hb⟩

end Langlands.HarishChandra.IsStandardSystem
