import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.WallPrimitive

/-! # Nonvanishing at a parameter with a simple head and a simple socle -/

noncomputable section

open Langlands.RealCoveringGroups Module Representation

namespace Langlands.HarishChandra

variable {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω]
local notation "𝓟" => Algebra.adjoin ℂ (Set.range (fun b : Dual ℂ Ω ↦ (b : Ω → ℂ)))
local notation "𝓛" => Algebra.adjoin ℂ (Set.range (fun b : Dual ℂ ℂ ↦ (b : ℂ → ℂ)))

variable {ι K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  {G : ComplexAffineGroup K} {ρ : Representation ℂ K V}
  {α : ι → Dual ℂ Ω} {x w : Ω} {I J : Finset ι}
  {A B : Ω → ρ.IntertwiningMap ρ}

set_option maxHeartbeats 1250000 in
/-- Nonvanishing of a composition follows from the one-variable nature
of the factors and the extremal properties at the two endpoints. No
information about the subquotients of intermediate modules is required.

Blueprint: harish_chandra.wall_nonzero
-/
theorem IsWallProduct.nonzero [Finite ι] {D : Type*} [Monoid D]
    (h : IsWallProduct α x I A)
    (hG : G.IsReductive) (hr : G.IsRational ρ) (ha : G.FiniteMultiplicities ρ)
    (hc : ∃ S : Set V, S.Countable ∧ Submodule.span ℂ S = ⊤)
    (hα : Function.Injective α) (hw : ∀ i, α i w = 1)
    (π σ : Ω → Representation ℂ D V)
    (hπ : ∀ d v (a : Dual ℂ V), (fun z ↦ a (π z d v)) ∈ 𝓟)
    (hσ : ∀ d v (a : Dual ℂ V), (fun z ↦ a (σ z d v)) ∈ 𝓟)
    (L : (π x).IntertwiningMap (σ x))
    (hk : IsGreatest {C : Subrepresentation (π x) | C ≠ ⊤} (L.ker _ _))
    (hi : IsLeast {C : Subrepresentation (σ x) | C ≠ ⊥} (L.range _ _))
    (hl : ∀ F : (π x).IntertwiningMap (σ x), ∃! c : ℂ, F = c • L)
    (B : ρ.IntertwiningMap ρ) (hB : ∀ v, B v = L v)
    (ht : IsGenericAlong w {z | ∀ d v, A z (π z d v) = σ z d (A z v)}) :
    A x ≠ 0 := by
  intro hz
  obtain ⟨U,hU,_,hA⟩ := h.regular hG hr ha hw
  rw [hz] at hA
  obtain ⟨p,hp,hn,hf⟩ := coefficient_factor (S := U ∩ {z | ∀ d v, A z (π z d v) = σ z d (A z v)})
    hG hr ha π σ hπ hσ L hk hi hl B hB
    hz (fun _ hz ↦ hz.2) (hA.restrict Set.inter_subset_left)
  obtain ⟨u,f,h₀⟩ : ∃ u, ∃ f : Dual ℂ V, f (L u) ≠ 0 := by
    by_contra! he
    exact hk.1 (top_unique fun v _ ↦ (Module.forall_dual_apply_eq_zero_iff ℂ _).mp (he v))
  exact h.primitive hG hr ha hc hα hw hp (hU.inter ht) hf (L u) f h₀ hn

end Langlands.HarishChandra
