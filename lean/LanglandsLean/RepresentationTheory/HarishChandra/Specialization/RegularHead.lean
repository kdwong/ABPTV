import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.StandardRatios
import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.RegularDenominator
import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularSpecialization

/-! # Specialization in arbitrary dimension using the head and socle -/

noncomputable section

open Langlands.RealCoveringGroups Representation Module

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K V Ω g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] {G : ComplexAffineGroup K} {ρ : Representation ℂ K V}
  (hG : G.IsReductive) (hr : G.IsRational ρ) (ha : G.FiniteMultiplicities ρ)
  (R : Subalgebra ℂ (Ω → ℂ)) (S : Set Ω) (x : Ω)
  (σ δ : Ω → g →ₗ⁅ℂ⁆ End ℂ V)

include hG hr ha

set_option maxHeartbeats 1400000 in
/-- At a standard point with simple head and socle and scalar uniqueness,
pointwise injective morphisms off the point suffice for a regular
family with the specified value at the point.

Blueprint: harish_chandra.regular_head
-/
theorem regular_head
    (hσ : ∀ d v (a : Dual ℂ V), (fun z ↦ a (joint ρ (σ z) d v)) ∈ R)
    (hδ : ∀ d v (a : Dual ℂ V), (fun z ↦ a (joint ρ (δ z) d v)) ∈ R)
    (L : Hom ρ (σ x) ρ (δ x))
    (hk : IsGreatest {C : Subrepresentation (joint ρ (σ x)) | C ≠ ⊤} (L.ker _ _))
    (hi : IsLeast {C : Subrepresentation (joint ρ (δ x)) | C ≠ ⊥} (L.range _ _))
    (hl : ∀ F : Hom ρ (σ x) ρ (δ x), ∃! c : ℂ, F = c • L)
    (hex : ∀ z ∈ S, z ≠ x → ∃ T : Hom ρ (σ z) ρ (δ z), Function.Injective T) :
    IsRegularSpecialization R S x σ δ L := by
  classical
  obtain ⟨u,f,hf⟩ : ∃ u, ∃ f : Dual ℂ V, f (L u) ≠ 0 := by
    by_contra! he
    exact hk.1 (top_unique fun v _ ↦ (Module.forall_dual_apply_eq_zero_iff ℂ _).mp (he v))
  have hu : u ≠ 0 := fun he ↦ hf (by rw [he,map_zero,map_zero])
  have aux (z : Ω) : ∃ T : Hom ρ (σ z) ρ (δ z), (z ∈ insert x S → T u ≠ 0) ∧
      (z = x → ∀ v, T v = L v) := by
    by_cases h : z = x
    · subst z
      exact ⟨L,fun _ he ↦ hf (by rw [he,map_zero]),fun _ _ ↦ rfl⟩
    by_cases hz : z ∈ S
    · obtain ⟨T,ht⟩ := hex z hz h
      exact ⟨T,fun _ he ↦ hu (ht (he.trans (map_zero T).symm)),fun h' ↦ (h h').elim⟩
    exact ⟨0,fun hz' ↦ (hz (hz'.resolve_left h)).elim,fun h' ↦ (h h').elim⟩
  choose A hA hx using aux
  let T := fun z ↦ Hom.group (A z)
  let c := fun z ↦ f (T z u)
  have hh := standard_ratios hG hr ha R (insert x S) x
    (fun z ↦ joint ρ (σ z)) (fun z ↦ joint ρ (δ z)) hσ hδ L hk hi hl T
    (fun z _ ↦ (A z).isIntertwining _ _) (hx x rfl) u f hf
  obtain ⟨U,hU,hv⟩ := finite_images hG ha hr u
  obtain ⟨d,hd,hn,hz⟩ := normalizing_denominator (x := x) (S := insert x S) (R := R)
    (fun z ↦ T z u) ⟨U,hU,fun z ↦ hv (T z)⟩ hA c (hh u)
  refine ⟨fun z ↦ (c x / c z) • T z,fun z _ X v ↦ ?_,fun v b ↦ ?_⟩
  · change (c x / c z) • A z (σ z X v) = δ z X ((c x / c z) • A z v)
    rw [Hom.lie,map_smul]
  · obtain ⟨p,hp,q,hq,hp₀,he,he'⟩ := regular_ratio (f := fun z ↦ b (T z v)) hd hn
      (Set.mem_insert x S) hz (hh v b)
    refine ⟨p,hp,q,hq,hp₀,fun z hs ↦ ?_,?_⟩
    · change p z * b ((c x / c z) • T z v) = _
      rw [map_smul,smul_eq_mul]
      exact he z (Set.mem_insert_of_mem _ hs)
    · rw [← hx x rfl v]
      exact he'

end Langlands.HarishChandra
