import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularLimit
import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularAlong

/-! # Tested scalar limits of intertwining families -/

noncomputable section

open Filter Topology
open Langlands.RealCoveringGroups Representation Module

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ K V} {τ : Representation ℂ K W}
  {G : ComplexAffineGroup K} (hG : G.IsReductive) (hr : G.IsRational ρ)
  (ha : G.FiniteMultiplicities ρ)

include hG hr ha

variable {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω] {x u : Ω}
  {σ : Ω → g →ₗ⁅ℂ⁆ End ℂ V} {δ : Ω → g →ₗ⁅ℂ⁆ End ℂ W}

set_option maxHeartbeats 1200000 in
/-- A detecting system of tests suffices. No limiting morphism, or even
a vector representing the limiting coefficients, is assumed.

Blueprint: harish_chandra.weak_values
-/
theorem IsRegularAlong.weak_value
    (hs : IsGenericAlong u {z | (joint ρ (σ z)).IsIrreducible})
    (hd : IsGenericAlong u {z | (joint τ (δ z)).IsIrreducible})
    {T : Hom ρ (σ x) τ (δ x)} (h : IsRegularAlong u x σ δ T)
    {J : Type*} (ℓ : J → Dual ℂ W) (hn : ∃ w i, ℓ i (T w) ≠ 0)
    (U : Set ℂ) (hu : ∀ C : Set ℂ, C.Countable → (𝓝[U \ C] (0 : ℂ)).NeBot)
    (B : ℂ → ρ.IntertwiningMap τ) (L : V → J → ℂ)
    (hb : ∀ᶠ t in 𝓝[U] 0, ∀ X v, B t (σ (x + t • u) X v) = δ (x + t • u) X (B t v))
    (hl : ∀ v i, Tendsto (fun t ↦ ℓ i (B t v)) (𝓝[U] 0) (𝓝 (L v i))) :
    ∃! c : ℂ, ∀ v i, L v i = c * ℓ i (T v) := by
  obtain ⟨S,hS,hA⟩ := h
  let D := S ∩ ({z | (joint ρ (σ z)).IsIrreducible} ∩ {z | (joint τ (δ z)).IsIrreducible})
  have hD : IsGenericAlong u D := hS.inter (hs.inter hd)
  obtain ⟨A,ha',ht⟩ := hA.restrict (show D ⊆ S from Set.inter_subset_left)
  let R := {t : ℂ | x + t • u ∉ D}
  let F := 𝓝[U \ R] (0 : ℂ)
  have : F.NeBot := hu R (hD x)
  have hF : F ≤ 𝓝[U] 0 := nhdsWithin_mono _ Set.sdiff_subset
  have hF' : F ≤ 𝓝[{t : ℂ | x + t • u ∈ D}] 0 :=
    nhdsWithin_mono _ (fun _ ht ↦ not_not.mp ht.2)
  obtain ⟨w,j,hj⟩ := hn
  have hm (v i) : L v i * ℓ j (T w) = ℓ i (T v) * L w j := by
    refine tendsto_nhds_unique_of_eventuallyEq
      (((hl v i).mono_left hF).mul (((ht w (ℓ j)).tendsto_along u).mono_left hF'))
      ((((ht v (ℓ i)).tendsto_along u).mono_left hF').mul ((hl w j).mono_left hF)) ?_
    have hmem : ∀ᶠ t in F, x + t • u ∈ D := Filter.mem_of_superset
      (hF' self_mem_nhdsWithin) (fun _ ht' ↦ ht')
    filter_upwards [hmem,hb.filter_mono hF] with t ht' he
    have : (joint ρ (σ (x+t • u))).IsIrreducible := ht'.2.1
    have : (joint τ (δ (x+t • u))).IsIrreducible := ht'.2.2
    exact simple_minor (τ := τ) (σ := σ (x+t • u)) (δ := δ (x+t • u)) hG hr ha
      (mkHom (B t).toLinearMap ((B t).isIntertwining _ _) he)
      (mkHom (A _).toLinearMap ((A _).isIntertwining _ _) (ha' _ ht')) v w (ℓ i) (ℓ j)
  refine ⟨L w j / ℓ j (T w),fun v i ↦ ?_,fun c hc ↦ ?_⟩
  · rw [div_mul_eq_mul_div,eq_div_iff hj,mul_comm (L w j)]
    exact hm v i
  exact (eq_div_iff hj).mpr (hc w j).symm

end Langlands.HarishChandra
