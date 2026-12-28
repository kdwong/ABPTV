import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.TransverseWall
import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.FactorRestriction
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.ProductInverse

/-! # A product over distinct walls has no common vanishing factor -/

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

set_option maxHeartbeats 1150000 in
/-- Every common factor of the scalar coefficients of a product
over distinct walls is a unit at the point of specialization.

Blueprint: harish_chandra.wall_primitive
-/
theorem IsWallProduct.primitive [Finite ι] (h : IsWallProduct α x I A)
    (hG : G.IsReductive) (hr : G.IsRational ρ) (ha : G.FiniteMultiplicities ρ)
    (hc : ∃ S : Set V, S.Countable ∧ Submodule.span ℂ S = ⊤)
    (hα : Function.Injective α) (hw : ∀ i, α i w = 1)
    {p : Ω → ℂ} (hp : p ∈ 𝓟) {S : Set Ω} (hs : IsGenericAlong w S)
    (hf : IsCoefficientFactor 𝓟 S x p A)
    (u : V) (f : Dual ℂ V) (hu : f u ≠ 0) : p x ≠ 0 := by
  obtain ⟨U,hU,hray,hreg⟩ := h.regular hG hr ha hw
  have hd : IsCoefficientFactor 𝓟 (S ∩ U) x p A := by
    intro v g
    obtain ⟨a,h₁,b,h₂,hn,he⟩ := hf v g
    exact ⟨a,h₁,b,h₂,hn,fun _ hz ↦ he _ hz.1⟩
  have hn (i) (hi : i ∈ I) : ∃ y, α i y = α i x ∧ p y ≠ 0 := by
    by_contra! hz
    obtain ⟨y,hy,ht⟩ := transverse_wall hα hw i
    obtain ⟨D,hD,hi'⟩ := h.transverse i hy ht
    have hv := hd.vanishes_along hp (hs.inter hU).dense Set.inter_subset_right hreg
      (hray y) (fun t ↦ hz _ (by rw [map_add,map_smul,hy,smul_zero,add_zero]))
    have h₀ := countable_support_of_coefficients hG hr ha hc (fun t : ℂ ↦ A (x + t • y)) hv
    obtain ⟨t,ht⟩ := (complement_infinite (hD.union h₀)).nonempty
    have ht' : t ∈ D := Classical.byContradiction fun he ↦ ht (.inl he)
    exact ht (.inr ((hi' _ ht').1 hi))
  obtain ⟨T,hT,B,hB,hb⟩ := h.inverse hG hr ha hw hp hn
  exact multiple_inverse (A := A) (C := B) hG hr ha hp (hs.inter hT).dense
    (fun z hz ↦ hB z hz.2)
    (fun v g ↦ (hf.multiple v g).restrict Set.inter_subset_left)
    (fun v g ↦ (hb v g).restrict Set.inter_subset_right) u f hu

end Langlands.HarishChandra
