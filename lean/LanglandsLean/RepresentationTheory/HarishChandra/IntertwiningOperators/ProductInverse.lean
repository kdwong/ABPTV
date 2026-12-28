import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.WallProduct
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.WallInverse
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.MultipleOperators

/-! # Generic inverses with controlled denominators -/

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

omit [AddCommGroup Ω] [Module ℂ Ω] in
/-- Only the equations on the smaller set are needed.

Blueprint: harish_chandra.product_inverse
-/
theorem HasMultiple.restrict {R : Subalgebra ℂ (Ω → ℂ)} {p f m : Ω → ℂ} {S T : Set Ω}
    (h : HasMultiple R S x p m f) (hs : T ⊆ S) : HasMultiple R T x p m f := by
  obtain ⟨d,hd,b,hb,he⟩ := h
  exact ⟨d,hd,b,hb,fun z hz ↦ he z (hs hz)⟩

set_option maxHeartbeats 900000 in
/-- A polynomial nonzero somewhere on each wall permits cancellation of
all denominators arising from inversion of the product.

Blueprint: harish_chandra.product_inverse
-/
theorem IsWallProduct.inverse (h : IsWallProduct α x I A)
    (hG : G.IsReductive) (hr : G.IsRational ρ) (ha : G.FiniteMultiplicities ρ)
    (hw : ∀ i, α i w = 1) {p : Ω → ℂ} (hp : p ∈ 𝓟)
    (hn : ∀ i ∈ I, ∃ y, α i y = α i x ∧ p y ≠ 0) :
    ∃ S : Set Ω, IsGenericAlong w S ∧ ∃ B : Ω → ρ.IntertwiningMap ρ,
      (∀ z ∈ S, ∀ v, B z (A z v) = v) ∧
      ∀ v (f : Dual ℂ V), HasMultiple 𝓟 S x p 1 (fun z ↦ f (B z v)) := by
  induction h with
  | identity =>
    refine ⟨Set.univ,fun _ ↦ by simp,fun _ ↦ IntertwiningMap.id ρ,
      fun _ _ _ ↦ rfl,fun v f ↦ ?_⟩
    exact (HasRegularValue.const (f v)).hasMultiple
  | single i F D hd hF _ hi =>
    have hinf : D.Infinite := by simpa only [compl_compl] using complement_infinite hd
    exact ⟨_,generic_coordinate (hw i) hd,wall_inverse hG hr hr ha ha (hw i) hp
      (hn i (Finset.mem_singleton_self _)) hinf (fun _ hz ↦ hz) hF hi⟩
  | @comp _ I J A B _ _ _ h₁ h₂ =>
    obtain ⟨S,hs,C,hC,hc⟩ := h₁ (fun i hi ↦ hn i (Finset.mem_union_left _ hi))
    obtain ⟨T,ht,F,hF,hf⟩ := h₂ (fun i hi ↦ hn i (Finset.mem_union_right _ hi))
    refine ⟨S ∩ T,hs.inter ht,fun z ↦ (C z).comp (F z),fun z hz v ↦ ?_,fun v f ↦ ?_⟩
    · change C z (F z (B z (A z v))) = v
      rw [hF z hz.2,hC z hz.1]
    · have ht' := multiple_comp (A := F) (B := C) (S := S ∩ T) hG hr ha
        (fun u g ↦ (hf u g).restrict Set.inter_subset_right)
        (fun u g ↦ (hc u g).restrict Set.inter_subset_left) v f
      rw [one_mul] at ht'
      exact ht'

end Langlands.HarishChandra
