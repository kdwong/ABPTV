import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactFrobenius
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.RegularEvaluation

/-! # Regular specialization and parabolic induction -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Representation Module

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {Ω H K p l g V W E F : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V} {τ : Representation ℂ K W}
  {η : Representation ℂ H E} {π : Representation ℂ H F}
  {R : Subalgebra ℂ (Ω → ℂ)} {S : Set Ω} {x : Ω}

set_option maxHeartbeats 1200000 in
/-- A morphism of the inducing modules lifts to a unique simultaneous
morphism. The lift of a regular specialization is a regular specialization.

Blueprint: harish_chandra.induced_specialization
-/
theorem induced_specialization {i : H →* K} (j : p →ₗ⁅ℂ⁆ g) (r : p →ₗ⁅ℂ⁆ l)
    (ν : Ω → LieCharacter ℂ l)
    (d : Ω → l →ₗ⁅ℂ⁆ End ℂ E) (b : Ω → l →ₗ⁅ℂ⁆ End ℂ F)
    (σ : Ω → g →ₗ⁅ℂ⁆ End ℂ V) (δ : Ω → g →ₗ⁅ℂ⁆ End ℂ W)
    (hs : ∀ X, ∃ Y Z, X = j Y + P.embedding Z)
    (hV : ∀ z, IsGKModule P ρ (σ z)) (hW : ∀ z, IsGKModule P τ (δ z))
    (ha : P.group.FiniteMultiplicities τ)
    (e : IntertwiningMap (ρ.comp i) η) (q : IntertwiningMap (τ.comp i) π)
    (he : ∀ z Y v, e (σ z (j Y) v) = action r (ν z) (d z) Y (e v))
    (hq : ∀ z Y v, q (δ z (j Y) v) = action r (ν z) (b z) Y (q v))
    (hi : ∀ v, (∀ k, q (τ k v) = 0) → v = 0)
    (hf : ∀ f, IsCompactSection P.group i π f → ∃ v, ∀ k, q (τ k v) = f k)
    (U : Hom η (d x) π (b x)) (hu : IsRegularSpecialization R S x d b U) :
    ∃ T : Hom ρ (σ x) τ (δ x), (∀ v, q (T v) = U (e v)) ∧
      IsRegularSpecialization R S x σ δ T ∧
      ∀ B : Hom ρ (σ x) τ (δ x), (∀ v, q (B v) = U (e v)) → B = T := by
  classical
  have lift (z : Ω) (C : Hom η (d z) π (b z)) :
      ∃! T : Hom ρ (σ z) τ (δ z), ∀ v, q (T v) = C (e v) := by
    refine compact_frobenius j r (ν z) (b z) hs (hV z) (hW z) q (hq z) hi hf
      ((Hom.group C).comp e) ?_
    intro Y v
    change C (e (σ z (j Y) v)) = action r (ν z) (b z) Y (C (e v))
    rw [he]
    change C (d z (r Y) (e v) + (ν z (r Y) + halfTrace r Y) • e v) = b z (r Y) (C (e v)) +
      (ν z (r Y) + halfTrace r Y) • C (e v)
    rw [map_add, Hom.lie, map_smul]
  obtain ⟨T,hT,ht⟩ := lift x U
  refine ⟨T,hT,?_,ht⟩
  obtain ⟨A,hA,hval⟩ := hu
  have hex (z : Ω) : ∃ B : Hom ρ (σ z) τ (δ z), z ∈ S → ∀ v, q (B v) = A z (e v) := by
    by_cases hz : z ∈ S
    · let a : Hom η (d z) π (b z) :=
        mkHom (A z).toLinearMap ((A z).isIntertwining _ _) (hA z hz)
      obtain ⟨B,hB,_⟩ := lift z a
      exact ⟨B,fun _ ↦ hB⟩
    · exact ⟨0,fun h ↦ (hz h).elim⟩
  choose B hB using hex
  refine ⟨fun z ↦ Hom.group (B z),fun z _ ↦ Hom.lie (B z),?_⟩
  apply regular_of_evaluation P.reductive (hV x).1 ha q.toLinearMap hi
    (fun z ↦ Hom.group (B z)) (Hom.group T)
  intro v f
  change HasRegularValue R S x (fun z ↦ f (q (B z v))) (f (q (T v)))
  rw [hT]
  exact (hval (e v) f).congr fun z hz ↦ congrArg f (hB z hz v).symm

end Langlands.HarishChandra.Parabolic
