import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.LeviCoinvariants
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.NormalizedInduction

/-! # Restriction and the joint action -/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.PairEmbedding

open Parabolic
attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K l g V : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V]
  {Q : HarishChandraPair H l} {P : HarishChandraPair K g}
  (c : PairEmbedding Q P)

/-- The simultaneous action of the restricted module.

Blueprint: harish_chandra.restriction_joint
-/
theorem restrict_joint (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V) :
    joint (ρ.comp c.i) (σ.comp c.b) = (joint ρ σ).comp (inclusion c.i c.b) :=
  FreeMonoid.hom_eq (by rintro (_|_) <;> rfl)

/-- An algebraic pair module still satisfies the defining relations
after restriction.

Blueprint: harish_chandra.restriction_joint
-/
theorem restrict_relations (X : GK P) :
    ∀ v, Relations Q (X.obj.ρ.comp (inclusion c.i c.b)) v := by
  apply (exists_joint_iff Q _).mp
  exact ⟨_,_,c.restrict X.compatible,by rw [restrict_joint,X.joint_eq]⟩

/-- Inverse group and Lie maps induce inverse changes of generators.

Blueprint: harish_chandra.restriction_joint
-/
theorem inverse_words (d : PairEmbedding P Q) (hk : ∀ k, c.i (d.i k) = k)
    (hg : ∀ Y, c.b (d.b Y) = Y) (w : FreeMonoid (K ⊕ g)) :
    inclusion c.i c.b (inclusion d.i d.b w) = w := by
  have h : (inclusion c.i c.b).comp (inclusion d.i d.b) = MonoidHom.id _ := by
    apply FreeMonoid.hom_eq
    rintro (k|Y)
    · change FreeMonoid.of (.inl (c.i (d.i k)) : K ⊕ g) = _
      rw [hk]; rfl
    change FreeMonoid.of (.inr (c.b (d.b Y)) : K ⊕ g) = _
    rw [hg]; rfl
  exact DFunLike.congr_fun h w

end Langlands.HarishChandra.PairEmbedding
