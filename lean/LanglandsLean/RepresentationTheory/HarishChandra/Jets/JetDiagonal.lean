import LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetMultipliers
import Mathlib.Algebra.Lie.OfAssociative

/-! # Transporting a Levi direction on the nilradical -/

noncomputable section

open Module LieAlgebra

namespace Langlands.HarishChandra.Jet

variable {L U : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup U] [Module ℂ U] (S T : L →ₗ[ℂ] End ℂ U) (y : End ℂ L)

set_option quotPrecheck false
local notation "W" => U × (Dual ℂ L →ₗ[ℂ] U)

/-- Acting only in the first tensor factor.

Blueprint: harish_chandra.jet_diagonal
-/
def diagonal (L : Type*) [LieRing L] [LieAlgebra ℂ L] :
    End ℂ U →ₗ[ℂ] End ℂ (U × (Dual ℂ L →ₗ[ℂ] U)) where
  toFun A :=
    { toFun := fun v ↦ (A v.1,A.comp v.2)
      map_add' := fun v w ↦ Prod.ext (map_add A v.1 w.1) (LinearMap.ext fun f ↦ map_add A (v.2 f) (w.2 f))
      map_smul' := fun c v ↦ Prod.ext (map_smul A c v.1) (LinearMap.ext fun f ↦ map_smul A c (v.2 f)) }
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl

private def component (X : L) (v : W) : Dual ℂ L →ₗ[ℂ] U where
  toFun f := S X (v.2 f) + f (y X) • v.1 - v.2 (f.comp (ad ℂ L X))
  map_add' f g := by
    simp only [map_add,LinearMap.add_apply,add_smul,LinearMap.add_comp]
    abel
  map_smul' c f := by
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,mul_smul,
      RingHom.id_apply,LinearMap.smul_comp,smul_sub,smul_add]

private def operator (X : L) : End ℂ (W) where
  toFun v := (S X v.1, component S y X v)
  map_add' v w := by
    refine Prod.ext (map_add _ _ _) (LinearMap.ext fun f ↦ ?_)
    simp only [component,LinearMap.coe_mk,AddHom.coe_mk,Prod.snd_add,Prod.fst_add,
      LinearMap.add_apply,map_add,smul_add]
    abel
  map_smul' c v := by
    refine Prod.ext (map_smul _ _ _) (LinearMap.ext fun f ↦ ?_)
    simp only [component,LinearMap.coe_mk,AddHom.coe_mk,Prod.smul_snd,Prod.smul_fst,
      RingHom.id_apply,LinearMap.smul_apply,map_smul,smul_add,smul_sub,smul_comm c]

/-- The derivative acting also in the space spanned by the Levi
direction and the nilradical.

Blueprint: harish_chandra.jet_diagonal
-/
def extension : L →ₗ[ℂ] End ℂ (W) where
  toFun X := operator S y X
  map_add' X Z := by
    refine LinearMap.ext fun v ↦ Prod.ext ?_ (LinearMap.ext fun f ↦ ?_)
    · exact LinearMap.congr_fun (map_add S X Z) v.1
    · change component S y (X+Z) v f = component S y X v f + component S y Z v f
      simp only [component,LinearMap.coe_mk,AddHom.coe_mk,map_add,LinearMap.add_apply,
        LinearMap.comp_add,add_smul]
      abel
  map_smul' c X := by
    refine LinearMap.ext fun v ↦ Prod.ext ?_ (LinearMap.ext fun f ↦ ?_)
    · exact LinearMap.congr_fun (map_smul S c X) v.1
    · change component S y (c • X) v f = c • component S y X v f
      simp only [component,LinearMap.coe_mk,AddHom.coe_mk,map_smul,LinearMap.smul_apply,
        LinearMap.comp_smul,smul_eq_mul,mul_smul,smul_add,smul_sub]

/-- Evaluation of the two components.

Blueprint: harish_chandra.jet_diagonal
-/
theorem extension_apply (X : L) (v : W) (f : Dual ℂ L) :
    (extension S y X v).1 = S X v.1 ∧
    (extension S y X v).2 f =
      S X (v.2 f) + f (y X) • v.1 - v.2 (f.comp (ad ℂ L X)) := ⟨rfl,rfl⟩

/-- Affine shifts act only on the coefficient space.

Blueprint: harish_chandra.jet_diagonal
-/
theorem extension_add :
    extension (S+T) y = extension S y + (diagonal L).comp T := by
  refine LinearMap.ext fun X ↦ LinearMap.ext fun v ↦ Prod.ext rfl (LinearMap.ext fun f ↦ ?_)
  change (extension (S+T) y X v).2 f = (extension S y X v).2 f + T X (v.2 f)
  rw [(extension_apply _ _ _ _ _).2,(extension_apply _ _ _ _ _).2,
    LinearMap.add_apply,LinearMap.add_apply]
  abel

set_option maxHeartbeats 800000 in
/-- The right bracket relation is preserved by the extension.

Blueprint: harish_chandra.jet_diagonal
-/
theorem extension_bracket
    (hs : ∀ X Y u, S X (S Y u) - S Y (S X u) = -S ⁅X,Y⁆ u)
    (hy : ∀ X Y, y ⁅X,Y⁆ = ⁅y X,Y⁆ + ⁅X,y Y⁆)
    (X Y : L) (v : W) :
    extension S y X (extension S y Y v) - extension S y Y (extension S y X v) =
      -extension S y ⁅X,Y⁆ v := by
  refine Prod.ext (hs _ _ _) (LinearMap.ext fun f ↦ ?_)
  have he : f.comp (ad ℂ L ⁅X,Y⁆) =
      (f.comp (ad ℂ L X)).comp (ad ℂ L Y) - (f.comp (ad ℂ L Y)).comp (ad ℂ L X) := by
    ext Z
    simp only [LinearMap.comp_apply,LinearMap.sub_apply,ad_apply,lie_lie,map_sub]
  have hh : S X (S Y (v.2 f)) = S Y (S X (v.2 f)) - S ⁅X,Y⁆ (v.2 f) := by
    rw [sub_eq_add_neg,add_comm,← sub_eq_iff_eq_add,hs]
  change (extension S y X (extension S y Y v)).2 f -
      (extension S y Y (extension S y X v)).2 f = -(extension S y ⁅X,Y⁆ v).2 f
  simp only [(extension_apply _ _ _ _ _).2,he,map_sub,map_add,map_smul,hh,
    LinearMap.comp_apply,ad_apply,hy,show ⁅y X,Y⁆ = -⁅Y,y X⁆ from lie_skew _ _ |>.symm,
    map_neg,add_smul,neg_smul,(extension_apply S y X v f).1,(extension_apply S y Y v f).1]
  abel

end Langlands.HarishChandra.Jet
