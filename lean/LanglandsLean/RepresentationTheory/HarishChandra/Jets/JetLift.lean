import LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetDiagonal
import LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetEquivariance

/-! # The extended action on the space of derivatives -/

noncomputable section

open Module LieAlgebra

namespace Langlands.HarishChandra.Jet

variable {L U : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup U] [Module ℂ U] {S T : L →ₗ[ℂ] End ℂ U} (y : End ℂ L)

set_option quotPrecheck false
local notation "W" => U × (Dual ℂ L →ₗ[ℂ] U)

variable {q : U} {B : L →ₗ[ℂ] Dual ℂ L}

private theorem comm_diagonal (A : End ℂ U) (X : L) :
    diagonal L A * extension S y X - extension S y X * diagonal L A =
      diagonal L (A * S X - S X * A) := by
  refine LinearMap.ext fun v ↦ Prod.ext rfl (LinearMap.ext fun f ↦ ?_)
  change A ((extension S y X v).2 f) - (extension S y X (diagonal L A v)).2 f =
    A (S X (v.2 f)) - S X (A (v.2 f))
  rw [(extension_apply _ _ _ _ _).2,(extension_apply _ _ _ _ _).2,map_sub,map_add,map_smul]
  change A (S X (v.2 f)) + f (y X) • A v.1 - A (v.2 (f.comp (ad ℂ L X))) -
      (S X (A (v.2 f)) + f (y X) • A v.1 - A (v.2 (f.comp (ad ℂ L X)))) = _
  abel

set_option maxHeartbeats 600000 in
/-- The affine action on the extended space has the same principal pairing.

Blueprint: harish_chandra.jet_lift
-/
theorem IsAffineAction.extension (h : IsAffineAction S T q B)
    (hy : ∀ X Y, y ⁅X,Y⁆ = ⁅y X,Y⁆ + ⁅X,y Y⁆)
    (R : Submodule ℂ (End ℂ U)) (ht : ∀ X, T X ∈ R)
    (hr : ∀ A ∈ R, ∃ c : ℂ, A q = c • q)
    (hd : ∀ A ∈ R, ∀ X, A * S X - S X * A ∈ R) :
    IsAffineAction (Jet.extension S y) ((diagonal L).comp T) (q,0) B := by
  refine of_multipliers (extension_bracket _ _ h.bracket hy) ?_ ?_ ?_ ?_
    (R.map (diagonal L)) (fun X ↦ ⟨T X,ht X,rfl⟩) ?_ ?_
  · rw [← extension_add]
    exact extension_bracket _ _ h.affine hy
  · exact fun X Y v ↦ Prod.ext (h.commute X Y v.1) (LinearMap.ext fun f ↦ h.commute X Y (v.2 f))
  · exact fun X ↦ Prod.ext (h.initial X) (LinearMap.ext fun _ ↦ map_zero (T X))
  · intro X Y
    have he := h.graded X Y 0 q (mem_order S q 0)
    rw [h.initial,map_zero,sub_zero,order,Submodule.mem_bot,sub_eq_zero] at he
    refine Prod.ext he (LinearMap.ext fun f ↦ ?_)
    change T X ((Jet.extension S y Y (q,0)).2 f) = (B Y X) • (0:U)
    rw [(extension_apply _ _ _ _ _).2]
    simp only [LinearMap.zero_apply,map_zero,zero_add,sub_zero,map_smul,h.initial,smul_zero]
  · rintro _ ⟨A,ha,rfl⟩
    obtain ⟨c,hc⟩ := hr _ ha
    exact ⟨c,Prod.ext hc (LinearMap.ext fun _ ↦ (map_zero A).trans (smul_zero c).symm)⟩
  · rintro _ ⟨A,ha,rfl⟩ X
    exact ⟨_,hd _ ha X,(comm_diagonal _ _ _).symm⟩

/-- The first component is the unextended coefficient.

Blueprint: harish_chandra.jet_lift
-/
theorem IsDualPair.extension_fst {ι : Type*} [Fintype ι] {e z : ι → L}
    (b : IsDualPair B e z) (q : U) (n : ℕ) :
    (coefficient (extension S y) ((diagonal L).comp T) e z (q,0) n).1 =
      coefficient S T e z q n :=
  b.coefficient_map (S := extension S y) (T := (diagonal L).comp T)
    LinearMap.id Function.surjective_id (fun _ _ ↦ rfl) (LinearMap.fst _ _ _)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (q := (q,0)) rfl n

end Langlands.HarishChandra.Jet
