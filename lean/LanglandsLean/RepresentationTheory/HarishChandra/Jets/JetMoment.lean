import LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetDivergence
import LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetLift

/-! # A linear identity on nilradical derivatives -/

noncomputable section

open Module LieAlgebra

namespace Langlands.HarishChandra.Jet

variable {L U : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup U] [Module ℂ U] (S T : L →ₗ[ℂ] End ℂ U) (y : End ℂ L)

set_option quotPrecheck false
local notation "W" => U × (Dual ℂ L →ₗ[ℂ] U)

variable {ι : Type*} [Fintype ι] (d : Basis ι ℂ L) (R : End ℂ U)

/-- Contraction of the infinitesimal action on the Levi direction
and the nilradical.

Blueprint: harish_chandra.jet_moment
-/
def moment : (W) →ₗ[ℂ] U where
  toFun v := R v.1 + ∑ i, S (d i) (v.2 (d.coord i))
  map_add' v w := by
    simp only [Prod.fst_add,Prod.snd_add,LinearMap.add_apply,map_add,Finset.sum_add_distrib]
    abel
  map_smul' c v := by
    simp only [Prod.smul_fst,Prod.smul_snd,LinearMap.smul_apply,map_smul,RingHom.id_apply,
      smul_add,Finset.smul_sum]

/-- Evaluation of the contraction.

Blueprint: harish_chandra.jet_moment
-/
theorem moment_apply (v : W) :
    moment S d R v = R v.1 + ∑ i, S (d i) (v.2 (d.coord i)) := rfl

variable {S R y}
  (hs : ∀ X Y u, S X (S Y u) - S Y (S X u) = -S ⁅X,Y⁆ u)
  (hr : ∀ X u, R (S X u) = S X (R u) - S (y X) u)

include hs hr

/-- Equivariance under each nilradical derivative.

Blueprint: harish_chandra.jet_moment
-/
theorem moment_extension (X : L) (v : W) :
    moment S d R (extension S y X v) = S X (moment S d R v) := by
  have he (i : ι) :
      S (d i) (S X (v.2 (d.coord i))) =
        S X (S (d i) (v.2 (d.coord i))) + S ⁅X,d i⁆ (v.2 (d.coord i)) := by
    rw [← neg_neg (S ⁅X,d i⁆ _),← hs]
    abel
  rw [moment_apply,moment_apply,(extension_apply S y X v 0).1,hr,map_add,map_sum]
  simp only [(extension_apply S y X v _).2,map_sub,map_add,he,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,contract_coordinates,contract_transpose,ad_apply]
  abel

/-- If the initial functional is killed, so is every derivative.

Blueprint: harish_chandra.jet_moment
-/
theorem moment_vanish {q : U} (hq : R q = 0) (m : ℕ) :
    order (extension S y) (q,0) m ≤ LinearMap.ker (moment S d R) := by
  induction m with
  | zero => exact bot_le
  | succ m ih =>
    apply order_le
    · simp only [LinearMap.mem_ker,moment_apply,hq,LinearMap.zero_apply,map_zero,
        Finset.sum_const_zero,add_zero]
    · intro X v hv
      rw [LinearMap.mem_ker,moment_extension d hs hr,LinearMap.mem_ker.mp (ih hv),map_zero]

omit hs hr in
/-- Adding a family of operators of lower order preserves generation.

Blueprint: harish_chandra.jet_moment
-/
theorem IsAffineAction.order_le_add {T : L →ₗ[ℂ] End ℂ U} {q : U} {B : L →ₗ[ℂ] Dual ℂ L}
    (h : IsAffineAction S T q B) (m : ℕ) : order S q m ≤ order (S+T) q m := by
  induction m with
  | zero => exact bot_le
  | succ m ih =>
    apply order_le _ _ (mem_order _ _ _)
    intro X v hv
    have he := apply_mem (S+T) q X (ih hv)
    have ht := h.lower X m v (order_mono _ _ (Nat.le_succ _) hv)
    simpa only [LinearMap.add_apply,add_sub_cancel_right] using
      Submodule.sub_mem _ he (order_mono _ _ (Nat.le_succ _) (ih ht))

end Langlands.HarishChandra.Jet
