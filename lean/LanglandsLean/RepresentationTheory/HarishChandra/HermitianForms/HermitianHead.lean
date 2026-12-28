import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.LongHermitianForm
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.RadicalSocle
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.Serre
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.PairActions
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.ComplexScalarRestriction

/-! # The Hermitian form on the head attached to a long operator -/

noncomputable section

open Langlands.RealCoveringGroups Module
open Representation (IntertwiningMap)
open scoped TensorProduct

namespace Langlands.HarishChandra.GK

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] complexModuleReal complexModuleScalarTower

variable {C K L : Type*} [Group C] [Group K] [LieRing L] [LieAlgebra ℝ L]
  {P : HarishChandraPair K (ℂ ⊗[ℝ] L)} {r : C →* K} (I O : GK P)
  {D : O.obj ≃ₗ⋆[ℂ] (finitePart I.compact.dual).toSubmodule}

local notation "U₀" => (Set.range fun X : L ↦ (1 : ℂ) ⊗ₜ[ℝ] X)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 2300000 in
/-- A generator of the opposite morphisms with kernel the radical gives the
invariant form and the unitarity criterion for the canonical head.

Blueprint: harish_chandra.hermitian_head
-/
theorem hermitian_head (h : IsHermitianDuality r U₀ I.compact I.differential
    O.compact O.differential D) (hr : P.group.Dense r)
    (T : IntertwiningMap I.obj.ρ O.obj.ρ) (hn : T ≠ 0)
    (ht : ∀ S : IntertwiningMap I.obj.ρ O.obj.ρ, ∃! c : ℂ, S = c • T)
    (hk : T.ker _ _ = I.radical) :
    (∃ u, (D (T u)).val u ≠ 0) ∧ ∀ u, (D (T u)).val u ≠ 0 →
      ∃ H : I.obj →ₗ⋆[ℂ] Dual ℂ I.obj,
        (∀ v w, H v w = ((D (T u)).val u)⁻¹ * (D (T v)).val w) ∧
        IsInvariantSesquilinear r U₀ I.compact I.differential H ∧ H.IsSymm ∧ H u u = 1 ∧
        (∀ v, (∀ w, H v w = 0) ↔ T v = 0) ∧
        (∀ A, IsInvariantSesquilinear r U₀ I.compact I.differential A → A = A u u • H) ∧
        (∃! F : I.head.obj →ₗ⋆[ℂ] Dual ℂ I.head.obj,
          IsInvariantHermitianForm (I.head.compact.comp r) (realLieAction I.head.differential) F ∧
          F.Nondegenerate ∧ ∀ v w, F ((projection (X := I) I.radical).hom.hom v)
            ((projection (X := I) I.radical).hom.hom w) = H v w) ∧
        (IsUnitarizable (I.head.compact.comp r) (realLieAction I.head.differential) ↔
          ∀ v, 0 ≤ (H v v).re) := by
  let t : Hom I.compact I.differential O.compact O.differential :=
    ⟨T.toLinearMap,fun w ↦ by rw [I.joint_eq,O.joint_eq]; exact T.isIntertwining' w⟩
  have hn' : t ≠ 0 := fun he ↦ hn (DFunLike.ext _ _ fun x ↦ DFunLike.congr_fun he x)
  have ht' (s : Hom I.compact I.differential O.compact O.differential) :
      ∃! c : ℂ, s = c • t := by
    let S : IntertwiningMap I.obj.ρ O.obj.ρ := ⟨s.toLinearMap,fun w ↦ by
      rw [← I.joint_eq,← O.joint_eq]
      exact s.isIntertwining' w⟩
    obtain ⟨c,hc,hu⟩ := ht S
    exact ⟨c,DFunLike.ext _ _ fun v ↦ DFunLike.congr_fun hc v,
      fun y hy ↦ hu y (DFunLike.ext _ _ fun v ↦ DFunLike.congr_fun hy v)⟩
  let q := GK.intertwiner (X := I) (Y := I.head) (projection (X := I) I.radical)
    I.joint_eq.symm I.head.joint_eq.symm
  have hq : Function.Surjective q := I.radical.toSubmodule.mkQ_surjective
  have he (v) : t v = 0 ↔ q v = 0 := by
    change v ∈ (T.ker _ _).toSubmodule ↔ I.radical.toSubmodule.mkQ v = 0
    rw [hk]
    exact Submodule.Quotient.mk_eq_zero _ |>.symm
  obtain ⟨hu,hH⟩ := h.long_hermitian_form hr I.compatible.1 O.compatible.1 t hn' ht' q hq he
  exact ⟨hu,fun u h₀ ↦ ⟨((D (T u)).val u)⁻¹ • dualityForm D t,
    fun _ _ ↦ rfl,hH u h₀⟩⟩

end Langlands.HarishChandra.GK
