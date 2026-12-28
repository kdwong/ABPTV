import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.AmbientRepresentatives
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RadialMultiplicity

/-! # Weyl transport of restricted root spaces -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

universe w₀ κ γ ε

variable {ι X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y}
  {b : R.Base} {J : Set ι}
  {K : Type κ} {g : Type γ} {l : Type ε} {H p u : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}

variable {A : Splitting e p} {a : l} {i : u →ₗ⁅ℂ⁆ g} {N : Set l}

variable (C : CartanChamber.{w₀} b J A a i N)
include C

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable [Fintype ι] [R.IsCrystallographic] [R.IsReduced]

variable {I : Type*} [Fintype I] {Z : I → P.group.Lie} {S : SplitCartan P b Z}
  (hA : ∀ y, S.A y = -e.b (C.H₀ (y,0)))
include hA

set_option maxHeartbeats 1600000 in
/-- Representatives of simple reflections suffice for the equality of dimensions.

Blueprint: unitary_shimura.ambient_multiplicities
-/
theorem CartanChamber.restricted_dimension (w : R.weylGroup) (v : X) :
    finrank ℂ (S.oppositeWeightSpace (w • v)) = finrank ℂ (S.oppositeWeightSpace v) := by
  have := P.finite
  have hl (w : R.weylGroup) (v : X) :
      finrank ℂ (S.oppositeWeightSpace v) ≤ finrank ℂ (S.oppositeWeightSpace (w • v)) := by
    obtain ⟨k,hk⟩ := C.representative w
    have ha (y) : P.adjoint k (S.A y) = S.A (y.comp (R.weylGroupRootRep w)) := by
      rw [hA,map_neg,hk,hA]
      simp only [splitPull,LinearMap.zero_comp]
    have hj : Function.Injective (P.adjoint k) := by
      intro x y h
      have he := congrArg (P.adjoint k⁻¹) h
      simpa only [← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply] using he
    have hc (x : g) : P.adjoint k (P.adjoint k⁻¹ x) = x := by
      rw [← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply]
    have h (x : S.oppositeWeightSpace v) :
        P.adjoint k⁻¹ x.val ∈ S.oppositeWeightSpace (w • v) := by
      refine (Submodule.mem_iInf _).mpr fun y ↦ End.mem_eigenspace_iff.mpr ?_
      change ⁅S.A y,P.adjoint k⁻¹ x.val⁆ = _
      apply hj
      rw [P.map_lie,ha,hc,map_smul,hc]
      exact End.mem_eigenspace_iff.mp
        ((Submodule.mem_iInf _).mp x.property (y.comp (R.weylGroupRootRep w)))
    let f := ((P.adjoint k⁻¹).comp (S.oppositeWeightSpace v).subtype).codRestrict _ h
    refine f.finrank_le_finrank_of_injective fun x y he ↦ Subtype.ext ?_
    have hh : P.adjoint k⁻¹ x.val = P.adjoint k⁻¹ y.val := congrArg Subtype.val he
    simpa only [hc] using congrArg (P.adjoint k) hh
  have hh := hl w⁻¹ (w • v)
  rw [inv_smul_smul] at hh
  exact le_antisymm hh (hl w v)

set_option maxHeartbeats 1800000 in
/-- The complex roots restricting to the simple roots give positive multiplicity.

Blueprint: unitary_shimura.ambient_multiplicities
-/
theorem CartanChamber.radial_multiplicities (D : Finset ℝ) (hd : 1 ∈ D)
    (hp : ∀ d ∈ D, 0 < d) :
    (∀ (w : R.weylGroup) k,
      S.radialMultiplicity D (R.weylGroupToPerm w k) = S.radialMultiplicity D k) ∧
    ∀ k ∈ b.support, 0 < S.radialMultiplicity D k := by
  have := P.finite
  constructor
  · intro w k
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← R.weylGroup_apply_root,← smul_comm w d,C.restricted_dimension hA]
  intro k hk
  refine Finset.sum_pos' (fun d h ↦ mul_nonneg (hp d h).le (Nat.cast_nonneg _))
    ⟨1,hd,?_⟩
  rw [one_mul,one_smul,Nat.cast_pos]
  obtain ⟨β,hβ⟩ := C.restricted ⟨k,hk⟩
  obtain ⟨x,hx,h₀⟩ := β.val.exists_ne_zero
  have hh : C.j x ∈ S.oppositeWeightSpace (R.root k) := by
    refine (Submodule.mem_iInf _).mpr fun y ↦ End.mem_eigenspace_iff.mpr ?_
    change ⁅S.A y,C.j x⁆ = _
    have hv : ⁅(C.Z (y,0)).val,x⁆ = (y (R.root k) : ℂ) • x :=
      (IsKilling.lie_eq_smul_of_mem_rootSpace hx (C.Z (y,0))).trans (by rw [hβ])
    rw [hA,← C.hZ,neg_lie,← LieHom.map_lie,hv,map_smul,neg_smul]
  refine finrank_pos_iff_exists_ne_zero.mpr ⟨⟨C.j x,hh⟩,fun h ↦ h₀ (C.injective ?_)⟩
  rw [map_zero]
  exact congrArg Subtype.val h

end Langlands.RealCoveringGroups.StandardIntegral
