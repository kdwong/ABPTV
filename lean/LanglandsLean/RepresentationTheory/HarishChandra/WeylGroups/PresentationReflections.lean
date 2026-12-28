import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberCoordinates
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedPerturbation

/-! # Simple restricted reflections and occurrence of the simple restricted weights -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

universe κ γ ε

variable {ι X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y}
  {b : R.Base}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1500000 in
/-- A simple reflection reverses one sign and fixes the corresponding hyperplane.

Blueprint: unitary_shimura.presentation_reflections
-/
theorem simple_reflection_coordinates [Fintype ι] [R.IsCrystallographic] [R.IsReduced]
    (j : b.support) :
    let s := fun x : Dual ℝ X ↦ x.comp (R.weylGroupRootRep (RootPairing.weylGroup.ofIdx R j))
    (∀ x : Dual ℝ X, x (R.root j) = 0 → s x = x) ∧
      ∀ x : Dual ℝ X, (∀ i, b.IsPos i → 0 < x (R.root i)) →
        s x (R.root j) = -x (R.root j) ∧ ∀ i, b.IsPos i → i ≠ j.val → 0 < s x (R.root i) := by
  intro s
  have he (x : Dual ℝ X) (v : X) : s x v = x (R.reflection j v) := by
    change x (RootPairing.weylGroup.ofIdx R j • v) = _
    rw [RootPairing.weylGroup.ofIdx_smul,RootPairing.Equiv.reflection_smul]
  refine ⟨fun x hx ↦ LinearMap.ext fun v ↦ ?_,fun x hx ↦ ⟨?_,fun i hi hn ↦ ?_⟩⟩
  · rw [he,R.reflection_apply,map_sub,map_smul,hx,smul_zero,sub_zero]
  · rw [he,R.reflection_apply_self,map_neg]
  rw [he,← R.root_reflectionPerm]
  exact hx _ (hi.reflectionPerm j.property hn)

variable {J : Set ι}
  {K : Type κ} {g : Type γ} {l : Type ε} {H p u : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}

variable {A : Splitting e p} {a : l} {i : u →ₗ⁅ℂ⁆ g} {N : Set l}

section

variable (C : CartanRootData b J A a i N)
include C

set_option maxHeartbeats 1300000 in
/-- The simple restricted root itself occurs in the ambient Lie algebra.

Blueprint: unitary_shimura.presentation_reflections
-/
theorem CartanRootData.simple_root_space (j : b.support) :
    ∃ V : g, V ≠ 0 ∧ ∀ v, ⁅e.b (C.H₀ (v,0)),V⁆ = (v (R.root j) : ℂ) • V := by
  obtain ⟨β,hβ⟩ := C.restricted j
  obtain ⟨X,hX,h₀⟩ := β.val.exists_ne_zero
  refine ⟨C.j X,fun h ↦ h₀ (C.injective (h.trans (map_zero C.j).symm)),fun v ↦ ?_⟩
  have hv : ⁅(C.Z (v,0)).val,X⁆ = (v (R.root j) : ℂ) • X :=
    (IsKilling.lie_eq_smul_of_mem_rootSpace hX (C.Z (v,0))).trans (by rw [hβ])
  rw [← C.hZ,← C.j.map_lie,hv,map_smul]

end

section

variable (C : CartanPresentation b J A a i N)
include C

/-- The same assertion for a Cartan presentation.

Blueprint: unitary_shimura.presentation_reflections
-/
theorem CartanPresentation.simple_root_space (j : b.support) :
    ∃ V : g, V ≠ 0 ∧ ∀ v, ⁅e.b (C.H₀ (v,0)),V⁆ = (v (R.root j) : ℂ) • V :=
  C.toCartanRootData.simple_root_space j

end

end Langlands.RealCoveringGroups.StandardIntegral
