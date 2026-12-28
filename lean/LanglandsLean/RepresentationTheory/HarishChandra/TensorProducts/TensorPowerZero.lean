import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.PairTensorPower

/-! # The trivial module and the empty tensor -/

noncomputable section

open Module Langlands.RealCoveringGroups
open scoped TensorProduct

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

universe v

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}
  {n : ℕ}


/-- Constant coefficients have vanishing differential.

Blueprint: harish_chandra.tensor_power_zero
-/
theorem trivial_pair (P : HarishChandraPair K g) (V : Type*) [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] : IsGKModule P (Representation.trivial ℂ K V) 0 := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · exact ComplexAffineGroup.locallyFinite_of_orbits fun _ ↦ ⟨⊤,inferInstance,fun _ ↦ Submodule.mem_top⟩
  · intro v l
    exact ⟨algebraMap ℂ P.group.Coord (l v),fun k ↦ (P.group.point k).commutes (l v)⟩
  · intro k X v
    rfl
  · intro Y v l
    refine ⟨algebraMap ℂ P.group.Coord (l v),fun k ↦ (P.group.point k).commutes (l v),?_⟩
    change Coalgebra.counit (Y.val (algebraMap ℂ P.group.Coord (l v))) = l 0
    rw [Y.val.map_algebraMap,map_zero,map_zero]

/-- The zero-fold tensor power with the empty tensor as its distinguished basis.

Blueprint: harish_chandra.tensor_power_zero
-/
def PairTensorPower.zero (P : HarishChandraPair K g) (ρ : Representation ℂ K V)
    (σ : g →ₗ⁅ℂ⁆ End ℂ V) : PairTensorPower P ρ σ 0 := by
  let e : ULift.{v} ℂ ≃ₗ[ℂ] ℂ := ULift.moduleEquiv
  let u := e.symm 1
  have : Module.Finite ℂ (ULift.{v} ℂ) :=
    Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  let F := MultilinearMap.constOfIsEmpty ℂ (fun _ : Fin 0 ↦ V) u
  refine ⟨ULift.{v} ℂ,Representation.trivial ℂ K _,0,trivial_pair _ _,F,fun _ _ ↦ rfl,?_,?_⟩
  · intro X f
    rw [Finset.univ_eq_empty,Finset.sum_empty]
    rfl
  constructor
  · intro l q heq
    have he : l u = q u := DFunLike.congr_fun heq (fun i ↦ Fin.elim0 i)
    refine LinearMap.ext fun w ↦ ?_
    have hw : e w • u = w := by
      apply e.injective
      rw [map_smul,show e u = 1 from e.apply_symm_apply _,smul_eq_mul,mul_one]
    rw [← hw,map_smul,map_smul,he]
  · intro l
    let f : Fin 0 → V := fun i ↦ Fin.elim0 i
    refine ⟨l f • e.toLinearMap,MultilinearMap.ext fun x ↦ ?_⟩
    change l f • e u = l x
    rw [show e u = 1 from e.apply_symm_apply _,smul_eq_mul,mul_one,Subsingleton.elim x f]

end Langlands.HarishChandra
