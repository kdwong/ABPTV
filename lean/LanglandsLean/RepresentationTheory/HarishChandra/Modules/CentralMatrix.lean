import LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.PermutedDiagonal
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.FiniteCentralOrbit

/-! # A finite compact-stable spanning set for the centre -/

noncomputable section

open Matrix LieAlgebra Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Osborne

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]

/-- Taking finitely many full orbits includes the disconnected compact action.

Blueprint: harish_chandra.central_matrix
-/
theorem central_matrix [DecidableEq g] (P : HarishChandraPair K g) :
    ∃ Z : Finset g, (∀ X ∈ Z, X ∈ center ℂ g) ∧
      (center ℂ g).toSubmodule ≤ Submodule.span ℂ (Z : Set g) ∧
      IsCovariant P (diagonal (Subtype.val : Z → g)) := by
  classical
  have := P.finite
  let B := Module.finBasis ℂ (center ℂ g).toSubmodule
  let F := ⋃ i, Set.range (fun k ↦ P.adjoint k (B i).val)
  have hf : F.Finite := Set.finite_iUnion fun i ↦ finite_central_orbit P _ (B i).property
  let Z := hf.toFinset
  have hz (X) : X ∈ Z ↔ ∃ i k, P.adjoint k (B i).val = X := by
    simp only [Z,Set.Finite.mem_toFinset,F,Set.mem_iUnion,Set.mem_range]
  have hc (X) (hX : X ∈ Z) : X ∈ center ℂ g := by
    obtain ⟨i,k,rfl⟩ := (hz _).mp hX
    intro Y
    have hh := congrArg (P.adjoint k) (show ⁅P.adjoint k⁻¹ Y,(B i).val⁆ = 0 from
      (B i).property (P.adjoint k⁻¹ Y))
    rwa [P.map_lie,← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply,map_zero] at hh
  have ht (k : K) (X : Z) : P.adjoint k X.val ∈ Z := by
    obtain ⟨i,l,h⟩ := (hz _).mp X.property
    exact (hz _).mpr ⟨i,k*l,by rw [map_mul,End.mul_apply,h]⟩
  refine ⟨Z,hc,?_,covariant_permuted _ (fun j ↦ hc _ j.property) (fun k ↦ ?_)⟩
  · intro Y hy
    let x : (center ℂ g).toSubmodule := ⟨Y,hy⟩
    have he := congrArg (center ℂ g).toSubmodule.subtype (B.sum_repr x)
    rw [map_sum] at he
    change (center ℂ g).toSubmodule.subtype x ∈ Submodule.span ℂ (Z : Set g)
    rw [← he]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ((hz _).mpr ⟨i,1,by rw [map_one]; rfl⟩))
  let e : Z ≃ Z :=
    { toFun := fun X ↦ ⟨_,ht k X⟩
      invFun := fun X ↦ ⟨_,ht k⁻¹ X⟩
      left_inv := fun X ↦ Subtype.ext (show P.adjoint k⁻¹ (P.adjoint k X.val) = X.val by
        rw [← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply])
      right_inv := fun X ↦ Subtype.ext (show P.adjoint k (P.adjoint k⁻¹ X.val) = X.val by
        rw [← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply]) }
  exact ⟨e,fun _ ↦ rfl⟩

end Langlands.HarishChandra.Osborne
