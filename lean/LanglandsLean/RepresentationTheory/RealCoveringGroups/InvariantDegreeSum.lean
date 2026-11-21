import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Complex.Basic

/-! # Eigenconditions in a finite internal sum

A linear endomorphism preserving each member of a finite independent
family acts componentwise on their sum. An eigencondition can therefore
be imposed on each component. The same holds for two commuting operators.
-/

noncomputable section

open Module LinearMap
open scoped DirectSum

namespace Langlands.RealCoveringGroups

variable {J X : Type*} [Fintype J] [AddCommGroup X] [Module ℂ X]
  (A : J → Submodule ℂ X)

/-- An endomorphism preserving the subspaces of an independent family
has its eigenspace on their sum equal to the sum of their eigenspaces. -/
theorem iSup_inf_eigenspace_of_independent (hA : iSupIndep A)
    (F : Module.End ℂ X) (a : ℂ) (hF : ∀ i x, x ∈ A i → F x ∈ A i) :
    (⨆ i, A i ⊓ F.eigenspace a) = (⨆ i, A i) ⊓ F.eigenspace a := by
  classical
  apply le_antisymm
  · exact iSup_le (fun i ↦ inf_le_inf_right _ (le_iSup A i))
  · intro x hx
    obtain ⟨hxA, hxF⟩ := Submodule.mem_inf.mp hx
    have hUniv : x ∈ ⨆ i ∈ (Finset.univ : Finset J), A i := by simpa using hxA
    obtain ⟨v, hv⟩ := (Submodule.mem_iSup_finset_iff_exists_sum A x).mp hUniv
    have he : ∑ i : J, F (v i).val = ∑ i : J, a • (v i).val := by
      rw [← map_sum, ← Finset.smul_sum, hv]
      exact Module.End.mem_eigenspace_iff.mp hxF
    have hvF (i : J) : F (v i).val = a • (v i).val :=
      (iSupIndep_iff_finsetSum_eq_imp_eq _).mp hA Finset.univ
        (fun i ↦ F (v i).val) (fun i ↦ a • (v i).val)
        (fun j _ ↦ ⟨hF j _ (v j).property, (A j).smul_mem a (v j).property⟩)
        he i (Finset.mem_univ i)
    rw [← hv]
    apply Submodule.sum_mem
    intro i _
    exact (le_iSup (fun j ↦ A j ⊓ F.eigenspace a) i)
      (Submodule.mem_inf.mpr ⟨(v i).property, Module.End.mem_eigenspace_iff.mpr (hvF i)⟩)

/-- Two commuting endomorphisms which preserve an independent family
impose their joint eigencondition on each summand separately. -/
theorem iSup_inf_jointEigenspace_of_independent (hA : iSupIndep A)
    (F G : Module.End ℂ X) (hFG : Commute F G) (a c : ℂ)
    (hF : ∀ i x, x ∈ A i → F x ∈ A i) (hG : ∀ i x, x ∈ A i → G x ∈ A i) :
    (⨆ i, A i ⊓ (F.eigenspace a ⊓ G.eigenspace c)) =
      (⨆ i, A i) ⊓ (F.eigenspace a ⊓ G.eigenspace c) := by
  let U (i : J) := A i ⊓ F.eigenspace a
  have hU : iSupIndep U := hA.mono (fun _ ↦ inf_le_left)
  have hUG (i : J) (x : X) (hx : x ∈ U i) : G x ∈ U i := by
    obtain ⟨hxA, hxF⟩ := Submodule.mem_inf.mp hx
    refine Submodule.mem_inf.mpr ⟨hG i x hxA, Module.End.mem_eigenspace_iff.mpr ?_⟩
    change F (G x) = a • G x
    have h := DFunLike.congr_fun hFG.eq x
    change F (G x) = G (F x) at h
    rw [h, Module.End.mem_eigenspace_iff.mp hxF, map_smul]
  simp_rw [← inf_assoc]
  rw [iSup_inf_eigenspace_of_independent U hU G c hUG,
    iSup_inf_eigenspace_of_independent A hA F a hF]

/-- The canonical summation map is an isomorphism from an independent
family with a specified sum to that sum. -/
def independentSubmoduleSumEquiv {B : Submodule ℂ X}
    (hA : iSupIndep A) (hB : ⨆ i, A i = B) : (⨁ i, A i) ≃ₗ[ℂ] B := by
  classical
  let T : (⨁ i, A i) →ₗ[ℂ] X := DFinsupp.lsum ℕ (fun i ↦ (A i).subtype)
  have hT : LinearMap.range T = B := (Submodule.iSup_eq_range_dfinsupp_lsum A).symm.trans hB
  let f := T.codRestrict B (fun x ↦ hT ▸ LinearMap.mem_range_self T x)
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    exact hA.dfinsupp_lsum_injective (congrArg Subtype.val h)
  · intro y
    have hy : y.val ∈ LinearMap.range T := hT.symm ▸ y.property
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩


/-- The canonical summation isomorphism is the inclusion on each
summand. -/
theorem independentSubmoduleSumEquiv_apply_lof {B : Submodule ℂ X}
    (hA : iSupIndep A) (hB : ⨆ i, A i = B) [DecidableEq J] (i : J) (x : A i) :
    (independentSubmoduleSumEquiv A hA hB (DirectSum.lof ℂ J (fun j ↦ A j) i x)).val = x.val := by
  change DFinsupp.lsum ℕ (fun i ↦ (A i).subtype) (DFinsupp.single i x) = x.val
  exact DFinsupp.lsum_single _ _ _ _

/-- The canonical summation isomorphism intertwines every endomorphism
that preserves each of its summands. -/
theorem independentSubmoduleSumEquiv_natural {B : Submodule ℂ X}
    (hA : iSupIndep A) (hB : ⨆ i, A i = B) (g : Module.End ℂ X)
    (hg : ∀ i x, x ∈ A i → g x ∈ A i) :
    let gs (i : J) : A i →ₗ[ℂ] A i :=
      (g.comp (A i).subtype).codRestrict (A i) (fun x ↦ hg i x.val x.property)
    ∀ x : ⨁ i, A i,
      (independentSubmoduleSumEquiv A hA hB (DirectSum.lmap gs x)).val =
      g (independentSubmoduleSumEquiv A hA hB x).val := by
  classical
  intro gs
  let f := B.subtype.comp (independentSubmoduleSumEquiv A hA hB).toLinearMap
  have he : f.comp (DirectSum.lmap gs) = g.comp f := by
    apply DirectSum.linearMap_ext
    intro i
    apply LinearMap.ext
    intro x
    change f (DirectSum.lmap gs (DirectSum.lof ℂ J (fun j ↦ A j) i x)) =
      g (f (DirectSum.lof ℂ J (fun j ↦ A j) i x))
    rw [DirectSum.lmap_lof]
    change (independentSubmoduleSumEquiv A hA hB
      (DirectSum.lof ℂ J (fun j ↦ A j) i (gs i x))).val =
      g (independentSubmoduleSumEquiv A hA hB (DirectSum.lof ℂ J (fun j ↦ A j) i x)).val
    rw [independentSubmoduleSumEquiv_apply_lof, independentSubmoduleSumEquiv_apply_lof]
    rfl
  exact LinearMap.congr_fun he
end Langlands.RealCoveringGroups
