import LanglandsLean.RepresentationTheory.RealCoveringGroups.EvenSignedSubsetRepresentations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCExteriorTensorWeyl

/-! # Duality for the middle subset representations of the even signed group

Home node: unitary_shimura.signed_subset_representations.
-/

noncomputable section

open Module Representation
open scoped BigOperators Classical

namespace Langlands.RealCoveringGroups

variable {J G : Type*} [Fintype J] [Group G]

set_option backward.isDefEq.respectTransparency false in
/-- The standard coordinate bilinear form identifies a complement eigenspace
of eigenvalue $1$ or $-1$ with its contragredient, also after restriction
through a homomorphism to the even signed permutation group.

Blueprint: unitary_shimura.signed_subset_representations
-/
def evenSignedSubsetEigenspaceSelfDual (k : ℕ) (h : 2 * k = Fintype.card J)
    (t : ℂ) (ht : t * t = 1) (φ : G →* evenSignedPermutation (ι := J)) :
    let ρ := (evenSignedSubsetEigenspace k h t).toRepresentation.comp φ
    Representation.Equiv ρ (Representation.dual ρ) := by
  let X := Set.powersetCard J k
  let T := middleSubsetComplementOperator k h
  let C := middleSubsetComplement k h
  let S := (evenSignedSubsetEigenspace k h t).toSubmodule
  let ρ₀ := signedSubsetRepresentation (ι := J) k
  let b := signedSubsetRepresentationSelfDual (ι := J) k
  let B := b.toLinearEquiv.toLinearMap
  let A : S →ₗ[ℂ] Module.Dual ℂ S := S.subtype.dualMap.comp (B.comp S.subtype)
  have hc (I : X) : C (C I) = I := Subtype.ext (compl_compl I.val)
  have hAdj (x y : X → ℂ) : B x (T y) = B (T x) y := by
    change (∑ I : X, x I * y (C I)) = ∑ I : X, x (C I) * y I
    calc
      _ = ∑ I : X, x (C I) * y (C (C I)) :=
        (Equiv.sum_comp C (fun I ↦ x I * y (C I))).symm
      _ = _ := by simp only [hc]
  have hT (v : X → ℂ) : T (T v) = v := funext (fun I ↦ congrArg v (hc I))
  have hA : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro x hx
    have hTx : T x.val = t • x.val := Module.End.mem_eigenspace_iff.mp x.property
    have hBx : B x.val = 0 := by
      apply LinearMap.ext
      intro y
      let p : X → ℂ := (1 / 2 : ℂ) • (y + t • T y)
      have hp : p ∈ S := by
        apply Module.End.mem_eigenspace_iff.mpr
        calc
          T p = (1 / 2 : ℂ) • (T y + t • y) := by
            simp only [p, map_smul, map_add, hT]
          _ = (1 / 2 : ℂ) • (t • (y + t • T y)) := by
            apply congrArg (fun v : X → ℂ ↦ (1 / 2 : ℂ) • v)
            rw [smul_add, smul_smul, ht, one_smul, add_comm]
          _ = t • p := smul_comm (1 / 2 : ℂ) t _
      have hpy := LinearMap.congr_fun hx (⟨p, hp⟩ : S)
      change B x.val p = 0 at hpy
      have he : B x.val p = B x.val y := by
        change B x.val ((1 / 2 : ℂ) • (y + t • T y)) = B x.val y
        rw [map_smul, map_add, map_smul, hAdj, hTx, map_smul, LinearMap.smul_apply,
          smul_smul, ht, one_smul]
        rw [smul_eq_mul]
        ring
      simpa only [he, LinearMap.zero_apply] using hpy
    apply Subtype.ext
    have h0 : b.toLinearEquiv (0 : X → ℂ) = 0 := map_zero _
    exact b.toLinearEquiv.injective (hBx.trans h0.symm)
  let E := A.linearEquivOfInjective hA Subspace.dual_finrank_eq.symm
  refine Representation.Equiv.mk E ?_
  intro g
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  let w := (φ g).val
  have he := LinearMap.congr_fun
    (b.toIntertwiningMap.isIntertwining ρ₀ ρ₀.dual w x.val) y.val
  change B (ρ₀ w x.val) y.val = B x.val (ρ₀ w⁻¹ y.val) at he
  change B (ρ₀ (φ g).val x.val) y.val = B x.val (ρ₀ (φ g⁻¹).val y.val)
  rw [map_inv]
  exact he

end Langlands.RealCoveringGroups
