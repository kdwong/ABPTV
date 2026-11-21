import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Common eigenvectors for operators acting on a tensor factor -/

noncomputable section

open scoped TensorProduct

namespace Langlands.RealCoveringGroups

/-- A family of operators tensored with the identity on a nonzero
space has a nonzero common eigenvector with the prescribed
eigenvalues exactly when the original family does.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem exists_commonEigenvector_tensor_id_iff {k U V ι : Type*} [Field k]
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [Nontrivial V]
    (f : ι → Module.End k U) (eigenvalue : ι → k) :
    (∃ x : U ⊗[k] V, x ≠ 0 ∧
      ∀ i, TensorProduct.map (f i) (LinearMap.id : V →ₗ[k] V) x = eigenvalue i • x) ↔
    ∃ u : U, u ≠ 0 ∧ ∀ i, f i u = eigenvalue i • u := by
  classical
  let b := Module.Free.chooseBasis k V
  let e := TensorProduct.equivFinsuppOfBasisRight (M := U) b
  have hcoord (j : Module.Free.ChooseBasisIndex k V) (S : Module.End k U) (x : U ⊗[k] V) :
      e (TensorProduct.map S (LinearMap.id : V →ₗ[k] V) x) j = S (e x j) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      simp only [e, TensorProduct.map_tmul, LinearMap.id_apply,
        TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, map_smul]
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  constructor
  · rintro ⟨x, hx, h⟩
    have hex : ∃ j, e x j ≠ 0 := by
      by_contra! hh
      apply hx
      apply e.injective
      rw [map_zero]
      exact Finsupp.ext fun j ↦ (hh j).trans Finsupp.zero_apply.symm
    obtain ⟨j, hj⟩ := hex
    refine ⟨e x j, hj, fun i ↦ ?_⟩
    have hi := congrArg (fun t ↦ e t j) (h i)
    simpa only [hcoord, map_smul, Finsupp.smul_apply] using hi
  · rintro ⟨u, hu, h⟩
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hrepr : ∃ j, b.repr v j ≠ 0 := by
      by_contra! hh
      apply hv
      apply b.repr.injective
      rw [map_zero]
      exact Finsupp.ext fun j ↦ (hh j).trans Finsupp.zero_apply.symm
    obtain ⟨j, hj⟩ := hrepr
    refine ⟨u ⊗ₜ[k] v, ?_, fun i ↦ ?_⟩
    · intro hz
      have hz' := congrArg (fun x ↦ e x j) hz
      have hu' : b.repr v j • u = 0 := by
        simpa only [e, TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,
          map_zero, Finsupp.zero_apply] using hz'
      exact (smul_ne_zero hj hu) hu'
    · rw [TensorProduct.map_tmul, LinearMap.id_apply, h i, ← TensorProduct.smul_tmul']

end Langlands.RealCoveringGroups
