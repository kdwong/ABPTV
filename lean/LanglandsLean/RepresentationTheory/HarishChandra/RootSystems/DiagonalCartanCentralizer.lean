import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.DiagonalCartanWeights

/-!
# The centralizer of a regular diagonal Cartan element

Generalized root vectors are ordinary eigenvectors for a Cartan element
whose image is diagonal in a faithful matrix realization. If the element
is regular, its Lie centralizer is the original Cartan.
-/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

/-- A generalized root vector is an ordinary eigenvector for the adjoint
action of an original Cartan element that is diagonal in a faithful
matrix realization.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem lie_eq_smul_of_mem_rootSpace_of_diagonal
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] (H : a)
    {n : ℕ} (D : L →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℝ) (hD : Function.Injective D)
    (w : Fin n → ℝ) (hH : D (H : L) = Matrix.diagonal w)
    (χ : a → ℝ) {x : L} (hx : x ∈ rootSpace a χ) :
    ⁅(H : L), x⁆ = χ H • x := by
  apply hD
  rw [D.map_lie, map_smul, hH]
  apply Matrix.ext
  intro i j
  change (Matrix.diagonal w * D x - D x * Matrix.diagonal w) i j = (χ H • D x) i j
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
    smul_eq_mul, mul_comm (D x i j) (w j), ← sub_mul]
  by_cases hij : D x i j = 0
  · simp only [hij, mul_zero]
  · rw [matrix_weight_sub_eq_of_mem_rootSpace a H D w hH χ hx i j hij]

set_option maxHeartbeats 1200000 in
/-- The kernel of the adjoint action of a regular original Cartan element
is the original Cartan when the element is diagonal in a faithful matrix
realization. No Killing-form hypothesis is required.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem ker_toEnd_eq_cartan_of_regular_of_diagonal
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (H : a) {n : ℕ} (D : L →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℝ)
    (hD : Function.Injective D) (w : Fin n → ℝ)
    (hH : D (H : L) = Matrix.diagonal w) (hreg : ∀ α : a.root, α.1 H ≠ 0) :
    (toEnd ℝ L L (H : L)).ker = a.toSubmodule := by
  have hc (x : a) : ⁅(H : L), (x : L)⁆ = 0 := by
    have hx : (x : L) ∈ rootSpace a (0 : a → ℝ) := by
      rw [rootSpace_zero_eq]
      exact x.property
    simpa only [Pi.zero_apply, zero_smul] using
      lie_eq_smul_of_mem_rootSpace_of_diagonal a H D hD w hH 0 hx
  let W : LieSubmodule ℝ a L := {
    toSubmodule := (toEnd ℝ L L (H : L)).ker
    lie_mem := by
      intro x y hy
      change ⁅(H : L), ⁅(x : L), y⁆⁆ = 0
      have hy' : ⁅(H : L), y⁆ = 0 := hy
      rw [leibniz_lie, hc x, hy', zero_lie, lie_zero, zero_add] }
  refine le_antisymm ?_ (fun x hx ↦ hc ⟨x, hx⟩)
  change W.toSubmodule ≤ a.toSubmodule
  have hd := congrArg LieSubmodule.toSubmodule (eq_iSup_inf_genWeightSpace (N := W))
  rw [hd, LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun χ x hx ↦ ?_
  change (⁅(H : L), x⁆ = 0) ∧ x ∈ rootSpace a χ at hx
  by_cases hχ : (χ : a → ℝ) = 0
  · have hx' := hx.2
    rwa [hχ, rootSpace_zero_eq] at hx'
  · let α : a.root := ⟨χ, by simpa [LieSubalgebra.root] using hχ⟩
    have hs := lie_eq_smul_of_mem_rootSpace_of_diagonal a H D hD w hH χ hx.2
    have hz : χ H • x = 0 := hs.symm.trans hx.1
    have hxzero : x = 0 := (smul_eq_zero.mp hz).resolve_left (hreg α)
    rw [hxzero]
    exact a.toSubmodule.zero_mem

end Langlands.RealCoveringGroups
