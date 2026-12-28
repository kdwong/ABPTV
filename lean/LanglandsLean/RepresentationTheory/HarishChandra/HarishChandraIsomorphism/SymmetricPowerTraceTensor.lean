import LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.SymmetricPowerBilinearForm
import LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.SymmetricPowerTraceForm

/-!
# Adjoint-invariant tensors from traces

The Killing pairing identifies the trace form in each degree with an
adjoint-invariant symmetric tensor. Its projection to the Cartan is
the sum of the diagonal powers of the weight vectors for the restricted
Killing form.
-/

noncomputable section

open LieAlgebra LieModule
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [IsKilling ℂ g]
  [AddCommGroup V] [Module ℂ V]

omit [Module.Finite ℂ g] [IsKilling ℂ g] in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1250000 in
/-- The trace functional corresponds to an adjoint-invariant symmetric tensor for the Killing pairing.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem exists_invariant_symmetricPower_trace_tensor
    (r : g →ₗ⁅ℂ⁆ Module.End ℂ V) (n : ℕ)
    (E : Sym[ℂ]^n g ≃ₗ[ℂ] Module.Dual ℂ (Sym[ℂ]^n g))
    (hE : ∀ x y : Fin n → g, E (SymmetricPower.tprod ℂ x) (SymmetricPower.tprod ℂ y) =
      (n.factorial : ℂ)⁻¹ * ∑ e : Equiv.Perm (Fin n), ∏ i, killingForm ℂ g (y i) (x (e i))) :
    ∃ a : Sym[ℂ]^n g,
      (∀ X : g, E a (SymmetricPower.tprod ℂ (fun _ : Fin n ↦ X)) =
        LinearMap.trace ℂ V ((r X) ^ n)) ∧
      ∀ (X : g) (D : Module.End ℂ (Sym[ℂ]^n g)),
        (∀ x : Fin n → g, D (SymmetricPower.tprod ℂ x) =
          ∑ i : Fin n, SymmetricPower.tprod ℂ (Function.update x i ⁅X, x i⁆)) →
        D a = 0 := by
  obtain ⟨φ, hφ, hφinv⟩ := exists_symmetricPower_trace_form r n
  let a := E.symm φ
  have ha : E a = φ := E.apply_symm_apply φ
  refine ⟨a, fun X ↦ DFunLike.congr_fun ha _ |>.trans (hφ X), ?_⟩
  intro X D hD
  let B := killingForm ℂ g
  let T := (LieAlgebra.ad ℂ g X : Module.End ℂ g)
  have hT (Y Z : g) : B (T Y) Z = - B Y (T Z) := by
    change B ⁅X, Y⁆ Z = -B Y ⁅X, Z⁆
    rw [← lie_skew X Y, map_neg, LinearMap.neg_apply]
    exact congrArg Neg.neg (traceForm_apply_lie_apply ℂ g g Y X Z)
  apply E.injective
  rw [map_zero]
  apply LinearMap.ext
  intro t
  change E.toLinearMap (D a) t = 0
  rw [symmetricPower_perfect_pairing_skew B n E.toLinearMap hE T hT D hD,
    show E.toLinearMap a = φ from ha, hφinv X D hD, neg_zero]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The Cartan projection of the trace tensor is the sum of the powers of the weights, identified with vectors by the Cartan form.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem exists_invariant_symmetricPower_trace_tensor_of_weight_basis
    (h : LieSubalgebra ℂ g) (C : LinearMap.BilinForm ℂ h) (hC : C.Nondegenerate)
    (π : g →ₗ[ℂ] h) (hπ : ∀ (Y : h) (X : g), C Y (π X) = killingForm ℂ g (Y : g) X)
    (n : ℕ) (A : Sym[ℂ]^n g →ₗ[ℂ] Sym[ℂ]^n h)
    (hA : ∀ x : Fin n → g, A (SymmetricPower.tprod ℂ x) = SymmetricPower.tprod ℂ (π ∘ x))
    (r : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    {I : Type*} [Fintype I] (b : Module.Basis I ℂ V)
    (weights : I → Module.Dual ℂ h)
    (hb : ∀ i (Y : h), r (Y : g) (b i) = (weights i Y) • b i) :
    ∃ a : Sym[ℂ]^n g,
      A a = ∑ i, SymmetricPower.tprod ℂ (fun _ : Fin n ↦ (C.flip.toDual hC.flip).symm (weights i)) ∧
      ∀ (X : g) (D : Module.End ℂ (Sym[ℂ]^n g)),
        (∀ x : Fin n → g, D (SymmetricPower.tprod ℂ x) =
          ∑ i : Fin n, SymmetricPower.tprod ℂ (Function.update x i ⁅X, x i⁆)) →
        D a = 0 := by
  classical
  let B := killingForm ℂ g
  obtain ⟨E, hE⟩ := exists_symmetricPower_perfect_pairing B
    (IsKilling.killingForm_nondegenerate ℂ g) n
  obtain ⟨F, hF⟩ := exists_symmetricPower_perfect_pairing C hC n
  obtain ⟨a, ha, hinv⟩ := exists_invariant_symmetricPower_trace_tensor r n E hE
  let j : h →ₗ[ℂ] g := h.incl.toLinearMap
  obtain ⟨J, hJ, _⟩ := existsUnique_symmetricPower_map j n
  refine ⟨a, ?_, hinv⟩
  apply F.injective
  apply symmetricPower_dual_eq_of_diagonal
  intro Y
  change F.toLinearMap (A a) (SymmetricPower.tprod ℂ (fun _ : Fin n ↦ Y)) =
    F.toLinearMap (∑ i, SymmetricPower.tprod ℂ
      (fun _ : Fin n ↦ (C.flip.toDual hC.flip).symm (weights i)))
      (SymmetricPower.tprod ℂ (fun _ : Fin n ↦ Y))
  rw [symmetricPower_pairing_projection B C π j hπ n
    E.toLinearMap F.toLinearMap hE hF A J hA hJ, hJ]
  change E a (SymmetricPower.tprod ℂ (fun _ : Fin n ↦ (Y : g))) = _
  rw [ha, trace_pow_eq_sum_of_basis_eigenvectors b _ (fun i ↦ weights i Y) (fun i ↦ hb i Y),
    map_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [symmetricPower_pairing_diagonal C n F.toLinearMap hF]
  congr 1
  exact (LinearMap.BilinForm.apply_toDual_symm_apply (B := C.flip) (hB := hC.flip) (weights i) Y).symm

end Langlands.RealCoveringGroups
