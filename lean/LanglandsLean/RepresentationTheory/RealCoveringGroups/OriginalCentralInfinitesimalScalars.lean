import TauCeti.Algebra.Lie.Weights.Central
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Algebra.Lie.TensorProduct
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Scalars of the original central infinitesimal actions

Schur's lemma is applied to the stated complexification of the original
real action. Hermitian symmetry of an actual central operator makes its
scalar real. No alternate infinitesimal representation is introduced.
Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped TensorProduct InnerProductSpace

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- A central element acts scalarly when the stated complexification
of its original real Lie representation is irreducible.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_scalar_central_action_of_irreducible_complexification
    {L V : Type*} [LieRing L] [LieAlgebra ℝ L]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V)
    (d : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hd : ∀ z X v, d (z ⊗ₜ[ℝ] X) v = z • σ X v)
    (hirr :
      letI : LieRingModule (ℂ ⊗[ℝ] L) V := LieRingModule.compLieHom V d
      letI : LieModule ℂ (ℂ ⊗[ℝ] L) V := LieModule.compLieHom V d
      LieModule.IsIrreducible ℂ (ℂ ⊗[ℝ] L) V)
    (Z : L) (hZ : Z ∈ LieAlgebra.center ℝ L) :
    ∃ c : ℂ, σ Z = c • (1 : Module.End ℂ V) := by
  letI : LieRingModule (ℂ ⊗[ℝ] L) V := LieRingModule.compLieHom V d
  letI : LieModule ℂ (ℂ ⊗[ℝ] L) V := LieModule.compLieHom V d
  letI : LieModule.IsIrreducible ℂ (ℂ ⊗[ℝ] L) V := hirr
  have hcomm (X : L) (v : V) : σ Z (σ X v) = σ X (σ Z v) := by
    have hz : ⁅X, Z⁆ = 0 := (LieModule.mem_maxTrivSubmodule ℝ L L Z).mp hZ X
    have hbr : σ X * σ Z - σ Z * σ X = 0 := by
      change ⁅σ X, σ Z⁆ = 0
      rw [← σ.map_lie, hz, map_zero]
    exact (congrArg (fun A : Module.End ℂ V ↦ A v) (sub_eq_zero.mp hbr)).symm
  let f : V →ₗ⁅ℂ, ℂ ⊗[ℝ] L⁆ V := {
    toLinearMap := σ Z
    map_lie' := fun {X v} ↦ by
      change σ Z (d X v) = d X (σ Z v)
      induction X using TensorProduct.induction_on with
      | zero => simp
      | tmul z Y =>
          rw [hd, hd, map_smul]
          exact congrArg (fun w : V ↦ z • w) (hcomm Y v)
      | add X Y hX hY =>
          simp only [map_add, LinearMap.add_apply, map_add, hX, hY] }
  obtain ⟨c, hc⟩ := TauCeti.exists_forall_apply_eq_smul ℂ (ℂ ⊗[ℝ] L) V f
  refine ⟨c, ?_⟩
  ext v
  exact hc v

set_option backward.isDefEq.respectTransparency false in
/-- A Hermitian symmetric original central infinitesimal operator has a
real scalar on an irreducible complexified representation.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_real_scalar_central_action_of_irreducible_and_symmetric
    {L V : Type*} [LieRing L] [LieAlgebra ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [Nontrivial V]
    (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V)
    (d : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hd : ∀ z X v, d (z ⊗ₜ[ℝ] X) v = z • σ X v)
    (hirr :
      letI : LieRingModule (ℂ ⊗[ℝ] L) V := LieRingModule.compLieHom V d
      letI : LieModule ℂ (ℂ ⊗[ℝ] L) V := LieModule.compLieHom V d
      LieModule.IsIrreducible ℂ (ℂ ⊗[ℝ] L) V)
    (Z : L) (hZ : Z ∈ LieAlgebra.center ℝ L) (hs : (σ Z).IsSymmetric) :
    ∃ r : ℝ, σ Z = (r : ℂ) • (1 : Module.End ℂ V) := by
  obtain ⟨c, hc⟩ := exists_scalar_central_action_of_irreducible_complexification
    σ d hd hirr Z hZ
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have he := hs v v
  rw [hc] at he
  simp only [LinearMap.smul_apply, Module.End.one_apply, inner_smul_left,
    inner_smul_right] at he
  have hinner : inner ℂ v v ≠ 0 := by
    intro hzero
    exact hv ((inner_self_eq_zero (𝕜 := ℂ)).mp hzero)
  have hreal : star c = c := mul_right_cancel₀ hinner he
  have hre : (c.re : ℂ) = c := Complex.conj_eq_iff_re.mp hreal
  exact ⟨c.re, by rw [hre]; exact hc⟩

end Langlands.RealCoveringGroups
