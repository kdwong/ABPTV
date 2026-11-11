import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanPullback
import Mathlib.Algebra.Lie.Weights.Killing

/-!
# Ordinary root spaces of the represented compact Cartan

Home node: unitary_shimura.compact_cartan_root_spaces.
The ambient Cartan has semisimple adjoint action. Restriction to the actual
image of an injective Lie homomorphism proves the same assertion in its domain.
Consequently the existing generalized root spaces are ordinary weight spaces.
The compact algebra is not required to have nondegenerate Killing form.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieAlgebra LieModule
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

/-- The adjoint action of a vector mapping into an ambient Cartan is
semisimple under an injective Lie homomorphism.

Blueprint: unitary_shimura.compact_cartan_root_spaces
-/
theorem isSemisimple_ad_of_injective_into_cartan
    {U L : Type*} [LieRing U] [LieAlgebra ℂ U] [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [IsKilling ℂ L]
    (d : U →ₗ⁅ℂ⁆ L) (hd : Function.Injective d)
    (b : LieSubalgebra ℂ L) [b.IsCartanSubalgebra]
    {X : U} (hX : d X ∈ b) : (ad ℂ U X).IsSemisimple := by
  let p := LinearMap.range d.toLinearMap
  have hp : ∀ y ∈ p, ad ℂ L (d X) y ∈ p := by
    intro y hy
    obtain ⟨Y, rfl⟩ := hy
    exact ⟨⁅X, Y⁆, d.map_lie X Y⟩
  let e : U ≃ₗ[ℂ] p := LinearEquiv.ofInjective d.toLinearMap hd
  have he : e.toLinearMap.comp (ad ℂ U X) =
      ((ad ℂ L (d X)).restrict hp).comp e.toLinearMap := by
    ext Y
    exact d.map_lie X Y
  exact (LinearEquiv.isSemisimple_iff (ad ℂ U X)
    ((ad ℂ L (d X)).restrict hp) e he).mpr
      ((IsKilling.isSemisimple_ad_of_mem_isCartanSubalgebra (H := b) hX).restrict hp)

/-- Generalized adjoint root spaces become ordinary weight spaces when
the subalgebra maps injectively into an ambient semisimple Cartan.

Blueprint: unitary_shimura.compact_cartan_root_spaces
-/
theorem rootSpace_eq_weightSpace_of_injective_into_cartan
    {U L : Type*} [LieRing U] [LieAlgebra ℂ U] [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [IsKilling ℂ L]
    (d : U →ₗ⁅ℂ⁆ L) (hd : Function.Injective d)
    (b : LieSubalgebra ℂ L) [b.IsCartanSubalgebra]
    (h : LieSubalgebra ℂ U) [LieRing.IsNilpotent h]
    (hh : ∀ H ∈ h, d H ∈ b) (a : h → ℂ) :
    rootSpace h a = weightSpace U a := by
  apply le_antisymm
  · intro X hX
    apply (mem_weightSpace a X).mpr
    intro H
    have hm : X ∈ (ad ℂ U (H : U)).maxGenEigenspace (a H) :=
      genWeightSpace_le_genWeightSpaceOf U H a hX
    have hss := isSemisimple_ad_of_injective_into_cartan d hd b (hh H H.property)
    rw [hss.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace,
      Module.End.mem_eigenspace_iff] at hm
    exact hm
  · exact weightSpace_le_genWeightSpace U a

/-- The actual complexification of an injective real Lie map identifies
generalized adjoint root spaces of the inverse-image Cartan with ordinary
weight spaces, without a Killing-form hypothesis on the domain.

Blueprint: unitary_shimura.compact_cartan_root_spaces
-/
theorem rootSpace_complexified_comap_eq_weightSpace
    {U L : Type*} [LieRing U] [LieAlgebra ℝ U] [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] [IsKilling ℝ L]
    (d : U →ₗ⁅ℝ⁆ L) (hd : Function.Injective d)
    (b : LieSubalgebra ℝ L) [b.IsCartanSubalgebra] :
    let A := complexifiedLieSubalgebra (b.comap d)
    let : LieRing.IsNilpotent A := isNilpotent_complexified_comap_of_injective d hd b
    ∀ a : A → ℂ, rootSpace A a = weightSpace (ℂ ⊗[ℝ] U) a := by
  let A := complexifiedLieSubalgebra (b.comap d)
  let : LieRing.IsNilpotent A := isNilpotent_complexified_comap_of_injective d hd b
  let c := d.toLinearMap.baseChange ℂ
  have hc (x y : ℂ ⊗[ℝ] U) : c ⁅x, y⁆ = ⁅c x, c y⁆ := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a x =>
      induction y using TensorProduct.induction_on with
      | zero => rw [lie_zero (a ⊗ₜ[ℝ] x), map_zero, lie_zero]
      | tmul s y =>
        simp only [c, LieAlgebra.ExtendScalars.bracket_tmul, LinearMap.baseChange_tmul,
          LieHom.coe_toLinearMap]
        rw [d.map_lie]
      | add y z hy hz =>
        rw [lie_add (a ⊗ₜ[ℝ] x) y z, map_add, map_add, lie_add, hy, hz]
    | add x y hx hy => simp only [add_lie, map_add, hx, hy]
  let dC : (ℂ ⊗[ℝ] U) →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L) :=
    { c with map_lie' := hc _ _ }
  let : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
  let : (complexifiedLieSubalgebra b).IsCartanSubalgebra :=
    isCartanSubalgebra_complexifiedLieSubalgebra b
  intro a
  apply rootSpace_eq_weightSpace_of_injective_into_cartan dC
    (injective_complexification_of_injective d.toLinearMap hd)
    (complexifiedLieSubalgebra b) A
  intro H hH
  exact (mem_complexified_comap_iff d b H).mpr hH

end Langlands.RealCoveringGroups
