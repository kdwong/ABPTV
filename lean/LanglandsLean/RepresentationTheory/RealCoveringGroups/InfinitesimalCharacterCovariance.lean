import LanglandsLean.RepresentationTheory.RealCoveringGroups.InfinitesimalCharacterLieEquiv

/-! # Covariance of an infinitesimal character under an intertwining automorphism -/

noncomputable section

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "Z" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g)
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ

private theorem envelopingMapEquiv_mem_center (f : g ≃ₗ⁅ℂ⁆ g) (z : Z) :
    Umap f (z : U) ∈ Z :=
  (envelopingCenterMapOfLieEquiv f z).property

@[simp] theorem envelopingCenterMapOfLieEquiv_coe (f : g ≃ₗ⁅ℂ⁆ g) (z : Z) :
    (envelopingCenterMapOfLieEquiv f z : U) = Umap f (z : U) := rfl

@[simp] theorem envelopingCenterMapOfLieEquiv_symm_apply (f : g ≃ₗ⁅ℂ⁆ g) (z : Z) :
    envelopingCenterMapOfLieEquiv f (envelopingCenterMapOfLieEquiv f.symm z) = z := by
  apply Subtype.ext
  rw [envelopingCenterMapOfLieEquiv_coe, envelopingCenterMapOfLieEquiv_coe,
    ← TauCeti.UniversalEnvelopingAlgebra.mapEquiv_symm]
  exact (Umap f).apply_symm_apply (z : U)

set_option backward.isDefEq.respectTransparency false in
/-- A Lie automorphism implemented on a nonzero module by a linear
automorphism preserves that module's infinitesimal character.

Blueprint: unitary_shimura.enveloping_hermitian_adjoint
-/
theorem infinitesimalCharacter_eq_of_covariantLieAutomorphism [Nontrivial V]
    (d : g →ₗ⁅ℂ⁆ Module.End ℂ V) (χ : Z →ₐ[ℂ] ℂ)
    (hχ : HasInfinitesimalCharacter d χ) (f : g ≃ₗ⁅ℂ⁆ g) (T : V ≃ₗ[ℂ] V)
    (hT : ∀ X v, T (d X v) = d (f X) (T v)) (z : Z) :
    χ ⟨Umap f (z : U), envelopingMapEquiv_mem_center f z⟩ = χ z := by
  let D : U →ₐ[ℂ] Module.End ℂ V := UniversalEnvelopingAlgebra.lift ℂ d
  have hCov (u : U) (v : V) : T (D u v) = D (Umap f u) (T v) := by
    induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing v with
    | ι X =>
        simpa only [D, UniversalEnvelopingAlgebra.lift_ι_apply,
          TauCeti.UniversalEnvelopingAlgebra.mapEquiv_ι] using hT X v
    | algebraMap c =>
        simp only [AlgEquiv.commutes, AlgHom.commutes]
        exact T.map_smul c v
    | add u t hu ht =>
        simp only [map_add, LinearMap.add_apply, hu, ht]
    | mul u t hu ht =>
        simp only [map_mul, Module.End.mul_apply, hu, ht]
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hvT : T v ≠ 0 := fun h ↦ hv (T.injective (h.trans T.map_zero.symm))
  let w : Z := ⟨Umap f (z : U), envelopingMapEquiv_mem_center f z⟩
  have hz : D (z : U) v = χ z • v := hχ z v
  have hw : D (Umap f (z : U)) (T v) = χ w • T v := hχ w (T v)
  have he := hCov (z : U) v
  rw [hz, hw, map_smul] at he
  exact (smul_left_injective ℂ hvT he).symm

/-- The infinitesimal character is unchanged by pullback through the
enveloping center map for an automorphism intertwining the action.

Blueprint: unitary_shimura.enveloping_hermitian_adjoint
-/
theorem infinitesimalCharacter_comp_envelopingCenterMap [Nontrivial V]
    (d : g →ₗ⁅ℂ⁆ Module.End ℂ V) (χ : Z →ₐ[ℂ] ℂ)
    (hχ : HasInfinitesimalCharacter d χ) (f : g ≃ₗ⁅ℂ⁆ g) (T : V ≃ₗ[ℂ] V)
    (hT : ∀ X v, T (d X v) = d (f X) (T v)) :
    χ.comp (envelopingCenterMapOfLieEquiv f) = χ :=
  AlgHom.ext (infinitesimalCharacter_eq_of_covariantLieAutomorphism d χ hχ f T hT)

end Langlands.RealCoveringGroups
