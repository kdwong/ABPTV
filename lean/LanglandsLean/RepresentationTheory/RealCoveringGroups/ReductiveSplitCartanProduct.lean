import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanIdealDecomposition
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AmbientRootNormalization

/-! # The prescribed splitting Cartan in the original reductive decomposition -/

noncomputable section

open LieAlgebra LieModule Langlands.RootData

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- The addition isomorphism for the actual centre and derived ideal
preserves the specified splitting Cartan and involution. The prescribed
rank-one maps have zero central component.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_reductiveLieEquiv_center_derived_of_splitCartan
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [HasCentralRadical ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra]
    (θ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ X : a, θ (X : L) = -(X : L)) :
    let D := derivedSeries ℝ L 1
    let Z := center ℝ L
    ∃ e : (Z × D) ≃ₗ⁅ℝ⁆ L,
      (∀ (z : Z) (X : D), e (z, X) = (z : L) + (X : L)) ∧
      (∀ (z : Z) (X : D), e (z, X) ∈ a ↔ (X : L) ∈ a) ∧
      (∀ (z : Z) (X : D), θ (e (z, X)) = e (-z, derivedLieEquiv θ X)) ∧
      (∀ (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L) (X : SpecialLinear.sl (Fin 2) ℝ),
        e.symm (φ X) = (0, sl2HomDerived φ X)) := by
  intro D Z
  have hcomp : IsCompl Z.toSubmodule D.toSubmodule :=
    LieSubmodule.isCompl_toSubmodule.mpr (isCompl_center_derivedSeries (K := ℝ) (L := L))
  obtain ⟨e, _, he⟩ := exists_lieEquiv_prod_of_isCompl_ideals Z D hcomp
  have hz (z : Z) : (z : L) ∈ a := center_le_of_isCartanSubalgebra a z.property
  refine ⟨e, he, ?_, ?_, ?_⟩
  · intro z X
    rw [he]
    exact ⟨fun h ↦ by simpa only [add_sub_cancel_left] using a.sub_mem h (hz z),
      fun h ↦ a.add_mem (hz z) h⟩
  · intro z X
    rw [he, map_add, he, ha ⟨z.val, hz z⟩]
    rfl
  · intro φ X
    apply e.injective
    change e (e.symm (φ X)) = e (0, sl2HomDerived φ X)
    rw [e.apply_symm_apply, he]
    change φ X = 0 + φ X
    rw [zero_add]

set_option backward.isDefEq.respectTransparency false in
/-- The complementary-ideal addition isomorphism preserves the original
splitting Cartan and the two restrictions of the Cartan involution.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_semisimpleLieEquiv_prod_of_splitCartan
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [LieAlgebra.IsSemisimple ℝ L] [IsKilling ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra]
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution θ)
    (I J : LieIdeal ℝ L) (hIJ : IsCompl I.toSubmodule J.toSubmodule) :
    let : IsKilling ℝ I := isKilling_ideal I
    let : IsKilling ℝ J := isKilling_ideal J
    ∃ (e : (I × J) ≃ₗ⁅ℝ⁆ L) (θ₁ : I ≃ₗ⁅ℝ⁆ I) (θ₂ : J ≃ₗ⁅ℝ⁆ J),
      IsCartanInvolution θ₁ ∧ IsCartanInvolution θ₂ ∧
      (∀ X : I, (θ₁ X : L) = θ (X : L)) ∧ (∀ Y : J, (θ₂ Y : L) = θ (Y : L)) ∧
      (∀ (X : I) (Y : J), e (X, Y) = (X : L) + (Y : L)) ∧
      (∀ (X : I) (Y : J), e (X, Y) ∈ a ↔ (X : L) ∈ a ∧ (Y : L) ∈ a) ∧
      ∀ (X : I) (Y : J), θ (e (X, Y)) = e (θ₁ X, θ₂ Y) := by
  intro _ _
  obtain ⟨e, _, he⟩ := exists_lieEquiv_prod_of_isCompl_ideals I J hIJ
  obtain ⟨θ₁, h₁, ht₁⟩ := exists_cartanInvolution_ideal θ hθ I
  obtain ⟨θ₂, h₂, ht₂⟩ := exists_cartanInvolution_ideal θ hθ J
  refine ⟨e, θ₁, θ₂, ht₁, ht₂, h₁, h₂, he, ?_, ?_⟩
  · intro X Y
    constructor
    · intro h
      obtain ⟨X', hX, Y', hY, hxy⟩ :=
        exists_mem_cartan_ideals_add a I J hIJ (e (X, Y)) h
      have heq : (X, Y) = (X', Y') := e.injective (hxy.trans (he X' Y').symm)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨hX, hY⟩
    · rintro ⟨hX, hY⟩
      rw [he]
      exact a.add_mem hX hY
  · intro X Y
    rw [he, map_add, he, h₁ X, h₂ Y]

end Langlands.RealCoveringGroups
