import LanglandsLean.AlgebraicGroups.RootData.RootIdealGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SemisimpleRootNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootRelations

/-! # The ambient Lie image of the normalized rank-one family of an ideal -/

noncomputable section

open LieAlgebra LieModule IsKilling Langlands.RootData

namespace Langlands.RealCoveringGroups

variable {D : Type*} [LieRing D] [LieAlgebra ℝ D] [FiniteDimensional ℝ D] [IsKilling ℝ D]
  (a : LieSubalgebra ℝ D) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a D]

set_option backward.isDefEq.respectTransparency false in
/-- A normalized rank-one homomorphism has image the rank-one subalgebra
of its prescribed root.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem range_sl2Hom_eq_sl2SubalgebraOfRoot
    (α : a.root) (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ D) (hφ : φ ≠ 0)
    (hE : φ sl2E ∈ rootSpace a (α.1 : a → ℝ))
    (hF : φ sl2F ∈ rootSpace a (-α.1 : Weight ℝ a D)) :
    φ.range = sl2SubalgebraOfRoot (a.isNonZero_coe_root α) := by
  have ht := sl2Hom_imageTriple φ hφ
  ext x
  rw [mem_sl2SubalgebraOfRoot_iff (a.isNonZero_coe_root α) ht hE hF, ht.lie_e_f]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨y.val 0 1, y.val 1 0, y.val 0 0, ?_⟩
    change φ y = _
    have h := congrArg (fun z ↦ φ z) (sl2_eq_generator_sum y)
    simpa only [map_add, map_smul, add_comm, add_left_comm, add_assoc] using h
  · rintro ⟨c₁, c₂, c₃, rfl⟩
    refine ⟨c₁ • sl2E + c₂ • sl2F + c₃ • sl2H, ?_⟩
    change φ (c₁ • sl2E + c₂ • sl2F + c₃ • sl2H) = _
    simp only [map_add, map_smul]

set_option backward.isDefEq.respectTransparency false in
/-- The prescribed rank-one homomorphisms associated to the roots of an
ideal generate its image under the given ambient inclusion.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem lieSpan_range_rootHom_eq_map_ideal
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] (d : D →ₗ⁅ℝ⁆ L)
    (I : LieIdeal ℝ D)
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ D) (hφ : ∀ α, φ α ≠ 0)
    (hE : ∀ α, φ α sl2E ∈ rootSpace a (α.1 : a → ℝ))
    (hF : ∀ α, φ α sl2F ∈ rootSpace a (-α.1 : Weight ℝ a D)) :
    LieSubalgebra.lieSpan ℝ L (⋃ α : I.rootSet (H := a), Set.range (d.comp (φ α.1))) =
      I.toLieSubalgebra.map d := by
  have h (α : I.rootSet (H := a)) : Set.range (d.comp (φ α.1)) =
      d '' (sl2SubalgebraOfRoot (a.isNonZero_coe_root α.1) : Set D) := by
    change Set.range (d ∘ φ α.1) = _
    rw [Set.range_comp]
    change d '' ((φ α.1).range : Set D) = _
    rw [range_sl2Hom_eq_sl2SubalgebraOfRoot a α.1 (φ α.1) (hφ α.1) (hE α.1) (hF α.1)]
  simp_rw [h]
  exact lieSpan_image_rootSl2Subalgebras_eq_map_ideal a d I

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
/-- The images of the prescribed rank-one homomorphisms already span the
image of the ideal as a real vector space.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem span_range_rootHom_eq_map_ideal
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] (d : D →ₗ⁅ℝ⁆ L)
    (I : LieIdeal ℝ D)
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ D) (hφ : ∀ α, φ α ≠ 0)
    (hE : ∀ α, φ α sl2E ∈ rootSpace a (α.1 : a → ℝ))
    (hF : ∀ α, φ α sl2F ∈ rootSpace a (-α.1 : Weight ℝ a D)) :
    Submodule.span ℝ (⋃ α : I.rootSet (H := a), Set.range (d.comp (φ α.1))) =
      (I.toLieSubalgebra.map d).toSubmodule := by
  let W (α : a.root) := sl2SubmoduleOfRoot (a.isNonZero_coe_root α)
  have hI : I.toSubmodule = ⨆ α : a.root, ⨆ _ : α ∈ I.rootSet, (W α).toSubmodule := by
    have h := congrArg LieSubmodule.toSubmodule (I.restr_eq_iSup_sl2SubmoduleOfRoot (H := a))
    simpa only [LieSubmodule.restr_toSubmodule, LieSubmodule.iSup_toSubmodule] using h
  have h (α : I.rootSet (H := a)) : Set.range (d.comp (φ α.1)) =
      d '' ((W α.1).toSubmodule : Set D) := by
    change Set.range (d ∘ φ α.1) = _
    rw [Set.range_comp]
    change d '' ((φ α.1).range : Set D) = _
    rw [range_sl2Hom_eq_sl2SubalgebraOfRoot a α.1 (φ α.1) (hφ α.1) (hE α.1) (hF α.1)]
    rfl
  simp_rw [h]
  rw [← Set.image_iUnion]
  change Submodule.span ℝ (d.toLinearMap '' ⋃ α : I.rootSet (H := a), _) =
    I.toSubmodule.map d.toLinearMap
  rw [← Submodule.map_span, hI]
  congr 1
  rw [Submodule.span_iUnion]
  simp only [Submodule.span_eq]
  exact iSup_subtype'' I.rootSet (fun α ↦ (W α).toSubmodule)

end Langlands.RealCoveringGroups
