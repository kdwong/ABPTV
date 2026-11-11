import LanglandsLean.AlgebraicGroups.RootData.RootSimpleIdeal
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanInvolutionIdeals

/-!
# The original normalized family in the original simple ideals

Home node: unitary_shimura.original_component_root_family.
Restriction changes only the codomain of each prescribed root homomorphism.
Draft: verification is deferred until all remaining proofs are written.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open LieAlgebra LieModule Langlands.RootData
open scoped Classical

namespace Langlands.RealCoveringGroups

private theorem component_sl2_decomposition (X : SpecialLinear.sl (Fin 2) ℝ) :
    X = X.val 0 0 • sl2H + X.val 0 1 • sl2E + X.val 1 0 • sl2F := by
  have ht : Matrix.trace X.val = 0 := X.property
  have hdiag : X.val 1 1 = -X.val 0 0 := by
    rw [Matrix.trace, Fin.sum_univ_two] at ht
    change X.val 0 0 + X.val 1 1 = 0 at ht
    linarith
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2H, sl2E, sl2F, SpecialLinear.val_singleSubSingle,
      SpecialLinear.val_single, Matrix.single, hdiag]

variable {D : Type*} [LieRing D] [LieAlgebra ℝ D] [FiniteDimensional ℝ D]
  [LieAlgebra.IsSemisimple ℝ D] [IsKilling ℝ D]
  (a : LieSubalgebra ℝ D) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a D]
  (θ : D ≃ₗ⁅ℝ⁆ D) (hθ : IsCartanInvolution θ)
  (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ D)
  (hφ : ∀ α, φ α ≠ 0)
  (he : ∀ α, φ α sl2E ∈ weightSpace D (α.1 : a → ℝ))
  (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = θ (φ α X))

include hθ hφ he hτ in
/-- The original component root embedding restricts the unchanged original
normalized homomorphisms, and its image is exactly the roots in that ideal.

Blueprint: unitary_shimura.original_component_root_family
-/
theorem exists_original_component_root_family
    (I : LieIdeal ℝ D) (hI : IsAtom I)
    (θI : I ≃ₗ⁅ℝ⁆ I) (hθI : ∀ X : I, (θI X : D) = θ (X : D)) :
    let : IsKilling ℝ I := isKilling_ideal I
    let aI := a.comap I.incl
    let : aI.IsCartanSubalgebra := isCartanSubalgebra_comap_of_complementary_ideal a I Iᶜ
      (LieSubmodule.isCompl_toSubmodule.mpr (isCompl_compl (x := I)))
    let : IsTriangularizable ℝ aI I := isTriangularizable_comap_ideal a I
    ∃ (r : aI.root ↪ a.root)
      (φI : aI.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ I),
      (∀ β X, (φI β X : D) = φ (r β) X) ∧
      (∀ β, φI β ≠ 0) ∧
      (∀ β, φI β sl2E ∈ weightSpace I (β.1 : aI → ℝ)) ∧
      (∀ β X, φI β (sl2NegativeTranspose X) = θI (φI β X)) ∧
      (∀ β, ((normalizedRootGenerator (φI β) : I) : D) =
        normalizedRootGenerator (φ (r β))) ∧
      ∀ α : a.root,
        (rootSpace a (α.1 : a → ℝ)).toSubmodule ≤ I.toSubmodule ↔
          ∃ β : aI.root, r β = α := by
  classical
  intro _ aI _ _
  obtain ⟨π, r, hπ, hr, hspace, hcor⟩ :=
    Langlands.RootData.exists_rootEmbedding_of_complementary_ideal a I Iᶜ
      (LieSubmodule.isCompl_toSubmodule.mpr (isCompl_compl (x := I)))
  have hE (β : aI.root) : φ (r β) sl2E ∈ I := by
    have hroot := weightSpace_le_genWeightSpace D _ (he (r β))
    obtain ⟨Y, _, hY⟩ := (Set.ext_iff.mp (hspace β) _).mp hroot
    exact hY ▸ Y.property
  have hF (β : aI.root) : φ (r β) sl2F ∈ I := by
    have hneg := hτ (r β) sl2E
    rw [sl2NegativeTranspose_E, map_neg] at hneg
    have hθE : θ (φ (r β) sl2E) ∈ I :=
      (cartanInvolution_mem_ideal_iff θ hθ I _).mpr (hE β)
    have hn : -(φ (r β) sl2F) ∈ I := hneg.symm ▸ hθE
    exact (neg_mem_iff (G := D)).mp hn
  have hH (β : aI.root) : φ (r β) sl2H ∈ I := by
    rw [← sl2_isSl2Triple.lie_e_f, (φ (r β)).map_lie]
    exact I.lie_mem (hF β)
  have hmem (β : aI.root) (X : SpecialLinear.sl (Fin 2) ℝ) : φ (r β) X ∈ I := by
    rw [component_sl2_decomposition X, map_add, map_add, map_smul, map_smul, map_smul]
    exact I.add_mem (I.add_mem (I.smul_mem _ (hH β)) (I.smul_mem _ (hE β)))
      (I.smul_mem _ (hF β))
  let φI (β : aI.root) : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ I :=
    { toFun := fun X ↦ ⟨φ (r β) X, hmem β X⟩
      map_add' := fun X Y ↦ Subtype.ext ((φ (r β)).map_add X Y)
      map_smul' := fun c X ↦ Subtype.ext ((φ (r β)).map_smul c X)
      map_lie' := fun {X Y} ↦ Subtype.ext ((φ (r β)).map_lie X Y) }
  refine ⟨r, φI, fun _ _ ↦ rfl, ?_, ?_, ?_, fun _ ↦ rfl, ?_⟩
  · intro β hz
    apply hφ (r β)
    ext X
    exact congrArg (fun f : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ I ↦ (f X : D)) hz
  · intro β
    apply (mem_weightSpace _ _).mpr
    intro H
    apply Subtype.ext
    change ⁅(H.1 : D), φ (r β) sl2E⁆ = β.1 H • φ (r β) sl2E
    have hv := (mem_weightSpace _ _).mp (he (r β)) ⟨H.1, H.2⟩
    change ⁅(H.1 : D), φ (r β) sl2E⁆ =
      (r β).1 ⟨H.1, H.2⟩ • φ (r β) sl2E at hv
    rw [hv, hr, hπ]
  · intro β X
    apply Subtype.ext
    exact (hτ (r β) X).trans (hθI (φI β X)).symm
  · intro α
    constructor
    · intro hα
      obtain ⟨X, hX, hXne⟩ := α.1.exists_ne_zero
      let XI : I := ⟨X, hα hX⟩
      let χ : aI → ℝ := fun H ↦ α.1 ⟨H.1, H.2⟩
      have hXI : XI ∈ weightSpace I χ := by
        apply (mem_weightSpace _ _).mpr
        intro H
        apply Subtype.ext
        exact IsKilling.lie_eq_smul_of_mem_rootSpace hX ⟨H.1, H.2⟩
      have hχ : χ ≠ 0 := by
        intro hz
        apply a.isNonZero_coe_root α
        funext H
        obtain ⟨Y, hY, Z, hZ, hH⟩ := exists_mem_cartan_ideals_add a I Iᶜ
          (LieSubmodule.isCompl_toSubmodule.mpr (isCompl_compl (x := I))) H H.property
        have hZY : ⁅(Z : D), X⁆ = 0 := by
          apply (isCompl_compl (x := I)).disjoint.le_bot
          exact ⟨I.lie_mem XI.property, lie_mem_left ℝ D Iᶜ Z X Z.property⟩
        have hYX : ⁅(Y : D), X⁆ = 0 := by
          have hval : α.1 (⟨Y, hY⟩ : a) = 0 := congrFun hz ⟨Y, hY⟩
          have hv := IsKilling.lie_eq_smul_of_mem_rootSpace hX ⟨Y, hY⟩
          change ⁅(Y : D), X⁆ = α.1 (⟨Y, hY⟩ : a) • X at hv
          rw [hv, hval, zero_smul]
        have hh : α.1 H • X = 0 := by
          have hv := IsKilling.lie_eq_smul_of_mem_rootSpace hX H
          change ⁅(H : D), X⁆ = α.1 H • X at hv
          rw [← hv, hH, add_lie, hYX, hZY, zero_add]
        exact (smul_eq_zero.mp hh).resolve_right hXne
      have hw : genWeightSpace I χ ≠ ⊥ := by
        intro hz
        have h := weightSpace_le_genWeightSpace I χ hXI
        rw [hz] at h
        exact hXne (congrArg Subtype.val h)
      let w : Weight ℝ aI I := ⟨χ, hw⟩
      let β : aI.root := ⟨w, by
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ⟩⟩
      have hXIroot : XI ∈ rootSpace aI (β.1 : aI → ℝ) :=
        weightSpace_le_genWeightSpace I χ hXI
      have hXr : X ∈ rootSpace a ((r β).1 : a → ℝ) := by
        exact (Set.ext_iff.mp (hspace β) X).mpr ⟨XI, hXIroot, rfl⟩
      refine ⟨β, ?_⟩
      apply Subtype.ext
      apply Weight.ext
      intro H
      exact smul_left_injective ℝ hXne
        ((IsKilling.lie_eq_smul_of_mem_rootSpace hXr H).symm.trans
          (IsKilling.lie_eq_smul_of_mem_rootSpace hX H))
    · rintro ⟨β, rfl⟩ Y hY
      obtain ⟨Z, _, hZ⟩ := (Set.ext_iff.mp (hspace β) Y).mp hY
      exact hZ ▸ Z.property

end Langlands.RealCoveringGroups
