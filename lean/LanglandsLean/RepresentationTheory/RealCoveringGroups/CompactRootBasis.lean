import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRootSpan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SemisimpleRootNormalization
import Mathlib.LinearAlgebra.RootSystem.Base

/-! # The positive-root basis of the compact Lie algebra -/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [IsKilling ℝ L] (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra]
  [IsTriangularizable ℝ a L]

private theorem opposite_root_weight (α : a.root) :
    (((IsKilling.rootSystem a).reflectionPerm α α).1 : a → ℝ) = -(α.1 : a → ℝ) := by
  let P := IsKilling.rootSystem a
  exact congrArg (fun x : a →ₗ[ℝ] ℝ ↦ (x : a → ℝ)) (P.root_eq_neg_iff.mpr rfl)

/-- The compact generators for opposite roots agree up to sign.

Blueprint: unitary_shimura.compact_positive_root_basis
-/
theorem normalizedRootGenerator_opposite_eq_or_eq_neg
    (ϑ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ h : a, ϑ (h : L) = -(h : L))
    (α : a.root) (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ β, φ β ≠ 0)
    (he : ∀ β : a.root, φ β sl2E ∈ weightSpace L (β.1 : a → ℝ))
    (hτ : ∀ β X, φ β (sl2NegativeTranspose X) = ϑ (φ β X)) :
    normalizedRootGenerator (φ ((IsKilling.rootSystem a).reflectionPerm α α)) =
        normalizedRootGenerator (φ α) ∨
      normalizedRootGenerator (φ ((IsKilling.rootSystem a).reflectionPerm α α)) =
        -normalizedRootGenerator (φ α) := by
  let β := (IsKilling.rootSystem a).reflectionPerm α α
  let ψ := (φ α).comp sl2NegativeTranspose.toLieHom
  have hψ : ψ ≠ 0 := by
    intro hz
    apply hφ α
    apply LieHom.ext
    intro X
    have h := DFunLike.congr_fun hz (sl2NegativeTranspose.symm X)
    change φ α (sl2NegativeTranspose (sl2NegativeTranspose.symm X)) = 0 at h
    rw [sl2NegativeTranspose.apply_symm_apply] at h
    exact h
  have heψ : ψ sl2E ∈ weightSpace L (β.1 : a → ℝ) := by
    change φ α (sl2NegativeTranspose sl2E) ∈ weightSpace L (β.1 : a → ℝ)
    rw [sl2NegativeTranspose_E, map_neg, opposite_root_weight a α]
    apply (weightSpace L _).neg_mem
    apply (mem_weightSpace (M := L) _ _).mpr
    exact (Langlands.RootData.mem_lieRootSpace_iff a _ _).mp
      (cartan_root_hom_F_mem_rootSpace a ϑ ha α (φ α) (he α) (hτ α))
  have hτψ (X : SpecialLinear.sl (Fin 2) ℝ) :
      ψ (sl2NegativeTranspose X) = ϑ (ψ X) :=
    hτ α (sl2NegativeTranspose X)
  have hZ : normalizedRootGenerator ψ = normalizedRootGenerator (φ α) := by
    change φ α (sl2NegativeTranspose sl2CompactGenerator) = φ α sl2CompactGenerator
    rw [sl2NegativeTranspose_compactGenerator]
  simpa only [hZ] using cartan_root_generator_eq_or_eq_neg a ϑ ha β ψ (φ β)
    hψ (hφ β) heψ (he β) hτψ (hτ β)

/-- The normalized compact generators indexed by the positive roots are
linearly independent.

Blueprint: unitary_shimura.compact_positive_root_basis
-/
theorem linearIndependent_normalizedRootGenerators_positive
    (b : (IsKilling.rootSystem a).Base)
    (ϑ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ h : a, ϑ (h : L) = -(h : L))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ α, φ α ≠ 0)
    (he : ∀ α : a.root, φ α sl2E ∈ weightSpace L (α.1 : a → ℝ))
    (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = ϑ (φ α X)) :
    LinearIndependent ℝ (fun α : {α : a.root // b.IsPos α} ↦ normalizedRootGenerator (φ α)) := by
  classical
  let P := IsKilling.rootSystem a
  let := P.indexNeg
  let l (α : a.root) : a → ℝ := (α.1 : a → ℝ)
  have hli : Function.Injective l := fun _ _ h ↦
    P.root.injective (DFunLike.coe_injective h)
  let Pos := {α : a.root // b.IsPos α}
  let S := Set.range (fun α : Pos ↦ l α)
  let T := Set.range (fun α : Pos ↦ l (-(α : a.root)))
  let U (χ : a → ℝ) : Submodule ℝ L := (rootSpace a χ).toSubmodule
  have hU : iSupIndep U :=
    LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace ℝ a L)
  have hST : Disjoint S T := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨α, rfl⟩ ⟨β, h⟩
    have hneg : b.IsPos (-(β : a.root)) := (hli h).symm ▸ α.property
    exact (RootPairing.Base.IsPos.neg_iff_not b (β : a.root)).mp hneg β.property
  have hd := hU.disjoint_biSup_biSup hST
  have hE (α : Pos) : φ α sl2E ∈ U (l α) := weightSpace_le_genWeightSpace L _ (he α)
  have hF (α : Pos) : φ α sl2F ∈ U (l (-(α : a.root))) := by
    change φ α sl2F ∈ rootSpace a (((P.reflectionPerm α α).1 : a → ℝ))
    rw [opposite_root_weight a α]
    exact cartan_root_hom_F_mem_rootSpace a ϑ ha α (φ α) (he α) (hτ α)
  have hEind : LinearIndependent ℝ (fun α : Pos ↦ φ α sl2E) :=
    iSupIndep.linearIndependent (fun α : Pos ↦ U (l α))
      (hU.comp (hli.comp Subtype.val_injective)) hE
      (fun α ↦ (sl2Hom_imageTriple (φ α) (hφ α)).e_ne_zero)
  refine linearIndependent_iff'.mpr fun s c hc i hi ↦ ?_
  simp only [normalizedRootGenerator_eq, smul_sub, Finset.sum_sub_distrib, sub_eq_zero] at hc
  have hsumE : (∑ α ∈ s, c α • φ α sl2E) ∈ ⨆ χ ∈ S, U χ := by
    apply Submodule.sum_mem
    intro α _
    have hle : U (l α) ≤ ⨆ χ ∈ S, U χ :=
      le_iSup₂ (f := fun χ (_ : χ ∈ S) ↦ U χ) (l α) ⟨α, rfl⟩
    exact hle ((U (l α)).smul_mem _ (hE α))
  have hsumF : (∑ α ∈ s, c α • φ α sl2F) ∈ ⨆ χ ∈ T, U χ := by
    apply Submodule.sum_mem
    intro α _
    have hle : U (l (-(α : a.root))) ≤ ⨆ χ ∈ T, U χ :=
      le_iSup₂ (f := fun χ (_ : χ ∈ T) ↦ U χ) _ ⟨α, rfl⟩
    exact hle ((U (l (-(α : a.root)))).smul_mem _ (hF α))
  exact linearIndependent_iff'.mp hEind s c
    (Submodule.disjoint_def.mp hd _ hsumE (hc.symm ▸ hsumF)) i hi

/-- The positive-root compact generators span the fixed Lie subalgebra.

Blueprint: unitary_shimura.compact_positive_root_basis
-/
theorem span_normalizedRootGenerators_positive_eq_fixed
    (b : (IsKilling.rootSystem a).Base)
    (ϑ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ h : a, ϑ (h : L) = -(h : L))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ α, φ α ≠ 0)
    (he : ∀ α : a.root, φ α sl2E ∈ weightSpace L (α.1 : a → ℝ))
    (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = ϑ (φ α X)) :
    Submodule.span ℝ (Set.range fun α : {α : a.root // b.IsPos α} ↦ normalizedRootGenerator (φ α)) =
      (fixedLieSubalgebra ϑ).toSubmodule := by
  let P := IsKilling.rootSystem a
  let := P.indexNeg
  let : HasCentralRadical ℝ L := hasCentralRadical_of_radical_le ℝ _ (by rw [radical_eq_bot]; exact bot_le)
  rw [← span_normalizedRootGenerators_eq_fixed a ϑ ha φ hφ he hτ]
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨α, rfl⟩
    exact Set.mem_range_self (f := fun α ↦ normalizedRootGenerator (φ α)) α.val
  · apply Submodule.span_le.mpr
    rintro _ ⟨α, rfl⟩
    rcases RootPairing.Base.IsPos.or_neg b α with h | h
    · exact Submodule.subset_span ⟨⟨α, h⟩, rfl⟩
    · have hm : normalizedRootGenerator (φ (-α)) ∈ Submodule.span ℝ
          (Set.range fun β : {β : a.root // b.IsPos β} ↦ normalizedRootGenerator (φ β)) :=
        Submodule.subset_span ⟨⟨-α, h⟩, rfl⟩
      rcases normalizedRootGenerator_opposite_eq_or_eq_neg a ϑ ha α φ hφ he hτ with h | h
      · change normalizedRootGenerator (φ (P.reflectionPerm α α)) ∈ _ at hm
        rw [h] at hm
        exact hm
      · change normalizedRootGenerator (φ (P.reflectionPerm α α)) ∈ _ at hm
        rw [h] at hm
        exact neg_mem_iff.mp hm

end Langlands.RealCoveringGroups
