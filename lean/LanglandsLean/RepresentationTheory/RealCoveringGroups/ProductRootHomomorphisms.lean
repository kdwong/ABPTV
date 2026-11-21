import LanglandsLean.RepresentationTheory.RealCoveringGroups.ProductCartanRoots
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootRelations

/-! # Rank-one homomorphisms for the roots of a product Cartan -/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

local notation "𝔰" => SpecialLinear.sl (Fin 2) ℝ

private theorem sl2Hom_eq_zero_of_upper_vanishes
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (φ : 𝔰 →ₗ⁅ℝ⁆ L) (θ : L ≃ₗ⁅ℝ⁆ L)
    (hθ : ∀ X, φ (sl2NegativeTranspose X) = θ (φ X)) (hE : φ sl2E = 0) : φ = 0 := by
  have hF : φ sl2F = 0 := by
    have h := hθ sl2E
    rw [sl2NegativeTranspose_E, map_neg, hE, map_zero, neg_eq_zero] at h
    exact h
  have hH : φ sl2H = 0 := by
    rw [← sl2_isSl2Triple.lie_e_f, φ.map_lie, hE, zero_lie]
  ext X
  change φ X = 0
  simpa only [map_add, map_smul, hH, hE, hF, smul_zero, add_zero] using
    congrArg φ (sl2_eq_generator_sum X)

section Product

variable {L M : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing M] [LieAlgebra ℝ M]
  [FiniteDimensional ℝ L] [FiniteDimensional ℝ M]
  (A : LieSubalgebra ℝ L) [A.IsCartanSubalgebra]
  (B : LieSubalgebra ℝ M) [B.IsCartanSubalgebra]

set_option quotPrecheck false in
local notation "S" => (A.comap (LieHom.fst ℝ L M) ⊓ B.comap (LieHom.snd ℝ L M) :
  LieSubalgebra ℝ (L × M))

variable [LieSubalgebra.IsCartanSubalgebra
  (A.comap (LieHom.fst ℝ L M) ⊓ B.comap (LieHom.snd ℝ L M))]

set_option backward.isDefEq.respectTransparency false in
/-- A prescribed homomorphism for a root of the first Cartan has image
in the first Lie algebra and retains the prescribed generators there.

Blueprint: unitary_shimura.product_cartan_roots
-/
theorem productCartan_rootHom_left
    (θ : L ≃ₗ⁅ℝ⁆ L) (ϑ : M ≃ₗ⁅ℝ⁆ M) (i : A.root) (k : (S).root)
    (hr : ∀ h : S, k.1 h = i.1 ⟨h.val.1, h.property.1⟩)
    (φ : 𝔰 →ₗ⁅ℝ⁆ L × M) (hn : φ ≠ 0) (hH : φ sl2H ∈ S)
    (hE : φ sl2E ∈ weightSpace (L × M) (k.1 : S → ℝ))
    (hθ : ∀ X, φ (sl2NegativeTranspose X) = (θ (φ X).1, ϑ (φ X).2)) :
    let ψ := (LieHom.fst ℝ L M).comp φ
    (∀ X, φ X = (ψ X, 0)) ∧ ψ ≠ 0 ∧ ψ sl2H ∈ A ∧
      ψ sl2E ∈ weightSpace L (i.1 : A → ℝ) ∧
      ∀ X, ψ (sl2NegativeTranspose X) = θ (ψ X) := by
  intro ψ
  let χ := (LieHom.snd ℝ L M).comp φ
  let inA (h : A) : S := ⟨(h.val, 0), h.property, B.zero_mem⟩
  obtain ⟨h, hh⟩ := Function.ne_iff.mp (A.isNonZero_coe_root i)
  have hχE : χ sl2E = 0 := by
    have he := congrArg Prod.snd ((mem_weightSpace _ _).mp hE (inA h))
    change ⁅(0 : M), χ sl2E⁆ = k.1 (inA h) • χ sl2E at he
    rw [zero_lie, hr] at he
    exact (smul_eq_zero.mp he.symm).resolve_left hh
  have hχ : χ = 0 := sl2Hom_eq_zero_of_upper_vanishes χ ϑ
    (fun X ↦ congrArg Prod.snd (hθ X)) hχE
  have hφ (X : 𝔰) : φ X = (ψ X, 0) := Prod.ext rfl (DFunLike.congr_fun hχ X)
  refine ⟨hφ, ?_, hH.1, ?_, fun X ↦ congrArg Prod.fst (hθ X)⟩
  · intro hz
    apply hn
    apply LieHom.ext
    intro X
    rw [hφ X, DFunLike.congr_fun hz X] <;> rfl
  · apply (mem_weightSpace _ _).mpr
    intro y
    have he := congrArg Prod.fst ((mem_weightSpace _ _).mp hE (inA y))
    change ⁅y.val, ψ sl2E⁆ = k.1 (inA y) • ψ sl2E at he
    rwa [hr] at he

set_option backward.isDefEq.respectTransparency false in
/-- A prescribed homomorphism for a root of the second Cartan has image
in the second Lie algebra and retains the prescribed generators there.

Blueprint: unitary_shimura.product_cartan_roots
-/
theorem productCartan_rootHom_right
    (θ : L ≃ₗ⁅ℝ⁆ L) (ϑ : M ≃ₗ⁅ℝ⁆ M) (i : B.root) (k : (S).root)
    (hr : ∀ h : S, k.1 h = i.1 ⟨h.val.2, h.property.2⟩)
    (φ : 𝔰 →ₗ⁅ℝ⁆ L × M) (hn : φ ≠ 0) (hH : φ sl2H ∈ S)
    (hE : φ sl2E ∈ weightSpace (L × M) (k.1 : S → ℝ))
    (hθ : ∀ X, φ (sl2NegativeTranspose X) = (θ (φ X).1, ϑ (φ X).2)) :
    let ψ := (LieHom.snd ℝ L M).comp φ
    (∀ X, φ X = (0, ψ X)) ∧ ψ ≠ 0 ∧ ψ sl2H ∈ B ∧
      ψ sl2E ∈ weightSpace M (i.1 : B → ℝ) ∧
      ∀ X, ψ (sl2NegativeTranspose X) = ϑ (ψ X) := by
  intro ψ
  let χ := (LieHom.fst ℝ L M).comp φ
  let inB (h : B) : S := ⟨(0, h.val), A.zero_mem, h.property⟩
  obtain ⟨h, hh⟩ := Function.ne_iff.mp (B.isNonZero_coe_root i)
  have hχE : χ sl2E = 0 := by
    have he := congrArg Prod.fst ((mem_weightSpace _ _).mp hE (inB h))
    change ⁅(0 : L), χ sl2E⁆ = k.1 (inB h) • χ sl2E at he
    rw [zero_lie, hr] at he
    exact (smul_eq_zero.mp he.symm).resolve_left hh
  have hχ : χ = 0 := sl2Hom_eq_zero_of_upper_vanishes χ θ
    (fun X ↦ congrArg Prod.fst (hθ X)) hχE
  have hφ (X : 𝔰) : φ X = (0, ψ X) := Prod.ext (DFunLike.congr_fun hχ X) rfl
  refine ⟨hφ, ?_, hH.2, ?_, fun X ↦ congrArg Prod.snd (hθ X)⟩
  · intro hz
    apply hn
    apply LieHom.ext
    intro X
    rw [hφ X, DFunLike.congr_fun hz X] <;> rfl
  · apply (mem_weightSpace _ _).mpr
    intro y
    have he := congrArg Prod.snd ((mem_weightSpace _ _).mp hE (inB y))
    change ⁅y.val, ψ sl2E⁆ = k.1 (inB y) • ψ sl2E at he
    rwa [hr] at he

end Product

end Langlands.RealCoveringGroups
