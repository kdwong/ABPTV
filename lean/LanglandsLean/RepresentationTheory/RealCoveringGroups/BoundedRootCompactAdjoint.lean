import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.SemisimpleRootNormalization
import Mathlib.LinearAlgebra.RootSystem.Finite.G2

/-! # The compact adjoint action when the coroot values are bounded by two -/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [IsKilling ℝ L] (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]

/-- The compact adjoint operator on an upper root vector satisfies the
quadratic identity at odd Cartan integer and the cubic identity at even
Cartan integer, outside type G₂.

Blueprint: unitary_shimura.bounded_root_compact_adjoint
-/
theorem bounded_root_compact_adjoint_on_upper [(IsKilling.rootSystem a).IsNotG2]
    (ϑ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ h : a, ϑ (h : L) = -(h : L))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ j, φ j ≠ 0)
    (he : ∀ j : a.root, φ j sl2E ∈ weightSpace L (j.1 : a → ℝ))
    (hτ : ∀ j X, φ j (sl2NegativeTranspose X) = ϑ (φ j X))
    (α β : a.root) :
    let T := LieAlgebra.ad ℝ L (normalizedRootGenerator (φ α))
    let v := φ β sl2E
    (Even ((IsKilling.rootSystem a).pairingIn ℤ β α) →
      T (T (T v)) = -(4 : ℝ) • T v) ∧
    (¬ Even ((IsKilling.rootSystem a).pairingIn ℤ β α) → T (T v) = -v) := by
  let P := IsKilling.rootSystem a
  let l := P.root α
  let h := IsKilling.coroot α.1
  have hl : l h = 2 := P.pairing_same α
  have hcast (j : a.root) : algebraMap ℤ ℝ (P.pairingIn ℤ j α) = P.root j h :=
    P.algebraMap_pairingIn ℤ j α
  have hbound (j : a.root) : P.root j h ∈ ({-2, -1, 0, 1, 2} : Set ℝ) := by
    have hh := RootPairing.IsNotG2.pairingIn_mem_zero_one_two (P := P) j α
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hh ⊢
    rcases hh with hh | hh | hh | hh | hh <;>
      rw [← hcast, hh] <;> norm_num
  have hout {χ : a →ₗ[ℝ] ℝ} {x : L} (hx : x ∈ rootSpace a (χ : a → ℝ))
      (hχ : χ h ∉ ({-2, -1, 0, 1, 2} : Set ℝ)) : x = 0 := by
    by_contra hx₀
    have hW : rootSpace a (χ : a → ℝ) ≠ ⊥ := by
      intro hh
      apply hx₀
      simpa [hh] using hx
    let w : Weight ℝ a L := ⟨(χ : a → ℝ), hW⟩
    have hw : w.IsNonZero := by
      intro hz
      apply hχ
      have hz' : χ h = 0 := congrFun hz h
      simp [hz']
    let j : a.root := ⟨w, by
      simpa only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and] using hw⟩
    have hj : P.root j = χ := by ext z; rfl
    have hb := hbound j
    rw [hj] at hb
    exact hχ hb
  let e := φ α sl2E
  let f := φ α sl2F
  let Z := normalizedRootGenerator (φ α)
  let T := LieAlgebra.ad ℝ L Z
  have he₀ : e ∈ rootSpace a (l : a → ℝ) := weightSpace_le_genWeightSpace L _ (he α)
  have hf₀ : f ∈ rootSpace a ((-l : a →ₗ[ℝ] ℝ) : a → ℝ) :=
    cartan_root_hom_F_mem_rootSpace a ϑ ha α (φ α) (he α) (hτ α)
  have hef : ⁅e, f⁆ = (h : L) := by
    change ⁅φ α sl2E, φ α sl2F⁆ = _
    rw [← (φ α).map_lie, sl2_isSl2Triple.lie_e_f,
      cartan_root_hom_H_eq_coroot a ϑ ha α (φ α) (hφ α) (he α) (hτ α)]
  have hfe : ⁅f, e⁆ = -(h : L) := by rw [← lie_skew, hef]
  have hT (x : L) : T x = ⁅e, x⁆ - ⁅f, x⁆ := by
    change ⁅normalizedRootGenerator (φ α), x⁆ = _
    rw [normalizedRootGenerator_eq, sub_lie]
  have hcomm (x : L) : T (ϑ x) = ϑ (T x) := by
    have hfix : ϑ Z = Z := by
      simpa only [sl2NegativeTranspose_compactGenerator, normalizedRootGenerator, Z] using
        (hτ α sl2CompactGenerator).symm
    change ⁅Z, ϑ x⁆ = ϑ ⁅Z, x⁆
    rw [ϑ.map_lie, hfix]
  have hw {χ : a →ₗ[ℝ] ℝ} {x : L} (hx : x ∈ rootSpace a (χ : a → ℝ)) :
      ⁅(h : L), x⁆ = χ h • x :=
    (Langlands.RootData.mem_lieRootSpace_iff a _ _).mp hx h
  have heV {χ : a →ₗ[ℝ] ℝ} {x : L} (hx : x ∈ rootSpace a (χ : a → ℝ)) :
      ⁅e, x⁆ ∈ rootSpace a ((l + χ : a →ₗ[ℝ] ℝ) : a → ℝ) :=
    lie_mem_genWeightSpace_of_mem_genWeightSpace he₀ hx
  have hfV {χ : a →ₗ[ℝ] ℝ} {x : L} (hx : x ∈ rootSpace a (χ : a → ℝ)) :
      ⁅f, x⁆ ∈ rootSpace a ((-l + χ : a →ₗ[ℝ] ℝ) : a → ℝ) :=
    lie_mem_genWeightSpace_of_mem_genWeightSpace hf₀ hx
  have hone {χ : a →ₗ[ℝ] ℝ} {x : L} (hx : x ∈ rootSpace a (χ : a → ℝ)) (hχ : χ h = 1) :
      T (T x) = -x := by
    have hez := hout (heV hx) (by norm_num [hl, hχ, Set.mem_insert_iff, Set.mem_singleton_iff])
    have hfFz := hout (hfV (hfV hx))
      (by norm_num [hl, hχ, Set.mem_insert_iff, Set.mem_singleton_iff])
    have hefv : ⁅e, ⁅f, x⁆⁆ = x := by
      rw [leibniz_lie, hez, hef, lie_zero, add_zero, hw hx, hχ, one_smul]
    have hTx : T x = -⁅f, x⁆ := by rw [hT, hez, zero_sub]
    rw [hTx, map_neg, hT, hefv, hfFz, sub_zero]
  have htwo {χ : a →ₗ[ℝ] ℝ} {x : L} (hx : x ∈ rootSpace a (χ : a → ℝ)) (hχ : χ h = 2) :
      T (T (T x)) = -(4 : ℝ) • T x := by
    have hez := hout (heV hx) (by norm_num [hl, hχ, Set.mem_insert_iff, Set.mem_singleton_iff])
    have hfFz := hout (hfV (hfV (hfV hx)))
      (by norm_num [hl, hχ, Set.mem_insert_iff, Set.mem_singleton_iff])
    have hefv : ⁅e, ⁅f, x⁆⁆ = (2 : ℝ) • x := by
      rw [leibniz_lie, hez, hef, lie_zero, add_zero, hw hx, hχ]
    have hef₂v : ⁅e, ⁅f, ⁅f, x⁆⁆⁆ = (2 : ℝ) • ⁅f, x⁆ := by
      rw [leibniz_lie, hef, hefv, hw (hfV hx), lie_smul]
      simp [hl, hχ]
    have hTx : T x = -⁅f, x⁆ := by rw [hT, hez, zero_sub]
    have hT₂x : T (T x) = -(2 : ℝ) • x + ⁅f, ⁅f, x⁆⁆ := by
      rw [hTx, map_neg, hT, hefv, neg_sub, neg_smul, sub_eq_add_neg, add_comm]
    rw [hT₂x, map_add, map_smul, hT (⁅f, ⁅f, x⁆⁆), hef₂v, hfFz, sub_zero, hTx]
    module
  have hzero {χ : a →ₗ[ℝ] ℝ} {x : L} (hx : x ∈ rootSpace a (χ : a → ℝ)) (hχ : χ h = 0) :
      T (T (T x)) = -(4 : ℝ) • T x := by
    have heEz := hout (heV (heV hx))
      (by norm_num [hl, hχ, Set.mem_insert_iff, Set.mem_singleton_iff])
    have hfFz := hout (hfV (hfV hx))
      (by norm_num [hl, hχ, Set.mem_insert_iff, Set.mem_singleton_iff])
    have hefv : ⁅e, ⁅f, x⁆⁆ = ⁅f, ⁅e, x⁆⁆ := by
      rw [leibniz_lie, hef, hw hx, hχ, zero_smul, zero_add]
    have hew : ⁅e, ⁅e, ⁅f, x⁆⁆⁆ = (2 : ℝ) • ⁅e, x⁆ := by
      rw [hefv, leibniz_lie, hef, heEz, lie_zero, add_zero, hw (heV hx)]
      simp [hl, hχ]
    have hfw : ⁅f, ⁅e, ⁅f, x⁆⁆⁆ = (2 : ℝ) • ⁅f, x⁆ := by
      rw [leibniz_lie, hfe, hfFz, lie_zero, add_zero, neg_lie, hw (hfV hx)]
      simp [hl, hχ]
    have hT₂x : T (T x) = -(2 : ℝ) • ⁅e, ⁅f, x⁆⁆ := by
      rw [hT x, map_sub, hT (⁅e, x⁆), hT (⁅f, x⁆), heEz, hfFz, sub_zero, ← hefv]
      module
    rw [hT₂x, map_smul, hT (⁅e, ⁅f, x⁆⁆), hew, hfw, ← smul_sub, ← hT x, smul_smul]
    norm_num
  let v := φ β sl2E
  let μ := P.root β
  have hv : v ∈ rootSpace a (μ : a → ℝ) := weightSpace_le_genWeightSpace L _ (he β)
  have hv' : ϑ v ∈ rootSpace a ((-μ : a →ₗ[ℝ] ℝ) : a → ℝ) := by
    have hneg : ϑ v = -(φ β sl2F) := by
      simpa only [v, sl2NegativeTranspose_E, map_neg] using (hτ β sl2E).symm
    rw [hneg]
    exact (rootSpace a _).neg_mem
      (cartan_root_hom_F_mem_rootSpace a ϑ ha β (φ β) (he β) (hτ β))
  have hμ := hcast β
  have hc := RootPairing.IsNotG2.pairingIn_mem_zero_one_two (P := P) β α
  change algebraMap ℤ ℝ (P.pairingIn ℤ β α) = μ h at hμ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with hc | hc | hc | hc | hc <;> rw [hc] at hμ ⊢ <;> norm_num at hμ
  · refine ⟨fun _ ↦ ?_, fun heven ↦ (heven (by decide)).elim⟩
    apply ϑ.injective
    change ϑ (T (T (T v))) = ϑ (-(4 : ℝ) • T v)
    simpa only [hcomm, map_smul] using htwo hv' (by norm_num [hμ.symm])
  · refine ⟨fun heven ↦ ((by decide : ¬ Even (-1 : ℤ)) heven).elim, fun _ ↦ ?_⟩
    apply ϑ.injective
    change ϑ (T (T v)) = ϑ (-v)
    simpa only [hcomm, map_neg] using hone hv' (by norm_num [hμ.symm])
  · exact ⟨fun _ ↦ hzero hv hμ.symm, fun heven ↦ (heven (by decide)).elim⟩
  · exact ⟨fun heven ↦ ((by decide : ¬ Even (1 : ℤ)) heven).elim, fun _ ↦ hone hv hμ.symm⟩
  · exact ⟨fun _ ↦ htwo hv hμ.symm, fun heven ↦ (heven (by decide)).elim⟩

/-- The same identities hold on the compact root generator because
the compact adjoint commutes with the Cartan involution.

Blueprint: unitary_shimura.bounded_root_compact_adjoint
-/
theorem bounded_root_compact_adjoint_on_generator [(IsKilling.rootSystem a).IsNotG2]
    (ϑ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ h : a, ϑ (h : L) = -(h : L))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ j, φ j ≠ 0)
    (he : ∀ j : a.root, φ j sl2E ∈ weightSpace L (j.1 : a → ℝ))
    (hτ : ∀ j X, φ j (sl2NegativeTranspose X) = ϑ (φ j X))
    (α β : a.root) :
    let T := LieAlgebra.ad ℝ L (normalizedRootGenerator (φ α))
    let v := normalizedRootGenerator (φ β)
    (Even ((IsKilling.rootSystem a).pairingIn ℤ β α) →
      T (T (T v)) = -(4 : ℝ) • T v) ∧
    (¬ Even ((IsKilling.rootSystem a).pairingIn ℤ β α) → T (T v) = -v) := by
  let Z := normalizedRootGenerator (φ α)
  let T := LieAlgebra.ad ℝ L Z
  let v := φ β sl2E
  have hfix : ϑ Z = Z := by
    simpa only [sl2NegativeTranspose_compactGenerator, normalizedRootGenerator, Z] using
      (hτ α sl2CompactGenerator).symm
  have hcomm (x : L) : T (ϑ x) = ϑ (T x) := by
    change ⁅Z, ϑ x⁆ = ϑ ⁅Z, x⁆
    rw [ϑ.map_lie, hfix]
  have hZ : normalizedRootGenerator (φ β) = v + ϑ v := by
    have hf : ϑ v = -(φ β sl2F) := by
      simpa only [v, sl2NegativeTranspose_E, map_neg] using (hτ β sl2E).symm
    rw [hf, normalizedRootGenerator_eq, sub_eq_add_neg]
  obtain ⟨heven, hodd⟩ := bounded_root_compact_adjoint_on_upper a ϑ ha φ hφ he hτ α β
  constructor
  · intro hk
    have hv : T (T (T v)) = -(4 : ℝ) • T v := heven hk
    change T (T (T (normalizedRootGenerator (φ β)))) =
      -(4 : ℝ) • T (normalizedRootGenerator (φ β))
    rw [hZ]
    simp only [map_add, hcomm, hv, map_smul, smul_add]
  · intro hk
    have hv : T (T v) = -v := hodd hk
    change T (T (normalizedRootGenerator (φ β))) = -normalizedRootGenerator (φ β)
    rw [hZ]
    simp only [map_add, hcomm, hv, map_neg, neg_add]

end Langlands.RealCoveringGroups
