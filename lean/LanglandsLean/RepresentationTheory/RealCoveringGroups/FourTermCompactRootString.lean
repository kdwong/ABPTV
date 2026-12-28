import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.SemisimpleRootNormalization
import Mathlib.LinearAlgebra.RootSystem.Finite.G2

/-! # The compact vectors in a four-term root string -/

noncomputable section

open LieAlgebra LieModule RootPairing.EmbeddedG2

namespace Langlands.RealCoveringGroups

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [IsKilling ℝ L] (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]

private theorem rootSpace_eq_zero_of_coroot_value_five (α : a.root)
    {χ : a →ₗ[ℝ] ℝ} {u : L} (hu : u ∈ rootSpace a (χ : a → ℝ))
    (hv : χ (IsKilling.coroot α.1) = -5 ∨ χ (IsKilling.coroot α.1) = 5) : u = 0 := by
  let P := IsKilling.rootSystem a
  let h := IsKilling.coroot α.1
  by_contra hne
  have hne' : rootSpace a (χ : a → ℝ) ≠ ⊥ := by
    intro heq
    apply hne
    simpa [heq] using hu
  let w : Weight ℝ a L := ⟨(χ : a → ℝ), hne'⟩
  have hw : w.IsNonZero := by
    intro hz
    have hz' : χ h = 0 := congrFun hz h
    change χ h = -5 ∨ χ h = 5 at hv
    rw [hz'] at hv
    norm_num at hv
  let j : a.root := ⟨w, by
    simpa only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and] using hw⟩
  have hj : P.root j = χ := by ext s; rfl
  have hc : (P.pairingIn ℤ j α : ℝ) = χ h := by
    rw [← hj]
    exact P.algebraMap_pairingIn ℤ j α
  have hc' : P.pairingIn ℤ j α = -5 ∨ P.pairingIn ℤ j α = 5 := by
    change χ h = -5 ∨ χ h = 5 at hv
    rcases hv with hl | hr
    · exact Or.inl (by exact_mod_cast hc.trans hl)
    · exact Or.inr (by exact_mod_cast hc.trans hr)
  have hb := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed j α
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hb
  omega

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The four compact vectors obtained from the divided powers of the raising
element are nonzero multiples of the prescribed compact root generators and
obey the indicated brackets with the short generator.

Blueprint: unitary_shimura.g2_compact_root_string
-/
theorem normalized_compact_four_term_string [(IsKilling.rootSystem a).EmbeddedG2]
    (ϑ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ h : a, ϑ (h : L) = -(h : L))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ j, φ j ≠ 0)
    (he : ∀ j : a.root, φ j sl2E ∈ weightSpace L (j.1 : a → ℝ))
    (hτ : ∀ j X, φ j (sl2NegativeTranspose X) = ϑ (φ j X)) :
    let P := IsKilling.rootSystem a
    let Z := normalizedRootGenerator (φ (short P))
    let X₀ := normalizedRootGenerator (φ (long P))
    ∃ c₁ c₂ c₃ : ℝ, c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ c₃ ≠ 0 ∧
      let X₁ := c₁ • normalizedRootGenerator (φ (shortAddLong P))
      let X₂ := c₂ • normalizedRootGenerator (φ (twoShortAddLong P))
      let X₃ := c₃ • normalizedRootGenerator (φ (threeShortAddLong P))
      ⁅Z, X₀⁆ = X₁ ∧ ⁅Z, X₁⁆ = (2 : ℝ) • X₂ - (3 : ℝ) • X₀ ∧
        ⁅Z, X₂⁆ = (3 : ℝ) • X₃ - (2 : ℝ) • X₁ ∧ ⁅Z, X₃⁆ = -X₂ := by
  let P := IsKilling.rootSystem a
  let α := short P
  let j₀ := long P
  let j₁ := shortAddLong P
  let j₂ := twoShortAddLong P
  let j₃ := threeShortAddLong P
  let h := IsKilling.coroot α.1
  let e := φ α sl2E
  let f := φ α sl2F
  let Z := normalizedRootGenerator (φ α)
  let u₀ := φ j₀ sl2E
  let u₁ := ⁅e, u₀⁆
  let u₂ := (1 / 2 : ℝ) • ⁅e, u₁⁆
  let u₃ := (1 / 3 : ℝ) • ⁅e, u₂⁆
  have hE (j : a.root) : φ j sl2E ∈ rootSpace a (P.root j : a → ℝ) :=
    weightSpace_le_genWeightSpace L _ (he j)
  have hf : f ∈ rootSpace a ((-P.root α : a →ₗ[ℝ] ℝ) : a → ℝ) :=
    cartan_root_hom_F_mem_rootSpace a ϑ ha α (φ α) (he α) (hτ α)
  have hef : ⁅e, f⁆ = (h : L) := by
    change ⁅φ α sl2E, φ α sl2F⁆ = _
    rw [← (φ α).map_lie, sl2_isSl2Triple.lie_e_f,
      cartan_root_hom_H_eq_coroot a ϑ ha α (φ α) (hφ α) (he α) (hτ α)]
  have hfe : ⁅f, e⁆ = -(h : L) := by rw [← lie_skew, hef]
  have hu₀ : u₀ ∈ rootSpace a (P.root j₀ : a → ℝ) := hE j₀
  have hr₁ : P.root j₁ = P.root α + P.root j₀ := shortAddLongRoot_eq P
  have hr₂ : P.root j₂ = P.root α + P.root j₁ := by
    have h : P.root j₂ = (2 : ℝ) • P.root α + P.root j₀ := twoShortAddLongRoot_eq P
    rw [h, hr₁]
    module
  have hr₃ : P.root j₃ = P.root α + P.root j₂ := by
    have h : P.root j₃ = (3 : ℝ) • P.root α + P.root j₀ := threeShortAddLongRoot_eq P
    rw [h, hr₂, hr₁]
    module
  have hu₁ : u₁ ∈ rootSpace a (P.root j₁ : a → ℝ) := by
    rw [hr₁]
    exact lie_mem_genWeightSpace_of_mem_genWeightSpace (hE α) hu₀
  have hu₂ : u₂ ∈ rootSpace a (P.root j₂ : a → ℝ) := by
    rw [hr₂]
    exact (rootSpace a _).smul_mem _
      (lie_mem_genWeightSpace_of_mem_genWeightSpace (hE α) hu₁)
  have hu₃ : u₃ ∈ rootSpace a (P.root j₃ : a → ℝ) := by
    rw [hr₃]
    exact (rootSpace a _).smul_mem _
      (lie_mem_genWeightSpace_of_mem_genWeightSpace (hE α) hu₂)
  have hh : P.root α h = 2 := P.pairing_same α
  have hw₀ : P.root j₀ h = -3 := pairing_long_short P
  have hw₁ : P.root j₁ h = -1 := by rw [hr₁]; norm_num [hh, hw₀]
  have hw₂ : P.root j₂ h = 1 := by rw [hr₂]; norm_num [hh, hw₁]
  have hw₃ : P.root j₃ h = 3 := by rw [hr₃]; norm_num [hh, hw₂]
  have hf₀ : ⁅f, u₀⁆ = 0 := by
    apply rootSpace_eq_zero_of_coroot_value_five a α (χ := -P.root α + P.root j₀)
    · exact lie_mem_genWeightSpace_of_mem_genWeightSpace hf hu₀
    · left
      change (-P.root α + P.root j₀) h = -5
      rw [LinearMap.add_apply, LinearMap.neg_apply, hh, hw₀]
      norm_num
  have he₃ : ⁅e, u₃⁆ = 0 := by
    apply rootSpace_eq_zero_of_coroot_value_five a α (χ := P.root α + P.root j₃)
    · exact lie_mem_genWeightSpace_of_mem_genWeightSpace (hE α) hu₃
    · right
      change (P.root α + P.root j₃) h = 5
      rw [LinearMap.add_apply, hh, hw₃]
      norm_num
  have hw {j : a.root} {u : L} (hu : u ∈ rootSpace a (P.root j : a → ℝ)) :
      ⁅(h : L), u⁆ = P.root j h • u :=
    (Langlands.RootData.mem_lieRootSpace_iff a _ _).mp hu h
  have he₁ : ⁅e, u₁⁆ = (2 : ℝ) • u₂ := by
    dsimp only [u₂]
    rw [smul_smul]
    norm_num
  have he₂ : ⁅e, u₂⁆ = (3 : ℝ) • u₃ := by
    dsimp only [u₃]
    rw [smul_smul]
    norm_num
  have hf₁ : ⁅f, u₁⁆ = (3 : ℝ) • u₀ := by
    change ⁅f, ⁅e, u₀⁆⁆ = _
    rw [leibniz_lie, hfe, hf₀, lie_zero, add_zero, neg_lie, hw hu₀, hw₀, ← neg_smul]
    norm_num
  have hf₂ : ⁅f, u₂⁆ = (2 : ℝ) • u₁ := by
    change ⁅f, (1 / 2 : ℝ) • ⁅e, u₁⁆⁆ = _
    rw [lie_smul, leibniz_lie, hfe, hf₁, neg_lie, hw hu₁, hw₁, lie_smul]
    change (1 / 2 : ℝ) • (-((-1 : ℝ) • u₁) + (3 : ℝ) • u₁) = _
    module
  have hf₃ : ⁅f, u₃⁆ = u₂ := by
    change ⁅f, (1 / 3 : ℝ) • ⁅e, u₂⁆⁆ = _
    rw [lie_smul, leibniz_lie, hfe, hf₂, neg_lie, hw hu₂, hw₂, lie_smul, he₁]
    module
  have hne₀ : u₀ ≠ 0 := (sl2Hom_imageTriple _ (hφ j₀)).e_ne_zero
  have hne₁ : u₁ ≠ 0 := by
    intro he
    rw [he, lie_zero] at hf₁
    exact hne₀ ((smul_eq_zero.mp hf₁.symm).resolve_left (by norm_num))
  have hne₂ : u₂ ≠ 0 := by
    intro he
    rw [he, lie_zero] at hf₂
    exact hne₁ ((smul_eq_zero.mp hf₂.symm).resolve_left (by norm_num))
  have hne₃ : u₃ ≠ 0 := by
    intro he
    rw [he, lie_zero] at hf₃
    exact hne₂ hf₃.symm
  have hline (j : a.root) (u : L) (hu : u ∈ rootSpace a (P.root j : a → ℝ)) (hne : u ≠ 0) :
      ∃ c : ℝ, c ≠ 0 ∧ u = c • φ j sl2E := by
    let x : rootSpace a (P.root j : a → ℝ) := ⟨φ j sl2E, hE j⟩
    have hx : x ≠ 0 := by simpa [x] using (sl2Hom_imageTriple _ (hφ j)).e_ne_zero
    have hdim : Module.finrank ℝ (rootSpace a (P.root j : a → ℝ)) = 1 :=
      IsKilling.finrank_rootSpace_eq_one j.1 (LieSubalgebra.isNonZero_coe_root j)
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (K := ℝ) x hx).mp hdim ⟨u, hu⟩
    have hu' : c • φ j sl2E = u := congrArg Subtype.val hc
    refine ⟨c, ?_, hu'.symm⟩
    rintro rfl
    rw [zero_smul] at hu'
    exact hne hu'.symm
  let S : L →ₗ[ℝ] L := LinearMap.id + ϑ.toLinearMap
  have hS (j : a.root) : S (φ j sl2E) = normalizedRootGenerator (φ j) := by
    have hneg : ϑ (φ j sl2E) = -(φ j sl2F) := by
      simpa only [sl2NegativeTranspose_E, map_neg] using (hτ j sl2E).symm
    change φ j sl2E + ϑ (φ j sl2E) = _
    rw [hneg, normalizedRootGenerator_eq, sub_eq_add_neg]
  have hfix : ϑ Z = Z := by
    simpa only [sl2NegativeTranspose_compactGenerator, normalizedRootGenerator, Z] using
      (hτ α sl2CompactGenerator).symm
  have hT (u : L) : ⁅Z, S u⁆ = S (⁅e, u⁆ - ⁅f, u⁆) := by
    have heq : ⁅Z, u⁆ = ⁅e, u⁆ - ⁅f, u⁆ := by
      change ⁅normalizedRootGenerator (φ α), u⁆ = _
      rw [normalizedRootGenerator_eq, sub_lie]
    rw [← heq]
    change ⁅Z, u + ϑ u⁆ = ⁅Z, u⁆ + ϑ ⁅Z, u⁆
    rw [lie_add, ϑ.map_lie, hfix]
  obtain ⟨c₁, hc₁, h₁⟩ := hline j₁ u₁ hu₁ hne₁
  obtain ⟨c₂, hc₂, h₂⟩ := hline j₂ u₂ hu₂ hne₂
  obtain ⟨c₃, hc₃, h₃⟩ := hline j₃ u₃ hu₃ hne₃
  have hS₀ : S u₀ = normalizedRootGenerator (φ j₀) := hS j₀
  have hS₁ : S u₁ = c₁ • normalizedRootGenerator (φ j₁) := by rw [h₁, map_smul, hS]
  have hS₂ : S u₂ = c₂ • normalizedRootGenerator (φ j₂) := by rw [h₂, map_smul, hS]
  have hS₃ : S u₃ = c₃ • normalizedRootGenerator (φ j₃) := by rw [h₃, map_smul, hS]
  refine ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, ?_, ?_, ?_, ?_⟩
  · simpa only [hf₀, sub_zero, show ⁅e, u₀⁆ = u₁ from rfl, hS₀, hS₁] using hT u₀
  · simpa only [he₁, hf₁, map_sub, map_smul, hS₀, hS₁, hS₂] using hT u₁
  · simpa only [he₂, hf₂, map_sub, map_smul, hS₁, hS₂, hS₃] using hT u₂
  · simpa only [he₃, hf₃, zero_sub, map_neg, hS₂, hS₃] using hT u₃

end Langlands.RealCoveringGroups
