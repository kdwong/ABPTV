import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootSubspaceCompactAdjoint

/-!
# Detection of roots by a self-centralizing maximal-length family

Home node: `unitary_shimura.self_centralizing_root_detection`.
-/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [IsKilling ℝ L] (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Every root is nonorthogonal to a member of a maximal-length root family whose
compact generators span their centralizer in the fixed Lie algebra.

Blueprint: unitary_shimura.self_centralizing_root_detection
-/
theorem exists_nonorthogonal_member_of_selfCentralizing_maximal_family
    (ϑ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ h : a, ϑ (h : L) = -(h : L))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ j, φ j ≠ 0)
    (he : ∀ j : a.root, φ j sl2E ∈ weightSpace L (j.1 : a → ℝ))
    (hτ : ∀ j X, φ j (sl2NegativeTranspose X) = ϑ (φ j X))
    (S : Finset a.root)
    (hmax : ∀ j ∈ S, ∀ δ, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength δ ≤
      ((IsKilling.rootSystem a).posRootForm ℤ).rootLength j)
    (hcent : ∀ X : fixedLieSubalgebra ϑ,
      (∀ j ∈ S, ⁅normalizedRootGenerator (φ j), (X : L)⁆ = 0) →
        (X : L) ∈ Submodule.span ℝ
          ((fun j ↦ normalizedRootGenerator (φ j)) '' (↑S : Set a.root))) :
    ∀ ξ : a.root, ∃ j ∈ S, (IsKilling.rootSystem a).pairing ξ j ≠ 0 := by
  classical
  intro ξ
  by_contra hn
  push Not at hn
  let P := IsKilling.rootSystem a
  let Z (j : a.root) := normalizedRootGenerator (φ j)
  have hso (j : a.root) (hj : j ∈ S) : P.IsStronglyOrthogonal j ξ :=
    isStronglyOrthogonal_of_rootLength_max_in_addSubgroup a (P.posRootForm ℤ) ⊤ j ξ
      (fun δ _ ↦ hmax j hj δ) (by trivial) (by trivial) (hn j hj)
  have hcomm (j : a.root) (hj : j ∈ S) : ⁅Z j, Z ξ⁆ = 0 :=
    (normalizedRootGenerator_lie_eq_zero_of_stronglyOrthogonal a ϑ ha j ξ (hso j hj)
      (φ j) (φ ξ) (hφ ξ) (he j) (he ξ) (hτ j) (hτ ξ)).1
  have hfix : ϑ (Z ξ) = Z ξ := by
    simpa only [Z, normalizedRootGenerator, sl2NegativeTranspose_compactGenerator]
      using (hτ ξ sl2CompactGenerator).symm
  have hZspan : Z ξ ∈ Submodule.span ℝ (Z '' (↑S : Set a.root)) :=
    hcent ⟨Z ξ, by simpa only [mem_fixedLieSubalgebra] using hfix⟩ hcomm
  have hker : Submodule.span ℝ (Z '' (↑S : Set a.root)) ≤
      (LieAlgebra.ad ℝ L (φ ξ sl2H)).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    have h := (normalizedRootGenerator_lie_eq_zero_of_stronglyOrthogonal
      a ϑ ha j ξ (hso j hj) (φ j) (φ ξ) (hφ ξ)
        (he j) (he ξ) (hτ j) (hτ ξ)).2
    change ⁅φ ξ sl2H, Z j⁆ = 0
    rw [← lie_skew, h, neg_zero]
  have hHZ : ⁅φ ξ sl2H, Z ξ⁆ = 0 := hker hZspan
  have ht := sl2Hom_imageTriple (φ ξ) (hφ ξ)
  have hHHZ : ⁅φ ξ sl2H, ⁅φ ξ sl2H, Z ξ⁆⁆ = (4 : ℝ) • Z ξ := by
    dsimp only [Z]
    rw [normalizedRootGenerator_eq, lie_sub, ht.lie_h_e_smul ℝ,
      ht.lie_lie_smul_f ℝ, lie_sub, lie_neg, lie_smul, lie_smul,
      ht.lie_h_e_smul ℝ, ht.lie_lie_smul_f ℝ]
    module
  rw [hHZ, lie_zero] at hHHZ
  exact normalizedRootGenerator_ne_zero (φ ξ) (hφ ξ)
    ((smul_eq_zero.mp hHHZ.symm).resolve_left (by norm_num))

end Langlands.RealCoveringGroups
