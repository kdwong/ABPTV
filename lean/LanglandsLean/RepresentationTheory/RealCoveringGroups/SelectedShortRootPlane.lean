import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootSubspaceCompactAdjoint
import LanglandsLean.AlgebraicGroups.RootData.LongRootFamily
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ShortRootRankTwo

/-!
# A short-root plane in a prescribed self-centralizing maximal-length family

Home node: `unitary_shimura.selected_short_root_plane`.
-/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

section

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

end

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [IsKilling ℝ L] (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The prescribed self-centralizing family contains the two long ends of a short-root
plane whose two short directions have the same length as the given strictly short root.

Blueprint: unitary_shimura.selected_short_root_plane
-/
theorem exists_short_string_in_selfCentralizing_maximal_family
    [(IsKilling.rootSystem a).IsNotG2]
    (ϑ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ h : a, ϑ (h : L) = -(h : L))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ j, φ j ≠ 0)
    (he : ∀ j : a.root, φ j sl2E ∈ weightSpace L (j.1 : a → ℝ))
    (hτ : ∀ j X, φ j (sl2NegativeTranspose X) = ϑ (φ j X))
    (S : Finset a.root) (hS : (↑S : Set a.root).Pairwise
      (IsKilling.rootSystem a).IsStronglyOrthogonal)
    (hmax : ∀ j ∈ S, ∀ δ, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength δ ≤
      ((IsKilling.rootSystem a).posRootForm ℤ).rootLength j)
    (hcent : ∀ X : fixedLieSubalgebra ϑ,
      (∀ j ∈ S, ⁅normalizedRootGenerator (φ j), (X : L)⁆ = 0) →
        (X : L) ∈ Submodule.span ℝ
          ((fun j ↦ normalizedRootGenerator (φ j)) '' (↑S : Set a.root)))
    (ξ : a.root)
    (hshort : ∃ η : a.root, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength ξ <
      ((IsKilling.rootSystem a).posRootForm ℤ).rootLength η) :
    let P := IsKilling.rootSystem a
    let B := P.posRootForm ℤ
    ∃ α γ u : a.root, u ∈ S ∧ ∃ v ∈ S, u ≠ v ∧
      B.rootLength α = B.rootLength ξ ∧ B.rootLength γ = B.rootLength ξ ∧
      P.root u = P.root γ + P.root α ∧ P.root v = -P.root γ + P.root α ∧
      P.pairing u γ = 2 ∧ P.pairing v γ = -2 ∧
      P.pairing u α = 2 ∧ P.pairing v α = 2 ∧
      P.pairing α u = 1 ∧ P.pairing α v = 1 := by
  classical
  intro P B
  obtain ⟨η, hη⟩ := hshort
  have hdouble (j : a.root) (hj : j ∈ S) : B.rootLength j = 2 * B.rootLength ξ :=
    rootLength_eq_two_mul_of_lt_of_isNotG2 P B ξ j (hη.trans_le (hmax j hj η))
  have horth (i : a.root) (hi : i ∈ S) (j : a.root) (hj : j ∈ S) (hij : i ≠ j) :
      P.pairing i j = 0 := by
    obtain ⟨hne, hnopp, hadd, hsub⟩ := hS hi hj hij
    exact P.pairing_eq_zero_of_add_notMem_of_sub_notMem hne hnopp hadd hsub
  have hnoorth := exists_nonorthogonal_member_of_selfCentralizing_maximal_family
    a ϑ ha φ hφ he hτ S hmax hcent
  obtain ⟨u, hu, v, hv, huv, r, s, hr, hs, hroot⟩ :=
    Langlands.RootData.exists_signed_half_sum_in_orthogonal_family P S
      (fun _ hi _ hj hij ↦ horth _ hi _ hj hij) hnoorth ξ hdouble
  have hξroot : P.root ξ = (r / 2) • P.root u + (s / 2) • P.root v := by
    calc
      P.root ξ = (2⁻¹ : ℝ) • ((2 : ℝ) • P.root ξ) := by module
      _ = (2⁻¹ : ℝ) • (r • P.root u + s • P.root v) :=
        congrArg (fun x ↦ (2⁻¹ : ℝ) • x) hroot
      _ = (r / 2) • P.root u + (s / 2) • P.root v := by module
  obtain ⟨α, hsum, hαlen⟩ := exists_root_half_sum_of_signed_half_sum P B ξ u v
    (horth u hu v hv huv) (horth v hv u hu huv.symm) r s hr hs hξroot
  have huLen : B.rootLength u = 2 * B.rootLength α := by rw [hαlen]; exact hdouble u hu
  have hvLen : B.rootLength v = 2 * B.rootLength α := by rw [hαlen]; exact hdouble v hv
  obtain ⟨γ, hγlen, huRoot, hvRoot, huγ, hvγ, huα, hvα, hαu, hαv⟩ :=
    exists_short_string_of_half_sum_orthogonal_long_roots a B α u v huLen hvLen
      (horth u hu v hv huv) hsum
  exact ⟨α, γ, u, hu, v, hv, huv, hαlen, hγlen.trans hαlen,
    huRoot, hvRoot, huγ, hvγ, huα, hvα, hαu, hαv⟩

end Langlands.RealCoveringGroups
