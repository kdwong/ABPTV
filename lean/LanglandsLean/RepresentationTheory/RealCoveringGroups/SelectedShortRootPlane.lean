import LanglandsLean.AlgebraicGroups.RootData.LongRootFamily
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SelfCentralizingRootDetection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ShortRootRankTwo

/-!
# A short-root plane in a prescribed self-centralizing maximal-length family

Home node: `unitary_shimura.selected_short_root_plane`.
-/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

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
