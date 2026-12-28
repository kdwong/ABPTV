import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedMatrixQuarterReflection
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.SemisimpleRootNormalization

/-! # The coroot reflection under a Lie homomorphism into an associative algebra -/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
/-- In any normed algebra realization, the quarter exponential of the
normalized compact generator intertwines the Cartan action with its
coroot reflection.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem cartan_root_hom_exp_quarter_intertwines
    {L A : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [IsKilling ℝ L] [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (ϑ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ X : a, ϑ (X : L) = -(X : L))
    (α : a.root) (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L) (hφ : φ ≠ 0)
    (he : φ sl2E ∈ weightSpace L (α.1 : a → ℝ))
    (hτ : ∀ X, φ (sl2NegativeTranspose X) = ϑ (φ X))
    (D : L →ₗ⁅ℝ⁆ A) (X : a) :
    let P := IsKilling.rootSystem a
    let g := NormedSpace.exp (D ((Real.pi / 2) • normalizedRootGenerator φ))
    g * D X = D (P.coreflection α X : a) * g := by
  let P := IsKilling.rootSystem a
  let H := D (φ sl2H)
  let E := D (φ sl2E)
  let F := D (φ sl2F)
  let Z := D (normalizedRootGenerator φ)
  let t : ℝ := Real.pi / 2
  have ht := sl2Hom_imageTriple φ hφ
  have hEF : ⁅E, F⁆ = H := by
    change ⁅D (φ sl2E), D (φ sl2F)⁆ = D (φ sl2H)
    rw [← D.map_lie, ht.lie_e_f]
  have hHE : ⁅H, E⁆ = (2 : ℝ) • E := by
    change ⁅D (φ sl2H), D (φ sl2E)⁆ = (2 : ℝ) • D (φ sl2E)
    rw [← D.map_lie, ht.lie_h_e_smul ℝ, map_smul]
  have hHF : ⁅H, F⁆ = (-2 : ℝ) • F := by
    change ⁅D (φ sl2H), D (φ sl2F)⁆ = (-2 : ℝ) • D (φ sl2F)
    rw [← D.map_lie, ht.lie_h_f_nsmul, map_neg, map_nsmul]
    simp only [neg_smul, two_smul]
  have hxe : ⁅D X, E⁆ = α.1 X • E := by
    have h : ⁅(X : L), φ sl2E⁆ = α.1 X • φ sl2E := (mem_weightSpace _ _).mp he X
    change ⁅D X, D (φ sl2E)⁆ = α.1 X • D (φ sl2E)
    rw [← D.map_lie, h, map_smul]
  have hxf : ⁅D X, F⁆ = (-α.1 X) • F := by
    have hf := cartan_root_hom_F_mem_rootSpace a ϑ ha α φ he hτ
    have h : ⁅(X : L), φ sl2F⁆ = (-α.1 X) • φ sl2F :=
      IsKilling.lie_eq_smul_of_mem_rootSpace hf X
    change ⁅D X, D (φ sl2F)⁆ = (-α.1 X) • D (φ sl2F)
    rw [← D.map_lie, h, map_smul]
  have hc : φ sl2H = ((P.coroot α : a) : L) :=
    cartan_root_hom_H_eq_coroot a ϑ ha α φ hφ he hτ
  have hcore : D (P.coreflection α X : a) = D X - α.1 X • H := by
    rw [P.coreflection_apply]
    change D ((X : L) - α.1 X • ((P.coroot α : a) : L)) = _
    rw [map_sub, map_smul, ← hc]
  have hZ : Z = E - F := by
    dsimp [Z, E, F]
    rw [normalizedRootGenerator_eq, map_sub]
  have hq : NormedSpace.exp (t • Z) * D X * NormedSpace.exp (-(t • Z)) =
      D (P.coreflection α X : a) := by
    rw [hZ, hcore, ← neg_smul]
    exact exp_quarter_conj_eq_of_sl2 H E F (D X) (α.1 X) hEF hHE hHF hxe hxf
  have hinv : NormedSpace.exp (-(t • Z)) * NormedSpace.exp (t • Z) = 1 := by
    let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
    rw [← NormedSpace.exp_add_of_commute (Commute.refl (t • Z)).neg_left,
      neg_add_cancel, NormedSpace.exp_zero]
  change NormedSpace.exp (D (t • normalizedRootGenerator φ)) * D X =
    D (P.coreflection α X : a) * NormedSpace.exp (D (t • normalizedRootGenerator φ))
  rw [map_smul, ← hq, mul_assoc (NormedSpace.exp (t • Z) * D X), hinv, mul_one]

end Langlands.RealCoveringGroups
