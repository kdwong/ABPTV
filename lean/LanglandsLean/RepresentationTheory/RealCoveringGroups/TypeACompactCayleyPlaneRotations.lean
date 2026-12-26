import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACofactorRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACofactorCartanInvolution
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeADiagonalRootCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAConsecutivePairing
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootRotationSign
import LanglandsLean.RepresentationTheory.RealCoveringGroups.MatrixGroupLieDifferential

/-! # The standard plane rotations in the compact special linear subgroup -/

noncomputable section

namespace Langlands.RealCoveringGroups

section

open Matrix LieAlgebra LieModule
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialLinearCofactor SpecialOrthogonalCayley

variable {J : Type*} [Fintype J] [DecidableEq J]

local notation "M" => Matrix J J ℝ
local notation "SL" => Matrix.SpecialLinearGroup J ℝ
local notation "S" => specialLinearCofactorSpace
local notation "Iₗ" j => 𝓘(ℝ, ↥(S j))
local notation "𝔤" j => GroupLieAlgebra (Iₗ j) SL

local instance typeANormalizedFinite (j : J) : FiniteDimensional ℝ (𝔤 j) := by
  change FiniteDimensional ℝ ↥(S j)
  infer_instance

set_option backward.isDefEq.respectTransparency false in
local instance typeANormalizedComplete (j : J) : CompleteSpace ↥(S j) :=
  FiniteDimensional.complete ℝ _

omit [Fintype J] in
private theorem plane_block_single {β : Type*} (e : (Fin 2 ⊕ β) ≃ J) (a b : Fin 2) (c : ℝ) :
    (Matrix.fromBlocks (Matrix.single a b c) 0 0 (0 : Matrix β β ℝ)).submatrix e.symm e.symm =
      Matrix.single (e (.inl a)) (e (.inl b)) c := by
  ext r s
  obtain ⟨r, rfl⟩ := e.surjective r
  obtain ⟨s, rfl⟩ := e.surjective s
  rcases r with r | r <;> rcases s with s | s <;>
    simp [Matrix.submatrix_apply, Matrix.single_apply, e.injective.eq_iff]

omit [Fintype J] [DecidableEq J] in
private theorem plane_block_sub {β : Type*} (e : (Fin 2 ⊕ β) ≃ J) (X Y : Matrix (Fin 2) (Fin 2) ℝ) :
    (Matrix.fromBlocks (X - Y) 0 0 (0 : Matrix β β ℝ)).submatrix e.symm e.symm =
      (Matrix.fromBlocks X 0 0 (0 : Matrix β β ℝ)).submatrix e.symm e.symm -
      (Matrix.fromBlocks Y 0 0 (0 : Matrix β β ℝ)).submatrix e.symm e.symm := by
  ext r s
  obtain ⟨r, rfl⟩ := e.surjective r
  obtain ⟨s, rfl⟩ := e.surjective s
  rcases r with r | r <;> rcases s with s | s <;> simp [Matrix.submatrix_apply, Matrix.sub_apply]

omit [Fintype J] in
private theorem plane_block_compact {β : Type*} (e : (Fin 2 ⊕ β) ≃ J) :
    (Matrix.fromBlocks sl2CompactGenerator.val 0 0 (0 : Matrix β β ℝ)).submatrix e.symm e.symm =
      Matrix.single (e (.inl 0)) (e (.inl 1)) 1 - Matrix.single (e (.inl 1)) (e (.inl 0)) 1 := by
  change (Matrix.fromBlocks (Matrix.single 0 1 1 - Matrix.single 1 0 1)
    0 0 (0 : Matrix β β ℝ)).submatrix e.symm e.symm = _
  rw [plane_block_sub, plane_block_single, plane_block_single]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The canonical plane rotation is the matrix exponential of
$E_{pq}-E_{qp}$ in its ordered plane.

Blueprint: unitary_shimura.type_a_compact_plane_rotation
-/
theorem typeACofactor_planeRotation_matrixExp
    {β : Type*} [Fintype β] [DecidableEq β] (j : J) (e : (Fin 2 ⊕ β) ≃ J) (t : ℝ) :
    ((specialOrthogonalToSpecialLinear J (typeACompactPlaneRotation e t)) : M) =
      NormedSpace.exp (t • (Matrix.single (e (.inl 0)) (e (.inl 1)) (1 : ℝ) -
        Matrix.single (e (.inl 1)) (e (.inl 0)) 1) : M) := by
  let : CompleteSpace M := FiniteDimensional.complete ℝ _
  let Iₘ := 𝓘(ℝ, M)
  let q : SL →* Mˣ := Matrix.SpecialLinearGroup.toGL
  have hq : ContMDiff (Iₗ j) Iₘ ∞ q :=
    ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val (contMDiff_specialLinearCofactor_val j)
  obtain ⟨D, hD, hFamily⟩ := exists_typeACofactorRankOneMatrixFamily (β := β) j
  obtain ⟨φ, hBlock, hrot⟩ := hFamily e
  let η (s : ℝ) := specialOrthogonalToSpecialLinear J (typeACompactPlaneRotation e s)
  let i := specialOrthogonalToSpecialLinear J
  have hi := contMDiff_specialOrthogonalToSpecialLinear_cofactor j
  have hη : ContMDiff 𝓘(ℝ, ℝ) (Iₗ j) ∞ η := hi.comp hrot.1
  have hη₀ : η 0 = 1 := (congrArg i hrot.2.1).trans (map_one i)
  have hηadd (s u : ℝ) : η (s + u) = η s * η u :=
    (congrArg i (hrot.2.2.1 s u)).trans (map_mul i _ _)
  have hηexp := oneParameter_eq_lieGroupExp hη hη₀ hηadd t
  change η t = lieGroupExp (I := Iₗ j)
    (t • mfderiv 𝓘(ℝ, ℝ) (Iₗ j) (fun s ↦
      specialOrthogonalToSpecialLinear J (typeACompactPlaneRotation e s)) 0 1) at hηexp
  rw [hrot.2.2.2] at hηexp
  change (q (η t) : M) = _
  rw [hηexp, lieGroupExp_naturality q hq, units_val_lieGroupExp]
  apply congrArg NormedSpace.exp
  have hdiff (X : 𝔤 j) : matrixGroupLieDifferential q hq X = (D X : M) := by
    rw [matrixGroupLieDifferential_apply]
    change mfderiv (Iₗ j) Iₘ (fun g : SL ↦ g.val) (1 : SL) (show S j from X) = _
    rw [mfderiv_specialLinearCofactor_val_one_apply, hD]
  change matrixGroupLieDifferential q hq (t • normalizedRootGenerator φ) = _
  rw [hdiff, map_smul]
  change t • (D (φ sl2CompactGenerator) : M) = _
  rw [hBlock, plane_block_compact]

end

open Matrix LieAlgebra
open scoped ContDiff Manifold Matrix.Norms.Operator

open scoped SpecialLinearCofactor TypeACompactCayley SpecialOrthogonalCayley

attribute [local instance] LieRing.ofAssociativeRing

variable {J β : Type*} [Fintype J] [DecidableEq J] [Fintype β] [DecidableEq β]

local notation "M" => Matrix J J ℝ
local notation "SL" => Matrix.SpecialLinearGroup J ℝ
local notation "K" => specialLinearOrthogonalSubgroup J
set_option quotPrecheck false in
local notation "Iₗ" j:arg => 𝓘(ℝ, ↥(specialLinearCofactorSpace j))
set_option quotPrecheck false in
local notation "Iₖ" => 𝓘(ℝ, ↥(LieAlgebra.Orthogonal.so J ℝ).toSubmodule)
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ × ℝ)
local notation "compactEquiv" => (specialOrthogonalEquivSpecialLinearOrthogonalSubgroup (ι := J))

set_option backward.isDefEq.respectTransparency false in
/-- The canonical plane rotation in the compact subgroup of the
special linear group has the rank-one block differential.

Blueprint: unitary_shimura.type_a_original_cartan
-/
theorem exists_typeACompactCayleyPlaneRotation_from_differential
    (j : J) (e : (Fin 2 ⊕ β) ≃ J) :
    ∃ φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra (Iₗ j) SL,
      (∀ X : GroupLieAlgebra I₂ (RealCoveringGroup.RealSL 2),
        mfderiv I₂ (Iₗ j) (typeASpecialLinearPlaneInclusion e) 1 X = φ (sl2TangentLieEquiv X)) ∧
      IsNormalizedRootRotation (IG := Iₗ j) (IK := Iₖ) (K).subtype φ
        (compactEquiv ∘ typeACompactPlaneRotation e) := by
  obtain ⟨φ, hφ, hrot⟩ := exists_typeACofactorPlaneRotation_from_differential j e
  refine ⟨φ, hφ, contMDiff_specialOrthogonal_to_typeACompactCayley.comp hrot.1,
    (congrArg compactEquiv hrot.2.1).trans (map_one compactEquiv), ?_, ?_⟩
  · intro s t
    exact (congrArg compactEquiv (hrot.2.2.1 s t)).trans (map_mul compactEquiv _ _)
  · exact hrot.2.2.2

set_option backward.isDefEq.respectTransparency false in
/-- An exponential curve with one of the two signed coordinate
generators is the canonical compact rotation with the corresponding
parameter orientation.

Blueprint: unitary_shimura.type_a_original_cartan
-/
theorem typeACompactCayleyRotation_eq_or_reverse_of_matrixExp
    (j : J) (e : (Fin 2 ⊕ β) ≃ J) (η : ℝ → K)
    (c : ℝ) (hc : c = 1 ∨ c = -1)
    (hη : ∀ t, (η t).val.val =
      NormedSpace.exp (t • c • (Matrix.single (e (.inl 0)) (e (.inl 1)) (1 : ℝ) -
        Matrix.single (e (.inl 1)) (e (.inl 0)) 1) : M)) :
    η = (compactEquiv ∘ typeACompactPlaneRotation e) ∨
      η = (fun t ↦ compactEquiv (typeACompactPlaneRotation e (-t))) := by
  rcases hc with rfl | rfl
  · left
    funext t
    apply Subtype.ext
    apply Subtype.ext
    change (η t).val.val = (specialOrthogonalToSpecialLinear J
      (typeACompactPlaneRotation e t)).val
    exact (hη t).trans (by simpa only [one_smul] using
      (typeACofactor_planeRotation_matrixExp j e t).symm)
  · right
    funext t
    apply Subtype.ext
    apply Subtype.ext
    change (η t).val.val = (specialOrthogonalToSpecialLinear J
      (typeACompactPlaneRotation e (-t))).val
    exact (hη t).trans (by simpa only [neg_smul, one_smul, smul_neg] using
      (typeACofactor_planeRotation_matrixExp j e (-t)).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Either parameter orientation gives the same coordinate
transposition as the standard quarter turn.

Blueprint: unitary_shimura.type_a_original_cartan
-/
theorem exists_typeACompactNormalizer_signedQuarter
    (e : (Fin 2 ⊕ β) ≃ J) (η : ℝ → K)
    (hη : η = (compactEquiv ∘ typeACompactPlaneRotation e) ∨
      η = (fun t ↦ compactEquiv (typeACompactPlaneRotation e (-t)))) :
    let A := specialLinearDiagonalCartan J
    ∃ g : ↥(K ⊓ Subgroup.normalizer (A : Set SL)),
      g.val = (η (Real.pi / 2)).val ∧
      typeACompactNormalizerPermutation g = Equiv.swap (e (.inl 0)) (e (.inl 1)) := by
  obtain ⟨g, hg, hperm⟩ := exists_typeACompactNormalizer_quarter e
  rcases hη with hη | hη
  · rw [hη]
    exact ⟨g, hg, hperm⟩
  · rw [hη]
    refine ⟨g⁻¹, ?_, ?_⟩
    · let t : ℝ := Real.pi / 2
      have hn : typeACompactPlaneRotation e (-t) = (typeACompactPlaneRotation e t)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← typeACompactPlaneRotation_add, neg_add_cancel, typeACompactPlaneRotation_zero]
      change g.val⁻¹ = specialOrthogonalToSpecialLinear J (typeACompactPlaneRotation e (-t))
      rw [hg, hn, map_inv]
    · rw [map_inv, hperm, Equiv.swap_inv]

end Langlands.RealCoveringGroups
