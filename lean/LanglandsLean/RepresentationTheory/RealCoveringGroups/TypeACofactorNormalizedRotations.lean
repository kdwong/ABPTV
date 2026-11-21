import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACofactorRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACofactorCartanInvolution
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeADiagonalRootCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAConsecutivePairing
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootRotationSign
import LanglandsLean.RepresentationTheory.RealCoveringGroups.MatrixGroupLieDifferential

/-! # Normalized compact root rotations of the real special linear group -/

noncomputable section

open Matrix LieAlgebra LieModule
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialLinearCofactor SpecialOrthogonalCayley

variable {J : Type*} [Fintype J] [DecidableEq J]

local notation "M" => Matrix J J ℝ
local notation "SL" => Matrix.SpecialLinearGroup J ℝ
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ
local notation "L" => SpecialLinear.sl J ℝ
local notation "L₂" => SpecialLinear.sl (Fin 2) ℝ
local notation "S" => specialLinearCofactorSpace
local notation "Iₗ" j => 𝓘(ℝ, ↥(S j))
local notation "Aₖ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₖ" => 𝓘(ℝ, ↥Aₖ)
local notation "𝔤" j => GroupLieAlgebra (Iₗ j) SL

local instance typeANormalizedRegularity (j : J) : LieGroup (Iₗ j) (minSmoothness ℝ 3) SL :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)

local instance typeANormalizedFinite (j : J) : FiniteDimensional ℝ (𝔤 j) := by
  change FiniteDimensional ℝ ↥(S j)
  infer_instance

set_option backward.isDefEq.respectTransparency false in
local instance typeANormalizedComplete (j : J) : CompleteSpace ↥(S j) :=
  FiniteDimensional.complete ℝ _

local instance typeANormalizedCartan {j : J} (D : (𝔤 j) ≃ₗ⁅ℝ⁆ L) :
    (typeADiagonalCartanIn D).IsCartanSubalgebra := typeADiagonalCartanIn_isCartan D

set_option backward.isDefEq.respectTransparency false in
private theorem normalizedGenerator_matrix_sign (j : J)
    (D : (𝔤 j) ≃ₗ⁅ℝ⁆ L)
    (hD : ∀ X : 𝔤 j, (D X : M) =
      ((show S j from X) : M) - ((show S j from X) : M).trace • Matrix.single j j 1)
    (φ : L₂ →ₗ⁅ℝ⁆ (𝔤 j)) (α : (typeADiagonalCartanIn D).root)
    (hφ : IsNormalizedRootHom (IG := Iₗ j) (IC := Iₖ) (typeADiagonalCartanIn D)
      (specialOrthogonalToSpecialLinear J) typeAInverseTranspose
      (contMDiff_typeAInverseTranspose j) (contMDiff_typeAInverseTranspose_symm j) α φ)
    (p q : J) (hpq : p ≠ q)
    (hα : ∀ H : typeADiagonalCartanIn D, α.1 H = (D H.val : M) p p - (D H.val : M) q q) :
    ∃ c : ℝ, (c = 1 ∨ c = -1) ∧
      (D (normalizedRootGenerator φ) : M) =
        c • (Matrix.single p q 1 - Matrix.single q p 1) := by
  let E : M := D (φ sl2E)
  let F : M := D (φ sl2F)
  let B : M := D (φ sl2H)
  have hF : F = Eᵀ := by
    have h := hφ.2.2.2.2.2 sl2E
    rw [sl2NegativeTranspose_E, map_neg, mulAutDifferential_apply] at h
    have he := congrArg (fun X : 𝔤 j ↦ (D X : M)) h
    rw [map_neg, typeACofactorInverseTranspose_mfderiv_matrix j D hD] at he
    exact neg_injective he
  have hE : E ≠ 0 := by
    intro h
    have hF0 : F = 0 := by rw [hF, h, Matrix.transpose_zero]
    have hZ : (D (normalizedRootGenerator φ) : M) = 0 := by
      rw [normalizedRootGenerator_eq, map_sub]
      change E - F = 0
      rw [h, hF0, sub_self]
    apply normalizedRootGenerator_ne_zero φ hφ.2.1
    apply D.injective
    apply Subtype.ext
    change (D (normalizedRootGenerator φ) : M) = (D 0 : M)
    rw [map_zero]
    exact hZ
  let H := typeADiagonalRootDirection D p q
  have hα2 : α.1 H = 2 := (hα H).trans (typeADiagonalRootDirection_difference D p q hpq)
  have hroot := (mem_weightSpace _ _).mp hφ.2.2.2.1 H
  change ⁅H.val, φ sl2E⁆ = α.1 H • φ sl2E at hroot
  rw [hα2] at hroot
  have hroot' := congrArg (fun X : 𝔤 j ↦ (D X : M)) hroot
  rw [D.map_lie, map_smul] at hroot'
  change (D H.val : M) * E - E * (D H.val : M) = (2 : ℝ) • E at hroot'
  rw [typeADiagonalRootDirection_matrix D p q] at hroot'
  have hEF := congrArg (fun X : L₂ ↦ (D (φ X) : M)) sl2_isSl2Triple.lie_e_f
  have hHE := congrArg (fun X : L₂ ↦ (D (φ X) : M)) (sl2_isSl2Triple.lie_h_e_smul (R := ℝ))
  simp only [φ.map_lie, D.map_lie] at hEF
  simp only [φ.map_lie, D.map_lie, map_smul] at hHE
  obtain ⟨c, hc, h⟩ := typeA_normalizedMatrixTriple_compactGenerator_sign p q hpq E F B hE hF
    hroot' hEF.symm hHE
  refine ⟨c, hc, ?_⟩
  rw [normalizedRootGenerator_eq, map_sub]
  exact h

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

set_option backward.isDefEq.respectTransparency false in
local instance typeANormalizedCompactComplete : CompleteSpace ↥Aₖ :=
  FiniteDimensional.complete ℝ _

local instance typeANormalizedSLT2 : T2Space SL :=
  (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := J) (R := ℝ)).isEmbedding.t2Space

local instance typeANormalizedInclusionFiniteKer : Finite (specialOrthogonalToSpecialLinear J).ker := by
  let : Subsingleton ↥(specialOrthogonalToSpecialLinear J).ker := by
    constructor
    intro x y
    apply Subtype.ext
    have he : specialOrthogonalToSpecialLinear J x.val = specialOrthogonalToSpecialLinear J y.val :=
      x.property.trans y.property.symm
    exact Subtype.ext (congrArg (fun g : SL ↦ g.val) he)
  exact Finite.of_subsingleton

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- Every normalized compact root rotation is the corresponding matrix plane rotation or its reversal.

Blueprint: unitary_shimura.type_a_compact_plane_rotation
-/
theorem typeACofactor_normalizedRotation_eq_or_reverse (j : J)
    (D : (𝔤 j) ≃ₗ⁅ℝ⁆ L)
    (hD : ∀ X : 𝔤 j, (D X : M) =
      ((show S j from X) : M) - ((show S j from X) : M).trace • Matrix.single j j 1)
    (α : (typeADiagonalCartanIn D).root) (φ : L₂ →ₗ⁅ℝ⁆ (𝔤 j))
    (hφ : IsNormalizedRootHom (IG := Iₗ j) (IC := Iₖ) (typeADiagonalCartanIn D)
      (specialOrthogonalToSpecialLinear J) typeAInverseTranspose
      (contMDiff_typeAInverseTranspose j) (contMDiff_typeAInverseTranspose_symm j) α φ)
    (γ : ℝ → SO)
    (hγ : IsNormalizedRootRotation (IG := Iₗ j) (IK := Iₖ) (specialOrthogonalToSpecialLinear J) φ γ) :
    ∃ e : (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J,
      γ = typeACompactPlaneRotation e ∨ γ = fun t ↦ typeACompactPlaneRotation e (-t) := by
  obtain ⟨p, q, hpq, hα⟩ := typeADiagonalCartanIn_root_coordinates D α
  obtain ⟨e, he₀, he₁⟩ := exists_typeA_planeIndexEquiv p q hpq
  obtain ⟨ψ, hdf, hψ⟩ := exists_typeACofactorPlaneRotation_from_differential j e
  have hb := typeACofactorPlaneDifferential_matrix j e D hD ψ hdf sl2CompactGenerator
  rw [plane_block_compact, he₀, he₁] at hb
  change (D (normalizedRootGenerator ψ) : M) = _ at hb
  obtain ⟨c, hs, hc⟩ := normalizedGenerator_matrix_sign j D hD φ α hφ p q hpq hα
  refine ⟨e, hψ.eq_or_reverse_of_generator_eq_or_eq_neg hγ
    (contMDiff_specialOrthogonalToSpecialLinear_cofactor j) ?_⟩
  rcases hs with rfl | rfl
  · left
    apply D.injective
    apply Subtype.ext
    change (D (normalizedRootGenerator φ) : M) = (D (normalizedRootGenerator ψ) : M)
    simpa only [one_smul] using hc.trans (congrArg (fun A : M ↦ (1 : ℝ) • A) hb.symm)
  · right
    apply D.injective
    apply Subtype.ext
    change (D (normalizedRootGenerator φ) : M) = (D (-normalizedRootGenerator ψ) : M)
    rw [map_neg]
    change (D (normalizedRootGenerator φ) : M) = -(D (normalizedRootGenerator ψ) : M)
    simpa only [neg_one_smul] using hc.trans (congrArg (fun A : M ↦ (-1 : ℝ) • A) hb.symm)

omit [Fintype J] in
private theorem plane_block_H {β : Type*} (e : (Fin 2 ⊕ β) ≃ J) :
    (Matrix.fromBlocks sl2H.val 0 0 (0 : Matrix β β ℝ)).submatrix e.symm e.symm =
      Matrix.single (e (.inl 0)) (e (.inl 0)) 1 - Matrix.single (e (.inl 1)) (e (.inl 1)) 1 := by
  change (Matrix.fromBlocks (Matrix.single 0 0 1 - Matrix.single 1 1 1)
    0 0 (0 : Matrix β β ℝ)).submatrix e.symm e.symm = _
  rw [plane_block_sub, plane_block_single, plane_block_single]

omit [Fintype J] [DecidableEq J] in
private theorem plane_block_negTranspose {β : Type*} (e : (Fin 2 ⊕ β) ≃ J) (Y : L₂) :
    (Matrix.fromBlocks (sl2NegativeTranspose Y).val 0 0 (0 : Matrix β β ℝ)).submatrix e.symm e.symm =
      -((Matrix.fromBlocks Y.val 0 0 (0 : Matrix β β ℝ)).submatrix e.symm e.symm)ᵀ := by
  ext r s
  obtain ⟨r, rfl⟩ := e.surjective r
  obtain ⟨s, rfl⟩ := e.surjective s
  change ((Matrix.fromBlocks (-Y.valᵀ) 0 0 (0 : Matrix β β ℝ)).submatrix e.symm e.symm) (e r) (e s) = _
  rcases r with r | r <;> rcases s with s | s <;>
    simp [Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.neg_apply]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
/-- For a specified oriented coordinate plane, the differential of
its rank-one block inclusion gives the normalized root homomorphism
when that plane represents the root in diagonal coordinates. -/
theorem exists_typeACofactor_normalizedRootHom_on_plane (j : J)
    (D : (𝔤 j) ≃ₗ⁅ℝ⁆ L)
    (hD : ∀ X : 𝔤 j, (D X : M) =
      ((show S j from X) : M) - ((show S j from X) : M).trace • Matrix.single j j 1)
    (α : (typeADiagonalCartanIn D).root)
    (e : (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J)
    (hα : ∀ X : typeADiagonalCartanIn D, α.1 X =
      (D X.val : M) (e (.inl 0)) (e (.inl 0)) - (D X.val : M) (e (.inl 1)) (e (.inl 1))) :
    ∃ φ : L₂ →ₗ⁅ℝ⁆ (𝔤 j),
      IsNormalizedRootHom (IG := Iₗ j) (IC := Iₖ) (typeADiagonalCartanIn D)
        (specialOrthogonalToSpecialLinear J) typeAInverseTranspose
        (contMDiff_typeAInverseTranspose j) (contMDiff_typeAInverseTranspose_symm j) α φ ∧
      IsNormalizedRootRotation (IG := Iₗ j) (IK := Iₖ) (specialOrthogonalToSpecialLinear J)
        φ (typeACompactPlaneRotation e) ∧
      ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Iₗ j) (typeASpecialLinearPlaneInclusion e) 1 X =
          φ (sl2TangentLieEquiv X) := by
  let p := e (.inl 0)
  let q := e (.inl 1)
  have hpq : p ≠ q := fun h ↦ (show (0 : Fin 2) ≠ 1 by decide) (Sum.inl.inj (e.injective h))
  obtain ⟨φ, hdf, hγ⟩ := exists_typeACofactorPlaneRotation_from_differential j e
  have hB := typeACofactorPlaneDifferential_matrix j e D hD φ hdf
  have hE : (D (φ sl2E) : M) = Matrix.single p q 1 := by
    refine (hB sl2E).trans ?_
    change (Matrix.fromBlocks (Matrix.single 0 1 1) 0 0
      (0 : Matrix (Fin (Fintype.card J - 2)) (Fin (Fintype.card J - 2)) ℝ)).submatrix e.symm e.symm = _
    rw [plane_block_single]
  have hNZ : φ ≠ 0 := by
    intro hz
    have h := congrArg (fun X : M ↦ X p q) hE
    simp [hz] at h
  have hH : φ sl2H ∈ typeADiagonalCartanIn D := by
    change (D (φ sl2H) : M).IsDiag
    rw [hB, plane_block_H, ← Matrix.diagonal_single, ← Matrix.diagonal_single]
    exact (Matrix.isDiag_diagonal _).sub (Matrix.isDiag_diagonal _)
  have hw : φ sl2E ∈ weightSpace (𝔤 j) (α.1 : typeADiagonalCartanIn D → ℝ) := by
    apply (mem_weightSpace _ _).mpr
    intro X
    apply D.injective
    apply Subtype.ext
    ext i k
    change (D ⁅X.val, φ sl2E⁆ : M) i k = (D (α.1 X • φ sl2E) : M) i k
    rw [typeADiagonalCartanIn_bracket_entry D X, map_smul]
    change ((D X.val : M) i i - (D X.val : M) k k) * (D (φ sl2E) : M) i k =
      α.1 X * (D (φ sl2E) : M) i k
    rw [hE, hα]
    by_cases h : p = i ∧ q = k
    · obtain ⟨rfl, rfl⟩ := h
      rfl
    · rw [Matrix.single_apply, if_neg h, mul_zero, mul_zero]
  have hi := contMDiff_specialOrthogonalToSpecialLinear_cofactor j
  have hτ (X : L₂) :
      φ (sl2NegativeTranspose X) = mulAutDifferential typeAInverseTranspose
        (contMDiff_typeAInverseTranspose j) (contMDiff_typeAInverseTranspose_symm j) (φ X) := by
    apply D.injective
    apply Subtype.ext
    change (D (φ (sl2NegativeTranspose X)) : M) =
      (D (mfderiv (Iₗ j) (Iₗ j) (typeAInverseTranspose (J := J)) 1 (φ X)) : M)
    exact (hB _).trans ((plane_block_negTranspose e X).trans
      ((congrArg (fun A : M ↦ -Aᵀ) (hB X).symm).trans
        (typeACofactorInverseTranspose_mfderiv_matrix j D hD (φ X)).symm))
  exact ⟨φ, ⟨hi, hNZ, hH, hw,
    ⟨rootCompactGenerator (I := Iₖ) (typeACompactPlaneRotation e) hγ.2.1,
      hγ.mfderiv_rootCompactGenerator hi⟩, hτ⟩, hγ, hdf⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every root of the diagonal Cartan admits a normalized block homomorphism and its matrix plane rotation.

Blueprint: unitary_shimura.type_a_compact_plane_rotation
-/
theorem exists_typeACofactor_normalizedRootHom_and_rotation (j : J)
    (D : (𝔤 j) ≃ₗ⁅ℝ⁆ L)
    (hD : ∀ X : 𝔤 j, (D X : M) =
      ((show S j from X) : M) - ((show S j from X) : M).trace • Matrix.single j j 1)
    (α : (typeADiagonalCartanIn D).root) :
    ∃ (e : (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J) (φ : L₂ →ₗ⁅ℝ⁆ (𝔤 j)),
      IsNormalizedRootHom (IG := Iₗ j) (IC := Iₖ) (typeADiagonalCartanIn D)
        (specialOrthogonalToSpecialLinear J) typeAInverseTranspose
        (contMDiff_typeAInverseTranspose j) (contMDiff_typeAInverseTranspose_symm j) α φ ∧
      IsNormalizedRootRotation (IG := Iₗ j) (IK := Iₖ) (specialOrthogonalToSpecialLinear J)
        φ (typeACompactPlaneRotation e) := by
  obtain ⟨p, q, hpq, hα⟩ := typeADiagonalCartanIn_root_coordinates D α
  obtain ⟨e, he₀, he₁⟩ := exists_typeA_planeIndexEquiv p q hpq
  obtain ⟨φ, hφ, hγ, _⟩ := exists_typeACofactor_normalizedRootHom_on_plane j D hD α e (by
    intro X
    rw [he₀, he₁]
    exact hα X)
  exact ⟨e, φ, hφ, hγ⟩

section Level

variable [LinearOrder J]

local notation "W[" k "]" => (⋀[ℂ]^k (J → ℂ))
local notation "V[" k "]" => (W[k] ⊗[ℂ] W[k])
local notation "O[" k "," x "]" => compactExteriorTensorOrbitSpan k x

local instance typeANormalizedCompactRegularity : LieGroup Iₖ (minSmoothness ℝ 3) ↥SO :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)

local instance typeANormalizedExteriorRealModule (k : ℕ) : Module ℝ V[k] :=
  Module.restrictScalars ℝ ℂ _
local instance typeANormalizedExteriorScalarTower (k : ℕ) : IsScalarTower ℝ ℂ V[k] :=
  IsScalarTower.restrictScalars ℝ ℂ _
local instance typeANormalizedOrbitAddCommGroup (k : ℕ) (x : V[k]) :
    AddCommGroup ↥(O[k,x]).toSubmodule := Module.addCommMonoidToAddCommGroup ℂ
local instance typeANormalizedOrbitRealModule (k : ℕ) (x : V[k]) :
    Module ℝ ↥(O[k,x]).toSubmodule := Module.restrictScalars ℝ ℂ _
local instance typeANormalizedOrbitScalarTower (k : ℕ) (x : V[k]) :
    IsScalarTower ℝ ℂ ↥(O[k,x]).toSubmodule := IsScalarTower.restrictScalars ℝ ℂ _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Every exterior tensor orbit span has level at most two for any normalized rotation family of the diagonal Cartan.

Blueprint: unitary_shimura.type_a_compact_plane_rotation
-/
theorem exists_smooth_level_two_typeAExteriorOrbit_normalized (j : J)
    (D : (𝔤 j) ≃ₗ⁅ℝ⁆ L)
    (hD : ∀ X : 𝔤 j, (D X : M) =
      ((show S j from X) : M) - ((show S j from X) : M).trace • Matrix.single j j 1)
    (φ : (typeADiagonalCartanIn D).root → L₂ →ₗ⁅ℝ⁆ (𝔤 j))
    (hφ : ∀ α, IsNormalizedRootHom (IG := Iₗ j) (IC := Iₖ) (typeADiagonalCartanIn D)
      (specialOrthogonalToSpecialLinear J) typeAInverseTranspose
      (contMDiff_typeAInverseTranspose j) (contMDiff_typeAInverseTranspose_symm j) α (φ α))
    (γ : (typeADiagonalCartanIn D).root → ℝ → SO)
    (hγ : ∀ α, IsNormalizedRootRotation (IG := Iₗ j) (IK := Iₖ)
      (specialOrthogonalToSpecialLinear J) (φ α) (γ α))
    (k : ℕ) (x : V[k]) (hV : Module.Finite ℂ V[k])
    (hO : Module.Finite ℂ ↥(O[k,x]).toSubmodule) :
    ∃ hsm : IsSmoothFiniteRepresentation (I := Iₖ) hO (O[k,x]).toRepresentation,
      HasRepresentationLevelAtMost hO _ hsm
        (fun α ↦ rootCompactGenerator (I := Iₖ) (γ α) (hγ α).2.1) 2 := by
  choose e he using fun α ↦ typeACofactor_normalizedRotation_eq_or_reverse j D hD α
    (φ α) (hφ α) (γ α) (hγ α)
  let Z (α : (typeADiagonalCartanIn D).root) :=
    rootCompactGenerator (I := Iₖ) (typeACompactPlaneRotation (e α))
      (typeACompactPlaneRotation_zero (e α))
  let Z' (α : (typeADiagonalCartanIn D).root) :=
    rootCompactGenerator (I := Iₖ) (γ α) (hγ α).2.1
  have hZ (α : (typeADiagonalCartanIn D).root) : Z' α = Z α ∨ Z' α = -Z α := by
    let d (f : ℝ → SO) : Aₖ := mfderiv 𝓘(ℝ, ℝ) Iₖ f 0 (1 : ℝ)
    rcases he α with hp | hm
    · left
      simpa only [Z, Z', d, rootCompactGenerator_eq_mfderiv] using congrArg d hp
    · right
      have hn := rootCompactGenerator_reverse (I := Iₖ) (typeACompactPlaneRotation (e α))
        (contMDiff_typeACompactPlaneRotation_cayley (e α)) (typeACompactPlaneRotation_zero (e α))
      rw [rootCompactGenerator_eq_mfderiv, rootCompactGenerator_eq_mfderiv] at hn
      exact (congrArg d hm).trans hn
  obtain ⟨hsm, hlev⟩ := exists_smooth_level_two_compactExteriorTensorOrbit_cayley e k x hV hO
  exact ⟨hsm, (hasRepresentationLevelAtMost_iff_of_sign hO _ hsm Z Z' 2 hZ).mp hlev⟩

end Level

end Langlands.RealCoveringGroups
