import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecialOrthogonalCayleyChart
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactPlaneRotation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactLieAlgebra
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAIsotropicRotationComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalIsotropicCoordinates

/-! # Coordinate-plane rotations in the Cayley atlas -/

noncomputable section

open Matrix Module Set
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

variable {J β : Type*} [Fintype J] [DecidableEq J] [Fintype β] [DecidableEq β]

local notation "M" => Matrix J J ℝ
local notation "K" => Matrix.specialOrthogonalGroup J ℝ
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)

local notation "Iₛ" => 𝓘(ℝ, ↥S)

set_option backward.isDefEq.respectTransparency false in
/-- The coordinate-plane rotation is smooth in the Cayley atlas.

Blueprint: unitary_shimura.type_a_compact_plane_rotation
-/
theorem contMDiff_typeACompactPlaneRotation_cayley (e : (Fin 2 ⊕ β) ≃ J) :
    ContMDiff 𝓘(ℝ, ℝ) Iₛ ∞ (typeACompactPlaneRotation e) := by
  apply contMDiff_into_specialOrthogonalCayley_of_entries (J := J)
  intro i j
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  have he (a b : Fin 2) :
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t ↦ (sl2Rotation t).val a b) :=
    (contMDiff_sl2Entry a b).comp contMDiff_sl2Rotation
  have hconst (c : ℝ) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun _ : ℝ ↦ c) := contMDiff_const
  rcases i with (i | i) <;> rcases j with (j | j)
  · simpa [typeACompactPlaneRotation_matrix] using he i j
  · simpa [typeACompactPlaneRotation_matrix] using hconst 0
  · simpa [typeACompactPlaneRotation_matrix] using hconst 0
  · simpa [typeACompactPlaneRotation_matrix] using hconst ((1 : Matrix β β ℝ) i j)

local instance cayleyRotationRegularity : LieGroup Iₛ (minSmoothness ℝ 3) ↥K :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

set_option backward.isDefEq.respectTransparency false in
/-- The matrix differential of the coordinate-plane rotation is the
elementary skew-symmetric matrix of that plane.

Blueprint: unitary_shimura.type_a_compact_plane_rotation
-/
theorem specialOrthogonalCayleyLieEquiv_so_plane
    (d : GroupLieAlgebra Iₛ ↥K ≃ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so J ℝ)
    (hd : ∀ X : GroupLieAlgebra Iₛ ↥K, (d X : M) = (2 : ℝ) • ((show ↥S from X) : M))
    (e : (Fin 2 ⊕ β) ≃ J) :
    (d (rootCompactGenerator (I := Iₛ) (typeACompactPlaneRotation e)
      (typeACompactPlaneRotation_zero e)) : M) =
      Matrix.single (e (.inl 0)) (e (.inl 1)) 1 -
        Matrix.single (e (.inl 1)) (e (.inl 0)) 1 := by
  let γ := typeACompactPlaneRotation e
  have hz : γ 0 = 1 := typeACompactPlaneRotation_zero e
  let X := rootCompactGenerator (I := Iₛ) γ hz
  have hmatrix : HasDerivAt (fun t ↦ (γ t : M)) (d X : M) 0 := by
    dsimp only [X]
    rw [hd, rootCompactGenerator_eq_mfderiv]
    exact hasDerivAt_specialOrthogonalCayley_curve γ
      (contMDiff_typeACompactPlaneRotation_cayley e) hz
  change (d X : M) = _
  ext i j
  let F : M →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  exact (F.hasFDerivAt.comp_hasDerivAt 0 hmatrix).unique
    (typeACompactPlaneRotation_entry_hasDerivAt e i j)

local notation "𝔨" => GroupLieAlgebra Iₛ ↥K

set_option backward.isDefEq.respectTransparency false in
/-- The complexified compact tangent Lie algebra identifies with the
complex skew matrices, with each imaginary plane velocity sent to
the corresponding imaginary elementary skew matrix.

Blueprint: unitary_shimura.type_a_compact_lie_algebra
-/
theorem exists_specialOrthogonalCayleyComplexLieEquiv_so_with_matrix :
    ∃ φ : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ LieAlgebra.Orthogonal.so J ℂ,
      (∀ (z : ℂ) (X : 𝔨) (i j : J), (φ (z ⊗ₜ[ℝ] X) : Matrix J J ℂ) i j =
        z * (((2 : ℝ) • ((show ↥S from X) : Matrix J J ℝ)) i j : ℝ)) ∧
      ∀ e : (Fin 2 ⊕ β) ≃ J,
        (φ (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ) (typeACompactPlaneRotation e)
          (typeACompactPlaneRotation_zero e)) : Matrix J J ℂ) =
          Complex.I • (Matrix.single (e (.inl 0)) (e (.inl 1)) 1 -
            Matrix.single (e (.inl 1)) (e (.inl 0)) 1) := by
  obtain ⟨d, hd⟩ := exists_specialOrthogonalCayleyLieEquiv_so (J := J)
  obtain ⟨φ, hφ⟩ := exists_complexification_orthogonal_so_equiv_of_lieEquiv d
  refine ⟨φ, ?_, fun e ↦ ?_⟩
  · intro z X i j
    rw [hφ, hd]
  · let X := rootCompactGenerator (I := Iₛ) (typeACompactPlaneRotation e)
      (typeACompactPlaneRotation_zero e)
    have hv := specialOrthogonalCayleyLieEquiv_so_plane d hd e
    ext i j
    change (φ (Complex.I ⊗ₜ[ℝ] X) : Matrix J J ℂ) i j = _
    rw [hφ]
    rw [show (d X : M) = _ from hv]
    simp [Matrix.single_apply]
    split_ifs <;> norm_num

set_option backward.isDefEq.respectTransparency false in
/-- The complexified Cayley differential sends the imaginary plane velocities
to the imaginary elementary skew matrices.

Blueprint: unitary_shimura.type_a_compact_lie_algebra
-/
theorem exists_specialOrthogonalCayleyComplexLieEquiv_so :
    ∃ φ : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ LieAlgebra.Orthogonal.so J ℂ,
      ∀ e : (Fin 2 ⊕ β) ≃ J,
        (φ (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ) (typeACompactPlaneRotation e)
          (typeACompactPlaneRotation_zero e)) : Matrix J J ℂ) =
          Complex.I • (Matrix.single (e (.inl 0)) (e (.inl 1)) 1 -
            Matrix.single (e (.inl 1)) (e (.inl 0)) 1) := by
  obtain ⟨φ, _, hφ⟩ := exists_specialOrthogonalCayleyComplexLieEquiv_so_with_matrix (J := J) (β := β)
  exact ⟨φ, hφ⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- A paired comparison of the complex skew matrices identifies the
imaginary tangents of the corresponding compact rotations with the paired
diagonal operators. The basis diagonalizing these operators also
diagonalizes the defining action of the rotations.

Blueprint: unitary_shimura.type_a_compact_lie_algebra
-/
theorem exists_specialOrthogonalCayleyPairedRotations_with_matrix {κ : Type*}
    (opp : J → J) (hopp : Function.Involutive opp) (p : κ → J)
    (e : κ → (Fin 2 ⊕ β) ≃ J)
    (he₀ : ∀ i, e i (.inl 0) = opp (p i)) (he₁ : ∀ i, e i (.inl 1) = p i)
    (F : LieAlgebra.Orthogonal.so J ℂ ≃ₗ⁅ℂ⁆
      skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
    (hF : ∀ i, (F.symm (orthogonalPairingRootVector opp hopp (p i) (p i)) : Matrix J J ℂ) =
      Complex.I • (Matrix.single (opp (p i)) (p i) 1 - Matrix.single (p i) (opp (p i)) 1))
    (b : Basis J ℂ (J → ℂ))
    (hb : ∀ i x,
      (F.symm (orthogonalPairingRootVector opp hopp (p i) (p i)) : Matrix J J ℂ).toLin' (b x) =
        (((if x = p i then (1 : ℤ) else 0) - (if x = opp (p i) then 1 else 0) : ℤ) : ℂ) • b x) :
    ∃ φ : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ LieAlgebra.Orthogonal.so J ℂ,
      (∀ (z : ℂ) (X : 𝔨) (i j : J), (φ (z ⊗ₜ[ℝ] X) : Matrix J J ℂ) i j =
        z * (((2 : ℝ) • ((show ↥S from X) : Matrix J J ℝ)) i j : ℝ)) ∧
      (∀ i, (φ.trans F) (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ) (typeACompactPlaneRotation (e i))
        (typeACompactPlaneRotation_zero (e i))) = orthogonalPairingRootVector opp hopp (p i) (p i)) ∧
      ∀ i (t : ℝ) x,
        ((typeACompactPlaneRotation (e i) t).val.map (algebraMap ℝ ℂ)).toLin' (b x) =
          Complex.exp ((((if x = opp (p i) then (1 : ℤ) else 0) -
            (if x = p i then 1 else 0) : ℤ) : ℂ) * Complex.I * (t : ℂ)) • b x := by
  obtain ⟨C, hentry, hC⟩ := exists_specialOrthogonalCayleyComplexLieEquiv_so_with_matrix (J := J) (β := β)
  refine ⟨C, hentry, ?_, ?_⟩
  · intro i
    apply F.symm.injective
    change F.symm (F (C _)) = F.symm _
    rw [F.symm_apply_apply]
    apply Subtype.ext
    rw [hC, he₀, he₁, hF]
  · intro i t x
    let m : ℤ := (if x = opp (p i) then 1 else 0) - (if x = p i then 1 else 0)
    let D : M := Matrix.single (e i (.inl 0)) (e i (.inl 1)) 1 -
      Matrix.single (e i (.inl 1)) (e i (.inl 0)) 1
    have hD : Complex.I • D.map (algebraMap ℝ ℂ) =
        (F.symm (orthogonalPairingRootVector opp hopp (p i) (p i)) : Matrix J J ℂ) := by
      rw [hF]
      dsimp only [D]
      rw [he₀, he₁]
      congr 1
      ext a d
      simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.single_apply, map_sub]
      split_ifs <;> norm_num
    have hv : (Complex.I • D.map (algebraMap ℝ ℂ)).toLin' (b x) = (-(m : ℂ)) • b x := by
      rw [hD, hb i x]
      simp only [m, Int.cast_sub, neg_sub]
    have hr := definingRotation_apply_of_imaginaryMatrixEigenvector (Matrix.specialOrthogonalGroup J ℝ).subtype
      (contMDiff_specialOrthogonalCayley_entry (J := J)) (typeACompactPlaneRotation (e i))
      (contMDiff_typeACompactPlaneRotation_cayley (e i)) (typeACompactPlaneRotation_zero (e i))
      (typeACompactPlaneRotation_add (e i)) D (typeACompactPlaneRotation_entry_hasDerivAt (e i))
      (b x) _ hv t
    change ((typeACompactPlaneRotation (e i) t).val.map (algebraMap ℝ ℂ)).toLin' (b x) =
      Complex.exp ((m : ℂ) * Complex.I * (t : ℂ)) • b x
    exact hr.trans (by rw [neg_mul_neg, mul_comm Complex.I])

set_option backward.isDefEq.respectTransparency false in
/-- The paired comparison and the corresponding eigenvalues of the rotations.

Blueprint: unitary_shimura.type_a_compact_lie_algebra
-/
theorem exists_specialOrthogonalCayleyPairedRotations {κ : Type*}
    (opp : J → J) (hopp : Function.Involutive opp) (p : κ → J)
    (e : κ → (Fin 2 ⊕ β) ≃ J)
    (he₀ : ∀ i, e i (.inl 0) = opp (p i)) (he₁ : ∀ i, e i (.inl 1) = p i)
    (F : LieAlgebra.Orthogonal.so J ℂ ≃ₗ⁅ℂ⁆
      skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
    (hF : ∀ i, (F.symm (orthogonalPairingRootVector opp hopp (p i) (p i)) : Matrix J J ℂ) =
      Complex.I • (Matrix.single (opp (p i)) (p i) 1 - Matrix.single (p i) (opp (p i)) 1))
    (b : Basis J ℂ (J → ℂ))
    (hb : ∀ i x,
      (F.symm (orthogonalPairingRootVector opp hopp (p i) (p i)) : Matrix J J ℂ).toLin' (b x) =
        (((if x = p i then (1 : ℤ) else 0) - (if x = opp (p i) then 1 else 0) : ℤ) : ℂ) • b x) :
    ∃ φ : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp),
      (∀ i, φ (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ) (typeACompactPlaneRotation (e i))
        (typeACompactPlaneRotation_zero (e i))) = orthogonalPairingRootVector opp hopp (p i) (p i)) ∧
      ∀ i (t : ℝ) x,
        ((typeACompactPlaneRotation (e i) t).val.map (algebraMap ℝ ℂ)).toLin' (b x) =
          Complex.exp ((((if x = opp (p i) then (1 : ℤ) else 0) -
            (if x = p i then 1 else 0) : ℤ) : ℂ) * Complex.I * (t : ℂ)) • b x := by
  obtain ⟨φ, _, hp, hrot⟩ := exists_specialOrthogonalCayleyPairedRotations_with_matrix opp hopp p e he₀ he₁ F hF b hb
  exact ⟨φ.trans F, hp, hrot⟩

variable [LinearOrder J]

local notation "W[" k "]" => (⋀[ℂ]^k (J → ℂ))
local notation "V[" k "]" => (W[k] ⊗[ℂ] W[k])
local notation "L[" k "," x "]" => compactExteriorTensorOrbitSpan k x

local instance cayleyRotationExteriorRealModule (k : ℕ) : Module ℝ V[k] :=
  Module.restrictScalars ℝ ℂ _
local instance cayleyRotationExteriorScalarTower (k : ℕ) : IsScalarTower ℝ ℂ V[k] :=
  IsScalarTower.restrictScalars ℝ ℂ _

local instance cayleyRotationOrbitAddCommGroup (k : ℕ) (x : V[k]) :
    AddCommGroup ↥(L[k,x]).toSubmodule :=
  Module.addCommMonoidToAddCommGroup ℂ

local instance cayleyRotationOrbitRealModule (k : ℕ) (x : V[k]) :
    Module ℝ ↥(L[k,x]).toSubmodule :=
  Module.restrictScalars ℝ ℂ _

local instance cayleyRotationOrbitScalarTower (k : ℕ) (x : V[k]) :
    IsScalarTower ℝ ℂ ↥(L[k,x]).toSubmodule :=
  IsScalarTower.restrictScalars ℝ ℂ _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- The orbit span of an exterior tensor is smooth and has level at
most two along the coordinate-plane rotations in the Cayley atlas.

Blueprint: unitary_shimura.type_a_compact_plane_rotation
-/
theorem exists_smooth_level_two_compactExteriorTensorOrbit_cayley
    {α : Type*} (e : α → (Fin 2 ⊕ β) ≃ J) (k : ℕ) (x : V[k])
    (hV : Module.Finite ℂ V[k]) (hL : Module.Finite ℂ ↥(L[k,x]).toSubmodule) :
    ∃ hsm : IsSmoothFiniteRepresentation (I := Iₛ) hL (L[k,x]).toRepresentation,
      HasRepresentationLevelAtMost hL _ hsm
        (fun a ↦ rootCompactGenerator (I := Iₛ) (typeACompactPlaneRotation (e a))
          (typeACompactPlaneRotation_zero (e a))) 2 := by
  let r : ↥K →* ↥K := MonoidHom.id _
  have hentry (i j : J) : ContMDiff Iₛ 𝓘(ℝ, ℝ) ∞ (fun g : K ↦ (r g).val i j) :=
    contMDiff_specialOrthogonalCayley_entry i j
  let hVsm := isSmoothFiniteRepresentation_compactExteriorTensor_comp (I := Iₛ) r k hV hentry
  let hLsm := isSmoothFiniteRepresentation_compactExteriorTensorOrbit_comp (I := Iₛ) r k x hV hL hentry
  refine ⟨hLsm, hasRepresentationLevelAtMost_compactExteriorTensorOrbit_comp
    r k x hV hL hVsm hLsm _ 2 ?_⟩
  exact hasRepresentationLevelAtMost_exteriorTensor_typeAPlaneRotations
    (I := Iₛ) k hV hVsm e (fun a ↦ contMDiff_typeACompactPlaneRotation_cayley (e a))

end Langlands.RealCoveringGroups
