import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteLiftedPlanes

/-! The actual coordinate-plane double bracket on an arbitrary compact SO double cover. -/

noncomputable section

open Matrix Module RealCoveringGroup
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option Elab.async false
set_option autoImplicit false
open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing

private theorem elementarySkewMatrix_doubleBracket
    {J : Type*} [Fintype J] [DecidableEq J] (i j k : J)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ⁅(Matrix.single i j 1 - Matrix.single j i 1 : Matrix J J ℝ),
      ⁅(Matrix.single i j 1 - Matrix.single j i 1 : Matrix J J ℝ),
        (Matrix.single j k 1 - Matrix.single k j 1 : Matrix J J ℝ)⁆⁆ =
      -(Matrix.single j k 1 - Matrix.single k j 1 : Matrix J J ℝ) := by
  have hinner :
      ⁅(Matrix.single i j 1 - Matrix.single j i 1 : Matrix J J ℝ),
        (Matrix.single j k 1 - Matrix.single k j 1 : Matrix J J ℝ)⁆ =
      (Matrix.single i k 1 - Matrix.single k i 1 : Matrix J J ℝ) := by
    simp [Ring.lie_def, mul_sub, sub_mul,
      hij, hij.symm, hik, hik.symm, hjk, hjk.symm]
  rw [hinner]
  simp [Ring.lie_def, mul_sub, sub_mul,
    hij, hij.symm, hik, hik.symm, hjk, hjk.symm] <;> abel

variable {n : ℕ} {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]

local instance coveredDoubleBracketRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local notation "J" => Fin (n + 1)
local notation "U" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₒ" => 𝓘(ℝ, ↥S)

variable (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) L)
  (hp : IsCoveringMap (C.proj : L → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))

set_option backward.isDefEq.respectTransparency false in
/-- The differential of the actual compact covering projection identifies
every actual plane tangent with its elementary real skew matrix. -/
theorem exists_typeBCoveredCompact_realLieEquiv_with_planes :
    letI := typeACoveredCompactChartedSpace C hp
    letI := typeACoveredCompactLieGroup C hp
    ∃ d : GroupLieAlgebra Iₒ L ≃ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so J ℝ,
      ∀ e : U,
        (d (rootCompactGenerator (I := Iₒ) (typeACoveredCompactPlaneRotation C hp e)
          (typeACoveredCompactPlaneRotation_zero C hp e)) : Matrix J J ℝ) =
        Matrix.single (e (.inl 0)) (e (.inl 1)) 1 -
          Matrix.single (e (.inl 1)) (e (.inl 0)) 1 := by
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  letI : CompleteSpace ↥S := FiniteDimensional.complete ℝ ↥S
  have hloc : IsLocalDiffeomorph Iₒ Iₒ ∞ (C.proj : L → SO) :=
    localHomeomorphPullback_isLocalDiffeomorph hp.isLocalHomeomorph
  obtain ⟨d, _, hd, _, _⟩ :=
    exists_real_complex_lieEquiv_of_localDiffeomorph Iₒ Iₒ C.proj hloc
  obtain ⟨D, hD⟩ := exists_specialOrthogonalCayleyLieEquiv_so («J» := J)
  refine ⟨d.trans D, fun e ↦ ?_⟩
  let γ := typeACoveredCompactPlaneRotation C hp e
  have hγ0 : γ 0 = 1 := typeACoveredCompactPlaneRotation_zero C hp e
  have hγ : ContMDiff 𝓘(ℝ, ℝ) Iₒ ∞ γ := contMDiff_typeACoveredCompactPlaneRotation C hp e
  have heq : (C.proj : L → SO) ∘ γ = typeACompactPlaneRotation e :=
    funext (typeACoveredCompactPlaneRotation_proj C hp e)
  have hroot : d (rootCompactGenerator (I := Iₒ) γ hγ0) =
      rootCompactGenerator (I := Iₒ) (typeACompactPlaneRotation e)
        (typeACompactPlaneRotation_zero e) := by
    rw [hd, ← rootCompactGenerator_comp_monoidHom C.proj hloc.contMDiff γ hγ hγ0]
    simp only [rootCompactGenerator_eq_mfderiv, heq]
  change (D (d (rootCompactGenerator (I := Iₒ) γ hγ0)) : Matrix J J ℝ) = _
  rw [hroot]
  exact specialOrthogonalCayleyLieEquiv_so_plane D hD e

set_option backward.isDefEq.respectTransparency false in
/-- Actual lifted coordinate rotations sharing exactly the middle
coordinate satisfy the compact double-bracket relation. -/
theorem typeBCoveredCompactPlaneRotation_doubleBracket
    (e f : U) (hshare : e (.inl 1) = f (.inl 0))
    (hne : e (.inl 0) ≠ f (.inl 1)) :
    letI := typeACoveredCompactChartedSpace C hp
    letI := typeACoveredCompactLieGroup C hp
    let Z (g : U) := rootCompactGenerator (I := Iₒ)
      (typeACoveredCompactPlaneRotation C hp g) (typeACoveredCompactPlaneRotation_zero C hp g)
    ⁅Z e, ⁅Z e, Z f⁆⁆ = -Z f := by
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  intro Z
  obtain ⟨d, hd⟩ := exists_typeBCoveredCompact_realLieEquiv_with_planes C hp
  have hij : e (.inl 0) ≠ e (.inl 1) := fun h ↦ (by decide : (0 : Fin 2) ≠ 1)
    (Sum.inl.inj (e.injective h))
  have hjk : e (.inl 1) ≠ f (.inl 1) := by
    rw [hshare]
    exact fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (Sum.inl.inj (f.injective h))
  apply d.injective
  change d ⁅Z e, ⁅Z e, Z f⁆⁆ = d (-Z f)
  rw [d.map_lie, d.map_lie, map_neg]
  apply Subtype.ext
  change ⁅(d (Z e) : Matrix J J ℝ), ⁅(d (Z e) : Matrix J J ℝ),
    (d (Z f) : Matrix J J ℝ)⁆⁆ = -(d (Z f) : Matrix J J ℝ)
  rw [hd, hd, ← hshare]
  exact elementarySkewMatrix_doubleBracket (e (.inl 0)) (e (.inl 1)) (f (.inl 1)) hij hne hjk

end Langlands.RealCoveringGroups
