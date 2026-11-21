import LanglandsLean.RepresentationTheory.RealCoveringGroups.MatrixGroupLieDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.MatrixInverseTransposeDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootRotationComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalRootUnipotentDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2DiagonalDifferential
import TauCeti.Geometry.Lie.AutomaticSmoothness

/-! # Comparison with the prescribed rotations in split orthogonal coordinates -/

noncomputable section

open Matrix LieAlgebra LieModule
open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {E X G EC XC K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace X]
  {I : ModelWithCorners ℝ E X}
  [Group G] [TopologicalSpace G] [ChartedSpace X G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G]
  [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace XC]
  {IC : ModelWithCorners ℝ EC XC}
  [Group K] [TopologicalSpace K] [ChartedSpace XC K] [LieGroup IC ∞ K] [CompactSpace K]
  {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]

local notation "𝔤" => GroupLieAlgebra I G
local notation "S" => RealCoveringGroup.RealSL 2
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ × ℝ)
local notation "𝔰" => SpecialLinear.sl (Fin 2) ℝ
local notation "M" => Matrix (P ⊕ Q) (P ⊕ Q) ℝ
local notation "Iₘ" => 𝓘(ℝ, M)
local notation "𝔬" => LieAlgebra.Orthogonal.so' P Q ℝ
local notation "B" => LieAlgebra.Orthogonal.indefiniteDiagonal P Q ℝ

local instance (priority := 2000) orthogonalRootMatrixTopology : TopologicalSpace M :=
  let n : NormedAddCommGroup M := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

local instance orthogonalRootMatrixComplete : CompleteSpace M := FiniteDimensional.complete ℝ _

local instance orthogonalRootAmbientFinite : FiniteDimensional ℝ 𝔤 := by
  change FiniteDimensional ℝ E
  infer_instance

local instance orthogonalRootAmbientRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3100000 in
/-- The matrix exponential of the given normalized compact generator agrees
with the prescribed rank-one rotation, up to orientation. The unipotent
weight of the matrix action may be the original root or its opposite.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem IsNormalizedRootHom.matrixExp_eq_sl2Rotation_or_neg
    [IsKilling ℝ 𝔤] {i : K →* G} {φ : 𝔰 →ₗ⁅ℝ⁆ 𝔤}
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤]
    (θ : MulAut G) (hθ : ContMDiff I I ∞ θ) (hθi : ContMDiff I I ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : 𝔤) = -(H : 𝔤))
    (α : a.root) (hφ : IsNormalizedRootHom (IG := I) (IC := IC) a i θ hθ hθi α φ)
    (D : 𝔤 ≃ₗ⁅ℝ⁆ 𝔬)
    (hDθ : ∀ X, (D (mulAutDifferential θ hθ hθi X) : M) = -(D X : M)ᵀ)
    (σ : S →* Mˣ) (hσ : ContMDiff I₂ Iₘ ∞ σ)
    (hσB : ∀ g, (σ g : M)ᵀ * B * (σ g : M) = B)
    (hσθ : ∀ g, (σ (Matrix.SpecialLinearGroup.transpose g⁻¹) : M) = (σ g⁻¹ : M)ᵀ)
    (hσne : ∃ t, σ (sl2Rotation t) ≠ 1)
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (hweight : ∀ (H : a) (U : M),
      HasDerivAt (fun t ↦ (σ (sl2Unipotent t) : M)) U 0 →
        (D (H : 𝔤) : M) * U - U * (D (H : 𝔤) : M) = (ε * α.1 H) • U) :
    (∀ t : ℝ, NormedSpace.exp (D (t • normalizedRootGenerator φ) : M) =
      (σ (sl2Rotation t) : M)) ∨
    (∀ t : ℝ, NormedSpace.exp (D (t • normalizedRootGenerator φ) : M) =
      (σ (sl2Rotation (-t)) : M)) := by
  let W := matrixGroupLieDifferential σ hσ
  let V := W.comp sl2TangentLieEquiv.symm.toLieHom
  let A : 𝔰 →ₗ⁅ℝ⁆ 𝔬 :=
    { V.toLinearMap.codRestrict (LieAlgebra.Orthogonal.so' P Q ℝ).toSubmodule
        (fun X ↦ matrixGroupLieDifferential_mem_skewAdjoint σ hσ B hσB
          (sl2TangentLieEquiv.symm X)) with
      map_lie' := fun {X Y} ↦ Subtype.ext (V.map_lie X Y) }
  let ψ := D.symm.toLieHom.comp A
  have hDψ (X : 𝔰) : (D (ψ X) : M) = V X := by
    change (D (D.symm (A X)) : M) = V X
    rw [D.apply_symm_apply]
    rfl
  let T : M →L[ℝ] M :=
    (Matrix.transposeLinearEquiv (P ⊕ Q) (P ⊕ Q) ℝ ℝ).toLinearMap.toContinuousLinearMap
  have hVθ (X : 𝔰) : V (sl2NegativeTranspose X) = -(V X)ᵀ := by
    let Y := sl2TangentLieEquiv.symm X
    let η : S → S := fun g ↦ Matrix.SpecialLinearGroup.transpose g⁻¹
    have hη₁ : η 1 = 1 := by apply Subtype.ext; simp [η]
    have hY : mfderiv I₂ I₂ η 1 Y = sl2TangentLieEquiv.symm (sl2NegativeTranspose X) := by
      apply sl2TangentLieEquiv.injective
      change sl2TangentLieEquiv (mfderiv I₂ I₂
          (fun g : S ↦ Matrix.SpecialLinearGroup.transpose g⁻¹) 1 Y) =
        sl2TangentLieEquiv (sl2TangentLieEquiv.symm (sl2NegativeTranspose X))
      simp only [Y, sl2TangentLieEquiv_inverseTranspose, LieEquiv.apply_symm_apply]
    have h := mfderiv_comp_inv_linear (I := I₂) (fun g ↦ (σ g : M))
      (Units.contMDiff_val.comp hσ) T η contMDiff_sl2InverseTranspose hη₁ hσθ Y
    rw [hY, ← matrixGroupLieDifferential_apply σ hσ,
      ← matrixGroupLieDifferential_apply σ hσ] at h
    exact h
  have hθψ (X : 𝔰) : ψ (sl2NegativeTranspose X) = mulAutDifferential θ hθ hθi (ψ X) := by
    apply D.injective
    apply Subtype.ext
    change (D (ψ (sl2NegativeTranspose X)) : M) = (D (mulAutDifferential θ hθ hθi (ψ X)) : M)
    rw [hDθ, hDψ, hDψ]
    exact hVθ X
  have hU : HasDerivAt (fun t ↦ (σ (sl2Unipotent t) : M)) (V sl2E) 0 := by
    have h := hasDerivAt_comp_sl2Unipotent (fun g ↦ (σ g : M)) (Units.contMDiff_val.comp hσ)
    erw [← matrixGroupLieDifferential_apply σ hσ] at h
    exact h
  have hψE : ψ sl2E ∈ weightSpace 𝔤 (fun H : a ↦ ε * α.1 H) := by
    apply (mem_weightSpace _ _).mpr
    intro H
    apply D.injective
    apply Subtype.ext
    change (D ⁅(H : 𝔤), ψ sl2E⁆ : M) = (D ((ε * α.1 H) • ψ sl2E) : M)
    rw [D.map_lie, map_smul]
    change (D (H : 𝔤) : M) * (D (ψ sl2E) : M) -
      (D (ψ sl2E) : M) * (D (H : 𝔤) : M) = (ε * α.1 H) • (D (ψ sl2E) : M)
    rw [hDψ]
    exact hweight H _ hU
  let ψUnits := (LieGroups.homLieHom σ hσ).comp sl2TangentLieEquiv.symm.toLieHom
  have hψUnits (X : GroupLieAlgebra I₂ S) :
      mfderiv I₂ Iₘ σ 1 X = ψUnits (sl2TangentLieEquiv X) := by
    change LieGroups.homLieHom σ hσ X =
      LieGroups.homLieHom σ hσ (sl2TangentLieEquiv.symm (sl2TangentLieEquiv X))
    rw [LieEquiv.symm_apply_apply]
  have hrot (t : ℝ) : NormedSpace.exp (D (t • normalizedRootGenerator ψ) : M) =
      (σ (sl2Rotation t) : M) := by
    have hZ : (D (t • normalizedRootGenerator ψ) : M) =
        LieGroups.unitsLieAlgebraEquiv (t • normalizedRootGenerator ψUnits) := by
      rw [map_smul, map_smul]
      exact congrArg (fun z : M ↦ t • z) (hDψ sl2CompactGenerator)
    rw [hZ, ← units_val_lieGroupExp,
      map_sl2Rotation_eq_lieGroupExp_normalizedRootGenerator ψUnits σ hσ hψUnits t]
  have hψ : ψ ≠ 0 := by
    intro hz
    obtain ⟨t, ht⟩ := hσne
    apply ht
    apply Units.ext
    change (σ (sl2Rotation t) : M) = 1
    simpa only [hz, normalizedRootGenerator, LieHom.zero_apply, smul_zero, map_zero,
      Submodule.coe_zero, NormedSpace.exp_zero] using (hrot t).symm
  have hcomp : normalizedRootGenerator ψ = normalizedRootGenerator φ ∨
      normalizedRootGenerator ψ = -normalizedRootGenerator φ := by
    rcases hε with rfl | rfl
    · exact cartan_root_generator_eq_or_eq_neg a (mulAutDifferential θ hθ hθi) hneg α φ ψ
        hφ.2.1 hψ hφ.2.2.2.1 (by simpa only [one_mul] using hψE) hφ.2.2.2.2.2 hθψ
    · let ϑ := mulAutDifferential θ hθ hθi
      let υ := ψ.comp sl2NegativeTranspose.toLieHom
      have hυ : υ ≠ 0 := by
        intro h
        apply hψ
        apply LieHom.ext
        intro X
        have hpre := DFunLike.congr_fun h (sl2NegativeTranspose.symm X)
        change ψ (sl2NegativeTranspose (sl2NegativeTranspose.symm X)) = 0 at hpre
        rwa [sl2NegativeTranspose.apply_symm_apply] at hpre
      have hυE : υ sl2E ∈ weightSpace 𝔤 (α.1 : a → ℝ) := by
        change ψ (sl2NegativeTranspose sl2E) ∈ _
        rw [hθψ]
        apply (mem_weightSpace _ _).mpr
        intro H
        have he := congrArg ϑ ((mem_weightSpace _ _).mp hψE H)
        change ϑ ⁅(H : 𝔤), ψ sl2E⁆ = ϑ (((-1 : ℝ) * α.1 H) • ψ sl2E) at he
        rw [ϑ.map_lie, show ϑ (H : 𝔤) = -(H : 𝔤) from hneg H,
          neg_lie, map_smul, neg_mul, one_mul, neg_smul] at he
        exact neg_injective he
      have hυθ (X : 𝔰) : υ (sl2NegativeTranspose X) = ϑ (υ X) :=
        hθψ (sl2NegativeTranspose X)
      have heq : normalizedRootGenerator υ = normalizedRootGenerator ψ := by
        change ψ (sl2NegativeTranspose sl2CompactGenerator) = ψ sl2CompactGenerator
        rw [sl2NegativeTranspose_compactGenerator]
      have hc := cartan_root_generator_eq_or_eq_neg a ϑ hneg α φ υ
        hφ.2.1 hυ hφ.2.2.2.1 hυE hφ.2.2.2.2.2 hυθ
      rwa [heq] at hc
  rcases hcomp with h | h
  · exact Or.inl fun t ↦ by rw [← h, hrot]
  · refine Or.inr fun t ↦ ?_
    rw [← hrot (-t), h, neg_smul, smul_neg, neg_neg]

set_option backward.isDefEq.respectTransparency false in
private theorem orthogonalMatrixLieEquiv_negTranspose
    (θ : MulAut G) (hθ : ContMDiff I I ∞ θ) (hθi : ContMDiff I I ∞ θ.symm)
    (m : G →* Mˣ) (hm : ContMDiff I Iₘ ∞ m)
    (D : 𝔤 ≃ₗ⁅ℝ⁆ 𝔬) (hD : ∀ X, matrixGroupLieDifferential m hm X = (D X : M))
    (hmθ : ∀ g, (m (θ g) : M) = (m g⁻¹ : M)ᵀ) (X : 𝔤) :
    (D (mulAutDifferential θ hθ hθi X) : M) = -(D X : M)ᵀ := by
  let T : M →L[ℝ] M :=
    (Matrix.transposeLinearEquiv (P ⊕ Q) (P ⊕ Q) ℝ ℝ).toLinearMap.toContinuousLinearMap
  have h := mfderiv_comp_inv_linear (I := I) (fun g ↦ (m g : M))
    (Units.contMDiff_val.comp hm) T θ hθ θ.map_one hmθ X
  rw [← matrixGroupLieDifferential_apply m hm, ← matrixGroupLieDifferential_apply m hm,
    hD, hD] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem projectedNormalizedRootRotation_eq_matrixExp
    {i : K →* G} {φ : 𝔰 →ₗ⁅ℝ⁆ 𝔤} {γ : ℝ → K}
    (hγ : IsNormalizedRootRotation (IG := I) (IK := IC) i φ γ)
    (hi : ContMDiff IC I ∞ i) (m : G →* Mˣ) (hm : ContMDiff I Iₘ ∞ m)
    (D : 𝔤 ≃ₗ⁅ℝ⁆ 𝔬) (hD : ∀ X, matrixGroupLieDifferential m hm X = (D X : M))
    (t : ℝ) :
    (m (i (γ t)) : M) = NormedSpace.exp (D (t • normalizedRootGenerator φ) : M) := by
  have hγExp (t : ℝ) : i (γ t) = lieGroupExp (I := I) (t • normalizedRootGenerator φ) := by
    have h := oneParameter_eq_lieGroupExp (I := I) (γ := fun u ↦ i (γ u))
      (hi.comp hγ.1) (by rw [hγ.2.1, map_one])
      (fun s u ↦ (congrArg i (hγ.2.2.1 s u)).trans (map_mul i _ _)) t
    exact h.trans (congrArg (fun Z : 𝔤 ↦ lieGroupExp (I := I) (t • Z)) hγ.2.2.2)
  rw [hγExp, lieGroupExp_naturality m hm, units_val_lieGroupExp]
  exact congrArg NormedSpace.exp (hD _)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- In a smooth split orthogonal matrix realization, a standard rank-one
matrix action of the same root gives the projected prescribed rotation
up to orientation. The differential of the realization is assumed to
identify the original Lie algebra with the split orthogonal Lie algebra.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem IsNormalizedRootRotation.matrix_eq_sl2Rotation_or_neg
    [IsKilling ℝ 𝔤] {i : K →* G} {γ : ℝ → K} {φ : 𝔰 →ₗ⁅ℝ⁆ 𝔤}
    (hγ : IsNormalizedRootRotation (IG := I) (IK := IC) i φ γ)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤]
    (θ : MulAut G) (hθ : ContMDiff I I ∞ θ) (hθi : ContMDiff I I ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : 𝔤) = -(H : 𝔤))
    (α : a.root) (hφ : IsNormalizedRootHom (IG := I) (IC := IC) a i θ hθ hθi α φ)
    (m : G →* Mˣ) (hm : ContMDiff I Iₘ ∞ m)
    (D : 𝔤 ≃ₗ⁅ℝ⁆ 𝔬) (hD : ∀ X, matrixGroupLieDifferential m hm X = (D X : M))
    (hmθ : ∀ g, (m (θ g) : M) = (m g⁻¹ : M)ᵀ)
    (σ : S →* Mˣ) (hσ : ContMDiff I₂ Iₘ ∞ σ)
    (hσB : ∀ g, (σ g : M)ᵀ * B * (σ g : M) = B)
    (hσθ : ∀ g, (σ (Matrix.SpecialLinearGroup.transpose g⁻¹) : M) = (σ g⁻¹ : M)ᵀ)
    (hσne : ∃ t, σ (sl2Rotation t) ≠ 1)
    (hweight : ∀ (H : a) (U : M),
      HasDerivAt (fun t ↦ (σ (sl2Unipotent t) : M)) U 0 →
        (D (H : 𝔤) : M) * U - U * (D (H : 𝔤) : M) = α.1 H • U) :
    (∀ t, m (i (γ t)) = σ (sl2Rotation t)) ∨
      (∀ t, m (i (γ t)) = σ (sl2Rotation (-t))) := by
  have hDθ := orthogonalMatrixLieEquiv_negTranspose θ hθ hθi m hm D hD hmθ
  have hexp := projectedNormalizedRootRotation_eq_matrixExp hγ hφ.1 m hm D hD
  have hc := IsNormalizedRootHom.matrixExp_eq_sl2Rotation_or_neg a θ hθ hθi hneg α hφ
    D hDθ σ hσ hσB hσθ hσne 1 (Or.inl rfl) (by simpa only [one_mul] using hweight)
  exact hc.imp (fun h t ↦ Units.ext ((hexp t).trans (h t)))
    (fun h t ↦ Units.ext ((hexp t).trans (h t)))

section Coordinates

variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

private theorem orthogonalProductBlockMatrix_plane_pi_ne_one
    (p : Fin 2 ⊕ U ≃ P) (g : Matrix.specialOrthogonalGroup Q ℝ) :
    orthogonalProductBlockMatrix (typeACompactPlaneRotation p Real.pi, g) ≠ (1 : M) := by
  intro h
  have h' := congrArg (fun A : M ↦ A (.inl (p (.inl 0))) (.inl (p (.inl 0)))) h
  norm_num [orthogonalProductBlockMatrix, typeACompactPlaneRotation_matrix, sl2Rotation] at h'

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- The exponential in paired split coordinates gives the standard long-root
plane rotation for either sign of the prescribed root.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem IsNormalizedRootHom.matrixExp_eq_orthogonalLongPlaneRotations
    [IsKilling ℝ 𝔤] {i : K →* G} {φ : 𝔰 →ₗ⁅ℝ⁆ 𝔤}
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤]
    (θ : MulAut G) (hθ : ContMDiff I I ∞ θ) (hθi : ContMDiff I I ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : 𝔤) = -(H : 𝔤))
    (α : a.root) (hφ : IsNormalizedRootHom (IG := I) (IC := IC) a i θ hθ hθi α φ)
    (D : 𝔤 ≃ₗ⁅ℝ⁆ 𝔬)
    (hDθ : ∀ X, (D (mulAutDifferential θ hθ hθi X) : M) = -(D X : M)ᵀ)
    (e : Q ↪ P) (x : a → Q → ℝ)
    (hx : ∀ H : a, (D (H : 𝔤) : M) =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal e (x H))
        (orthogonalProductSplitDiagonal e (x H))ᵀ 0)
    (sumRoot : Bool) (p : Fin 2 ⊕ U ≃ P) (q : Fin 2 ⊕ V ≃ Q)
    (k : V ↪ U) (ha : ∀ j, p (.inl j) = e (q (.inl j)))
    (hk : ∀ j, p (.inr (k j)) = e (q (.inr j)))
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (hα : ∀ H : a, ε * α.1 H = if sumRoot then x H (q (.inl 0)) + x H (q (.inl 1))
      else x H (q (.inl 0)) - x H (q (.inl 1))) :
    let c (t : ℝ) := orthogonalProductBlockMatrix (typeACompactPlaneRotation p t,
      typeACompactPlaneRotation q (if sumRoot then -t else t))
    (∀ t, NormedSpace.exp (D (t • normalizedRootGenerator φ) : M) = c t) ∨
      (∀ t, NormedSpace.exp (D (t • normalizedRootGenerator φ) : M) = c (-t)) := by
  intro c
  let σ : S →* Mˣ := MonoidHom.comp Matrix.SpecialLinearGroup.toGL
    (orthogonalLongRootPlaneInclusion sumRoot p q)
  have hσ : ContMDiff I₂ Iₘ ∞ σ := TauCeti.Lie.contMDiff_of_continuous_monoidHom σ
    (Units.isOpenEmbedding_val.continuous_iff.mpr
      (continuous_orthogonalLongRootPlaneInclusion_matrix sumRoot p q))
  have hσB (g : S) : (σ g : M)ᵀ * B * (σ g : M) = B :=
    orthogonalLongRootPlaneInclusion_preserves_form sumRoot p q g
  have hσθ (g : S) : (σ (Matrix.SpecialLinearGroup.transpose g⁻¹) : M) = (σ g⁻¹ : M)ᵀ :=
    congrArg Subtype.val (orthogonalLongRootPlaneInclusion_transpose sumRoot p q g⁻¹)
  have hσrot (t : ℝ) : (σ (sl2Rotation t) : M) = c t :=
    orthogonalLongRootPlaneInclusion_rotation sumRoot p q t
  have hσne : ∃ t, σ (sl2Rotation t) ≠ 1 := by
    refine ⟨Real.pi, fun h ↦ ?_⟩
    have he := (hσrot Real.pi).symm.trans (congrArg Units.val h)
    exact orthogonalProductBlockMatrix_plane_pi_ne_one p _ he
  have hweight (H : a) (Y : M)
      (hY : HasDerivAt (fun t ↦ (σ (sl2Unipotent t) : M)) Y 0) :
      (D (H : 𝔤) : M) * Y - Y * (D (H : 𝔤) : M) = (ε * α.1 H) • Y := by
    rw [hx, hα]
    exact orthogonalLongRootPlaneInclusion_tangent_weight sumRoot p q e k ha hk (x H) Y hY
  rcases IsNormalizedRootHom.matrixExp_eq_sl2Rotation_or_neg a θ hθ hθi hneg α hφ
      D hDθ σ hσ hσB hσθ hσne ε hε hweight with h | h
  · exact Or.inl fun t ↦ (h t).trans (hσrot t)
  · exact Or.inr fun t ↦ (h t).trans (hσrot (-t))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- The exponential in paired split coordinates gives the standard doubled
rotation for either sign of the prescribed short root.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem IsNormalizedRootHom.matrixExp_eq_orthogonalShortPlaneRotation
    [IsKilling ℝ 𝔤] {i : K →* G} {φ : 𝔰 →ₗ⁅ℝ⁆ 𝔤}
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤]
    (θ : MulAut G) (hθ : ContMDiff I I ∞ θ) (hθi : ContMDiff I I ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : 𝔤) = -(H : 𝔤))
    (α : a.root) (hφ : IsNormalizedRootHom (IG := I) (IC := IC) a i θ hθ hθi α φ)
    (D : 𝔤 ≃ₗ⁅ℝ⁆ 𝔬)
    (hDθ : ∀ X, (D (mulAutDifferential θ hθ hθi X) : M) = -(D X : M)ᵀ)
    (e : Q ↪ P) (x : a → Q → ℝ)
    (hx : ∀ H : a, (D (H : 𝔤) : M) =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal e (x H))
        (orthogonalProductSplitDiagonal e (x H))ᵀ 0)
    (p : Fin 2 ⊕ U ≃ P) (q : Unit ⊕ V ≃ Q) (k : V ↪ U)
    (ha : p (.inl 1) = e (q (.inl ()))) (hk : ∀ j, p (.inr (k j)) = e (q (.inr j)))
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (hα : ∀ H : a, ε * α.1 H = x H (q (.inl ()))) :
    let c (t : ℝ) := orthogonalProductBlockMatrix (typeACompactPlaneRotation p (2 * t),
      (1 : Matrix.specialOrthogonalGroup Q ℝ))
    (∀ t, NormedSpace.exp (D (t • normalizedRootGenerator φ) : M) = c t) ∨
      (∀ t, NormedSpace.exp (D (t • normalizedRootGenerator φ) : M) = c (-t)) := by
  intro c
  let σ : S →* Mˣ := MonoidHom.comp Matrix.SpecialLinearGroup.toGL
    (orthogonalShortRootPlaneInclusion p q)
  have hσ : ContMDiff I₂ Iₘ ∞ σ := TauCeti.Lie.contMDiff_of_continuous_monoidHom σ
    (Units.isOpenEmbedding_val.continuous_iff.mpr
      (continuous_orthogonalShortRootPlaneInclusion_matrix p q))
  have hσB (g : S) : (σ g : M)ᵀ * B * (σ g : M) = B :=
    orthogonalShortRootPlaneInclusion_preserves_form p q g
  have hσθ (g : S) : (σ (Matrix.SpecialLinearGroup.transpose g⁻¹) : M) = (σ g⁻¹ : M)ᵀ :=
    congrArg Subtype.val (orthogonalShortRootPlaneInclusion_transpose p q g⁻¹)
  have hσrot (t : ℝ) : (σ (sl2Rotation t) : M) = c t :=
    orthogonalShortRootPlaneInclusion_rotation p q t
  have hσne : ∃ t, σ (sl2Rotation t) ≠ 1 := by
    refine ⟨Real.pi / 2, fun h ↦ ?_⟩
    have he := (hσrot (Real.pi / 2)).symm.trans (congrArg Units.val h)
    change orthogonalProductBlockMatrix (typeACompactPlaneRotation p (2 * (Real.pi / 2)),
      (1 : Matrix.specialOrthogonalGroup Q ℝ)) = (1 : M) at he
    rw [show 2 * (Real.pi / 2) = Real.pi by ring] at he
    exact orthogonalProductBlockMatrix_plane_pi_ne_one p _ he
  have hweight (H : a) (Y : M)
      (hY : HasDerivAt (fun t ↦ (σ (sl2Unipotent t) : M)) Y 0) :
      (D (H : 𝔤) : M) * Y - Y * (D (H : 𝔤) : M) = (ε * α.1 H) • Y := by
    rw [hx, hα]
    exact orthogonalShortRootPlaneInclusion_tangent_weight p q e k ha hk (x H) Y hY
  rcases IsNormalizedRootHom.matrixExp_eq_sl2Rotation_or_neg a θ hθ hθi hneg α hφ
      D hDθ σ hσ hσB hσθ hσne ε hε hweight with h | h
  · exact Or.inl fun t ↦ (h t).trans (hσrot t)
  · exact Or.inr fun t ↦ (h t).trans (hσrot (-t))

variable [IsKilling ℝ (GroupLieAlgebra I G)] {i : K →* G} {γ : ℝ → K}
    {φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I G}
    (hγ : IsNormalizedRootRotation (IG := I) (IK := IC) i φ γ)
    (a : LieSubalgebra ℝ (GroupLieAlgebra I G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (GroupLieAlgebra I G)]
    (θ : MulAut G) (hθ : ContMDiff I I ∞ θ) (hθi : ContMDiff I I ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : GroupLieAlgebra I G) =
      -(H : GroupLieAlgebra I G))
    (α : a.root) (hφ : IsNormalizedRootHom (IG := I) (IC := IC) a i θ hθ hθi α φ)
    (m : G →* (Matrix (P ⊕ Q) (P ⊕ Q) ℝ)ˣ)
    (hm : ContMDiff I 𝓘(ℝ, Matrix (P ⊕ Q) (P ⊕ Q) ℝ) ∞ m)
    (D : GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so' P Q ℝ)
    (hD : ∀ X, matrixGroupLieDifferential m hm X = (D X : Matrix (P ⊕ Q) (P ⊕ Q) ℝ))
    (hmθ : ∀ g, (m (θ g) : Matrix (P ⊕ Q) (P ⊕ Q) ℝ) =
      (m g⁻¹ : Matrix (P ⊕ Q) (P ⊕ Q) ℝ)ᵀ)
    (e : Q ↪ P) (x : a → Q → ℝ)
    (hx : ∀ H : a, (D (H : GroupLieAlgebra I G) : Matrix (P ⊕ Q) (P ⊕ Q) ℝ) =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal e (x H))
        (orthogonalProductSplitDiagonal e (x H))ᵀ 0)

include hγ hφ hneg hD hmθ hx in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- For a prescribed long root given in paired split coordinates, its
projected curve is the pair of standard plane rotations, possibly with
the parameter reversed.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem IsNormalizedRootRotation.matrix_eq_orthogonalLongPlaneRotations
    (sumRoot : Bool) (p : Fin 2 ⊕ U ≃ P) (q : Fin 2 ⊕ V ≃ Q)
    (k : V ↪ U) (ha : ∀ j, p (.inl j) = e (q (.inl j)))
    (hk : ∀ j, p (.inr (k j)) = e (q (.inr j)))
    (hα : ∀ H : a, α.1 H = if sumRoot then x H (q (.inl 0)) + x H (q (.inl 1))
      else x H (q (.inl 0)) - x H (q (.inl 1))) :
    let c (t : ℝ) := orthogonalProductBlockMatrix (typeACompactPlaneRotation p t,
      typeACompactPlaneRotation q (if sumRoot then -t else t))
    (∀ t, (m (i (γ t)) : M) = c t) ∨ (∀ t, (m (i (γ t)) : M) = c (-t)) := by
  intro c
  have hCartan := orthogonalMatrixLieEquiv_negTranspose θ hθ hθi m hm D hD hmθ
  have hexp := projectedNormalizedRootRotation_eq_matrixExp hγ hφ.1 m hm D hD
  have hc := IsNormalizedRootHom.matrixExp_eq_orthogonalLongPlaneRotations
    a θ hθ hθi hneg α hφ D hCartan e x hx
    sumRoot p q k ha hk 1 (Or.inl rfl) (by simpa only [one_mul] using hα)
  exact hc.imp (fun h t ↦ (hexp t).trans (h t)) (fun h t ↦ (hexp t).trans (h t))

include hγ hφ hneg hD hmθ hx in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- For a prescribed short root given in paired split coordinates, its
projected curve has double speed in the positive factor and fixes the
negative factor, possibly with the parameter reversed.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem IsNormalizedRootRotation.matrix_eq_orthogonalShortPlaneRotation
    (p : Fin 2 ⊕ U ≃ P) (q : Unit ⊕ V ≃ Q) (k : V ↪ U)
    (ha : p (.inl 1) = e (q (.inl ()))) (hk : ∀ j, p (.inr (k j)) = e (q (.inr j)))
    (hα : ∀ H : a, α.1 H = x H (q (.inl ()))) :
    let c (t : ℝ) := orthogonalProductBlockMatrix (typeACompactPlaneRotation p (2 * t),
      (1 : Matrix.specialOrthogonalGroup Q ℝ))
    (∀ t, (m (i (γ t)) : M) = c t) ∨ (∀ t, (m (i (γ t)) : M) = c (-t)) := by
  intro c
  have hCartan := orthogonalMatrixLieEquiv_negTranspose θ hθ hθi m hm D hD hmθ
  have hexp := projectedNormalizedRootRotation_eq_matrixExp hγ hφ.1 m hm D hD
  have hc := IsNormalizedRootHom.matrixExp_eq_orthogonalShortPlaneRotation
    a θ hθ hθi hneg α hφ D hCartan e x hx
    p q k ha hk 1 (Or.inl rfl) (by simpa only [one_mul] using hα)
  exact hc.imp (fun h t ↦ (hexp t).trans (h t)) (fun h t ↦ (hexp t).trans (h t))

end Coordinates

end Langlands.RealCoveringGroups
