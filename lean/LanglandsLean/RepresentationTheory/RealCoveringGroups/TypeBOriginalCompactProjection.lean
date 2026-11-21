import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalMatrixRealization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactProductCover

/-! # The original type B compact identity component in paired coordinates -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme LieAlgebra LieAlgebra.Orthogonal Matrix
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator
namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup
  originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityAlgClosure LieRing.ofAssociativeRing
attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup

local notation "R" => CommRingCat.of ℝ
local notation "Sℝ" => specOver ℝ ℝ
local notation "E" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "IG" G:arg => 𝓘(ℝ, E G)
local notation "SO[" J "]" => (Matrix.specialOrthogonalGroup J ℝ : Type _)
set_option quotPrecheck false in
local notation "𝔬[" J "]" => (LieAlgebra.Orthogonal.so J ℝ).toSubmodule

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected G.X.hom]

local notation "𝔤" => GroupLieAlgebra (IG G) (Sℝ ⟶ G.X)

local instance originalTypeBCompactTopologicalGroup : IsTopologicalGroup (Sℝ ⟶ G.X) :=
  topologicalGroup_of_lieGroup (IG G) ∞
local instance (priority := 2000) originalTypeBCompactMatrixTopology
    (J : Type) [Fintype J] : TopologicalSpace (Matrix J J ℝ) :=
  let n : NormedAddCommGroup (Matrix J J ℝ) := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5500000 in
/-- The original compact identity component projects onto the two standard
special orthogonal factors by a surjective local diffeomorphism with central
kernel. The block matrix is the restriction of the original matrix realization.

Blueprint: unitary_shimura.type_b_original_cartan
-/
theorem exists_typeBCompactProductCover_on_originalIdentityComponent
    (θ : MulAut (Sℝ ⟶ G.X)) (hs : ContMDiff (IG G) (IG G) ∞ θ)
    (hi : ContMDiff (IG G) (IG G) ∞ θ.symm)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (cartanFixedSubgroup θ)]
    [LieGroup 𝓘(ℝ, V) ∞ (cartanFixedSubgroup θ)]
    (hK : ContMDiff 𝓘(ℝ, V) (IG G) ∞ (cartanFixedSubgroup θ).subtype) (r : ℕ) :
    let J := Fin r
    let T := Unit ⊕ J
    let M := Matrix (T ⊕ J) (T ⊕ J) ℝ
    let B := indefiniteDiagonal T J ℝ
    let K := cartanFixedSubgroup θ
    let : IsTopologicalGroup K := topologicalGroup_of_lieGroup 𝓘(ℝ, V) ∞
    let : LocallyConnectedSpace K := ChartedSpace.locallyConnectedSpace V K
    let C := Subgroup.connectedComponentOfOne (Sℝ ⟶ G.X)
    let : LocallyConnectedSpace (Sℝ ⟶ G.X) := ChartedSpace.locallyConnectedSpace (E G) _
    let : Fact (IsOpen (C : Set (Sℝ ⟶ G.X))) := ⟨isOpen_connectedComponent⟩
    let K₀ := Subgroup.connectedComponentOfOne K
    let : Fact (IsOpen (K₀ : Set K)) := ⟨isOpen_connectedComponent⟩
    let di := LieGroups.homLieDifferential (I := IG G) (J := IG G) C.subtype
    ∀ (f : C →* Mˣ) (hf : ContMDiff (IG G) 𝓘(ℝ, M) ∞ f)
      (d : 𝔤 ≃ₗ⁅ℝ⁆ so' T J ℝ),
      (∀ g : C, (f g : M)ᵀ * B * (f g : M) = B) →
      (∀ X, matrixGroupLieDifferential f hf X = (d (di X) : M)) →
      (∀ X, (d (mulAutDifferential θ hs hi X) : M) = -(d X : M)ᵀ) →
      ∃ (j : K₀ →* C) (c : K₀ →* (SO[T] × SO[J])),
        Function.Injective j ∧ ContMDiff 𝓘(ℝ, V) (IG G) ∞ j ∧
        (∀ k : K₀, (j k).val = k.val.val) ∧
        IsLocalDiffeomorph 𝓘(ℝ, V)
          (ModelWithCorners.prod 𝓘(ℝ, ↥𝔬[T]) 𝓘(ℝ, ↥𝔬[J])) ∞ c ∧
        Function.Surjective c ∧ c.ker ≤ Subgroup.center K₀ ∧
        ∀ k : K₀, (f (j k) : M) = orthogonalProductBlockMatrix (c k) := by
  classical
  intro J T M B K _ _ C _ _ K₀ _ di f hf d hform hd hneg
  let : ConnectedSpace K₀ := by
    change ConnectedSpace (connectedComponent (1 : K))
    exact isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let : CompleteSpace V := FiniteDimensional.complete ℝ _
  let O : TopologicalSpace.Opens (Sℝ ⟶ G.X) := ⟨(C : Set _), isOpen_connectedComponent⟩
  let U : TopologicalSpace.Opens K := ⟨(K₀ : Set K), isOpen_connectedComponent⟩
  have hC : ContMDiff (IG G) (IG G) ∞ (C.subtype : C → (Sℝ ⟶ G.X)) :=
    (TauCeti.isLocalDiffeomorph_subtype_val (U := O)).contMDiff
  have hK₀ : IsLocalDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (K₀.subtype : K₀ → K) :=
    TauCeti.isLocalDiffeomorph_subtype_val (U := U)
  let j₀ := K.subtype.comp K₀.subtype
  have hj₀ : ContMDiff 𝓘(ℝ, V) (IG G) ∞ j₀ := hK.comp hK₀.contMDiff
  have hmem (k : K₀) : j₀ k ∈ C := by
    change (k.val.val : Sℝ ⟶ G.X) ∈ connectedComponent (1 : Sℝ ⟶ G.X)
    simpa only [Subgroup.coe_one] using
      continuous_subtype_val.mapsTo_connectedComponent (1 : K) k.property
  let j := j₀.codRestrict C hmem
  have hj : ContMDiff 𝓘(ℝ, V) (IG G) ∞ j :=
    (ContMDiff.subtypeVal_comp_iff O _).mp hj₀
  have hji : Function.Injective j := by
    intro u v hh
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun y : C ↦ (y : Sℝ ⟶ G.X)) hh
  let F := f.comp j
  have hF : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, M) ∞ F := hf.comp hj
  let dj := LieGroups.homLieDifferential (I := 𝓘(ℝ, V)) (J := IG G) j₀
  have hdj : Function.Injective dj := by
    let : Finite j₀.ker := by
      rw [j₀.ker_eq_bot_iff.mpr (Subtype.val_injective.comp Subtype.val_injective)]
      infer_instance
    exact injective_mfderiv_of_finite_ker j₀ hj₀
  have hdiff (X : GroupLieAlgebra 𝓘(ℝ, V) K₀) :
      matrixGroupLieDifferential F hF X = (d (dj X) : M) := by
    change LieGroups.unitsLieAlgebraEquiv
      (LieGroups.homLieDifferential (I := 𝓘(ℝ, V)) (J := 𝓘(ℝ, M)) (f.comp j) X) = _
    rw [LieGroups.homLieDifferential_comp j f hj hf, ContinuousLinearMap.comp_apply]
    change matrixGroupLieDifferential f hf (LieGroups.homLieDifferential
      (I := 𝓘(ℝ, V)) (J := IG G) j X) = _
    rw [hd]
    change (d (di (LieGroups.homLieDifferential (I := 𝓘(ℝ, V)) (J := IG G) j X)) : M) = _
    rw [← ContinuousLinearMap.comp_apply, ← LieGroups.homLieDifferential_comp j C.subtype hj hC]
    rfl
  have hinj : Function.Injective (matrixGroupLieDifferential F hF) := by
    intro X Y h
    rw [hdiff, hdiff] at h
    exact hdj (d.injective (Subtype.ext h))
  have hKdiff : (LieGroups.homLieDifferential (I := 𝓘(ℝ, V)) (J := IG G)
      K.subtype).toLinearMap.range =
        (fixedLieSubalgebra (mulAutDifferential θ hs hi)).toSubmodule :=
    range_mfderiv_cartanFixedSubgroup θ hs hi hK
  have hK₀surj : Function.Surjective (LieGroups.homLieDifferential (I := 𝓘(ℝ, V))
      (J := 𝓘(ℝ, V)) K₀.subtype) :=
    (hK₀.mfderivToContinuousLinearEquiv (by simp) 1).surjective
  have hB : B = Matrix.fromBlocks (1 : Matrix T T ℝ) (0 : Matrix T J ℝ)
      0 (-1 : Matrix J J ℝ) := by
    ext (i | i) (j | j) <;> simp [B, indefiniteDiagonal, Matrix.one_apply, Matrix.diagonal_apply] <;> split <;> simp_all
  have hrange (x : ↥𝔬[T]) (y : ↥𝔬[J]) : ∃ Z : GroupLieAlgebra 𝓘(ℝ, V) K₀,
      matrixGroupLieDifferential F hF Z = Matrix.fromBlocks x.val 0 0 y.val := by
    let Y : M := Matrix.fromBlocks x.val 0 0 y.val
    have hx : x.valᵀ = -x.val := (LieAlgebra.Orthogonal.mem_so T ℝ x.val).mp x.property
    have hy : y.valᵀ = -y.val := (LieAlgebra.Orthogonal.mem_so J ℝ y.val).mp y.property
    have hYneg : Yᵀ = -Y := by
      simp only [Y, Matrix.fromBlocks_transpose, Matrix.transpose_zero, hx, hy]
      simpa only [neg_zero] using
        (Matrix.fromBlocks_neg x.val (0 : Matrix T J ℝ) (0 : Matrix J T ℝ) y.val).symm
    have hY : Y ∈ so' T J ℝ := by
      change Y ∈ skewAdjointMatricesLieSubalgebra B
      rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
      change Yᵀ * B = B * -Y
      rw [hYneg, hB, Matrix.neg_mul, Matrix.mul_neg, neg_inj]
      simp [Y, Matrix.fromBlocks_multiply, Matrix.mul_neg, Matrix.neg_mul]
    let Z := d.symm ⟨Y, hY⟩
    have hZ : (d Z : M) = Y :=
      congrArg Subtype.val (d.apply_symm_apply ⟨Y, hY⟩)
    have hZfixed : Z ∈ (fixedLieSubalgebra (mulAutDifferential θ hs hi)).toSubmodule := by
      change Z ∈ fixedLieSubalgebra (mulAutDifferential θ hs hi)
      rw [mem_fixedLieSubalgebra]
      apply d.injective
      apply Subtype.ext
      change (d (mulAutDifferential θ hs hi Z) : M) = (d Z : M)
      rw [hneg, hZ, hYneg, neg_neg]
    obtain ⟨W, hW⟩ := hKdiff.symm ▸ hZfixed
    change LieGroups.homLieDifferential (I := 𝓘(ℝ, V)) (J := IG G) K.subtype W = Z at hW
    obtain ⟨X, hX⟩ := hK₀surj W
    refine ⟨X, ?_⟩
    rw [hdiff]
    change (d (LieGroups.homLieDifferential (I := 𝓘(ℝ, V)) (J := IG G)
      (K.subtype.comp K₀.subtype) X) : M) = Y
    rw [LieGroups.homLieDifferential_comp K₀.subtype K.subtype hK₀.contMDiff hK,
      ContinuousLinearMap.comp_apply, hX, hW]
    exact hZ
  have hfixed (k : K₀) : θ (j k).val = (j k).val :=
    (mem_cartanFixedSubgroup θ k.val.val).mp k.val.property
  obtain ⟨c, hc, hcs, hck, hblock⟩ :=
    exists_orthogonalCompactProductCover F hF (fun k ↦ hform (j k))
      (fun k ↦ (typeBMatrixHom_on_originalIdentityComponent_inverseTranspose
        G θ hs hi r f hf d hd hneg).2 (j k) (hfixed k)) hinj hrange
  exact ⟨j, c, hji, hj, fun _ ↦ rfl, hc, hcs, hck, hblock⟩

end Langlands.RealCoveringGroups
