import LanglandsLean.RepresentationTheory.RealCoveringGroups.MatrixGroupLieDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactProductProjection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecialOrthogonalConnected
import LieGroups.GraphIntegrationLocalDiffeomorph
import LieGroups.CoveringGroup

/-! # Covering of the compact factors in a split orthogonal realization -/

noncomputable section

open Matrix
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

variable {T J E H K : Type*} [Fintype T] [DecidableEq T] [Fintype J] [DecidableEq J]
  [Group K] [TopologicalSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H K] [LieGroup I ∞ K]

local notation "SO[" X "]" => (Matrix.specialOrthogonalGroup X ℝ : Type _)
local notation "𝔬[" X "]" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so X ℝ)
local notation "K₀" => (SO[T] × SO[J])
set_option quotPrecheck false in
local notation "I₀" => ModelWithCorners.prod 𝓘(ℝ, ↥𝔬[T]) 𝓘(ℝ, ↥𝔬[J])
local notation "Mat[" X "]" => Matrix X X ℝ
local notation "M" => Mat[T ⊕ J]
local notation "B" => LieAlgebra.Orthogonal.indefiniteDiagonal T J ℝ
local notation "𝔨" => GroupLieAlgebra I K
local notation "𝔨₀" => GroupLieAlgebra I₀ K₀

local instance orthogonalProductCoverSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

omit [CompleteSpace E] [LieGroup I ∞ K] in
private theorem mfderiv_matrix_entry {U : Type*} [Fintype U] [DecidableEq U]
    (p : K → Mat[U]) (hp : ContMDiff I 𝓘(ℝ, Mat[U]) ∞ p)
    (Z : TangentSpace I (1 : K)) (i j : U) :
    mfderiv I 𝓘(ℝ, ℝ) (fun k ↦ p k i j) (1 : K) Z =
      (mfderiv I 𝓘(ℝ, Mat[U]) p (1 : K) Z) i j := by
  let F : Mat[U] →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  have hF : ContMDiff 𝓘(ℝ, Mat[U]) 𝓘(ℝ, ℝ) ∞ F := F.contDiff.contMDiff
  have h := mfderiv_comp_apply_of_eq (I := I) (I' := 𝓘(ℝ, Mat[U])) (I'' := 𝓘(ℝ, ℝ))
    (x := (1 : K)) (f := p) (g := F) (hF.mdifferentiableAt (by simp))
    (hp.mdifferentiableAt (by simp)) (rfl : p 1 = p 1) Z
  rw [mfderiv_eq_fderiv, F.fderiv] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3800000 in
/-- The matrix differential of the compact projection is the block sum
of the matrix differentials of its two Cayley factors.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem matrixGroupLieDifferential_eq_compactProductBlocks
    (f : K →* Mˣ) (hf : ContMDiff I 𝓘(ℝ, M) ∞ f)
    (c : K →* K₀) (hc : ContMDiff I I₀ ∞ c)
    (hblock : ∀ g, (f g : M) = orthogonalProductBlockMatrix (c g))
    (Z : 𝔨) :
    let v := LieGroups.homLieDifferential (I := I) (J := I₀) c Z
    matrixGroupLieDifferential f hf Z =
      Matrix.fromBlocks ((2 : ℝ) • (v.1 : Mat[T])) 0 0 ((2 : ℝ) • (v.2 : Mat[J])) := by
  intro v
  let p (g : K) : Mat[T] := (c g).1.val
  let q (g : K) : Mat[J] := (c g).2.val
  have hc₁ : ContMDiff I 𝓘(ℝ, ↥𝔬[T]) ∞ (fun g ↦ (c g).1) := contMDiff_fst.comp hc
  have hc₂ : ContMDiff I 𝓘(ℝ, ↥𝔬[J]) ∞ (fun g ↦ (c g).2) := contMDiff_snd.comp hc
  have hp : ContMDiff I 𝓘(ℝ, Mat[T]) ∞ p := contMDiff_specialOrthogonalCayley_coe.comp hc₁
  have hq : ContMDiff I 𝓘(ℝ, Mat[J]) ∞ q := contMDiff_specialOrthogonalCayley_coe.comp hc₂
  have hd₁ : mfderiv I 𝓘(ℝ, ↥𝔬[T]) (fun g ↦ (c g).1) 1 Z = v.1 := by
    have h := mfderiv_comp_apply_of_eq (I := I) (I' := I₀) (I'' := 𝓘(ℝ, ↥𝔬[T]))
      (x := (1 : K)) (f := c) (g := Prod.fst) mdifferentiableAt_fst
      (hc.mdifferentiableAt (by simp)) c.map_one Z
    rw [mfderiv_fst] at h
    exact h
  have hd₂ : mfderiv I 𝓘(ℝ, ↥𝔬[J]) (fun g ↦ (c g).2) 1 Z = v.2 := by
    have h := mfderiv_comp_apply_of_eq (I := I) (I' := I₀) (I'' := 𝓘(ℝ, ↥𝔬[J]))
      (x := (1 : K)) (f := c) (g := Prod.snd) mdifferentiableAt_snd
      (hc.mdifferentiableAt (by simp)) c.map_one Z
    rw [mfderiv_snd] at h
    exact h
  have hdP : mfderiv I 𝓘(ℝ, Mat[T]) p 1 Z = (2 : ℝ) • (v.1 : Mat[T]) := by
    have h := mfderiv_comp_apply_of_eq (I := I) (I' := 𝓘(ℝ, ↥𝔬[T])) (I'' := 𝓘(ℝ, Mat[T]))
      (x := (1 : K)) (f := fun g ↦ (c g).1) (g := fun g : SO[T] ↦ g.val)
      ((contMDiff_specialOrthogonalCayley_coe (J := T)).mdifferentiableAt (by simp))
      (hc₁.mdifferentiableAt (by simp)) (show (c 1).1 = (1 : SO[T]) by simp) Z
    rw [mfderiv_specialOrthogonalCayley_coe_one, hd₁] at h
    exact h
  have hdQ : mfderiv I 𝓘(ℝ, Mat[J]) q 1 Z = (2 : ℝ) • (v.2 : Mat[J]) := by
    have h := mfderiv_comp_apply_of_eq (I := I) (I' := 𝓘(ℝ, ↥𝔬[J])) (I'' := 𝓘(ℝ, Mat[J]))
      (x := (1 : K)) (f := fun g ↦ (c g).2) (g := fun g : SO[J] ↦ g.val)
      ((contMDiff_specialOrthogonalCayley_coe (J := J)).mdifferentiableAt (by simp))
      (hc₂.mdifferentiableAt (by simp)) (show (c 1).2 = (1 : SO[J]) by simp) Z
    rw [mfderiv_specialOrthogonalCayley_coe_one, hd₂] at h
    exact h
  have hD (i j : T ⊕ J) :
      (matrixGroupLieDifferential f hf Z) i j =
        mfderiv I 𝓘(ℝ, ℝ) (fun k ↦ (f k : M) i j) 1 Z := by
    rw [matrixGroupLieDifferential_apply]
    exact (mfderiv_matrix_entry _ (Units.contMDiff_val.comp hf) Z i j).symm
  ext (i | i) (j | j)
  · rw [hD, show (fun k ↦ (f k : M) (.inl i) (.inl j)) = (fun k ↦ p k i j) from
      funext (fun k ↦ congrArg (fun A : M ↦ A (.inl i) (.inl j)) (hblock k))]
    exact (mfderiv_matrix_entry p hp Z i j).trans (congrArg (fun A : Mat[T] ↦ A i j) hdP)
  · rw [hD, show (fun k ↦ (f k : M) (.inl i) (.inr j)) = (fun _ ↦ (0 : ℝ)) from
      funext (fun k ↦ congrArg (fun A : M ↦ A (.inl i) (.inr j)) (hblock k)), mfderiv_const]
    rfl
  · rw [hD, show (fun k ↦ (f k : M) (.inr i) (.inl j)) = (fun _ ↦ (0 : ℝ)) from
      funext (fun k ↦ congrArg (fun A : M ↦ A (.inr i) (.inl j)) (hblock k)), mfderiv_const]
    rfl
  · rw [hD, show (fun k ↦ (f k : M) (.inr i) (.inr j)) = (fun k ↦ q k i j) from
      funext (fun k ↦ congrArg (fun A : M ↦ A (.inr i) (.inr j)) (hblock k))]
    exact (mfderiv_matrix_entry q hq Z i j).trans (congrArg (fun A : Mat[J] ↦ A i j) hdQ)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1900000 in
/-- If the compact matrix differential is injective and contains every
block-diagonal skew matrix, the compact projection covers the standard
special orthogonal product and has central kernel.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem exists_orthogonalCompactProductCover
    [FiniteDimensional ℝ E] [BoundarylessManifold I K] [T2Space K] [ConnectedSpace K]
    (f : K →* Mˣ) (hf : ContMDiff I 𝓘(ℝ, M) ∞ f)
    (hform : ∀ g, (f g : M)ᵀ * B * (f g : M) = B)
    (hunit : ∀ g, (f g : M)ᵀ * (f g : M) = 1)
    (hi : Function.Injective (matrixGroupLieDifferential f hf))
    (hr : ∀ (x : ↥𝔬[T]) (y : ↥𝔬[J]), ∃ Z : 𝔨,
      matrixGroupLieDifferential f hf Z = Matrix.fromBlocks x.val 0 0 y.val) :
    ∃ c : K →* K₀, IsLocalDiffeomorph I I₀ ∞ c ∧ Function.Surjective c ∧
      c.ker ≤ Subgroup.center K ∧ ∀ g, (f g : M) = orthogonalProductBlockMatrix (c g) := by
  obtain ⟨c, hc, hb⟩ := exists_orthogonalCompactProductProjection f hf hform hunit
  let dc := LieGroups.homLieDifferential (I := I) (J := I₀) c
  let F (v : 𝔨₀) : M :=
    Matrix.fromBlocks ((2 : ℝ) • (v.1 : Mat[T])) 0 0 ((2 : ℝ) • (v.2 : Mat[J]))
  have hF : Function.Injective F := by
    intro u v h
    obtain ⟨h₁, _, _, h₂⟩ := Matrix.fromBlocks_inj.mp h
    exact Prod.ext (Subtype.ext (smul_right_injective Mat[T] (by norm_num : (2 : ℝ) ≠ 0) h₁))
      (Subtype.ext (smul_right_injective Mat[J] (by norm_num : (2 : ℝ) ≠ 0) h₂))
  have hd (Z : 𝔨) : matrixGroupLieDifferential f hf Z = F (dc Z) :=
    matrixGroupLieDifferential_eq_compactProductBlocks f hf c hc hb Z
  have hdc : Function.Bijective dc := by
    constructor
    · intro X Y h
      exact hi ((hd X).trans ((congrArg F h).trans (hd Y).symm))
    · intro v
      obtain ⟨Z, hZ⟩ := hr ((2 : ℝ) • v.1) ((2 : ℝ) • v.2)
      exact ⟨Z, hF ((hd Z).symm.trans hZ)⟩
  let : PathConnectedSpace SO[T] := pathConnectedSpace_standardSpecialOrthogonal
  let : PathConnectedSpace SO[J] := pathConnectedSpace_standardSpecialOrthogonal
  let : IsTopologicalGroup K₀ := topologicalGroup_of_lieGroup I₀ ∞
  let : IsTopologicalGroup K := topologicalGroup_of_lieGroup I ∞
  have hl := LieGroups.isLocalDiffeomorph_hom_of_bijective_differential c hc hdc
  have hs := LieGroups.surjective_hom_of_isLocalHomeomorph c hl.isLocalHomeomorph
  have hcov := LieGroups.isCoveringMap_hom_of_isLocalHomeomorph c hl.isLocalHomeomorph hs
  exact ⟨c, hl, hs, LieGroups.ker_le_center_of_isCoveringMap c hcov, hb⟩

end Langlands.RealCoveringGroups
