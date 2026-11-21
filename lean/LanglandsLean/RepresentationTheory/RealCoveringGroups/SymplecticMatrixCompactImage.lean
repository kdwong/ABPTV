import LanglandsLean.RepresentationTheory.RealCoveringGroups.MatrixGroupLieDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticCenter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixDifferential

/-! # Compact images of compatible symplectic matrix homomorphisms -/

noncomputable section

open Matrix LieGroups
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "M" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ
local notation "𝔰𝔭" => LieAlgebra.Symplectic.sp ι ℝ

/-- A symplectic matrix centralizing the symplectic Lie algebra is the
identity or its negative.

Blueprint: unitary_shimura.symplectic_matrix_cartan
-/
theorem eq_one_or_neg_one_of_commutes_symplecticLie (i₀ : ι)
    (g : symplecticGroup ι ℝ) (h : ∀ X : M, X ∈ 𝔰𝔭 → Commute g.val X) :
    g.val = 1 ∨ g.val = -1 := by
  apply eq_one_or_neg_one_of_commutes_symplectic_unipotent_blocks i₀ g
  · intro S hS
    have hm : fromBlocks 0 S 0 0 ∈ 𝔰𝔭 :=
      (fromBlocks_mem_symplecticLie_iff 0 S 0 0).mpr (by simp [hS])
    have hU : (fromBlocks 1 S 0 1 : M) = 1 + fromBlocks 0 S 0 0 := by
      rw [← fromBlocks_one, fromBlocks_add]
      simp
    rw [hU]
    exact (Commute.one_right _).add_right (h _ hm)
  · have hm : fromBlocks 0 0 (1 : Matrix ι ι ℝ) 0 ∈ 𝔰𝔭 :=
      (fromBlocks_mem_symplecticLie_iff 0 0 1 0).mpr (by simp)
    have hL : (fromBlocks 1 0 1 1 : M) = 1 + fromBlocks 0 0 1 0 := by
      rw [← fromBlocks_one, fromBlocks_add]
      simp
    rw [hL]
    exact (Commute.one_right _).add_right (h _ hm)

set_option backward.isDefEq.respectTransparency false in
/-- A symplectic matrix whose adjoint action commutes with transpose
on the symplectic Lie algebra preserves the Euclidean form.

Blueprint: unitary_shimura.symplectic_matrix_cartan
-/
theorem symplecticMatrix_transpose_mul_eq_one_of_conjugation_transpose
    (i₀ : ι) (U : Mˣ) (hU : (U : M) ∈ symplecticGroup ι ℝ)
    (h : ∀ X : M, X ∈ 𝔰𝔭 →
      ((U : M) * X * (↑(U⁻¹) : M))ᵀ = (U : M) * Xᵀ * (↑(U⁻¹) : M)) :
    (U : M)ᵀ * (U : M) = 1 := by
  let T : M := (U : M)ᵀ * (U : M)
  have ht : T ∈ symplecticGroup ι ℝ := mul_mem (SymplecticGroup.transpose_mem hU) hU
  have hts : Tᵀ = T := by simp [T, transpose_mul]
  have hcomm (X : M) (hX : X ∈ 𝔰𝔭) : Commute T X := by
    have hx := h X hX
    rw [transpose_mul, transpose_mul] at hx
    have hc : T * Xᵀ = Xᵀ * T := by
      calc
        T * Xᵀ = (U : M)ᵀ * ((U : M) * Xᵀ * (↑(U⁻¹) : M)) * (U : M) := by
          simp only [T, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
        _ = (U : M)ᵀ * ((↑(U⁻¹) : M)ᵀ * (Xᵀ * (U : M)ᵀ)) * (U : M) := by rw [← hx]
        _ = Xᵀ * T := by
          rw [← Matrix.mul_assoc (U : M)ᵀ (↑(U⁻¹) : M)ᵀ, ← Matrix.transpose_mul,
            Units.inv_mul, transpose_one, Matrix.one_mul, Matrix.mul_assoc]
    have hc' := congrArg Matrix.transpose hc
    change T * X = X * T
    simpa only [transpose_mul, transpose_transpose, hts] using hc'.symm
  rcases eq_one_or_neg_one_of_commutes_symplecticLie i₀ ⟨T, ht⟩ hcomm with h₁ | h₁
  · exact h₁
  · have hpos : 0 ≤ T (.inl i₀) (.inl i₀) := by
      simp only [T, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_nonneg fun x _ ↦ mul_self_nonneg ((U : M) x (.inl i₀))
    change T = -1 at h₁
    rw [h₁, Matrix.neg_apply, Matrix.one_apply_eq] at hpos
    norm_num at hpos

section Projection

variable {E H G E' H' G' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [Group G'] [TopologicalSpace G']
  [ChartedSpace H' G'] [LieGroup J ∞ G']

local notation "Iₘ" => 𝓘(ℝ, M)

local instance (priority := 2000) symplecticCompactImageMatrixTopology : TopologicalSpace M :=
  let n : NormedAddCommGroup M := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

local instance symplecticCompactImageMatrixComplete : CompleteSpace M := FiniteDimensional.complete ℝ M

local instance symplecticCompactImageRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
/-- Under the compatible Lie isomorphism, conjugation by the matrix
projection is the adjoint action of the original projection.

Blueprint: unitary_shimura.symplectic_matrix_cartan
-/
theorem symplecticMatrixHom_conjugation_eq_adjoint
    (p : G →* G') (hp : ContMDiff I J ∞ p)
    (hsurj : Function.Surjective (homLieDifferential (I := I) (J := J) p))
    (f : G →* Mˣ) (hf : ContMDiff I Iₘ ∞ f)
    (d : GroupLieAlgebra J G' ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (hD : ∀ X, matrixGroupLieDifferential f hf X = (d (homLieDifferential (I := I) (J := J) p X) : M))
    (g : G) (Y : GroupLieAlgebra J G') :
    (f g : M) * (d Y : M) * (↑((f g)⁻¹) : M) = (d (lieAdjoint (I := J) (p g) Y) : M) := by
  obtain ⟨Z, hZ⟩ := hsurj Y
  have h := hD (lieAdjoint (I := I) g Z)
  change unitsLieAlgebraEquiv (homLieDifferential (I := I) (J := Iₘ) f (lieAdjoint (I := I) g Z)) = _ at h
  rw [homLieDifferential_adjoint f hf, unitsLieAlgebraEquiv_lieAdjoint,
    homLieDifferential_adjoint p hp, hZ] at h
  change (f g : M) * matrixGroupLieDifferential f hf Z * (↑((f g)⁻¹) : M) = _ at h
  rwa [hD Z, hZ] at h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- A symplectic matrix projection with the indicated compatible
differential preserves the Euclidean form above the fixed subgroup
of the target involution.

Blueprint: unitary_shimura.symplectic_matrix_cartan
-/
theorem symplecticMatrixHom_orthogonal_of_fixed_projection (i₀ : ι)
    (p : G →* G') (hp : ContMDiff I J ∞ p)
    (hsurj : Function.Surjective (homLieDifferential (I := I) (J := J) p))
    (f : G →* Mˣ) (hf : ContMDiff I Iₘ ∞ f)
    (d : GroupLieAlgebra J G' ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (hD : ∀ X, matrixGroupLieDifferential f hf X = (d (homLieDifferential (I := I) (J := J) p X) : M))
    (θ : MulAut G') (hs : ContMDiff J J ∞ θ) (hi : ContMDiff J J ∞ θ.symm)
    (hθd : ∀ X, (d (mulAutDifferential θ hs hi X) : M) = -(d X : M)ᵀ)
    (g : G) (hform : (f g : M) ∈ symplecticGroup ι ℝ) (hfix : θ (p g) = p g) :
    (f g : M)ᵀ * (f g : M) = 1 := by
  have hadj := symplecticMatrixHom_conjugation_eq_adjoint p hp hsurj f hf d hD g
  have hcomm (Y : GroupLieAlgebra J G') :
      mulAutDifferential θ hs hi (lieAdjoint (I := J) (p g) Y) =
        lieAdjoint (I := J) (p g) (mulAutDifferential θ hs hi Y) := by
    change homLieDifferential (I := J) (J := J) θ.toMonoidHom (lieAdjoint (I := J) (p g) Y) = _
    rw [homLieDifferential_adjoint θ.toMonoidHom hs]
    change lieAdjoint (I := J) (θ (p g)) (mulAutDifferential θ hs hi Y) = _
    rw [hfix]
  apply symplecticMatrix_transpose_mul_eq_one_of_conjugation_transpose i₀ (f g) hform
  intro X hX
  let Y := d.symm ⟨X, hX⟩
  have hY : (d Y : M) = X := congrArg Subtype.val (d.apply_symm_apply ⟨X, hX⟩)
  have h := congrArg (fun Z : GroupLieAlgebra J G' ↦ (d Z : M)) (hcomm Y)
  change (d (mulAutDifferential θ hs hi (lieAdjoint (I := J) (p g) Y)) : M) =
    (d (lieAdjoint (I := J) (p g) (mulAutDifferential θ hs hi Y)) : M) at h
  rw [hθd, ← hadj Y, ← hadj (mulAutDifferential θ hs hi Y), hθd, hY] at h
  simpa only [Matrix.mul_neg, Matrix.neg_mul, neg_inj] using h

end Projection

end Langlands.RealCoveringGroups
