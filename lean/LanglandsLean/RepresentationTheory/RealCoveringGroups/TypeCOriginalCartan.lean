import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticFamilyDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalAlgebraicFiniteCommonCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompatibleSplitCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRealLieSimplicity

/-! # The original split Cartan in symplectic coordinates -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme LieAlgebra LieModule Matrix
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

section Standard

variable {J₀ : Type*} [Fintype J₀] [DecidableEq J₀]

local notation "Mat" => Matrix (J₀ ⊕ J₀) (J₀ ⊕ J₀) ℝ
local notation "𝔰𝔭" => LieAlgebra.Symplectic.sp J₀ ℝ

private theorem neg_transpose_mem_symplectic (X : 𝔰𝔭) : -(X : Mat)ᵀ ∈ 𝔰𝔭 := by
  have h := X.property
  rw [← fromBlocks_toBlocks (X : Mat), fromBlocks_mem_symplecticLie_iff] at h
  rw [← fromBlocks_toBlocks (X : Mat), fromBlocks_transpose, fromBlocks_neg,
    fromBlocks_mem_symplecticLie_iff]
  obtain ⟨hD, hB, hC⟩ := h
  simp [hD, hB, hC]

private def symplecticCartanInvolution : 𝔰𝔭 ≃ₗ⁅ℝ⁆ 𝔰𝔭 where
  toFun X := ⟨-(X : Mat)ᵀ, neg_transpose_mem_symplectic X⟩
  invFun X := ⟨-(X : Mat)ᵀ, neg_transpose_mem_symplectic X⟩
  left_inv X := Subtype.ext (by simp)
  right_inv X := Subtype.ext (by simp)
  map_add' X Y := Subtype.ext (by simp [add_comm])
  map_smul' c X := Subtype.ext (by simp)
  map_lie' {X Y} := by
    apply Subtype.ext
    change -(((X : Mat) * (Y : Mat) - (Y : Mat) * (X : Mat))ᵀ) =
      (-(X : Mat)ᵀ) * (-(Y : Mat)ᵀ) - (-(Y : Mat)ᵀ) * (-(X : Mat)ᵀ)
    simp [transpose_mul, neg_sub]

private theorem symplecticCartanInvolution_negates_diagonal
    (X : @symplecticDiagonalCartan J₀ _ _) : symplecticCartanInvolution (X : 𝔰𝔭) = -(X : 𝔰𝔭) := by
  apply Subtype.ext
  change -(((X : 𝔰𝔭) : Mat)ᵀ) = -((X : 𝔰𝔭) : Mat)
  have h : ((X : 𝔰𝔭) : Mat).IsDiag := X.property
  rw [← h.diagonal_diag, diagonal_transpose]

private theorem lie_eq_zero_of_symplectic_diagonal (X Y : @symplecticDiagonalCartan J₀ _ _) :
    ⁅(X : 𝔰𝔭), (Y : 𝔰𝔭)⁆ = 0 := by
  apply Subtype.ext
  have hX : ((X : 𝔰𝔭) : Mat).IsDiag := X.property
  have hY : ((Y : 𝔰𝔭) : Mat).IsDiag := Y.property
  change ((X : 𝔰𝔭) : Mat) * ((Y : 𝔰𝔭) : Mat) - ((Y : 𝔰𝔭) : Mat) * ((X : 𝔰𝔭) : Mat) = 0
  rw [← hX.diagonal_diag, ← hY.diagonal_diag]
  exact sub_eq_zero.mpr (Matrix.commute_diagonal _ _).eq

end Standard

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup
  originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityAlgClosure isCartanSubalgebra_symplecticDiagonalCartan
  isTriangularizable_symplecticDiagonalCartan

local notation "R" => CommRingCat.of ℝ
local notation "Sℝ" => specOver ℝ ℝ
local notation "E" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Iₐ" G:arg => 𝓘(ℝ, E G)

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected G.X.hom]

local notation "𝔤" => GroupLieAlgebra (Iₐ G) (Sℝ ⟶ G.X)

local instance typeCOriginalCartanTopologicalGroup : IsTopologicalGroup (Sℝ ⟶ G.X) :=
  topologicalGroup_of_lieGroup (Iₐ G) ∞

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3800000 in
/-- For the original split symplectic Lie type, one Lie equivalence
sends the prescribed Cartan to the diagonal matrices and intertwines
the differential of the prescribed Cartan involution with negative transpose.

Blueprint: unitary_shimura.symplectic_matrix_cartan
-/
theorem exists_typeCLieEquiv_matching_originalCartan
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (Sℝ ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hs : ContMDiff (Iₐ G) (Iₐ G) ∞ θ) (hi : ContMDiff (Iₐ G) (Iₐ G) ∞ θ.symm)
    {r : ℕ} (e₀ : LieAlgebra.Symplectic.sp (Fin r) ℝ ≃ₗ⁅ℝ⁆ 𝔤)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤]
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : 𝔤) = -(X : 𝔤))
    (hab : ∀ X Y : a, ⁅(X : 𝔤), (Y : 𝔤)⁆ = 0) :
    let J := Fin r ⊕ Fin r
    let M := Matrix J J ℝ
    ∃ d : 𝔤 ≃ₗ⁅ℝ⁆ LieAlgebra.Symplectic.sp (Fin r) ℝ,
      (∀ X, (d (mulAutDifferential θ hs hi X) : M) = -(d X : M)ᵀ) ∧
      ∀ H : 𝔤, H ∈ a ↔ (d H : M).IsDiag := by
  intro J M
  let L := LieAlgebra.Symplectic.sp (Fin r) ℝ
  let c : LieSubalgebra ℝ L := symplecticDiagonalCartan
  let ξ : L ≃ₗ⁅ℝ⁆ L := symplecticCartanInvolution
  let : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ))
  let : IsAlgebraicGroup G.X.left (Spec R) :=
    { toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
      toLocallyOfFiniteType := inferInstance }
  let : CompactSpace (cartanFixedSubgroup θ) :=
    cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hθ hc
  have hinv : Function.Involutive θ := by
    have h : ϑ.hom.hom ≫ ϑ.hom.hom = 𝟙 G.X := congrArg (fun g : G ⟶ G ↦ g.hom.hom) hϑ
    intro x
    rw [hθ (θ x), hθ x, Category.assoc, h, Category.comp_id]
  have hpos : (cartanForm (derivedLieEquiv ξ)).toQuadraticMap.PosDef :=
    posDef_derived_cartanForm_of_faithful_matrix ξ (LieAlgebra.Symplectic.sp (Fin r) ℝ).incl
      Subtype.val_injective (fun _ ↦ rfl)
  obtain ⟨_, _, _, ρ, hρ, hρi, hρθ⟩ := exists_original_algebraic_cartan_realization G ϑ hϑ θ hθ hc
  obtain ⟨_, _, e, _, _, _, hθe, hmap⟩ :=
    exists_original_localLieEquiv_matching_cartan θ hs hi hinv ρ hρ hρi hρθ
      ξ ξ.left_inv hpos c a symplecticCartanInvolution_negates_diagonal ha
      lie_eq_zero_of_symplectic_diagonal hab e₀
  refine ⟨e.symm, ?_, ?_⟩
  · intro X
    have h := congrArg e.symm (hθe (e.symm X))
    rw [e.symm_apply_apply, e.apply_symm_apply] at h
    exact congrArg Subtype.val h.symm
  · intro H
    change H ∈ a ↔ e.symm H ∈ c
    rw [← hmap]
    constructor
    · rintro ⟨X, hX, rfl⟩
      change e.symm (e X) ∈ c
      rwa [e.symm_apply_apply]
    · intro h
      exact ⟨e.symm H, h, e.apply_symm_apply H⟩


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4100000 in
/-- The symplectic real group isomorphism can be chosen to have
a differential intertwining the Cartan involutions and mapping the
specified split Cartan Lie algebra to the diagonal Lie algebra. -/
theorem exists_typeCOriginal_symplectic_equiv_matching_cartan
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (Sℝ ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hs : ContMDiff (Iₐ G) (Iₐ G) ∞ θ) (hi : ContMDiff (Iₐ G) (Iₐ G) ∞ θ.symm)
    {r : ℕ} (eSp : (Sℝ ⟶ G.X) ≃ₜ* Matrix.symplecticGroup (Fin r) ℝ)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤]
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : 𝔤) = -(X : 𝔤))
    (hab : ∀ X Y : a, ⁅(X : 𝔤), (Y : 𝔤)⁆ = 0) :
    let J := Fin r ⊕ Fin r
    let M := Matrix J J ℝ
    ∃ (eG : (Sℝ ⟶ G.X) ≃ₜ* Matrix.symplecticGroup (Fin r) ℝ)
      (d : 𝔤 ≃ₗ⁅ℝ⁆ LieAlgebra.Symplectic.sp (Fin r) ℝ),
      (∀ X : 𝔤, (d (mulAutDifferential θ hs hi X) : M) = -(d X : M)ᵀ) ∧
      (∀ H : 𝔤, H ∈ a ↔ (d H : M).IsDiag) ∧
      (∀ (X : 𝔤) (t : ℝ), (eG (lieGroupExp (I := Iₐ G) (t • X)) : M) =
        NormedSpace.exp (t • (d X : M))) := by
  intro J M
  let L := LieAlgebra.Symplectic.sp (Fin r) ℝ
  let c : LieSubalgebra ℝ L := symplecticDiagonalCartan
  let ξ : L ≃ₗ⁅ℝ⁆ L := symplecticCartanInvolution
  let : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ))
  let : IsAlgebraicGroup G.X.left (Spec R) :=
    { toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
      toLocallyOfFiniteType := inferInstance }
  let : CompactSpace (cartanFixedSubgroup θ) :=
    cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hθ hc
  have hinv : Function.Involutive θ := by
    have h : ϑ.hom.hom ≫ ϑ.hom.hom = 𝟙 G.X := congrArg (fun g : G ⟶ G ↦ g.hom.hom) hϑ
    intro x
    rw [hθ (θ x), hθ x, Category.assoc, h, Category.comp_id]
  have hpos : (cartanForm (derivedLieEquiv ξ)).toQuadraticMap.PosDef :=
    posDef_derived_cartanForm_of_faithful_matrix ξ (LieAlgebra.Symplectic.sp (Fin r) ℝ).incl
      Subtype.val_injective (fun _ ↦ rfl)
  obtain ⟨_, _, _, ρ, hρ, hρi, hρθ⟩ := exists_original_algebraic_cartan_realization G ϑ hϑ θ hθ hc
  let : CompleteSpace (E G) := FiniteDimensional.complete ℝ _
  obtain ⟨d₀, hd₀⟩ := exists_symplecticLieEquiv_of_continuous_group_iso (Iₐ G) eSp
  obtain ⟨Y, u, e, _, _, he, hθe, hmap⟩ :=
    exists_original_localLieEquiv_matching_cartan θ hs hi hinv ρ hρ hρi hρθ
      ξ ξ.left_inv hpos c a symplecticCartanInvolution_negates_diagonal ha
      lie_eq_zero_of_symplectic_diagonal hab d₀.symm
  let g := lieGroupExp (I := Iₐ G) (Y : 𝔤)
  let j := g * (u : Sℝ ⟶ G.X)⁻¹
  let C : (Sℝ ⟶ G.X) ≃ₜ* (Sℝ ⟶ G.X) :=
    { toMulEquiv := MulAut.conj j
      continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
      continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const }
  have hcj : ContMDiff (Iₐ G) (Iₐ G) ∞ (MulAut.conj j : (Sℝ ⟶ G.X) → _) :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hAdj (X : 𝔤) : d₀ (LieGroups.lieAdjoint (I := Iₐ G) j X) = e.symm X := by
    have h := he (e.symm X)
    rw [e.apply_symm_apply] at h
    change X = LieGroups.lieAdjoint (I := Iₐ G) (u : Sℝ ⟶ G.X)
      ((LieGroups.lieAdjointEquiv (I := Iₐ G) g).symm (d₀.symm (e.symm X))) at h
    rw [← LieGroups.lieAdjointEquiv_inv] at h
    have hh := congrArg (fun W : 𝔤 ↦ d₀ (LieGroups.lieAdjoint (I := Iₐ G) j W)) h
    change d₀ (LieGroups.lieAdjoint (I := Iₐ G) j X) = d₀
      (LieGroups.lieAdjoint (I := Iₐ G) j (LieGroups.lieAdjoint (I := Iₐ G) (u : Sℝ ⟶ G.X)
        (LieGroups.lieAdjoint (I := Iₐ G) g⁻¹ (d₀.symm (e.symm X))))) at hh
    rw [← ContinuousLinearMap.comp_apply, ← LieGroups.lieAdjoint_mul,
      ← ContinuousLinearMap.comp_apply, ← LieGroups.lieAdjoint_mul] at hh
    have hj : j * (u : Sℝ ⟶ G.X) * g⁻¹ = 1 := by simp [j, mul_assoc]
    simpa only [hj, LieGroups.lieAdjoint_one, ContinuousLinearMap.id_apply, d₀.apply_symm_apply]
      using hh
  have hExp (X : 𝔤) (t : ℝ) : ((C.trans eSp) (lieGroupExp (I := Iₐ G) (t • X)) : M) =
      NormedSpace.exp (t • (e.symm X : M)) := by
    change (eSp ((MulAut.conj j).toMonoidHom (lieGroupExp (I := Iₐ G) (t • X))) : M) = _
    rw [lieGroupExp_naturality (MulAut.conj j).toMonoidHom hcj]
    change (eSp (lieGroupExp (I := Iₐ G) (LieGroups.lieAdjoint (I := Iₐ G) j (t • X))) : M) = _
    rw [map_smul, hd₀, hAdj]
  refine ⟨C.trans eSp, e.symm, ?_, ?_, hExp⟩
  · intro X
    have h := congrArg e.symm (hθe (e.symm X))
    rw [e.symm_apply_apply, e.apply_symm_apply] at h
    exact congrArg Subtype.val h.symm
  · intro H
    change H ∈ a ↔ e.symm H ∈ c
    rw [← hmap]
    constructor
    · rintro ⟨X, hX, rfl⟩
      change e.symm (e X) ∈ c
      rwa [e.symm_apply_apply]
    · intro h
      exact ⟨e.symm H, h, e.apply_symm_apply H⟩

end Langlands.RealCoveringGroups
