import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalAlgebraicFiniteCommonCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompatibleSplitCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRealLieSimplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeADiagonalLieCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAMatrixDiagonalCartan
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # The original split Cartan in trace-zero matrix coordinates -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme LieAlgebra LieModule Matrix
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

section Standard

variable {J : Type*} [Fintype J] [DecidableEq J]

local notation "Mat" => Matrix J J ℝ
local notation "𝔰𝔩" => SpecialLinear.sl J ℝ
local notation "a₀" => typeADiagonalLieCartan (J := J)

private theorem neg_transpose_mem_specialLinear (X : 𝔰𝔩) : -(X : Mat)ᵀ ∈ 𝔰𝔩 := by
  have hX : (X : Mat).trace = 0 := X.property
  change (-(X : Mat)ᵀ).trace = 0
  rw [Matrix.trace_neg, Matrix.trace_transpose, hX, neg_zero]

private def typeASpecialLinearNegativeTranspose : 𝔰𝔩 ≃ₗ⁅ℝ⁆ 𝔰𝔩 where
  toFun X := ⟨-(X : Mat)ᵀ, neg_transpose_mem_specialLinear X⟩
  invFun X := ⟨-(X : Mat)ᵀ, neg_transpose_mem_specialLinear X⟩
  left_inv X := Subtype.ext (by simp)
  right_inv X := Subtype.ext (by simp)
  map_add' X Y := Subtype.ext (by simp [add_comm])
  map_smul' c X := Subtype.ext (by simp)
  map_lie' {X Y} := by
    apply Subtype.ext
    change -(((X : Mat) * (Y : Mat) - (Y : Mat) * (X : Mat))ᵀ) =
      (-(X : Mat)ᵀ) * (-(Y : Mat)ᵀ) - (-(Y : Mat)ᵀ) * (-(X : Mat)ᵀ)
    simp [transpose_mul, neg_sub]

private theorem typeASpecialLinearNegativeTranspose_diagonal (X : a₀) :
    typeASpecialLinearNegativeTranspose (X : 𝔰𝔩) = -(X : 𝔰𝔩) := by
  apply Subtype.ext
  change -(((X : 𝔰𝔩) : Mat)ᵀ) = -((X : 𝔰𝔩) : Mat)
  have h : ((X : 𝔰𝔩) : Mat).IsDiag := X.property
  rw [← h.diagonal_diag, Matrix.diagonal_transpose]

private theorem typeADiagonalLieCartan_lie_eq_zero (X Y : a₀) :
    ⁅(X : 𝔰𝔩), (Y : 𝔰𝔩)⁆ = 0 := by
  apply Subtype.ext
  have hX : ((X : 𝔰𝔩) : Mat).IsDiag := X.property
  have hY : ((Y : 𝔰𝔩) : Mat).IsDiag := Y.property
  change ((X : 𝔰𝔩) : Mat) * ((Y : 𝔰𝔩) : Mat) - ((Y : 𝔰𝔩) : Mat) * ((X : 𝔰𝔩) : Mat) = 0
  rw [← hX.diagonal_diag, ← hY.diagonal_diag]
  exact sub_eq_zero.mpr (Matrix.commute_diagonal _ _).eq

/-- Over the reals, the trace-zero matrix Lie algebra has nondegenerate
Killing form.

Blueprint: unitary_shimura.type_a_original_cartan
-/
theorem isKilling_typeASpecialLinear [Nonempty J] : IsKilling ℝ 𝔰𝔩 := by
  classical
  have hcenter : center ℝ 𝔰𝔩 = ⊥ := by
    apply bot_unique
    intro X hX
    have hc (Y : 𝔰𝔩) : ⁅Y, X⁆ = 0 :=
      (mem_maxTrivSubmodule ℝ 𝔰𝔩 𝔰𝔩 X).mp hX Y
    have hXdiag : (X : Mat).IsDiag := by
      change X ∈ a₀
      rw [← typeADiagonalLieCartan_isCartan.self_normalizing]
      exact ((a₀).mem_normalizer_iff' X).mpr fun Y _ ↦ by
        rw [hc]
        exact (a₀).zero_mem
    have hdiag : (X : Mat) = diagonal (X : Mat).diag := hXdiag.diagonal_diag.symm
    have hequal (i j : J) : (X : Mat) i i = (X : Mat) j j := by
      by_cases hij : i = j
      · rw [hij]
      · let E : 𝔰𝔩 := ⟨single i j (1 : ℝ), trace_single_eq_of_ne i j 1 hij⟩
        have hb : ⁅X, E⁆ = 0 := by rw [← lie_skew, hc, neg_zero]
        have he := congrArg (fun Y : 𝔰𝔩 ↦ (Y : Mat) i j) hb
        change ((X : Mat) * single i j (1 : ℝ) - single i j (1 : ℝ) * (X : Mat) : Mat) i j = 0 at he
        rw [hdiag, Matrix.sub_apply, diagonal_mul, mul_diagonal, single_apply_same,
          diag_apply, diag_apply, mul_one, one_mul] at he
        exact sub_eq_zero.mp he
    let j := Classical.choice (inferInstance : Nonempty J)
    have hd : (X : Mat).diag = fun _ ↦ (X : Mat) j j := funext (fun i ↦ hequal i j)
    have ht : (X : Mat).trace = 0 := X.property
    rw [hdiag, hd, trace_diagonal] at ht
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at ht
    have hj : (X : Mat) j j = 0 :=
      (mul_eq_zero.mp ht).resolve_left (by exact_mod_cast Fintype.card_ne_zero)
    change X = 0
    apply Subtype.ext
    rw [hdiag, hd, hj]
    exact diagonal_zero
  let ξ : 𝔰𝔩 ≃ₗ⁅ℝ⁆ 𝔰𝔩 := typeASpecialLinearNegativeTranspose
  have hp := posDef_derived_cartanForm_of_faithful_matrix ξ (𝔰𝔩).incl
    Subtype.val_injective (fun _ ↦ rfl)
  have hr := hasCentralRadical_of_posDef_derived_cartanForm ξ hp
  exact (hasTrivialRadical_iff_isKilling ℝ 𝔰𝔩).mp ⟨hr.radical_eq_center.trans hcenter⟩

set_option backward.isDefEq.respectTransparency false in
/-- The trace-zero diagonal Cartan acts triangularizably on the
trace-zero matrix Lie algebra over the reals.

Blueprint: unitary_shimura.type_a_original_cartan
-/
theorem isTriangularizable_typeADiagonalLieCartan : IsTriangularizable ℝ a₀ 𝔰𝔩 := by
  refine ⟨fun H ↦ ?_⟩
  let f := toEnd ℝ Mat Mat ((H : 𝔰𝔩) : Mat)
  have hstable (X : Mat) (hX : X ∈ (𝔰𝔩).toSubmodule) : f X ∈ (𝔰𝔩).toSubmodule :=
    (𝔰𝔩).lie_mem (H : 𝔰𝔩).property hX
  let E : Mat ≃ₗ⁅ℝ⁆ Mat := LieEquiv.refl
  let d := (typeAMatrixDiagonalCartan J).comap E.toLieHom
  let h : d := ⟨((H : 𝔰𝔩) : Mat), H.property⟩
  let : IsTriangularizable ℝ d Mat := isTriangularizable_typeAMatrixDiagonalCartan_comap E
  have hspan := IsTriangularizable.maxGenEigenspace_eq_top (R := ℝ) (M := Mat) h
  exact Module.End.genEigenspace_restrict_eq_top hstable hspan

end Standard

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup
  originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityAlgClosure typeADiagonalLieCartan_isCartan
  isTriangularizable_typeADiagonalLieCartan

local notation "R" => CommRingCat.of ℝ
local notation "Sℝ" => specOver ℝ ℝ
local notation "E" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Iₐ" G:arg => 𝓘(ℝ, E G)

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected G.X.hom]

local notation "𝔤" => GroupLieAlgebra (Iₐ G) (Sℝ ⟶ G.X)

local instance typeAOriginalCartanTopologicalGroup : IsTopologicalGroup (Sℝ ⟶ G.X) :=
  topologicalGroup_of_lieGroup (Iₐ G) ∞

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3800000 in
/-- One trace-zero matrix realization identifies the prescribed original
split Cartan with the diagonal Cartan and intertwines the differential
of the prescribed Cartan involution with negative transpose.

Blueprint: unitary_shimura.type_a_original_cartan
-/
theorem exists_typeALieEquiv_matching_originalCartan
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (Sℝ ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hs : ContMDiff (Iₐ G) (Iₐ G) ∞ θ) (hi : ContMDiff (Iₐ G) (Iₐ G) ∞ θ.symm)
    {r : ℕ} (e₀ : SpecialLinear.sl (Fin r) ℝ ≃ₗ⁅ℝ⁆ 𝔤)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤]
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : 𝔤) = -(X : 𝔤))
    (hab : ∀ X Y : a, ⁅(X : 𝔤), (Y : 𝔤)⁆ = 0) :
    let M := Matrix (Fin r) (Fin r) ℝ
    ∃ d : 𝔤 ≃ₗ⁅ℝ⁆ SpecialLinear.sl (Fin r) ℝ,
      (∀ X, (d (mulAutDifferential θ hs hi X) : M) = -(d X : M)ᵀ) ∧
      ∀ H : 𝔤, H ∈ a ↔ (d H : M).IsDiag := by
  intro M
  let L := SpecialLinear.sl (Fin r) ℝ
  let c : LieSubalgebra ℝ L := typeADiagonalLieCartan
  let ξ : L ≃ₗ⁅ℝ⁆ L := typeASpecialLinearNegativeTranspose
  let : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ (SpecialLinear.sl (Fin r) ℝ))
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
    posDef_derived_cartanForm_of_faithful_matrix ξ L.incl Subtype.val_injective (fun _ ↦ rfl)
  obtain ⟨_, _, _, ρ, hρ, hρi, hρθ⟩ := exists_original_algebraic_cartan_realization G ϑ hϑ θ hθ hc
  obtain ⟨_, _, e, _, _, _, hθe, hmap⟩ :=
    exists_original_localLieEquiv_matching_cartan θ hs hi hinv ρ hρ hρi hρθ
      ξ ξ.left_inv hpos c a typeASpecialLinearNegativeTranspose_diagonal ha
      typeADiagonalLieCartan_lie_eq_zero hab e₀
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

end Langlands.RealCoveringGroups
