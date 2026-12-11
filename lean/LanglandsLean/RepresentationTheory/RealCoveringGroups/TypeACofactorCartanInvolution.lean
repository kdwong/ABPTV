import LanglandsLean.RepresentationTheory.RealCoveringGroups.MatrixInverseTransposeDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecialLinearCofactorChart
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicMatrixPolar
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactCayleyAtlas
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DoubleCoverBaseEquivalence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorCompactOrbit

/-! # The special-linear Cartan involution and its compact covering preimage -/

noncomputable section

open Matrix
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

section CofactorInvolution

open scoped Matrix.Norms.Operator

open scoped SpecialLinearCofactor
variable {J : Type*} [Fintype J] [DecidableEq J]

local notation "M" => Matrix J J ℝ
local notation "SL" => Matrix.SpecialLinearGroup J ℝ
local notation "S" => specialLinearCofactorSpace
local notation "Iₗ" j => 𝓘(ℝ, ↥(S j))
local notation "Iₘ" => 𝓘(ℝ, M)

private theorem sl_transpose_inv (g : SL) : (g⁻¹).transpose = g.transpose⁻¹ := by
  apply Subtype.ext
  exact Matrix.adjugate_transpose g.val

private theorem sl_inverse_transpose_involutive (g : SL) :
    (((g⁻¹).transpose)⁻¹).transpose = g := by
  rw [← sl_transpose_inv g⁻¹, inv_inv]
  apply Subtype.ext
  exact Matrix.transpose_transpose g.val

/-- The inverse-transpose automorphism of the real special linear group.

Blueprint: unitary_shimura.special_linear_cofactor_chart
-/
def typeAInverseTranspose : MulAut SL where
  toFun g := (g⁻¹).transpose
  invFun g := (g⁻¹).transpose
  left_inv := sl_inverse_transpose_involutive
  right_inv := sl_inverse_transpose_involutive
  map_mul' g h := by
    rw [_root_.mul_inv_rev]
    apply Subtype.ext
    exact Matrix.transpose_mul _ _

/-- A determinant-one matrix is fixed by inverse transpose exactly when it is orthogonal.

Blueprint: unitary_shimura.special_linear_cofactor_chart
-/
theorem typeAInverseTranspose_fixed_iff (g : SL) :
    typeAInverseTranspose g = g ↔ g.val ∈ Matrix.specialOrthogonalGroup J ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  change (g⁻¹).transpose = g ↔ g.valᵀ * g.val = 1 ∧ g.val.det = 1
  rw [sl_transpose_inv, inv_eq_iff_mul_eq_one]
  exact ⟨fun h ↦ ⟨congrArg (fun a : SL ↦ a.val) h, g.property⟩, fun h ↦ Subtype.ext h.1⟩

/-- The inverse-transpose automorphism is smooth in the cofactor atlas.

Blueprint: unitary_shimura.special_linear_cofactor_chart
-/
theorem contMDiff_typeAInverseTranspose (j : J) :
    ContMDiff (Iₗ j) (Iₗ j) ∞ (typeAInverseTranspose (J := J)) := by
  apply contMDiff_into_specialLinearCofactor_of_entries j
  intro a b
  exact (contMDiff_specialLinearCofactor_entry j b a).comp (contMDiff_inv (Iₗ j) ∞)

/-- The inverse of the inverse-transpose automorphism is smooth.

Blueprint: unitary_shimura.special_linear_cofactor_chart
-/
theorem contMDiff_typeAInverseTranspose_symm (j : J) :
    ContMDiff (Iₗ j) (Iₗ j) ∞ (typeAInverseTranspose (J := J)).symm :=
  contMDiff_typeAInverseTranspose j

local instance typeACofactorInvolutionMatrixChartedSpace : ChartedSpace M M := chartedSpaceSelf M

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The differential of inverse transpose is negative transpose in matrix coordinates.

Blueprint: unitary_shimura.special_linear_cofactor_chart
-/
theorem typeACofactorInverseTranspose_mfderiv_matrix (j : J)
    (D : GroupLieAlgebra (Iₗ j) SL ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl J ℝ)
    (hD : ∀ X : GroupLieAlgebra (Iₗ j) SL,
      (D X : M) = ((show S j from X) : M) - ((show S j from X) : M).trace • Matrix.single j j 1)
    (X : GroupLieAlgebra (Iₗ j) SL) :
    (D (mfderiv (Iₗ j) (Iₗ j) (typeAInverseTranspose (J := J)) 1 X) : M) = -(D X : M)ᵀ := by
  let m : SL → M := fun g ↦ g.val
  let T : M →L[ℝ] M := (Matrix.transposeLinearEquiv J J ℝ ℝ).toLinearMap.toContinuousLinearMap
  have hd (Y : GroupLieAlgebra (Iₗ j) SL) : mfderiv (Iₗ j) Iₘ m 1 Y = (D Y : M) :=
    (mfderiv_specialLinearCofactor_val_one_apply j (show S j from Y)).trans (hD Y).symm
  have h := mfderiv_comp_inv_linear (I := Iₗ j) m (contMDiff_specialLinearCofactor_val j) T
    (typeAInverseTranspose (J := J)) (contMDiff_typeAInverseTranspose j)
    (map_one typeAInverseTranspose) (fun _ ↦ rfl) X
  simpa [hd, T] using h

end CofactorInvolution

section CompactCover

open scoped MatrixOrder Matrix.Norms.L2Operator

variable {n : ℕ}
local notation "J" => Fin n
local notation "Mat" => Matrix J J ℝ
local notation "G" => Matrix.SpecialLinearGroup J ℝ
local notation "K" => specialLinearOrthogonalSubgroup J
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ

set_option backward.isDefEq.respectTransparency false in
/-- The inverse image of the orthogonal subgroup of the real special
linear group is connected in every connected double cover. -/
theorem connectedSpace_typeA_coveredCompact
    {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [ConnectedSpace E]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (hp : IsCoveringMap (C.proj : E → G)) : ConnectedSpace (C.preimage K) := by
  letI : IsTopologicalGroup G := Matrix.SpecialLinearGroup.topologicalGroup
  let r : G →* Matˣ := Matrix.SpecialLinearGroup.toGL
  have hθ (g : G) : (r (typeAInverseTranspose g)⁻¹ : Mat) = star (r g : Mat) := by
    change (((typeAInverseTranspose («J» := J) g)⁻¹).val : Mat) = g.valᵀ
    rw [← map_inv]
    change (((g⁻¹)⁻¹).val : Mat)ᵀ = g.valᵀ
    rw [inv_inv]
  obtain ⟨d, hd, _, _, hpolar, hfix⟩ := exists_squarePolarFactor_of_positive_roots r
    Topology.IsEmbedding.subtypeVal typeAInverseTranspose hθ (fun _ ↦ True) (fun x hx ↦
      ⟨⟨CFC.sqrt x.val, by simpa [r, x.property] using hx.posSemidef.det_sqrt⟩,
        trivial, rfl⟩)
  exact connectedSpace_cover_preimage_of_square_polar_factor C hp K d hd
    (fun g ↦ ⟨⟨(g * (d g ^ 2)⁻¹).val, (typeAInverseTranspose_fixed_iff _).mp (hpolar g)⟩, rfl⟩)
    (fun g hg ↦ by
      obtain ⟨x, rfl⟩ := hg
      exact hfix _ ((typeAInverseTranspose_fixed_iff _).mpr x.property))

/-- The finite Cartan intersection, viewed inside the orthogonal
subgroup, is exactly the subgroup of determinant-one diagonal signs. -/
theorem typeA_diagonalCartan_comap_specialOrthogonal :
    (specialLinearDiagonalCartan J).comap (specialOrthogonalToSpecialLinear J) =
      (diagonalSignsToSpecialOrthogonal (ι := J)).range := by
  ext g; rw [mem_diagonalSignsToSpecialOrthogonal_range_iff]
  change (∃ a : J → ℝ, g.val = Matrix.diagonal a) ↔ _
  constructor
  · rintro ⟨a, ha⟩ d _ _
    rw [ha]; exact Matrix.commute_diagonal _ _
  · intro h
    obtain ⟨d, _, hd⟩ := (specialOrthogonal_commute_positive_diagonal_iff g.val).mp ⟨g.property, h⟩
    exact ⟨fun i ↦ ((d i : ℤ) : ℝ), hd⟩

variable {E : Type*} [Group E]

/-- The projection of the actual compact inverse image, with target
written as the special orthogonal matrix group. -/
def typeACompactOrthogonalCover (C : RealCoveringGroup.AlgebraicDoubleCover G E) :
    RealCoveringGroup.AlgebraicDoubleCover SO (C.preimage K) :=
  doubleCoverOfBaseEquiv (preimageCover C K)
    (specialOrthogonalEquivSpecialLinearOrthogonalSubgroup (ι := J)).symm

/-- The orthogonal target coordinates preserve the original matrix
projection on the compact inverse image. -/
@[simp] theorem typeACompactOrthogonalCover_project_in_ambient
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) (x : C.preimage K) :
    specialOrthogonalToSpecialLinear J ((typeACompactOrthogonalCover C).proj x) = C.proj x.val := by
  let e := specialOrthogonalEquivSpecialLinearOrthogonalSubgroup (ι := J)
  change (e (e.symm ((preimageCover C K).proj x))).val = _; rw [e.apply_symm_apply]
  rfl

/-- Identifying the linear compact group with the special orthogonal
group identifies the covered finite Cartan with the inverse image of
the determinant-one diagonal signs. -/
def typeACoveredCartanOrthogonalEquiv (C : RealCoveringGroup.AlgebraicDoubleCover G E) :
    C.preimage (specialLinearDiagonalCartan J ⊓ K) ≃*
      (typeACompactOrthogonalCover C).preimage (diagonalSignsToSpecialOrthogonal (ι := J)).range :=
  (Subgroup.subgroupOfEquivOfLe
    (inf_le_right : C.preimage (specialLinearDiagonalCartan J) ⊓ C.preimage K ≤ _)).symm.trans
    (MulEquiv.subgroupCongr ((Subgroup.inf_subgroupOf_right _ _).trans (by
      ext x
      rw [← typeA_diagonalCartan_comap_specialOrthogonal (n := n)]
      change C.proj x.val ∈ specialLinearDiagonalCartan J ↔
        specialOrthogonalToSpecialLinear J ((typeACompactOrthogonalCover C).proj x) ∈
          specialLinearDiagonalCartan J
      rw [typeACompactOrthogonalCover_project_in_ambient])))

end CompactCover

end Langlands.RealCoveringGroups
