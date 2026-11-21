import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicMatrixPolar
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACofactorCartanInvolution
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactCayleyAtlas
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralDoubleCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DoubleCoverBaseEquivalence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroupLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorCompactOrbit

/-! # The compact inverse image in a double cover of the real special linear group -/

noncomputable section

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {n : ℕ}
local notation "J" => Fin n
local notation "Mat" => Matrix J J ℝ
local notation "G" => Matrix.SpecialLinearGroup J ℝ
local notation "K" => specialLinearOrthogonalSubgroup J
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ

private theorem det_matrix_sqrt_eq_one (a : Mat) (ha : 0 ≤ a) (hdet : a.det = 1) :
    (CFC.sqrt a).det = 1 := by
  have hn : 0 ≤ (CFC.sqrt a).det := (CFC.sqrt_nonneg a).posSemidef.det_nonneg
  have hs : (CFC.sqrt a).det ^ 2 = 1 := by
    rw [pow_two, ← Matrix.det_mul, ← pow_two, CFC.sq_sqrt a ha, hdet]
  nlinarith

/-- The positive square root of the positive factor in the special
linear polar decomposition. Its square gives the orthogonal retraction. -/
theorem exists_typeA_compact_squarePolarFactor :
    ∃ d : G → G, Continuous d ∧ (∀ g, 0 ≤ (d g).val) ∧
      (∀ g, g * (d g ^ 2)⁻¹ ∈ K) ∧ (∀ g ∈ K, d g = 1) := by
  let a (g : G) : Mat := (g.val : Mat)ᵀ * g.val
  have ha (g : G) : 0 ≤ a g := by
    change 0 ≤ star (g.val : Mat) * g.val
    exact star_mul_self_nonneg _
  have hadet (g : G) : (a g).det = 1 := by
    simp only [a, det_mul, det_transpose, g.property, mul_one]
  let b (g : G) : Mat := CFC.sqrt (a g)
  have hb (g : G) : 0 ≤ b g := CFC.sqrt_nonneg _
  let d (g : G) : G := ⟨CFC.sqrt (b g), det_matrix_sqrt_eq_one (b g) (hb g)
    (det_matrix_sqrt_eq_one (a g) (ha g) (hadet g))⟩
  have hca : Continuous a := by
    have hval : Continuous (fun g : G ↦ (g.val : Mat)) := continuous_subtype_val
    change Continuous (fun g : G ↦ star (g.val : Mat) * g.val)
    exact hval.star.mul hval
  have hcb : Continuous b := continuous_matrix_sqrt_comp a hca ha
  have hcd : Continuous d := (continuous_matrix_sqrt_comp b hcb hb).subtype_mk _
  refine ⟨d, hcd, fun g ↦ CFC.sqrt_nonneg (b g), ?_, ?_⟩
  · intro g
    let u := d g ^ 2
    have hu : (u.val : Mat) = b g := CFC.sq_sqrt _ (hb g)
    have huH : (u.val : Mat)ᵀ = u.val := by
      rw [hu]
      exact (hb g).posSemidef.isHermitian.eq
    have huH' : u.transpose = u := Subtype.ext huH
    have hu2 : (u.val : Mat) * u.val = a g := by
      rw [hu, ← pow_two]
      exact CFC.sq_sqrt _ (ha g)
    have h := (Matrix.mem_specialOrthogonalGroup_iff (A := (g * u⁻¹).val)).mpr
      ⟨(Matrix.mem_orthogonalGroup_iff' J ℝ).mpr (by
        change ((g.val : Mat) * (u⁻¹).val)ᵀ * (g.val * (u⁻¹).val) = 1
        have ht : ((u⁻¹).val : Mat)ᵀ = (u⁻¹).val := by
          have ht' : (u⁻¹).transpose = u⁻¹ := by
            have H : (u⁻¹).transpose = u.transpose⁻¹ := Subtype.ext (Matrix.adjugate_transpose u.val)
            exact H.trans (congrArg Inv.inv huH')
          exact congrArg (fun x : G ↦ x.val) ht'
        rw [Matrix.transpose_mul, ht]
        calc
          _ = (u⁻¹).val * a g * (u⁻¹).val := by simp [a, mul_assoc]
          _ = (1 : Mat) := by
            rw [← hu2]
            change ((u⁻¹ * (u * u) * u⁻¹ : G).val : Mat) = 1
            rw [show u⁻¹ * (u * u) * u⁻¹ = 1 by group]
            rfl), (g * u⁻¹).property⟩
    exact ⟨⟨(g * u⁻¹).val, h⟩, rfl⟩
  · intro g hg
    obtain ⟨x, rfl⟩ := hg
    have h : a (specialOrthogonalToSpecialLinear J x) = 1 :=
      (Matrix.mem_orthogonalGroup_iff' J ℝ).mp
        (Matrix.mem_specialOrthogonalGroup_iff.mp x.property).1
    apply Subtype.ext
    simp [d, b, h]

/-- The inverse image of the orthogonal subgroup of the real special
linear group is connected in every connected double cover. -/
theorem connectedSpace_typeA_coveredCompact
    {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [ConnectedSpace E]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (hp : IsCoveringMap (C.proj : E → G)) : ConnectedSpace (C.preimage K) := by
  obtain ⟨d, hd, _, hpolar, hK⟩ := exists_typeA_compact_squarePolarFactor (n := n)
  exact connectedSpace_cover_preimage_of_square_polar_factor C hp K d hd hpolar hK

/-- Membership in the diagonal subgroup is equivalent to vanishing of
the off-diagonal matrix entries. -/
theorem typeA_mem_diagonalCartan_iff_isDiag (g : G) :
    g ∈ specialLinearDiagonalCartan J ↔ g.val.IsDiag := by
  change (∃ a : J → ℝ, g.val = Matrix.diagonal a) ↔ g.val.IsDiag
  constructor
  · rintro ⟨a, ha⟩
    rw [ha]
    exact Matrix.isDiag_diagonal a
  · intro hg
    exact ⟨g.val.diag, hg.diagonal_diag.symm⟩

/-- The finite Cartan intersection, viewed inside the orthogonal
subgroup, is exactly the subgroup of determinant-one diagonal signs. -/
theorem typeA_diagonalCartan_comap_specialOrthogonal :
    (specialLinearDiagonalCartan J).comap (specialOrthogonalToSpecialLinear J) =
      (diagonalSignsToSpecialOrthogonal (ι := J)).range := by
  ext g
  rw [mem_diagonalSignsToSpecialOrthogonal_range_iff]
  rw [Subgroup.mem_comap, typeA_mem_diagonalCartan_iff_isDiag]
  change g.val.IsDiag ↔ _
  constructor
  · intro hg a _ _
    show g.val * Matrix.diagonal a = Matrix.diagonal a * g.val
    rw [← hg.diagonal_diag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    exact funext fun i ↦ mul_comm _ _
  · intro h
    obtain ⟨d, _, hd⟩ := (specialOrthogonal_commute_positive_diagonal_iff g.val).mp ⟨g.property, h⟩
    rw [hd]
    exact Matrix.isDiag_diagonal _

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
  change (e (e.symm ((preimageCover C K).proj x))).val = _
  rw [e.apply_symm_apply]
  rfl

/-- The compact projection to the special orthogonal group is a covering
map in its matrix topology. -/
theorem typeACompactOrthogonalCover_isCoveringMap
    [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (hp : IsCoveringMap (C.proj : E → G)) :
    IsCoveringMap ((typeACompactOrthogonalCover C).proj : C.preimage K → SO) := by
  let f : SO ≃ₜ ↥K := specialOrthogonalHomeomorphSpecialLinearOrthogonalSubgroup
  let : CompactSpace K := compactSpace_typeACompactCayley
  let : CompactSpace (C.preimage K) := preimage_compactSpace C K hp
  have hf : IsLocalHomeomorph (f.symm : K → SO) := f.symm.isLocalHomeomorph
  have hq := (preimage_proj_isCoveringMap C K hp).isLocalHomeomorph
  apply isLocalHomeomorph_iff_isCoveringMap.mp
  exact hf.comp hq

/-- On the compact inverse image the covered Cartan intersection is
the inverse image of the determinant-one diagonal signs. -/
theorem typeACompactOrthogonalCover_preimage_signs
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) :
    (typeACompactOrthogonalCover C).preimage
      (diagonalSignsToSpecialOrthogonal (ι := J)).range =
        (C.preimage (specialLinearDiagonalCartan J)).comap (C.preimage K).subtype := by
  ext x
  rw [← typeA_diagonalCartan_comap_specialOrthogonal (n := n)]
  change specialOrthogonalToSpecialLinear J ((typeACompactOrthogonalCover C).proj x) ∈
      specialLinearDiagonalCartan J ↔
    C.proj x.val ∈ specialLinearDiagonalCartan J
  rw [typeACompactOrthogonalCover_project_in_ambient]

/-- Identifying the linear compact group with the special orthogonal
group identifies the covered finite Cartan with the inverse image of
the determinant-one diagonal signs. -/
def typeACoveredCartanOrthogonalEquiv
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) :
    C.preimage (specialLinearDiagonalCartan J ⊓ K) ≃*
      (typeACompactOrthogonalCover C).preimage (diagonalSignsToSpecialOrthogonal (ι := J)).range where
  toFun x :=
    ⟨⟨x.val, x.property.2⟩, by
      rw [typeACompactOrthogonalCover_preimage_signs]
      exact x.property.1⟩
  invFun x := ⟨x.val.val, by
    let y : C.preimage K := x.val
    have hx : y ∈ (typeACompactOrthogonalCover C).preimage
        (diagonalSignsToSpecialOrthogonal (ι := J)).range := x.property
    rw [typeACompactOrthogonalCover_preimage_signs] at hx
    exact ⟨hx, y.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem typeACoveredCartanOrthogonalEquiv_apply_in_ambient
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (x : C.preimage (specialLinearDiagonalCartan J ⊓ K)) :
    ((typeACoveredCartanOrthogonalEquiv C x).val : E) = x.val := rfl

end Langlands.RealCoveringGroups
