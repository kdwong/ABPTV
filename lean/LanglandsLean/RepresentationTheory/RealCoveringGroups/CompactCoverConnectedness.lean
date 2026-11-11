import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicMatrixPolar
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanComplexification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFaithfulRealization

/-! # Connectedness of the inverse image of the compact subgroup -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme TauCeti
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix.Norms.L2Operator

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ

local instance compactCoverOver (G : Grp (Over (Spec R))) : G.X.left.Over (Spec R) := ⟨G.X.hom⟩
local instance compactCoverGroup (G : Grp (Over (Spec R))) : GrpObj (G.X.left.asOver (Spec R)) := G.grp
local instance compactCoverTopology (G : Grp (Over (Spec R))) : TopologicalSpace (S ⟶ G.X) :=
  realPointsTopology G.X.left

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
private theorem exists_closedImmersion_star_compatible_of_compact_realForm
    (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth (G.X.left ↘ Spec R)]
    [GeometricallyConnected (G.X.left ↘ Spec R)]
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (S ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z}) :
    ∃ (n : ℕ) (j : G ⟶ GeneralLinear.groupScheme ℝ n), IsClosedImmersion j.hom.hom.left ∧
      ∀ x : S ⟶ G.X,
        (generalLinearRealPointHom G.X.left n j (θ x)⁻¹ : Matrix (Fin n) (Fin n) ℝ) =
          star (generalLinearRealPointHom G.X.left n j x : Matrix (Fin n) (Fin n) ℝ) := by
  let : IsAlgebraicGroup G.X.left (Spec R) := {
    toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
    toLocallyOfFiniteType := inferInstance }
  obtain ⟨n, f, Q, hf, _, _, hmatrix⟩ := exists_faithful_cartanMatrix_of_compact_realForm_of_separates
    G.X.left ϑ hc (compactRealForm_separates_of_complexification_isDomain G.X.left ϑ hϑ
      (isDomain_complexification_of_geometricallyConnected G.X.left))
  let : IsClosedImmersion f.hom.hom.left := hf
  let M := Matrix (Fin n) (Fin n) ℝ
  let L := GeneralLinear.groupScheme ℝ n
  let f₀ : G ⟶ L := f
  let q : (S ⟶ L.X) ≃* Mˣ := GeneralLinear.schemePointsMulEquiv n ℝ
  let p : points ℝ L.X.left ℝ := q.symm Q
  let e : L ≅ L := conjugationIsoByRealPoint L.X.left p
  let j : G ⟶ L := f₀ ≫ e.hom
  let : IsClosedImmersion j.hom.hom.left := by
    let : IsIso e.hom.hom.hom.left := inferInstanceAs
      (IsIso (((Grp.forget (Over (Spec R))) ⋙ Over.forget (Spec R)).map e.hom))
    change IsClosedImmersion (f₀.hom.hom.left ≫ e.hom.hom.hom.left)
    infer_instance
  let r := generalLinearRealPointHom G.X.left n j
  have hr (x : S ⟶ G.X) : r x = (MulAut.conj Q) (generalLinearRealPointHom G.X.left n f x) := by
    change q (x ≫ (f₀ ≫ e.hom).hom.hom) = Q * q (x ≫ f₀.hom.hom) * Q⁻¹
    rw [Grp.comp_hom_hom, ← Category.assoc]
    calc
      _ = q (MulAut.conj p (x ≫ f₀.hom.hom)) :=
        congrArg q (realPoint_comp_conjugationByRealPoint L.X.left p (x ≫ f₀.hom.hom))
      _ = _ := by simp only [MulAut.conj_apply, map_mul, map_inv, show q p = Q from q.apply_symm_apply Q]
  have hinv (x : S ⟶ G.X) : θ (θ x) = x := by
    rw [hθ (θ x), hθ x, Category.assoc, ← Grp.comp_hom_hom, hϑ, Grp.id_hom_hom, Category.comp_id]
  have ht (x : S ⟶ G.X) : (r (θ x) : M) = (↑((r x)⁻¹) : M).transpose := by
    rw [hr, hr, hθ]
    exact hmatrix x
  refine ⟨n, j, inferInstance, ?_⟩
  intro x
  have h := ht (θ x)
  rw [hinv] at h
  simpa only [map_inv, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose] using (congrArg Matrix.transpose h).symm

/-- A connected real covering group has connected inverse image of the
fixed subgroup of an algebraic Cartan involution with compact real form.

Blueprint: unitary_shimura.compact_cover_connectedness
-/
theorem connectedSpace_preimage_cartanFixedSubgroup_of_compact_realForm
    (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth (G.X.left ↘ Spec R)]
    [GeometricallyConnected (G.X.left ↘ Spec R)]
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (S ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [ConnectedSpace E]
    (C : RealCoveringGroup.AlgebraicDoubleCover (S ⟶ G.X) E)
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X))) :
    ConnectedSpace (C.preimage (cartanFixedSubgroup θ)) := by
  obtain ⟨n, j, hj, ht⟩ := exists_closedImmersion_star_compatible_of_compact_realForm G ϑ hϑ θ hθ hc
  let : IsClosedImmersion j.hom.hom.left := hj
  exact connectedSpace_preimage_cartanFixedSubgroup_of_algebraic_matrix G j θ ht C hp

/-- The compact fixed subgroup of an algebraic Cartan involution with
compact real form meets every real connected component. Its identity
component is its intersection with the ambient identity component.

Blueprint: unitary_shimura.compact_cover_connectedness
-/
theorem cartanFixedSubgroup_connectedComponent_of_compact_realForm
    (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth (G.X.left ↘ Spec R)]
    [GeometricallyConnected (G.X.left ↘ Spec R)]
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (S ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z}) :
    (∀ x : S ⟶ G.X, ∃ k : cartanFixedSubgroup θ, (k : S ⟶ G.X) ∈ connectedComponent x) ∧
      ∀ k : cartanFixedSubgroup θ,
        (k : S ⟶ G.X) ∈ connectedComponent (1 : S ⟶ G.X) ↔
          k ∈ connectedComponent (1 : cartanFixedSubgroup θ) := by
  obtain ⟨n, j, hj, ht⟩ := exists_closedImmersion_star_compatible_of_compact_realForm G ϑ hϑ θ hθ hc
  let : IsClosedImmersion j.hom.hom.left := hj
  exact cartanFixedSubgroup_connectedComponent_of_algebraic_matrix G j θ ht

end Langlands.RealCoveringGroups
