import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAMatrixDiagonalRootSpaces
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAMatrixCartanInvolution
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAMatrixCasimir

/-! # Cartan coordinates for normalized type A induction -/

noncomputable section

open Matrix LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

open scoped Classical

attribute [local instance] LieRing.ofAssociativeRing
set_option quotPrecheck false

variable {J V : Type*} [Fintype J] [LinearOrder J] [LieRing V] [LieAlgebra ℝ V]

local notation "M" => Matrix J J ℝ
local notation "a[" D "]" => ((typeAMatrixDiagonalCartan J).comap (D).toLieHom)
local notation "c[" D "]" => typeAMatrixDiagonalCoordinates_comap (D)
local notation "proj[" i "]" => (LinearMap.proj (R := ℝ) (φ := fun _ : J ↦ ℝ) (i))

local instance inducingDiagonalCartan (D : V ≃ₗ⁅ℝ⁆ M) : (a[D]).IsCartanSubalgebra :=
  typeAMatrixDiagonalCartan_comap_isCartan D

/-- A root form becomes the difference of coordinate projections under
the original diagonal coordinate isomorphism.

Blueprint: unitary_shimura.type_a_cartan_inducing_coordinates
-/
theorem typeAMatrixRoot_comp_coordinates (D : V ≃ₗ⁅ℝ⁆ M) (i j : J) (f : a[D] →ₗ[ℝ] ℝ)
    (hf : ∀ X : a[D], f X = D X.val i i - D X.val j j) :
    f.comp (c[D]).symm.toLinearMap = proj[i] - proj[j] := by
  apply LinearMap.ext
  intro x
  change f ((c[D]).symm x) = x i - x j
  have h (k : J) : D ((c[D]).symm x).val k k = x k := by
    rw [← typeAMatrixDiagonalCoordinates_comap_apply]
    exact congrFun ((c[D]).apply_symm_apply x) k
  rw [hf, h i, h j]

/-- The matrix \(E_{ii}-E_{jj}\) has coordinate vector \(e_i-e_j\).

Blueprint: unitary_shimura.type_a_cartan_inducing_coordinates
-/
theorem typeAMatrixCoordinates_coroot (D : V ≃ₗ⁅ℝ⁆ M) (H : a[D]) (i j : J)
    (hH : D H.val = Matrix.single i i 1 - Matrix.single j j 1) :
    c[D] H = Pi.single i 1 - Pi.single j 1 := by
  funext k
  rw [typeAMatrixDiagonalCoordinates_comap_apply, hH, Matrix.sub_apply]
  have h (p : J) : Matrix.single p p (1 : ℝ) k k = (Pi.single p 1 : J → ℝ) k := by
    rw [← Matrix.diagonal_single, Matrix.diagonal_apply_eq]
  rw [h i, h j]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The normalized induction root set is the image of the actual
positive roots under the diagonal coordinate isomorphism.

Blueprint: unitary_shimura.type_a_cartan_inducing_coordinates
-/
theorem typeAMatrixPositiveRoots_eq_image [FiniteDimensional ℝ V]
    (D : V ≃ₗ⁅ℝ⁆ M) (H : a[D]) (hH : StrictAnti (fun i : J ↦ D H.val i i)) :
    ((Finset.univ.filter (fun β : (a[D]).root ↦ 0 < β.1 H)).image
      (fun β ↦ (β.1 : a[D] →ₗ[ℝ] ℝ).comp (c[D]).symm.toLinearMap)) =
      typeAMatrixPositiveRoots J := by
  ext f
  simp only [typeAMatrixPositiveRoots, Finset.mem_map, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨β, hpos, rfl⟩
    obtain ⟨i, j, _, hβ⟩ := typeAMatrixDiagonal_root_coordinates D β
    have hij : i < j := by
      by_contra! hn
      rw [hβ H] at hpos
      exact (not_lt_of_ge (sub_nonpos.mpr (hH.antitone hn))) hpos
    refine ⟨⟨(i, j), hij⟩, ?_⟩
    trans proj[i] - proj[j]
    · rfl
    · exact (typeAMatrixRoot_comp_coordinates D i j β.1 hβ).symm
  · rintro ⟨p, rfl⟩
    obtain ⟨β, hβ⟩ := exists_typeAMatrixDiagonal_root_of_pair D p.val.1 p.val.2 p.property.ne
    refine ⟨β, ?_, ?_⟩
    · rw [hβ H]
      exact sub_pos.mpr (hH p.property)
    · trans proj[p.val.1] - proj[p.val.2]
      · exact typeAMatrixRoot_comp_coordinates D p.val.1 p.val.2 β.1 hβ
      · rfl

end Langlands.RealCoveringGroups
