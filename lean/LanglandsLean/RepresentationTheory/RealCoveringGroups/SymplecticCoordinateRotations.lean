import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticCompactCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ConnectedAbelianCover
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# Compact coordinate rotations in the real symplectic matrix group

The home node is `unitary_shimura.symplectic_coordinate_rotations`, in
`RepresentationTheory.RealCoveringGroups`. The standard coordinate rotations
are given by their actual cosine/sine block matrices. Their connected abelian
image contains the compact diagonal Cartan. The inverse image of that Cartan
under any central double covering is abelian, even when the inverse image is
disconnected. Consequently its center projects onto the whole original
compact diagonal Cartan.

This is a statement about the standard real symplectic matrix group and its
actual covering projection. It does not identify the nonmetaplectic endpoints
with short-coroot signs or exclude the covering involution from their subgroup.

## Conversion glossary

`Multiplicative (ι → ℝ)` is the multiplicative view of the additive real angle
parameters, so the standard rotation formula is a group homomorphism.
`Multiplicative (ι → ℤ)` is the existing cocharacter lattice used by
`symplecticCorootSigns`.
-/

noncomputable section

open Matrix

namespace Langlands.RealCoveringGroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The standard compact coordinate rotations are the symplectic matrices
with cosine diagonal blocks and opposite sine off-diagonal blocks.

Blueprint: unitary_shimura.symplectic_coordinate_rotations
-/
def symplecticCoordinateRotations : Multiplicative (ι → ℝ) →* symplecticGroup ι ℝ where
  toFun x := ⟨fromBlocks (diagonal (fun i ↦ Real.cos (x.toAdd i)))
    (-diagonal (fun i ↦ Real.sin (x.toAdd i)))
    (diagonal (fun i ↦ Real.sin (x.toAdd i)))
    (diagonal (fun i ↦ Real.cos (x.toAdd i))), by
      rw [SymplecticGroup.fromBlocks_mem_iff]
      simp only [diagonal_transpose, transpose_neg]
      refine ⟨(commute_diagonal _ _).eq, ?_, ?_⟩
      · simp only [Matrix.neg_mul, Matrix.mul_neg]
        exact congrArg Neg.neg (commute_diagonal _ _).eq
      · rw [Matrix.mul_neg, sub_neg_eq_add, diagonal_mul_diagonal,
          diagonal_mul_diagonal, Matrix.diagonal_add, ← Matrix.diagonal_one]
        congr 1
        funext i
        nlinarith [Real.sin_sq_add_cos_sq (x.toAdd i)]⟩
  map_one' := by
    apply Subtype.ext
    simp [fromBlocks_one]
  map_mul' x y := by
    apply Subtype.ext
    change fromBlocks _ _ _ _ = fromBlocks _ _ _ _ * fromBlocks _ _ _ _
    rw [fromBlocks_multiply, fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals
      ext i j
      by_cases hij : i = j
      · subst j
        simp [diagonal_mul_diagonal, Real.cos_add, Real.sin_add,
          Matrix.neg_mul, Matrix.mul_neg]
        <;> ring
      · simp [diagonal_mul_diagonal, hij, Matrix.neg_mul, Matrix.mul_neg]

/-- The coordinate rotations have their literal standard block matrices. -/
theorem symplecticCoordinateRotations_coe (t : ι → ℝ) :
    ((symplecticCoordinateRotations (Multiplicative.ofAdd t) : symplecticGroup ι ℝ) :
      Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) =
      fromBlocks (diagonal (fun i ↦ Real.cos (t i)))
        (-diagonal (fun i ↦ Real.sin (t i))) (diagonal (fun i ↦ Real.sin (t i)))
        (diagonal (fun i ↦ Real.cos (t i))) := rfl

/-- The actual coordinate-rotation parameterization is continuous.

Blueprint: unitary_shimura.symplectic_coordinate_rotations
-/
theorem continuous_symplecticCoordinateRotations :
    Continuous (fun t : ι → ℝ ↦ symplecticCoordinateRotations (Multiplicative.ofAdd t)) := by
  refine Continuous.subtype_mk ?_ _
  change Continuous (fun t : ι → ℝ ↦ fromBlocks (diagonal (fun i ↦ Real.cos (t i)))
    (-diagonal (fun i ↦ Real.sin (t i))) (diagonal (fun i ↦ Real.sin (t i)))
    (diagonal (fun i ↦ Real.cos (t i))))
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  cases i <;> cases j <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.neg_apply, diagonal_apply]
  all_goals split_ifs <;> fun_prop

/-- The actual coordinate-rotation subgroup is connected.

Blueprint: unitary_shimura.symplectic_coordinate_rotations
-/
theorem connectedSpace_range_symplecticCoordinateRotations :
    ConnectedSpace (symplecticCoordinateRotations (ι := ι)).range := by
  let f : (ι → ℝ) → (symplecticCoordinateRotations (ι := ι)).range :=
    fun t ↦ (symplecticCoordinateRotations (ι := ι)).rangeRestrict (Multiplicative.ofAdd t)
  have hf : Continuous f := Continuous.subtype_mk continuous_symplecticCoordinateRotations _
  have hs : Function.Surjective f := by
    rintro ⟨g, x, rfl⟩
    exact ⟨x.toAdd, rfl⟩
  exact hs.connectedSpace hf

/-- The actual coordinate-rotation subgroup is abelian.

Blueprint: unitary_shimura.symplectic_coordinate_rotations
-/
theorem commute_range_symplecticCoordinateRotations
    (x y : (symplecticCoordinateRotations (ι := ι)).range) : Commute x y := by
  obtain ⟨u, hu⟩ := x.property
  obtain ⟨v, hv⟩ := y.property
  apply Subtype.ext
  change (x : symplecticGroup ι ℝ) * y = (y : symplecticGroup ι ℝ) * x
  rw [← hu, ← hv]
  exact (Commute.all u v).map symplecticCoordinateRotations

/-- Every compact diagonal Cartan element is an actual coordinate rotation.

Blueprint: unitary_shimura.symplectic_coordinate_rotations
-/
theorem range_symplecticCorootSigns_le_range_coordinateRotations :
    (symplecticCorootSigns (ι := ι)).range ≤
      (symplecticCoordinateRotations (ι := ι)).range := by
  rintro g ⟨x, rfl⟩
  refine ⟨Multiplicative.ofAdd (fun i ↦ (x.toAdd i : ℝ) * Real.pi), ?_⟩
  apply Subtype.ext
  rw [symplecticCoordinateRotations_coe,
    show x = Multiplicative.ofAdd x.toAdd from rfl, symplecticCorootSigns_coe]
  simp [Real.cos_int_mul_pi, Real.sin_int_mul_pi, Units.val_zpow_eq_zpow_val]

/-- The inverse image of the standard compact diagonal Cartan is abelian
under every central double covering, without connectedness of that inverse image.

Blueprint: unitary_shimura.symplectic_coordinate_rotations
-/
theorem commute_preimage_symplecticCorootSigns
    {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    (C : RealCoveringGroup.AlgebraicDoubleCover (symplecticGroup ι ℝ) E)
    (hp : IsCoveringMap (C.proj : E → symplecticGroup ι ℝ))
    (x y : C.preimage (symplecticCorootSigns (ι := ι)).range) : Commute x y := by
  let H := (symplecticCoordinateRotations (ι := ι)).range
  let : ConnectedSpace H := connectedSpace_range_symplecticCoordinateRotations
  let : IsMulCommutative H :=
    IsMulCommutative.of_comm fun u v ↦ (commute_range_symplecticCoordinateRotations u v).eq
  let u : C.preimage H := ⟨(x : E),
    range_symplecticCorootSigns_le_range_coordinateRotations x.property⟩
  let v : C.preimage H := ⟨(y : E),
    range_symplecticCorootSigns_le_range_coordinateRotations y.property⟩
  have h := commute_preimage_of_preconnected C hp H u v
  apply Subtype.ext
  exact congrArg (fun t : C.preimage H ↦ (t : E)) h.eq

/-- The center of the inverse image of the standard compact diagonal Cartan
projects onto that whole Cartan for every central double covering.

Blueprint: unitary_shimura.symplectic_coordinate_rotations
-/
theorem map_center_preimage_symplecticCorootSigns
    {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    (C : RealCoveringGroup.AlgebraicDoubleCover (symplecticGroup ι ℝ) E)
    (hp : IsCoveringMap (C.proj : E → symplecticGroup ι ℝ)) :
    (Subgroup.center (C.preimage (symplecticCorootSigns (ι := ι)).range)).map
      (C.proj.comp (C.preimage (symplecticCorootSigns (ι := ι)).range).subtype) =
      (symplecticCorootSigns (ι := ι)).range := by
  apply le_antisymm
  · rintro g ⟨x, _, rfl⟩
    exact x.property
  · intro g hg
    obtain ⟨x, hx⟩ := C.surjective g
    let u : C.preimage (symplecticCorootSigns (ι := ι)).range := ⟨x, by
      change C.proj x ∈ (symplecticCorootSigns (ι := ι)).range
      rw [hx]
      exact hg⟩
    refine ⟨u, ?_, hx⟩
    exact Subgroup.mem_center_iff.mpr fun v ↦ (commute_preimage_symplecticCorootSigns C hp v u).eq

/-- The angle tuple attached to an integral cocharacter is its coordinatewise
product by pi.

Blueprint: unitary_shimura.symplectic_coordinate_rotations
-/
noncomputable def symplecticHalfTurnAngles :
    Multiplicative (ι → ℤ) →* Multiplicative (ι → ℝ) where
  toFun x := Multiplicative.ofAdd fun i ↦ (x.toAdd i : ℝ) * Real.pi
  map_one' := by
    apply Multiplicative.toAdd.injective
    funext i
    change (↑(0 : ℤ) : ℝ) * Real.pi = 0
    simp
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    funext i
    change (↑(x.toAdd i + y.toAdd i) : ℝ) * Real.pi =
      (x.toAdd i : ℝ) * Real.pi + (y.toAdd i : ℝ) * Real.pi
    rw [Int.cast_add, add_mul]

/-- An integral tuple of half-turn angles gives evaluation at minus one.

Blueprint: unitary_shimura.symplectic_coordinate_rotations
-/
theorem symplecticCoordinateRotations_comp_halfTurnAngles :
    (symplecticCoordinateRotations (ι := ι)).comp symplecticHalfTurnAngles =
      symplecticCorootSigns := by
  apply MonoidHom.ext
  intro x
  apply Subtype.ext
  change ((symplecticCoordinateRotations
    (Multiplicative.ofAdd fun i ↦ (x.toAdd i : ℝ) * Real.pi) : symplecticGroup ι ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) = _
  rw [symplecticCoordinateRotations_coe,
    show x = Multiplicative.ofAdd x.toAdd from rfl, symplecticCorootSigns_coe]
  simp [Real.cos_int_mul_pi, Real.sin_int_mul_pi, Units.val_zpow_eq_zpow_val]

end Langlands.RealCoveringGroups



