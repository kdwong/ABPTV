import LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2TangentSpace

/-!
# The actual special-linear tangent Lie algebra

The home node is `unitary_shimura.sl2_tangent_matrix`, in
`RepresentationTheory.RealCoveringGroups`. The source is the standard matrix
Lie algebra identification used in ABPTV after (4.3), p. 710, and for the
source rotations following (4.7), p. 711. These calculations are auxiliary
background, not a separately numbered ABPTV result.

## Conversion glossary

The group is Ma's original `RealSL 2`, with the smooth structure constructed
in `Sl2LieGroup`. Its Lie algebra and bracket are Mathlib's actual
`GroupLieAlgebra` and bracket of left-invariant vector fields. The matrix Lie
algebra is the existing `LieAlgebra.SpecialLinear.sl (Fin 2) ℝ`.

The equivalence uses `sl2TangentLinearEquiv`, namely the actual derivative of
the original matrix inclusion. The chain rule computes its action on the
actual left-invariant fields. Their coordinate derivatives and Mathlib's
chart naturality theorem prove bracket preservation. No bracket is defined
by transport across a vector-space equivalence. The local finite-function
matrix norm retains the original topology and algebraic operations.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Matrix Manifold ContDiff
open Set Filter Topology
namespace Langlands.RealCoveringGroups

local instance : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin 2 → Fin 2 → ℝ))
local instance : NormedSpace ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin 2 → Fin 2 → ℝ))

private def matrixCoordinates (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ × ℝ × ℝ :=
  (M 0 0, M 1 0, (M 0 0 * M 0 1 + M 1 0 * M 1 1) / ((M 0 0)^2 + (M 1 0)^2))

private def matrixCoordinatesDerivative (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] (ℝ × ℝ × ℝ) where
  toFun X := (X 0 0, X 1 0,
    (X 0 0 * M 0 1 + M 0 0 * X 0 1 + X 1 0 * M 1 1 + M 1 0 * X 1 1) /
      ((M 0 0)^2 + (M 1 0)^2) -
    (M 0 0 * M 0 1 + M 1 0 * M 1 1) * (2 * M 0 0 * X 0 0 + 2 * M 1 0 * X 1 0) /
      ((M 0 0)^2 + (M 1 0)^2)^2)
  map_add' X Y := by
    apply Prod.ext
    · rfl
    apply Prod.ext
    · rfl
    dsimp
    ring
  map_smul' c X := by
    apply Prod.ext
    · rfl
    apply Prod.ext
    · rfl
    dsimp
    ring

private lemma matrixCoordinates_hasFDerivAt (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hne : (M 0 0)^2 + (M 1 0)^2 ≠ 0) :
    HasFDerivAt matrixCoordinates (matrixCoordinatesDerivative M).toContinuousLinearMap M := by
  let e : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ := fun i j =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 2 → ℝ) i)
  have ha := (e 0 0).hasFDerivAt (x := M)
  have hb := (e 0 1).hasFDerivAt (x := M)
  have hc := (e 1 0).hasFDerivAt (x := M)
  have hd := (e 1 1).hasFDerivAt (x := M)
  have hnum := (ha.mul hb).add (hc.mul hd)
  have hden := (ha.mul ha).add (hc.mul hc)
  have hne' : (⇑(e 0 0) * ⇑(e 0 0) + ⇑(e 1 0) * ⇑(e 1 0)) M ≠ 0 := by
    change M 0 0 * M 0 0 + M 1 0 * M 1 0 ≠ 0
    simpa only [pow_two] using hne
  have hi := (hasFDerivAt_inv (𝕜 := ℝ) hne').comp M hden
  have h := ha.prodMk (hc.prodMk (hnum.mul hi))
  convert! h using 1
  · funext X
    simp +instances [matrixCoordinates, e, ContinuousLinearMap.proj, LinearMap.proj, div_eq_mul_inv, pow_two]
  · apply ContinuousLinearMap.ext
    intro X
    apply Prod.ext
    · rfl
    apply Prod.ext
    · rfl
    change (X 0 0 * M 0 1 + M 0 0 * X 0 1 + X 1 0 * M 1 1 + M 1 0 * X 1 1) /
      ((M 0 0)^2 + (M 1 0)^2) -
      (M 0 0 * M 0 1 + M 1 0 * M 1 1) * (2 * M 0 0 * X 0 0 + 2 * M 1 0 * X 1 0) /
      ((M 0 0)^2 + (M 1 0)^2)^2 = _
    simp +instances [e, ContinuousLinearMap.proj, LinearMap.proj, div_eq_mul_inv, pow_two]
    ring

private lemma inclusion_invariant_vector (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ)
    (RealCoveringGroup.RealSL 2)) (g : RealCoveringGroup.RealSL 2) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
      (fun h : RealCoveringGroup.RealSL 2 => (h : Matrix (Fin 2) (Fin 2) ℝ)) g
      (mulInvariantVectorField v g) = (g : Matrix (Fin 2) (Fin 2) ℝ) * sl2InclusionDifferential v := by
  let L : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    (LinearMap.mulLeft ℝ (g : Matrix (Fin 2) (Fin 2) ℝ)).toContinuousLinearMap
  have hm := (contMDiff_mul_left (I := 𝓘(ℝ, ℝ × ℝ × ℝ))
    (n := ∞) (a := g)).mdifferentiableAt (x := (1 : RealCoveringGroup.RealSL 2)) (by simp)
  have hi := contMDiff_sl2Inclusion.mdifferentiableAt (x := (1 : RealCoveringGroup.RealSL 2)) (by simp)
  have hleft := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ × ℝ × ℝ))
    (I' := 𝓘(ℝ, ℝ × ℝ × ℝ)) (I'' := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
    (f := fun h : RealCoveringGroup.RealSL 2 => g * h)
    (g := fun h : RealCoveringGroup.RealSL 2 => (h : Matrix (Fin 2) (Fin 2) ℝ)) 1
    (contMDiff_sl2Inclusion.mdifferentiableAt (by simp)) hm v
  have hright := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ × ℝ × ℝ))
    (I' := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)) (I'' := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
    (f := fun h : RealCoveringGroup.RealSL 2 => (h : Matrix (Fin 2) (Fin 2) ℝ))
    (g := L) 1 L.differentiableAt.mdifferentiableAt hi v
  have heq : (fun h : RealCoveringGroup.RealSL 2 => ((g * h) : Matrix (Fin 2) (Fin 2) ℝ)) =
      L ∘ (fun h : RealCoveringGroup.RealSL 2 => (h : Matrix (Fin 2) (Fin 2) ℝ)) := rfl
  change (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
    (fun h : RealCoveringGroup.RealSL 2 => ((g * h) : Matrix (Fin 2) (Fin 2) ℝ)) 1) v = _ at hleft
  erw [heq, hright, mul_one, mfderiv_eq_fderiv, L.fderiv] at hleft
  change L (((mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
    (fun h : RealCoveringGroup.RealSL 2 => (h : Matrix (Fin 2) (Fin 2) ℝ)) 1) v)) =
      ((mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
        (fun h : RealCoveringGroup.RealSL 2 => (h : Matrix (Fin 2) (Fin 2) ℝ)) (g * 1))
        (mulInvariantVectorField v g)) at hleft
  erw [mul_one] at hleft
  exact hleft.symm

private def coordinateInvariantField (v p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 * v.1 + (p.1 * p.2.2 - p.2.1 / (p.1^2 + p.2.1^2)) * v.2.1,
   p.2.1 * v.1 + (p.2.1 * p.2.2 + p.1 / (p.1^2 + p.2.1^2)) * v.2.1,
   v.2.2 - v.2.1 - 2 * p.2.2 * v.1 +
     v.2.1 * (1 / (p.1^2 + p.2.1^2)^2 - p.2.2^2))

private lemma invariant_vector_coordinates
    (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2))
    (g : RealCoveringGroup.RealSL 2) :
    mulInvariantVectorField v g = coordinateInvariantField v (sl2Coordinates g) := by
  have hne : (g 0 0)^2 + (g 1 0)^2 ≠ 0 :=
    (Real.sqrt_pos.mp (sl2IwasawaRadius_pos g)).ne'
  have hd := matrixCoordinates_hasFDerivAt (g : Matrix (Fin 2) (Fin 2) ℝ) hne
  have h := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ × ℝ × ℝ))
    (I' := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)) (I'' := 𝓘(ℝ, ℝ × ℝ × ℝ))
    (f := fun h : RealCoveringGroup.RealSL 2 => (h : Matrix (Fin 2) (Fin 2) ℝ))
    (g := matrixCoordinates) g hd.differentiableAt.mdifferentiableAt
    (contMDiff_sl2Inclusion.mdifferentiableAt (by simp)) (mulInvariantVectorField v g)
  change (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
    sl2Coordinates g) (mulInvariantVectorField v g) = _ at h
  erw [sl2_mfderiv_coordinates, inclusion_invariant_vector, mfderiv_eq_fderiv, hd.fderiv] at h
  change mulInvariantVectorField v g =
    matrixCoordinatesDerivative (g : Matrix (Fin 2) (Fin 2) ℝ)
      ((g : Matrix (Fin 2) (Fin 2) ℝ) * sl2InclusionDifferential v) at h
  rw [h]
  let p := sl2Coordinates g
  have hg : (g : Matrix (Fin 2) (Fin 2) ℝ) =
      !![p.1, p.1*p.2.2-p.2.1/(p.1^2+p.2.1^2);
        p.2.1, p.2.1*p.2.2+p.1/(p.1^2+p.2.1^2)] := by
    have hh := sl2CoordinatesHomeomorph_symm_coe (sl2CoordinatesHomeomorph g)
    rw [sl2CoordinatesHomeomorph.symm_apply_apply] at hh
    exact hh
  have hp : p.1^2 + p.2.1^2 ≠ 0 := hne
  change matrixCoordinatesDerivative (g : Matrix (Fin 2) (Fin 2) ℝ)
    ((g : Matrix (Fin 2) (Fin 2) ℝ) * sl2InclusionDifferential v) = coordinateInvariantField v p
  rw [hg, sl2InclusionDifferential_apply]
  apply Prod.ext
  · simp +instances [matrixCoordinatesDerivative, coordinateInvariantField]
  apply Prod.ext
  · simp +instances [matrixCoordinatesDerivative, coordinateInvariantField]
  simp +instances [matrixCoordinatesDerivative, coordinateInvariantField]
  field_simp [hp]
  ring

private def coordinateFieldDerivative (v : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ) where
  toFun p := (v.1*p.1 + v.2.1*(p.2.2-p.2.1), v.1*p.2.1-v.2.1*p.1,
    -2*v.1*p.2.2-4*v.2.1*p.1)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' c p := by ext <;> simp <;> ring

private lemma coordinateField_hasFDerivAt (v : ℝ × ℝ × ℝ) :
    HasFDerivAt (coordinateInvariantField v) (coordinateFieldDerivative v).toContinuousLinearMap
      (1,0,0) := by
  let A : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let C : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let X : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have ha := A.hasFDerivAt (x := ((1,0,0) : ℝ × ℝ × ℝ))
  have hc := C.hasFDerivAt (x := ((1,0,0) : ℝ × ℝ × ℝ))
  have hx := X.hasFDerivAt (x := ((1,0,0) : ℝ × ℝ × ℝ))
  have hden := (ha.mul ha).add (hc.mul hc)
  have hne : (⇑A * ⇑A + ⇑C * ⇑C) (1,0,0) ≠ 0 := by simp [A,C]
  have hi := (hasFDerivAt_inv (𝕜 := ℝ) hne).comp (1,0,0) hden
  have hfirst := (ha.mul_const v.1).add (((ha.mul hx).sub (hc.mul hi)).mul_const v.2.1)
  have hsecond := (hc.mul_const v.1).add (((hc.mul hx).add (ha.mul hi)).mul_const v.2.1)
  have hthird := ((hasFDerivAt_const (v.2.2-v.2.1) ((1,0,0) : ℝ × ℝ × ℝ)).sub
    ((hx.const_mul 2).mul_const v.1)).add (((hi.mul hi).sub (hx.mul hx)).const_mul v.2.1)
  have h := hfirst.prodMk (hsecond.prodMk hthird)
  convert! h using 1
  · funext p
    apply Prod.ext
    · simp [coordinateInvariantField, A, C, X, div_eq_mul_inv, pow_two]
    apply Prod.ext
    · simp [coordinateInvariantField, A, C, X, div_eq_mul_inv, pow_two]
    simp [coordinateInvariantField, A, C, X, div_eq_mul_inv, pow_two]
  · apply ContinuousLinearMap.ext
    intro p
    apply Prod.ext
    · simp [coordinateFieldDerivative, LinearMap.toContinuousLinearMap, A, C, X]
    apply Prod.ext
    · simp [coordinateFieldDerivative, LinearMap.toContinuousLinearMap, A, C, X]
      ring
    simp [coordinateFieldDerivative, LinearMap.toContinuousLinearMap, A, C, X]
    ring

private lemma coordinateField_zero (v : ℝ × ℝ × ℝ) :
    coordinateInvariantField v (1,0,0) = v := by
  simp [coordinateInvariantField]

private lemma coordinateField_contDiffAt (v : ℝ × ℝ × ℝ) :
    ContDiffAt ℝ 2 (coordinateInvariantField v) (1,0,0) := by
  unfold coordinateInvariantField
  fun_prop (disch := norm_num)

private lemma bracket_coordinates
    (v w : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)) :
    ⁅v,w⁆ = coordinateFieldDerivative w v - coordinateFieldDerivative v w := by
  have h0 : sl2Coordinates 1 = (1,0,0) := by
    simp [sl2Coordinates, sl2IwasawaUnipotentParameter]
  have hp (u : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)) :
      VectorField.mpullback 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
        sl2Coordinates (coordinateInvariantField u) = mulInvariantVectorField u := by
    funext g
    unfold VectorField.mpullback
    erw [sl2_mfderiv_coordinates, ContinuousLinearMap.inverse_id]
    exact (invariant_vector_coordinates u g).symm
  have hm (u : ℝ × ℝ × ℝ) :
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ × ℝ)).tangent
        (fun p => (Bundle.TotalSpace.mk' (ℝ × ℝ × ℝ) p (coordinateInvariantField u p) :
          TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)))
        (sl2Coordinates 1) := by
    rw [h0]
    exact (contMDiffAt_vectorSpace_iff_contDiffAt.mpr (coordinateField_contDiffAt u)).mdifferentiableAt
      (by norm_num)
  have h := VectorField.mpullback_mlieBracket (I := 𝓘(ℝ, ℝ × ℝ × ℝ))
    (I' := 𝓘(ℝ, ℝ × ℝ × ℝ)) (f := sl2Coordinates) (x₀ := (1 : RealCoveringGroup.RealSL 2))
    (hm v) (hm w) contMDiff_sl2Coordinates.contMDiffAt
    ENat.LEInfty.minSmoothness_le_infty
  rw [hp, hp] at h
  change _ = ⁅v,w⁆ at h
  rw [← h]
  unfold VectorField.mpullback
  erw [sl2_mfderiv_coordinates, ContinuousLinearMap.inverse_id]
  simp only [VectorField.mlieBracket,
    VectorField.mlieBracketWithin_eq_lieBracketWithin, VectorField.lieBracketWithin_univ, h0]
  rw [VectorField.lieBracket, (coordinateField_hasFDerivAt w).fderiv,
    (coordinateField_hasFDerivAt v).fderiv, coordinateField_zero, coordinateField_zero]
  rfl

/-- The actual matrix inclusion differential preserves the original tangent Lie bracket.

Blueprint: unitary_shimura.sl2_tangent_matrix
-/
theorem sl2TangentLinearEquiv_map_lie
    (v w : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)) :
    sl2TangentLinearEquiv ⁅v,w⁆ = ⁅sl2TangentLinearEquiv v, sl2TangentLinearEquiv w⁆ := by
  apply Subtype.ext
  change sl2InclusionDifferential ⁅v,w⁆ =
    sl2InclusionDifferential v * sl2InclusionDifferential w -
      sl2InclusionDifferential w * sl2InclusionDifferential v
  rw [bracket_coordinates]
  simp only [sl2InclusionDifferential_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coordinateFieldDerivative] <;> ring

/-- The actual matrix inclusion differential identifies the tangent Lie algebra with the existing trace-zero matrix Lie algebra.

Blueprint: unitary_shimura.sl2_tangent_matrix
-/
def sl2TangentLieEquiv :
    GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2) ≃ₗ⁅ℝ⁆
      LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
  { sl2TangentLinearEquiv with map_lie' := sl2TangentLinearEquiv_map_lie _ _ }

/-- A homomorphism from SL₂ with nonzero differential is nontrivial. -/
theorem sl2Hom_ne_one_of_nonzero_differential
    {G E : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G]
    (f : RealCoveringGroup.RealSL 2 →* G)
    (φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E) G)
    (hφ : φ ≠ 0)
    (hd : ∀ X, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) f 1 X = φ (sl2TangentLieEquiv X)) :
    f ≠ 1 := by
  rintro rfl
  apply hφ
  apply LieHom.ext
  intro Y
  obtain ⟨X, rfl⟩ := sl2TangentLieEquiv.surjective Y
  have h := hd X
  change mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) (fun _ : RealCoveringGroup.RealSL 2 ↦ (1 : G)) 1 X = _ at h
  rw [mfderiv_const] at h
  exact h.symm

end Langlands.RealCoveringGroups
