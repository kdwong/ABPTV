import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootHomomorphismIntegration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneRotationLift
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactWeyl
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorRotationLevel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorSmooth

/-! # Coordinate-plane rotations in the standard type A matrix group

Home node: unitary_shimura.type_a_compact_plane_rotation.
-/

noncomputable section

open Matrix Module
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

local notation "SO" => (Matrix.specialOrthogonalGroup ι ℝ : Type _)
local notation "SLR" => Matrix.SpecialLinearGroup ι ℝ
local notation "J" => (Fin 2 ⊕ β)

private def planeBlock {R : Type*} [Zero R] [One R]
    (e : J ≃ ι) (A : Matrix (Fin 2) (Fin 2) R) : Matrix ι ι R :=
  (Matrix.fromBlocks A 0 0 (1 : Matrix β β R)).submatrix e.symm e.symm

omit [Fintype ι] [Fintype β] in
private theorem planeBlock_one {R : Type*} [Zero R] [One R] (e : J ≃ ι) :
    planeBlock e (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  rw [planeBlock, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

omit [DecidableEq ι] in
private theorem planeBlock_mul {R : Type*} [Semiring R] (e : J ≃ ι)
    (A B : Matrix (Fin 2) (Fin 2) R) :
    planeBlock e (A * B) = planeBlock e A * planeBlock e B := by
  rw [planeBlock, planeBlock, planeBlock, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp

private theorem planeBlock_det {R : Type*} [CommRing R] (e : J ≃ ι)
    (A : Matrix (Fin 2) (Fin 2) R) : (planeBlock e A).det = A.det := by
  rw [planeBlock, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, mul_one]

omit [Fintype ι] [DecidableEq ι] [Fintype β] in
private theorem planeBlock_transpose {R : Type*} [Zero R] [One R] (e : J ≃ ι)
    (A : Matrix (Fin 2) (Fin 2) R) : (planeBlock e A)ᵀ = planeBlock e Aᵀ := by
  simp [planeBlock, Matrix.transpose_submatrix, Matrix.fromBlocks_transpose]

/-- The embedding of the rank-one special linear group on the chosen
coordinate plane, acting as the identity on the other coordinates.

Blueprint: unitary_shimura.type_a_compact_plane_rotation
-/
def typeASpecialLinearPlaneInclusion (e : J ≃ ι) :
    Matrix.SpecialLinearGroup (Fin 2) ℝ →* SLR where
  toFun g := ⟨planeBlock e g.val, (planeBlock_det e _).trans g.property⟩
  map_one' := Subtype.ext (planeBlock_one e)
  map_mul' g h := Subtype.ext (planeBlock_mul e g.val h.val)

private theorem sl2Rotation_orthogonal (t : ℝ) :
    (sl2Rotation t).val * (sl2Rotation t).valᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Rotation, Matrix.mul_apply, Fin.sum_univ_two] <;>
      nlinarith [Real.sin_sq_add_cos_sq t]

/-- The compact coordinate-plane rotation with the rank-one parameter.

Blueprint: unitary_shimura.type_a_compact_plane_rotation
-/
def typeACompactPlaneRotation (e : J ≃ ι) (t : ℝ) : SO :=
  ⟨planeBlock e (sl2Rotation t).val, Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff ι ℝ).mpr (by
        rw [planeBlock_transpose, ← planeBlock_mul, sl2Rotation_orthogonal, planeBlock_one]),
      (planeBlock_det e _).trans (sl2Rotation t).property⟩⟩


/-- The underlying matrix of the coordinate-plane rotation is the rank-one
block extended by the identity, in the chosen coordinates.

Blueprint: unitary_shimura.type_a_compact_plane_rotation
-/
theorem typeACompactPlaneRotation_matrix (e : J ≃ ι) (t : ℝ) :
    (typeACompactPlaneRotation e t).val =
      (Matrix.fromBlocks (sl2Rotation t).val 0 0 (1 : Matrix β β ℝ)).submatrix e.symm e.symm :=
  rfl

/-- The compact plane rotation projects to the rank-one rotation under
the corresponding special linear block inclusion.

Blueprint: unitary_shimura.type_a_compact_plane_rotation
-/
theorem typeACompactPlaneRotation_projects (e : J ≃ ι) (t : ℝ) :
    specialOrthogonalToSpecialLinear ι (typeACompactPlaneRotation e t) =
      typeASpecialLinearPlaneInclusion e (sl2Rotation t) := rfl

@[simp] theorem typeACompactPlaneRotation_zero (e : J ≃ ι) :
    typeACompactPlaneRotation e 0 = 1 := by
  apply Subtype.ext
  change planeBlock e (sl2Rotation 0).val = 1
  rw [sl2Rotation_zero]
  exact planeBlock_one e

theorem typeACompactPlaneRotation_add (e : J ≃ ι) (s t : ℝ) :
    typeACompactPlaneRotation e (s + t) =
      typeACompactPlaneRotation e s * typeACompactPlaneRotation e t := by
  apply Subtype.ext
  change planeBlock e (sl2Rotation (s + t)).val =
    planeBlock e (sl2Rotation s).val * planeBlock e (sl2Rotation t).val
  rw [sl2Rotation_add]
  exact planeBlock_mul e _ _

/-- The coordinate-plane rotation has period $2\pi$. -/
theorem typeACompactPlaneRotation_two_pi (e : J ≃ ι) :
    typeACompactPlaneRotation e (2 * Real.pi) = 1 := by
  apply Subtype.ext
  change planeBlock e (sl2Rotation (2 * Real.pi)).val = 1
  rw [sl2Rotation_two_pi]
  exact planeBlock_one e

/-- The derivative at zero of a matrix entry of a coordinate-plane rotation. -/
theorem typeACompactPlaneRotation_entry_hasDerivAt (e : J ≃ ι) (p q : ι) :
    HasDerivAt (fun t ↦ (typeACompactPlaneRotation e t).val p q)
      (((Matrix.single (e (.inl 0)) (e (.inl 1)) (1 : ℝ) -
        Matrix.single (e (.inl 1)) (e (.inl 0)) 1 : Matrix ι ι ℝ) p q)) 0 := by
  obtain ⟨p, rfl⟩ := e.surjective p
  obtain ⟨q, rfl⟩ := e.surjective q
  have h (i j : Fin 2) := (hasDerivAt_pi.mp (hasDerivAt_pi.mp sl2Rotation_hasDerivAt_zero i)) j
  cases p with
  | inl p =>
    cases q with
    | inl q =>
      simpa [typeACompactPlaneRotation_matrix, sl2CompactGenerator, sl2E, sl2F,
        LieAlgebra.SpecialLinear.val_single, Matrix.single, Matrix.sub_apply] using h p q
    | inr q =>
      simpa [typeACompactPlaneRotation_matrix, Matrix.single, Matrix.sub_apply] using
        (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  | inr p =>
    cases q with
    | inl q =>
      simpa [typeACompactPlaneRotation_matrix, Matrix.single, Matrix.sub_apply] using
        (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    | inr q =>
      simpa [typeACompactPlaneRotation_matrix, Matrix.single, Matrix.sub_apply] using
        (hasDerivAt_const (0 : ℝ) ((1 : Matrix β β ℝ) p q))

/-- The quarter rotation in the chosen plane represents the transposition
of its two coordinates in the compact Weyl quotient.

Blueprint: unitary_shimura.type_a_compact_plane_rotation
-/
theorem exists_typeACompactNormalizer_quarter (e : J ≃ ι) :
    let A := specialLinearDiagonalCartan ι
    let K := specialLinearOrthogonalSubgroup ι
    ∃ g : ↥(K ⊓ Subgroup.normalizer (A : Set SLR)),
      g.val = specialOrthogonalToSpecialLinear ι (typeACompactPlaneRotation e (Real.pi / 2)) ∧
      typeACompactNormalizerPermutation g = Equiv.swap (e (.inl 0)) (e (.inl 1)) := by
  dsimp only
  let u := specialOrthogonalToSpecialLinear ι (typeACompactPlaneRotation e (Real.pi / 2))
  let K := specialLinearOrthogonalSubgroup ι
  let A := specialLinearDiagonalCartan ι
  let σ := Equiv.swap (e (.inl 0)) (e (.inl 1))
  let d (j : ι) : ℤˣ := if j = e (.inl 0) then -1 else 1
  have hu : u ∈ K := ⟨_, rfl⟩
  have hentry (i j : ι) : u.val i j = if i = σ j then ((d j : ℤ) : ℝ) else 0 := by
    change planeBlock e (sl2Rotation (Real.pi / 2)).val i j = _
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    cases i with
    | inl i =>
      fin_cases i <;> cases j with
      | inl j =>
        fin_cases j <;>
          simp [planeBlock, sl2Rotation, σ, d, Real.cos_pi_div_two,
            Real.sin_pi_div_two]
      | inr j => simp [planeBlock, σ, Equiv.swap_apply_def]
    | inr i =>
      cases j with
      | inl j => fin_cases j <;> simp [planeBlock, σ]
      | inr j => simp [planeBlock, σ, d, Equiv.swap_apply_def, Matrix.one_apply]
  let g : ↥(K ⊓ Subgroup.normalizer (A : Set SLR)) :=
    ⟨u, hu, (mem_typeACompactNormalizer_iff hu).mpr ⟨σ, d, hentry⟩⟩
  refine ⟨g, rfl, ?_⟩
  obtain ⟨c, hc⟩ := typeACompactNormalizerPermutation_entries g
  ext j
  by_contra hne
  have hh := hc (σ j) j
  change u.val (σ j) j = _ at hh
  rw [hentry, if_pos rfl, if_neg (Ne.symm hne)] at hh
  exact (Int.cast_ne_zero.mpr (Units.ne_zero (d j))) hh

private def planeEigenMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 1; Complex.I, -Complex.I]

private theorem planeEigenMatrix_det_ne_zero : planeEigenMatrix.det ≠ 0 := by
  rw [planeEigenMatrix, Matrix.det_fin_two]
  change 1 * (-Complex.I) - 1 * Complex.I ≠ 0
  have he : 1 * (-Complex.I) - 1 * Complex.I = -(2 * Complex.I) := by ring
  rw [he]
  exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) Complex.I_ne_zero)

private def planeEigenbasis (e : J ≃ ι) : Basis ι ℂ (ι → ℂ) :=
  let B := planeBlock e (planeEigenMatrix : Matrix (Fin 2) (Fin 2) ℂ)
  let h : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr
    (isUnit_iff_ne_zero.mpr (by rw [planeBlock_det]; exact planeEigenMatrix_det_ne_zero))
  let F := B.toLin'
  let hF : Function.Bijective F :=
    (Module.End.isUnit_iff F).mp (h.map (Matrix.toLinAlgEquiv' : Matrix ι ι ℂ ≃ₐ[ℂ] Module.End ℂ (ι → ℂ)).toMonoidHom)
  (Pi.basisFun ℂ ι).map (LinearEquiv.ofBijective F hF)

private theorem planeEigenbasis_apply (e : J ≃ ι) (i : ι) :
    planeEigenbasis e i = (planeBlock e planeEigenMatrix).col i := by
  change (planeBlock e planeEigenMatrix).toLin' (Pi.basisFun ℂ ι i) = _
  rw [Matrix.toLin'_apply, Pi.basisFun_apply, Matrix.mulVec_single_one]

private theorem sl2Rotation_mul_planeEigenMatrix (t : ℝ) :
    ((sl2Rotation t).val.map (algebraMap ℝ ℂ)) * planeEigenMatrix =
      planeEigenMatrix * Matrix.diagonal
        ![Complex.exp (Complex.I * (t : ℂ)), Complex.exp (-Complex.I * (t : ℂ))] := by
  have hp : Complex.exp (Complex.I * (t : ℂ)) =
      (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hn : Complex.exp (-Complex.I * (t : ℂ)) =
      (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I := by
    rw [neg_mul, mul_comm Complex.I, ← neg_mul, Complex.exp_mul_I, Complex.cos_neg,
      Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin, neg_mul, sub_eq_add_neg]
  rw [hp, hn]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Rotation, planeEigenMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp [Complex.I_sq]

omit [Fintype ι] [DecidableEq ι] [Fintype β] in
private theorem planeBlock_map {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (e : J ≃ ι) (A : Matrix (Fin 2) (Fin 2) R) :
    (planeBlock e A).map f = planeBlock e (A.map f) := by
  ext i j
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  cases i <;> cases j <;> simp [planeBlock, Matrix.one_apply]

omit [Fintype ι] [Fintype β] in
private theorem planeBlock_diagonal {R : Type*} [Zero R] [One R]
    (e : J ≃ ι) (d : Fin 2 → R) :
    planeBlock e (Matrix.diagonal d) =
      Matrix.diagonal (fun i ↦ Sum.elim d (fun _ : β ↦ 1) (e.symm i)) := by
  ext i j
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  cases i <;> cases j <;> simp [planeBlock, Matrix.diagonal_apply, Matrix.one_apply]

/-- A coordinate-plane rotation has weights \(1\) and \(-1\) on the two
complex eigenlines of the plane and weight zero on its complement.

Blueprint: unitary_shimura.type_a_compact_plane_rotation
-/
theorem typeACompactPlaneRotation_coordinate_weights (e : J ≃ ι) :
    ∃ b : Basis ι ℂ (ι → ℂ),
      ∀ t i, ((typeACompactPlaneRotation e t).val.map (algebraMap ℝ ℂ)).toLin' (b i) =
        Complex.exp ((((if i = e (.inl 0) then (1 : ℤ) else 0) -
          (if i = e (.inl 1) then 1 else 0) : ℤ) : ℂ) * Complex.I * (t : ℂ)) • b i := by
  refine ⟨planeEigenbasis e, ?_⟩
  intro t i
  let d : Fin 2 → ℂ := ![Complex.exp (Complex.I * (t : ℂ)),
    Complex.exp (-Complex.I * (t : ℂ))]
  let B := planeBlock e planeEigenMatrix
  have hm : ((typeACompactPlaneRotation e t).val.map (algebraMap ℝ ℂ)) * B =
      B * Matrix.diagonal (fun l ↦ Sum.elim d (fun _ : β ↦ 1) (e.symm l)) := by
    change (planeBlock e (sl2Rotation t).val).map (algebraMap ℝ ℂ) * B = _
    rw [planeBlock_map, ← planeBlock_diagonal, ← planeBlock_mul, ← planeBlock_mul,
      sl2Rotation_mul_planeEigenMatrix]
  have hc : (Sum.elim d (fun _ : β ↦ 1) (e.symm i)) =
      Complex.exp ((((if i = e (.inl 0) then (1 : ℤ) else 0) -
        (if i = e (.inl 1) then 1 else 0) : ℤ) : ℂ) * Complex.I * (t : ℂ)) := by
    obtain ⟨i, rfl⟩ := e.surjective i
    cases i with
    | inl i => fin_cases i <;> simp [d]
    | inr i => simp [d]
  rw [planeEigenbasis_apply, Matrix.toLin'_apply, ← hc]
  ext l
  have hh := congrArg (fun C : Matrix ι ι ℂ ↦ C l i) hm
  rw [Matrix.mul_diagonal] at hh
  simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply, Pi.smul_apply,
    smul_eq_mul, mul_comm] using hh

/-- A coordinate-plane rotation has weights \(1\) and \(-1\) on the two
complex eigenlines of the plane and weight zero on its complement.

Blueprint: unitary_shimura.type_a_compact_plane_rotation
-/
theorem typeACompactPlaneRotation_weights (e : J ≃ ι) :
    ∃ (b : Basis ι ℂ (ι → ℂ)) (p q : ι), p ≠ q ∧
      ∀ t i, ((typeACompactPlaneRotation e t).val.map (algebraMap ℝ ℂ)).toLin' (b i) =
        Complex.exp ((((if i = p then (1 : ℤ) else 0) -
          (if i = q then 1 else 0) : ℤ) : ℂ) * Complex.I * (t : ℂ)) • b i := by
  obtain ⟨b, hb⟩ := typeACompactPlaneRotation_coordinate_weights e
  exact ⟨b, e (.inl 0), e (.inl 1),
    fun h ↦ Fin.zero_ne_one (Sum.inl.inj (e.injective h)), hb⟩


section Level

variable [LinearOrder ι] {E H α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace (Matrix.specialOrthogonalGroup ι ℝ)]
  [ChartedSpace H (Matrix.specialOrthogonalGroup ι ℝ)]

local notation "W[" j "]" => (⋀[ℂ]^j (ι → ℂ))
local notation "V[" j "]" => (W[j] ⊗[ℂ] W[j])

local instance planeRotationRealModule (j : ℕ) : Module ℝ V[j] :=
  Module.restrictScalars ℝ ℂ V[j]

local instance planeRotationScalarTower (j : ℕ) : IsScalarTower ℝ ℂ V[j] :=
  IsScalarTower.restrictScalars ℝ ℂ V[j]

set_option backward.isDefEq.respectTransparency false in
/-- The exterior tensor square has level at most two along the actual
coordinate-plane rotations whenever the rotation curves and the
representation are smooth in the given compact atlas.

Blueprint: unitary_shimura.type_a_compact_plane_rotation
-/
theorem hasRepresentationLevelAtMost_exteriorTensor_typeAPlaneRotations
    (j : ℕ) (hV : Module.Finite ℂ V[j])
    (hρ : IsSmoothFiniteRepresentation (K := SO) (W := V[j]) (I := I) hV
      (compactExteriorTensorRepresentation (ι := ι) j))
    (e : α → J ≃ ι) (he : ∀ a, ContMDiff 𝓘(ℝ, ℝ) I ∞ (typeACompactPlaneRotation (e a))) :
    HasRepresentationLevelAtMost (K := SO) (V := V[j]) (I := I) hV
      (compactExteriorTensorRepresentation (ι := ι) j) hρ
      (fun a ↦ rootCompactGenerator (I := I) (typeACompactPlaneRotation (e a))
        (typeACompactPlaneRotation_zero (e a))) 2 := by
  exact hasRepresentationLevelAtMost_exteriorTensor_of_single_plane
    (I := I) j hV hρ (fun a ↦ typeACompactPlaneRotation (e a)) he
    (fun a ↦ typeACompactPlaneRotation_zero (e a)) (fun a ↦ typeACompactPlaneRotation_weights (e a))

end Level


section Normalized

variable {E H F B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace (Matrix.SpecialLinearGroup ι ℝ)]
  [ChartedSpace H (Matrix.SpecialLinearGroup ι ℝ)]
  [LieGroup I ∞ (Matrix.SpecialLinearGroup ι ℝ)]
  [BoundarylessManifold I (Matrix.SpecialLinearGroup ι ℝ)]
  [T2Space (Matrix.SpecialLinearGroup ι ℝ)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace B]
  {IC : ModelWithCorners ℝ F B} [TopologicalSpace (Matrix.specialOrthogonalGroup ι ℝ)]
  [ChartedSpace B (Matrix.specialOrthogonalGroup ι ℝ)]

local instance typeAPlaneTargetMinSmoothness : LieGroup I (minSmoothness ℝ 3) SLR :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

set_option backward.isDefEq.respectTransparency false in
/-- A normalized compact rotation whose root homomorphism integrates
to the coordinate-plane inclusion equals the literal block rotation.

Blueprint: unitary_shimura.type_a_compact_plane_rotation
-/
theorem normalizedRootRotation_eq_typeACompactPlaneRotation (e : J ≃ ι)
    (φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I SLR)
    (γ : ℝ → SO)
    (hγ : IsNormalizedRootRotation (IG := I) (IK := IC)
      (specialOrthogonalToSpecialLinear ι) φ γ)
    (hi : ContMDiff IC I ∞ (specialOrthogonalToSpecialLinear ι))
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (typeASpecialLinearPlaneInclusion e))
    (hdf : ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I (typeASpecialLinearPlaneInclusion e) 1 X =
        φ (sl2TangentLieEquiv X)) :
    γ = typeACompactPlaneRotation e := by
  have h := hγ.project_eq_map_sl2Rotation hi (typeASpecialLinearPlaneInclusion e) hf hdf
  funext t
  apply Subtype.ext
  have he := congrArg (fun g : SLR ↦ g.val)
    ((congrFun h t).trans (typeACompactPlaneRotation_projects e t).symm)
  exact he

variable [LinearOrder ι] {α : Type*}

local notation "W[" j "]" => (⋀[ℂ]^j (ι → ℂ))
local notation "V[" j "]" => (W[j] ⊗[ℂ] W[j])

local instance normalizedPlaneRealModule (j : ℕ) : Module ℝ V[j] :=
  Module.restrictScalars ℝ ℂ V[j]

local instance normalizedPlaneScalarTower (j : ℕ) : IsScalarTower ℝ ℂ V[j] :=
  IsScalarTower.restrictScalars ℝ ℂ V[j]

set_option backward.isDefEq.respectTransparency false in
/-- The type A exterior tensor square has level at most two for a family
of normalized compact root rotations integrated by the coordinate-plane
special linear inclusions.

Blueprint: unitary_shimura.type_a_compact_plane_rotation
-/
theorem hasRepresentationLevelAtMost_exteriorTensor_typeANormalizedRotations
    (j : ℕ) (hV : Module.Finite ℂ V[j])
    (hρ : IsSmoothFiniteRepresentation (K := SO) (W := V[j]) (I := IC) hV
      (compactExteriorTensorRepresentation (ι := ι) j))
    (e : α → J ≃ ι)
    (φ : α → LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I SLR)
    (γ : α → ℝ → SO)
    (hγ : ∀ a, IsNormalizedRootRotation (IG := I) (IK := IC)
      (specialOrthogonalToSpecialLinear ι) (φ a) (γ a))
    (hi : ContMDiff IC I ∞ (specialOrthogonalToSpecialLinear ι))
    (hf : ∀ a, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (typeASpecialLinearPlaneInclusion (e a)))
    (hdf : ∀ a (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I (typeASpecialLinearPlaneInclusion (e a)) 1 X =
        φ a (sl2TangentLieEquiv X)) :
    HasRepresentationLevelAtMost (K := SO) (V := V[j]) (I := IC) hV
      (compactExteriorTensorRepresentation (ι := ι) j) hρ
      (fun a ↦ rootCompactGenerator (I := IC) (γ a) (hγ a).2.1) 2 := by
  apply hasRepresentationLevelAtMost_exteriorTensor_of_single_plane (I := IC) j hV hρ
    γ (fun a ↦ (hγ a).1) (fun a ↦ (hγ a).2.1)
  intro a
  rw [normalizedRootRotation_eq_typeACompactPlaneRotation (e a) (φ a) (γ a)
    (hγ a) hi (hf a) (hdf a)]
  exact typeACompactPlaneRotation_weights (e a)


section CompactSubgroup

set_option quotPrecheck false in
local notation "KC" => ↥(specialLinearOrthogonalSubgroup ι)
local notation "L[" j "," x "]" => compactExteriorTensorOrbitSpan j x
set_option quotPrecheck false in
local notation "r" => (specialOrthogonalEquivSpecialLinearOrthogonalSubgroup (ι := ι)).symm.toMonoidHom

variable [TopologicalSpace ↥(specialLinearOrthogonalSubgroup ι)]
  [ChartedSpace B ↥(specialLinearOrthogonalSubgroup ι)]

omit [LinearOrder ι] [TopologicalSpace ↥(Matrix.specialOrthogonalGroup ι ℝ)]
  [ChartedSpace B ↥(Matrix.specialOrthogonalGroup ι ℝ)] in
/-- When the normalized root homomorphism integrates to the standard
plane inclusion, its compact quarter rotation induces the coordinate swap.

Blueprint: unitary_shimura.type_a_compact_plane_rotation
-/
theorem exists_typeACompactNormalizer_normalizedQuarter (e : J ≃ ι)
    (φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I SLR)
    (γ : ℝ → KC)
    (hγ : IsNormalizedRootRotation (IG := I) (IK := IC)
      (specialLinearOrthogonalSubgroup ι).subtype φ γ)
    (hi : ContMDiff IC I ∞ (specialLinearOrthogonalSubgroup ι).subtype)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (typeASpecialLinearPlaneInclusion e))
    (hdf : ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I (typeASpecialLinearPlaneInclusion e) 1 X =
        φ (sl2TangentLieEquiv X)) :
    let A := specialLinearDiagonalCartan ι
    let K := specialLinearOrthogonalSubgroup ι
    ∃ g : ↥(K ⊓ Subgroup.normalizer (A : Set SLR)),
      g.val = (γ (Real.pi / 2)).val ∧
      typeACompactNormalizerPermutation g = Equiv.swap (e (.inl 0)) (e (.inl 1)) := by
  obtain ⟨g, hg, hσ⟩ := exists_typeACompactNormalizer_quarter e
  have hproj := congrFun (hγ.project_eq_map_sl2Rotation hi _ hf hdf) (Real.pi / 2)
  refine ⟨g, hg.trans ?_, hσ⟩
  exact (typeACompactPlaneRotation_projects e (Real.pi / 2)).trans hproj.symm

local instance typeAOrbitModule (j : ℕ) (x : V[j]) : Module ℂ ↥(L[j,x]).toSubmodule :=
  (L[j,x]).toSubmodule.module

local instance typeAOrbitAddCommGroup (j : ℕ) (x : V[j]) :
    AddCommGroup ↥(L[j,x]).toSubmodule :=
  Module.addCommMonoidToAddCommGroup ℂ

local instance typeAOrbitRealModule (j : ℕ) (x : V[j]) : Module ℝ ↥(L[j,x]).toSubmodule :=
  Module.restrictScalars ℝ ℂ _

local instance typeAOrbitScalarTower (j : ℕ) (x : V[j]) :
    IsScalarTower ℝ ℂ ↥(L[j,x]).toSubmodule :=
  IsScalarTower.restrictScalars ℝ ℂ _

omit [TopologicalSpace ↥(Matrix.specialOrthogonalGroup ι ℝ)]
  [ChartedSpace B ↥(Matrix.specialOrthogonalGroup ι ℝ)] in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The compact orbit span in the actual type A compact subgroup is smooth
and has level at most two when its matrix entries are smooth and the
coordinate-plane inclusions integrate the prescribed root homomorphisms.

Blueprint: unitary_shimura.type_a_compact_plane_rotation
-/
theorem exists_smooth_level_two_typeACompactExteriorTensorOrbit
    (j : ℕ) (x : V[j]) (hV : Module.Finite ℂ V[j])
    (hW : Module.Finite ℂ ↥(L[j,x]).toSubmodule)
    (hEntry : ∀ a b, ContMDiff IC 𝓘(ℝ, ℝ) ∞ (fun g : KC ↦ g.val.val a b))
    (e : α → J ≃ ι)
    (φ : α → LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I SLR)
    (γ : α → ℝ → KC)
    (hγ : ∀ a, IsNormalizedRootRotation (IG := I) (IK := IC)
      (specialLinearOrthogonalSubgroup ι).subtype (φ a) (γ a))
    (hi : ContMDiff IC I ∞ (specialLinearOrthogonalSubgroup ι).subtype)
    (hf : ∀ a, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (typeASpecialLinearPlaneInclusion (e a)))
    (hdf : ∀ a (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I (typeASpecialLinearPlaneInclusion (e a)) 1 X =
        φ a (sl2TangentLieEquiv X)) :
    ∃ hWsm : IsSmoothFiniteRepresentation (K := KC) (W := ↥(L[j,x]).toSubmodule) (I := IC) hW
        ((L[j,x]).toRepresentation.comp r),
      HasRepresentationLevelAtMost hW _ hWsm
        (fun a ↦ rootCompactGenerator (I := IC) (γ a) (hγ a).2.1) 2 := by
  have hMatrix (g : KC) : (r g).val = g.val.val :=
    congrArg (fun k : KC ↦ k.val.val)
      (specialOrthogonalEquivSpecialLinearOrthogonalSubgroup.apply_symm_apply g)
  have hEntry' (a b : ι) : ContMDiff IC 𝓘(ℝ, ℝ) ∞ (fun g : KC ↦ (r g).val a b) := by
    simp_rw [hMatrix]
    exact hEntry a b
  have hVsm := isSmoothFiniteRepresentation_compactExteriorTensor_comp (I := IC) r j hV hEntry'
  have hWsm :=
    isSmoothFiniteRepresentation_compactExteriorTensorOrbit_comp (I := IC) r j x hV hW hEntry'
  refine ⟨hWsm, hasRepresentationLevelAtMost_compactExteriorTensorOrbit_comp r j x hV hW
    hVsm hWsm _ 2 ?_⟩
  apply hasRepresentationLevelAtMost_exteriorTensor_comp_of_single_plane (I := IC) r j hV hVsm
    γ (fun a ↦ (hγ a).1) (fun a ↦ (hγ a).2.1)
  intro a
  have hcurve (t : ℝ) : r (γ a t) = typeACompactPlaneRotation (e a) t := by
    apply Subtype.ext
    rw [hMatrix]
    exact congrArg (fun g : SLR ↦ g.val)
      ((congrFun ((hγ a).project_eq_map_sl2Rotation hi _ (hf a) (hdf a)) t).trans
        (typeACompactPlaneRotation_projects (e a) t).symm)
  simp_rw [hcurve]
  exact typeACompactPlaneRotation_weights (e a)

end CompactSubgroup

end Normalized

end Langlands.RealCoveringGroups
