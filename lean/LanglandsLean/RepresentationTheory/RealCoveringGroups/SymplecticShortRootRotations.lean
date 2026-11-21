import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticCoordinateRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneRotationLift
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Standard short-root rotations in symplectic coordinates

The real rotation of two coordinates acts on the two corresponding
symplectic pairs by the same matrix in both blocks. Its lift is compared
with the opposite rotations in the two coordinate planes.
-/

noncomputable section

open Matrix
open scoped Matrix

namespace Langlands.RealCoveringGroups

local notation "SMat" α:arg => Matrix (α ⊕ α) (α ⊕ α) ℝ

section Blocks

variable {α β ι : Type*}
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]

/-- The identification of the two sets of symplectic pairs with the
indices of the whole defining representation. -/
def symplecticBlockIndex (e : α ⊕ β ≃ ι) :
    ((α ⊕ α) ⊕ (β ⊕ β)) ≃ ι ⊕ ι :=
  (Equiv.sumSumSumComm α α β β).trans (Equiv.sumCongr e e)

private theorem reindexAlgEquiv_apply_image {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (f : m ≃ n) (A : Matrix m m ℝ) (i j : m) :
    reindexAlgEquiv ℝ ℝ f A (f i) (f j) = A i j := by
  change A (f.symm (f i)) (f.symm (f j)) = _
  rw [f.symm_apply_apply, f.symm_apply_apply]

private theorem symplecticBlockIndex_J (e : α ⊕ β ≃ ι) :
    reindexAlgEquiv ℝ ℝ (symplecticBlockIndex e) (fromBlocks (J α ℝ) 0 0 (J β ℝ)) =
      J ι ℝ := by
  let f := symplecticBlockIndex e
  ext u v
  obtain ⟨i, rfl⟩ := f.surjective u
  obtain ⟨j, rfl⟩ := f.surjective v
  change reindexAlgEquiv ℝ ℝ f (fromBlocks (J α ℝ) 0 0 (J β ℝ)) (f i) (f j) = _
  rw [reindexAlgEquiv_apply_image]
  rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;>
    simp [f, symplecticBlockIndex, Equiv.sumSumSumComm, Equiv.sumCongr, Matrix.J,
      Matrix.one_apply]

/-- Extend a symplectic matrix by the identity on the complementary
symplectic pairs.

Blueprint: unitary_shimura.symplectic_coordinate_rotations
-/
def symplecticBlockInclusion (e : α ⊕ β ≃ ι) :
    symplecticGroup α ℝ →* symplecticGroup ι ℝ where
  toFun g := ⟨reindexAlgEquiv ℝ ℝ (symplecticBlockIndex e)
      (fromBlocks (g : SMat α) 0 0 (1 : SMat β)), by
    apply SymplecticGroup.mem_iff.mpr
    let f := reindexAlgEquiv ℝ ℝ (symplecticBlockIndex e)
    let B := fromBlocks (g : SMat α) 0 0 (1 : SMat β)
    have hj : f (fromBlocks (J α ℝ) 0 0 (J β ℝ)) = J ι ℝ := symplecticBlockIndex_J e
    have ht : f Bᵀ = (f B)ᵀ := rfl
    have hg := SymplecticGroup.mem_iff.mp g.property
    have hB : B * fromBlocks (J α ℝ) 0 0 (J β ℝ) * Bᵀ =
        fromBlocks (J α ℝ) 0 0 (J β ℝ) := by
      change fromBlocks (g : SMat α) 0 0 (1 : SMat β) * _ *
        (fromBlocks (g : SMat α) 0 0 (1 : SMat β))ᵀ = _
      simp [fromBlocks_multiply, fromBlocks_transpose, hg]
    change f B * J ι ℝ * (f B)ᵀ = J ι ℝ
    rw [← hj, ← ht, ← map_mul, ← map_mul, hB]⟩
  map_one' := by
    apply Subtype.ext
    change reindexAlgEquiv ℝ ℝ (symplecticBlockIndex e)
      (fromBlocks (1 : SMat α) 0 0 (1 : SMat β)) = 1
    rw [fromBlocks_one, map_one]
  map_mul' g h := by
    apply Subtype.ext
    let f := reindexAlgEquiv ℝ ℝ (symplecticBlockIndex e)
    change f (fromBlocks ((g : SMat α) * (h : SMat α)) 0 0 (1 : SMat β)) =
      f (fromBlocks (g : SMat α) 0 0 (1 : SMat β)) *
        f (fromBlocks (h : SMat α) 0 0 (1 : SMat β))
    rw [← map_mul, fromBlocks_multiply]
    simp

/-- The entries of the block inclusion in the summand indices.

Blueprint: unitary_shimura.symplectic_coordinate_rotations
-/
theorem symplecticBlockInclusion_apply_index (e : α ⊕ β ≃ ι)
    (g : symplecticGroup α ℝ) (p q : (α ⊕ α) ⊕ (β ⊕ β)) :
    (symplecticBlockInclusion e g : SMat ι) (symplecticBlockIndex e p) (symplecticBlockIndex e q) =
      fromBlocks (g : SMat α) 0 0 (1 : SMat β) p q :=
  reindexAlgEquiv_apply_image _ _ _ _

/-- Extending by the identity is continuous for the matrix topologies.

Blueprint: unitary_shimura.symplectic_coordinate_rotations
-/
theorem continuous_symplecticBlockInclusion (e : α ⊕ β ≃ ι) :
    Continuous (symplecticBlockInclusion e) := by
  let f := symplecticBlockIndex e
  have hc (i j : α ⊕ α) : Continuous (fun g : symplecticGroup α ℝ ↦ (g : SMat α) i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro u
  apply continuous_pi
  intro v
  change Continuous (fun g : symplecticGroup α ℝ ↦
    fromBlocks (g : SMat α) 0 0 (1 : SMat β) (f.symm u) (f.symm v))
  cases f.symm u <;> cases f.symm v
  · exact hc _ _
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const

/-- Coordinate rotations on the summand extend by zero angles on its
complement.

Blueprint: unitary_shimura.symplectic_coordinate_rotations
-/
theorem symplecticBlockInclusion_coordinateRotations (e : α ⊕ β ≃ ι) (t : α → ℝ) :
    symplecticBlockInclusion e (symplecticCoordinateRotations (Multiplicative.ofAdd t)) =
      symplecticCoordinateRotations
        (Multiplicative.ofAdd (Sum.elim t (fun _ : β ↦ 0) ∘ e.symm)) := by
  let f := symplecticBlockIndex e
  apply Subtype.ext
  ext u v
  obtain ⟨i, rfl⟩ := f.surjective u
  obtain ⟨j, rfl⟩ := f.surjective v
  change reindexAlgEquiv ℝ ℝ f
      (fromBlocks (symplecticCoordinateRotations (Multiplicative.ofAdd t) : SMat α)
        0 0 (1 : SMat β)) (f i) (f j) =
    (symplecticCoordinateRotations
      (Multiplicative.ofAdd (Sum.elim t (fun _ : β ↦ 0) ∘ e.symm)) : SMat ι) (f i) (f j)
  rw [reindexAlgEquiv_apply_image, symplecticCoordinateRotations_coe,
    symplecticCoordinateRotations_coe]
  rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;>
    simp [f, symplecticBlockIndex, Equiv.sumSumSumComm, Equiv.sumCongr,
      Matrix.one_apply, Matrix.diagonal_apply]

end Blocks

/-- The two chosen coordinates and their complement partition the index set.

Blueprint: unitary_shimura.symplectic_coordinate_rotations
-/
def symplecticPairEquiv {ι : Type*} (i j : ι) (hij : i ≠ j) :
    Fin 2 ⊕ {a : ι // a ≠ i ∧ a ≠ j} ≃ ι := by
  classical
  let f : Fin 2 → ι := ![i, j]
  have hf : Function.Injective f := by
    intro a b he
    fin_cases a <;> fin_cases b <;> simp_all [f, Ne.symm hij]
  have hs : {a : ι | a ≠ i ∧ a ≠ j} = (Set.range f)ᶜ := by
    ext a
    constructor
    · rintro ⟨hi, hj⟩ ⟨k, rfl⟩
      fin_cases k <;> simp_all [f]
    · intro ha
      refine ⟨fun he ↦ ha ⟨0, ?_⟩, fun he ↦ ha ⟨1, ?_⟩⟩
      · simpa [f] using he.symm
      · simpa [f] using he.symm
  exact ((Equiv.ofInjective f hf).sumCongr (Equiv.setCongr hs)).trans (Equiv.sumCompl _)

@[simp] theorem symplecticPairEquiv_zero {ι : Type*} (i j : ι) (hij : i ≠ j) :
    symplecticPairEquiv i j hij (Sum.inl 0) = i := rfl

@[simp] theorem symplecticPairEquiv_one {ι : Type*} (i j : ι) (hij : i ≠ j) :
    symplecticPairEquiv i j hij (Sum.inl 1) = j := rfl

section Plane

private theorem sl2Rotation_transpose_mul (t : ℝ) :
    (sl2Rotation t : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (sl2Rotation t : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Rotation, Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith [Real.sin_sq_add_cos_sq t]

/-- The real two-coordinate rotation acts by the same rank-one matrix
in both symplectic blocks.

Blueprint: unitary_shimura.symplectic_coordinate_rotations
-/
def symplecticPlaneRotation (t : ℝ) : symplecticGroup (Fin 2) ℝ :=
  ⟨fromBlocks (sl2Rotation t : Matrix (Fin 2) (Fin 2) ℝ) 0 0
      (sl2Rotation t : Matrix (Fin 2) (Fin 2) ℝ), by
    rw [SymplecticGroup.fromBlocks_mem_iff]
    simp [sl2Rotation_transpose_mul]⟩

/-- The real two-coordinate rotation is continuous.

Blueprint: unitary_shimura.symplectic_coordinate_rotations
-/
theorem continuous_symplecticPlaneRotation : Continuous symplecticPlaneRotation := by
  have hc (i j : Fin 2) : Continuous (fun t : ℝ ↦
      (sl2Rotation t : Matrix (Fin 2) (Fin 2) ℝ) i j) := by
    fin_cases i <;> fin_cases j <;> simp [sl2Rotation] <;> fun_prop
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  cases i <;> cases j
  · exact hc _ _
  · exact continuous_const
  · exact continuous_const
  · exact hc _ _

@[simp] theorem symplecticPlaneRotation_zero : symplecticPlaneRotation 0 = 1 := by
  apply Subtype.ext
  change fromBlocks (sl2Rotation 0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
    (sl2Rotation 0 : Matrix (Fin 2) (Fin 2) ℝ) = 1
  rw [sl2Rotation_zero]
  exact fromBlocks_one

private theorem symplecticPlaneRotation_pi_matrix :
    (symplecticPlaneRotation Real.pi : SMat (Fin 2)) = -1 := by
  change fromBlocks (sl2Rotation Real.pi : Matrix (Fin 2) (Fin 2) ℝ) 0 0
    (sl2Rotation Real.pi : Matrix (Fin 2) (Fin 2) ℝ) = -1
  rw [sl2Rotation_pi]
  change fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 (-1) = -1
  simpa only [fromBlocks_one, neg_zero] using
    (fromBlocks_neg (1 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ)
      (0 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)).symm

private def firstPhase (t : ℝ) : Fin 2 → ℝ := ![t, 0]

private def oppositeAngles (t : ℝ) : Fin 2 → ℝ := ![t, -t]

private theorem firstPhase_continuous : Continuous firstPhase := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_id
  · exact continuous_const

private theorem firstPhase_zero : firstPhase 0 = 0 := by
  funext i
  fin_cases i <;> simp [firstPhase]

private theorem oppositeAngles_continuous : Continuous oppositeAngles := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_id
  · exact continuous_neg

private theorem oppositeRotation_pi_matrix :
    (symplecticCoordinateRotations (Multiplicative.ofAdd (oppositeAngles Real.pi)) :
      SMat (Fin 2)) = -1 := by
  rw [symplecticCoordinateRotations_coe]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [oppositeAngles]

private theorem symplecticPlaneRotation_intertwines (t : ℝ) :
    let u := symplecticCoordinateRotations (Multiplicative.ofAdd (firstPhase (Real.pi / 2))) *
      symplecticPlaneRotation (Real.pi / 4)
    u * symplecticCoordinateRotations (Multiplicative.ofAdd (oppositeAngles t)) =
      symplecticPlaneRotation t * u := by
  dsimp only
  apply Subtype.ext
  change
    (symplecticCoordinateRotations (Multiplicative.ofAdd (firstPhase (Real.pi / 2))) :
      SMat (Fin 2)) *
      (symplecticPlaneRotation (Real.pi / 4) : SMat (Fin 2)) *
      (symplecticCoordinateRotations (Multiplicative.ofAdd (oppositeAngles t)) :
        SMat (Fin 2)) =
    (symplecticPlaneRotation t : SMat (Fin 2)) *
      ((symplecticCoordinateRotations (Multiplicative.ofAdd (firstPhase (Real.pi / 2))) :
        SMat (Fin 2)) * (symplecticPlaneRotation (Real.pi / 4) : SMat (Fin 2)))
  simp only [symplecticCoordinateRotations_coe, symplecticPlaneRotation, Subtype.coe_mk,
    fromBlocks_multiply, fromBlocks_inj, zero_mul, mul_zero, add_zero, zero_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [firstPhase, oppositeAngles, sl2Rotation, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.diagonal_apply, Real.cos_pi_div_two, Real.sin_pi_div_two,
        Real.cos_pi_div_four, Real.sin_pi_div_four] <;> ring

/-- A quarter-turn in the first coordinate conjugates the standard rotation
for the difference root to the rotation for the sum root.

Blueprint: unitary_shimura.symplectic_coordinate_rotations
-/
def symplecticPlaneRotationPlus (t : ℝ) : symplecticGroup (Fin 2) ℝ :=
  let u := symplecticCoordinateRotations (Multiplicative.ofAdd (firstPhase (Real.pi / 2)))
  u * symplecticPlaneRotation t * u⁻¹

/-- The sum-root rotation has scalar cosine blocks and opposite symmetric
sine blocks.

Blueprint: unitary_shimura.symplectic_coordinate_rotations
-/
theorem symplecticPlaneRotationPlus_matrix (t : ℝ) :
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    (symplecticPlaneRotationPlus t : SMat (Fin 2)) =
      fromBlocks (Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        ((-Real.sin t) • S) (Real.sin t • S) (Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  dsimp only [symplecticPlaneRotationPlus]
  let u : Multiplicative (Fin 2 → ℝ) := Multiplicative.ofAdd (firstPhase (Real.pi / 2))
  change ((symplecticCoordinateRotations u * symplecticPlaneRotation t *
    (symplecticCoordinateRotations u)⁻¹ : symplecticGroup (Fin 2) ℝ) : SMat (Fin 2)) = _
  rw [← map_inv]
  change (symplecticCoordinateRotations u : SMat (Fin 2)) *
    (symplecticPlaneRotation t : SMat (Fin 2)) *
    (symplecticCoordinateRotations (Multiplicative.ofAdd (-firstPhase (Real.pi / 2))) :
      SMat (Fin 2)) = _
  simp only [u, symplecticCoordinateRotations_coe, symplecticPlaneRotation, Subtype.coe_mk,
    fromBlocks_multiply, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [firstPhase, sl2Rotation, Matrix.mul_apply, Matrix.diagonal_apply,
        Real.cos_pi_div_two, Real.sin_pi_div_two]


/-- Conjugation by the real quarter-turn interchanges the two coordinate
phase rotations of the symplectic plane.

Blueprint: unitary_shimura.type_c_double_edge_rotations
-/
theorem symplecticPlaneRotation_quarter_interchanges_coordinateRotations (t : ℝ) :
    symplecticPlaneRotation (Real.pi / 2) *
        symplecticCoordinateRotations (Multiplicative.ofAdd (![t, 0] : Fin 2 → ℝ)) =
      symplecticCoordinateRotations (Multiplicative.ofAdd (![0, t] : Fin 2 → ℝ)) *
        symplecticPlaneRotation (Real.pi / 2) := by
  apply Subtype.ext
  simp only [Submonoid.coe_mul, symplecticCoordinateRotations_coe,
    symplecticPlaneRotation, fromBlocks_multiply, fromBlocks_inj,
    zero_mul, mul_zero, zero_add, add_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sl2Rotation, Matrix.mul_apply, Matrix.diagonal_apply,
        Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- The difference of the coordinate phase rotations is conjugate to
the real plane rotation by the indicated compact element.

Blueprint: unitary_shimura.type_c_double_edge_rotations
-/
theorem symplecticPlaneRotation_opposite_coordinateRotations (t : ℝ) :
    let u := symplecticCoordinateRotations
      (Multiplicative.ofAdd (![Real.pi / 2, 0] : Fin 2 → ℝ)) *
        symplecticPlaneRotation (Real.pi / 4)
    u * symplecticCoordinateRotations (Multiplicative.ofAdd (![t, -t] : Fin 2 → ℝ)) =
      symplecticPlaneRotation t * u :=
  symplecticPlaneRotation_intertwines t

/-- The real plane rotation belongs to the orthogonal subgroup of the
symplectic matrix group.

Blueprint: unitary_shimura.type_c_double_edge_rotations
-/
theorem symplecticPlaneRotation_mem_orthogonalGroup (t : ℝ) :
    (symplecticPlaneRotation t : SMat (Fin 2)) ∈ Matrix.orthogonalGroup (Fin 2 ⊕ Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  simp only [symplecticPlaneRotation, Subtype.coe_mk, fromBlocks_transpose,
    transpose_zero, fromBlocks_multiply, mul_zero, zero_mul, add_zero, zero_add,
    sl2Rotation_transpose_mul, fromBlocks_one]

end Plane

section Lift

variable {β ι : Type*}

private def extendAngles (e : Fin 2 ⊕ β ≃ ι) (t : Fin 2 → ℝ) : ι → ℝ :=
  Sum.elim t (fun _ : β ↦ 0) ∘ e.symm

private theorem continuous_extendAngles (e : Fin 2 ⊕ β ≃ ι) :
    Continuous (extendAngles e) := by
  apply continuous_pi
  intro a
  change Continuous (fun t : Fin 2 → ℝ ↦ (Sum.elim t (fun _ : β ↦ 0)) (e.symm a))
  cases e.symm a
  · exact continuous_apply _
  · exact continuous_const

private theorem extendAngles_zero (e : Fin 2 ⊕ β ≃ ι) : extendAngles e 0 = 0 := by
  funext a
  change (Sum.elim (0 : Fin 2 → ℝ) (fun _ : β ↦ 0)) (e.symm a) = 0
  cases e.symm a <;> rfl

private theorem extendAngles_opposite [DecidableEq ι] (e : Fin 2 ⊕ β ≃ ι) (t : ℝ) :
    extendAngles e (oppositeAngles t) =
      Pi.single (e (Sum.inl 0)) t - Pi.single (e (Sum.inl 1)) t := by
  funext a
  obtain ⟨b, rfl⟩ := e.surjective a
  simp only [extendAngles, Function.comp_apply, e.symm_apply_apply, Pi.sub_apply, Pi.single_apply]
  rcases b with i | j
  · fin_cases i <;> simp [oppositeAngles, e.injective.eq_iff]
  · simp [e.injective.eq_iff]

/-- An identity-based path in a covering group commutes with an element
whenever the projected path commutes with its projection.

Blueprint: unitary_shimura.symplectic_coordinate_rotations
-/
theorem commute_of_projected_lift_curve {G E : Type*}
    [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (p : E →* G) (hp : IsCoveringMap (p : E → G))
    (f : ℝ → E) (hf : Continuous f) (h0 : f 0 = 1)
    (y : E) (h : ∀ t, Commute (p (f t)) (p y)) (t : ℝ) : Commute (f t) y := by
  have he : (fun s : ℝ ↦ f s * y) = fun s : ℝ ↦ y * f s := by
    apply hp.eq_of_comp_eq (hf.mul continuous_const) (continuous_const.mul hf) (a := (0 : ℝ))
    · funext s
      change p (f s * y) = p (y * f s)
      rw [map_mul, map_mul, (h s).eq]
    · simp [h0]
  exact congrFun he t

private theorem commute_of_symplectic_matrix_eq_neg_one
    (g u : symplecticGroup (Fin 2) ℝ) (hu : (u : SMat (Fin 2)) = -1) : Commute g u := by
  apply Subtype.ext
  change (g : SMat (Fin 2)) * (u : SMat (Fin 2)) =
    (u : SMat (Fin 2)) * (g : SMat (Fin 2))
  rw [hu]
  simp

variable [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]

/-- The identity-based lift of the standard real two-coordinate rotation
has half-turn endpoint equal to the quotient of the two lifted coordinate
half-turns.

Blueprint: unitary_shimura.symplectic_coordinate_rotations
-/
theorem symplecticPlaneRotation_lift_pi_eq_coordinate_difference
    {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (C : RealCoveringGroup.AlgebraicDoubleCover (symplecticGroup ι ℝ) E)
    (hp : IsCoveringMap (C.proj : E → symplecticGroup ι ℝ))
    (e : Fin 2 ⊕ β ≃ ι) (L : Multiplicative (ι → ℝ) →* E)
    (hL : Continuous (fun t : ι → ℝ ↦ L (Multiplicative.ofAdd t)))
    (hLp : C.proj.comp L = symplecticCoordinateRotations)
    (η : ℝ → E) (hη : Continuous η) (hη0 : η 0 = 1)
    (hηp : ∀ t, C.proj (η t) = symplecticBlockInclusion e (symplecticPlaneRotation t)) :
    η Real.pi = L (Multiplicative.ofAdd (Pi.single (e (Sum.inl 0)) Real.pi)) *
      (L (Multiplicative.ofAdd (Pi.single (e (Sum.inl 1)) Real.pi)))⁻¹ := by
  let f := symplecticBlockInclusion e
  let liftAngles (a : Fin 2 → ℝ) := L (Multiplicative.ofAdd (extendAngles e a))
  have hl : Continuous liftAngles := hL.comp (continuous_extendAngles e)
  have hlp (a : Fin 2 → ℝ) : C.proj (liftAngles a) =
      f (symplecticCoordinateRotations (Multiplicative.ofAdd a)) :=
    (DFunLike.congr_fun hLp (Multiplicative.ofAdd (extendAngles e a))).trans
      (symplecticBlockInclusion_coordinateRotations e a).symm
  have hlzero : liftAngles 0 = 1 := by
    change L (Multiplicative.ofAdd (extendAngles e 0)) = 1
    rw [extendAngles_zero]
    exact map_one L
  have hopp0 : liftAngles (oppositeAngles 0) = 1 := by
    have hz : oppositeAngles 0 = 0 := by
      funext i
      fin_cases i <;> simp [oppositeAngles]
    rw [hz, hlzero]
  have hphase0 : liftAngles (firstPhase 0) = 1 := by
    rw [firstPhase_zero, hlzero]
  let v := liftAngles (firstPhase (Real.pi / 2)) * η (Real.pi / 4)
  have he : (fun t : ℝ ↦ v * liftAngles (oppositeAngles t)) = fun t : ℝ ↦ η t * v := by
    apply hp.eq_of_comp_eq (continuous_const.mul (hl.comp oppositeAngles_continuous))
      (hη.mul continuous_const) (a := (0 : ℝ))
    · funext t
      change C.proj (v * liftAngles (oppositeAngles t)) = C.proj (η t * v)
      simp only [v, map_mul, hlp, hηp]
      simpa only [map_mul] using congrArg f (symplecticPlaneRotation_intertwines t)
    · simp [hη0, hopp0]
  have hphase := commute_of_projected_lift_curve C.proj hp
    (fun t ↦ liftAngles (firstPhase t)) (hl.comp firstPhase_continuous)
    hphase0 (liftAngles (oppositeAngles Real.pi)) (fun t ↦ by
      rw [hlp, hlp]
      exact (commute_of_symplectic_matrix_eq_neg_one _ _ oppositeRotation_pi_matrix).map f)
    (Real.pi / 2)
  have hplane := commute_of_projected_lift_curve C.proj hp η hη hη0
    (liftAngles (oppositeAngles Real.pi)) (fun t ↦ by
      rw [hηp, hlp]
      exact (commute_of_symplectic_matrix_eq_neg_one _ _ oppositeRotation_pi_matrix).map f)
    (Real.pi / 4)
  have hv : Commute v (liftAngles (oppositeAngles Real.pi)) := hphase.mul_left hplane
  have hπ := congrFun he Real.pi
  change v * liftAngles (oppositeAngles Real.pi) = η Real.pi * v at hπ
  rw [hv.eq] at hπ
  calc
    η Real.pi = liftAngles (oppositeAngles Real.pi) := mul_right_cancel hπ.symm
    _ = _ := by
      change L (Multiplicative.ofAdd (extendAngles e (oppositeAngles Real.pi))) = _
      rw [extendAngles_opposite]
      exact (map_div L _ _).trans (div_eq_mul_inv _ _)

/-- The identity-based lift of the sum-root rotation has the same endpoint
as that of the difference-root rotation on the same two coordinates.

Blueprint: unitary_shimura.symplectic_coordinate_rotations
-/
theorem symplecticPlaneRotationPlus_lift_pi_eq_coordinate_difference
    {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (C : RealCoveringGroup.AlgebraicDoubleCover (symplecticGroup ι ℝ) E)
    (hp : IsCoveringMap (C.proj : E → symplecticGroup ι ℝ))
    (e : Fin 2 ⊕ β ≃ ι) (L : Multiplicative (ι → ℝ) →* E)
    (hL : Continuous (fun t : ι → ℝ ↦ L (Multiplicative.ofAdd t)))
    (hLp : C.proj.comp L = symplecticCoordinateRotations)
    (η : ℝ → E) (hη : Continuous η) (hη0 : η 0 = 1)
    (hηp : ∀ t, C.proj (η t) = symplecticBlockInclusion e (symplecticPlaneRotationPlus t)) :
    η Real.pi = L (Multiplicative.ofAdd (Pi.single (e (Sum.inl 0)) Real.pi)) *
      (L (Multiplicative.ofAdd (Pi.single (e (Sum.inl 1)) Real.pi)))⁻¹ := by
  let f := symplecticBlockInclusion e
  let phase (t : ℝ) := L (Multiplicative.ofAdd (extendAngles e (firstPhase t)))
  have hphase : Continuous phase := hL.comp ((continuous_extendAngles e).comp firstPhase_continuous)
  have hphasep (t : ℝ) : C.proj (phase t) =
      f (symplecticCoordinateRotations (Multiplicative.ofAdd (firstPhase t))) :=
    (DFunLike.congr_fun hLp (Multiplicative.ofAdd (extendAngles e (firstPhase t)))).trans
      (symplecticBlockInclusion_coordinateRotations e _).symm
  have hphase0 : phase 0 = 1 := by
    change L (Multiplicative.ofAdd (extendAngles e (firstPhase 0))) = 1
    rw [firstPhase_zero, extendAngles_zero]
    exact map_one L
  let v := phase (Real.pi / 2)
  let η' (t : ℝ) := v⁻¹ * η t * v
  have hη' : Continuous η' := (continuous_const.mul hη).mul continuous_const
  have hη'0 : η' 0 = 1 := by simp [η', hη0]
  have hη'p (t : ℝ) : C.proj (η' t) = f (symplecticPlaneRotation t) := by
    change C.proj (v⁻¹ * η t * v) = _
    have hv : C.proj v =
        f (symplecticCoordinateRotations (Multiplicative.ofAdd (firstPhase (Real.pi / 2)))) :=
      hphasep _
    have ht : C.proj (η t) = f (symplecticPlaneRotationPlus t) := hηp t
    rw [map_mul, map_mul, map_inv, hv, ht]
    simp only [symplecticPlaneRotationPlus, map_mul, map_inv, mul_assoc, inv_mul_cancel,
      mul_one, inv_mul_cancel_left]
  have hcomm := commute_of_projected_lift_curve C.proj hp phase hphase hphase0 (η' Real.pi)
    (fun t ↦ by
      rw [hphasep, hη'p]
      exact (commute_of_symplectic_matrix_eq_neg_one _ _ symplecticPlaneRotation_pi_matrix).map f)
    (Real.pi / 2)
  have he : η Real.pi = η' Real.pi := by
    calc
      η Real.pi = v * η' Real.pi * v⁻¹ := by
        simp only [η', mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]
      _ = η' Real.pi := by rw [hcomm.eq, mul_assoc, mul_inv_cancel, mul_one]
  rw [he]
  exact symplecticPlaneRotation_lift_pi_eq_coordinate_difference
    C hp e L hL hLp η' hη' hη'0 hη'p

end Lift

end Langlands.RealCoveringGroups
