import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATwoBlockLevi
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Instances.Matrix
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

/-! # The rectangular unipotent radical of the original two-block parabolic -/

noncomputable section

open Matrix Topology
open scoped Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

variable {J A D : Type*} [Fintype J] [LinearOrder J]
  [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]

local notation "m[" e "]" => typeATwoBlockWeights (e)
local notation "P[" e "]" => cocharacterMatrixStabilizer (B := ℝ) m[e]
local notation "L[" e "]" => typeAParabolicLeviSubgroup m[e]
local notation "R" => Matrix A D ℝ
local notation "N[" e "]" => (typeAParabolicLeviRetraction m[e]).ker

private def rectangularUnipotentUnit (X : R) : GL (A ⊕ D) ℝ where
  val := Matrix.fromBlocks 1 X 0 1
  inv := Matrix.fromBlocks 1 (-X) 0 1
  val_inv := by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
  inv_val := by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]

private def rectangularUnipotentHom : Multiplicative R →* GL (A ⊕ D) ℝ where
  toFun X := rectangularUnipotentUnit X.toAdd
  map_one' := Units.ext Matrix.fromBlocks_one
  map_mul' X Y := by
    apply Units.ext
    change Matrix.fromBlocks 1 (X.toAdd + Y.toAdd) (0 : Matrix D A ℝ) 1 =
      Matrix.fromBlocks 1 X.toAdd 0 1 * Matrix.fromBlocks 1 Y.toAdd 0 1
    rw [Matrix.fromBlocks_multiply]
    simp [add_comm]

private def rectangularParabolicHom (e : J ≃ A ⊕ D) : Multiplicative R →* P[e] := by
  let f := (Units.map (Matrix.reindexRingEquiv ℝ e.symm).toMonoidHom).comp rectangularUnipotentHom
  exact f.codRestrict _ fun x ↦ by
    intro i j hij
    change Matrix.fromBlocks (1 : Matrix A A ℝ) x.toAdd 0 (1 : Matrix D D ℝ) (e i) (e j) = 0
    cases hi : e i <;> cases hj : e j <;>
      simp_all [typeATwoBlockWeights]

private def rectangularRadicalHom (e : J ≃ A ⊕ D) : Multiplicative R →* N[e] :=
  (rectangularParabolicHom e).codRestrict _ fun X ↦ by
    apply Subtype.ext
    apply Units.ext
    ext i j
    change (typeAParabolicLeviRetraction m[e] (rectangularParabolicHom e X)).val.val i j =
      (1 : Matrix J J ℝ) i j
    rw [typeAParabolicLeviRetraction_apply]
    change (if m[e] i = m[e] j then Matrix.fromBlocks (1 : Matrix A A ℝ) X.toAdd 0
      (1 : Matrix D D ℝ) (e i) (e j) else 0) = (1 : Matrix J J ℝ) i j
    obtain ⟨i, rfl⟩ := e.symm.surjective i
    obtain ⟨j, rfl⟩ := e.symm.surjective j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [typeATwoBlockWeights, Matrix.one_apply, e.symm.injective.eq_iff]

set_option backward.isDefEq.respectTransparency false in
/-- The actual kernel of the matrix Levi projection is topologically
the additive group of the rectangular matrix space.

Blueprint: unitary_shimura.type_a_two_block_parabolic_radical
-/
def typeATwoBlockParabolicRadicalEquiv (e : J ≃ A ⊕ D) : Multiplicative R ≃ₜ* N[e] := by
  let f := rectangularRadicalHom e
  let g : N[e] → Multiplicative R := fun x ↦
    Multiplicative.ofAdd (x.val.val.val.submatrix e.symm e.symm).toBlocks₁₂
  refine
    { toFun := f
      invFun := g
      left_inv := ?_
      right_inv := ?_
      map_mul' := f.map_mul
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · intro X
    apply Multiplicative.toAdd.injective
    ext i j
    change Matrix.fromBlocks (1 : Matrix A A ℝ) X.toAdd 0 (1 : Matrix D D ℝ)
      (e (e.symm (.inl i))) (e (e.symm (.inr j))) = X.toAdd i j
    simp
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    ext i j
    obtain ⟨i, rfl⟩ := e.symm.surjective i
    obtain ⟨j, rfl⟩ := e.symm.surjective j
    change Matrix.fromBlocks (1 : Matrix A A ℝ) (g x).toAdd 0 (1 : Matrix D D ℝ)
      (e (e.symm i)) (e (e.symm j)) = x.val.val.val (e.symm i) (e.symm j)
    rw [e.apply_symm_apply, e.apply_symm_apply]
    have hk : typeAParabolicLeviRetraction m[e] x.val = 1 := x.property
    rcases i with i | i <;> rcases j with j | j
    · have h := congrArg (fun l : L[e] ↦ l.val.val (e.symm (.inl i)) (e.symm (.inl j))) hk
      change (typeAParabolicLeviRetraction m[e] x.val).val.val (e.symm (.inl i)) (e.symm (.inl j)) =
        (1 : Matrix J J ℝ) (e.symm (.inl i)) (e.symm (.inl j)) at h
      rw [typeAParabolicLeviRetraction_apply] at h
      simpa [typeATwoBlockWeights, Matrix.one_apply, e.symm.injective.eq_iff] using h.symm
    · rfl
    · exact (x.val.property (by simp [typeATwoBlockWeights])).symm
    · have h := congrArg (fun l : L[e] ↦ l.val.val (e.symm (.inr i)) (e.symm (.inr j))) hk
      change (typeAParabolicLeviRetraction m[e] x.val).val.val (e.symm (.inr i)) (e.symm (.inr j)) =
        (1 : Matrix J J ℝ) (e.symm (.inr i)) (e.symm (.inr j)) at h
      rw [typeAParabolicLeviRetraction_apply] at h
      simpa [typeATwoBlockWeights, Matrix.one_apply, e.symm.injective.eq_iff] using h.symm
  · apply continuous_induced_rng.mpr
    apply continuous_induced_rng.mpr
    apply Units.isOpenEmbedding_val.continuous_iff.mpr
    have hX : Continuous (fun X : Multiplicative R ↦ X.toAdd) := continuous_id
    exact (continuous_const.matrix_fromBlocks hX continuous_const continuous_const).matrix_submatrix e e
  · have hX : Continuous (fun x : N[e] ↦ (x.val.val : Matrix J J ℝ)) :=
      Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val)
    exact hX.matrix_submatrix (e.symm ∘ Sum.inl) (e.symm ∘ Sum.inr)

/-- The inclusion of the rectangular group has the original block
unipotent matrix in the reindexed coordinates. -/
theorem typeATwoBlockParabolicRadicalEquiv_matrix (e : J ≃ A ⊕ D) (X : Multiplicative R) :
    (typeATwoBlockParabolicRadicalEquiv e X).val.val.val =
      (Matrix.fromBlocks (1 : Matrix A A ℝ) X.toAdd 0 (1 : Matrix D D ℝ)).submatrix e e :=
  rfl

end Langlands.RealCoveringGroups
