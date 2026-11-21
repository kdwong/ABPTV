import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATwoBlockLeviTopology
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! # The original Borel and compact subgroups of the two-block Levi -/

noncomputable section

open Matrix Topology
open scoped Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

variable {J A D : Type*} [Fintype J] [LinearOrder J] [Fintype A] [Fintype D]

local notation "Levi[" e "]" => typeAParabolicLeviSubgroup (typeATwoBlockWeights (e))
local notation "K[" X "]" => typeAGeneralLinearOrthogonalSubgroup (X)
local notation "B[" X "]" => typeAUpperTriangularSubgroup (X)

section TopologicalRestriction

variable [DecidableEq A] [DecidableEq D]

set_option backward.isDefEq.respectTransparency false in
private def twoBlockSubgroupEquiv (e : J ≃ A ⊕ D) (SA : Subgroup (GL A ℝ))
    (SD : Subgroup (GL D ℝ)) (S : Subgroup Levi[e])
    (h : ∀ x : GL A ℝ × GL D ℝ, typeATwoBlockLeviMulEquiv e x ∈ S ↔ x.1 ∈ SA ∧ x.2 ∈ SD) :
    (SA × SD) ≃ₜ* S := by
  let E := typeATwoBlockLeviMulEquiv e
  let H := typeATwoBlockLeviHomeomorph e
  have hmem (y : S) : (E.symm y.val).1 ∈ SA ∧ (E.symm y.val).2 ∈ SD := by
    apply (h (E.symm y.val)).mp
    change E (E.symm y.val) ∈ S
    rw [E.apply_symm_apply]
    exact y.property
  let F : SA × SD → S := fun x ↦
    ⟨E (x.1.val, x.2.val), (h _).mpr ⟨x.1.property, x.2.property⟩⟩
  let G : S → SA × SD := fun y ↦
    (⟨(E.symm y.val).1, (hmem y).1⟩, ⟨(E.symm y.val).2, (hmem y).2⟩)
  refine
    { toFun := F
      invFun := G
      left_inv := ?_
      right_inv := ?_
      map_mul' := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · intro x
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst (E.symm_apply_apply (x.1.val, x.2.val)))
    · exact Subtype.ext (congrArg Prod.snd (E.symm_apply_apply (x.1.val, x.2.val)))
  · intro y
    exact Subtype.ext (E.apply_symm_apply y.val)
  · intro x y
    apply Subtype.ext
    exact map_mul E (x.1.val, x.2.val) (y.1.val, y.2.val)
  · change Continuous F
    apply continuous_induced_rng.mpr
    exact H.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  · change Continuous G
    have hG : Continuous (fun y : S ↦ H.symm y.val) :=
      H.symm.continuous.comp continuous_subtype_val
    apply Continuous.prodMk
    · exact (continuous_fst.comp hG).subtype_mk _
    · exact (continuous_snd.comp hG).subtype_mk _

/-- The orthogonal subgroup of the matrix Levi is the original product
of the two orthogonal factors, with the inherited topologies.

Blueprint: unitary_shimura.type_a_two_block_levi
-/
def typeATwoBlockLeviCompactEquiv (e : J ≃ A ⊕ D) :
    (K[A] × K[D]) ≃ₜ* ((K[J]).comap (Levi[e]).subtype) :=
  twoBlockSubgroupEquiv e K[A] K[D] ((K[J]).comap (Levi[e]).subtype)
    (typeATwoBlockLeviMulEquiv_mem_orthogonal_iff e)

omit [Fintype J] [Fintype A] [Fintype D] [DecidableEq A] [DecidableEq D] in
/-- When the first block precedes the second, the two weights define
the standard upper parabolic for that ordered partition.

Blueprint: unitary_shimura.type_a_two_block_levi
-/
theorem antitone_typeATwoBlockWeights (e : J ≃ A ⊕ D)
    (hsep : ∀ a d, e.symm (.inl a) < e.symm (.inr d)) :
    Antitone (typeATwoBlockWeights e) := by
  intro i j hij
  obtain ⟨i, rfl⟩ := e.symm.surjective i
  obtain ⟨j, rfl⟩ := e.symm.surjective j
  rcases i with a | d <;> rcases j with a' | d'
  · simp [typeATwoBlockWeights]
  · simp [typeATwoBlockWeights]
  · exact ((not_lt_of_ge hij) (hsep a' d)).elim
  · simp [typeATwoBlockWeights]

end TopologicalRestriction

section Borel

variable [LinearOrder A] [LinearOrder D]

set_option backward.isDefEq.respectTransparency false in
/-- Upper triangularity on the block diagonal is upper triangularity
within each block with its induced order.

Blueprint: unitary_shimura.type_a_two_block_levi
-/
theorem typeATwoBlockLeviMulEquiv_mem_borel_iff (e : J ≃ A ⊕ D)
    (hA : StrictMono (fun a : A ↦ e.symm (.inl a)))
    (hD : StrictMono (fun d : D ↦ e.symm (.inr d))) (x : GL A ℝ × GL D ℝ) :
    (typeATwoBlockLeviMulEquiv e x).val ∈ B[J] ↔ x.1 ∈ B[A] ∧ x.2 ∈ B[D] := by
  change (typeATwoBlockLeviMulEquiv e x).val.val.IsUpperTriangular ↔
    x.1.val.IsUpperTriangular ∧ x.2.val.IsUpperTriangular
  rw [typeATwoBlockLeviMulEquiv_matrix]
  constructor
  · intro h
    constructor
    · intro i j hij
      simpa only [Matrix.submatrix_apply, e.apply_symm_apply, Matrix.fromBlocks_apply₁₁, id_eq]
        using h (hA hij)
    · intro i j hij
      simpa only [Matrix.submatrix_apply, e.apply_symm_apply, Matrix.fromBlocks_apply₂₂, id_eq]
        using h (hD hij)
  · rintro ⟨ha, hd⟩ i j hij
    obtain ⟨i, rfl⟩ := e.symm.surjective i
    obtain ⟨j, rfl⟩ := e.symm.surjective j
    rw [Matrix.submatrix_apply, e.apply_symm_apply, e.apply_symm_apply]
    rcases i with a | d <;> rcases j with a' | d'
    · exact ha (hA.lt_iff_lt.mp hij)
    · rfl
    · rfl
    · exact hd (hD.lt_iff_lt.mp hij)

/-- For the two induced coordinate orders, the original Levi Borel
is the topological product of the two upper triangular groups.

Blueprint: unitary_shimura.type_a_two_block_levi
-/
def typeATwoBlockLeviBorelEquiv (e : J ≃ A ⊕ D)
    (hA : StrictMono (fun a : A ↦ e.symm (.inl a)))
    (hD : StrictMono (fun d : D ↦ e.symm (.inr d))) :
    (B[A] × B[D]) ≃ₜ* ((B[J]).comap (Levi[e]).subtype) :=
  twoBlockSubgroupEquiv e B[A] B[D] ((B[J]).comap (Levi[e]).subtype)
    (typeATwoBlockLeviMulEquiv_mem_borel_iff e hA hD)

end Borel

end Langlands.RealCoveringGroups
