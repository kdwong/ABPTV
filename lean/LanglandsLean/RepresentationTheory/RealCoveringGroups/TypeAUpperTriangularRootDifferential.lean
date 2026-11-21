import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAMatrixDiagonalRootSpaces
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAUpperTriangularLieGroup
import Mathlib.Algebra.Group.Irreducible.Indecomposable
import Mathlib.Data.Finset.Sort

/-! # The Cartan and positive-root image of the type A upper triangular differential -/

noncomputable section

open Matrix LieAlgebra LieModule
open scoped ContDiff Manifold Matrix.Norms.Operator LieGroup BigOperators

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
set_option quotPrecheck false

variable {J V : Type*} [Fintype J] [LinearOrder J] [LieRing V] [LieAlgebra ℝ V]

local notation "M" => Matrix J J ℝ
local notation "a[" D "]" => ((typeAMatrixDiagonalCartan J).comap (D).toLieHom)
local notation "T" => Matrix.blockTriangularSubalgebra ℝ ℝ (id : J → J)

local instance typeAUpperRootCartan (D : V ≃ₗ⁅ℝ⁆ M) : (a[D]).IsCartanSubalgebra :=
  typeAMatrixDiagonalCartan_comap_isCartan D

private def orderedDiagonal {n : ℕ} (D : V ≃ₗ⁅ℝ⁆ M) (e : J ≃o Fin n) : a[D] :=
  ⟨D.symm (Matrix.diagonal fun i ↦ -((e i).val : ℝ)), by
    change (D (D.symm (Matrix.diagonal fun i ↦ -((e i).val : ℝ)))).IsDiag
    rw [D.apply_symm_apply]
    exact Matrix.isDiag_diagonal _⟩

private theorem orderedDiagonal_entry {n : ℕ} (D : V ≃ₗ⁅ℝ⁆ M) (e : J ≃o Fin n) (i : J) :
    D (orderedDiagonal D e).val i i = -((e i).val : ℝ) := by
  change (D (D.symm (Matrix.diagonal fun i ↦ -((e i).val : ℝ)))) i i = _
  rw [D.apply_symm_apply, Matrix.diagonal_apply_eq]

/-- The transported diagonal Cartan contains an element whose entries
strictly decrease in the coordinate order.

Blueprint: unitary_shimura.type_a_matrix_diagonal_root_spaces
-/
theorem exists_typeAMatrixDiagonal_strictAnti (D : V ≃ₗ⁅ℝ⁆ M) :
    ∃ H : a[D], StrictAnti (fun i : J ↦ D H.val i i) := by
  let e := (Fintype.orderIsoFinOfCardEq J rfl).symm
  refine ⟨orderedDiagonal D e, fun i j hij ↦ ?_⟩
  simp only [orderedDiagonal_entry]
  have hn : (e i).val < (e j).val := e.strictMono hij
  exact neg_lt_neg (by exact_mod_cast hn)

/-- Strict decrease of the diagonal entries makes the Cartan element regular.

Blueprint: unitary_shimura.type_a_matrix_diagonal_root_spaces
-/
theorem typeAMatrixDiagonal_root_ne_zero_of_strictAnti [FiniteDimensional ℝ V]
    (D : V ≃ₗ⁅ℝ⁆ M) (H : a[D]) (hH : StrictAnti (fun i : J ↦ D H.val i i))
    (α : (a[D]).root) : α.1 H ≠ 0 := by
  obtain ⟨i, j, hij, he⟩ := typeAMatrixDiagonal_root_coordinates D α
  rw [he H]
  exact sub_ne_zero.mpr (hH.injective.ne hij)

set_option backward.isDefEq.respectTransparency false in
/-- A root for consecutive coordinates is simple in the positive system
determined by strictly decreasing diagonal entries.

Blueprint: unitary_shimura.type_a_matrix_diagonal_root_spaces
-/
theorem isAddIndecomposable_typeAMatrixDiagonal_of_consecutive [FiniteDimensional ℝ V]
    {n : ℕ} (D : V ≃ₗ⁅ℝ⁆ M) (e : J ≃o Fin n)
    (H : a[D]) (hH : StrictAnti (fun i : J ↦ D H.val i i))
    (i j : J) (hstep : (e j).val = (e i).val + 1) (α : (a[D]).root)
    (hα : ∀ X : a[D], α.1 X = D X.val i i - D X.val j j) :
    IsAddIndecomposable (fun β : (a[D]).root ↦ (β.1 : a[D] →ₗ[ℝ] ℝ))
      {β : (a[D]).root | 0 < β.1 H} α := by
  let H' := orderedDiagonal D e
  have hij : i < j := e.lt_iff_lt.mp (show (e i).val < (e j).val by omega)
  have ha : α.1 H' = 1 := by
    rw [hα H']
    simp only [H', orderedDiagonal_entry]
    have h : ((e j).val : ℝ) = (e i).val + 1 := by exact_mod_cast hstep
    linarith
  have hge (β : (a[D]).root) (hβ : 0 < β.1 H) : 1 ≤ β.1 H' := by
    obtain ⟨p, q, _, hb⟩ := typeAMatrixDiagonal_root_coordinates D β
    have hpq : p < q := by
      by_contra! h
      rw [hb H] at hβ
      exact (not_lt_of_ge (sub_nonpos.mpr (hH.antitone h))) hβ
    have hn : (e p).val + 1 ≤ (e q).val := e.strictMono hpq
    have hr : ((e p).val : ℝ) + 1 ≤ (e q).val := by exact_mod_cast hn
    rw [hb H']
    simp only [H', orderedDiagonal_entry]
    linarith
  refine ⟨?_, ?_⟩
  · change 0 < α.1 H
    rw [hα H]
    exact sub_pos.mpr (hH hij)
  · intro β hβ γ hγ hsum
    exfalso
    have he := DFunLike.congr_fun hsum H'
    change α.1 H' = β.1 H' + γ.1 H' at he
    linarith [ha, hge β hβ, hge γ hγ]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2100000 in
/-- The upper triangular matrix subspace is the Cartan plus the
positive root spaces in the transported Lie algebra.

Blueprint: unitary_shimura.type_a_matrix_diagonal_root_spaces
-/
theorem typeAMatrixUpperTriangular_eq_cartan_sup_positiveRoots [FiniteDimensional ℝ V]
    (D : V ≃ₗ⁅ℝ⁆ M) (H : a[D]) (hH : StrictAnti (fun i : J ↦ D H.val i i)) :
    (T).toSubmodule.comap D.toLinearMap = (a[D]).toSubmodule ⊔
      (⨆ α : {α : (a[D]).root // 0 < α.1.1 H},
        (rootSpace (a[D]) (α.1.1.1 : a[D] → ℝ)).toSubmodule) := by
  let P := (T).toSubmodule.comap D.toLinearMap
  let S (α : {α : (a[D]).root // 0 < α.1.1 H}) :=
    (rootSpace (a[D]) (α.1.1.1 : a[D] → ℝ)).toSubmodule
  let Q := (a[D]).toSubmodule ⊔ (⨆ α, S α)
  change P = Q
  apply le_antisymm
  · intro X hX
    have htri : (D X).IsUpperTriangular := hX
    have he : X = ∑ i, ∑ j, D.symm (Matrix.single i j (D X i j)) := by
      have e := congrArg (fun Y : M ↦ D.symm Y) (Matrix.matrix_eq_sum_single (D X))
      simpa only [D.symm_apply_apply, map_sum] using e
    rw [he]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro j _
    rcases lt_trichotomy i j with h | rfl | h
    · obtain ⟨α, hα⟩ := exists_typeAMatrixDiagonal_root_of_pair D i j h.ne
      have hpos : 0 < α.1 H := by rw [hα H]; exact sub_pos.mpr (hH h)
      let β : {α : (a[D]).root // 0 < α.1.1 H} := ⟨α, hpos⟩
      have hmem : D.symm (Matrix.single i j (D X i j)) ∈ S β := by
        change D.symm (Matrix.single i j (D X i j)) ∈ rootSpace (a[D]) (α.1 : a[D] → ℝ)
        rw [show (α.1 : a[D] → ℝ) = _ from funext hα]
        exact (mem_typeAMatrixDiagonal_rootSpace_iff D i j h.ne _).mpr
          ⟨_, D.apply_symm_apply _⟩
      exact (show S β ≤ Q from (le_iSup S β).trans le_sup_right) hmem
    · apply (show (a[D]).toSubmodule ≤ Q from le_sup_left)
      change (D (D.symm (Matrix.single i i (D X i i)))).IsDiag
      rw [D.apply_symm_apply, ← Matrix.diagonal_single]
      exact Matrix.isDiag_diagonal _
    · rw [show D X i j = 0 from htri h, Matrix.single_zero, map_zero]
      exact Q.zero_mem
  · apply sup_le
    · intro X hX
      have hd : (D X).IsDiag := hX
      change (D X).IsUpperTriangular
      exact fun _ _ hij ↦ hd hij.ne'
    · refine iSup_le fun α X hX ↦ ?_
      change (D X).IsUpperTriangular
      intro i j hij
      by_contra hne
      have he := (mem_typeAMatrixDiagonal_genWeightSpace_iff
        D (α.1.1 : a[D] → ℝ) X).mp hX i j hne H
      have hpos := α.property
      change 0 < α.1.1 H at hpos
      rw [he] at hpos
      exact (not_lt_of_ge (sub_nonpos.mpr (hH hij).le)) hpos

local notation "G" => Matrix.GeneralLinearGroup J ℝ
local notation "B" => typeAUpperTriangularSubgroup J
local notation "Iₘ" => 𝓘(ℝ, M)
local notation "Iᵦ" => 𝓘(ℝ, ↥T)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
/-- The original upper triangular differential has exactly the positive
Cartan decomposition of the transported diagonal Cartan.

Blueprint: unitary_shimura.type_a_matrix_diagonal_root_spaces
-/
theorem typeAUpperTriangular_differential_eq_cartan_sup_positiveRoots :
    let := typeAUpperTriangularChartedSpace (J := J)
    let D : GroupLieAlgebra Iₘ G ≃ₗ⁅ℝ⁆ M := LieGroups.unitsLieAlgebraEquiv
    let _ : FiniteDimensional ℝ (GroupLieAlgebra Iₘ G) :=
      FiniteDimensional.of_injective D.toLinearMap D.injective
    ∀ H : a[D], StrictAnti (fun i : J ↦ D H.val i i) →
      (LieGroups.homLieDifferential (I := Iᵦ) (J := Iₘ) (B).subtype).toLinearMap.range =
        (a[D]).toSubmodule ⊔ (⨆ α : {α : (a[D]).root // 0 < α.1.1 H},
          (rootSpace (a[D]) (α.1.1.1 : a[D] → ℝ)).toSubmodule) := by
  intro atlas D dim H hH
  let := atlas
  let := dim
  rw [← typeAMatrixUpperTriangular_eq_cartan_sup_positiveRoots D H hH]
  ext X
  change (∃ Y : TangentSpace Iᵦ (1 : B), mfderiv Iᵦ Iₘ ((B).subtype : B → G) 1 Y = X) ↔
    (D X).IsUpperTriangular
  have h := typeAUpperTriangular_differential_mem_iff (D X)
  constructor
  · rintro ⟨Y, hY⟩
    exact h.mpr ⟨Y, congrArg D hY⟩
  · intro hX
    obtain ⟨Y, hY⟩ := h.mp hX
    exact ⟨Y, D.injective hY⟩

end Langlands.RealCoveringGroups
