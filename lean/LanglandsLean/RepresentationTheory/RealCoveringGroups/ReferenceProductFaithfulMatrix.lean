import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSplitCentralFactor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # Faithful matrix realizations of reference products -/

noncomputable section

open Matrix
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

local instance (priority := 2000) referenceBlockMatrixTopology
    {ι : Type*} [Fintype ι] [DecidableEq ι] : TopologicalSpace (Matrix ι ι ℝ) :=
  let n : NormedAddCommGroup (Matrix ι ι ℝ) := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

section Product

variable {ι κ E F X Y G H : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] {I : ModelWithCorners ℝ E X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Y] {J : ModelWithCorners ℝ F Y}
  [Group G] [TopologicalSpace G] [ChartedSpace X G]
  [Group H] [TopologicalSpace H] [ChartedSpace Y H]

local notation "A" => Matrix ι ι ℝ
local notation "B" => Matrix κ κ ℝ
local notation "D" => Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ

private def diagonalBlocks : (A × B) →ₗ[ℝ] D where
  toFun p := fromBlocks p.1 0 0 p.2
  map_add' x y := by
    change fromBlocks (x.1 + y.1) 0 0 (x.2 + y.2) =
      fromBlocks x.1 0 0 x.2 + fromBlocks y.1 0 0 y.2
    rw [fromBlocks_add, zero_add, zero_add]
  map_smul' c x := by
    change fromBlocks (c • x.1) 0 0 (c • x.2) = c • fromBlocks x.1 0 0 x.2
    rw [fromBlocks_smul, smul_zero, smul_zero]

/-- The block diagonal representation of the product is faithful and
realizes the product involution by inverse transpose.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_product_faithfulCartanMatrix
    (θ : MulAut G) (ϑ : MulAut H) (R : G →* Aˣ) (Q : H →* Bˣ)
    (hR : ContMDiff I 𝓘(ℝ, A) ∞ (fun g ↦ (R g : A)))
    (hQ : ContMDiff J 𝓘(ℝ, B) ∞ (fun h ↦ (Q h : B)))
    (hRi : Function.Injective R) (hQi : Function.Injective Q)
    (hRθ : ∀ g, (R (θ g) : A) = (↑((R g)⁻¹) : A)ᵀ)
    (hQϑ : ∀ h, (Q (ϑ h) : B) = (↑((Q h)⁻¹) : B)ᵀ) :
    let k := Fintype.card (ι ⊕ κ)
    let M := Matrix (Fin k) (Fin k) ℝ
    ∃ U : (G × H) →* Mˣ,
      ContMDiff (I.prod J) 𝓘(ℝ, M) ∞ (fun x ↦ (U x : M)) ∧
      Function.Injective U ∧
      ∀ x, (U ((θ.prodCongr ϑ) x) : M) = (↑((U x)⁻¹) : M)ᵀ := by
  classical
  intro k M
  let S : (G × H) →* Dˣ :=
    (show (G × H) →* D from
      { toFun := fun x ↦ fromBlocks (R x.1 : A) 0 0 (Q x.2 : B)
        map_one' := by simp [fromBlocks_one]
        map_mul' := by
          intro x y
          simp [fromBlocks_multiply] }).toHomUnits
  let e : (ι ⊕ κ) ≃ Fin k := Fintype.equivFin _
  let d : D ≃ₐ[ℝ] M := Matrix.reindexAlgEquiv ℝ ℝ e
  let U := (Units.map d.toMonoidHom).comp S
  refine ⟨U, ?_, ?_, ?_⟩
  · exact d.toLinearMap.toContinuousLinearMap.contDiff.contMDiff.comp
      (diagonalBlocks.toContinuousLinearMap.contDiff.contMDiff.comp
        ((hR.comp contMDiff_fst).prodMk_space (hQ.comp contMDiff_snd)))
  · intro x y h
    have hS : (S x : D) = (S y : D) := d.injective (congrArg Units.val h)
    apply Prod.ext
    · exact hRi (Units.ext (congrArg Matrix.toBlocks₁₁ hS))
    · exact hQi (Units.ext (congrArg Matrix.toBlocks₂₂ hS))
  · intro x
    rw [← U.map_inv]
    change Matrix.reindex e e (fromBlocks (R (θ x.1) : A) 0 0 (Q (ϑ x.2) : B)) =
      (Matrix.reindex e e (fromBlocks (R (x.1⁻¹) : A) 0 0 (Q (x.2⁻¹) : B)))ᵀ
    rw [hRθ, hQϑ, R.map_inv, Q.map_inv]
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply]
    rcases e.symm i with a | a <;> rcases e.symm j with b | b <;> rfl

end Product

section SplitCentre

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Negation on the positive split central vector group. -/
def splitCenterInvolution : MulAut (Multiplicative V) where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' x y := by rw [_root_.mul_inv_rev, mul_comm]

attribute [local instance] realVectorGroupChartedSpace realVectorGroupLieGroup

theorem contMDiff_splitCenterInvolution :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (splitCenterInvolution V) :=
  contMDiff_inv 𝓘(ℝ, V) ∞

/-- The fixed subgroup of the positive split centre is trivial.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem cartanFixedSubgroup_splitCenterInvolution :
    cartanFixedSubgroup (splitCenterInvolution V) = ⊥ := by
  apply bot_unique
  intro x hx
  change x⁻¹ = x at hx
  have hx' : -x.toAdd = x.toAdd := congrArg Multiplicative.toAdd hx
  have ht : (2 : ℝ) • x.toAdd = 0 := by
    rw [two_smul]
    exact (congrArg (fun z ↦ z + x.toAdd) hx'.symm).trans (neg_add_cancel _)
  change x = 1
  exact congrArg Multiplicative.ofAdd ((smul_eq_zero.mp ht).resolve_left (by norm_num))

/-- Coordinatewise exponentiation gives a faithful smooth positive
diagonal representation of the split central vector group.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_splitCenter_faithfulCartanMatrix (n : ℕ) :
    let V := Fin n → ℝ
    let M := Matrix (Fin n) (Fin n) ℝ
    ∃ R : Multiplicative V →* Mˣ,
      ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, M) ∞ (fun x ↦ (R x : M)) ∧
      Function.Injective R ∧
      ∀ x, (R (splitCenterInvolution V x) : M) = (↑((R x)⁻¹) : M)ᵀ := by
  intro V M
  let R : Multiplicative V →* Mˣ :=
    (show Multiplicative V →* M from
      { toFun := fun x ↦ diagonal (fun i ↦ Real.exp (x.toAdd i))
        map_one' := by
          change diagonal (fun _ : Fin n ↦ Real.exp 0) = 1
          simp only [Real.exp_zero, diagonal_one]
        map_mul' := by
          intro x y
          change diagonal (fun i ↦ Real.exp (x.toAdd i + y.toAdd i)) =
            diagonal (fun i ↦ Real.exp (x.toAdd i)) * diagonal (fun i ↦ Real.exp (y.toAdd i))
          rw [diagonal_mul_diagonal]
          exact congrArg diagonal (funext fun i ↦ Real.exp_add (x.toAdd i) (y.toAdd i)) }).toHomUnits
  refine ⟨R, ?_, ?_, ?_⟩
  · change ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, M) ∞
      (fun x : V ↦ diagonal (fun i ↦ Real.exp (x i)))
    let d := Matrix.diagonalLinearMap (Fin n) ℝ ℝ
    exact (d.toContinuousLinearMap.contDiff.comp (contDiff_pi.mpr fun i ↦
      Real.contDiff_exp.comp (ContinuousLinearMap.proj i).contDiff)).contMDiff
  · intro x y h
    have hd := congrArg (fun z : Mˣ ↦ (z : M).diag) h
    change (diagonal (fun i ↦ Real.exp (x.toAdd i))).diag =
      (diagonal (fun i ↦ Real.exp (y.toAdd i))).diag at hd
    rw [diag_diagonal, diag_diagonal] at hd
    exact congrArg Multiplicative.ofAdd
      (funext fun i ↦ Real.exp_injective (congrFun hd i))
  · intro x
    rw [← R.map_inv]
    change diagonal (fun i ↦ Real.exp (x⁻¹.toAdd i)) =
      (diagonal (fun i ↦ Real.exp (x⁻¹.toAdd i)))ᵀ
    rw [diagonal_transpose]

end SplitCentre

end Langlands.RealCoveringGroups
