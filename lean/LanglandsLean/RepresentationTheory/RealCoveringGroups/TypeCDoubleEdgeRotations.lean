import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticStandardRootExponentials
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LinearPetiteDoubleEdge
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCompactMatrixDifferential

/-! # Compact symplectic rotations at a double edge -/

noncomputable section

open Matrix
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold

namespace Langlands.RealCoveringGroups

private abbrev M₂ := Matrix (Fin 2) (Fin 2) ℝ
private abbrev M₄ := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ
private def shortGenerator : M₄ :=
  fromBlocks (!![0, 1; -1, 0] : M₂) 0 0 (!![0, 1; -1, 0] : M₂)
private def firstLongGenerator : M₄ :=
  fromBlocks 0 (-diagonal ![1, 0]) (diagonal ![1, 0]) 0
private def secondLongGenerator : M₄ :=
  fromBlocks 0 (-diagonal ![0, 1]) (diagonal ![0, 1]) 0

attribute [local instance] LieRing.ofAssociativeRing


private theorem rankTwo_brackets :
    ⁅firstLongGenerator, secondLongGenerator⁆ = 0 ∧
    ⁅firstLongGenerator + secondLongGenerator, shortGenerator⁆ = 0 ∧
    ⁅firstLongGenerator, ⁅firstLongGenerator, shortGenerator⁆⁆ = -shortGenerator := by
  constructor
  · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      norm_num [Ring.lie_def, firstLongGenerator, secondLongGenerator, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.diagonal_apply]
  constructor
  · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      norm_num [Ring.lie_def, firstLongGenerator, secondLongGenerator, shortGenerator,
        Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.diagonal_apply]
  · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      norm_num [Ring.lie_def, firstLongGenerator, shortGenerator, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.diagonal_apply]

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

local notation "R" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ
local notation "KC" => symplecticOrthogonalSubgroup ι

private def extendGenerator (e : Fin 2 ⊕ β ≃ ι) : M₄ →ₗ[ℝ] R where
  toFun X := reindexAlgEquiv ℝ ℝ (symplecticBlockIndex e)
    (fromBlocks X 0 0 (0 : Matrix (β ⊕ β) (β ⊕ β) ℝ))
  map_add' X Y := by
    rw [← map_add]
    congr 1
    ext (i | i) (j | j) <;> simp
  map_smul' t X := by
    rw [← map_smul]
    congr 1
    ext (i | i) (j | j) <;> simp

private theorem extendGenerator_mul (e : Fin 2 ⊕ β ≃ ι) (X Y : M₄) :
    extendGenerator e (X * Y) = extendGenerator e X * extendGenerator e Y := by
  change (reindexAlgEquiv ℝ ℝ (symplecticBlockIndex e)) (fromBlocks (X * Y) 0 0 0) = _
  simp [extendGenerator, fromBlocks_multiply]

private theorem extendGenerator_lie (e : Fin 2 ⊕ β ≃ ι) (X Y : M₄) :
    extendGenerator e ⁅X, Y⁆ = ⁅extendGenerator e X, extendGenerator e Y⁆ := by
  simp only [Ring.lie_def, map_sub, extendGenerator_mul]

private theorem extendGenerator_apply (e : Fin 2 ⊕ β ≃ ι) (X : M₄)
    (p q : (Fin 2 ⊕ Fin 2) ⊕ (β ⊕ β)) :
    extendGenerator e X (symplecticBlockIndex e p) (symplecticBlockIndex e q) =
      fromBlocks X 0 0 (0 : Matrix (β ⊕ β) (β ⊕ β) ℝ) p q := by
  change fromBlocks X 0 0 (0 : Matrix (β ⊕ β) (β ⊕ β) ℝ)
    ((symplecticBlockIndex e).symm (symplecticBlockIndex e p))
    ((symplecticBlockIndex e).symm (symplecticBlockIndex e q)) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

set_option maxHeartbeats 850000 in
private theorem extend_shortGenerator (e : Fin 2 ⊕ β ≃ ι) :
    let i := e (.inl 0)
    let j := e (.inl 1)
    extendGenerator e shortGenerator =
      symplecticMatrixRootVector (.inl i) (.inl j) - symplecticMatrixRootVector (.inl j) (.inl i) := by
  intro i j
  ext p q
  obtain ⟨p, rfl⟩ := (symplecticBlockIndex e).surjective p
  obtain ⟨q, rfl⟩ := (symplecticBlockIndex e).surjective q
  rw [extendGenerator_apply]
  rcases p with (p | p) | (p | p) <;> rcases q with (q | q) | (q | q) <;>
    simp [i, j, shortGenerator, symplecticMatrixRootVector, Matrix.sub_apply, Matrix.single_apply,
      symplecticBlockIndex, Equiv.sumSumSumComm, Equiv.sumCongr, e.injective.eq_iff]
  all_goals fin_cases p <;> fin_cases q <;> norm_num

set_option maxHeartbeats 850000 in
private theorem extend_longGenerator (e : Fin 2 ⊕ β ≃ ι) (k : Fin 2) :
    let i := e (.inl k)
    extendGenerator e (fromBlocks 0 (-single k k (1 : ℝ)) (single k k (1 : ℝ)) 0) =
      -(symplecticMatrixRootVector (.inl i) (.inr i) - symplecticMatrixRootVector (.inr i) (.inl i)) := by
  intro i
  rw [symplecticMatrixRootVector_long_difference]
  ext p q
  obtain ⟨p, rfl⟩ := (symplecticBlockIndex e).surjective p
  obtain ⟨q, rfl⟩ := (symplecticBlockIndex e).surjective q
  rw [extendGenerator_apply]
  rcases p with (p | p) | (p | p) <;> rcases q with (q | q) | (q | q) <;>
    simp [i, Matrix.single_apply, symplecticBlockIndex, Equiv.sumSumSumComm, Equiv.sumCongr,
      e.injective.eq_iff]

set_option maxHeartbeats 1000000 in
/-- The compact short difference generator and the two coordinate phase
generators satisfy the double-edge bracket relations on the actual
symplectic matrices, with the complementary coordinates fixed.

Blueprint: unitary_shimura.type_c_double_edge_rotations
-/
theorem typeC_compactDoubleEdge_matrix_brackets (i j : ι) (hij : i ≠ j) :
    let X := symplecticMatrixRootVector (.inl i) (.inl j) -
      symplecticMatrixRootVector (.inl j) (.inl i)
    let Y := -(symplecticMatrixRootVector (.inl i) (.inr i) -
      symplecticMatrixRootVector (.inr i) (.inl i))
    let Z := -(symplecticMatrixRootVector (.inl j) (.inr j) -
      symplecticMatrixRootVector (.inr j) (.inl j))
    ⁅Y, Z⁆ = (0 : R) ∧ ⁅Y + Z, X⁆ = 0 ∧ ⁅Y, ⁅Y, X⁆⁆ = -X := by
  let e := symplecticPairEquiv i j hij
  have h0 : diagonal (![1, 0] : Fin 2 → ℝ) = single 0 0 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num [Matrix.diagonal_apply, Matrix.single_apply]
  have h1 : diagonal (![0, 1] : Fin 2 → ℝ) = single 1 1 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num [Matrix.diagonal_apply, Matrix.single_apply]
  have hX := extend_shortGenerator e
  have hY := extend_longGenerator e 0
  have hZ := extend_longGenerator e 1
  dsimp only at hX hY hZ
  simp only [e, symplecticPairEquiv_zero, symplecticPairEquiv_one] at hX hY hZ
  dsimp only
  rw [← hX, ← hY, ← hZ, ← h0, ← h1]
  change ⁅extendGenerator e firstLongGenerator, extendGenerator e secondLongGenerator⁆ = 0 ∧
    ⁅extendGenerator e firstLongGenerator + extendGenerator e secondLongGenerator,
      extendGenerator e shortGenerator⁆ = 0 ∧
    ⁅extendGenerator e firstLongGenerator, ⁅extendGenerator e firstLongGenerator,
      extendGenerator e shortGenerator⁆⁆ = -extendGenerator e shortGenerator
  rw [← map_add, ← map_neg, ← extendGenerator_lie, ← extendGenerator_lie,
    ← extendGenerator_lie, ← extendGenerator_lie, rankTwo_brackets.1,
    rankTwo_brackets.2.1, rankTwo_brackets.2.2, map_zero]
  exact ⟨rfl, rfl, rfl⟩

private theorem symplecticBlockInclusion_mem_orthogonal (e : Fin 2 ⊕ β ≃ ι)
    (g : symplecticGroup (Fin 2) ℝ) (hg : (g : M₄) ∈ orthogonalGroup (Fin 2 ⊕ Fin 2) ℝ) :
    symplecticBlockInclusion e g ∈ KC := by
  change (symplecticBlockInclusion e g : R) ∈ orthogonalGroup (ι ⊕ ι) ℝ
  let f := reindexAlgEquiv ℝ ℝ (symplecticBlockIndex e)
  let B := fromBlocks (g : M₄) 0 0 (1 : Matrix (β ⊕ β) (β ⊕ β) ℝ)
  have ht : (f B)ᵀ = f Bᵀ := rfl
  rw [mem_orthogonalGroup_iff'] at hg ⊢
  change (f B)ᵀ * f B = 1
  rw [ht, ← map_mul, ← f.map_one]
  apply congrArg f
  change (fromBlocks (g : M₄) 0 0 (1 : Matrix (β ⊕ β) (β ⊕ β) ℝ))ᵀ * B = 1
  simp [B, fromBlocks_transpose, fromBlocks_multiply, hg]

private def coordinatePhase (e : Fin 2 ⊕ β ≃ ι) (k : Fin 2) (t : ℝ) :
    symplecticGroup ι ℝ :=
  symplecticBlockInclusion e (symplecticCoordinateRotations
    (Multiplicative.ofAdd (Pi.single k t)))

private theorem coordinatePhase_eq (e : Fin 2 ⊕ β ≃ ι) (k : Fin 2) (t : ℝ) :
    coordinatePhase e k t =
      symplecticCoordinateRotations (Multiplicative.ofAdd (Pi.single (e (.inl k)) t)) := by
  rw [coordinatePhase, symplecticBlockInclusion_coordinateRotations]
  congr 2
  funext x
  obtain ⟨x, rfl⟩ := e.surjective x
  rcases x with x | x
  · simp [Function.comp_apply, Pi.single_apply, e.injective.eq_iff]
  · simp [Function.comp_apply, e.injective.eq_iff]

private theorem pairPhase_zero (t : ℝ) : (Pi.single 0 t : Fin 2 → ℝ) = ![t, 0] := by
  funext k
  fin_cases k <;> simp

private theorem pairPhase_one (t : ℝ) : (Pi.single 1 t : Fin 2 → ℝ) = ![0, t] := by
  funext k
  fin_cases k <;> simp

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The two long curves on a compact symplectic coordinate pair are
interchanged by the short quarter-turn. Their opposite-angle product
is conjugate to the short curve in the compact group.

Blueprint: unitary_shimura.type_c_double_edge_rotations
-/
theorem typeC_compactDoubleEdge_curve_conjugacies (e : Fin 2 ⊕ β ≃ ι)
    (α β₀ β₁ : ℝ → KC)
    (hα : ∀ t, (α t).val = symplecticBlockInclusion e (symplecticPlaneRotation t))
    (hβ₀ : ∀ t, (β₀ t).val = symplecticCoordinateRotations
      (Multiplicative.ofAdd (Pi.single (e (.inl 0)) t)))
    (hβ₁ : ∀ t, (β₁ t).val = symplecticCoordinateRotations
      (Multiplicative.ofAdd (Pi.single (e (.inl 1)) t))) :
    (∀ t, β₁ t = α (Real.pi / 2) * β₀ t * (α (Real.pi / 2))⁻¹) ∧
      ∃ u : KC, ∀ t, β₀ t * β₁ (-t) = u * α t * u⁻¹ := by
  let f : symplecticGroup (Fin 2) ℝ →* symplecticGroup ι ℝ := symplecticBlockInclusion e
  let P (t : ℝ) : symplecticGroup (Fin 2) ℝ :=
    symplecticCoordinateRotations (Multiplicative.ofAdd (![t, 0] : Fin 2 → ℝ))
  let Q (t : ℝ) : symplecticGroup (Fin 2) ℝ :=
    symplecticCoordinateRotations (Multiplicative.ofAdd (![0, t] : Fin 2 → ℝ))
  let S := symplecticPlaneRotation
  have h₀ (t : ℝ) : (β₀ t).val = f (P t) := by
    exact (hβ₀ t).trans ((coordinatePhase_eq e 0 t).symm.trans (by
      change f (symplecticCoordinateRotations (Multiplicative.ofAdd (Pi.single 0 t))) = f (P t)
      rw [pairPhase_zero]))
  have h₁ (t : ℝ) : (β₁ t).val = f (Q t) := by
    exact (hβ₁ t).trans ((coordinatePhase_eq e 1 t).symm.trans (by
      change f (symplecticCoordinateRotations (Multiplicative.ofAdd (Pi.single 1 t))) = f (Q t)
      rw [pairPhase_one]))
  constructor
  · intro t
    have hsmall : Q t * S (Real.pi / 2) = S (Real.pi / 2) * P t :=
      (symplecticPlaneRotation_quarter_interchanges_coordinateRotations t).symm
    have hlarge : f (Q t) * f (S (Real.pi / 2)) = f (S (Real.pi / 2)) * f (P t) :=
      ((f.map_mul _ _).symm.trans (congrArg f hsmall)).trans (f.map_mul _ _)
    have h : β₁ t * α (Real.pi / 2) = α (Real.pi / 2) * β₀ t := by
      apply Subtype.ext
      change (β₁ t).val * (α (Real.pi / 2)).val = (α (Real.pi / 2)).val * (β₀ t).val
      rw [h₁ t, hα (Real.pi / 2), h₀ t]
      exact hlarge
    exact eq_mul_inv_of_mul_eq h
  let w := P (Real.pi / 2) * S (Real.pi / 4)
  have hw : f w ∈ KC := by
    have hp : f (P (Real.pi / 2)) ∈ KC := by
      change symplecticBlockInclusion e (symplecticCoordinateRotations
        (Multiplicative.ofAdd (![Real.pi / 2, 0] : Fin 2 → ℝ))) ∈ KC
      rw [symplecticBlockInclusion_coordinateRotations]
      exact symplecticCoordinateRotations_mem_orthogonal _
    have hs : f (S (Real.pi / 4)) ∈ KC :=
      symplecticBlockInclusion_mem_orthogonal e _ (symplecticPlaneRotation_mem_orthogonalGroup _)
    change f (P (Real.pi / 2) * S (Real.pi / 4)) ∈ KC
    rw [f.map_mul]
    exact (KC).mul_mem hp hs
  obtain ⟨k, hk⟩ : ∃ k : KC, k.val = f w := ⟨⟨f w, hw⟩, rfl⟩
  refine ⟨k⁻¹, fun t ↦ ?_⟩
  have hangle : (![t, 0] : Fin 2 → ℝ) + ![0, -t] = ![t, -t] := by
    funext i
    fin_cases i <;> simp
  have hprod : P t * Q (-t) =
      symplecticCoordinateRotations (Multiplicative.ofAdd (![t, -t] : Fin 2 → ℝ)) := by
    dsimp only [P, Q]
    rw [← map_mul symplecticCoordinateRotations]
    exact congrArg (fun a : Fin 2 → ℝ ↦ symplecticCoordinateRotations (Multiplicative.ofAdd a)) hangle
  have hsmall : w * (P t * Q (-t)) = S t * w := by
    rw [hprod]
    exact symplecticPlaneRotation_opposite_coordinateRotations t
  have hlarge : f w * (f (P t) * f (Q (-t))) = f (S t) * f w :=
    ((congrArg (fun a ↦ f w * a) (f.map_mul _ _).symm).trans
      ((f.map_mul _ _).symm.trans (congrArg f hsmall))).trans (f.map_mul _ _)
  have h : k * (β₀ t * β₁ (-t)) = α t * k := by
    apply Subtype.ext
    change k.val * ((β₀ t).val * (β₁ (-t)).val) = (α t).val * k.val
    rw [hk, h₀ t, h₁ (-t), hα t]
    exact hlarge
  rw [inv_inv]
  exact (eq_inv_mul_of_mul_eq h).trans (mul_assoc k⁻¹ (α t) k).symm

section Application

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace ↥(symplecticOrthogonalSubgroup ι)]
  [ChartedSpace H ↥(symplecticOrthogonalSubgroup ι)]
  [LieGroup I ∞ ↥(symplecticOrthogonalSubgroup ι)]
  [T2Space ↥(symplecticOrthogonalSubgroup ι)]

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space ↥KC] in
/-- The matrix Lie differential sends the compact tangent of an exponential
curve to its matrix generator.

Blueprint: unitary_shimura.type_c_double_edge_rotations
-/
theorem typeC_tangent_eq_of_curve_matrix_exp
    (D : GroupLieAlgebra I KC →ₗ⁅ℝ⁆ R)
    (hD : ∀ (η : ℝ → KC) (_hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ η) (h₀ : η 0 = 1),
      HasDerivAt (fun t ↦ (η t).val.val) (D (rootCompactGenerator η h₀)) 0)
    (η : ℝ → KC) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ η) (h₀ : η 0 = 1)
    (X : R) (hX : ∀ t, (η t).val.val = NormedSpace.exp (t • X)) :
    D (rootCompactGenerator (I := I) η h₀) = X := by
  let : CompleteSpace R := FiniteDimensional.complete ℝ _
  apply (hD η hs h₀).unique
  have h := hasDerivAt_exp_smul_const X (0 : ℝ)
  rw [funext hX]
  have h' : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • X)) X 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using h
  exact h'

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- In type C, the coordinate short difference rotation and the first long
phase rotation have no common negative quarter eigenspace at level two.

Blueprint: unitary_shimura.type_c_double_edge_rotations
-/
theorem eq_zero_of_typeC_compactDoubleEdge_quarterRotations_neg
    (i j : ι) (hij : i ≠ j)
    (D : GroupLieAlgebra I KC →ₗ⁅ℝ⁆ R) (hDi : Function.Injective D)
    (hD : ∀ (η : ℝ → KC) (_hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ η) (h₀ : η 0 = 1),
      HasDerivAt (fun t ↦ (η t).val.val) (D (rootCompactGenerator η h₀)) 0)
    (α β₀ : ℝ → KC)
    (hα : ∀ t, (α t).val = symplecticBlockInclusion (symplecticPairEquiv i j hij)
      (symplecticPlaneRotation t))
    (hβ₀ : ∀ t, (β₀ t).val = symplecticCoordinateRotations
      (Multiplicative.ofAdd (Pi.single i t)))
    (hsα : ContMDiff 𝓘(ℝ, ℝ) I ∞ α) (hsβ : ContMDiff 𝓘(ℝ, ℝ) I ∞ β₀)
    (hα₀ : α 0 = 1) (hβ₀₀ : β₀ 0 = 1)
    (ha : ∀ s t, α (s + t) = α s * α t)
    (hb : ∀ s t, β₀ (s + t) = β₀ s * β₀ t)
    (hαp : α (2 * Real.pi) = 1) (hβp : β₀ (2 * Real.pi) = 1)
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hlα : ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator α hα₀)).HasEigenvalue z → ‖z‖ ≤ 2)
    (hlβ : ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator β₀ hβ₀₀)).HasEigenvalue z → ‖z‖ ≤ 2)
    (v : V) (hvα : ρ (α (Real.pi / 2)) v = -v) (hvβ : ρ (β₀ (Real.pi / 2)) v = -v) :
    v = 0 := by
  let e := symplecticPairEquiv i j hij
  let β₁ (t : ℝ) : KC := ⟨symplecticCoordinateRotations (Multiplicative.ofAdd (Pi.single j t)),
    symplecticCoordinateRotations_mem_orthogonal _⟩
  have hβ₁ (t : ℝ) : (β₁ t).val = symplecticCoordinateRotations
      (Multiplicative.ofAdd (Pi.single (e (.inl 1)) t)) := by simp [β₁, e]
  obtain ⟨hconj, u, hu⟩ := typeC_compactDoubleEdge_curve_conjugacies e α β₀ β₁ hα
    (by simpa only [e, symplecticPairEquiv_zero] using hβ₀) hβ₁
  have hsβ₁ : ContMDiff 𝓘(ℝ, ℝ) I ∞ β₁ := by
    have h : β₁ = fun t ↦ α (Real.pi / 2) * β₀ t * (α (Real.pi / 2))⁻¹ := funext hconj
    rw [h]
    exact (contMDiff_const.mul hsβ).mul contMDiff_const
  have hβ₁₀ : β₁ 0 = 1 := by rw [hconj, hβ₀₀, mul_one, mul_inv_cancel]
  have hc (s t : ℝ) : β₁ (s + t) = β₁ s * β₁ t := by
    simp only [hconj, hb]
    group
  have hmatα (t : ℝ) : (α t).val.val = NormedSpace.exp (t •
      (symplecticMatrixRootVector (.inl i) (.inl j) - symplecticMatrixRootVector (.inl j) (.inl i))) := by
    rw [hα]
    simpa only [e, symplecticPairEquiv_zero, symplecticPairEquiv_one] using
      symplecticPlaneRotation_eq_exp e t
  have hphase (k : ι) (t : ℝ) :
      (symplecticCoordinateRotations (Multiplicative.ofAdd (Pi.single k t)) : R) =
        NormedSpace.exp (t • -(symplecticMatrixRootVector (.inl k) (.inr k) -
          symplecticMatrixRootVector (.inr k) (.inl k))) := by
    simpa only [neg_neg, neg_smul, smul_neg] using symplecticCoordinateRotation_single_eq_exp k (-t)
  have hmatβ₀ (t : ℝ) : (β₀ t).val.val = NormedSpace.exp (t •
      -(symplecticMatrixRootVector (.inl i) (.inr i) - symplecticMatrixRootVector (.inr i) (.inl i))) := by
    rw [hβ₀]
    exact hphase i t
  have hmatβ₁ (t : ℝ) : (β₁ t).val.val = NormedSpace.exp (t •
      -(symplecticMatrixRootVector (.inl j) (.inr j) - symplecticMatrixRootVector (.inr j) (.inl j))) :=
    hphase j t
  have hX := typeC_tangent_eq_of_curve_matrix_exp D hD α hsα hα₀ _ hmatα
  have hY := typeC_tangent_eq_of_curve_matrix_exp D hD β₀ hsβ hβ₀₀ _ hmatβ₀
  have hZ := typeC_tangent_eq_of_curve_matrix_exp D hD β₁ hsβ₁ hβ₁₀ _ hmatβ₁
  have hbr := typeC_compactDoubleEdge_matrix_brackets i j hij
  dsimp only at hbr
  refine eq_zero_of_compactDoubleEdge_quarterRotations_neg hV ρ hρ α β₀ β₁ hsα hsβ hsβ₁
    hα₀ hβ₀₀ hβ₁₀ ha hb hc hαp hβp hlα hlβ hconj u hu ?_ v hvα hvβ
  dsimp only
  refine ⟨hDi ?_, hDi ?_, hDi ?_⟩
  · rw [D.map_lie, hY, hZ, map_zero]
    exact hbr.1
  · rw [D.map_lie, map_add, hY, hZ, hX, map_zero]
    exact hbr.2.1
  · simp only [D.map_lie, hY, hX, map_neg]
    exact hbr.2.2


omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [LieGroup I ∞ ↥KC] [T2Space ↥KC] in
private theorem reverseCurve_keeps_neg_and_level (hV : Module.Finite ℂ V)
    (ρ : Representation ℂ KC V) (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (γ : ℝ → KC) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h0 : γ 0 = 1)
    (hm : ∀ s t, γ (s + t) = γ s * γ t)
    (hl : ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator γ h0)).HasEigenvalue z → ‖z‖ ≤ 2)
    (v : V) (hv : ρ (γ (Real.pi / 2)) v = -v) :
    (∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (fun t ↦ γ (-t)) (by simpa using h0))).HasEigenvalue z →
        ‖z‖ ≤ 2) ∧ ρ (γ (-(Real.pi / 2))) v = -v := by
  constructor
  · intro z hz
    rw [rootCompactGenerator_reverse γ hs h0, imaginaryFiniteRepresentationDifferential_neg] at hz
    simpa only [norm_neg] using hl (-z) (Module.End.hasEigenvalue_neg_iff.mp hz)
  · have hi : γ (-(Real.pi / 2)) = (γ (Real.pi / 2))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← hm, neg_add_cancel, h0]
    rw [hi]
    exact representation_inverse_neg_eigenvector ρ _ v hv

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The compact type C double-edge exclusion is invariant under independent
reversal of the short and long root parameters.

Blueprint: unitary_shimura.type_c_double_edge_rotations
-/
theorem eq_zero_of_typeC_compactDoubleEdge_oriented_quarterRotations_neg
    (i j : ι) (hij : i ≠ j)
    (D : GroupLieAlgebra I KC →ₗ⁅ℝ⁆ R) (hDi : Function.Injective D)
    (hD : ∀ (η : ℝ → KC) (_hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ η) (h₀ : η 0 = 1),
      HasDerivAt (fun t ↦ (η t).val.val) (D (rootCompactGenerator η h₀)) 0)
    (α β₀ : ℝ → KC)
    (hα : (∀ t, (α t).val = symplecticBlockInclusion (symplecticPairEquiv i j hij)
        (symplecticPlaneRotation t)) ∨
      (∀ t, (α (-t)).val = symplecticBlockInclusion (symplecticPairEquiv i j hij)
        (symplecticPlaneRotation t)))
    (hβ₀ : (∀ t, (β₀ t).val = symplecticCoordinateRotations
        (Multiplicative.ofAdd (Pi.single i t))) ∨
      (∀ t, (β₀ (-t)).val = symplecticCoordinateRotations
        (Multiplicative.ofAdd (Pi.single i t))))
    (hsα : ContMDiff 𝓘(ℝ, ℝ) I ∞ α) (hsβ : ContMDiff 𝓘(ℝ, ℝ) I ∞ β₀)
    (hα₀ : α 0 = 1) (hβ₀₀ : β₀ 0 = 1)
    (ha : ∀ s t, α (s + t) = α s * α t)
    (hb : ∀ s t, β₀ (s + t) = β₀ s * β₀ t)
    (hαp : α (2 * Real.pi) = 1) (hβp : β₀ (2 * Real.pi) = 1)
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hlα : ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator α hα₀)).HasEigenvalue z → ‖z‖ ≤ 2)
    (hlβ : ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator β₀ hβ₀₀)).HasEigenvalue z → ‖z‖ ≤ 2)
    (v : V) (hvα : ρ (α (Real.pi / 2)) v = -v) (hvβ : ρ (β₀ (Real.pi / 2)) v = -v) :
    v = 0 := by
  have hperiod (γ : ℝ → KC) (h0 : γ 0 = 1)
      (hm : ∀ s t, γ (s + t) = γ s * γ t) (hp : γ (2 * Real.pi) = 1) :
      γ (-(2 * Real.pi)) = 1 := by
    have h := hm (-(2 * Real.pi)) (2 * Real.pi)
    simpa only [neg_add_cancel, h0, hp, mul_one] using h.symm
  have hαr := reverseCurve_keeps_neg_and_level hV ρ hρ α hsα hα₀ ha hlα v hvα
  have hβr := reverseCurve_keeps_neg_and_level hV ρ hρ β₀ hsβ hβ₀₀ hb hlβ v hvβ
  have hsαr : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ ↦ α (-t)) :=
    hsα.comp contDiff_neg.contMDiff
  have hsβr : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ ↦ β₀ (-t)) :=
    hsβ.comp contDiff_neg.contMDiff
  have hα₀r : α (-0) = 1 := by simpa using hα₀
  have hβ₀₀r : β₀ (-0) = 1 := by simpa using hβ₀₀
  have har (s t : ℝ) : α (-(s + t)) = α (-s) * α (-t) := by rw [neg_add, ha]
  have hbr (s t : ℝ) : β₀ (-(s + t)) = β₀ (-s) * β₀ (-t) := by rw [neg_add, hb]
  rcases hα with hα | hα <;> rcases hβ₀ with hβ₀ | hβ₀
  · exact eq_zero_of_typeC_compactDoubleEdge_quarterRotations_neg i j hij D hDi hD α β₀ hα hβ₀
      hsα hsβ hα₀ hβ₀₀ ha hb hαp hβp hV ρ hρ hlα hlβ v hvα hvβ
  · exact eq_zero_of_typeC_compactDoubleEdge_quarterRotations_neg i j hij D hDi hD
      α (fun t ↦ β₀ (-t)) hα hβ₀ hsα hsβr hα₀ hβ₀₀r ha hbr hαp (hperiod β₀ hβ₀₀ hb hβp)
      hV ρ hρ hlα hβr.1 v hvα hβr.2
  · exact eq_zero_of_typeC_compactDoubleEdge_quarterRotations_neg i j hij D hDi hD
      (fun t ↦ α (-t)) β₀ hα hβ₀ hsαr hsβ hα₀r hβ₀₀ har hb (hperiod α hα₀ ha hαp) hβp
      hV ρ hρ hαr.1 hlβ v hαr.2 hvβ
  · exact eq_zero_of_typeC_compactDoubleEdge_quarterRotations_neg i j hij D hDi hD
      (fun t ↦ α (-t)) (fun t ↦ β₀ (-t)) hα hβ₀ hsαr hsβr hα₀r hβ₀₀r har hbr
      (hperiod α hα₀ ha hαp) (hperiod β₀ hβ₀₀ hb hβp)
      hV ρ hρ hαr.1 hβr.1 v hαr.2 hβr.2

end Application

private theorem symplecticPlaneRotation_period :
    symplecticPlaneRotation (2 * Real.pi) = 1 := by
  apply Subtype.ext
  change fromBlocks (sl2Rotation (2 * Real.pi) : Matrix (Fin 2) (Fin 2) ℝ) 0 0
    (sl2Rotation (2 * Real.pi) : Matrix (Fin 2) (Fin 2) ℝ) = 1
  rw [sl2Rotation_two_pi]
  exact fromBlocks_one

/-- The standard coordinate phase has period $2\pi$.

Blueprint: unitary_shimura.type_c_double_edge_rotations
-/
theorem symplecticCoordinateRotation_period (i : ι) :
    symplecticCoordinateRotations (Multiplicative.ofAdd (Pi.single i (2 * Real.pi))) = 1 := by
  apply Subtype.ext
  change (symplecticCoordinateRotations (Multiplicative.ofAdd (Pi.single i (2 * Real.pi))) : R) = 1
  rw [symplecticCoordinateRotations_coe, ← fromBlocks_one, fromBlocks_inj]
  have hcos (j : ι) : Real.cos ((Pi.single i (2 * Real.pi) : ι → ℝ) j) = 1 := by
    by_cases h : j = i <;> simp [h, Real.cos_two_pi]
  have hsin (j : ι) : Real.sin ((Pi.single i (2 * Real.pi) : ι → ℝ) j) = 0 := by
    by_cases h : j = i <;> simp [h, Real.sin_two_pi]
  simp only [hcos, hsin, Matrix.diagonal_one, Matrix.diagonal_zero, neg_zero, and_self]

private theorem period_of_oriented_parameter {S : Type*} [Group S] (γ : ℝ → S)
    (h0 : γ 0 = 1) (hm : ∀ s t, γ (s + t) = γ s * γ t)
    (h : γ (2 * Real.pi) = 1 ∨ γ (-(2 * Real.pi)) = 1) : γ (2 * Real.pi) = 1 := by
  rcases h with h | h
  · exact h
  · simpa only [neg_add_cancel, h0, h, one_mul] using (hm (-(2 * Real.pi)) (2 * Real.pi)).symm

private theorem shortDifferenceRotation_shape (i j : ι) (hij : i ≠ j) (α : ℝ → KC)
    (hα : let X := symplecticMatrixRootVector (.inl i) (.inl j) -
        symplecticMatrixRootVector (.inl j) (.inl i)
      (∀ t, (α t).val.val = NormedSpace.exp (t • X)) ∨
      (∀ t, (α t).val.val = NormedSpace.exp ((-t) • X))) :
    let e := symplecticPairEquiv i j hij
    (∀ t, (α t).val = symplecticBlockInclusion e (symplecticPlaneRotation t)) ∨
      (∀ t, (α (-t)).val = symplecticBlockInclusion e (symplecticPlaneRotation t)) := by
  let e := symplecticPairEquiv i j hij
  have he (t : ℝ) := symplecticPlaneRotation_eq_exp e t
  simp only [e, symplecticPairEquiv_zero, symplecticPairEquiv_one] at he
  rcases hα with h | h
  · exact Or.inl (fun t ↦ Subtype.ext ((h t).trans (he t).symm))
  · exact Or.inr (fun t ↦ Subtype.ext (by rw [h, neg_neg]; exact (he t).symm))

/-- A compact symplectic short difference exponential in either orientation
has period (2\pi) as a one-parameter subgroup.

Blueprint: unitary_shimura.type_c_double_edge_rotations
-/
theorem typeC_shortDifferenceRotation_two_pi (i j : ι) (hij : i ≠ j) (α : ℝ → KC)
    (h0 : α 0 = 1) (hm : ∀ s t, α (s + t) = α s * α t)
    (hα : let X := symplecticMatrixRootVector (.inl i) (.inl j) -
        symplecticMatrixRootVector (.inl j) (.inl i)
      (∀ t, (α t).val.val = NormedSpace.exp (t • X)) ∨
      (∀ t, (α t).val.val = NormedSpace.exp ((-t) • X))) :
    α (2 * Real.pi) = 1 := by
  apply period_of_oriented_parameter α h0 hm
  rcases shortDifferenceRotation_shape i j hij α hα with h | h
  · exact Or.inl (Subtype.ext (by
      change (α (2 * Real.pi)).val = 1
      rw [h, symplecticPlaneRotation_period, map_one]))
  · exact Or.inr (Subtype.ext (by
      change (α (-(2 * Real.pi))).val = 1
      rw [h, symplecticPlaneRotation_period, map_one]))

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace ↥(symplecticOrthogonalSubgroup ι)]
  [ChartedSpace H ↥(symplecticOrthogonalSubgroup ι)]
  [LieGroup I ∞ ↥(symplecticOrthogonalSubgroup ι)]
  [T2Space ↥(symplecticOrthogonalSubgroup ι)]

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The compact type C double-edge sign exclusion holds for smooth
one-parameter subgroups given by either orientation of the prescribed
matrix exponentials.

Blueprint: unitary_shimura.type_c_double_edge_rotations
-/
theorem eq_zero_of_typeC_compactDoubleEdge_exp_quarterRotations_neg
    (i j : ι) (hij : i ≠ j)
    (hEntry : ∀ p q, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : KC ↦ g.val.val p q))
    (α β₀ : ℝ → KC)
    (hα : let X := symplecticMatrixRootVector (.inl i) (.inl j) -
        symplecticMatrixRootVector (.inl j) (.inl i)
      (∀ t, (α t).val.val = NormedSpace.exp (t • X)) ∨
      (∀ t, (α t).val.val = NormedSpace.exp ((-t) • X)))
    (hβ₀ : let Y := symplecticMatrixRootVector (.inl i) (.inr i) -
        symplecticMatrixRootVector (.inr i) (.inl i)
      (∀ t, (β₀ t).val.val = NormedSpace.exp (t • Y)) ∨
      (∀ t, (β₀ t).val.val = NormedSpace.exp ((-t) • Y)))
    (hsα : ContMDiff 𝓘(ℝ, ℝ) I ∞ α) (hsβ : ContMDiff 𝓘(ℝ, ℝ) I ∞ β₀)
    (hα₀ : α 0 = 1) (hβ₀₀ : β₀ 0 = 1)
    (ha : ∀ s t, α (s + t) = α s * α t)
    (hb : ∀ s t, β₀ (s + t) = β₀ s * β₀ t)
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hlα : ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator α hα₀)).HasEigenvalue z → ‖z‖ ≤ 2)
    (hlβ : ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator β₀ hβ₀₀)).HasEigenvalue z → ‖z‖ ≤ 2)
    (v : V) (hvα : ρ (α (Real.pi / 2)) v = -v) (hvβ : ρ (β₀ (Real.pi / 2)) v = -v) :
    v = 0 := by
  have hα' := shortDifferenceRotation_shape i j hij α hα
  have hβ' : (∀ t, (β₀ t).val = symplecticCoordinateRotations
        (Multiplicative.ofAdd (Pi.single i t))) ∨
      (∀ t, (β₀ (-t)).val = symplecticCoordinateRotations
        (Multiplicative.ofAdd (Pi.single i t))) := by
    have he (t : ℝ) := symplecticCoordinateRotation_single_eq_exp i (-t)
    rcases hβ₀ with h | h
    · exact Or.inr (fun t ↦ Subtype.ext ((h (-t)).trans (by simpa only [neg_neg] using (he t).symm)))
    · exact Or.inl (fun t ↦ Subtype.ext ((h t).trans (by simpa only [neg_neg] using (he t).symm)))
  have hαp := typeC_shortDifferenceRotation_two_pi i j hij α hα₀ ha hα
  have hβp : β₀ (2 * Real.pi) = 1 := by
    apply period_of_oriented_parameter β₀ hβ₀₀ hb
    rcases hβ' with h | h
    · exact Or.inl (Subtype.ext ((h _).trans (symplecticCoordinateRotation_period i)))
    · exact Or.inr (Subtype.ext ((h _).trans (symplecticCoordinateRotation_period i)))
  obtain ⟨D, hDi, hD⟩ := exists_typeC_compactMatrixLieDifferential hEntry
  exact eq_zero_of_typeC_compactDoubleEdge_oriented_quarterRotations_neg i j hij D hDi hD
    α β₀ hα' hβ' hsα hsβ hα₀ hβ₀₀ ha hb hαp hβp hV ρ hρ hlα hlβ v hvα hvβ

end Langlands.RealCoveringGroups
