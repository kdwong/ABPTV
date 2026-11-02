import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Sl2
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootParameters
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupDifferential

/-!
# Normalized rank-one Lie homomorphisms

## Knowledge base

The home node is `unitary_shimura.normalized_root_homomorphisms`, in
`RepresentationTheory.RealCoveringGroups`. The source is ABPTV (4.3).

All matrices lie in Mathlib's existing trace-zero matrix Lie algebra. The
ambient Lie algebra in the normalization predicate is the actual
`GroupLieAlgebra IG G`. Its root index is Mathlib's existing `a.root`, which
does not require a nondegenerate Killing form on the ambient Lie algebra.
The upper-root condition uses the simultaneous eigenspace `weightSpace`,
rather than a generalized eigenspace. The compact condition uses the actual
derivative of the specified compact-group map, and the Cartan condition uses
the actual differential `mulAutDifferential`.

No existence, uniqueness, integration, or canonical-coroot comparison is
asserted. No new Lie algebra, root carrier, or differential is introduced.
-/

noncomputable section

open LieAlgebra LieModule
open scoped Matrix Manifold ContDiff

namespace Langlands.RealCoveringGroups

/-- The standard diagonal matrix in the existing real special linear Lie algebra.

Blueprint: unitary_shimura.normalized_root_homomorphisms
-/
def sl2H : SpecialLinear.sl (Fin 2) ℝ := SpecialLinear.singleSubSingle 0 1 1

/-- The standard strictly upper triangular matrix in the real special linear Lie algebra.

Blueprint: unitary_shimura.normalized_root_homomorphisms
-/
def sl2E : SpecialLinear.sl (Fin 2) ℝ := SpecialLinear.single 0 1 (by decide) 1

/-- The standard strictly lower triangular matrix in the real special linear Lie algebra.

Blueprint: unitary_shimura.normalized_root_homomorphisms
-/
def sl2F : SpecialLinear.sl (Fin 2) ℝ := SpecialLinear.single 1 0 (by decide) 1

/-- The compact generator is the matrix `E - F = !![0,1;-1,0]`.

Blueprint: unitary_shimura.normalized_root_homomorphisms
-/
def sl2CompactGenerator : SpecialLinear.sl (Fin 2) ℝ := sl2E - sl2F

/-- Negative transpose is an involutive Lie automorphism of the existing
trace-zero matrix Lie algebra.

Blueprint: unitary_shimura.normalized_root_homomorphisms
-/
def sl2NegativeTranspose : SpecialLinear.sl (Fin 2) ℝ ≃ₗ⁅ℝ⁆ SpecialLinear.sl (Fin 2) ℝ where
  toFun X := ⟨-X.val.transpose, by
    change Matrix.trace (-X.val.transpose) = 0
    have hx := X.property
    change Matrix.trace X.val = 0 at hx
    simpa only [Matrix.trace_neg, Matrix.trace_transpose, neg_eq_zero] using hx⟩
  invFun X := ⟨-X.val.transpose, by
    change Matrix.trace (-X.val.transpose) = 0
    have hx := X.property
    change Matrix.trace X.val = 0 at hx
    simpa only [Matrix.trace_neg, Matrix.trace_transpose, neg_eq_zero] using hx⟩
  left_inv X := by ext i j; simp
  right_inv X := by ext i j; simp
  map_add' X Y := by ext i j; simp [add_comm]
  map_smul' t X := by ext i j; simp
  map_lie' {X Y} := by
    apply Subtype.ext
    change -(X.val * Y.val - Y.val * X.val).transpose =
      (-X.val.transpose) * (-Y.val.transpose) - (-Y.val.transpose) * (-X.val.transpose)
    simp only [Matrix.transpose_sub, Matrix.transpose_mul, neg_mul_neg, neg_sub]

/-- The standard matrices satisfy the standard nonzero `sl₂` relations.

Blueprint: unitary_shimura.normalized_root_homomorphisms
-/
theorem sl2_isSl2Triple : IsSl2Triple sl2H sl2E sl2F := by
  constructor
  · intro h
    have h0 := congrArg (fun X : SpecialLinear.sl (Fin 2) ℝ ↦ X.val 0 0) h
    norm_num [sl2H, SpecialLinear.val_singleSubSingle, Matrix.single] at h0
  · apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [sl2H, sl2E, sl2F, SpecialLinear.sl_bracket,
      SpecialLinear.val_single, SpecialLinear.val_singleSubSingle, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.single, LieRing.of_associative_ring_bracket]
  · apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [sl2H, sl2E, sl2F, SpecialLinear.sl_bracket,
      SpecialLinear.val_single, SpecialLinear.val_singleSubSingle, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.single, LieRing.of_associative_ring_bracket]
  · apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [sl2H, sl2E, sl2F, SpecialLinear.sl_bracket,
      SpecialLinear.val_single, SpecialLinear.val_singleSubSingle, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.single, LieRing.of_associative_ring_bracket]

/-- Negative transpose negates the standard diagonal element.

Blueprint: unitary_shimura.normalized_root_homomorphisms
-/
@[simp] theorem sl2NegativeTranspose_H : sl2NegativeTranspose sl2H = -sl2H := by
  apply Subtype.ext
  change -sl2H.val.transpose = -sl2H.val
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [sl2NegativeTranspose, sl2H,
    SpecialLinear.val_singleSubSingle, Matrix.single]

/-- Negative transpose sends the upper generator to the negative lower generator.

Blueprint: unitary_shimura.normalized_root_homomorphisms
-/
@[simp] theorem sl2NegativeTranspose_E : sl2NegativeTranspose sl2E = -sl2F := by
  apply Subtype.ext
  change -sl2E.val.transpose = -sl2F.val
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [sl2NegativeTranspose, sl2E, sl2F,
    SpecialLinear.val_single, Matrix.single]

/-- Negative transpose sends the lower generator to the negative upper generator.

Blueprint: unitary_shimura.normalized_root_homomorphisms
-/
@[simp] theorem sl2NegativeTranspose_F : sl2NegativeTranspose sl2F = -sl2E := by
  apply Subtype.ext
  change -sl2F.val.transpose = -sl2E.val
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [sl2NegativeTranspose, sl2E, sl2F,
    SpecialLinear.val_single, Matrix.single]

/-- Negative transpose fixes the compact generator.

Blueprint: unitary_shimura.normalized_root_homomorphisms
-/
@[simp] theorem sl2NegativeTranspose_compactGenerator :
    sl2NegativeTranspose sl2CompactGenerator = sl2CompactGenerator := by
  simp [sl2CompactGenerator, sub_eq_add_neg, add_comm]

section Generator

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- For a rank-one Lie homomorphism, the normalized compact generator is
`Z = φ !![0,1;-1,0]`, as in ABPTV (4.3).

Blueprint: unitary_shimura.normalized_root_homomorphisms
-/
def normalizedRootGenerator (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L) : L :=
  φ sl2CompactGenerator

/-- The compact generator is the difference of the two root-generator images.

Blueprint: unitary_shimura.normalized_root_homomorphisms
-/
theorem normalizedRootGenerator_eq (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L) :
    normalizedRootGenerator φ = φ sl2E - φ sl2F := by
  exact φ.map_sub sl2E sl2F

-- Deliberately unmarked private linear-algebra proof: no additional blueprint object.
private theorem sl2_decomposition (X : SpecialLinear.sl (Fin 2) ℝ) :
    X = X.val 0 0 • sl2H + X.val 0 1 • sl2E + X.val 1 0 • sl2F := by
  have ht := X.property
  change Matrix.trace X.val = 0 at ht
  have hdiag : X.val 1 1 = -X.val 0 0 := by
    have ht' : X.val 0 0 + X.val 1 1 = 0 := by
      simpa [Matrix.trace, Fin.sum_univ_two] using ht
    linarith
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2H, sl2E, sl2F, SpecialLinear.val_singleSubSingle,
      SpecialLinear.val_single, Matrix.single, hdiag]

/-- A nonzero rank-one Lie homomorphism has nonzero compact generator.

Blueprint: unitary_shimura.normalized_root_homomorphisms
-/
theorem normalizedRootGenerator_ne_zero (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : φ ≠ 0) : normalizedRootGenerator φ ≠ 0 := by
  intro hZ
  have hef : φ sl2E = φ sl2F := sub_eq_zero.mp ((normalizedRootGenerator_eq φ).symm.trans hZ)
  have hh : φ sl2H = 0 := by
    rw [← sl2_isSl2Triple.lie_e_f, φ.map_lie, hef, lie_self]
  have he : φ sl2E = 0 := by
    have ht := congrArg φ (sl2_isSl2Triple.lie_h_e_smul (R := ℝ))
    simp only [φ.map_lie, hh, zero_lie, map_smul] at ht
    have ht' : (2 : ℝ) • φ sl2E = 0 := by
      simpa only [two_smul] using ht.symm
    exact (smul_eq_zero.mp ht').resolve_left (by norm_num)
  have hf : φ sl2F = 0 := hef.symm.trans he
  apply hφ
  ext X
  change φ X = 0
  have hx := congrArg φ (sl2_decomposition X)
  simpa only [map_add, map_smul, hh, he, hf, smul_zero, add_zero] using hx

end Generator

section Normalization

variable {EG HG G EC HC C : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
  {IC : ModelWithCorners ℝ EC HC}
  [Group C] [TopologicalSpace C] [ChartedSpace HC C]

local instance : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance : FiniteDimensional ℝ (GroupLieAlgebra IG G) := by
  change FiniteDimensional ℝ EG
  infer_instance

/-- A normalized rank-one homomorphism is nonzero, carries the diagonal
line into the specified Cartan subalgebra, the upper root line into its true
simultaneous root eigenspace, and the compact generator into the actual
compact differential range; it intertwines negative transpose with the
actual Cartan differential. The compact-group map is smooth.

Blueprint: unitary_shimura.normalized_root_homomorphisms
-/
def IsNormalizedRootHom [LieGroup IC ∞ C] [CompactSpace C]
    (a : LieSubalgebra ℝ (GroupLieAlgebra IG G))
    [a.IsCartanSubalgebra] (i : C →* G) (θ : MulAut G)
    (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (α : a.root) (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G) : Prop :=
  ContMDiff IC IG ∞ i ∧ φ ≠ 0 ∧ φ sl2H ∈ a ∧
    φ sl2E ∈ weightSpace (GroupLieAlgebra IG G) (α.1 : a → ℝ) ∧
    normalizedRootGenerator φ ∈ LinearMap.range (mfderiv IC IG i (1 : C)).toLinearMap ∧
    ∀ X, φ (sl2NegativeTranspose X) = mulAutDifferential θ hθ hθi (φ X)

/-- A normalized compact generator is fixed by the actual Cartan differential.

Blueprint: unitary_shimura.normalized_root_homomorphisms
-/
theorem normalizedRootGenerator_cartan_fixed [LieGroup IC ∞ C] [CompactSpace C]
    {a : LieSubalgebra ℝ (GroupLieAlgebra IG G)} [a.IsCartanSubalgebra]
    {i : C →* G} {θ : MulAut G} {hθ : ContMDiff IG IG ∞ θ}
    {hθi : ContMDiff IG IG ∞ θ.symm} {α : a.root}
    {φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G}
    (hφ : IsNormalizedRootHom (IC := IC) a i θ hθ hθi α φ) :
    mulAutDifferential θ hθ hθi (normalizedRootGenerator φ) = normalizedRootGenerator φ := by
  simpa only [sl2NegativeTranspose_compactGenerator, normalizedRootGenerator] using
    (hφ.2.2.2.2.2 sl2CompactGenerator).symm

/-- A normalized compact generator belongs to the range of the actual
compact-group differential.

Blueprint: unitary_shimura.normalized_root_homomorphisms
-/
theorem normalizedRootGenerator_mem_compact [LieGroup IC ∞ C] [CompactSpace C]
    {a : LieSubalgebra ℝ (GroupLieAlgebra IG G)} [a.IsCartanSubalgebra]
    {i : C →* G} {θ : MulAut G} {hθ : ContMDiff IG IG ∞ θ}
    {hθi : ContMDiff IG IG ∞ θ.symm} {α : a.root}
    {φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G}
    (hφ : IsNormalizedRootHom (IC := IC) a i θ hθ hθi α φ) :
    normalizedRootGenerator φ ∈ LinearMap.range (mfderiv IC IG i (1 : C)).toLinearMap :=
  hφ.2.2.2.2.1

end Normalization

end Langlands.RealCoveringGroups
