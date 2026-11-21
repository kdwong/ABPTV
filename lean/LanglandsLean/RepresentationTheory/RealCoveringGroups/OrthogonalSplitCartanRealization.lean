import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalSplitCartanCentralizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalSplitCartanExponential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryParameterGroupCentralizer

/-! # Split Cartans under smooth orthogonal matrix homomorphisms -/

noncomputable section

open Matrix
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

variable {E H G T J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G]
  [Fintype T] [DecidableEq T] [Fintype J] [DecidableEq J]

local notation "M" => Matrix (T ⊕ J) (T ⊕ J) ℝ
local notation "B" => LieAlgebra.Orthogonal.indefiniteDiagonal T J ℝ
local notation "𝔤" => GroupLieAlgebra I G
set_option quotPrecheck false in
local notation "L[" e "," x "]" =>
  (Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal e x)
    (orthogonalProductSplitDiagonal e x)ᵀ 0 : M)

local instance orthogonalCartanRealizationSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2100000 in
/-- Let the Cartan be the centralizer of its Lie algebra exponentials.
A smooth determinant-one orthogonal matrix homomorphism with injective
differential identifying the paired split Lie directions then gives the
inverse image description and supplies every upper-right split direction.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem orthogonalSplitCartan_preimage_and_directions
    (e : J ↪ T) [Subsingleton { i : T // i ∉ Set.range e }]
    (A : Subgroup G) (a : LieSubalgebra ℝ 𝔤)
    (hA : A = Subgroup.centralizer ((lieGroupExp (I := I)) '' (a : Set 𝔤)))
    (f : G →* Mˣ) (hf : ContMDiff I 𝓘(ℝ, M) ∞ f)
    (hform : ∀ g, (f g : M)ᵀ * B * (f g : M) = B)
    (hdet : ∀ g, (f g : M).det = 1)
    (hinj : Function.Injective (matrixGroupLieDifferential f hf))
    (ha : Set.range (fun H : a ↦ matrixGroupLieDifferential f hf (H : 𝔤)) =
      Set.range (fun x : J → ℝ ↦ L[e,x])) :
    (∀ g, g ∈ A ↔ (f g : M) ∈ orthogonalSplitCartanMatrices e) ∧
      ∀ b : J → ℝ, ∃ g : A, (f g.val : M).toBlocks₁₂ = orthogonalProductSplitDiagonal e b := by
  let : CompleteSpace M := FiniteDimensional.complete ℝ _
  let D := matrixGroupLieDifferential f hf
  have toDirection (H : a) : ∃ x : J → ℝ, D (H : 𝔤) = L[e,x] := by
    obtain ⟨x, hx⟩ := ha ▸ Set.mem_range_self H
    exact ⟨x, hx.symm⟩
  have ofDirection (x : J → ℝ) : ∃ H : a, D (H : 𝔤) = L[e,x] := by
    change L[e,x] ∈ Set.range (fun H : a ↦ matrixGroupLieDifferential f hf (H : 𝔤))
    rw [ha]
    exact Set.mem_range_self x
  have fixed (g : G) : g ∈ A ↔ ∀ H : a, LieGroups.lieAdjoint (I := I) g (H : 𝔤) = (H : 𝔤) := by
    rw [hA]
    constructor
    · intro hg H
      apply (mem_centralizer_exp_line_iff (H : 𝔤) g).mp
      rw [Subgroup.mem_centralizer_iff] at hg ⊢
      rintro _ ⟨t, rfl⟩
      exact hg _ ⟨t • (H : 𝔤), a.smul_mem t H.property, rfl⟩
    · intro hg
      rw [Subgroup.mem_centralizer_iff]
      rintro _ ⟨Y, hY, rfl⟩
      have hline := (mem_centralizer_exp_line_iff Y g).mpr (hg ⟨Y, hY⟩)
      apply Subgroup.mem_centralizer_iff.mp hline
      refine ⟨1, ?_⟩
      change lieGroupExp (I := I) ((1 : ℝ) • Y) = lieGroupExp (I := I) Y
      rw [one_smul]
  have adjoint (g : G) (Y : 𝔤) :
      D (LieGroups.lieAdjoint (I := I) g Y) = (f g : M) * D Y * (↑((f g)⁻¹) : M) := by
    change LieGroups.unitsLieAlgebraEquiv
      (LieGroups.homLieDifferential (I := I) (J := 𝓘(ℝ, M)) f
        (LieGroups.lieAdjoint (I := I) g Y)) = _
    rw [LieGroups.homLieDifferential_adjoint f hf, unitsLieAlgebraEquiv_lieAdjoint]
    rfl
  have hmem (g : G) : g ∈ A ↔ (f g : M) ∈ orthogonalSplitCartanMatrices e := by
    rw [fixed, mem_orthogonalSplitCartanMatrices_iff_commute e _ (hform g) (hdet g)]
    constructor
    · intro hg x
      obtain ⟨H, hH⟩ := ofDirection x
      have he := congrArg D (hg H)
      rw [adjoint, hH] at he
      have h := congrArg (fun m : M ↦ m * (f g : M)) he
      change (f g : M) * L[e,x] * (↑((f g)⁻¹) : M) * (f g : M) = _ at h
      rw [mul_assoc ((f g : M) * L[e,x]), Units.inv_mul, mul_one] at h
      exact h
    · intro hg H
      obtain ⟨x, hx⟩ := toDirection H
      apply hinj
      change D (LieGroups.lieAdjoint (I := I) g (H : 𝔤)) = D (H : 𝔤)
      rw [adjoint, hx, (hg x).eq, mul_assoc, Units.mul_inv, mul_one]
  refine ⟨hmem, ?_⟩
  apply exists_orthogonalSplitCartan_realized_toBlocks₁₂ e A a f hf ?_ ofDirection
  intro H
  obtain ⟨x, hx⟩ := toDirection H
  apply (hmem _).mpr
  have he : (f (lieGroupExp (I := I) (H : 𝔤)) : M) = NormedSpace.exp L[e,x] := by
    rw [lieGroupExp_naturality f hf, units_val_lieGroupExp, ← hx]
    rfl
  rw [he, ← one_smul ℝ L[e,x], exp_orthogonalSplitCartanDirection]
  refine ⟨fun j ↦ Real.cosh (1 * x j), fun j ↦ Real.sinh (1 * x j), ?_, rfl⟩
  intro j
  exact Real.cosh_sq_sub_sinh_sq _

end Langlands.RealCoveringGroups
