import LanglandsLean.RepresentationTheory.RealCoveringGroups.MatrixContractionCompactness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CommonCoverContractionComparison
import Mathlib.Analysis.Matrix.Normed

/-!
# The contraction criterion from the original faithful matrix filtration

The original exponential diagonal identity evaluates the actual original
conjugation curve and its actual inverse. The original subgroup gives
both original triangular conditions. Compactness transfers through the
same original closed real matrix embedding.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology
open scoped ContDiff Manifold Matrix.Norms.Operator NNReal

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- Derive the original subgroup contraction criterion from the original
faithful closed real matrix embedding, original exponential diagonal
identity, and original triangular-entry filtration.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem subgroup_contraction_criterion_of_original_matrix_filtration
    {E HG G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG)
    [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup I ∞ G]
    [BoundarylessManifold I G] [T2Space G]
    {n : ℕ} (R : G →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hRclosed : IsClosedEmbedding (R : G → (Matrix (Fin n) (Fin n) ℝ)ˣ))
    (H : GroupLieAlgebra I G) (w : Fin n → ℝ)
    (hexp : ∀ t : ℝ, (R (lieGroupExp (I := I) (t • H)) :
      Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ Real.exp (t * w i)))
    (B : Subgroup G)
    (hB : ∀ g : G, g ∈ B ↔
      ∀ i j, w i < w j → (R g : Matrix (Fin n) (Fin n) ℝ) i j = 0) :
    ∀ g : G, g ∈ B ↔ IsCompact (closure (Set.range (fun t : ℝ≥0 ↦
      lieGroupExp (I := I) (-((t : ℝ) • H)) * g *
        lieGroupExp (I := I) ((t : ℝ) • H)))) := by
  let M := Matrix (Fin n) (Fin n) ℝ
  let γ (g : G) (t : ℝ≥0) :=
    lieGroupExp (I := I) (-((t : ℝ) • H)) * g *
      lieGroupExp (I := I) ((t : ℝ) • H)
  let Γ (g : G) (t : ℝ≥0) := R (γ g t)
  have hentry (g : G) (t : ℝ≥0) (i j : Fin n) :
      (Γ g t : M) i j =
        Real.exp ((t : ℝ) * (w j - w i)) * (R g : M) i j := by
    have hneg : (R (lieGroupExp (I := I) (-((t : ℝ) • H))) : M) =
        Matrix.diagonal (fun i ↦ Real.exp (-((t : ℝ) * w i))) := by
      simpa only [neg_smul, neg_mul] using hexp (-(t : ℝ))
    change (R (lieGroupExp (I := I) (-((t : ℝ) • H)) * g *
      lieGroupExp (I := I) ((t : ℝ) • H)) : M) i j = _
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, hneg, hexp,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
    calc
      Real.exp (-((t : ℝ) * w i)) * (R g : M) i j *
          Real.exp ((t : ℝ) * w j) =
        (Real.exp (-((t : ℝ) * w i)) * Real.exp ((t : ℝ) * w j)) *
          (R g : M) i j := by ring
      _ = Real.exp ((t : ℝ) * (w j - w i)) * (R g : M) i j := by
        rw [← Real.exp_add]
        congr 2
        ring
  have hΓinv (g : G) (t : ℝ≥0) : (Γ g t)⁻¹ = Γ g⁻¹ t := by
    simp only [Γ, γ, lieGroupExp_neg, map_mul, map_inv, mul_inv_rev, inv_inv,
      mul_assoc]
  have hentryInv (g : G) (t : ℝ≥0) (i j : Fin n) :
      (↑((Γ g t)⁻¹) : M) i j =
        Real.exp ((t : ℝ) * (w j - w i)) * (↑((R g)⁻¹) : M) i j := by
    rw [hΓinv, hentry, map_inv]
  have hcompact (g : G) : IsCompact (closure (Set.range (Γ g))) ↔
      IsCompact (closure (Set.range (γ g))) :=
    isCompact_closure_range_comp_iff_of_isProperMap R hRclosed.isProperMap (γ g)
  intro g
  constructor
  · intro hg
    have htri := (hB g).mp hg
    have htriInv : ∀ i j, w i < w j → (↑((R g)⁻¹) : M) i j = 0 := by
      simpa only [map_inv] using (hB g⁻¹).mp (B.inv_mem hg)
    exact (hcompact g).mp
      (matrixContraction_closure_compact_of_triangular_entries w (R g) (Γ g)
        (hentry g) (hentryInv g) htri htriInv)
  · intro hg
    apply (hB g).mpr
    exact triangular_entries_of_matrixContraction_compact_closure w (R g) (Γ g)
      (hentry g) ((hcompact g).mpr hg)

end Langlands.RealCoveringGroups
