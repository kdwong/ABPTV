import LanglandsLean.RepresentationTheory.RealCoveringGroups.VectorCharacterRootDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootHomomorphisms
import Mathlib.Tactic

/-!
# The original Borel logarithm vanishes on its actual upper root tangent

The original inclusion differential pulls the original rank-one bracket
relation back to the actual Borel tangent vectors. The same original
faithful representation restricted to the original Borel gives bracket
annihilation of the original vector-character differential. Division by
the nonzero real scalar two gives the asserted vanishing.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open LieAlgebra
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance originalUpperLogRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3400000 in
/-- The actual original Borel logarithm differential annihilates the
actual normalized upper-root tangent, derived from the original bracket
relation and actual original faithful representation.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem original_Borel_logarithm_normalized_upper_eq_zero
    {E H EB HB G A D : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G] [T2Space G]
    [BoundarylessManifold I G]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB]
    [FiniteDimensional ℝ EB] [TopologicalSpace HB]
    (B : Subgroup G) (IB : ModelWithCorners ℝ EB HB)
    [ChartedSpace HB B] [LieGroup IB ∞ B] [BoundarylessManifold IB B]
    (hB : ContMDiff IB I ∞ (B.subtype : B → G))
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
    (R : G →* Dˣ) (hR : ContMDiff I 𝓘(ℝ, D) ∞ R) (hRi : Function.Injective R)
    (logA : B →* Multiplicative A)
    (hlog : ContMDiff IB 𝓘(ℝ, A) ∞ (fun b : B ↦ (logA b).toAdd))
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I G)
    (YH YE : GroupLieAlgebra IB B)
    (hYH : mfderiv IB I B.subtype 1 YH = φ sl2H)
    (hYE : mfderiv IB I B.subtype 1 YE = φ sl2E) :
    mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 YE = 0 := by
  let j := LieGroups.homLieHom (I := IB) (J := I) B.subtype hB
  let : Finite B.subtype.ker := by
    rw [Subgroup.ker_subtype]
    infer_instance
  have hj : Function.Injective j := injective_mfderiv_of_finite_ker B.subtype hB
  have hjH : j YH = φ sl2H := by
    change mfderiv IB I B.subtype 1 YH = φ sl2H
    exact hYH
  have hjE : j YE = φ sl2E := by
    change mfderiv IB I B.subtype 1 YE = φ sl2E
    exact hYE
  have hHE : ⁅YH, YE⁆ = (2 : ℝ) • YE := by
    apply hj
    change j ⁅YH, YE⁆ = j ((2 : ℝ) • YE)
    rw [j.map_lie, map_smul]
    rw [hjH, hjE, ← φ.map_lie, sl2_isSl2Triple.lie_h_e_smul ℝ, map_smul]
  let RB := R.comp B.subtype
  have hRB : ContMDiff IB 𝓘(ℝ, D) ∞ RB := hR.comp hB
  have hRBi : Function.Injective RB := hRi.comp Subtype.val_injective
  let : Finite RB.ker := by
    rw [RB.ker_eq_bot hRBi]
    infer_instance
  have hRBd : Function.Injective (LieGroups.homLieDifferential
      (I := IB) (J := 𝓘(ℝ, D)) RB) :=
    injective_mfderiv_of_finite_ker RB hRB
  have hz := vectorCharacter_mfderiv_lie_eq_zero IB RB hRB hRBd logA hlog YH YE
  rw [hHE, map_smul] at hz
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

end Langlands.RealCoveringGroups
