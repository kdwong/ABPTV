import LanglandsLean.RepresentationTheory.RealCoveringGroups.OpenSubgroupLieEquivalence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponentialLocal
import LieGroups.ConnectedGeneration
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Module.NatInt

/-!
# Uniqueness of the original vector characters

A character with values in a real vector space is determined by its
restriction to a subgroup of finite index. For a real Lie group with
finitely many components, agreement on the original exponential curves
therefore determines the whole character. This applies to the actual
Cartan logarithms used in normalized induction.

`Multiplicative V` writes the additive vector group as a group.
Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup

local instance finiteVectorCharacterRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

/-- Agreement on a finite-index subgroup determines a real vector
character on the original entire group.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem vectorCharacter_eq_of_finiteIndex_eqOn
    {B V : Type*} [Group B] [AddCommGroup V] [Module ℝ V]
    (H : Subgroup B) [Finite (B ⧸ H)]
    (f g : B →* Multiplicative V) (hfg : ∀ b ∈ H, f b = g b) : f = g := by
  apply MonoidHom.ext
  intro b
  obtain ⟨n, hn, _, hbn⟩ :=
    H.exists_pow_mem_of_index_ne_zero (Subgroup.index_ne_zero_of_finite) b
  have heq := congrArg Multiplicative.toAdd (hfg (b ^ n) hbn)
  have hnat : n • (f b).toAdd = n • (g b).toAdd := by
    simpa only [map_pow, toAdd_pow] using heq
  have hreal : (n : ℝ) • (f b).toAdd = (n : ℝ) • (g b).toAdd := by
    simpa only [Nat.cast_smul_eq_nsmul] using hnat
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  apply Multiplicative.toAdd.injective
  have h := congrArg (fun v : V ↦ (n : ℝ)⁻¹ • v) hreal
  simpa only [smul_smul, inv_mul_cancel₀ hnR, one_smul] using h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- Equality on every original exponential determines a vector character
on a Lie group with finitely many connected components. No continuity
hypothesis on the vector characters is needed for this implication.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem vectorCharacter_eq_of_equal_on_exponentials_of_finite_components
    {E H G V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [ChartedSpace H G] [LieGroup I ∞ G] [BoundarylessManifold I G] [T2Space G]
    [Finite (G ⧸ Subgroup.connectedComponentOfOne G)]
    [AddCommGroup V] [Module ℝ V]
    (f g : G →* Multiplicative V)
    (hexp : ∀ X : GroupLieAlgebra I G,
      f (lieGroupExp (I := I) X) = g (lieGroupExp (I := I) X)) : f = g := by
  let S := Subgroup.connectedComponentOfOne G
  let C := f.eqLocus g
  have hOpen : IsOpen (C : Set G) := by
    apply LieGroups.subgroup_isOpen_of_lieExp_mem (I := I) C
    intro X
    change f (LieGroups.lieExp X) = g (LieGroups.lieExp X)
    rw [← lieGroupExp_eq_lieExp]
    exact hexp X
  have hSC : S ≤ C := by
    intro x hx
    have hClopen : IsClopen (C : Set G) := ⟨C.isClosed_of_isOpen hOpen, hOpen⟩
    exact hClopen.connectedComponent_subset C.one_mem hx
  apply vectorCharacter_eq_of_finiteIndex_eqOn S f g
  intro b hb
  exact hSC hb

end Langlands.RealCoveringGroups
