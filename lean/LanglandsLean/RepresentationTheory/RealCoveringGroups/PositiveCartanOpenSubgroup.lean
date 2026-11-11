import LanglandsLean.RepresentationTheory.RealCoveringGroups.OpenSubgroupLieEquivalence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponential

/-!
# The original positive Cartan in the identity component

The original positive exponential is restricted to an open subgroup.
Its Cartan is the inverse image under the actual inclusion differential.
The entire original coordinate space, including its central directions,
is retained.

`Multiplicative` writes additive positive Cartan coordinates as a group.
Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology
open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup

local instance openPositiveCartanRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {E H G V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Every original positive Cartan element lies in the identity component.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem positiveCartan_range_le_connectedComponent
    (a : LieSubalgebra ℝ (GroupLieAlgebra I G)) (c : a ≃ₗ[ℝ] V)
    (positive : Multiplicative V →* G)
    (hexp : ∀ X : V, positive (Multiplicative.ofAdd X) =
      lieGroupExp (I := I) (c.symm X : GroupLieAlgebra I G)) :
    let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    positive.range ≤ Subgroup.connectedComponentOfOne G := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  dsimp only
  rintro _ ⟨X, rfl⟩
  change positive (Multiplicative.ofAdd X.toAdd) ∈ connectedComponent (1 : G)
  rw [hexp X.toAdd]
  have he := (contMDiff_lieGroupExp_smul (I := I)
    (c.symm X.toAdd : GroupLieAlgebra I G)).continuous.mapsTo_connectedComponent
      (0 : ℝ) (show (1 : ℝ) ∈ connectedComponent (0 : ℝ) by
        rw [PreconnectedSpace.connectedComponent_eq_univ]
        trivial)
  simpa only [zero_smul, lieGroupExp_zero, one_smul] using he

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- Restrict the original positive Cartan to an open subgroup, retaining
the actual inclusion differential and original exponential coordinates.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_positiveCartan_openSubgroup_coordinates
    (S : Subgroup G) [hS : Fact (IsOpen (S : Set G))]
    (a : LieSubalgebra ℝ (GroupLieAlgebra I G)) (c : a ≃ₗ[ℝ] V)
    (positive : Multiplicative V →* G) (hinj : Function.Injective positive)
    (hpos : positive.range ≤ S)
    (hexp : ∀ X : V, positive (Multiplicative.ofAdd X) =
      lieGroupExp (I := I) (c.symm X : GroupLieAlgebra I G)) :
    let O : TopologicalSpace.Opens G := ⟨(S : Set G), hS.out⟩
    let : BoundarylessManifold I S := inferInstanceAs (BoundarylessManifold I O)
    let hs : ContMDiff I I ∞ (S.subtype : S → G) := contMDiff_subtype_val (U := O)
    let d := LieGroups.homLieHom (I := I) (J := I) S.subtype hs
    let aS := a.comap d
    ∃ (eA : aS ≃ₗ[ℝ] V) (positiveS : Multiplicative V →* S),
      (∀ X : aS, d (X : GroupLieAlgebra I S) =
        (c.symm (eA X) : GroupLieAlgebra I G)) ∧
      (∀ X, (positiveS X : G) = positive X) ∧
      Function.Injective positiveS ∧
      ∀ X : V, positiveS (Multiplicative.ofAdd X) =
        lieGroupExp (I := I) (eA.symm X : GroupLieAlgebra I S) := by
  dsimp only
  let O : TopologicalSpace.Opens G := ⟨(S : Set G), hS.out⟩
  let : BoundarylessManifold I S := inferInstanceAs (BoundarylessManifold I O)
  have hs : ContMDiff I I ∞ (S.subtype : S → G) := contMDiff_subtype_val (U := O)
  let d := LieGroups.homLieHom (I := I) (J := I) S.subtype hs
  let aS := a.comap d
  obtain ⟨r, _, hr, _, _⟩ := exists_real_complex_lieEquiv_openSubgroup I S
  let F : aS →ₗ[ℝ] a := {
    toFun := fun X ↦ ⟨d (X : GroupLieAlgebra I S), X.property⟩
    map_add' := fun X Y ↦ Subtype.ext (d.map_add X Y)
    map_smul' := fun t X ↦ Subtype.ext (d.map_smul t X) }
  have hF : Function.Bijective F := by
    constructor
    · intro X Y hxy
      apply Subtype.ext
      apply r.injective
      exact (hr X).trans ((congrArg Subtype.val hxy).trans (hr Y).symm)
    · intro X
      have hx : d (r.symm (X : GroupLieAlgebra I G)) = (X : GroupLieAlgebra I G) :=
        (hr _).symm.trans (r.apply_symm_apply _)
      refine ⟨⟨r.symm (X : GroupLieAlgebra I G), ?_⟩, Subtype.ext hx⟩
      change d (r.symm (X : GroupLieAlgebra I G)) ∈ a
      rw [hx]
      exact X.property
  let eA : aS ≃ₗ[ℝ] V := (LinearEquiv.ofBijective F hF).trans c
  have heA (X : aS) : d (X : GroupLieAlgebra I S) =
      (c.symm (eA X) : GroupLieAlgebra I G) := by
    exact (congrArg (fun Y : a ↦ (Y : GroupLieAlgebra I G))
      (c.symm_apply_apply (F X))).symm
  let positiveS := positive.codRestrict S (fun X ↦ hpos ⟨X, rfl⟩)
  refine ⟨eA, positiveS, heA, fun _ ↦ rfl, ?_, ?_⟩
  · intro X Y hxy
    apply hinj
    exact congrArg (fun x : S ↦ (x : G)) hxy
  · intro X
    apply Subtype.ext
    change positive (Multiplicative.ofAdd X) =
      S.subtype (lieGroupExp (I := I) (eA.symm X : GroupLieAlgebra I S))
    have hn := lieGroupExp_naturality (I := I) (J := I) S.subtype hs
      (eA.symm X : GroupLieAlgebra I S)
    change S.subtype (lieGroupExp (I := I) (G := S) (eA.symm X : GroupLieAlgebra I S)) =
      lieGroupExp (I := I) (G := G) (d (eA.symm X : GroupLieAlgebra I S)) at hn
    rw [heA, eA.apply_symm_apply] at hn
    exact (hexp X).trans hn.symm

end Langlands.RealCoveringGroups
