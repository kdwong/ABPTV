import LanglandsLean.RepresentationTheory.RealCoveringGroups.ConnectedGraphCoverings
import LanglandsLean.RepresentationTheory.RealCoveringGroups.MatrixGroupLieDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecialLinearCofactorChart
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecialLinearConnected

/-! # The graph of a prescribed trace-zero matrix realization -/

noncomputable section

open Matrix LieGroups LieAlgebra
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

open scoped SpecialLinearCofactor

attribute [local instance] LieRing.ofAssociativeRing

variable {E H G J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [T2Space G] [ConnectedSpace G]
  [Fintype J] [DecidableEq J] [Nontrivial J]

local notation "M" => Matrix J J ℝ
local notation "SL" => Matrix.SpecialLinearGroup J ℝ
local notation "S" => specialLinearCofactorSpace
local notation "Iₛ" j => 𝓘(ℝ, ↥(S j))
local notation "Iₘ" => 𝓘(ℝ, M)
local notation "𝔰𝔩" => SpecialLinear.sl J ℝ

local instance typeAGraphMatrixComplete : CompleteSpace M := FiniteDimensional.complete ℝ M

local instance typeAGraphRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- In the cofactor charts, the graph of the prescribed trace-zero
matrix realization covers the source and the standard special linear
group. The source kernel is finite, and the target projection realizes
the prescribed Lie differential on matrix exponential curves.

Blueprint: unitary_shimura.type_a_original_cartan
-/
theorem exists_specialLinearMatrixGraph_of_lieEquiv
    (j : J) (d : GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ 𝔰𝔩) :
    ∃ D : GroupLieAlgebra (Iₛ j) SL ≃ₗ⁅ℝ⁆ 𝔰𝔩,
      (∀ X : GroupLieAlgebra (Iₛ j) SL, (D X : M) =
        ((show S j from X) : M) - ((show S j from X) : M).trace • Matrix.single j j 1) ∧
      let φ := (d.trans D.symm).toLieHom
      ∃ A : LieHomomorphismGraphIntegration (G := G) (H := SL) (I := I) (J := Iₛ j) φ,
        let Iₐ := 𝓘(ℝ, lieSubalgebraModelSubmodule (lieHomomorphismGraph φ))
        let p := A.sourceHom
        let F := A.targetHom
        let dp := homLieDifferential (I := Iₐ) (J := I) p
        let dF := homLieDifferential (I := Iₐ) (J := Iₛ j) F
        IsCoveringMap p ∧ Function.Surjective p ∧ p.ker ≤ Subgroup.center A.Carrier ∧ Finite p.ker ∧
        IsCoveringMap F ∧ Function.Surjective F ∧ F.ker ≤ Subgroup.center A.Carrier ∧
        (∀ X, D (dF X) = d (dp X)) ∧
        ∀ X, (F (lieGroupExp (I := Iₐ) X) : M) = NormedSpace.exp (d (dp X) : M) := by
  obtain ⟨D, hD⟩ := exists_specialLinearCofactorLieEquiv_sl j
  let : ConnectedSpace SL := connectedSpace_realSpecialLinearGroup
  let : CompleteSpace ↥(S j) := FiniteDimensional.complete ℝ _
  let : Nonempty J := ⟨j⟩
  let : NeZero (Fintype.card J) := ⟨Fintype.card_ne_zero⟩
  let : Finite ↥(Subgroup.center SL) := Finite.of_equiv _
    (Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity' (R := ℝ) j).symm.toEquiv
  let e := d.trans D.symm
  obtain ⟨A, _, _, hs, hFs, hp, hF, hz, hFz, hpair, _, _, hrel⟩ :=
    exists_connected_graph_central_coverings I (Iₛ j) e
  let Iₐ := 𝓘(ℝ, lieSubalgebraModelSubmodule (lieHomomorphismGraph e.toLieHom))
  let : CompleteSpace (lieSubalgebraModelSubmodule (lieHomomorphismGraph e.toLieHom)) :=
    FiniteDimensional.complete ℝ _
  let p := A.sourceHom
  let F := A.targetHom
  let dp := homLieDifferential (I := Iₐ) (J := I) p
  let dF := homLieDifferential (I := Iₐ) (J := Iₛ j) F
  let v (x : p.ker) : Subgroup.center SL := ⟨F x.val, by
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨z, rfl⟩ := hFs y
    simpa only [map_mul] using
      congrArg F ((Subgroup.mem_center_iff.mp (hz x.property)) z)⟩
  have hfin : Finite p.ker := Finite.of_injective v fun x y h ↦
    Subtype.ext (hpair (Prod.ext (x.property.trans y.property.symm) (congrArg Subtype.val h)))
  have hdiff (X : GroupLieAlgebra Iₐ A.Carrier) : D (dF X) = d (dp X) := by
    rw [hrel X]
    exact D.apply_symm_apply (d (dp X))
  refine ⟨D, hD, A, hp, hs, hz, hfin, hF, hFs, hFz, hdiff, ?_⟩
  let q : SL →* Mˣ := Matrix.SpecialLinearGroup.toGL
  have hq : ContMDiff (Iₛ j) Iₘ ∞ q := by
    apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    exact contMDiff_specialLinearCofactor_val j
  intro X
  change (q (F (lieGroupExp (I := Iₐ) X)) : M) = _
  rw [lieGroupExp_naturality F A.contMDiff_targetHom, lieGroupExp_naturality q hq,
    units_val_lieGroupExp]
  change NormedSpace.exp (matrixGroupLieDifferential q hq (dF X)) = _
  apply congrArg NormedSpace.exp
  rw [matrixGroupLieDifferential_apply]
  change mfderiv (Iₛ j) Iₘ (fun g : SL ↦ g.val) (1 : SL) (show S j from dF X) =
    (d (dp X) : M)
  rw [mfderiv_specialLinearCofactor_val_one_apply]
  exact (hD (dF X)).symm.trans (congrArg Subtype.val (hdiff X))

end Langlands.RealCoveringGroups
