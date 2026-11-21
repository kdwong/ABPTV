import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviFactorCentralIsogeny
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviRankOneRestriction
import LieGroups.HomomorphismUniqueness

/-! # Simple root homomorphisms under the Levi factor isogeny -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups LieGroups LieAlgebra
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "RP" G:arg => (S ⟶ (Grp.X G))
local notation "Chart" G:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (RP G)

local instance leviSimpleRootOver (G : Grp (Over (Spec R))) : G.X.left.Over (Spec R) :=
  ⟨G.X.hom⟩

local instance leviSimpleRootGrp (G : Grp (Over (Spec R))) : GrpObj (G.X.left.asOver (Spec R)) :=
  G.grp

local instance leviSimpleRootTopology (G : Grp (Over (Spec R))) : TopologicalSpace (RP G) :=
  realPointsTopology G.X.left

local instance leviSimpleRootSmooth (G : Grp (Over (Spec R))) [h : Smooth G.X.hom] :
    Smooth (G.X.left ↘ Spec R) := h

local instance leviSimpleRootConnected (G : Grp (Over (Spec R)))
    [h : GeometricallyConnected G.X.hom] : GeometricallyConnected (G.X.left ↘ Spec R) := h

local instance leviSimpleRootCharts (G : Grp (Over (Spec R))) [IsAffine G.X.left]
    [Smooth G.X.hom] : ChartedSpace (Fin (realPointsDimension G.X.left) → ℝ) (RP G) :=
  realPointsChartedSpace G.X.left

local instance leviSimpleRootLieGroup (G : Grp (Over (Spec R))) [IsAffine G.X.left]
    [Smooth G.X.hom] : LieGroup (Chart G) ∞ (RP G) :=
  realPoints_lieGroup G.X.left

local instance leviSimpleRootT2 (G : Grp (Over (Spec R))) [IsAffine G.X.left] :
    T2Space (RP G) := realPoints_t2Space G.X.left

local instance leviSimpleRootRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local notation "SL" => RealCoveringGroup.RealSL 2
local notation "IS" => 𝓘(ℝ, ℝ × ℝ × ℝ)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- An algebraic homomorphism whose differential intertwines the prescribed
simple root homomorphisms also intertwines their real integrations.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem realGroupHom_comp_rankOne_eq_of_differential
    (H M : Grp (Over (Spec R))) [IsAffine H.X.left] [Smooth H.X.hom]
    [IsAffine M.X.left] [Smooth M.X.hom]
    (f : H ⟶ M)
    (p : SL →* RP H) (hp : ContMDiff IS (Chart H) ∞ p)
    (q : SL →* RP M) (hq : ContMDiff IS (Chart M) ∞ q)
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent H)
    (ψ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent M)
    (hdp : ∀ X : GroupLieAlgebra IS SL,
      homLieDifferential (I := IS) (J := Chart H) p X = φ (sl2TangentLieEquiv X))
    (hdq : ∀ X : GroupLieAlgebra IS SL,
      homLieDifferential (I := IS) (J := Chart M) q X = ψ (sl2TangentLieEquiv X))
    (hd : ∀ X : SpecialLinear.sl (Fin 2) ℝ,
      homLieDifferential (I := Chart H) (J := Chart M) (realGroupHom f) (φ X) = ψ X) :
    (realGroupHom f).comp p = q := by
  let : ConnectedSpace SL :=
    sl2IwasawaHomeomorph.symm.surjective.connectedSpace sl2IwasawaHomeomorph.symm.continuous
  apply hom_eq_of_homLieDifferential_eq (I := IS) (J := Chart M)
    ((realGroupHom f).comp p) q ((realGroupHom_smooth f).comp hp) hq
  rw [homLieDifferential_comp p (realGroupHom f) hp (realGroupHom_smooth f)]
  ext X
  rw [ContinuousLinearMap.comp_apply, hdp, hd, hdq]

set_option backward.isDefEq.respectTransparency false in
/-- Intertwining the original simple rank-one maps identifies the action
of the factor differential on the corresponding Lie algebra homomorphisms.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem realGroupHom_differential_of_rankOne_comp_eq
    (H M : Grp (Over (Spec R))) [IsAffine H.X.left] [Smooth H.X.hom]
    [IsAffine M.X.left] [Smooth M.X.hom]
    (f : H ⟶ M)
    (p : SL →* RP H) (hp : ContMDiff IS (Chart H) ∞ p)
    (q : SL →* RP M)
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent H)
    (ψ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent M)
    (hdp : ∀ X : GroupLieAlgebra IS SL,
      homLieDifferential (I := IS) (J := Chart H) p X = φ (sl2TangentLieEquiv X))
    (hdq : ∀ X : GroupLieAlgebra IS SL,
      homLieDifferential (I := IS) (J := Chart M) q X = ψ (sl2TangentLieEquiv X))
    (hcomp : (realGroupHom f).comp p = q) (X : SpecialLinear.sl (Fin 2) ℝ) :
    homLieDifferential (I := Chart H) (J := Chart M) (realGroupHom f) (φ X) = ψ X := by
  have hd := homLieDifferential_comp p (realGroupHom f) hp (realGroupHom_smooth f)
  rw [hcomp] at hd
  have h := DFunLike.congr_fun hd (sl2TangentLieEquiv.symm X)
  rw [ContinuousLinearMap.comp_apply, hdp, hdq, LieEquiv.apply_symm_apply] at h
  exact h.symm

end Langlands.RealCoveringGroups

