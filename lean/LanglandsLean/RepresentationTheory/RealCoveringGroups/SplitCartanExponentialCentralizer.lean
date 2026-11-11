import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecializationKernelLieAlgebra
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicImaginaryCentralizer

/-!
# The differential of a split torus exponential centralizer

The algebraic time-one centralizer has the same original real points as
the centralizer of the entire exponential line. Its differential image
is the kernel of the original adjoint action, without a Killing form.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Opposite TauCeti
open LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] kernelOver kernelGrpObj kernelTopology kernelSmooth kernelCharts
  kernelLieGroup kernelT2 kernelMinSmoothness kernelFiniteDimensional

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)
local notation "Tangent" Q:arg => GroupLieAlgebra (Chart Q) (pt ⟶ Grp.X Q)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- The inclusion differential of the actual algebraic centralizer of a
split torus exponential has image the kernel of the original adjoint
action of its tangent generator.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem algebraicCentralizer_exp_realDifferential_range_eq_ker_toEnd
    {A G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    [IsAffine A.X.left] [Smooth A.X.hom]
    (j : A ⟶ G) (hA : IsSplitTorus ℝ A) (H : Tangent G)
    (hH : H ∈ (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
      (show (pt ⟶ A.X) →* (pt ⟶ G.X) from
        ((yonedaGrp.map j).app (op pt)).hom)).toLinearMap.range)
    (L : Subobject G)
    [IsAffine (L : Grp (Over S)).X.left] [Smooth (L : Grp (Over S)).X.hom]
    (hL : L = algebraicRealPointCentralizer G (lieGroupExp (I := Chart G) H)) :
    (LieGroups.homLieDifferential (I := Chart (L : Grp (Over S))) (J := Chart G)
      (show (pt ⟶ (L : Grp (Over S)).X) →* (pt ⟶ G.X) from
        ((yonedaGrp.map L.arrow).app (op pt)).hom)).toLinearMap.range =
      (toEnd ℝ (Tangent G) (Tangent G) H).ker := by
  let C := (L : Grp (Over S))
  let i : (pt ⟶ C.X) →* (pt ⟶ G.X) := ((yonedaGrp.map L.arrow).app (op pt)).hom
  let k := L.arrow.hom.hom.left
  let : k.IsOver S := ⟨L.arrow.hom.hom.w⟩
  let : IsMonHom (k.asOver S) := by
    change IsMonHom L.arrow.hom.hom
    infer_instance
  have hi : ContMDiff (Chart C) (Chart G) ∞ i := contMDiff_realPointsMap C.X.left k
  obtain ⟨n, ρ₀, hρi, hρc⟩ := exists_faithful_continuous_matrixRepresentation G.X.left
  let M := Matrix (Fin n) (Fin n) ℝ
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  let ρ : (pt ⟶ G.X) →* Mˣ := ρ₀
  have hρ : ContMDiff (Chart G) 𝓘(ℝ, M) ∞ ρ :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom ρ hρc
  have hpts : subgroupSchemePoints G L pt =
      Subgroup.centralizer (Set.range fun t : ℝ ↦ lieGroupExp (I := Chart G) (t • H)) := by
    rw [hL]
    exact subgroupSchemePoints_algebraicCentralizer_exp_of_splitTorus j hA H hH
  have hrange : i.range ≤
      Subgroup.centralizer (Set.range fun t : ℝ ↦ lieGroupExp (I := Chart G) (t • H)) := by
    rintro _ ⟨y, rfl⟩
    rw [← hpts]
    exact (mem_subgroupSchemePoints_iff G L pt _).mpr ⟨y, rfl⟩
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    have hv := LieGroups.subgroupTangentSet_mono (I := Chart G) hrange
      (LieGroups.homLieDifferential_mem_subgroupTangentSet_range i hi v)
    rw [subgroupTangentSet_centralizer_exp_line ρ hρ hρi H] at hv
    exact hv
  · intro X hX
    have hbr : ⁅H, X⁆ = 0 := hX
    let z := lieGroupExp (I := Chart G) H
    have hz : z ∈ Subgroup.centralizer
        (Set.range fun t : ℝ ↦ lieGroupExp (I := Chart G) (t • X)) := by
      rw [Subgroup.mem_centralizer_iff]
      rintro _ ⟨t, rfl⟩
      have hc := commute_lieGroupExp_of_lie_eq_zero_of_faithful ρ hρ hρi H (t • X)
        (by rw [lie_smul, hbr, smul_zero])
      exact hc.eq.symm
    have hfix := (mem_centralizer_exp_line_iff (I := Chart G) X z).mp hz
    let c : G ⟶ G := (conjugationIsoByRealPoint G.X.left z).hom
    change L = equalizerSubobject c (𝟙 G) at hL
    subst L
    apply (mem_equalizer_realDifferential_range_iff c (𝟙 G) X).mpr
    have hc : (show (pt ⟶ G.X) →* (pt ⟶ G.X) from
        ((yonedaGrp.map c).app (op pt)).hom) = (MulAut.conj z).toMonoidHom := by
      apply MonoidHom.ext
      exact realPoint_comp_conjugationByRealPoint G.X.left z
    have hid : (show (pt ⟶ G.X) →* (pt ⟶ G.X) from
        ((yonedaGrp.map (𝟙 G)).app (op pt)).hom) = MonoidHom.id _ := by
      apply MonoidHom.ext
      intro x
      change x ≫ 𝟙 G.X = x
      exact Category.comp_id _
    change (LieGroups.homLieDifferential (I := Chart G) (J := Chart G)
      (show (pt ⟶ G.X) →* (pt ⟶ G.X) from
        ((yonedaGrp.map c).app (op pt)).hom)) X =
      (LieGroups.homLieDifferential (I := Chart G) (J := Chart G)
        (show (pt ⟶ G.X) →* (pt ⟶ G.X) from
          ((yonedaGrp.map (𝟙 G)).app (op pt)).hom)) X
    rw [hc, hid]
    change LieGroups.lieAdjoint (I := Chart G) z X =
      mfderiv (Chart G) (Chart G) (id : (pt ⟶ G.X) → (pt ⟶ G.X)) 1 X
    rw [mfderiv_id]
    exact hfix

end Langlands.RealCoveringGroups
