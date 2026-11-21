import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecialLinearMatrixOrthogonality
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecialOrthogonalCayleyChart
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOriginalGraphCartan

/-! # The compact image of the real special linear graph -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme LieAlgebra LieGroups Matrix
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

section General

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
  {E H G E' H' G' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [Group G'] [TopologicalSpace G'] [ChartedSpace H' G'] [LieGroup J ∞ G']
  [BoundarylessManifold J G'] [T2Space G']

local notation "Mat" => Matrix Idx Idx ℝ
local notation "Iₘ" => 𝓘(ℝ, Mat)
local notation "𝔰𝔩" => SpecialLinear.sl Idx ℝ
local notation "SL" => Matrix.SpecialLinearGroup Idx ℝ
local notation "SO" => (Matrix.specialOrthogonalGroup Idx ℝ : Type _)

local instance typeAGraphCompactMatrixComplete : CompleteSpace Mat :=
  FiniteDimensional.complete ℝ _

local instance typeAGraphCompactRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3100000 in
/-- The matrix projection takes the inverse image of the fixed subgroup
onto the special orthogonal subgroup, for the prescribed compatible
differential and exponential lifts.

Blueprint: unitary_shimura.type_a_original_cartan
-/
theorem specialLinearGraph_image_fixed_eq_compact (j : Idx)
    (p : G →* G') (hp : ContMDiff I J ∞ p)
    (hsurj : Function.Surjective (homLieDifferential (I := I) (J := J) p))
    (f : G →* Matˣ) (hf : ContMDiff I Iₘ ∞ f)
    (F : G →* SL) (hF : ∀ x, (F x : Mat) = (f x : Mat))
    (d : GroupLieAlgebra J G' ≃ₗ⁅ℝ⁆ 𝔰𝔩)
    (hD : ∀ X, matrixGroupLieDifferential f hf X =
      (d (homLieDifferential (I := I) (J := J) p X) : Mat))
    (θ : MulAut G') (hs : ContMDiff J J ∞ θ) (hi : ContMDiff J J ∞ θ.symm)
    (hθd : ∀ X, (d (mulAutDifferential θ hs hi X) : Mat) = -(d X : Mat)ᵀ)
    (hexp : ∀ X : GroupLieAlgebra J G', ∃ x : G,
      p x = lieGroupExp (I := J) X ∧ (F x : Mat) = NormedSpace.exp (d X : Mat)) :
    F '' {x | θ (p x) = p x} = (specialLinearOrthogonalSubgroup Idx : Set _) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hdet : (f x : Mat).det = 1 := by
      rw [← hF x]
      exact (F x).property
    have hadj := specialLinearMatrixHom_conjugation_eq_adjoint p hp hsurj f hf d hD x
    have hcomm (Y : GroupLieAlgebra J G') :
        mulAutDifferential θ hs hi (lieAdjoint (I := J) (p x) Y) =
          lieAdjoint (I := J) (p x) (mulAutDifferential θ hs hi Y) := by
      change homLieDifferential (I := J) (J := J) θ.toMonoidHom
        (lieAdjoint (I := J) (p x) Y) = _
      rw [homLieDifferential_adjoint θ.toMonoidHom hs]
      change lieAdjoint (I := J) (θ (p x)) (mulAutDifferential θ hs hi Y) = _
      rw [show θ (p x) = p x from hx]
    have horth : (f x : Mat)ᵀ * (f x : Mat) = 1 := by
      apply specialLinearMatrix_transpose_mul_eq_one_of_conjugation_transpose j (f x) hdet
      intro X hX
      let Y := d.symm ⟨X, hX⟩
      have hY : (d Y : Mat) = X := congrArg Subtype.val (d.apply_symm_apply ⟨X, hX⟩)
      have h := congrArg (fun Z : GroupLieAlgebra J G' ↦ (d Z : Mat)) (hcomm Y)
      change (d (mulAutDifferential θ hs hi (lieAdjoint (I := J) (p x) Y)) : Mat) =
        (d (lieAdjoint (I := J) (p x) (mulAutDifferential θ hs hi Y)) : Mat) at h
      rw [hθd, ← hadj Y, ← hadj (mulAutDifferential θ hs hi Y), hθd, hY] at h
      simpa only [Matrix.mul_neg, Matrix.neg_mul, neg_inj] using h
    have hxSO : (F x : Mat) ∈ Matrix.specialOrthogonalGroup Idx ℝ := by
      rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
      exact ⟨by rw [hF x]; exact horth, (F x).property⟩
    exact ⟨⟨(F x : Mat), hxSO⟩, Subtype.ext rfl⟩
  · let L := (cartanFixedSubgroup θ).comap p
    let i := specialOrthogonalToSpecialLinear Idx
    let S := (L.map F).comap i
    let V := ↥(LieAlgebra.Orthogonal.so Idx ℝ).toSubmodule
    let Iₖ := 𝓘(ℝ, V)
    let : CompleteSpace V := FiniteDimensional.complete ℝ _
    let q : SO →* Matˣ := Matrix.SpecialLinearGroup.toGL.comp i
    have hq : ContMDiff Iₖ Iₘ ∞ q := by
      apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
      exact contMDiff_specialOrthogonalCayley_coe
    have hform (k : SO) : (q k : Mat)ᵀ * (1 : Mat) * (q k : Mat) = 1 := by
      rw [Matrix.mul_one]
      exact (Matrix.mem_orthogonalGroup_iff' (A := (q k : Mat))).mp
        (Matrix.mem_specialOrthogonalGroup_iff.mp k.property).1
    have hS : S = ⊤ := by
      apply subgroup_eq_top_of_lieExp_mem (I := Iₖ)
      intro Y
      rw [← lieGroupExp_eq_lieExp]
      let Z := matrixGroupLieDifferential q hq Y
      have hskew : Zᵀ = -Z := by
        have h := matrixGroupLieDifferential_mem_skewAdjoint q hq (1 : Mat) hform Y
        rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] at h
        change Zᵀ * 1 = 1 * -Z at h
        simpa only [Matrix.mul_one, Matrix.one_mul] using h
      have htrace : Z.trace = 0 := by
        have ht := congrArg Matrix.trace hskew
        rw [Matrix.trace_transpose, Matrix.trace_neg] at ht
        linarith
      let Z₀ : 𝔰𝔩 := ⟨Z, htrace⟩
      let X := d.symm Z₀
      have hdX : d X = Z₀ := d.apply_symm_apply Z₀
      have hX : mulAutDifferential θ hs hi X = X := by
        apply d.injective
        apply Subtype.ext
        change (d (mulAutDifferential θ hs hi X) : Mat) = (d X : Mat)
        rw [hθd, hdX]
        change -Zᵀ = Z
        rw [hskew, neg_neg]
      obtain ⟨x, hx, hFx⟩ := hexp X
      have hxL : x ∈ L := by
        change θ (p x) = p x
        rw [hx]
        change θ.toMonoidHom (lieGroupExp (I := J) X) = _
        rw [lieGroupExp_naturality θ.toMonoidHom hs]
        exact congrArg (lieGroupExp (I := J)) hX
      have hY : (i (lieGroupExp (I := Iₖ) Y) : Mat) = NormedSpace.exp Z := by
        change (q (lieGroupExp (I := Iₖ) Y) : Mat) = _
        rw [lieGroupExp_naturality q hq, units_val_lieGroupExp]
        rfl
      change i (lieGroupExp (I := Iₖ) Y) ∈ L.map F
      exact ⟨x, hxL, Subtype.ext ((hFx.trans (congrArg (fun U : 𝔰𝔩 ↦
        NormedSpace.exp (U : Mat)) hdX)).trans hY.symm)⟩
    rintro _ ⟨k, rfl⟩
    have hk : k ∈ S := hS.symm ▸ Subgroup.mem_top k
    exact hk

end General

section OriginalGroup

open scoped SpecialLinearCofactor

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup originalRealLieSimplicityT2
  originalRealLieSimplicityRegularity originalRealLieSimplicityAlgClosure
  openSubgroupChartedSpace openSubgroupLieGroup

local notation "R" => CommRingCat.of ℝ
local notation "Sℝ" => specOver ℝ ℝ
local notation "E" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Iₐ" G:arg => 𝓘(ℝ, E G)

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]

local notation "𝔤" => GroupLieAlgebra (Iₐ G) (Sℝ ⟶ G.X)

local instance typeAOriginalCompactImageTopologicalGroup : IsTopologicalGroup (Sℝ ⟶ G.X) :=
  topologicalGroup_of_lieGroup (Iₐ G) ∞

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6500000 in
/-- The image above the fixed subgroup of the original Cartan
involution is the standard special orthogonal subgroup.

Blueprint: unitary_shimura.type_a_original_cartan
-/
theorem typeAOriginalSpecialLinearGraph_image_fixed_eq_compact
    (n : ℕ) (θ : MulAut (Sℝ ⟶ G.X))
    (hs : ContMDiff (Iₐ G) (Iₐ G) ∞ θ) (hi : ContMDiff (Iₐ G) (Iₐ G) ∞ θ.symm) :
    let Idx := Fin (n + 2)
    let j : Idx := 0
    let Mat := Matrix Idx Idx ℝ
    let SL := Matrix.SpecialLinearGroup Idx ℝ
    let Vₛ := ↥(specialLinearCofactorSpace j)
    let Iₛ := 𝓘(ℝ, Vₛ)
    let L := SpecialLinear.sl Idx ℝ
    let C := Subgroup.connectedComponentOfOne (Sℝ ⟶ G.X)
    let : LocallyConnectedSpace (Sℝ ⟶ G.X) := ChartedSpace.locallyConnectedSpace (E G) _
    let : Fact (IsOpen (C : Set (Sℝ ⟶ G.X))) := ⟨isOpen_connectedComponent⟩
    let di := homLieDifferential (I := Iₐ G) (J := Iₐ G) C.subtype
    ∀ (d : 𝔤 ≃ₗ⁅ℝ⁆ L) (e : GroupLieAlgebra (Iₐ G) C ≃ₗ⁅ℝ⁆ L)
      (D : GroupLieAlgebra Iₛ SL ≃ₗ⁅ℝ⁆ L),
      (∀ X, (d (mulAutDifferential θ hs hi X) : Mat) = -(d X : Mat)ᵀ) →
      (∀ X : GroupLieAlgebra Iₛ SL, (D X : Mat) =
        ((show Vₛ from X) : Mat) - ((show Vₛ from X) : Mat).trace • Matrix.single j j 1) →
      let φ := (e.trans D.symm).toLieHom
      ∀ A : LieHomomorphismGraphIntegration (G := C) (H := SL) (I := Iₐ G) (J := Iₛ) φ,
        let Iₑ := 𝓘(ℝ, lieSubalgebraModelSubmodule (lieHomomorphismGraph φ))
        let p := A.sourceHom
        let F := A.targetHom
        let dp := homLieDifferential (I := Iₑ) (J := Iₐ G) p
        let dF := homLieDifferential (I := Iₑ) (J := Iₛ) F
        (∀ X, D (dF X) = d (di (dp X))) →
        (∀ X : 𝔤, ∃ Y : GroupLieAlgebra Iₑ A.Carrier,
          di (dp Y) = X ∧ ∀ t : ℝ,
            (p (lieGroupExp (I := Iₑ) (t • Y))).val = lieGroupExp (I := Iₐ G) (t • X) ∧
            (F (lieGroupExp (I := Iₑ) (t • Y)) : Mat) = NormedSpace.exp (t • (d X : Mat))) →
        F '' {x | θ (p x).val = (p x).val} = (specialLinearOrthogonalSubgroup Idx : Set _) := by
  intro Idx j Mat SL Vₛ Iₛ L C _ _ di d e D hθd hD φ A Iₑ p F dp dF hrel hExp
  let : CompleteSpace (E G) := FiniteDimensional.complete ℝ _
  let : CompleteSpace Mat := FiniteDimensional.complete ℝ _
  let : CompleteSpace Vₛ := FiniteDimensional.complete ℝ _
  let : CompleteSpace (lieSubalgebraModelSubmodule (lieHomomorphismGraph φ)) :=
    FiniteDimensional.complete ℝ _
  let : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out⟩
  let O : TopologicalSpace.Opens (Sℝ ⟶ G.X) := ⟨(C : Set _), isOpen_connectedComponent⟩
  have hC : IsLocalDiffeomorph (Iₐ G) (Iₐ G) ∞ (C.subtype : C → (Sℝ ⟶ G.X)) :=
    TauCeti.isLocalDiffeomorph_subtype_val (U := O)
  let p₀ := C.subtype.comp p
  have hp₀ : ContMDiff Iₑ (Iₐ G) ∞ p₀ := hC.contMDiff.comp A.contMDiff_sourceHom
  have hdp (X : GroupLieAlgebra Iₑ A.Carrier) :
      homLieDifferential (I := Iₑ) (J := Iₐ G) p₀ X = di (dp X) := by
    rw [homLieDifferential_comp p C.subtype A.contMDiff_sourceHom hC.contMDiff]
    rfl
  have hsurj : Function.Surjective (homLieDifferential (I := Iₑ) (J := Iₐ G) p₀) := by
    intro X
    obtain ⟨Y, hY, _⟩ := hExp X
    exact ⟨Y, (hdp Y).trans hY⟩
  let Iₘ := 𝓘(ℝ, Mat)
  let q : SL →* Matˣ := Matrix.SpecialLinearGroup.toGL
  have hq : ContMDiff Iₛ Iₘ ∞ q := by
    apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    exact contMDiff_specialLinearCofactor_val j
  have hM (X : GroupLieAlgebra Iₛ SL) :
      matrixGroupLieDifferential q hq X = (D X : Mat) := by
    rw [matrixGroupLieDifferential_apply]
    change mfderiv Iₛ Iₘ (fun g : SL ↦ g.val) (1 : SL) (show Vₛ from X) = _
    rw [mfderiv_specialLinearCofactor_val_one_apply, hD]
  let f := q.comp F
  have hf : ContMDiff Iₑ Iₘ ∞ f := hq.comp A.contMDiff_targetHom
  have hd (X : GroupLieAlgebra Iₑ A.Carrier) :
      matrixGroupLieDifferential f hf X =
        (d (homLieDifferential (I := Iₑ) (J := Iₐ G) p₀ X) : Mat) := by
    change unitsLieAlgebraEquiv (homLieDifferential (I := Iₑ) (J := Iₘ) (q.comp F) X) = _
    rw [homLieDifferential_comp F q A.contMDiff_targetHom hq]
    change matrixGroupLieDifferential q hq (dF X) = _
    rw [hM, hrel, hdp]
  apply specialLinearGraph_image_fixed_eq_compact j p₀ hp₀ hsurj f hf F
    (fun _ ↦ rfl) d hd θ hs hi hθd
  intro X
  obtain ⟨Y, _, hY⟩ := hExp X
  refine ⟨lieGroupExp (I := Iₑ) Y, ?_⟩
  change (p (lieGroupExp (I := Iₑ) Y)).val = lieGroupExp (I := Iₐ G) X ∧
    (F (lieGroupExp (I := Iₑ) Y) : Mat) = NormedSpace.exp (d X : Mat)
  simpa only [one_smul] using hY 1

end OriginalGroup

end Langlands.RealCoveringGroups
