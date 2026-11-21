import LanglandsLean.AlgebraicGeometry.RealPointsProduct
import LanglandsLean.AlgebraicGroups.ReductiveGroups.EtaleCentralIsogeny
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealSubgroupClosure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicAdjointWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicAdjointDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicHomEtale
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupHomSmooth
import LieGroups.GraphIntegration
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The algebraic closure of the connected Lie graph -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite
open CategoryTheory.CartesianMonoidalCategory
open Langlands.AlgebraicGeometry LieGroups
open scoped CategoryTheory.MonObj MonoidalCategory ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "RP" G:arg => (S ⟶ (Grp.X G))
local notation "Chart" G:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (RP G)

local instance graphClosureOver (G : Grp (Over (Spec R))) : G.X.left.Over (Spec R) :=
  ⟨G.X.hom⟩

local instance graphClosureGrp (G : Grp (Over (Spec R))) : GrpObj (G.X.left.asOver (Spec R)) :=
  G.grp

local instance graphClosureTopology (G : Grp (Over (Spec R))) : TopologicalSpace (RP G) :=
  realPointsTopology G.X.left

local instance graphClosureSmooth (G : Grp (Over (Spec R))) [h : Smooth G.X.hom] :
    Smooth (G.X.left ↘ Spec R) := h

local instance graphClosureCharts (G : Grp (Over (Spec R))) [IsAffine G.X.left]
    [Smooth G.X.hom] : ChartedSpace (Fin (realPointsDimension G.X.left) → ℝ) (RP G) :=
  realPointsChartedSpace G.X.left

local instance graphClosureLieGroup (G : Grp (Over (Spec R))) [IsAffine G.X.left]
    [Smooth G.X.hom] : LieGroup (Chart G) ∞ (RP G) :=
  realPoints_lieGroup G.X.left

local instance graphClosureRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- The connected Lie graph has a smooth geometrically connected Zariski
closure in the original algebraic product. At every real point of the
closure its two adjoint actions are intertwined by the Lie isomorphism.

Blueprint: unitary_shimura.algebraic_adjoint_graph
-/
theorem exists_algebraicAdjointGraphClosure (G H : Grp (Over (Spec R)))
    [IsAffine G.X.left] [IsAffine H.X.left] [Smooth G.X.hom] [Smooth H.X.hom]
    (e : Tangent G ≃ₗ⁅ℝ⁆ Tangent H)
    (A : LieHomomorphismGraphIntegration e.toLieHom) :
    ∃ (Q : Grp (Over (Spec R))) (i : Q ⟶ G ⊗ H), IsClosedImmersion i.hom.hom.left ∧
      IsAffine Q.X.left ∧ Smooth Q.X.hom ∧ GeometricallyConnected Q.X.hom ∧
      (∃ j : A.Carrier →* RP Q, Continuous j ∧
        ∀ z, j z ≫ i.hom.hom = lift (A.sourceHom z) (A.targetHom z)) ∧
      ∀ (q : RP Q) (X : Tangent G),
        e (lieAdjoint (I := Chart G) (q ≫ (i ≫ fst G H).hom.hom) X) =
          lieAdjoint (I := Chart H) (q ≫ (i ≫ snd G H).hom.hom) (e X) := by
  let P := G ⊗ H
  let f : P.X ⟶ G.X := (fst G H).hom.hom
  let g : P.X ⟶ H.X := (snd G H).hom.hom
  have hP : IsPullback f.left g.left G.X.hom H.X.hom := by
    change IsPullback (Limits.pullback.fst G.X.hom H.X.hom)
      (Limits.pullback.snd G.X.hom H.X.hom) G.X.hom H.X.hom
    exact IsPullback.of_hasPullback _ _
  let : IsAffineHom G.X.hom := isAffineHom_of_isAffine _
  let : IsAffineHom H.X.hom := isAffineHom_of_isAffine _
  let : IsAffine P.X.left := IsAffine.of_isPullback hP
  let : LocallyOfFiniteType P.X.hom := by
    change LocallyOfFiniteType (Limits.pullback.fst G.X.hom H.X.hom ≫ G.X.hom)
    infer_instance
  let d : A.Carrier →* RP P :=
    { toFun := fun z ↦ lift (A.sourceHom z) (A.targetHom z)
      map_one' := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [lift_fst, MonObj.one_comp, map_one]
        · rw [lift_snd, MonObj.one_comp, map_one]
      map_mul' := by
        intro x y
        apply CartesianMonoidalCategory.hom_ext
        · rw [lift_fst, MonObj.mul_comp, lift_fst, lift_fst, map_mul]
        · rw [lift_snd, MonObj.mul_comp, lift_snd, lift_snd, map_mul] }
  have hdf (z : A.Carrier) : d z ≫ f = A.sourceHom z := lift_fst _ _
  have hdg (z : A.Carrier) : d z ≫ g = A.targetHom z := lift_snd _ _
  have hd : Continuous d := by
    have hdf' := A.contMDiff_sourceHom.continuous
    have hdg' := A.contMDiff_targetHom.continuous
    have hp := (continuous_realPoints_iff_of_isPullback (P := P.X.left)
      (G := G.X.left) (H := H.X.left) f g hP d).mpr
    exact hp ⟨by simpa only [hdf] using hdf', by simpa only [hdg] using hdg'⟩
  let L := d.range
  have hL : IsPreconnected (L : Set (RP P)) := isPreconnected_range hd
  obtain ⟨Q, i, hi, hQa, hQs, hQc, hfac, hvan⟩ := exists_realSubgroupClosure P L hL
  let _ := hi
  obtain ⟨j, hj, hj'⟩ := exists_continuous_hom_factor_realPoints_closedImmersion i d hd
    (fun z ↦ hfac ⟨d z, ⟨z, rfl⟩⟩)
  refine ⟨Q, i, hi, hQa, hQs, hQc, ⟨j, hj, hj'⟩, ?_⟩
  intro q X
  simp only [Grp.comp_hom_hom, ← Category.assoc]
  change e (lieAdjoint (I := Chart G) ((q ≫ i.hom.hom) ≫ f) X) =
    lieAdjoint (I := Chart H) ((q ≫ i.hom.hom) ≫ g) (e X)
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro ℓ
  let : IsAffineHom (G.X.left ↘ Spec R) := ‹IsAffineHom G.X.hom›
  let : IsAffineHom (H.X.left ↘ Spec R) := ‹IsAffineHom H.X.hom›
  let : LocallyOfFiniteType (G.X.left ↘ Spec R) := inferInstanceAs (LocallyOfFiniteType G.X.hom)
  let : LocallyOfFiniteType (H.X.left ↘ Spec R) := inferInstanceAs (LocallyOfFiniteType H.X.hom)
  obtain ⟨a, ha⟩ := exists_evaluation_lieAdjoint_coefficient G.X.left X
    (ℓ.comp e.toLinearMap)
  obtain ⟨b, hb⟩ := exists_evaluation_lieAdjoint_coefficient H.X.left (e X) ℓ
  let c := f.left.appTop a - g.left.appTop b
  have hc (p : RP P) : realPointsEvaluation P.X.left p c =
      ℓ (e (lieAdjoint (I := Chart G) (p ≫ f) X) -
        lieAdjoint (I := Chart H) (p ≫ g) (e X)) := by
    have h₁ := realPointsEvaluation_postcomp (G := P.X.left) (H := G.X.left) f p a
    have h₂ := realPointsEvaluation_postcomp (G := P.X.left) (H := H.X.left) g p b
    have hsub : realPointsEvaluation P.X.left p c =
        realPointsEvaluation P.X.left p (f.left.appTop a) -
          realPointsEvaluation P.X.left p (g.left.appTop b) :=
      map_sub ((Scheme.ΓSpecIso R).hom.hom.comp p.left.appTop.hom) _ _
    exact hsub.trans ((congrArg₂ (· - ·) (h₁.symm.trans (ha (p ≫ f)))
      (h₂.symm.trans (hb (p ≫ g)))).trans (map_sub ℓ _ _).symm)
  let IA := 𝓘(ℝ, lieSubalgebraModelSubmodule (lieHomomorphismGraph e.toLieHom))
  have hgraph (z : A.Carrier) (Y : Tangent G) :
      e (lieAdjoint (I := Chart G) (A.sourceHom z) Y) =
        lieAdjoint (I := Chart H) (A.targetHom z) (e Y) := by
    obtain ⟨Z, rfl⟩ := A.sourceDifferential_bijective.surjective Y
    rw [← homLieDifferential_adjoint A.sourceHom A.contMDiff_sourceHom]
    change e.toLieHom (homLieDifferential (I := IA) (J := Chart G) A.sourceHom
      (lieAdjoint (I := IA) z Z)) =
      lieAdjoint (I := Chart H) (A.targetHom z)
        (e.toLieHom (homLieDifferential (I := IA) (J := Chart G) A.sourceHom Z))
    rw [← A.differential_relation (lieAdjoint (I := IA) z Z),
      ← A.differential_relation Z,
      homLieDifferential_adjoint A.targetHom A.contMDiff_targetHom]
  have hc0 : i.hom.hom.left.appTop c = 0 := (hvan c).mpr (by
    rintro ⟨p, z, rfl⟩
    rw [hc, hdf, hdg, hgraph, sub_self, map_zero])
  have hev : realPointsEvaluation P.X.left (q ≫ i.hom.hom) c = 0 := by
    have heq := realPointsEvaluation_postcomp (G := Q.X.left) (H := P.X.left) i.hom.hom q c
    exact heq.trans ((congrArg (realPointsEvaluation Q.X.left q) hc0).trans
      (map_zero ((Scheme.ΓSpecIso R).hom.hom.comp q.left.appTop.hom)))
  exact (hc (q ≫ i.hom.hom)).symm.trans hev

private def algebraicGraphPointHom {Q G : Grp (Over (Spec R))} (f : Q ⟶ G) :
    RP Q →* RP G :=
  ((yonedaGrp.map f).app (op S)).hom

private theorem contMDiff_algebraicGraphPointHom {Q G : Grp (Over (Spec R))}
    [IsAffine Q.X.left] [IsAffine G.X.left] [Smooth Q.X.hom] [Smooth G.X.hom]
    (f : Q ⟶ G) : ContMDiff (Chart Q) (Chart G) ∞ (algebraicGraphPointHom f) := by
  let g := f.hom.hom.left
  let : g.IsOver (Spec R) := ⟨Over.w f.hom.hom⟩
  let : IsMonHom (g.asOver (Spec R)) := by
    change IsMonHom f.hom.hom
    infer_instance
  exact contMDiff_realPointsMap Q.X.left g

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- The algebraic Lie graph of an isomorphism with centerless target has
bijective identity differentials for both original algebraic projections.

Blueprint: unitary_shimura.algebraic_adjoint_graph
-/
theorem exists_algebraicGraphClosure_bijective_differentials (G H : Grp (Over (Spec R)))
    [IsAffine G.X.left] [IsAffine H.X.left] [Smooth G.X.hom] [Smooth H.X.hom]
    (e : Tangent G ≃ₗ⁅ℝ⁆ Tangent H) (hcen : LieAlgebra.center ℝ (Tangent H) = ⊥) :
    ∃ (Q : Grp (Over (Spec R))) (i : Q ⟶ G ⊗ H) (hQa : IsAffine Q.X.left)
      (hQs : Smooth Q.X.hom),
      IsClosedImmersion i.hom.hom.left ∧ GeometricallyConnected Q.X.hom ∧
      let _ := hQa
      let _ := hQs
      let p₁ : RP Q →* RP G := ((yonedaGrp.map (i ≫ fst G H)).app (op S)).hom
      let p₂ : RP Q →* RP H := ((yonedaGrp.map (i ≫ snd G H)).app (op S)).hom
      let d₁ := homLieDifferential (I := Chart Q) (J := Chart G) p₁
      let d₂ := homLieDifferential (I := Chart Q) (J := Chart H) p₂
      Function.Bijective d₁ ∧ Function.Bijective d₂ ∧ ∀ X, d₂ X = e (d₁ X) := by
  let : T2Space (RP G) := realPoints_t2Space G.X.left
  let : T2Space (RP H) := realPoints_t2Space H.X.left
  obtain ⟨A⟩ := nonempty_lieHomomorphismGraphIntegration e.toLieHom
  obtain ⟨Q, i, hi, hQa, hQs, hQc, ⟨j, hj, hj'⟩, hAd⟩ :=
    exists_algebraicAdjointGraphClosure G H e A
  refine ⟨Q, i, hQa, hQs, hi, hQc, ?_⟩
  let _ := hQa
  let _ := hQs
  let : T2Space (RP Q) := realPoints_t2Space Q.X.left
  let p₁ := algebraicGraphPointHom (i ≫ fst G H)
  let p₂ := algebraicGraphPointHom (i ≫ snd G H)
  let d₁ := homLieDifferential (I := Chart Q) (J := Chart G) p₁
  let d₂ := homLieDifferential (I := Chart Q) (J := Chart H) p₂
  change Function.Bijective d₁ ∧ Function.Bijective d₂ ∧ ∀ X, d₂ X = e (d₁ X)
  have hp₁ := contMDiff_algebraicGraphPointHom (i ≫ fst G H)
  have hp₂ := contMDiff_algebraicGraphPointHom (i ≫ snd G H)
  let : IsAffineHom (G.X.left ↘ Spec R) := isAffineHom_of_isAffine _
  let : IsAffineHom (H.X.left ↘ Spec R) := isAffineHom_of_isAffine _
  let : IsAffineHom (Q.X.left ↘ Spec R) := isAffineHom_of_isAffine _
  have hrel (X : Tangent Q) : d₂ X = e (d₁ X) :=
    homLieDifferential_eq_of_realAdjoint_intertwining G.X.left Q.X.left H.X.left
      p₁ p₂ hp₁ hp₂ e hcen hAd X
  let IA := 𝓘(ℝ, lieSubalgebraModelSubmodule (lieHomomorphismGraph e.toLieHom))
  have hjs : ContMDiff IA (Chart Q) ∞ j :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom j hj
  have hj₁ : p₁.comp j = A.sourceHom := by
    apply MonoidHom.ext
    intro x
    change j x ≫ (i ≫ fst G H).hom.hom = _
    rw [Grp.comp_hom_hom, ← Category.assoc, hj']
    exact lift_fst _ _
  have hsurj : Function.Surjective d₁ := by
    intro X
    obtain ⟨Y, hY⟩ := A.sourceDifferential_bijective.surjective X
    refine ⟨homLieDifferential (I := IA) (J := Chart Q) j Y, ?_⟩
    rw [← ContinuousLinearMap.comp_apply, ← homLieDifferential_comp j p₁ hjs hp₁, hj₁]
    exact hY
  let p := p₁.prod p₂
  let J := (Chart G).prod (Chart H)
  have hp : ContMDiff (Chart Q) J ∞ p := hp₁.prodMk hp₂
  let _ := hi
  let : Mono i.hom.hom := Over.mono_of_mono_left i.hom.hom
  have hpi : Function.Injective p := by
    intro x y hxy
    apply (cancel_mono i.hom.hom).mp
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc]
      exact congrArg Prod.fst hxy
    · rw [Category.assoc, Category.assoc]
      exact congrArg Prod.snd hxy
  let : Finite p.ker := by
    rw [p.ker_eq_bot_iff.mpr hpi]
    infer_instance
  let D := homLieDifferential (I := Chart Q) (J := J) p
  have hDi : Function.Injective D := injective_mfderiv_of_finite_ker p hp
  have hd₁ (X : Tangent Q) : d₁ X = (D X).1 := by
    change homLieDifferential (I := Chart Q) (J := Chart G)
      ((MonoidHom.fst (RP G) (RP H)).comp p) X = _
    rw [homLieDifferential_comp p (MonoidHom.fst (RP G) (RP H)) hp contMDiff_fst]
    exact productSourceLieHom_apply (I := Chart G) (J := Chart H) (D X)
  have hd₂ (X : Tangent Q) : d₂ X = (D X).2 := by
    change homLieDifferential (I := Chart Q) (J := Chart H)
      ((MonoidHom.snd (RP G) (RP H)).comp p) X = _
    rw [homLieDifferential_comp p (MonoidHom.snd (RP G) (RP H)) hp contMDiff_snd]
    exact productTargetLieHom_apply (I := Chart G) (J := Chart H) (D X)
  have hinj : Function.Injective d₁ := by
    intro X Y hXY
    apply hDi
    apply Prod.ext
    · exact (hd₁ X).symm.trans (hXY.trans (hd₁ Y))
    · exact (hd₂ X).symm.trans
        ((hrel X).trans ((congrArg e hXY).trans ((hrel Y).symm.trans (hd₂ Y))))
  refine ⟨⟨hinj, hsurj⟩, ?_, hrel⟩
  have heq : (d₂ : Tangent Q → Tangent H) = e ∘ d₁ := funext hrel
  rw [heq]
  exact e.bijective.comp ⟨hinj, hsurj⟩

set_option backward.isDefEq.respectTransparency false in
private theorem etale_of_bijective_algebraicGraphPointDifferential {Q G : Grp (Over (Spec R))}
    [IsAffine Q.X.left] [IsAffine G.X.left] [Smooth Q.X.hom] [Smooth G.X.hom]
    (f : Q ⟶ G)
    (hf : Function.Bijective (homLieDifferential (I := Chart Q) (J := Chart G)
      (algebraicGraphPointHom f))) : Etale f.hom.hom.left := by
  let g := f.hom.hom.left
  let : g.IsOver (Spec R) := ⟨Over.w f.hom.hom⟩
  let : IsMonHom (g.asOver (Spec R)) := by
    change IsMonHom f.hom.hom
    infer_instance
  exact etale_of_bijective_mfderiv_realPointsMap_one g hf

set_option backward.isDefEq.respectTransparency false in
/-- The projections of the algebraic Lie graph onto the original smooth
affine groups are étale.

Blueprint: unitary_shimura.algebraic_adjoint_graph
-/
theorem exists_algebraicGraphClosure_etale_projections (G H : Grp (Over (Spec R)))
    [IsAffine G.X.left] [IsAffine H.X.left] [Smooth G.X.hom] [Smooth H.X.hom]
    (e : Tangent G ≃ₗ⁅ℝ⁆ Tangent H) (hcen : LieAlgebra.center ℝ (Tangent H) = ⊥) :
    ∃ (Q : Grp (Over (Spec R))) (i : Q ⟶ G ⊗ H),
      IsAffine Q.X.left ∧ Smooth Q.X.hom ∧
      IsClosedImmersion i.hom.hom.left ∧ GeometricallyConnected Q.X.hom ∧
      Etale (i ≫ fst G H).hom.hom.left ∧ Etale (i ≫ snd G H).hom.hom.left := by
  obtain ⟨Q, i, hQa, hQs, hi, hQc, h₁, h₂, _⟩ :=
    exists_algebraicGraphClosure_bijective_differentials G H e hcen
  let _ := hQa
  let _ := hQs
  exact ⟨Q, i, hQa, hQs, hi, hQc,
    etale_of_bijective_algebraicGraphPointDifferential (i ≫ fst G H) h₁,
    etale_of_bijective_algebraicGraphPointDifferential (i ≫ snd G H) h₂⟩

section CentralIsogenies

open Langlands.ReductiveGroups

local instance graphClosureConnected (Q : Grp (Over (Spec R)))
    [h : GeometricallyConnected Q.X.hom] :
    GeometricallyConnected (Q.X.left ↘ Spec R) := h

local instance graphClosureAlgebraicGroup (Q : Grp (Over (Spec R)))
    [IsAffine Q.X.left] [Smooth Q.X.hom] : IsAlgebraicGroup Q.X.left (Spec R) := by
  let : IsAffineHom (Q.X.left ↘ Spec R) := isAffineHom_of_isAffine _
  infer_instance

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- A Lie algebra isomorphism with centerless target is the differential of
an étale central isogeny when the source is algebraically simply connected
and both groups are geometrically connected.

Blueprint: unitary_shimura.algebraic_adjoint_graph
-/
theorem exists_etale_centralIsogeny_with_tangentLieEquiv (G H : Grp (Over (Spec R)))
    [IsAffine G.X.left] [IsAffine H.X.left] [Smooth G.X.hom] [Smooth H.X.hom]
    [GeometricallyConnected G.X.hom] [GeometricallyConnected H.X.hom]
    (hG : IsAlgebraicallySimplyConnected ℝ G.X.left)
    (e : Tangent G ≃ₗ⁅ℝ⁆ Tangent H) (hcen : LieAlgebra.center ℝ (Tangent H) = ⊥) :
    ∃ f : G ⟶ H,
      letI : f.hom.hom.left.IsOver (Spec R) := ⟨Over.w f.hom.hom⟩
      letI : IsMonHom (f.hom.hom.left.asOver (Spec R)) :=
        inferInstanceAs (IsMonHom f.hom.hom)
      Etale f.hom.hom.left ∧ IsCentralIsogeny («S» := Spec R) f.hom.hom.left ∧
        ∀ X : Tangent G,
          homLieDifferential (I := Chart G) (J := Chart H) (realGroupHom f) X = e X := by
  obtain ⟨Q, i, hQa, hQs, _, hQc, hp₁, hp₂, hrel⟩ :=
    exists_algebraicGraphClosure_bijective_differentials G H e hcen
  let _ := hQa
  let _ := hQs
  let _ := hQc
  let p := i ≫ fst G H
  let q := i ≫ snd G H
  have h₁ := etale_of_bijective_algebraicGraphPointDifferential p hp₁
  have h₂ := etale_of_bijective_algebraicGraphPointDifferential q hp₂
  let g := p.hom.hom.left
  let : g.IsOver (Spec R) := ⟨Over.w p.hom.hom⟩
  let : IsMonHom (g.asOver (Spec R)) := inferInstanceAs (IsMonHom p.hom.hom)
  let : Etale g := h₁
  have hc := isCentralIsogeny_of_etale (k := ℝ) g
  let : IsIso g := hG Q.X.left g hc
  let : IsIso ((Over.forget (Spec R)).map p.hom.hom) := ‹IsIso g›
  let : IsIso p.hom.hom := isIso_of_reflects_iso p.hom.hom (Over.forget (Spec R))
  let : IsIso p := by
    let F := Grp.forget₂Mon (Over (Spec R))
    let M := Mon.forget (Over (Spec R))
    let : IsIso (M.map (F.map p)) := ‹IsIso p.hom.hom›
    let : IsIso (F.map p) := isIso_of_reflects_iso _ M
    exact isIso_of_reflects_iso _ F
  let f : G ⟶ H := inv p ≫ q
  refine ⟨f, ?_⟩
  dsimp only
  let : IsIso (inv p).hom.hom.left :=
    inferInstanceAs (IsIso ((Grp.forget _ ⋙ Over.forget _).map (inv p)))
  let : Etale q.hom.hom.left := h₂
  have hf : Etale f.hom.hom.left := by
    change Etale ((inv p ≫ q).hom.hom.left)
    rw [Grp.comp_hom_hom, Over.comp_left]
    infer_instance
  let : f.hom.hom.left.IsOver (Spec R) := ⟨Over.w f.hom.hom⟩
  let : IsMonHom (f.hom.hom.left.asOver (Spec R)) :=
    inferInstanceAs (IsMonHom f.hom.hom)
  let : Etale f.hom.hom.left := hf
  refine ⟨hf, isCentralIsogeny_of_etale (k := ℝ) f.hom.hom.left, ?_⟩
  have hpq : p ≫ f = q := by simp [f]
  have hcomp : (realGroupHom f).comp (realGroupHom p) = realGroupHom q := by
    apply MonoidHom.ext
    intro x
    change (x ≫ p.hom.hom) ≫ f.hom.hom = x ≫ q.hom.hom
    rw [Category.assoc, ← Grp.comp_hom_hom, hpq]
  have hd := homLieDifferential_comp (I := Chart Q) (J := Chart G) (L := Chart H)
    (realGroupHom p) (realGroupHom f) (realGroupHom_smooth p) (realGroupHom_smooth f)
  rw [hcomp] at hd
  intro X
  obtain ⟨Y, rfl⟩ := hp₁.surjective X
  exact (congrArg (fun d : Tangent Q →L[ℝ] Tangent H ↦ d Y) hd).symm.trans (hrel Y)

set_option backward.isDefEq.respectTransparency false in
/-- A Lie algebra isomorphism with centerless target gives an étale central
isogeny when the source is algebraically simply connected and both groups
are geometrically connected.

Blueprint: unitary_shimura.algebraic_adjoint_graph
-/
theorem exists_etale_centralIsogeny_of_tangentLieEquiv (G H : Grp (Over (Spec R)))
    [IsAffine G.X.left] [IsAffine H.X.left] [Smooth G.X.hom] [Smooth H.X.hom]
    [GeometricallyConnected G.X.hom] [GeometricallyConnected H.X.hom]
    (hG : IsAlgebraicallySimplyConnected ℝ G.X.left)
    (e : Tangent G ≃ₗ⁅ℝ⁆ Tangent H) (hcen : LieAlgebra.center ℝ (Tangent H) = ⊥) :
    ∃ f : G ⟶ H,
      letI : f.hom.hom.left.IsOver (Spec R) := ⟨Over.w f.hom.hom⟩
      letI : IsMonHom (f.hom.hom.left.asOver (Spec R)) :=
        inferInstanceAs (IsMonHom f.hom.hom)
      Etale f.hom.hom.left ∧ IsCentralIsogeny («S» := Spec R) f.hom.hom.left := by
  obtain ⟨f, hfe, hfc, _⟩ := exists_etale_centralIsogeny_with_tangentLieEquiv G H hG e hcen
  exact ⟨f, hfe, hfc⟩

end CentralIsogenies

end Langlands.RealCoveringGroups
