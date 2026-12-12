import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupPointTopology
import LanglandsLean.AlgebraicGroups.ReductiveGroups.RationalSubgroupClosure
import LanglandsLean.AlgebraicGeometry.RealPointsClosedImmersion
import TauCeti.AlgebraicGeometry.AffineGroupScheme.FiniteType

/-! # The Zariski closure inside the original real algebraic group -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite WithConv
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups
open scoped CategoryTheory.MonObj

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "RP" G:arg => (S ⟶ (Grp.X G))

abbrev subgroupClosureOver := fun G ↦ @RealGroupPoints.over G
abbrev subgroupClosureGrp := fun G ↦ @RealGroupPoints.groupObject G
abbrev subgroupClosureTopology := fun G ↦ @RealGroupPoints.topology G
attribute [local instance] subgroupClosureOver subgroupClosureGrp subgroupClosureTopology

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- A connected subgroup of the real points of an affine algebraic group
has a smooth geometrically connected Zariski closure in that same group.
The immersion pulls a regular function back to zero exactly when it
vanishes on the original subgroup.

Blueprint: unitary_shimura.real_subgroup_closure
-/
theorem exists_realSubgroupClosure (G : Grp (Over (Spec R)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (L : Subgroup (RP G)) (hL : IsPreconnected (L : Set (RP G))) :
    ∃ (Q : Grp (Over (Spec R))) (i : Q ⟶ G), IsClosedImmersion i.hom.hom.left ∧
      IsAffine Q.X.left ∧ Smooth Q.X.hom ∧ GeometricallyConnected Q.X.hom ∧
      (∀ p : L, ∃ q : RP Q, q ≫ i.hom.hom = p.1) ∧
      ∀ b : Γ(G.X.left, ⊤), i.hom.hom.left.appTop b = 0 ↔
        ∀ p : L, realPointsEvaluation G.X.left p.1 b = 0 := by
  obtain ⟨K, ⟨e⟩⟩ := (AlgebraicGeometry.essImage_hopfSpec (G := G)).mpr inferInstance
  let H := K.unop
  let W := (hopfSpec R).obj (op H)
  change W ≅ G at e
  let e₁ : WithConv (H →ₐ[ℝ] ℝ) ≃* RP W := Spec.mapMulEquiv
  let e₂ : RP W ≃* RP G := ((yonedaGrp.mapIso e).app (op S)).groupIsoToMulEquiv
  let d := e₁.trans e₂
  let f := d.symm.toMonoidHom
  let T := L.map f
  let m (p : T) := d p.1
  let : TopologicalSpace T := TopologicalSpace.induced m inferInstance
  have hm (p : L) : m (f.subgroupMap L p) = p.1 := d.apply_symm_apply p.1
  let : PreconnectedSpace L := isPreconnected_iff_preconnectedSpace.mp hL
  have hmap : Continuous (f.subgroupMap L) := by
    apply continuous_induced_rng.mpr
    change Continuous (fun p : L ↦ m (f.subgroupMap L p))
    simpa only [hm] using (continuous_subtype_val : Continuous (fun p : L ↦ p.1))
  have hTpre : PreconnectedSpace T := by
    apply preconnectedSpace_iff_univ.mpr
    rw [← (f.subgroupMap_surjective L).range_eq]
    exact isPreconnected_range hmap
  let _ := hTpre
  have heval (p : WithConv (H →ₐ[ℝ] ℝ)) (b : Γ(W.X.left, ⊤)) :
      realPointsEvaluation W.X.left (e₁ p) b =
        p.ofConv ((Scheme.ΓSpecIso (CommRingCat.of H)).hom b) := by
    change (Scheme.ΓSpecIso R).hom ((Spec.mapMulEquiv p).left.appTop b) = _
    rw [TauCeti.CommHopfAlgCat.mapMulEquiv_left, ← AlgHom.toRingHom_eq_coe]
    change ((((Spec.map (CommRingCat.ofHom p.ofConv.toRingHom)).appTop) ≫
      (Scheme.ΓSpecIso R).hom) b) = _
    rw [Scheme.ΓSpecIso_naturality]
    rfl
  have hcont (a : H) : Continuous (fun p : T ↦ p.1.ofConv a) := by
    let b := (Scheme.ΓSpecIso (CommRingCat.of H)).inv a
    let c := e.inv.hom.hom.left.appTop b
    have hval (p : T) : realPointsEvaluation G.X.left (m p) c = p.1.ofConv a := by
      have hinv : m p ≫ e.inv.hom.hom = e₁ p.1 := by
        change e₂ (e₁ p.1) ≫ e.inv.hom.hom = e₁ p.1
        exact e₂.symm_apply_apply (e₁ p.1)
      calc
        realPointsEvaluation G.X.left (m p) c =
            realPointsEvaluation W.X.left (m p ≫ e.inv.hom.hom) b :=
          (realPointsEvaluation_postcomp (G := G.X.left) (H := W.X.left)
            e.inv.hom.hom (m p) b).symm
        _ = realPointsEvaluation W.X.left (e₁ p.1) b :=
          congrArg (fun q : RP W ↦ realPointsEvaluation W.X.left q b) hinv
        _ = p.1.ofConv a := (heval p.1 b).trans
          (congrArg p.1.ofConv ((Scheme.ΓSpecIso (CommRingCat.of H)).inv_hom_id_apply a))
    have hGc := continuous_realPointsEvaluation G.X.left c
    change Continuous (fun p : RP G ↦ realPointsEvaluation G.X.left p c) at hGc
    rw [show (fun p : T ↦ p.1.ofConv a) =
        (fun p : RP G ↦ realPointsEvaluation G.X.left p c) ∘ m
      from funext (fun p ↦ (hval p).symm)]
    exact hGc.comp (show Continuous m from continuous_induced_dom)
  let I := rationalSubgroupVanishingHopfIdeal T
  let Q := rationalSubgroupClosure T
  let j := TauCeti.CommHopfAlgCat.quotientSpecι H I
  let i := j ≫ e.hom
  let ei := ((Grp.forget (Over (Spec R))) ⋙ (Over.forget (Spec R))).mapIso e
  let : IsIso e.hom.hom.hom.left := inferInstanceAs (IsIso ei.hom)
  have hftW : LocallyOfFiniteType W.X.hom := by
    rw [← Over.w e.hom.hom.hom]
    infer_instance
  let : Algebra.FiniteType ℝ H :=
    (TauCeti.algebraFiniteType_iff_locallyOfFiniteType_hopfSpec ℝ H).mpr hftW
  refine ⟨Q, i, ?_, inferInstanceAs (IsAffine (TauCeti.CommHopfAlgCat.quotientSpec H I).X.left),
    smooth_rationalSubgroupClosure T, geometricallyConnected_rationalSubgroupClosure T hcont,
    ?_, ?_⟩
  · change IsClosedImmersion (j.hom.hom.left ≫ e.hom.hom.hom.left)
    let : IsClosedImmersion j.hom.hom.left := inferInstanceAs
      (IsClosedImmersion (TauCeti.CommHopfAlgCat.quotientSpecι H I).hom.hom.left)
    infer_instance
  · intro p
    let p' := f.subgroupMap L p
    obtain ⟨q, hq⟩ := rationalSubgroupClosure_factors_point T p'
    refine ⟨q, ?_⟩
    change q ≫ j.hom.hom ≫ e.hom.hom.hom = p.1
    rw [← Category.assoc, hq]
    exact hm p
  · intro b
    let c := e.hom.hom.hom.left.appTop b
    change (j.hom.hom.left ≫ e.hom.hom.hom.left).appTop b = 0 ↔ _
    rw [Scheme.Hom.comp_appTop]
    change j.hom.hom.left.appTop c = 0 ↔ _
    refine (rationalSubgroupClosure_pullback_eq_zero_iff T c).trans ?_
    have hc (p : T) : (Scheme.ΓSpecIso R).hom
        ((Spec.mapMulEquiv p.1).left.appTop c) = realPointsEvaluation G.X.left (m p) b := by
      change realPointsEvaluation W.X.left (e₁ p.1) c = _
      exact (realPointsEvaluation_postcomp (G := W.X.left) (H := G.X.left)
        e.hom.hom.hom (e₁ p.1) b).symm
    simp only [hc]
    constructor
    · intro h p
      simpa only [hm] using h (f.subgroupMap L p)
    · intro h p
      obtain ⟨q, rfl⟩ := f.subgroupMap_surjective L p
      simpa only [hm] using h q

set_option backward.isDefEq.respectTransparency false in
/-- A continuous homomorphism with image in the real points of a closed
algebraic subgroup factors continuously through that subgroup.

Blueprint: unitary_shimura.real_subgroup_closure
-/
theorem exists_continuous_hom_factor_realPoints_closedImmersion
    {Q G : Grp (Over (Spec R))} [IsAffine G.X.left] (i : Q ⟶ G)
    [IsClosedImmersion i.hom.hom.left] {A : Type*} [Group A] [TopologicalSpace A]
    (d : A →* RP G) (hd : Continuous d)
    (hfac : ∀ x, ∃ q : RP Q, q ≫ i.hom.hom = d x) :
    ∃ j : A →* RP Q, Continuous j ∧ ∀ x, j x ≫ i.hom.hom = d x := by
  let p : RP Q →* RP G := ((yonedaGrp.map i).app (op S)).hom
  have he : Topology.IsClosedEmbedding (p : RP Q → RP G) :=
    isClosedEmbedding_realPoints_closedImmersion (G := G.X.left) (H := Q.X.left) i.hom.hom
  let d' := d.codRestrict p.range hfac
  let e := MonoidHom.ofInjective he.injective
  let j := e.symm.toMonoidHom.comp d'
  have hj (x : A) : p (j x) = d x := MonoidHom.apply_ofInjective_symm he.injective (d' x)
  refine ⟨j, he.isEmbedding.continuous_iff.mpr ?_, hj⟩
  rw [show (p : RP Q → RP G) ∘ j = d from funext hj]
  exact hd

end Langlands.RealCoveringGroups
