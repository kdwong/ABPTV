import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviFactorSimpleRoots
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviComponentRootHoms
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviDynkinComponent
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviCartanInvolution
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviComponentFactorization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviCompactCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviFactorConjugation

/-! # Isogeny of a prescribed split group onto a factor of the original Levi -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori LieGroups LieAlgebra LieModule
open scoped CategoryTheory.MonObj MonoidalCategory ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "RP" G:arg => (S ⟶ (Grp.X G))
local notation "Chart" G:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (RP G)

local instance originalComponentIsogenyOver (G : Grp (Over (Spec R))) : G.X.left.Over (Spec R) :=
  ⟨G.X.hom⟩

local instance originalComponentIsogenyGrp (G : Grp (Over (Spec R))) : GrpObj (G.X.left.asOver (Spec R)) :=
  G.grp

local instance originalComponentIsogenyTopology (G : Grp (Over (Spec R))) : TopologicalSpace (RP G) :=
  realPointsTopology G.X.left

local instance originalComponentIsogenySmooth (G : Grp (Over (Spec R))) [h : Smooth G.X.hom] :
    Smooth (G.X.left ↘ Spec R) := h

local instance originalComponentIsogenyConnected (G : Grp (Over (Spec R)))
    [h : GeometricallyConnected G.X.hom] : GeometricallyConnected (G.X.left ↘ Spec R) := h

local instance originalComponentIsogenyAlgebraicGroup (G : Grp (Over (Spec R)))
    [IsAffine G.X.left] [Smooth G.X.hom] : IsAlgebraicGroup G.X.left (Spec R) := by
  let : IsAffineHom (G.X.left ↘ Spec R) := isAffineHom_of_isAffine _
  infer_instance

local instance originalComponentIsogenyCharts (G : Grp (Over (Spec R))) [IsAffine G.X.left]
    [Smooth G.X.hom] : ChartedSpace (Fin (realPointsDimension G.X.left) → ℝ) (RP G) :=
  realPointsChartedSpace G.X.left

local instance originalComponentIsogenyLieGroup (G : Grp (Over (Spec R))) [IsAffine G.X.left]
    [Smooth G.X.hom] : LieGroup (Chart G) ∞ (RP G) :=
  realPoints_lieGroup G.X.left

local instance originalComponentIsogenyT2 (G : Grp (Over (Spec R))) [IsAffine G.X.left] :
    T2Space (RP G) := realPoints_t2Space G.X.left

local instance originalComponentIsogenyRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance originalComponentIsogenyTopologicalGroup (G : Grp (Over (Spec R)))
    [IsAffine G.X.left] : IsTopologicalGroup (RP G) :=
  realPoints_isTopologicalGroup (G := G.X.left)

local notation "SL" => RealCoveringGroup.RealSL 2
local notation "IS" => 𝓘(ℝ, ℝ × ℝ × ℝ)
local notation "sl" => SpecialLinear.sl (Fin 2) ℝ

set_option backward.isDefEq.respectTransparency false in
private theorem originalLeviClosedSubgroup_differential_injective
    (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
    (L : Subobject G) [IsAffine (L : Grp (Over (Spec R))).X.left]
    [Smooth (L : Grp (Over (Spec R))).X.hom] (hL : IsClosedSubgroupScheme G L) :
    Function.Injective (homLieHom (realGroupHom L.arrow) (realGroupHom_smooth L.arrow)) := by
  let i := L.arrow.hom.hom.left
  let : i.IsOver (Spec R) := ⟨L.arrow.hom.hom.w⟩
  let : IsMonHom (i.asOver (Spec R)) := inferInstanceAs (IsMonHom L.arrow.hom.hom)
  let : IsClosedImmersion i := hL
  exact injective_mfderiv_realPointsMap_one (L : Grp (Over (Spec R))).X.left i

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3600000 in
/-- A prescribed algebraically simply connected split group with the
Cartan matrix of a retained component maps by an étale central
isogeny onto the algebraic subgroup of the corresponding derived Levi
ideal. The composite into the original group carries the prescribed
simple rank-one maps to the corresponding original rank-one maps.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_originalLevi_componentIsogeny
    (G A H : Grp (Over (Spec R)))
    [IsAffine G.X.left] [Smooth G.X.hom] [IsAffine A.X.left] [Smooth A.X.hom]
    [IsAffine H.X.left] [Smooth H.X.hom] [GeometricallyConnected H.X.hom]
    (hH : IsAlgebraicallySimplyConnected ℝ H.X.left)
    (j : A ⟶ G) (hA : IsSplitTorus ℝ A)
    [FiniteDimensional ℝ (Tangent G)] [IsKilling ℝ (Tangent G)]
    [FiniteDimensional ℝ (Tangent H)] [IsKilling ℝ (Tangent H)] [IsSimple ℝ (Tangent H)]
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)]
    (ha : (homLieDifferential (I := Chart A) (J := Chart G) (realGroupHom j)).toLinearMap.range =
      a.toSubmodule) (ν : a →ₗ[ℝ] ℂ)
    (L : Subobject G) [IsAffine (L : Grp (Over (Spec R))).X.left]
    [Smooth (L : Grp (Over (Spec R))).X.hom]
    (hL : L = algebraicRealPointCentralizer G
      (lieGroupExp (I := Chart G) (imaginaryParameterElement a ν : Tangent G)))
    (θ : Tangent G ≃ₗ⁅ℝ⁆ Tangent G) (hθ : IsCartanInvolution θ)
    (hθa : ∀ x : a, θ (x : Tangent G) = -(x : Tangent G))
    (φ : a.root → sl →ₗ⁅ℝ⁆ Tangent G) (hφ : ∀ α, φ α ≠ 0)
    (hφE : ∀ α, φ α sl2E ∈ weightSpace (Tangent G) (α.1 : a → ℝ))
    (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = θ (φ α X))
    (p : a.root → SL →* RP G) (hp : ∀ α, ContMDiff IS (Chart G) ∞ (p α))
    (hdp : ∀ α (X : GroupLieAlgebra IS SL),
      homLieDifferential (I := IS) (J := Chart G) (p α) X = φ α (sl2TangentLieEquiv X))
    (Δ : (IsKilling.rootSystem a).Base)
    (hdom : ∀ i ∈ Δ.support, 0 ≤ (ν (IsKilling.coroot i.1)).im)
    (aH : LieSubalgebra ℝ (Tangent H)) [aH.IsCartanSubalgebra]
    [IsTriangularizable ℝ aH (Tangent H)] (ΔH : (IsKilling.rootSystem aH).Base)
    (ψ : ΔH.support → sl →ₗ⁅ℝ⁆ Tangent H) (hψ : ∀ k, ψ k ≠ 0)
    (hψE : ∀ k, ψ k sl2E ∈ rootSpace aH (k.val.val : aH → ℝ))
    (hψF : ∀ k, ψ k sl2F ∈ rootSpace aH (-k.val.val : Weight ℝ aH (Tangent H)))
    (q : ΔH.support → SL →* RP H) (hq : ∀ k, ContMDiff IS (Chart H) ∞ (q k))
    (hdq : ∀ k (X : GroupLieAlgebra IS SL),
      homLieDifferential (I := IS) (J := Chart H) (q k) X = ψ k (sl2TangentLieEquiv X)) :
    let T : Set a.root := {k ∈ Δ.support | (ν (IsKilling.coroot k.1)).im = 0}
    ∀ i : T,
      let E : Set T := {k | Relation.EqvGen
        (fun x y : T ↦ x ≠ y ∧ (IsKilling.rootSystem a).pairing x y ≠ 0) i k}
      ∀ sH : E ≃ ΔH.support,
      (∀ k l : E, (IsKilling.rootSystem aH).pairing (sH k) (sH l) =
        (IsKilling.rootSystem a).pairing k.val.val l.val.val) →
      let M := (L : Grp (Over (Spec R)))
      ∃ (I : LieIdeal ℝ (derivedSeries ℝ (Tangent M) 1))
        (Q : Grp (Over (Spec R))) (iQ : Q ⟶ M) (f : H ⟶ Q),
        IsAtom I ∧ IsClosedImmersion iQ.hom.hom.left ∧
        IsAffine Q.X.left ∧ Smooth Q.X.hom ∧ GeometricallyConnected Q.X.hom ∧
        letI : f.hom.hom.left.IsOver (Spec R) := ⟨Over.w f.hom.hom⟩
        letI : IsMonHom (f.hom.hom.left.asOver (Spec R)) :=
          inferInstanceAs (IsMonHom f.hom.hom)
        Etale f.hom.hom.left ∧ IsCentralIsogeny («S» := Spec R) f.hom.hom.left ∧
        Function.Injective (homLieDifferential (I := Chart H) (J := Chart M) (realGroupHom (f ≫ iQ))) ∧
        (homLieDifferential (I := Chart H) (J := Chart M) (realGroupHom (f ≫ iQ))).toLinearMap.range =
          I.toSubmodule.map (derivedSeries ℝ (Tangent M) 1).incl.toLinearMap ∧
        (∀ j : T, φ j.val sl2E ∈
          (I.toSubmodule.map (derivedSeries ℝ (Tangent M) 1).incl.toLinearMap).map
            (homLieDifferential (I := Chart M) (J := Chart G) (realGroupHom L.arrow)).toLinearMap ↔
          j ∈ E) ∧
        (Subgroup.connectedComponentOfOne (RP H)).map (realGroupHom (f ≫ iQ)) =
          lieSubalgebraSubgroup (I.toLieSubalgebra.map (derivedSeries ℝ (Tangent M) 1).incl) ∧
        ∀ k : E, (realGroupHom ((f ≫ iQ) ≫ L.arrow)).comp (q (sH k)) = p k.val.val := by
  intro T i E sH hpair M
  let : FiniteDimensional ℝ (Tangent M) :=
    inferInstanceAs (FiniteDimensional ℝ (Fin (realPointsDimension M.X.left) → ℝ))
  let d := homLieHom (realGroupHom L.arrow) (realGroupHom_smooth L.arrow)
  have hpts : subgroupSchemePoints G L (specOver ℝ ℝ) = imaginaryParameterGroupCentralizer a ν := by
    rw [hL]
    exact subgroupSchemePoints_algebraicCentralizer_imaginaryParameter j hA a ha ν
  have hd : d.toLinearMap.range = (imaginaryParameterCentralizer a ν).toSubmodule :=
    algebraicCentralizer_realDifferential_range_eq_imaginaryParameterCentralizer a ν L hL hpts
  have hclosed : IsClosedSubgroupScheme G L :=
    hL ▸ isClosedSubgroupScheme_algebraicRealPointCentralizer G _
  have hdi : Function.Injective d := originalLeviClosedSubgroup_differential_injective G L hclosed
  obtain ⟨θM, hθM, _, _, hrad⟩ := exists_cartanInvolution_data_imaginaryParameterLevi
    (L := Tangent G) (J := Tangent M) a ν d hdi hd θ hθ hθa
  let : HasCentralRadical ℝ (Tangent M) := hrad
  let b := a.comap d
  obtain ⟨hb, e, he⟩ := exists_cartanEquiv_imaginaryParameterLevi a ν d hdi hd
  let : b.IsCartanSubalgebra := hb
  let : IsTriangularizable ℝ b (Tangent M) := isTriangularizable_of_imaginaryLevi_differential a d hdi b e he
  obtain ⟨I, u, hI, hclass, hu⟩ := exists_derivedLevi_componentLieEquiv a ν d hdi hd b e he
    aH ΔH ψ hψ hψE hψF θ hθa θM hθM φ hφ hφE hτ Δ hdom i sH hpair
  obtain ⟨Q, iQ, hQa, hQs, hiQ, hQc, hrange, _⟩ :=
    exists_derivedIdealClosure_imaginaryParameterLevi G A j hA a ha ν L hL I
  let _ := hQa
  let _ := hQs
  let _ := hQc
  obtain ⟨f, hf, hfc, hdf, hconn⟩ :=
    exists_leviFactorCentralIsogeny_of_lieEquiv M Q H hH iQ hiQ I hrange u
  let df := homLieDifferential (I := Chart H) (J := Chart M) (realGroupHom (f ≫ iQ))
  have hdfi : Function.Injective df := by
    intro x y hxy
    apply u.injective
    apply Subtype.ext
    apply Subtype.ext
    exact (hdf x).symm.trans (hxy.trans (hdf y))
  have hdfr : df.toLinearMap.range = I.toSubmodule.map (derivedSeries ℝ (Tangent M) 1).incl.toLinearMap := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(u x).val, (u x).property, (hdf x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy⟩ := u.surjective (⟨x, hx⟩ : I)
      exact ⟨y, (hdf y).trans (congrArg (fun z : I ↦ ((z.val : derivedSeries ℝ (Tangent M) 1) : Tangent M)) hy)⟩
  refine ⟨I, Q, iQ, f, hI, hiQ, hQa, hQs, hQc, hf, hfc, hdfi, hdfr, hclass, hconn, fun k ↦ ?_⟩
  apply realGroupHom_comp_rankOne_eq_of_differential H G ((f ≫ iQ) ≫ L.arrow)
    (q (sH k)) (hq (sH k)) (p k.val.val) (hp k.val.val)
    (ψ (sH k)) (φ k.val.val) (hdq (sH k)) (hdp k.val.val)
  intro X
  have hc : (realGroupHom L.arrow).comp (realGroupHom (f ≫ iQ)) =
      realGroupHom ((f ≫ iQ) ≫ L.arrow) := by
    apply MonoidHom.ext
    intro x
    change (x ≫ (f ≫ iQ).hom.hom) ≫ L.arrow.hom.hom = x ≫ ((f ≫ iQ) ≫ L.arrow).hom.hom
    rw [Category.assoc]
    exact congrArg (fun g ↦ x ≫ g) (Grp.comp_hom_hom (f ≫ iQ) L.arrow).symm
  rw [← hc, homLieDifferential_comp (realGroupHom (f ≫ iQ)) (realGroupHom L.arrow)
    (realGroupHom_smooth (f ≫ iQ)) (realGroupHom_smooth L.arrow), ContinuousLinearMap.comp_apply, hdf]
  exact hu k X

section PrescribedCartanMap

local instance originalComponentCartanMapFinite (G : Grp (Over (Spec R)))
    [IsAffine G.X.left] [Smooth G.X.hom] :
    FiniteDimensional ℝ (Tangent G) :=
  inferInstanceAs (FiniteDimensional ℝ (Fin (realPointsDimension G.X.left) → ℝ))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3600000 in
/-- The Lie isomorphism for matching simple factors carries the original
split-torus inclusion images onto each other. Its inverse restricts to
the prescribed factor map on the split-torus tangents.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_original_simpleFactor_lieEquiv_of_cartanMap
    (G₁ G₂ A₁ A₂ : Grp (Over (Spec R)))
    [IsAffine G₁.X.left] [Smooth G₁.X.hom] [IsAffine G₂.X.left] [Smooth G₂.X.hom]
    [IsAffine A₁.X.left] [Smooth A₁.X.hom] [IsAffine A₂.X.left] [Smooth A₂.X.hom]
    (i₁ : A₁ ⟶ G₁) (i₂ : A₂ ⟶ G₂)
    [IsKilling ℝ (Tangent G₁)] [IsKilling ℝ (Tangent G₂)]
    [LieAlgebra.IsSimple ℝ (Tangent G₁)] [LieAlgebra.IsSimple ℝ (Tangent G₂)]
    (a₁ : LieSubalgebra ℝ (Tangent G₁)) [a₁.IsCartanSubalgebra]
    [IsTriangularizable ℝ a₁ (Tangent G₁)]
    (a₂ : LieSubalgebra ℝ (Tangent G₂)) [a₂.IsCartanSubalgebra]
    [IsTriangularizable ℝ a₂ (Tangent G₂)]
    (c₁ : Tangent A₁ ≃ₗ[ℝ] a₁) (c₂ : Tangent A₂ ≃ₗ[ℝ] a₂)
    (hc₁ : ∀ X : Tangent A₁, (c₁ X : Tangent G₁) =
      homLieDifferential (I := Chart A₁) (J := Chart G₁) (realGroupHom i₁) X)
    (hc₂ : ∀ X : Tangent A₂, (c₂ X : Tangent G₂) =
      homLieDifferential (I := Chart A₂) (J := Chart G₂) (realGroupHom i₂) X)
    (b₁ : (IsKilling.rootSystem a₁).Base) (b₂ : (IsKilling.rootSystem a₂).Base)
    (u : b₁.support ≃ b₂.support)
    (hpair : ∀ i j : b₁.support, (IsKilling.rootSystem a₁).pairing i j =
      (IsKilling.rootSystem a₂).pairing (u i) (u j))
    (F : Tangent A₂ ≃ₗ[ℝ] Tangent A₁)
    (hF : ∀ i : b₁.support,
      c₁ (F (c₂.symm ((IsKilling.rootSystem a₂).coroot (u i)))) =
        (IsKilling.rootSystem a₁).coroot i) :
    let d₁ := homLieDifferential (I := Chart A₁) (J := Chart G₁) (realGroupHom i₁)
    let d₂ := homLieDifferential (I := Chart A₂) (J := Chart G₂) (realGroupHom i₂)
    ∃ (e : Tangent G₁ ≃ₗ⁅ℝ⁆ Tangent G₂) (hmap : a₁.map e.toLieHom = a₂),
      d₁.toLinearMap.range.map e.toLinearEquiv.toLinearMap = d₂.toLinearMap.range ∧
      c₂.trans ((e.ofSubalgebras a₁ a₂ hmap).toLinearEquiv.symm.trans c₁.symm) = F := by
  intro d₁ d₂
  let c := c₁.symm.trans (F.symm.trans c₂)
  have hc (i : b₁.support) :
      c ((IsKilling.rootSystem a₁).coroot i) = (IsKilling.rootSystem a₂).coroot (u i) := by
    exact c.toEquiv.eq_symm_apply.mp (hF i).symm
  obtain ⟨e, hmap, he⟩ := exists_lieEquiv_extending_cartan_of_matched_simpleCoroots
    b₁ b₂ u hpair c hc
  have hact (X : Tangent A₂) : e (d₁ (F X)) = d₂ X := by
    have hz := congrArg (fun f : a₁ ≃ₗ[ℝ] a₂ ↦ f (c₁ (F X))) he
    have hcX : c (c₁ (F X)) = c₂ X :=
      (congrArg (fun Y ↦ c₂ (F.symm Y)) (c₁.symm_apply_apply (F X))).trans
        (congrArg c₂ (F.symm_apply_apply X))
    exact (congrArg e (hc₁ (F X)).symm).trans
      ((congrArg Subtype.val (hz.trans hcX)).trans (hc₂ X))
  refine ⟨e, hmap, ?_, ?_⟩
  · ext Y
    constructor
    · rintro ⟨_, ⟨X, rfl⟩, rfl⟩
      exact ⟨F.symm X, by
        change d₂ (F.symm X) = e (d₁ X)
        simpa only [F.apply_symm_apply] using (hact (F.symm X)).symm⟩
    · rintro ⟨X, rfl⟩
      exact ⟨d₁ (F X), ⟨F X, rfl⟩, hact X⟩
  · apply LinearEquiv.ext
    intro X
    have hz := congrArg (fun f : a₁ ≃ₗ[ℝ] a₂ ↦ c₁.symm (f.symm (c₂ X))) he
    change _ = F X
    exact hz.trans ((congrArg (fun Y ↦ c₁.symm (c₁ (F Y))) (c₂.symm_apply_apply X)).trans
      (c₁.symm_apply_apply (F X)))

end PrescribedCartanMap

set_option backward.isDefEq.respectTransparency false in
private theorem exists_indexedLeviSimpleIdeals_of_differential
    {L J : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    [LieRing J] [LieAlgebra ℝ J] [FiniteDimensional ℝ J]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (ν : a →ₗ[ℝ] ℂ) (d : J →ₗ⁅ℝ⁆ L) (d₀ : J →ₗ[ℝ] L) (hd₀ : d.toLinearMap = d₀)
    (hdi : Function.Injective d)
    (hd : d.toLinearMap.range = (imaginaryParameterCentralizer a ν).toSubmodule)
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution θ) (hθa : ∀ x : a, θ (x : L) = -(x : L))
    (φ : a.root → sl →ₗ⁅ℝ⁆ L) (hφ : ∀ α, φ α ≠ 0)
    (hφE : ∀ α, φ α sl2E ∈ weightSpace L (α.val : a → ℝ))
    (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = θ (φ α X))
    (Δ : (IsKilling.rootSystem a).Base) (hdom : ∀ i ∈ Δ.support, 0 ≤ (ν (IsKilling.coroot i.val)).im) :
    let T : Set a.root := {k ∈ Δ.support | (ν (IsKilling.coroot k.val)).im = 0}
    let s := Relation.EqvGen.setoid (fun x y : T ↦ x ≠ y ∧ (IsKilling.rootSystem a).pairing x y ≠ 0)
    let D := derivedSeries ℝ J 1
    Finite (Quotient s) ∧ HasCentralRadical ℝ J ∧
      ∃ f : Quotient s ≃ {I : LieIdeal ℝ D // IsAtom I},
      ∀ (i : T) (I : LieIdeal ℝ D) (hI : IsAtom I),
        φ i.val sl2E ∈ (I.toSubmodule.map D.incl.toLinearMap).map d₀ ↔
          f (Quotient.mk s i) = ⟨I, hI⟩ := by
  subst d₀
  obtain ⟨θJ, hθJ, _, _, hrad⟩ := exists_cartanInvolution_data_imaginaryParameterLevi a ν d hdi hd θ hθ hθa
  let : HasCentralRadical ℝ J := hrad
  let b := a.comap d
  obtain ⟨hb, e, he⟩ := exists_cartanEquiv_imaginaryParameterLevi a ν d hdi hd
  let : b.IsCartanSubalgebra := hb
  let : IsTriangularizable ℝ b J := isTriangularizable_of_imaginaryLevi_differential a d hdi b e he
  obtain ⟨hfin, _, _, f, _, hf⟩ :=
    exists_equiv_retainedDynkinComponents_derivedLevi_simpleIdeals a ν d hdi hd b e he
      θ hθa θJ hθJ φ hφ hφE hτ Δ hdom
  exact ⟨hfin, hrad, f, hf⟩

private theorem lieHom_injective_and_range_of_equiv
    {J₀ J₁ L : Type*}
    [LieRing J₀] [LieAlgebra ℝ J₀] [LieRing J₁] [LieAlgebra ℝ J₁]
    [LieRing L] [LieAlgebra ℝ L]
    (r : J₀ ≃ₗ⁅ℝ⁆ J₁) (d₀ : J₀ →ₗ⁅ℝ⁆ L) (d₁ : J₁ →ₗ⁅ℝ⁆ L)
    (hdi : Function.Injective d₀) (hcomp : d₁.comp r.toLieHom = d₀) :
    Function.Injective d₁ ∧ d₁.toLinearMap.range = d₀.toLinearMap.range := by
  have hdiag (x : J₀) : d₁ (r x) = d₀ x := DFunLike.congr_fun hcomp x
  refine ⟨?_, ?_⟩
  · intro X Y he
    obtain ⟨x, rfl⟩ := r.surjective X
    obtain ⟨y, rfl⟩ := r.surjective Y
    exact congrArg r (hdi ((hdiag x).symm.trans (he.trans (hdiag y))))
  · have hrange : r.toLieHom.toLinearMap.range = ⊤ := LinearMap.range_eq_top.mpr r.surjective
    have hlin : d₁.toLinearMap.comp r.toLieHom.toLinearMap = d₀.toLinearMap :=
      congrArg (fun f : J₀ →ₗ⁅ℝ⁆ L ↦ f.toLinearMap) hcomp
    exact (LinearMap.range_comp_of_range_eq_top d₁.toLinearMap hrange).symm.trans
      (congrArg LinearMap.range hlin)

private theorem hasCentralRadical_of_lieEquiv
    {J₀ J₁ : Type*} [LieRing J₀] [LieAlgebra ℝ J₀] [LieRing J₁] [LieAlgebra ℝ J₁]
    [IsNoetherian ℝ J₀] [IsNoetherian ℝ J₁]
    (r : J₀ ≃ₗ⁅ℝ⁆ J₁) (h₀ : HasCentralRadical ℝ J₀) : HasCentralRadical ℝ J₁ := by
  let := h₀
  let I := radical ℝ J₁
  let J := I.map r.symm.toLieHom
  let f : I →ₗ⁅ℝ⁆ J :=
    { toFun := fun x ↦ ⟨r.symm x, LieIdeal.mem_map (f := r.symm.toLieHom) x.property⟩
      map_add' := fun x y ↦ Subtype.ext (r.symm.map_add x y)
      map_smul' := fun t x ↦ Subtype.ext (r.symm.map_smul t x)
      map_lie' := fun {x y} ↦ Subtype.ext (r.symm.map_lie x y) }
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := LieIdeal.mem_map_of_surjective r.symm.surjective y.property
    exact ⟨x, Subtype.ext hx⟩
  have hJ : J ≤ radical ℝ J₀ :=
    (LieIdeal.solvable_iff_le_radical ℝ J₀ J).mp hf.lieAlgebra_isSolvable
  apply hasCentralRadical_of_radical_le
  intro x hx
  have hmem : r.symm x ∈ J := LieIdeal.mem_map (f := r.symm.toLieHom) hx
  have hx₀ := hJ hmem
  rw [radical_eq_center] at hx₀
  refine (LieModule.mem_maxTrivSubmodule ℝ J₁ J₁ x).2 fun y ↦ ?_
  apply r.symm.injective
  change r.symm ⁅y, x⁆ = r.symm 0
  rw [r.symm.map_lie, map_zero]
  exact (LieModule.mem_maxTrivSubmodule ℝ J₀ J₀ (r.symm x)).1 hx₀ (r.symm y)

private theorem exists_equiv_sigmaFiber_preserving_label
    {T J U V : Type*} {E : J → Type*} (p : T → J)
    (b : ∀ i, {x : T // p x = i} ≃ E i) (es : T ≃ U)
    (label : U → V) (label' : T → V) (hlabel : ∀ x, label (es x) = label' x) :
    ∃ e : (Σ i, E i) ≃ U, ∀ i α, label (e ⟨i, α⟩) = label' ((b i).symm α).val := by
  refine ⟨(Equiv.sigmaCongrRight fun i ↦ (b i).symm).trans
    ((Equiv.sigmaFiberEquiv p).trans es), ?_⟩
  intro i α
  simpa only [Equiv.trans_apply, Equiv.sigmaCongrRight_apply, Equiv.sigmaFiberEquiv_apply]
    using hlabel ((b i).symm α).val

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 14000000 in
/-- The prescribed split groups, indexed by the retained Dynkin components,
admit simultaneous maps into the algebraic Levi. The differentials have
exactly the corresponding simple-ideal images, and the composites into the
ambient group intertwine the originally prescribed simple rank-one maps.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_originalLevi_componentMaps
    {E_L : Type*} [NormedAddCommGroup E_L] [NormedSpace ℝ E_L] [FiniteDimensional ℝ E_L]
    (G A : Grp (Over (Spec R)))
    [IsAffine G.X.left] [Smooth G.X.hom] [IsAffine A.X.left] [Smooth A.X.hom]
    (j : A ⟶ G) (hA : IsSplitTorus ℝ A)
    [FiniteDimensional ℝ (Tangent G)] [IsKilling ℝ (Tangent G)]
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)]
    (ha : (homLieDifferential (I := Chart A) (J := Chart G) (realGroupHom j)).toLinearMap.range =
      a.toSubmodule)
    (ν : a →ₗ[ℝ] ℂ)
    (L : Subobject G) [IsAffine (L : Grp (Over (Spec R))).X.left]
    [Smooth (L : Grp (Over (Spec R))).X.hom]
    (hL : L = algebraicRealPointCentralizer G
      (lieGroupExp (I := Chart G) (imaginaryParameterElement a ν : Tangent G)))
    (θ : Tangent G ≃ₗ⁅ℝ⁆ Tangent G) (hθ : IsCartanInvolution θ)
    (hθa : ∀ x : a, θ (x : Tangent G) = -(x : Tangent G))
    (φ : a.root → sl →ₗ⁅ℝ⁆ Tangent G) (hφ : ∀ α, φ α ≠ 0)
    (hφE : ∀ α, φ α sl2E ∈ weightSpace (Tangent G) (α.1 : a → ℝ))
    (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = θ (φ α X))
    (p : a.root → SL →* RP G) (hp : ∀ α, ContMDiff IS (Chart G) ∞ (p α))
    (hdp : ∀ α (X : GroupLieAlgebra IS SL),
      homLieDifferential (I := IS) (J := Chart G) (p α) X = φ α (sl2TangentLieEquiv X))
    (Δ : (IsKilling.rootSystem a).Base)
    (hdom : ∀ i ∈ Δ.support, 0 ≤ (ν (IsKilling.coroot i.1)).im) :
    let M := (L : Grp (Over (Spec R)))
    let T : Set a.root := {k ∈ Δ.support | (ν (IsKilling.coroot k.1)).im = 0}
    let rel := fun x y : T ↦ x ≠ y ∧ (IsKilling.rootSystem a).pairing x y ≠ 0
    let s := Relation.EqvGen.setoid rel
    let J := Quotient s
    let E (i : J) : Set T := {k | Quotient.mk s k = i}
    let L_R := subgroupSchemePoints G L (specOver ℝ ℝ)
    ∀ [ChartedSpace E_L L_R] [LieGroup 𝓘(ℝ, E_L) ∞ L_R]
      (hLR : ContMDiff 𝓘(ℝ, E_L) (Chart G) ∞ L_R.subtype),
    ∀ (H : J → Grp (Over (Spec R)))
      [∀ i, IsAffine (H i).X.left] [∀ i, Smooth (H i).X.hom]
      [∀ i, GeometricallyConnected (H i).X.hom]
      [∀ i, FiniteDimensional ℝ (Tangent (H i))]
      [∀ i, IsKilling ℝ (Tangent (H i))] [∀ i, IsSimple ℝ (Tangent (H i))]
      (aH : ∀ i, LieSubalgebra ℝ (Tangent (H i))) [∀ i, (aH i).IsCartanSubalgebra]
      [∀ i, IsTriangularizable ℝ (aH i) (Tangent (H i))]
      (ΔH : ∀ i, (IsKilling.rootSystem (aH i)).Base)
      (b : ∀ i, E i ≃ (ΔH i).support)
      (ψ : ∀ i, (ΔH i).support → sl →ₗ⁅ℝ⁆ Tangent (H i))
      (q : ∀ i, (ΔH i).support → SL →* RP (H i)),
    (∀ i, IsAlgebraicallySimplyConnected ℝ (H i).X.left) →
    (∀ i, Finite (Subgroup.center (RP (H i)))) →
    (∀ i (k l : E i), (IsKilling.rootSystem (aH i)).pairing (b i k) (b i l) =
      (IsKilling.rootSystem a).pairing k.val.val l.val.val) →
    (∀ i k, ψ i k ≠ 0) →
    (∀ i k, ψ i k sl2E ∈ rootSpace (aH i) (k.val.val : aH i → ℝ)) →
    (∀ i k, ψ i k sl2F ∈ rootSpace (aH i) (-k.val.val : Weight ℝ (aH i) (Tangent (H i)))) →
    (∀ i k, ContMDiff IS (Chart (H i)) ∞ (q i k)) →
    (∀ i k (X : GroupLieAlgebra IS SL),
      homLieDifferential (I := IS) (J := Chart (H i)) (q i k) X = ψ i k (sl2TangentLieEquiv X)) →
    let J_R := GroupLieAlgebra 𝓘(ℝ, E_L) L_R
    let D_R := derivedSeries ℝ J_R 1
    let d_R := homLieHom L_R.subtype hLR
    Finite J ∧ HasCentralRadical ℝ J_R ∧
    Function.Injective d_R ∧ d_R.toLinearMap.range = (imaginaryParameterCentralizer a ν).toSubmodule ∧
    ∃ (J_I : J ≃ {I : LieIdeal ℝ D_R // IsAtom I}) (u : ∀ i : J, RP (H i) →* L_R)
      (F : ∀ i : J, H i ⟶ M)
      (hu : ∀ i, ContMDiff (Chart (H i)) 𝓘(ℝ, E_L) ∞ (u i)),
      (∀ i, L_R.subtype.comp (u i) = realGroupHom (F i ≫ L.arrow)) ∧
      (∀ i, (u i).ker ≤ Subgroup.center (RP (H i))) ∧
      (∀ i, Finite (u i).ker) ∧
      (∀ i, Function.Injective (homLieHom (u i) (hu i))) ∧
      (∀ i, (homLieHom (u i) (hu i)).toLinearMap.range =
        (J_I i).val.toSubmodule.map D_R.incl.toLinearMap) ∧
      ∃ e : (Σ i : J, (ΔH i).support) ≃ {α : Δ.support // (ν (IsKilling.coroot α.val.val)).im = 0},
        (∀ (i : J) (α : (ΔH i).support), (e ⟨i, α⟩).val.val = ((b i).symm α).val.val) ∧
        ∀ (i : J) (α : (ΔH i).support),
          (L_R.subtype.comp (u i)).comp (q i α) = p (e ⟨i, α⟩).val.val := by
  classical
  intro M T rel s J E L_R cLR lLR hLR
  let : FiniteDimensional ℝ (Tangent M) :=
    inferInstanceAs (FiniteDimensional ℝ (Fin (realPointsDimension M.X.left) → ℝ))
  let d := homLieHom (realGroupHom L.arrow) (realGroupHom_smooth L.arrow)
  have hpts : subgroupSchemePoints G L (specOver ℝ ℝ) = imaginaryParameterGroupCentralizer a ν := by
    rw [hL]
    exact subgroupSchemePoints_algebraicCentralizer_imaginaryParameter j hA a ha ν
  have hd : d.toLinearMap.range = (imaginaryParameterCentralizer a ν).toSubmodule :=
    algebraicCentralizer_realDifferential_range_eq_imaginaryParameterCentralizer a ν L hL hpts
  have hClosed : IsClosedSubgroupScheme G L :=
    hL ▸ isClosedSubgroupScheme_algebraicRealPointCentralizer G _
  have hdi : Function.Injective d := originalLeviClosedSubgroup_differential_injective G L hClosed
  let D_M := derivedSeries ℝ (Tangent M) 1
  let d₀ := homLieDifferential (I := Chart M) (J := Chart G) (realGroupHom L.arrow)
  obtain ⟨hfin, hradM, J_I, hroot⟩ := exists_indexedLeviSimpleIdeals_of_differential
    (L := Tangent G) (J := Tangent M) a ν d d₀.toLinearMap rfl hdi hd θ hθ hθa φ hφ hφE hτ Δ hdom
  have hrep : ∀ i : J, ∃ x : T, Quotient.mk s x = i := Quotient.mk_surjective
  choose rep hrep_eq using hrep
  have hImage_of_mem (i : J) (I : LieIdeal ℝ D_M) (hI : IsAtom I)
      (hmem : φ (rep i).val sl2E ∈ (I.toSubmodule.map D_M.incl.toLinearMap).map d₀.toLinearMap) :
      I.toSubmodule.map D_M.incl.toLinearMap = (J_I i).val.toSubmodule.map D_M.incl.toLinearMap := by
    have hind : J_I (Quotient.mk s (rep i)) = ⟨I, hI⟩ := (hroot (rep i) I hI).mp hmem
    have hclass : J_I (Quotient.mk s (rep i)) = J_I i :=
      congrArg (fun j : J ↦ J_I j) (hrep_eq i)
    exact congrArg (fun k : {I : LieIdeal ℝ D_M // IsAtom I} ↦
      k.val.toSubmodule.map D_M.incl.toLinearMap) (hind.symm.trans hclass)
  let componentEquiv (i : J) : {k : T // Relation.EqvGen rel (rep i) k} ≃ E i :=
    { toFun := fun k ↦ ⟨k, (Quotient.sound (Relation.EqvGen.symm _ _ k.property)).trans (hrep_eq i)⟩
      invFun := fun k ↦ ⟨k, Quotient.exact ((hrep_eq i).trans k.property.symm)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let es : T ≃ {α : Δ.support // (ν (IsKilling.coroot α.val.val)).im = 0} :=
    { toFun := fun x ↦ ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      invFun := fun x ↦ ⟨x.val.val, x.val.property, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hLabelMap (x : T) : (es x).val.val = x.val := rfl
  intro H hHAff hHSm _ _ _ _ aH _ _ ΔH b ψ q hH hcenter hpair hψ hψE hψF hq hdq
  have hRetained := exists_equiv_sigmaFiber_preserving_label (V := a.root)
    (Quotient.mk s) b es (fun x ↦ x.val.val) (fun x ↦ x.val) hLabelMap
  have hfactor (i : J) :=
    exists_originalLevi_componentIsogeny G A (H i) (hH i) j hA a ha ν L hL θ hθ hθa
      φ hφ hφE hτ p hp hdp Δ hdom (aH i) (ΔH i) (ψ i) (hψ i)
      (hψE i) (hψF i) (q i) (hq i) (hdq i) (rep i)
      ((componentEquiv i).trans (b i)) (fun k l ↦ hpair i (componentEquiv i k) (componentEquiv i l))
  choose I Q incl f hI hincl _ _ _ _ hf hdInj hdRange hmem _ hSL₂ using hfactor
  let g (i : J) : H i ⟶ M := f i ≫ incl i
  have hRepresentative (i : J) :
      φ (rep i).val sl2E ∈ ((I i).toSubmodule.map D_M.incl.toLinearMap).map d₀.toLinearMap :=
    (hmem i (rep i)).mpr (Relation.EqvGen.refl (rep i))
  have hImage (i : J) :
      (I i).toSubmodule.map D_M.incl.toLinearMap = (J_I i).val.toSubmodule.map D_M.incl.toLinearMap :=
    hImage_of_mem i (I i) (hI i) (hRepresentative i)
  have hgKer (i : J) : (realGroupHom (g i)).ker ≤ Subgroup.center (RP (H i)) :=
    realGroupHom_ker_le_center_of_centralIsogeny_comp (f i) (incl i) (hincl i) (hf i)
  have hgFin (i : J) : Finite (realGroupHom (g i)).ker := by
    let : Finite (Subgroup.center (RP (H i))) := hcenter i
    exact Finite.of_injective (Subgroup.inclusion (hgKer i)) (Subgroup.inclusion_injective (hgKer i))
  have hgRange (i : J) :
      (homLieHom (realGroupHom (g i)) (realGroupHom_smooth (g i))).toLinearMap.range =
        (J_I i).val.toSubmodule.map D_M.incl.toLinearMap := by
    change (homLieDifferential (I := Chart (H i)) (J := Chart M) (realGroupHom (g i))).toLinearMap.range = _
    exact (hdRange i).trans (hImage i)
  have hdInj' (i : J) :
      Function.Injective (homLieHom (realGroupHom (g i)) (realGroupHom_smooth (g i))) := by
    change Function.Injective (homLieDifferential (I := Chart (H i)) (J := Chart M) (realGroupHom (g i)))
    exact hdInj i
  have hTransport := @originalLevi_componentMaps_on_real_subgroup J E_L
    inferInstance inferInstance inferInstance G inferInstance inferInstance L hClosed
    (inferInstanceAs (Smooth M.X.hom)) H hHAff hHSm g cLR lLR hLR J_I hgFin hdInj' hgRange
  obtain ⟨J_L, hu, r, hdr, hgPoint, huFin, huInj, huRange⟩ := hTransport
  intro J_R D_R d_R
  let eL := originalRealSubgroup_realPointsEquiv G L hClosed
  let u (i : J) : RP (H i) →* L_R := eL.toMonoidHom.comp (realGroupHom (g i))
  have huKer (i : J) : (u i).ker ≤ Subgroup.center (RP (H i)) := by
    change (eL.toMonoidHom.comp (realGroupHom (g i))).ker ≤ _
    rw [MonoidHom.ker_comp_of_injective _ _ eL.injective]
    exact hgKer i
  have hdr' : d_R.comp r.toLieHom = d := hdr
  obtain ⟨hdRi, hdRange⟩ := lieHom_injective_and_range_of_equiv r d d_R hdi hdr'
  have hdR : d_R.toLinearMap.range = (imaginaryParameterCentralizer a ν).toSubmodule := hdRange.trans hd
  let : FiniteDimensional ℝ J_R := inferInstanceAs (FiniteDimensional ℝ E_L)
  have hradR : HasCentralRadical ℝ J_R := hasCentralRadical_of_lieEquiv r hradM
  obtain ⟨e, heRoot⟩ := hRetained
  have hRankOne (i : J) (α : (ΔH i).support) :
      (L_R.subtype.comp (u i)).comp (q i α) = p (e ⟨i, α⟩).val.val := by
    let k : E i := (b i).symm α
    let k' := (componentEquiv i).symm k
    have hk : ((componentEquiv i).trans (b i)) k' = α :=
      (congrArg (b i) ((componentEquiv i).apply_symm_apply k)).trans
        ((b i).apply_symm_apply α)
    have hLabel : (e ⟨i, α⟩).val.val = k'.val.val := heRoot i α
    have hLeft : (L_R.subtype.comp (u i)).comp (q i α) =
        (realGroupHom (g i ≫ L.arrow)).comp (q i α) :=
      congrArg (fun v : RP (H i) →* RP G ↦ v.comp (q i α)) (hgPoint i)
    exact hLeft.trans
      ((congrArg (fun β : (ΔH i).support ↦ (realGroupHom (g i ≫ L.arrow)).comp (q i β))
        hk.symm).trans ((hSL₂ i k').trans (congrArg p hLabel.symm)))
  refine ⟨hfin, hradR, hdRi, hdR, ?_⟩
  refine ⟨J_L, u, g, hu, ?_⟩
  refine ⟨hgPoint, huKer, huFin, huInj, huRange, ?_⟩
  exact ⟨e, heRoot, hRankOne⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 8500000 in
/-- The prescribed algebraic component maps give the exact original
simple Borel and compact subgroups, and lift the action of the ambient
compact Cartan. All these assertions use the same component maps and
the same simple-root identifications.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_originalLevi_componentMaps_with_inducing_subgroups
    {E_L E_B : Type} [NormedAddCommGroup E_L] [NormedSpace ℝ E_L] [FiniteDimensional ℝ E_L]
    [NormedAddCommGroup E_B] [NormedSpace ℝ E_B] [CompleteSpace E_B] [FiniteDimensional ℝ E_B]
    (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
    [FiniteDimensional ℝ (Tangent G)] [IsKilling ℝ (Tangent G)]
    (A : Subobject G) (hA : IsClosedSubgroupScheme G A)
    (hSplit : IsSplitTorus ℝ (A : Grp (Over (Spec R))))
    (B : Subgroup (RP G)) [ChartedSpace E_B B] [LieGroup 𝓘(ℝ, E_B) ∞ B]
    (hB : ContMDiff 𝓘(ℝ, E_B) (Chart G) ∞ B.subtype)
    (θ : MulAut (RP G)) (hθ : ContMDiff (Chart G) (Chart G) ∞ θ)
    (hθi : ContMDiff (Chart G) (Chart G) ∞ θ.symm)
    (hθC : IsCartanInvolution (mulAutDifferential θ hθ hθi))
    (hA_B : borelThetaIntersection θ B = subgroupSchemePoints G A S)
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (Tangent G)]
    (hneg : ∀ x : a, mulAutDifferential θ hθ hθi (x : Tangent G) = -(x : Tangent G))
    (ν : a →ₗ[ℝ] ℂ)
    (L : Subobject G) [IsAffine (L : Grp (Over (Spec R))).X.left]
    [Smooth (L : Grp (Over (Spec R))).X.hom]
    (hL : L = algebraicRealPointCentralizer G
      (lieGroupExp (I := Chart G) (imaginaryParameterElement a ν : Tangent G)))
    (φ : a.root → sl →ₗ⁅ℝ⁆ Tangent G) (hφ : ∀ α, φ α ≠ 0)
    (hφE : ∀ α, φ α sl2E ∈ weightSpace (Tangent G) (α.val : a → ℝ))
    (hφτ : ∀ α X, φ α (sl2NegativeTranspose X) = mulAutDifferential θ hθ hθi (φ α X))
    (p : a.root → SL →* RP G) (hp : ∀ α, ContMDiff IS (Chart G) ∞ (p α))
    (hdp : ∀ α (X : GroupLieAlgebra IS SL),
      homLieDifferential (I := IS) (J := Chart G) (p α) X = φ α (sl2TangentLieEquiv X))
    (Δ : (IsKilling.rootSystem a).Base) (hdom : ∀ α ∈ Δ.support, 0 ≤ (ν (IsKilling.coroot α.val)).im)
    (Y : a) (hY : ∀ α : Δ.support, 0 < α.val.val Y)
    (hBRange : (homLieHom B.subtype hB).toLinearMap.range =
      a.toSubmodule ⊔ ⨆ α : {α : a.root // 0 < α.val Y}, (rootSpace a α.val.val).toSubmodule) :
    let K := cartanFixedSubgroup θ
    let T : Set a.root := {α ∈ Δ.support | (ν (IsKilling.coroot α.val)).im = 0}
    let rel := fun x y : T ↦ x ≠ y ∧ (IsKilling.rootSystem a).pairing x y ≠ 0
    let s := Relation.EqvGen.setoid rel
    let J := Quotient s
    let E (i : J) : Set T := {x | Quotient.mk s x = i}
    let L_R := subgroupSchemePoints G L S
    let : IsClosedImmersion A.arrow.hom.hom.left := hA
    let : IsAffine (A : Grp (Over (Spec R))).X.left := isAffine_of_isAffineHom A.arrow.hom.hom.left
    let : Smooth (A : Grp (Over (Spec R))).X.hom := hSplit.smooth
    (homLieDifferential (I := Chart (A : Grp (Over (Spec R)))) (J := Chart G)
      (realGroupHom A.arrow)).toLinearMap.range = a.toSubmodule →
    ∀ [ChartedSpace E_L L_R] [LieGroup 𝓘(ℝ, E_L) ∞ L_R]
      (hLR : ContMDiff 𝓘(ℝ, E_L) (Chart G) ∞ L_R.subtype)
      (H : J → Grp (Over (Spec R)))
      [∀ i, IsAffine (H i).X.left] [∀ i, Smooth (H i).X.hom] [∀ i, GeometricallyConnected (H i).X.hom]
      [∀ i, ConnectedSpace (RP (H i))] [∀ i, FiniteDimensional ℝ (Tangent (H i))]
      [∀ i, IsKilling ℝ (Tangent (H i))] [∀ i, IsSimple ℝ (Tangent (H i))]
      (A_H : ∀ i, Subobject (H i)) (hA_H : ∀ i, IsClosedSubgroupScheme (H i) (A_H i))
      (hSplit_H : ∀ i, IsSplitTorus ℝ (A_H i : Grp (Over (Spec R))))
      (θ_H : ∀ i, MulAut (RP (H i)))
      (hθ_H : ∀ i, ContMDiff (Chart (H i)) (Chart (H i)) ∞ (θ_H i))
      (hθi_H : ∀ i, ContMDiff (Chart (H i)) (Chart (H i)) ∞ (θ_H i).symm)
      (B_H : ∀ i, Subgroup (RP (H i))) (hAB_H : ∀ i,
        borelThetaIntersection (θ_H i) (B_H i) = subgroupSchemePoints (H i) (A_H i) S)
      (aH : ∀ i, LieSubalgebra ℝ (Tangent (H i))) [∀ i, (aH i).IsCartanSubalgebra]
      [∀ i, IsTriangularizable ℝ (aH i) (Tangent (H i))]
      (ΔH : ∀ i, (IsKilling.rootSystem (aH i)).Base) (b : ∀ i, E i ≃ (ΔH i).support)
      (YH : ∀ i, aH i) (hYH : ∀ i (α : (ΔH i).support), 0 < α.val.val (YH i))
      (ψ : ∀ i, (ΔH i).support → sl →ₗ⁅ℝ⁆ Tangent (H i))
      (q : ∀ i, (ΔH i).support → SL →* RP (H i)),
    (∀ i, IsAlgebraicallySimplyConnected ℝ (H i).X.left) →
    (∀ i, Finite (Subgroup.center (RP (H i)))) →
    (∀ i (k l : E i), (IsKilling.rootSystem (aH i)).pairing (b i k) (b i l) =
      (IsKilling.rootSystem a).pairing k.val.val l.val.val) →
    (∀ i k, ψ i k ≠ 0) →
    (∀ i k, ψ i k sl2E ∈ rootSpace (aH i) (k.val.val : aH i → ℝ)) →
    (∀ i k, ψ i k sl2F ∈ rootSpace (aH i) (-k.val.val : Weight ℝ (aH i) (Tangent (H i)))) →
    (∀ i k X, ψ i k (sl2NegativeTranspose X) = mulAutDifferential (θ_H i) (hθ_H i) (hθi_H i) (ψ i k X)) →
    (∀ i k, ContMDiff IS (Chart (H i)) ∞ (q i k)) →
    (∀ i k (X : GroupLieAlgebra IS SL),
      homLieDifferential (I := IS) (J := Chart (H i)) (q i k) X = ψ i k (sl2TangentLieEquiv X)) →
    (∀ i,
      let : IsClosedImmersion (A_H i).arrow.hom.hom.left := hA_H i
      let : IsAffine (A_H i : Grp (Over (Spec R))).X.left :=
        isAffine_of_isAffineHom (A_H i).arrow.hom.hom.left
      let : Smooth (A_H i : Grp (Over (Spec R))).X.hom := (hSplit_H i).smooth
      (homLieDifferential (I := Chart (A_H i : Grp (Over (Spec R)))) (J := Chart (H i))
        (realGroupHom (A_H i).arrow)).toLinearMap.range = (aH i).toSubmodule) →
    let K_H i := cartanFixedSubgroup (θ_H i)
    ∀ {E_H : J → Type}
      [∀ i, NormedAddCommGroup (E_H i)] [∀ i, NormedSpace ℝ (E_H i)]
      [∀ i, CompleteSpace (E_H i)] [∀ i, FiniteDimensional ℝ (E_H i)]
      [∀ i, ChartedSpace (E_H i) (B_H i)] [∀ i, LieGroup 𝓘(ℝ, E_H i) ∞ (B_H i)]
      (hBH : ∀ i, ContMDiff 𝓘(ℝ, E_H i) (Chart (H i)) ∞ (B_H i).subtype),
    (∀ i, (homLieHom (B_H i).subtype (hBH i)).toLinearMap.range = (aH i).toSubmodule ⊔
      ⨆ α : {α : (aH i).root // 0 < α.val (YH i)}, (rootSpace (aH i) α.val.val).toSubmodule) →
    ∀ [DiscreteTopology ↥(B ⊓ K)] [∀ i, DiscreteTopology ↥(B_H i ⊓ K_H i)] [∀ i, CompactSpace (K_H i)]
      (m : B →* ↥(B ⊓ K)) (m_H : ∀ i, B_H i →* ↥(B_H i ⊓ K_H i))
      [∀ i, SimplyConnectedSpace (m_H i).ker] [∀ i, LocallyPathConnectedSpace (m_H i).ker],
    Continuous m → (∀ i, Continuous (m_H i)) → (∀ z, m (Subgroup.inclusion inf_le_left z) = z) →
    (∀ i z, m_H i (Subgroup.inclusion inf_le_left z) = z) →
    (∀ i (x : RP (H i)), ∃ u : (m_H i).ker, ∃ k : K_H i, ((u : B_H i) : RP (H i)) * (k : RP (H i)) = x) →
    (∀ i, Subgroup.center (RP (H i)) ≤ K_H i) →
    let J_R := GroupLieAlgebra 𝓘(ℝ, E_L) L_R
    let D_R := derivedSeries ℝ J_R 1
    let d_R := homLieHom L_R.subtype hLR
    Finite J ∧ HasCentralRadical ℝ J_R ∧
    Function.Injective d_R ∧ d_R.toLinearMap.range = (imaginaryParameterCentralizer a ν).toSubmodule ∧
    ∃ (j : J ≃ {I : LieIdeal ℝ D_R // IsAtom I}) (u : ∀ i, RP (H i) →* L_R)
      (F : ∀ i, H i ⟶ (L : Grp (Over (Spec R)))) (hu : ∀ i, ContMDiff (Chart (H i)) 𝓘(ℝ, E_L) ∞ (u i)),
      let f i := L_R.subtype.comp (u i)
      (∀ i, f i = realGroupHom (F i ≫ L.arrow)) ∧ (∀ i, Finite (u i).ker) ∧
      (∀ i, Function.Injective (homLieHom (u i) (hu i))) ∧
      (∀ i, (homLieHom (u i) (hu i)).toLinearMap.range = (j i).val.toSubmodule.map D_R.incl.toLinearMap) ∧
      ∃ e : (Σ i : J, (ΔH i).support) ≃ {α : Δ.support // (ν (IsKilling.coroot α.val.val)).im = 0},
        (∀ i α, (e ⟨i, α⟩).val.val = ((b i).symm α).val.val) ∧
        (∀ i α, (f i).comp (q i α) = p (e ⟨i, α⟩).val.val) ∧
        (∀ i, B.comap (f i) = B_H i ∧ K.comap (f i) = K_H i ∧
          B_H i ⊓ K_H i = Subgroup.centralizer
            (exponentialSubgroup (M := Chart (H i)) (aH i).toSubmodule : Set (RP (H i))) ⊓ K_H i ∧
           Finite ↥(B_H i ⊓ K_H i) ∧
             ∀ z : ↥(B_H i ⊓ K_H i), z ^ (2 : ℕ) = (1 : ↥(B_H i ⊓ K_H i))) ∧
        ∀ i (x : ↥(B ⊓ K)), ∃ v : RP (H i) ≃ₜ* RP (H i), ∀ y,
          f i (v y) = (x : RP G) * f i y * (x : RP G)⁻¹ := by
  classical
  intro K T rel s J E L_R iA aA sA ha _ _ hLR H _ _ _ _ _ _ _ A_H hA_H hSplit_H θ_H hθ_H hθi_H B_H hAB_H
    aH _ _ ΔH b YH hYH ψ q hH hcenter hpair hψ hψE hψF hψτ hq hdq hTor K_H E_H _ _ _ _ _ _ hBH
    hBHRange _ _ _ m m_H _ _ hm hm_H hret hret_H hUK hcentK J_R D_R d_R
  let := iA
  let := aA
  let := sA
  have hMaps := exists_originalLevi_componentMaps (E_L := E_L)
    G (A : Grp (Over (Spec R))) A.arrow hSplit a ha ν L hL
    (mulAutDifferential θ hθ hθi) hθC hneg φ hφ hφE hφτ p hp hdp Δ hdom
  dsimp only at hMaps
  obtain ⟨hfin, hrad, hdi, hLr, j, u, F, hu, hf, hker, huFin, hui, huRange, e, he, hmaps⟩ :=
    hMaps hLR H aH ΔH b ψ q hH hcenter hpair hψ hψE hψF hq hdq
  let f (i : J) : RP (H i) →* RP G := L_R.subtype.comp (u i)
  let F_G (i : J) : H i ⟶ G := F i ≫ L.arrow
  have hfG (i : J) : realGroupHom (F_G i) = f i := (hf i).symm
  have hFker (i : J) : (realGroupHom (F_G i)).ker = (u i).ker :=
    (congrArg MonoidHom.ker (hfG i)).trans
      (MonoidHom.ker_comp_of_injective _ _ L_R.subtype_injective)
  have hFmaps (i : J) (α : (ΔH i).support) :
      (realGroupHom (F_G i)).comp (q i α) = p (e ⟨i, α⟩).val.val :=
    (congrArg (fun v : RP (H i) →* RP G ↦ v.comp (q i α)) (hfG i)).trans (hmaps i α)
  have hFdi (i : J) : Function.Injective (homLieHom (realGroupHom (F_G i)) (realGroupHom_smooth (F_G i))) := by
    have h := (congrArg (homLieDifferential (I := Chart (H i)) (J := Chart G)) (hfG i)).trans
      (homLieDifferential_comp (u i) L_R.subtype (hu i) hLR)
    change Function.Injective (homLieDifferential (I := Chart (H i)) (J := Chart G) (realGroupHom (F_G i)))
    rw [h]
    exact hdi.comp (hui i)
  have hα (i : J) (α : (ΔH i).support) : 0 < (e ⟨i, α⟩).val.val.val Y := hY (e ⟨i, α⟩).val
  have hφH (α : a.root) : φ α sl2H ∈ a := by
    rw [cartan_root_hom_H_eq_coroot a (mulAutDifferential θ hθ hθi) hneg α (φ α)
      (hφ α) (hφE α) (hφτ α)]
    exact (IsKilling.coroot α.val).property
  have hφF (α : a.root) : φ α sl2F ∈ rootSpace a (-α.val : Weight ℝ a (Tangent G)) :=
    cartan_root_hom_F_mem_rootSpace a (mulAutDifferential θ hθ hθi) hneg α (φ α) (hφE α) (hφτ α)
  refine ⟨hfin, hrad, hdi, hLr, j, u, F, hu, hf, huFin, hui, huRange, e, he, hmaps, ?_, ?_⟩
  · intro i
    let : Finite (realGroupHom (F_G i)).ker := by rw [hFker i]; exact huFin i
    have hkerK : (realGroupHom (F_G i)).ker ≤ K_H i := by rw [hFker i]; exact (hker i).trans (hcentK i)
    have h := originalLeviFactor_borel_compact_comaps_of_rankOne G (H i) A (A_H i) hA (hA_H i)
      hSplit (hSplit_H i) θ (θ_H i) hθ hθi (hθ_H i) (hθi_H i) B (B_H i) hA_B (hAB_H i)
      hB (hBH i) (F_G i) a (aH i) (ΔH i) (fun α ↦ (e ⟨i, α⟩).val.val) (YH i) (hYH i) Y (hα i)
      (ψ i) φ (hψ i) (hψE i) (hψF i) hφH hφE (hψτ i) hφτ (q i) p (hq i) (hdq i) hdp (hFmaps i)
      hBRange (hBHRange i) ha (hTor i) m (m_H i) hm (hm_H i) hret (hret_H i) (hUK i) hkerK
    exact ⟨(congrArg B.comap (hfG i).symm).trans h.1,
      (congrArg K.comap (hfG i).symm).trans h.2.1, h.2.2⟩
  · intro i x
    obtain ⟨v, hv⟩ := exists_originalLeviFactor_compactCartan_conjugation (H i) G (hH i) A hA hSplit B θ hA_B
      (F_G i) a (aH i) (ΔH i) (fun α ↦ (e ⟨i, α⟩).val.val) (ψ i) (hψ i) (hψE i) (hψF i) φ
      (fun α ↦ weightSpace_le_genWeightSpace _ _ (hφE α)) hφF p (q i) hp (hq i) hdp (hdq i)
      (hFmaps i) (hFdi i) ha x
    exact ⟨v, fun y ↦ by simpa only [hfG i] using hv y⟩

end Langlands.RealCoveringGroups

