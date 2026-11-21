import LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryLeviComponents
import LanglandsLean.AlgebraicGeometry.RealPointsClosedImmersion
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanInvolutionTransport
import TauCeti.Geometry.Lie.AutomaticSmoothness

/-! # The Borel component factorization on the ambient real Levi subgroup -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme LieAlgebra LieModule Topology
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj
  originalCompactComponentsSmooth originalCompactComponentsTopology originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsRegularity originalCompactComponentsT2
  originalCompactComponentsFinite originalCompactComponentsAlgClosure
  intersectionTopologicalGroup

local notation "S" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The Borel component factorization holds on the image of the
algebraic exponential centralizer inside the original real point group.

Blueprint: unitary_shimura.imaginary_levi_components
-/
theorem exists_originalRealLevi_borel_mul_identityComponent
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    (T : Subobject G) (hT : IsGeometricMaximalTorus ℝ ℂ G T)
    (hSplit : IsSplitTorus ℝ (T : Grp (Over S)))
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (pt ⟶ G.X)) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hθ : ContMDiff (Chart G) (Chart G) ∞ θ)
    (hθi : ContMDiff (Chart G) (Chart G) ∞ θ.symm)
    (B : Subgroup (pt ⟶ G.X)) (hB : borelThetaIntersection θ B = subgroupSchemePoints G T pt)
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)] (H : a)
    (hneg : mulAutDifferential θ hθ hθi (H : Tangent G) = -(H : Tangent G)) :
    let A := (T : Grp (Over S))
    let : IsClosedImmersion T.arrow.hom.hom.left := hT.1
    let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    let : Smooth A.X.hom := hSplit.smooth
    (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
      (realGroupHom T.arrow)).toLinearMap.range = a.toSubmodule →
    let C := algebraicRealPointCentralizer G (lieGroupExp (I := Chart G) (H : Tangent G))
    let L := subgroupSchemePoints G C pt
    ∀ g : L, ∃ b : B.comap L.subtype, ∃ z : Subgroup.connectedComponentOfOne L,
      (b : L) * (z : L) = g := by
  intro A _ _ _ ha C L
  let J := (C : Grp (Over S))
  let : IsClosedImmersion C.arrow.hom.hom.left := isClosedSubgroupScheme_algebraicRealPointCentralizer G _
  let : IsAffine J.X.left := isAffine_of_isAffineHom C.arrow.hom.hom.left
  let : IsTopologicalGroup (pt ⟶ J.X) := realPoints_isTopologicalGroup (G := J.X.left)
  have hprod := exists_borel_mul_identityComponent_algebraicExpCentralizer
    G T hT hSplit ϑ hϑ θ hreal hc hθ hθi B hB a H hneg ha
  let j := realGroupHom C.arrow
  let f : (pt ⟶ J.X) →* L := j.rangeRestrict
  have hj : Continuous j := continuous_realPoints_postcomp C.arrow.hom.hom
  have hf : Continuous f := hj.subtype_mk _
  intro g
  obtain ⟨x, rfl⟩ := j.rangeRestrict_surjective g
  obtain ⟨b, z, hbz⟩ := hprod x
  have hz : f (z : pt ⟶ J.X) ∈ Subgroup.connectedComponentOfOne L := by
    change f (z : pt ⟶ J.X) ∈ connectedComponent (1 : L)
    simpa only [map_one] using hf.mapsTo_connectedComponent (1 : pt ⟶ J.X) z.property
  refine ⟨⟨f b, b.property⟩, ⟨f z, hz⟩, ?_⟩
  change f (b : pt ⟶ J.X) * f (z : pt ⟶ J.X) = f x
  rw [← map_mul, hbz]

set_option backward.isDefEq.respectTransparency false in
/-- The closed inclusion identifies the real points of the algebraic
subgroup with its image as a topological group.

Blueprint: unitary_shimura.imaginary_levi_components
-/
def originalRealSubgroup_realPointsEquiv
    (G : Grp (Over S)) [IsAffine G.X.left]
    (M : Subobject G) (hM : IsClosedSubgroupScheme G M) :
    let J := (M : Grp (Over S))
    let : IsClosedImmersion M.arrow.hom.hom.left := hM
    let : IsAffine J.X.left := isAffine_of_isAffineHom M.arrow.hom.hom.left
    (pt ⟶ J.X) ≃ₜ* subgroupSchemePoints G M pt := by
  intro J hMi hJa
  let := hMi
  let := hJa
  let i := realGroupHom M.arrow
  have hi : IsClosedEmbedding (i : (pt ⟶ J.X) → (pt ⟶ G.X)) :=
    isClosedEmbedding_realPoints_closedImmersion M.arrow.hom.hom
  have hiR : Set.range (i : (pt ⟶ J.X) → (pt ⟶ G.X)) =
      (subgroupSchemePoints G M pt : Set (pt ⟶ G.X)) := rfl
  let e := hi.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hiR)
  exact { e with map_mul' := fun x y ↦ Subtype.ext (i.map_mul x y) }

set_option backward.isDefEq.respectTransparency false in
/-- Composing the canonical real-point equivalence with the subgroup
inclusion recovers the original algebraic inclusion on real points.

Blueprint: unitary_shimura.imaginary_levi_components
-/
theorem originalRealSubgroup_realPointsEquiv_apply
    (G : Grp (Over S)) [IsAffine G.X.left]
    (M : Subobject G) (hM : IsClosedSubgroupScheme G M)
    (x : pt ⟶ (M : Grp (Over S)).X) :
    (originalRealSubgroup_realPointsEquiv G M hM x : pt ⟶ G.X) = realGroupHom M.arrow x := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The canonical real-point equivalence is smooth in both directions
for the finite-dimensional Lie group structure on the ambient subgroup.

Blueprint: unitary_shimura.imaginary_levi_components
-/
theorem originalRealSubgroup_realPointsEquiv_smooth
    (G : Grp (Over S)) [IsAffine G.X.left]
    (M : Subobject G) (hM : IsClosedSubgroupScheme G M)
    (hS : Smooth (M : Grp (Over S)).X.hom)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    let J := (M : Grp (Over S))
    let : IsClosedImmersion M.arrow.hom.hom.left := hM
    let : IsAffine J.X.left := isAffine_of_isAffineHom M.arrow.hom.hom.left
    let : Smooth J.X.hom := hS
    let L := subgroupSchemePoints G M pt
    ∀ [ChartedSpace E L] [LieGroup 𝓘(ℝ, E) ∞ L],
      let e := originalRealSubgroup_realPointsEquiv G M hM
      ContMDiff (Chart J) 𝓘(ℝ, E) ∞ e ∧ ContMDiff 𝓘(ℝ, E) (Chart J) ∞ e.symm := by
  intro J hMi hJa hJs L _ _ e
  let := hMi
  let := hJa
  let := hJs
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact ⟨TauCeti.Lie.contMDiff_of_continuous_monoidHom e e.continuous,
    TauCeti.Lie.contMDiff_of_continuous_monoidHom e.symm e.symm.continuous⟩

set_option backward.isDefEq.respectTransparency false in
/-- The differential image of the real points of a closed subgroup scheme
is the differential image of the inclusion of its ambient point subgroup.

Blueprint: unitary_shimura.imaginary_levi_components
-/
theorem originalRealSubgroup_realDifferential_range
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    (M : Subobject G) (hM : IsClosedSubgroupScheme G M)
    [IsAffine (M : Grp (Over S)).X.left] [Smooth (M : Grp (Over S)).X.hom]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    let L := subgroupSchemePoints G M pt
    ∀ [ChartedSpace E L] [LieGroup 𝓘(ℝ, E) ∞ L],
    (h : ContMDiff 𝓘(ℝ, E) (Chart G) ∞ L.subtype) →
    (LieGroups.homLieDifferential (I := Chart (M : Grp (Over S))) (J := Chart G)
      (realGroupHom M.arrow)).toLinearMap.range =
      (LieGroups.homLieHom L.subtype h).toLinearMap.range := by
  intro L _ _ h
  let e := originalRealSubgroup_realPointsEquiv G M hM
  obtain ⟨he, heInv⟩ := originalRealSubgroup_realPointsEquiv_smooth (E := E) G M hM
    (inferInstance : Smooth (M : Grp (Over S)).X.hom)
  have hcomp : L.subtype.comp e.toMonoidHom = realGroupHom M.arrow :=
    MonoidHom.ext (originalRealSubgroup_realPointsEquiv_apply G M hM)
  have hid : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id L :=
    MonoidHom.ext e.apply_symm_apply
  have hsurj : Function.Surjective
      (LieGroups.homLieDifferential (I := Chart (M : Grp (Over S))) (J := 𝓘(ℝ, E))
        e.toMonoidHom) := by
    intro x
    refine ⟨LieGroups.homLieDifferential e.symm.toMonoidHom x, ?_⟩
    rw [← ContinuousLinearMap.comp_apply, ← LieGroups.homLieDifferential_comp _ _ heInv he,
      hid, LieGroups.homLieDifferential_id, ContinuousLinearMap.id_apply]
  rw [← hcomp, LieGroups.homLieDifferential_comp _ _ he h]
  exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj)

set_option backward.isDefEq.respectTransparency false in
/-- The covering of the real identity component of the algebraic Levi
is transported to the identity component of its actual ambient subgroup.
The kernel and the inverse images of ambient subgroups are preserved.

Blueprint: unitary_shimura.imaginary_levi_components
-/
theorem exists_originalRealLevi_connectedCover_of_algebraicLevi
    (G : Grp (Over S)) [IsAffine G.X.left]
    (M : Subobject G) (hM : IsClosedSubgroupScheme G M)
    {P : Type*} [Group P] [TopologicalSpace P] :
    let J := (M : Grp (Over S))
    let : IsClosedImmersion M.arrow.hom.hom.left := hM
    let : IsAffine J.X.left := isAffine_of_isAffineHom M.arrow.hom.hom.left
    let : IsTopologicalGroup (pt ⟶ G.X) := realPoints_isTopologicalGroup (G := G.X.left)
    let : IsTopologicalGroup (pt ⟶ J.X) := realPoints_isTopologicalGroup (G := J.X.left)
    let L := subgroupSchemePoints G M pt
    let J₀ := Subgroup.connectedComponentOfOne (pt ⟶ J.X)
    let L₀ := Subgroup.connectedComponentOfOne L
    ∀ (q : P →* J₀), Function.Surjective q → IsCoveringMap (q : P → J₀) →
      ∃ p : P →* L₀, Function.Surjective p ∧ IsCoveringMap (p : P → L₀) ∧
        p.ker = q.ker ∧
        (∀ x : P, ((p x : L) : pt ⟶ G.X) = realGroupHom M.arrow (q x : pt ⟶ J.X)) ∧
        ∀ W : Subgroup (pt ⟶ G.X),
          ((W.comap L.subtype).comap L₀.subtype).comap p =
            ((W.comap (realGroupHom M.arrow)).comap J₀.subtype).comap q := by
  intro J hMi hJa hG hJ L J₀ L₀ q hq hcov
  let := hMi
  let := hJa
  let := hG
  let := hJ
  let i := realGroupHom M.arrow
  let em := originalRealSubgroup_realPointsEquiv G M hM
  let e := em.toHomeomorph
  have he (x : J₀) : e (x : pt ⟶ J.X) ∈ L₀ := by
    change e (x : pt ⟶ J.X) ∈ connectedComponent (1 : L)
    have h1 : e 1 = (1 : L) := em.map_one
    simpa only [h1] using e.continuous.mapsTo_connectedComponent (1 : pt ⟶ J.X) x.property
  have hei (x : L₀) : e.symm (x : L) ∈ J₀ := by
    change e.symm (x : L) ∈ connectedComponent (1 : pt ⟶ J.X)
    have h1 : e.symm 1 = (1 : pt ⟶ J.X) := em.symm.map_one
    simpa only [h1] using e.symm.continuous.mapsTo_connectedComponent (1 : L) x.property
  let f₀ : J₀ →* L₀ := (em.toMonoidHom.comp J₀.subtype).codRestrict L₀ he
  let e₀ : J₀ ≃ₜ L₀ :=
    { toFun := f₀
      invFun := fun x ↦ ⟨e.symm (x : L), hei x⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply (x : pt ⟶ J.X))
      right_inv := fun x ↦ Subtype.ext (e.apply_symm_apply (x : L))
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  let p := f₀.comp q
  have hpoint (x : P) : ((p x : L) : pt ⟶ G.X) = i (q x : pt ⟶ J.X) := rfl
  refine ⟨p, e₀.surjective.comp hq, hcov.homeomorph_comp e₀,
    MonoidHom.ker_comp_of_injective q f₀ e₀.injective, hpoint, ?_⟩
  intro W
  ext x
  change ((p x : L) : pt ⟶ G.X) ∈ W ↔ i (q x : pt ⟶ J.X) ∈ W
  rw [hpoint]

private theorem exists_derivedSimpleIdealIndex_of_equiv
    {ι₀ J L : Type*} [LieRing J] [LieAlgebra ℝ J] [LieRing L] [LieAlgebra ℝ L]
    (r : J ≃ₗ⁅ℝ⁆ L) (index : ι₀ ≃ {I : LieIdeal ℝ (derivedSeries ℝ J 1) // IsAtom I}) :
    let D_J := derivedSeries ℝ J 1
    let D_L := derivedSeries ℝ L 1
    ∃ indexL : ι₀ ≃ {I : LieIdeal ℝ D_L // IsAtom I},
      ∀ i, ((index i).val.toSubmodule.map D_J.incl.toLinearMap).map r.toLinearEquiv.toLinearMap =
        (indexL i).val.toSubmodule.map D_L.incl.toLinearMap := by
  intro D_J D_L
  obtain ⟨rD, hrD⟩ := exists_derivedSeries_lieEquiv_of_lieEquiv r 1
  let ord : LieIdeal ℝ D_J ≃o LieIdeal ℝ D_L :=
    { toFun := LieIdeal.comap rD.symm.toLieHom
      invFun := LieIdeal.comap rD.toLieHom
      left_inv := fun I ↦ by
        ext X
        change (rD.symm (rD X) ∈ I ↔ X ∈ I)
        rw [rD.symm_apply_apply]
      right_inv := fun I ↦ by
        ext X
        change (rD (rD.symm X) ∈ I ↔ X ∈ I)
        rw [rD.apply_symm_apply]
      map_rel_iff' := by
        intro I J
        constructor
        · intro h X hX
          have hin : rD X ∈ LieIdeal.comap rD.symm.toLieHom I := by
            change rD.symm (rD X) ∈ I
            rwa [rD.symm_apply_apply]
          have hout : rD X ∈ LieIdeal.comap rD.symm.toLieHom J := h hin
          change rD.symm (rD X) ∈ J at hout
          rwa [rD.symm_apply_apply] at hout
        · exact fun h _ hx ↦ h hx }
  let indexL := index.trans (ord.toEquiv.subtypeEquiv (fun I ↦ (ord.isAtom_iff I).symm))
  refine ⟨indexL, fun i ↦ ?_⟩
  apply Submodule.ext
  intro Y
  constructor
  · rintro ⟨_, ⟨Z, hZ, rfl⟩, rfl⟩
    refine ⟨rD Z, ?_, hrD Z⟩
    change rD.symm (rD Z) ∈ (index i).val
    rwa [rD.symm_apply_apply]
  · rintro ⟨Z, hZ, rfl⟩
    refine ⟨D_J.incl (rD.symm Z), ⟨rD.symm Z, hZ, rfl⟩, ?_⟩
    change r ((rD.symm Z : D_J) : J) = (Z : L)
    rw [← hrD, rD.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- The prescribed algebraic factor morphisms induce maps into the actual
ambient Levi subgroup. The real-point equivalence transports the simple
ideals of the derived Lie algebra and the exact differential ranges of
these same maps. The ambient composites and finite kernels are preserved.

Blueprint: unitary_shimura.imaginary_levi_components
-/
theorem originalLevi_componentMaps_on_real_subgroup
    {ι₀ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    (M : Subobject G) (hM : IsClosedSubgroupScheme G M)
    (hS : Smooth (M : Grp (Over S)).X.hom)
    (H : ι₀ → Grp (Over S)) [∀ i, IsAffine (H i).X.left] [∀ i, Smooth (H i).X.hom]
    (g : ∀ i, H i ⟶ (M : Grp (Over S))) :
    let J := (M : Grp (Over S))
    letI : IsClosedImmersion M.arrow.hom.hom.left := hM
    letI : IsAffine J.X.left := isAffine_of_isAffineHom M.arrow.hom.hom.left
    letI : Smooth J.X.hom := hS
    let L := subgroupSchemePoints G M pt
    let D_J := derivedSeries ℝ (Tangent J) 1
    let e := originalRealSubgroup_realPointsEquiv G M hM
    let u (i : ι₀) := e.toMonoidHom.comp (realGroupHom (g i))
    ∀ [ChartedSpace E L] [LieGroup 𝓘(ℝ, E) ∞ L]
      (hL : ContMDiff 𝓘(ℝ, E) (Chart G) ∞ L.subtype)
      (index : ι₀ ≃ {I : LieIdeal ℝ D_J // IsAtom I}),
    (∀ i, Finite (realGroupHom (g i)).ker) →
    (∀ i, Function.Injective (LieGroups.homLieHom (realGroupHom (g i)) (realGroupHom_smooth (g i)))) →
    (∀ i, (LieGroups.homLieHom (realGroupHom (g i)) (realGroupHom_smooth (g i))).toLinearMap.range =
      (index i).val.toSubmodule.map D_J.incl.toLinearMap) →
    let D_L := derivedSeries ℝ (GroupLieAlgebra 𝓘(ℝ, E) L) 1
    ∃ (indexL : ι₀ ≃ {I : LieIdeal ℝ D_L // IsAtom I})
      (hu : ∀ i, ContMDiff (Chart (H i)) 𝓘(ℝ, E) ∞ (u i))
      (r : Tangent J ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E) L),
      (LieGroups.homLieHom L.subtype hL).comp r.toLieHom =
        LieGroups.homLieHom (realGroupHom M.arrow) (realGroupHom_smooth M.arrow) ∧
      (∀ i, L.subtype.comp (u i) = realGroupHom (g i ≫ M.arrow)) ∧
      (∀ i, Finite (u i).ker) ∧
      (∀ i, Function.Injective (LieGroups.homLieHom (u i) (hu i))) ∧
      ∀ i, (LieGroups.homLieHom (u i) (hu i)).toLinearMap.range =
        (indexL i).val.toSubmodule.map D_L.incl.toLinearMap := by
  intro J L D_J e u _ _ hL index hfin hdi hRange D_L
  let : IsClosedImmersion M.arrow.hom.hom.left := hM
  let : IsAffine J.X.left := isAffine_of_isAffineHom M.arrow.hom.hom.left
  let : Smooth J.X.hom := hS
  obtain ⟨he, heInv⟩ := originalRealSubgroup_realPointsEquiv_smooth (E := E) G M hM hS
  let de := LieGroups.homLieHom e.toMonoidHom he
  let deInv := LieGroups.homLieHom e.symm.toMonoidHom heInv
  have hleft : Function.LeftInverse deInv de := by
    intro X
    have hid : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id (pt ⟶ J.X) :=
      MonoidHom.ext e.symm_apply_apply
    exact (DFunLike.congr_fun (LieGroups.homLieDifferential_comp _ _ he heInv) X).symm.trans
      ((congrArg (fun f ↦ LieGroups.homLieDifferential (I := Chart J) (J := Chart J) f X) hid).trans
        (DFunLike.congr_fun (LieGroups.homLieDifferential_id (I := Chart J)) X))
  have hright : Function.RightInverse deInv de := by
    intro X
    have hid : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id L :=
      MonoidHom.ext e.apply_symm_apply
    exact (DFunLike.congr_fun (LieGroups.homLieDifferential_comp _ _ heInv he) X).symm.trans
      ((congrArg (fun f ↦ LieGroups.homLieDifferential (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E)) f X) hid).trans
        (DFunLike.congr_fun (LieGroups.homLieDifferential_id (I := 𝓘(ℝ, E))) X))
  let r := LieEquiv.ofBijective de ⟨hleft.injective, hright.surjective⟩
  obtain ⟨indexL, hindexL⟩ := exists_derivedSimpleIdealIndex_of_equiv r index
  have heComp : L.subtype.comp e.toMonoidHom = realGroupHom M.arrow :=
    MonoidHom.ext (originalRealSubgroup_realPointsEquiv_apply G M hM)
  have hdComp : (LieGroups.homLieHom L.subtype hL).comp r.toLieHom =
      LieGroups.homLieHom (realGroupHom M.arrow) (realGroupHom_smooth M.arrow) := by
    apply LieHom.ext
    intro X
    exact (DFunLike.congr_fun (LieGroups.homLieDifferential_comp _ _ he hL) X).symm.trans
      (congrArg (fun f ↦ LieGroups.homLieDifferential (I := Chart J) (J := Chart G) f X) heComp)
  let hu (i : ι₀) : ContMDiff (Chart (H i)) 𝓘(ℝ, E) ∞ (u i) :=
    he.comp (realGroupHom_smooth (g i))
  have hdu (i : ι₀) (X : Tangent (H i)) :
      LieGroups.homLieHom (u i) (hu i) X =
        r (LieGroups.homLieHom (realGroupHom (g i)) (realGroupHom_smooth (g i)) X) := by
    exact DFunLike.congr_fun
      (LieGroups.homLieDifferential_comp (realGroupHom (g i)) e.toMonoidHom
        (realGroupHom_smooth (g i)) he) X
  refine ⟨indexL, hu, r, hdComp, ?_, ?_, ?_, ?_⟩
  · intro i
    apply MonoidHom.ext
    intro x
    change (L.subtype.comp e.toMonoidHom) (realGroupHom (g i) x) =
      realGroupHom (g i ≫ M.arrow) x
    rw [heComp]
    change (x ≫ (g i).hom.hom) ≫ M.arrow.hom.hom = x ≫ (g i ≫ M.arrow).hom.hom
    rw [Category.assoc, Grp.comp_hom_hom]
  · intro i
    change Finite (e.toMonoidHom.comp (realGroupHom (g i))).ker
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective]
    exact hfin i
  · intro i X Y h
    exact hdi i (r.injective ((hdu i X).symm.trans (h.trans (hdu i Y))))
  · intro i
    have hcomp : LieGroups.homLieHom (u i) (hu i) = r.toLieHom.comp
        (LieGroups.homLieHom (realGroupHom (g i)) (realGroupHom_smooth (g i))) :=
      LieHom.ext (hdu i)
    rw [hcomp]
    change (r.toLinearEquiv.toLinearMap.comp
        (LieGroups.homLieHom (realGroupHom (g i)) (realGroupHom_smooth (g i))).toLinearMap).range = _
    exact (LinearMap.range_comp _ _).trans
      ((congrArg (Submodule.map r.toLinearEquiv.toLinearMap) (hRange i)).trans (hindexL i))

end Langlands.RealCoveringGroups
