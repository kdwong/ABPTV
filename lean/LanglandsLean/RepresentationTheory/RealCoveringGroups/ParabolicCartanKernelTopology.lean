import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitTorusLogarithm
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupHomSmooth
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiltrationKernelTopology
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InducingKernelTopology
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitTorusFactorRetraction
import LanglandsLean.AlgebraicGroups.Tori.SplitTorusSmooth

/-!
# The original inducing factors and their kernel topology

The original finite Cartan projection and split logarithm retain the
factor and component identities. The torus and unipotent kernel theorems
give a product homeomorphism for this same inducing kernel, proving its
contractibility and connectedness properties. The original compact
Cartan retraction is also a conclusion for these same factors.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.AlgebraicGeometry Langlands.Tori

namespace Langlands.RealCoveringGroups

/-!
## The kernel of the original split Cartan projection

The original torus exponential and split logarithm give a homeomorphism
between the entire original torus Lie algebra and the finite-projection
kernel. Contractibility and the two connectedness properties are therefore
conclusions. All split central directions are retained.

`Multiplicative` writes the additive logarithm as a group homomorphism.
-/

section

open scoped CategoryTheory.MonObj Topology ContDiff Manifold

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "V" T:arg => (Fin (realPointsDimension (Over.left (Grp.X T))) → ℝ)
local notation "Chart" T:arg => 𝓘(ℝ, V T)

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj originalCompactComponentsTopology
  RealGroupPoints.topologicalGroup RealGroupPoints.smoothHom originalCompactComponentsCharted originalCompactComponentsLieGroup
  originalCompactComponentsT2

section Kernel

variable (T : Grp (Over S)) (hT : IsSplitTorus ℝ T)
  [IsAffine T.X.left] [Smooth (T.X.left ↘ S)]
  {G : Type*} [Group G] [TopologicalSpace G] (M : Subgroup G) [DiscreteTopology M]
  (j : (pt ⟶ T.X) →* G) (hj : Function.Injective j)
  (m : (pt ⟶ T.X) →* M) (hm : Continuous m)
  (logA : (pt ⟶ T.X) →* Multiplicative (GroupLieAlgebra (Chart T) (pt ⟶ T.X)))
  (hlog : ContMDiff (Chart T) 𝓘(ℝ, V T) ∞
    (fun t ↦ LieGroups.lieAlgebraModelEquiv (I := Chart T) (G := pt ⟶ T.X)
      (logA t).toAdd))
  (hfactor : ∀ t, (m t : G) * j (lieGroupExp (I := Chart T) (logA t).toAdd) = j t)

local notation "𝔱" => GroupLieAlgebra (Chart T) (pt ⟶ T.X)

include hT hj hm hlog hfactor

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- The original exponential identifies the full split torus Lie algebra
homeomorphically with the kernel of its prescribed finite projection.
The inverse is the original split logarithm.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_homeomorph_splitTorus_projection_ker :
    ∃ e : 𝔱 ≃ₜ m.ker,
      (∀ X, (e X : pt ⟶ T.X) = lieGroupExp (I := Chart T) X) ∧
      ∀ t, e.symm t = (logA t).toAdd := by
  let c := LieGroups.lieAlgebraModelEquiv (I := Chart T) (G := pt ⟶ T.X)
  have hexp : Continuous (lieGroupExp (I := Chart T) (G := pt ⟶ T.X)) :=
    (contMDiff_lieGroupExp (I := Chart T) (G := pt ⟶ T.X)).continuous
  have hmexp (X : 𝔱) : m (lieGroupExp (I := Chart T) X) = 1 := by
    have hc : Continuous (fun v : V T ↦ m (lieGroupExp (I := Chart T) (c.symm v))) :=
      hm.comp (hexp.comp c.symm.continuous)
    have h := (inferInstance : PreconnectedSpace (V T)).constant
      (x := c X) (y := 0) hc
    simpa only [c.symm_apply_apply, map_zero, lieGroupExp_zero, map_one] using h
  let f (X : 𝔱) : m.ker := ⟨lieGroupExp (I := Chart T) X, hmexp X⟩
  let g (t : m.ker) : 𝔱 := (logA t).toAdd
  have hright (t : m.ker) : f (g t) = t := by
    apply Subtype.ext
    have h := hfactor (t : pt ⟶ T.X)
    rw [show m (t : pt ⟶ T.X) = 1 from t.property, Subgroup.coe_one, one_mul] at h
    exact hj h
  have hleft (X : 𝔱) : g (f X) = X := by
    apply injective_splitTorus_lieGroupExp T hT
    exact congrArg (fun t : m.ker ↦ (t : pt ⟶ T.X)) (hright (f X))
  have hg : Continuous g := by
    have h : Continuous (fun t : m.ker ↦ c.symm (c (logA t).toAdd)) :=
      c.symm.continuous.comp (hlog.continuous.comp
        (show Continuous (fun t : m.ker ↦ (t : pt ⟶ T.X)) from continuous_subtype_val))
    simpa only [Function.comp_def, c.symm_apply_apply] using h
  let e : 𝔱 ≃ₜ m.ker := {
    toFun := f
    invFun := g
    left_inv := hleft
    right_inv := hright
    continuous_toFun := hexp.subtype_mk _
    continuous_invFun := hg }
  exact ⟨e, (fun _ ↦ rfl), (fun _ ↦ rfl)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual finite Cartan projection kernel of the original split torus
is contractible, simply connected and locally path connected.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem splitTorus_projection_ker_topology :
    ContractibleSpace m.ker ∧ SimplyConnectedSpace m.ker ∧ LocallyPathConnectedSpace m.ker := by
  obtain ⟨e, _⟩ := exists_homeomorph_splitTorus_projection_ker T hT M j hj m hm logA hlog hfactor
  let c := LieGroups.lieAlgebraModelEquiv (I := Chart T) (G := pt ⟶ T.X)
  let : ContractibleSpace 𝔱 := c.toHomeomorph.contractibleSpace
  let : LocallyPathConnectedSpace 𝔱 := c.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let : ContractibleSpace m.ker := e.symm.contractibleSpace
  exact ⟨inferInstance, inferInstance, e.symm.isOpenEmbedding.locallyPathConnectedSpace⟩

end Kernel

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The original split Cartan logarithm and finite projection have their
original factor and component identities and a contractible, simply connected,
locally path-connected kernel. Discreteness of the actual compact Cartan is derived.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_splitCartan_logarithm_with_kernel_topology
    (G : Grp (Over S)) [IsAffine G.X.left] (P : Subobject G)
    [IsAffine (P : Grp (Over S)).X.left] [Smooth ((P : Grp (Over S)).X.left ↘ S)]
    (hP : IsClosedSubgroupScheme G P) (hT : IsSplitTorus ℝ (P : Grp _))
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (pt ⟶ G.X))
    (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom) (B : Subgroup (pt ⟶ G.X))
    (hA : borelThetaIntersection θ B = subgroupSchemePoints G P pt)
    [CompactSpace (cartanFixedSubgroup θ)] :
    let T : Grp (Over S) := P
    let j : (pt ⟶ T.X) →* (pt ⟶ G.X) :=
      ((yonedaGrp.map P.arrow).app (Opposite.op pt)).hom
    ∃ m : (pt ⟶ T.X) →* compactCartanIntersection θ B,
      ∃ logA : (pt ⟶ T.X) →* Multiplicative (GroupLieAlgebra (Chart T) (pt ⟶ T.X)),
        Continuous m ∧ ContMDiff (Chart T) 𝓘(ℝ, V T) ∞
          (fun t ↦ LieGroups.lieAlgebraModelEquiv (I := Chart T) (G := pt ⟶ T.X)
            (logA t).toAdd) ∧
        (∀ t, (m t : pt ⟶ G.X) * j (lieGroupExp (I := Chart T) (logA t).toAdd) = j t) ∧
        (∀ t, j t ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X) →
          (m t : pt ⟶ G.X) ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X)) ∧
        ContractibleSpace m.ker ∧ SimplyConnectedSpace m.ker ∧
          LocallyPathConnectedSpace m.ker := by
  dsimp only
  let T : Grp (Over S) := P
  let j : (pt ⟶ T.X) →* (pt ⟶ G.X) :=
    ((yonedaGrp.map P.arrow).app (Opposite.op pt)).hom
  let M := compactCartanIntersection θ B
  obtain ⟨hfin, _⟩ := compactCartanIntersection_finite_and_sq_eq_one G P hP hT θ B hA
  let : Finite M := hfin
  let : DiscreteTopology M := inferInstance
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : Mono P.arrow.hom.hom := Over.mono_of_mono_left P.arrow.hom.hom
  have hji : Function.Injective j := fun _ _ h ↦ (cancel_mono P.arrow.hom.hom).mp h
  obtain ⟨m, logA, hm, hlog, hfactor, hcomp⟩ :=
    exists_original_splitCartan_logarithm G P hP hT ϑ hϑ θ hreal B hA
  exact ⟨m, logA, hm, hlog, hfactor, hcomp,
    splitTorus_projection_ker_topology T hT M j hji m hm logA hlog hfactor⟩

end

open TauCeti Topology
open scoped CategoryTheory.MonObj ContDiff Manifold

set_option maxHeartbeats 1800000

local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R
local notation "pt" => specOver ℝ ℝ
local notation "V" T:arg => (Fin (realPointsDimension (Over.left (Grp.X T))) → ℝ)
local notation "Chart" T:arg => 𝓘(ℝ, V T)

open scoped RealGroupPoints
attribute [local instance] RealGroupPoints.topologicalGroup

set_option backward.isDefEq.respectTransparency false in
/-- The original inducing factors retain their actual factor and component
identities, retract onto the original compact Cartan, and have contractible,
simply connected and locally path-connected finite-projection kernel.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_filtration_inducing_factors_with_kernel_topology
    (G : Grp (Over S)) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (P Q : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over S))) (hQ : IsClosedSubgroupScheme G Q)
    [Smooth (Q : Grp (Over S)).X.hom]
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (pt ⟶ G.X))
    (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    [CompactSpace (cartanFixedSubgroup θ)]
    (hA : borelThetaIntersection θ (subgroupSchemePoints G Q pt) = subgroupSchemePoints G P pt)
    {d : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ d)
    [IsClosedImmersion f.hom.hom.left] (weights : Fin d → ℤ)
    (hpoints : ∀ (D : Type) [CommRing D] [Algebra ℝ D],
      subgroupSchemePoints G Q (specOver ℝ D) = cocharacterFiltrationAlgebraPoints f weights D)
    (c : Langlands.AlgebraicGeometry.𝔾ₘ R ⟶ G)
    (hc : ∀ u : ℝˣ,
      (generalLinearRealPointHom G.X.left d f (cocharacterRealMap c u) :
        Matrix (Fin d) (Fin d) ℝ) = Matrix.diagonal (fun i ↦ ((u ^ weights i : ℝˣ) : ℝ)))
    (s : (P : Grp (Over S)) ⟶ (Q : Grp (Over S)))
    (p : (Q : Grp (Over S)) ⟶ (P : Grp (Over S)))
    (hsp : s ≫ p = 𝟙 (P : Grp (Over S))) (hs : s ≫ Q.arrow = P.arrow)
    (hr : ∀ (D : Type) [CommRing D] [Algebra ℝ D]
      (x : specOver ℝ D ⟶ (Q : Grp (Over S)).X) (i k : Fin d),
      (generalLinearPointHom G.X.left d D f (x ≫ ((p ≫ s) ≫ Q.arrow).hom.hom)) i k =
        if weights i = weights k then
          (generalLinearPointHom G.X.left d D f (x ≫ Q.arrow.hom.hom)) i k else 0)
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (IB : ModelWithCorners ℝ E H)
    [ChartedSpace H (subgroupSchemePoints G Q pt)]
    [LieGroup IB ∞ (subgroupSchemePoints G Q pt)] :
    let B := subgroupSchemePoints G Q pt
    let M := compactCartanIntersection θ B
    let T : Grp (Over S) := P
    let : IsClosedImmersion P.arrow.hom.hom.left := hP
    let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T.X.hom := hT.smooth
    let i : (pt ⟶ (Q : Grp (Over S)).X) →* (pt ⟶ G.X) :=
      ((yonedaGrp.map Q.arrow).app (Opposite.op pt)).hom
    let j : (pt ⟶ T.X) →* (pt ⟶ G.X) :=
      ((yonedaGrp.map P.arrow).app (Opposite.op pt)).hom
    let pR : (pt ⟶ (Q : Grp (Over S)).X) →* (pt ⟶ T.X) :=
      ((yonedaGrp.map p).app (Opposite.op pt)).hom
    let tangentCoordinates := LieGroups.lieAlgebraModelEquiv (I := Chart T) (G := pt ⟶ T.X)
    ∃ m : B →* M, ∃ logA : B →* Multiplicative (V T),
      Continuous m ∧ ContMDiff IB 𝓘(ℝ, V T) ∞ (fun b ↦ (logA b).toAdd) ∧
      (∀ x : pt ⟶ (Q : Grp (Over S)).X,
        (m (i.rangeRestrict x) : pt ⟶ G.X) *
          j (lieGroupExp (I := Chart T)
            (tangentCoordinates.symm (logA (i.rangeRestrict x)).toAdd)) = j (pR x)) ∧
      (∀ b : B, (b : pt ⟶ G.X) ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X) →
        (m b : pt ⟶ G.X) ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X)) ∧
      (∀ x : M, m (Subgroup.inclusion
        ((compactCartanIntersection_eq θ B).le.trans inf_le_left) x) = x) ∧
      ContractibleSpace m.ker ∧ SimplyConnectedSpace m.ker ∧
        LocallyPathConnectedSpace m.ker := by
  dsimp only
  let T : Grp (Over S) := P
  let U : Grp (Over S) := Q
  let B := subgroupSchemePoints G Q pt
  let M := compactCartanIntersection θ B
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsClosedImmersion Q.arrow.hom.hom.left := hQ
  let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : IsAffine U.X.left := isAffine_of_isAffineHom Q.arrow.hom.hom.left
  let : Smooth T.X.hom := hT.smooth
  let : Smooth (T.X.left ↘ S) := inferInstanceAs (Smooth T.X.hom)
  let i : (pt ⟶ U.X) →* (pt ⟶ G.X) :=
    ((yonedaGrp.map Q.arrow).app (Opposite.op pt)).hom
  let j : (pt ⟶ T.X) →* (pt ⟶ G.X) :=
    ((yonedaGrp.map P.arrow).app (Opposite.op pt)).hom
  let pR : (pt ⟶ U.X) →* (pt ⟶ T.X) :=
    ((yonedaGrp.map p).app (Opposite.op pt)).hom
  have hi : IsClosedEmbedding i := isClosedEmbedding_realPoints_closedImmersion Q.arrow.hom.hom
  let e : B ≃* (pt ⟶ U.X) := (MonoidHom.ofInjective hi.injective).symm
  have hec : Continuous e := by
    let h : (pt ⟶ U.X) ≃ₜ B :=
      (MonoidHom.ofInjective hi.injective).toEquiv.toHomeomorphOfIsInducing
        (hi.toIsEmbedding.codRestrict (i.range : Set (pt ⟶ G.X))
          (fun x ↦ ⟨x, rfl⟩)).isInducing
    exact h.symm.continuous
  have hes : ContMDiff IB (Chart U) ∞ e :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom e.toMonoidHom hec
  have hps : ContMDiff (Chart U) (Chart T) ∞ pR := realGroupHom_smooth p
  obtain ⟨mT, logT, hmTc, hlogTs, hfactorT, hmTcomp, hTtop⟩ :=
    exists_original_splitCartan_logarithm_with_kernel_topology
      G P hP hT ϑ hϑ θ hreal B hA
  let tangentCoordinates := LieGroups.lieAlgebraModelEquiv (I := Chart T) (G := pt ⟶ T.X)
  let coordinateHom := tangentCoordinates.toLinearEquiv.toAddEquiv.toAddMonoidHom.toMultiplicative
  let projection := pR.comp e.toMonoidHom
  let m := mT.comp projection
  let logA := (coordinateHom.comp logT).comp projection
  have hmc : Continuous m := hmTc.comp (hps.continuous.comp hec)
  have hlogs : ContMDiff IB 𝓘(ℝ, V T) ∞ (fun b ↦ (logA b).toAdd) :=
    hlogTs.comp (hps.comp hes)
  let eHome : B ≃ₜ (pt ⟶ U.X) :=
    ((MonoidHom.ofInjective hi.injective).toEquiv.toHomeomorphOfIsInducing
      (hi.toIsEmbedding.codRestrict (i.range : Set (pt ⟶ G.X))
        (fun x ↦ ⟨x, rfl⟩)).isInducing).symm
  let sR : (pt ⟶ T.X) →* (pt ⟶ U.X) :=
    ((yonedaGrp.map s).app (Opposite.op pt)).hom
  let sB : (pt ⟶ T.X) →* B := e.symm.toMonoidHom.comp sR
  have hsBc : Continuous sB :=
    eHome.symm.continuous.comp (continuous_realPoints_postcomp s.hom.hom)
  have hprojection : Continuous projection := hps.continuous.comp hec
  have hsection (t : pt ⟶ T.X) : projection (sB t) = t := by
    change pR (e (e.symm (sR t))) = t
    rw [e.apply_symm_apply]
    change (t ≫ s.hom.hom) ≫ p.hom.hom = t
    rw [Category.assoc, ← Grp.comp_hom_hom, hsp]
    rfl
  obtain ⟨hQc, _, hQl⟩ := cocharacterFiltration_projection_ker_topology
    f weights Q hQ hpoints c hc T s p hsp hr
  let : ContractibleSpace pR.ker := hQc
  let : LocallyPathConnectedSpace pR.ker := hQl
  let eQ : projection.ker ≃ₜ pR.ker := eHome.subtype (fun _ ↦ Iff.rfl)
  let : ContractibleSpace projection.ker := eQ.contractibleSpace
  let : LocallyPathConnectedSpace projection.ker := eQ.isOpenEmbedding.locallyPathConnectedSpace
  let : ContractibleSpace mT.ker := hTtop.1
  let : LocallyPathConnectedSpace mT.ker := hTtop.2.2
  obtain ⟨eKernel, _⟩ := exists_homeomorph_ker_comp_of_section
    projection hprojection sB hsBc hsection mT
  let : ContractibleSpace m.ker := eKernel.contractibleSpace
  have htop : ContractibleSpace m.ker ∧ SimplyConnectedSpace m.ker ∧
      LocallyPathConnectedSpace m.ker :=
    ⟨inferInstance, inferInstance, eKernel.isOpenEmbedding.locallyPathConnectedSpace⟩
  have hj : Function.Injective j := by
    let : Mono P.arrow.hom.hom := Over.mono_of_mono_left P.arrow.hom.hom
    intro x y h
    exact (cancel_mono P.arrow.hom.hom).mp h
  have hMB : M ≤ B := (compactCartanIntersection_eq θ B).le.trans inf_le_left
  obtain ⟨_, hsquare⟩ := compactCartanIntersection_finite_and_sq_eq_one G P hP hT θ B hA
  have hM (x : M) : (x : pt ⟶ G.X) ^ 2 = 1 :=
    congrArg (fun z : M ↦ (z : pt ⟶ G.X)) (hsquare x)
  have hMr : M ≤ j.range := by
    change compactCartanIntersection θ B ≤ subgroupSchemePoints G P pt
    rw [← hA]
    exact inf_le_left
  have hsB (t : pt ⟶ T.X) : (sB t : pt ⟶ G.X) = j t := by
    change (t ≫ s.hom.hom) ≫ Q.arrow.hom.hom = t ≫ P.arrow.hom.hom
    rw [Category.assoc, ← Grp.comp_hom_hom, hs]
  have hpi (x : M) : j (projection (Subgroup.inclusion hMB x)) = (x : pt ⟶ G.X) := by
    obtain ⟨t, ht⟩ := hMr x.property
    have heq : sB t = Subgroup.inclusion hMB x := Subtype.ext ((hsB t).trans ht)
    rw [← heq, hsection]
    exact ht
  let aPositive (b : B) : pt ⟶ T.X :=
    lieGroupExp (I := Chart T) (tangentCoordinates.symm (logA b).toAdd)
  have hapos (b : B) : aPositive b ∈ connectedComponent (1 : pt ⟶ T.X) := by
    have h := (contMDiff_lieGroupExp_smul (I := Chart T)
      (tangentCoordinates.symm (logA b).toAdd)).continuous.mapsTo_connectedComponent
        (0 : ℝ) (show (1 : ℝ) ∈ connectedComponent (0 : ℝ) by
          rw [PreconnectedSpace.connectedComponent_eq_univ]
          trivial)
    simpa only [zero_smul, lieGroupExp_zero, one_smul] using h
  have hfactors (b : B) : (m b : pt ⟶ G.X) * j (aPositive b) = j (projection b) := by
    change (mT (projection b) : pt ⟶ G.X) *
      j (lieGroupExp (I := Chart T)
        (tangentCoordinates.symm (tangentCoordinates (logT (projection b)).toAdd))) = _
    rw [tangentCoordinates.symm_apply_apply]
    exact hfactorT (projection b)
  have hret := retraction_of_splitTorus_factorization T hT M j hj hM hMr
    projection (Subgroup.inclusion hMB) hpi m aPositive hapos hfactors
  refine ⟨m, logA, hmc, hlogs, ?_, ?_, hret, htop⟩
  · intro x
    have hex : e (i.rangeRestrict x) = x :=
      (MonoidHom.ofInjective hi.injective).symm_apply_apply x
    change (mT (pR (e (i.rangeRestrict x))) : pt ⟶ G.X) *
      j (lieGroupExp (I := Chart T)
        (tangentCoordinates.symm
          (tangentCoordinates ((logT (pR (e (i.rangeRestrict x)))).toAdd)))) =
          j (pR x)
    rw [hex, tangentCoordinates.symm_apply_apply]
    exact hfactorT (pR x)
  · intro b hb
    apply hmTcomp
    have hrr : (p ≫ s) ≫ (p ≫ s) = p ≫ s := by
      rw [Category.assoc, ← Category.assoc s p s, hsp, Category.id_comp]
    have hcomp := cocharacterFiltration_specialization_mem_identityComponent_iff
      f weights Q hQ hpoints c hc (p ≫ s) hrr hr (e b)
    have heb : e b ≫ Q.arrow.hom.hom = (b : pt ⟶ G.X) :=
      MonoidHom.apply_ofInjective_symm hi.injective b
    have hproj : j (pR (e b)) = e b ≫ ((p ≫ s) ≫ Q.arrow).hom.hom := by
      rw [Category.assoc p s Q.arrow, hs]
      change (e b ≫ p.hom.hom) ≫ P.arrow.hom.hom = e b ≫ (p ≫ P.arrow).hom.hom
      rw [Grp.comp_hom_hom, Category.assoc]
    change j (pR (e b)) ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X)
    rw [hproj]
    apply hcomp.mp
    rwa [heb]

end Langlands.RealCoveringGroups
